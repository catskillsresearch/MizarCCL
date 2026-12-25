module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_0
public import MizarCCL.PROB_1

/-!
# MML Article: PROB_2
"Probability. Independence of Events and Conditional Probability"
by Andrzej Nedzusiak (1990)

Complete pure-TarskiSet translation of vendor/mml/prob_2.miz:
- 39 theorems (th1-th39)
- 6 definitions (atIntersection, isDisjointValued = Def2,
  areIndependent2 = Def4, areIndependent3 = Def5, condProb = Def6)
- 1 registration (Complement ASeq -> Sigma-valued)
-/

@[expose] public section

namespace PROB_2

open TARSKI XBOOLE_0

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private helpers -/

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XREAL_0.real_isComplex zero_isReal

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex one_isReal

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
  refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
  · rcases (XBOOLE_0.def3 _ _ _).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_succ_zero]
  exact ORDINAL1.succ_isNatural ((ORDINAL1.def12 (∅ : TarskiSet.{u})).mp NUMBERS.zero_mem_NAT)

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_isReal)

private theorem bool_nonempty (X : TarskiSet.{u}) : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp
    (h ▸ (ZFMISC_1.def1 X (∅ : TarskiSet.{u})).mpr XBOOLE_1.th2)

private theorem prob_isReal {Omega Sigma P A : TarskiSet.{u}}
    (hP : PROB_1.isProbability Omega Sigma P) (hA : PROB_1.isEvent Sigma A) :
    XREAL_0.isReal (FUNCT_1.apply P A) := by
  have hPf := FUNCT_2.functionOf_isFunction hP.1
  have hPdom : RELAT_1.dom P = Sigma := hP.1.2.1 REAL_nonempty
  have hAD : A ∈ RELAT_1.dom P := hPdom.symm ▸ hA
  exact (ZFMISC_1.th87.mp (hP.1.1.2 _ ((FUNCT_1.th1 hPf.2).mpr ⟨hAD, rfl⟩))).2

private theorem prob_isComplex {Omega Sigma P A : TarskiSet.{u}}
    (hP : PROB_1.isProbability Omega Sigma P) (hA : PROB_1.isEvent Sigma A) :
    XCMPLX_0.isComplex (FUNCT_1.apply P A) :=
  XREAL_0.real_isComplex (prob_isReal hP hA)

private theorem setSeq_dom {X A1 : TarskiSet.{u}} (hA : PROB_1.isSetSequence X A1) :
    RELAT_1.dom A1 = NUMBERS.NAT :=
  hA.2.1 (bool_nonempty X)

private theorem real_zero_add {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) +ᶜ r = r := by
  have hc := XREAL_0.real_isComplex hr
  have h := XCMPLX_1.th27 hc hc
  rw [XCMPLX_1.th14 hc] at h
  exact h.symm

private theorem real_add_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r +ᶜ (∅ : TarskiSet.{u}) = r := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hr) zero_isComplex, real_zero_add hr]

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n ((ORDINAL1.def12 n).mpr hn)

private theorem real_mul_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r *ᶜ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hc := XREAL_0.real_isComplex hr
  have hm := XCMPLX_0.mul_isComplex hc zero_isComplex
  have h : r *ᶜ (∅ : TarskiSet.{u}) = r *ᶜ (∅ : TarskiSet.{u}) +ᶜ r *ᶜ (∅ : TarskiSet.{u}) := by
    rw [← XCMPLX_1.th8 hc zero_isComplex zero_isComplex, real_zero_add zero_isReal]
  exact XCMPLX_1.th3 hm hm h

private theorem real_zero_div {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    (∅ : TarskiSet.{u}) /ᶜ r = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.def9, XCMPLX_0.mul_comm zero_isComplex (XCMPLX_0.inv_isComplex (XREAL_0.real_isComplex hr))]
  have hc := XCMPLX_0.inv_isComplex (XREAL_0.real_isComplex hr)
  have hm := XCMPLX_0.mul_isComplex hc zero_isComplex
  exact XCMPLX_1.th3 hm hm (by rw [← XCMPLX_1.th8 hc zero_isComplex zero_isComplex, real_zero_add zero_isReal])

private theorem real_mul_one {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r *ᶜ FUNCT_3.one = r := by
  have hc := XREAL_0.real_isComplex hr
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := fun h => by
    have h01 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) :=
      (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ h01)
  have := XCMPLX_1.th88 hc one_isComplex h1
  rw [XCMPLX_1.th60 one_isComplex h1] at this
  exact this.symm

private theorem real_sub_sub_cancel {r a b : TarskiSet.{u}}
    (hr : XCMPLX_0.isComplex r) (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (r -ᶜ a) -ᶜ (r -ᶜ b) = b -ᶜ a := by
  have hL := XCMPLX_0.sub_isComplex (XCMPLX_0.sub_isComplex hr ha) (XCMPLX_0.sub_isComplex hr hb)
  have hR := XCMPLX_0.sub_isComplex hb ha
  have hrb := XCMPLX_0.sub_isComplex hr hb
  have heq : ((r -ᶜ a) -ᶜ (r -ᶜ b)) +ᶜ (r -ᶜ b) = (b -ᶜ a) +ᶜ (r -ᶜ b) := by
    rw [← XCMPLX_1.th27 (XCMPLX_0.sub_isComplex hr ha) hrb]
    rw [XCMPLX_0.add_comm hR hrb,
        XCMPLX_0.add_comm hrb hR,
        ← XCMPLX_1.th29 hb hrb ha,
        XCMPLX_0.add_comm hb hrb,
        ← XCMPLX_1.th27 hr hb]
  have hsub := congrArg (fun z => z -ᶜ (r -ᶜ b)) heq
  rwa [← XCMPLX_1.th26 hL hrb, ← XCMPLX_1.th26 hR hrb] at hsub

/-! ## Arithmetic & Real Sequence Preliminaries (Th1-Th2) -/

/-- PROB_2:1 (Th1): for r ≠ 0, r1 ≠ 0, r3 / r1 = r2 / r ↔ r3 * r = r2 * r1. -/
theorem th1 {r r1 r2 r3 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hr1 : XREAL_0.isReal r1)
    (hr2 : XREAL_0.isReal r2) (hr3 : XREAL_0.isReal r3)
    (hr0 : r ≠ (∅ : TarskiSet.{u})) (hr10 : r1 ≠ (∅ : TarskiSet.{u})) :
    r3 /ᶜ r1 = r2 /ᶜ r ↔ r3 *ᶜ r = r2 *ᶜ r1 :=
  ⟨fun h => XCMPLX_1.th95 (XREAL_0.real_isComplex hr3) (XREAL_0.real_isComplex hr2)
      (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hr1) hr0 hr10 h,
   fun h => XCMPLX_1.th94 (XREAL_0.real_isComplex hr3) (XREAL_0.real_isComplex hr2)
      (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hr1) hr0 hr10 h⟩

/-- PROB_2:2 (Th2): if seq is convergent and seq1.n = r - seq.n, then seq1 is convergent with lim seq1 = r - lim seq. -/
theorem th2 {r seq seq1 : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hc : COMSEQ_2.isConvergent seq)
    (heq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n = r -ᶜ FUNCT_1.apply seq n) :
    COMSEQ_2.isConvergent seq1 ∧ SEQ_2.lim seq1 = r -ᶜ SEQ_2.lim seq := by
  obtain ⟨g, hg, hspec⟩ := (SEQ_2.def6 hs).mp hc
  have hglim : g = SEQ_2.lim seq := (SEQ_2.def7 hs hc hg).mpr hspec
  have hrg : XREAL_0.isReal (r -ᶜ g) := XREAL_0.sub_isReal hr hg
  have hspec1 : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply seq1 m -ᶜ (r -ᶜ g)) <ᵉ p := by
    intro p hp hp0
    obtain ⟨n, hn, hnm⟩ := hspec p hp hp0
    refine ⟨n, hn, fun m hm hle => ?_⟩
    have hsm : XREAL_0.isReal (FUNCT_1.apply seq m) := by
      have hff := FUNCT_2.functionOf_isFunction hs
      have hdom : RELAT_1.dom seq = NUMBERS.NAT := hs.2.1 REAL_nonempty
      exact (ZFMISC_1.th87.mp (hs.1.2 _ ((FUNCT_1.th1 hff.2).mpr ⟨hdom.symm ▸ hm, rfl⟩))).2
    rw [heq m hm,
        real_sub_sub_cancel (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex hsm) (XREAL_0.real_isComplex hg),
        COMPLEX1.th60 (XREAL_0.real_isComplex hg) (XREAL_0.real_isComplex hsm)]
    exact hnm m hm hle
  have hc1 : COMSEQ_2.isConvergent seq1 := (SEQ_2.def6 hs1).mpr ⟨r -ᶜ g, hrg, hspec1⟩
  have hlim1 : r -ᶜ g = SEQ_2.lim seq1 := (SEQ_2.def7 hs1 hc1 hrg).mpr hspec1
  exact ⟨hc1, hglim ▸ hlim1.symm⟩

/-! ## Set Sequences of Events (Def1-Def3, Th3-Th8) -/

/-- PROB_2:def 1: @Intersection ASeq = Intersection ASeq as an Event of Sigma. -/
noncomputable def atIntersection (Omega ASeq : TarskiSet.{u}) : TarskiSet.{u} :=
  PROB_1.Intersection Omega ASeq

theorem atIntersection_isEvent {Omega Sigma ASeq : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hAS : PROB_1.isSetSequenceOf Omega Sigma ASeq) :
    PROB_1.isEvent Sigma (atIntersection Omega ASeq) :=
  hSi.2.2.2 ASeq hAS.1 hAS.2

/-- PROB_2:3 (Th3): for ASeq of Sigma and B Event of Sigma, ∃ BSeq of Sigma with BSeq.n = ASeq.n ∩ B. -/
theorem th3 {Omega Sigma ASeq B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hAS : PROB_1.isSetSequenceOf Omega Sigma ASeq)
    (hB : PROB_1.isEvent Sigma B) :
    ∃ BSeq, PROB_1.isSetSequenceOf Omega Sigma BSeq ∧
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply BSeq n = FUNCT_1.apply ASeq n ∩ B := by
  let g : TarskiSet.{u} → TarskiSet.{u} := fun n => FUNCT_1.apply ASeq n ∩ B
  obtain ⟨f, hff, hfdom, hfapp⟩ := FUNCT_1.sch_Lambda NUMBERS.NAT g
  have hEv : ∀ n, n ∈ NUMBERS.NAT → PROB_1.isEvent Sigma (FUNCT_1.apply f n) := by
    intro n hn
    rw [hfapp n hn]; dsimp [g]
    exact PROB_1.th19 hSi ((PROB_1.th25 hAS.1).mp hAS n hn) hB
  have hseq : PROB_1.isSetSequence Omega f := by
    refine ⟨⟨hff, fun z hz => ?_⟩, fun _ => hfdom, fun h0 => (bool_nonempty Omega h0).elim⟩
    obtain ⟨n, y, rfl⟩ := hff.1 z hz
    obtain ⟨hn, hy⟩ := (FUNCT_1.th1 hff.2).mp hz
    have hnN : n ∈ NUMBERS.NAT := hfdom ▸ hn
    exact ZFMISC_1.th87.mpr ⟨hnN, hy ▸ hSi.1 _ (hEv n hnN)⟩
  exact ⟨f, (PROB_1.th25 hseq).mpr hEv, fun n hn => hfapp n hn⟩

/-- PROB_2:4 (Th4): if ASeq is non-ascending and BSeq.n = ASeq.n ∩ B, then BSeq is non-ascending. -/
theorem th4 {ASeq BSeq B : TarskiSet.{u}}
    (hna : PROB_1.isNonAscending ASeq)
    (heq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply BSeq n = FUNCT_1.apply ASeq n ∩ B) :
    PROB_1.isNonAscending BSeq := by
  intro n m hn hm hnm
  rw [heq n hn, heq m hm]
  exact XBOOLE_1.th26 (hna n m hn hm hnm)

/-- PROB_2:5 (Th5): if BSeq.n = ASeq.n ∩ B, then Intersection ASeq ∩ B = Intersection BSeq. -/
theorem th5 {Omega ASeq BSeq B : TarskiSet.{u}}
    (hA : PROB_1.isSetSequence Omega ASeq) (hB : PROB_1.isSetSequence Omega BSeq)
    (heq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply BSeq n = FUNCT_1.apply ASeq n ∩ B) :
    PROB_1.Intersection Omega ASeq ∩ B = PROB_1.Intersection Omega BSeq := by
  refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hxI, hxB⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    refine (PROB_1.th13 hB).mpr fun n hn => ?_
    rw [heq n hn]
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨(PROB_1.th13 hA).mp hxI n hn, hxB⟩
  · have hall := (PROB_1.th13 hB).mp hx
    have hxB : x ∈ B := by
      have h0 := hall ∅ NUMBERS.zero_mem_NAT
      rw [heq ∅ NUMBERS.zero_mem_NAT] at h0
      exact ((XBOOLE_0.def4 _ _ _).mp h0).2
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨(PROB_1.th13 hA).mpr fun n hn => ?_, hxB⟩
    have hn' := hall n hn
    rw [heq n hn] at hn'
    exact ((XBOOLE_0.def4 _ _ _).mp hn').1

/-- Registration: Complement ASeq is Sigma-valued when ASeq is a SetSequence of Sigma. -/
theorem Complement_isSetSequenceOf {Omega Sigma ASeq : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hAS : PROB_1.isSetSequenceOf Omega Sigma ASeq) :
    PROB_1.isSetSequenceOf Omega Sigma (PROB_1.Complement Omega ASeq) := by
  refine (PROB_1.th25 (PROB_1.Complement_isSetSequence Omega ASeq)).mpr fun n hn => ?_
  rw [PROB_1.def2 hn]
  exact PROB_1.th20 hSi ((PROB_1.th25 hAS.1).mp hAS n hn)

/-- PROB_2:6: S is non-ascending ↔ ∀ n ∈ NAT, S.(n+1) ⊆ S.n. -/
theorem th6 {S : TarskiSet.{u}} :
    PROB_1.isNonAscending S ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S (n +ᶜ FUNCT_3.one) ⊆ FUNCT_1.apply S n := by
  constructor
  · intro hna n hn
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mp hn
    exact hna n (n +ᶜ FUNCT_3.one) hn ((ORDINAL1.def12 _).mpr (NAT_1.add_isNatural hnN one_isNatural))
      (NAT_1.th11 hnN one_isNatural)
  · intro hstep n m hn hm hnm
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mp hn
    have hmN : ORDINAL1.isNatural m := (ORDINAL1.def12 m).mp hm
    obtain ⟨k, hkN, hmeq⟩ := NAT_1.th10 hnN hmN hnm
    rw [hmeq]
    refine NAT_1.sch_Ind (fun k => FUNCT_1.apply S (n +ᶜ k) ⊆ FUNCT_1.apply S n) ?_ ?_ k hkN
    · rw [real_add_zero (nat_isReal hnN)]
    · intro j hj ih
      have hnj := NAT_1.add_isNatural hnN hj
      have hstep' := hstep (n +ᶜ j) ((ORDINAL1.def12 _).mpr hnj)
      rw [XCMPLX_1.th1 (XREAL_0.real_isComplex (nat_isReal hnN))
            (XREAL_0.real_isComplex (nat_isReal hj)) one_isComplex]
      exact XBOOLE_1.th1 hstep' ih

/-- PROB_2:7: S is non-descending ↔ ∀ n ∈ NAT, S.n ⊆ S.(n+1). -/
theorem th7 {S : TarskiSet.{u}} :
    PROB_1.isNonDescending S ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S n ⊆ FUNCT_1.apply S (n +ᶜ FUNCT_3.one) := by
  constructor
  · intro hnd n hn
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mp hn
    exact hnd n (n +ᶜ FUNCT_3.one) hn ((ORDINAL1.def12 _).mpr (NAT_1.add_isNatural hnN one_isNatural))
      (NAT_1.th11 hnN one_isNatural)
  · intro hstep n m hn hm hnm
    have hnN : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mp hn
    have hmN : ORDINAL1.isNatural m := (ORDINAL1.def12 m).mp hm
    obtain ⟨k, hkN, hmeq⟩ := NAT_1.th10 hnN hmN hnm
    rw [hmeq]
    refine NAT_1.sch_Ind (fun k => FUNCT_1.apply S n ⊆ FUNCT_1.apply S (n +ᶜ k)) ?_ ?_ k hkN
    · rw [real_add_zero (nat_isReal hnN)]
    · intro j hj ih
      have hnj := NAT_1.add_isNatural hnN hj
      have hstep' := hstep (n +ᶜ j) ((ORDINAL1.def12 _).mpr hnj)
      rw [XCMPLX_1.th1 (XREAL_0.real_isComplex (nat_isReal hnN))
            (XREAL_0.real_isComplex (nat_isReal hj)) one_isComplex]
      exact XBOOLE_1.th1 ih hstep'

/-- PROB_2:8 (Th8): ASeq is non-ascending ↔ Complement ASeq is non-descending. -/
theorem th8 {Omega ASeq : TarskiSet.{u}} (hA : PROB_1.isSetSequence Omega ASeq) :
    PROB_1.isNonAscending ASeq ↔ PROB_1.isNonDescending (PROB_1.Complement Omega ASeq) := by
  have hsub : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply ASeq n ⊆ Omega := by
    intro n hn
    have hff := FUNCT_2.functionOf_isFunction hA
    exact (ZFMISC_1.def1 Omega _).mp
      (ZFMISC_1.th87.mp (hA.1.2 _ ((FUNCT_1.th1 hff.2).mpr ⟨(setSeq_dom hA).symm ▸ hn, rfl⟩))).2
  constructor
  · intro hna n m hn hm hnm
    rw [PROB_1.def2 hn, PROB_1.def2 hm]
    exact XBOOLE_1.th34 (hna n m hn hm hnm)
  · intro hnd n m hn hm hnm x hxm
    have hxO : x ∈ Omega := hsub m hm x hxm
    exact Classical.byContradiction fun hxn => by
      have h1 : x ∈ Omega \ FUNCT_1.apply ASeq n := (XBOOLE_0.def5 _ _ _).mpr ⟨hxO, hxn⟩
      have h2 := hnd n m hn hm hnm x (by rwa [PROB_1.def2 hn])
      rw [PROB_1.def2 hm] at h2
      exact ((XBOOLE_0.def5 _ _ _).mp h2).2 hxm

/-- PROB_2:def 2 (Def2): F is disjoint_valued. -/
def isDisjointValued (F : TarskiSet.{u}) : Prop :=
  ∀ x y, x ≠ y → XBOOLE_0.misses (FUNCT_1.apply F x) (FUNCT_1.apply F y)

/-- PROB_2:def 3 (redefinition for SetSequence): ASeq is disjoint_valued on NAT. -/
def isDisjointValuedSeq (ASeq : TarskiSet.{u}) : Prop :=
  ∀ m n, m ∈ NUMBERS.NAT → n ∈ NUMBERS.NAT → m ≠ n →
    XBOOLE_0.misses (FUNCT_1.apply ASeq m) (FUNCT_1.apply ASeq n)

/-! ## Equivalent Definition & Basic Laws of Probability (Th9-Th18) -/

/-- PROB_2:9 (Th9): extensionality of Probability measures on Sigma. -/
theorem th9 {Omega Sigma P P1 : TarskiSet.{u}}
    (hP : PROB_1.isProbability Omega Sigma P) (hP1 : PROB_1.isProbability Omega Sigma P1)
    (heq : ∀ A, PROB_1.isEvent Sigma A → FUNCT_1.apply P A = FUNCT_1.apply P1 A) :
    P = P1 :=
  FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hP.1) (FUNCT_2.functionOf_isFunction hP1.1)
    ((hP.1.2.1 REAL_nonempty).trans (hP1.1.2.1 REAL_nonempty).symm)
    fun A hA => heq A (hP.1.2.1 REAL_nonempty ▸ hA)

/-- PROB_2:10: Equivalent definition of Probability using non-descending sequences & Union. -/
theorem th10 {Omega Sigma P : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma)
    (hPf : FUNCT_2.isFunctionOf P Sigma NUMBERS.REAL) :
    PROB_1.isProbability Omega Sigma P ↔
      (∀ A, PROB_1.isEvent Sigma A → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply P A) ∧
      FUNCT_1.apply P Omega = FUNCT_3.one ∧
      (∀ A B, PROB_1.isEvent Sigma A → PROB_1.isEvent Sigma B → XBOOLE_0.misses A B →
        FUNCT_1.apply P (A ∪ B) = FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) ∧
      (∀ ASeq, PROB_1.isSetSequenceOf Omega Sigma ASeq → PROB_1.isNonDescending ASeq →
        COMSEQ_2.isConvergent (RELAT_1.comp ASeq P) ∧
        SEQ_2.lim (RELAT_1.comp ASeq P) = FUNCT_1.apply P (CARD_3.Union ASeq)) := by
  have hPfunc := FUNCT_2.functionOf_isFunction hPf
  have hP_compl : (FUNCT_1.apply P Omega = FUNCT_3.one) →
      (∀ A B, PROB_1.isEvent Sigma A → PROB_1.isEvent Sigma B → XBOOLE_0.misses A B →
        FUNCT_1.apply P (A ∪ B) = FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) →
      ∀ A, PROB_1.isEvent Sigma A →
        FUNCT_1.apply P (Omega \ A) = FUNCT_3.one -ᶜ FUNCT_1.apply P A := by
    intro hO hadd A hA
    have hAO : A ⊆ Omega := (ZFMISC_1.def1 Omega A).mp (hSi.1 A hA)
    have hAc : PROB_1.isEvent Sigma (Omega \ A) := PROB_1.th20 hSi hA
    have hmiss : XBOOLE_0.misses (Omega \ A) A := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
      obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      exact ((XBOOLE_0.def5 _ _ _).mp h1).2 h2
    have hun : (Omega \ A) ∪ A = Omega := XBOOLE_0.eq_iff_subset.mpr ⟨
      XBOOLE_1.th8 XBOOLE_1.th36 hAO,
      fun x hx => by
        by_cases ha : x ∈ A
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ha)
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hx, ha⟩))⟩
    have hsum : FUNCT_1.apply P (Omega \ A) +ᶜ FUNCT_1.apply P A = FUNCT_3.one := by
      rw [← hadd _ _ hAc hA hmiss, hun, hO]
    have hPR : ∀ E, PROB_1.isEvent Sigma E → XREAL_0.isReal (FUNCT_1.apply P E) := fun E hE =>
      (ZFMISC_1.th87.mp (hPf.1.2 _ ((FUNCT_1.th1 hPfunc.2).mpr ⟨(hPf.2.1 REAL_nonempty).symm ▸ hE, rfl⟩))).2
    rw [← hsum]
    exact XCMPLX_1.th26 (XREAL_0.real_isComplex (hPR _ hAc)) (XREAL_0.real_isComplex (hPR _ hA))
  constructor
  · intro hP
    refine ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, fun ASeq hAS hnd => ?_⟩
    have hCAS := Complement_isSetSequenceOf hSi hAS
    have hCna : PROB_1.isNonAscending (PROB_1.Complement Omega ASeq) := by
      have hcc : PROB_1.Complement Omega (PROB_1.Complement Omega ASeq) = ASeq := by
        have h1 := PROB_1.Complement_isSetSequence Omega (PROB_1.Complement Omega ASeq)
        refine FUNCT_1.th2 (FUNCT_2.functionOf_isFunction h1) (FUNCT_2.functionOf_isFunction hAS.1)
          ((setSeq_dom h1).trans (setSeq_dom hAS.1).symm) fun n hn => ?_
        have hnN : n ∈ NUMBERS.NAT := setSeq_dom h1 ▸ hn
        rw [PROB_1.def2 hnN, PROB_1.def2 hnN]
        have hsub : FUNCT_1.apply ASeq n ⊆ Omega :=
          (ZFMISC_1.def1 Omega _).mp (hSi.1 _ ((PROB_1.th25 hAS.1).mp hAS n hnN))
        refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
        · obtain ⟨hxO, hnot⟩ := (XBOOLE_0.def5 _ _ _).mp hx
          exact Classical.byContradiction fun hna => hnot ((XBOOLE_0.def5 _ _ _).mpr ⟨hxO, hna⟩)
        · exact (XBOOLE_0.def5 _ _ _).mpr ⟨hsub x hx, fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 hx⟩
      exact (th8 hCAS.1).mpr (hcc.symm ▸ hnd)
    obtain ⟨hcconv, hclim⟩ := hP.2.2.2.2 _ hCAS hCna
    have hcs1 := PROB_1.th29 hCAS hPf
    have hcs2 := PROB_1.th29 hAS hPf
    have hAf := FUNCT_2.functionOf_isFunction hAS.1
    have hCAf := FUNCT_2.functionOf_isFunction hCAS.1
    have hdiff : ∀ n, n ∈ NUMBERS.NAT →
        FUNCT_1.apply (RELAT_1.comp ASeq P) n = FUNCT_3.one -ᶜ FUNCT_1.apply (RELAT_1.comp (PROB_1.Complement Omega ASeq) P) n := by
      intro n hn
      rw [FUNCT_1.th13 hAf.2 hPfunc.2 ((setSeq_dom hAS.1).symm ▸ hn),
          FUNCT_1.th13 hCAf.2 hPfunc.2 ((setSeq_dom hCAS.1).symm ▸ hn),
          PROB_1.def2 hn]
      have hAn : PROB_1.isEvent Sigma (FUNCT_1.apply ASeq n) := (PROB_1.th25 hAS.1).mp hAS n hn
      rw [hP_compl hP.2.2.1 hP.2.2.2.1 _ hAn]
      have h1 := real_sub_sub_cancel one_isComplex one_isComplex (prob_isComplex hP hAn)
      rw [XCMPLX_1.th14 one_isComplex] at h1
      have := congrArg (fun z => FUNCT_3.one -ᶜ z) (hP_compl hP.2.2.1 hP.2.2.2.1 _ hAn)
      -- Simply: 1 - (1 - a) = a via th26/th27
      have ha := prob_isComplex hP hAn
      have h2 := real_sub_sub_cancel one_isComplex (XCMPLX_0.sub_isComplex one_isComplex ha) zero_isComplex
      -- Directly: (1 - (1 - a)) + (1 - a) = 1 = a + (1 - a)
      have heq : (FUNCT_3.one -ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n))) +ᶜ
          (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n)) =
          FUNCT_1.apply P (FUNCT_1.apply ASeq n) +ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n)) := by
        rw [← XCMPLX_1.th27 one_isComplex (XCMPLX_0.sub_isComplex one_isComplex ha),
            XCMPLX_0.add_comm ha (XCMPLX_0.sub_isComplex one_isComplex ha),
            ← XCMPLX_1.th27 one_isComplex ha]
      have hsub' := congrArg (fun z => z -ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n))) heq
      rw [← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex one_isComplex (XCMPLX_0.sub_isComplex one_isComplex ha))
            (XCMPLX_0.sub_isComplex one_isComplex ha),
          ← XCMPLX_1.th26 ha (XCMPLX_0.sub_isComplex one_isComplex ha)] at hsub'
      exact hsub'.symm
    obtain ⟨hconv, hlim⟩ := th2 one_isReal hcs1 hcs2 hcconv hdiff
    refine ⟨hconv, ?_⟩
    rw [hlim, hclim]
    have hUn : CARD_3.Union ASeq = Omega \ PROB_1.Intersection Omega (PROB_1.Complement Omega ASeq) := by
      refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨n, hn, hxn⟩ := (PROB_1.th12 hAS.1).mp hx
        have hsub : FUNCT_1.apply ASeq n ⊆ Omega :=
          (ZFMISC_1.def1 Omega _).mp (hSi.1 _ ((PROB_1.th25 hAS.1).mp hAS n hn))
        refine (XBOOLE_0.def5 _ _ _).mpr ⟨hsub x hxn, fun hi => ?_⟩
        have hxc := (PROB_1.th13 hCAS.1).mp hi n hn
        rw [PROB_1.def2 hn] at hxc
        exact ((XBOOLE_0.def5 _ _ _).mp hxc).2 hxn
      · obtain ⟨hxO, hni⟩ := (XBOOLE_0.def5 _ _ _).mp hx
        exact Classical.byContradiction fun hnu =>
          hni ((PROB_1.th13 hCAS.1).mpr fun n hn => by
            rw [PROB_1.def2 hn]
            exact (XBOOLE_0.def5 _ _ _).mpr ⟨hxO, fun hxn => hnu ((PROB_1.th12 hAS.1).mpr ⟨n, hn, hxn⟩)⟩)
    have hIE : PROB_1.isEvent Sigma (PROB_1.Intersection Omega (PROB_1.Complement Omega ASeq)) := atIntersection_isEvent hSi hCAS
    rw [hUn, hP_compl hP.2.2.1 hP.2.2.2.1 _ hIE]
  · rintro ⟨hge0, hO, hadd, hndlim⟩
    refine ⟨hPf, hge0, hO, hadd, fun ASeq hAS hna => ?_⟩
    have hCAS := Complement_isSetSequenceOf hSi hAS
    have hCnd : PROB_1.isNonDescending (PROB_1.Complement Omega ASeq) := (th8 hAS.1).mp hna
    obtain ⟨hcconv, hclim⟩ := hndlim _ hCAS hCnd
    have hcs1 := PROB_1.th29 hCAS hPf
    have hcs2 := PROB_1.th29 hAS hPf
    have hAf := FUNCT_2.functionOf_isFunction hAS.1
    have hCAf := FUNCT_2.functionOf_isFunction hCAS.1
    have hPR : ∀ E, PROB_1.isEvent Sigma E → XREAL_0.isReal (FUNCT_1.apply P E) := fun E hE =>
      (ZFMISC_1.th87.mp (hPf.1.2 _ ((FUNCT_1.th1 hPfunc.2).mpr ⟨(hPf.2.1 REAL_nonempty).symm ▸ hE, rfl⟩))).2
    have hdiff : ∀ n, n ∈ NUMBERS.NAT →
        FUNCT_1.apply (RELAT_1.comp ASeq P) n = FUNCT_3.one -ᶜ FUNCT_1.apply (RELAT_1.comp (PROB_1.Complement Omega ASeq) P) n := by
      intro n hn
      rw [FUNCT_1.th13 hAf.2 hPfunc.2 ((setSeq_dom hAS.1).symm ▸ hn),
          FUNCT_1.th13 hCAf.2 hPfunc.2 ((setSeq_dom hCAS.1).symm ▸ hn),
          PROB_1.def2 hn]
      have hAn : PROB_1.isEvent Sigma (FUNCT_1.apply ASeq n) := (PROB_1.th25 hAS.1).mp hAS n hn
      rw [hP_compl hO hadd _ hAn]
      have ha := XREAL_0.real_isComplex (hPR _ hAn)
      have heq : (FUNCT_3.one -ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n))) +ᶜ
          (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n)) =
          FUNCT_1.apply P (FUNCT_1.apply ASeq n) +ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n)) := by
        rw [← XCMPLX_1.th27 one_isComplex (XCMPLX_0.sub_isComplex one_isComplex ha),
            XCMPLX_0.add_comm ha (XCMPLX_0.sub_isComplex one_isComplex ha),
            ← XCMPLX_1.th27 one_isComplex ha]
      have hsub' := congrArg (fun z => z -ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P (FUNCT_1.apply ASeq n))) heq
      rw [← XCMPLX_1.th26 (XCMPLX_0.sub_isComplex one_isComplex (XCMPLX_0.sub_isComplex one_isComplex ha))
            (XCMPLX_0.sub_isComplex one_isComplex ha),
          ← XCMPLX_1.th26 ha (XCMPLX_0.sub_isComplex one_isComplex ha)] at hsub'
      exact hsub'.symm
    obtain ⟨hconv, hlim⟩ := th2 one_isReal hcs1 hcs2 hcconv hdiff
    refine ⟨hconv, ?_⟩
    rw [hlim, hclim]
    exact (hP_compl hO hadd _ (PROB_1.th17 hSi hCAS)).symm

/-- PROB_2:11: Inclusion-exclusion for three events A, B, C. -/
theorem th11 {Omega Sigma P A B C : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) (hC : PROB_1.isEvent Sigma C) :
    FUNCT_1.apply P ((A ∪ B) ∪ C) =
      ((FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B +ᶜ FUNCT_1.apply P C) -ᶜ
       (FUNCT_1.apply P (A ∩ B) +ᶜ FUNCT_1.apply P (B ∩ C) +ᶜ FUNCT_1.apply P (A ∩ C))) +ᶜ
      FUNCT_1.apply P ((A ∩ B) ∩ C) := by
  have hAB := PROB_1.th21 hSi hA hB
  have hAiB := PROB_1.th19 hSi hA hB
  have hAiC := PROB_1.th19 hSi hA hC
  have hBiC := PROB_1.th19 hSi hB hC
  have hABC := PROB_1.th19 hSi hAiB hC
  have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := XBOOLE_0.eq_iff_subset.mpr ⟨
    fun x hx => by
      obtain ⟨hab, hc⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      rcases (XBOOLE_0.def3 _ _ _).mp hab with ha | hb
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨ha, hc⟩))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨hb, hc⟩)),
    fun x hx => by
      rcases (XBOOLE_0.def3 _ _ _).mp hx with hac | hbc
      · obtain ⟨ha, hc⟩ := (XBOOLE_0.def4 _ _ _).mp hac
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl ha), hc⟩
      · obtain ⟨hb, hc⟩ := (XBOOLE_0.def4 _ _ _).mp hbc
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr hb), hc⟩⟩
  have hint : (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C := XBOOLE_0.eq_iff_subset.mpr ⟨
    fun x hx => by
      obtain ⟨hac, hbc⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp hac).1, ((XBOOLE_0.def4 _ _ _).mp hbc).1⟩, ((XBOOLE_0.def4 _ _ _).mp hac).2⟩,
    fun x hx => by
      obtain ⟨hab, hc⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp hab).1, hc⟩, (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp hab).2, hc⟩⟩⟩
  rw [PROB_1.th38 hSi hP hAB hC, PROB_1.th38 hSi hP hA hB, hdist, PROB_1.th38 hSi hP hAiC hBiC, hint]
  -- Algebraic identity: ((a + b - ab) + c) - (ac + bc - abc) = (a + b + c - (ab + bc + ac)) + abc
  let a := FUNCT_1.apply P A
  let b := FUNCT_1.apply P B
  let c := FUNCT_1.apply P C
  let ab := FUNCT_1.apply P (A ∩ B)
  let ac := FUNCT_1.apply P (A ∩ C)
  let bc := FUNCT_1.apply P (B ∩ C)
  let abc := FUNCT_1.apply P ((A ∩ B) ∩ C)
  change ((a +ᶜ b -ᶜ ab) +ᶜ c) -ᶜ (ac +ᶜ bc -ᶜ abc) = ((a +ᶜ b +ᶜ c) -ᶜ (ab +ᶜ bc +ᶜ ac)) +ᶜ abc
  have ha := prob_isComplex hP hA; have hb := prob_isComplex hP hB; have hc := prob_isComplex hP hC
  have hab := prob_isComplex hP hAiB; have hac := prob_isComplex hP hAiC
  have hbc := prob_isComplex hP hBiC; have habc := prob_isComplex hP hABC
  -- Prove LHS + (ab + bc + ac) = RHS + (ab + bc + ac)
  have hsum := XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex hab hbc) hac
  have hL : XCMPLX_0.isComplex (((a +ᶜ b -ᶜ ab) +ᶜ c) -ᶜ (ac +ᶜ bc -ᶜ abc)) :=
    XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex ha hb) hab) hc)
      (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc)
  have hR : XCMPLX_0.isComplex (((a +ᶜ b +ᶜ c) -ᶜ (ab +ᶜ bc +ᶜ ac)) +ᶜ abc) :=
    XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex ha hb) hc) hsum) habc
  have hkey : ((((a +ᶜ b -ᶜ ab) +ᶜ c) -ᶜ (ac +ᶜ bc -ᶜ abc)) +ᶜ (ac +ᶜ bc -ᶜ abc)) +ᶜ ab =
              ((((a +ᶜ b +ᶜ c) -ᶜ (ab +ᶜ bc +ᶜ ac)) +ᶜ abc) +ᶜ (ac +ᶜ bc -ᶜ abc)) +ᶜ ab := by
    rw [← XCMPLX_1.th27 (XCMPLX_0.add_isComplex (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex ha hb) hab) hc)
          (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc)]
    rw [XCMPLX_0.add_comm (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex ha hb) hab) hc,
        ← XCMPLX_1.th1 hc (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex ha hb) hab) hab,
        ← XCMPLX_1.th27 (XCMPLX_0.add_isComplex ha hb) hab,
        XCMPLX_0.add_comm hc (XCMPLX_0.add_isComplex ha hb)]
    have h1 : abc +ᶜ (ac +ᶜ bc -ᶜ abc) = ac +ᶜ bc := by
      rw [XCMPLX_0.add_comm habc (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc),
          ← XCMPLX_1.th27 (XCMPLX_0.add_isComplex hac hbc) habc]
    rw [← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex ha hb) hc) hsum)
          habc (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc), h1]
    rw [← XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex ha hb) hc) hsum)
          (XCMPLX_0.add_isComplex hac hbc) hab]
    have h2 : (ac +ᶜ bc) +ᶜ ab = ab +ᶜ bc +ᶜ ac := by
      rw [XCMPLX_0.add_comm (XCMPLX_0.add_isComplex hac hbc) hab,
          XCMPLX_0.add_comm hac hbc, XCMPLX_1.th1 hab hbc hac]
    rw [h2, ← XCMPLX_1.th27 (XCMPLX_0.add_isComplex (XCMPLX_0.add_isComplex ha hb) hc) hsum]
  have hstep1 := congrArg (fun z => z -ᶜ ab) hkey
  rw [← XCMPLX_1.th26 (XCMPLX_0.add_isComplex hL (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc)) hab,
      ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex hR (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc)) hab] at hstep1
  have hstep2 := congrArg (fun z => z -ᶜ (ac +ᶜ bc -ᶜ abc)) hstep1
  rwa [← XCMPLX_1.th26 hL (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc),
       ← XCMPLX_1.th26 hR (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hac hbc) habc)] at hstep2

/-- PROB_2:12: P.(A \ (A ∩ B)) = P.A - P.(A ∩ B). -/
theorem th12 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) :
    FUNCT_1.apply P (A \ (A ∩ B)) = FUNCT_1.apply P A -ᶜ FUNCT_1.apply P (A ∩ B) :=
  PROB_1.th33 hSi hP (PROB_1.th19 hSi hA hB) hA XBOOLE_1.th17

/-- PROB_2:13: P.(A ∩ B) ≤ P.B ∧ P.(A ∩ B) ≤ P.A. -/
theorem th13 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) :
    FUNCT_1.apply P (A ∩ B) ≤ᵉ FUNCT_1.apply P B ∧ FUNCT_1.apply P (A ∩ B) ≤ᵉ FUNCT_1.apply P A :=
  ⟨PROB_1.th34 hSi hP (PROB_1.th19 hSi hA hB) hB (XBOOLE_0.inter_comm A B ▸ XBOOLE_1.th17),
   PROB_1.th34 hSi hP (PROB_1.th19 hSi hA hB) hA XBOOLE_1.th17⟩

/-- PROB_2:14 (Th14): C = Omega \ B → P.A = P.(A ∩ B) + P.(A ∩ C). -/
theorem th14 {Omega Sigma P A B C : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) (hC : C = Omega \ B) :
    FUNCT_1.apply P A = FUNCT_1.apply P (A ∩ B) +ᶜ FUNCT_1.apply P (A ∩ C) := by
  have hCe : PROB_1.isEvent Sigma C := hC ▸ PROB_1.th20 hSi hB
  have hAO : A ⊆ Omega := (ZFMISC_1.def1 Omega A).mp (hSi.1 A hA)
  have hmiss : XBOOLE_0.misses (A ∩ B) (A ∩ C) := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    have hxB := ((XBOOLE_0.def4 _ _ _).mp h1).2
    have hxC := ((XBOOLE_0.def4 _ _ _).mp h2).2
    rw [hC] at hxC
    exact ((XBOOLE_0.def5 _ _ _).mp hxC).2 hxB
  have hun : (A ∩ B) ∪ (A ∩ C) = A := XBOOLE_0.eq_iff_subset.mpr ⟨
    XBOOLE_1.th8 XBOOLE_1.th17 XBOOLE_1.th17,
    fun x hx => by
      by_cases hb : x ∈ B
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨hx, hb⟩))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨hx, hC.symm ▸ (XBOOLE_0.def5 _ _ _).mpr ⟨hAO x hx, hb⟩⟩))⟩
  rw [← hP.2.2.2.1 _ _ (PROB_1.th19 hSi hA hB) (PROB_1.th19 hSi hA hCe) hmiss, hun]

/-- PROB_2:15 (Th15): P.A + P.B - 1 ≤ P.(A ∩ B). -/
theorem th15 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) :
    (FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) -ᶜ FUNCT_3.one ≤ᵉ FUNCT_1.apply P (A ∩ B) := by
  have hle1 : FUNCT_1.apply P (A ∪ B) ≤ᵉ FUNCT_3.one := PROB_1.th35 hSi hP (PROB_1.th21 hSi hA hB)
  rw [PROB_1.th38 hSi hP hA hB] at hle1
  have hAB := PROB_1.th19 hSi hA hB
  have hsumR := XREAL_0.add_isReal (prob_isReal hP hA) (prob_isReal hP hB)
  have hABR := prob_isReal hP hAB
  -- (a + b - ab) ≤ 1 → (a + b) ≤ 1 + ab → (a + b - 1) ≤ ab
  have h1 := (XREAL_1.th6 (XREAL_0.sub_isReal hsumR hABR) one_isReal hABR).mp hle1
  rw [← XCMPLX_1.th27 (XREAL_0.real_isComplex hsumR) (XREAL_0.real_isComplex hABR)] at h1
  have h2 := (XREAL_1.th9 hsumR (XREAL_0.add_isReal one_isReal hABR) one_isReal).mp h1
  rwa [XCMPLX_0.add_comm one_isComplex (XREAL_0.real_isComplex hABR),
       ← XCMPLX_1.th26 (XREAL_0.real_isComplex hABR) one_isComplex] at h2

/-- PROB_2:16 (Th16): P.A = 1 - P.([#] Sigma \ A). -/
theorem th16 {Omega Sigma P A : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) :
    FUNCT_1.apply P A = FUNCT_3.one -ᶜ FUNCT_1.apply P (PROB_1.topEvent Omega Sigma \ A) := by
  have h31 := PROB_1.th31 hSi hP hA
  unfold PROB_1.topEvent at h31 ⊢
  rw [XCMPLX_0.add_comm (prob_isComplex hP (PROB_1.th20 hSi hA)) (prob_isComplex hP hA)] at h31
  rw [← h31]
  exact XCMPLX_1.th26 (prob_isComplex hP hA) (prob_isComplex hP (PROB_1.th20 hSi hA))

/-- PROB_2:17 (Th17): P.A < 1 ↔ 0 < P.([#] Sigma \ A). -/
theorem th17 {Omega Sigma P A : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) :
    FUNCT_1.apply P A <ᵉ FUNCT_3.one ↔
      (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P (PROB_1.topEvent Omega Sigma \ A) := by
  have hAc := PROB_1.th20 hSi hA
  have hPA := prob_isReal hP hA
  have hPAc := prob_isReal hP hAc
  have h31 := PROB_1.th31 hSi hP hA
  unfold PROB_1.topEvent at h31 ⊢
  constructor
  · intro hlt
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply P (PROB_1.topEvent Omega Sigma \ A) := hP.2.1 _ hAc
    refine ⟨hge, fun h0 => hlt.2 ?_⟩
    rw [← h0, real_zero_add hPA] at h31
    exact h31
  · intro hgt
    have hle : FUNCT_1.apply P A ≤ᵉ FUNCT_3.one := PROB_1.th35 hSi hP hA
    refine ⟨hle, fun h1 => hgt.2 ?_⟩
    rw [h1] at h31
    have hsub := congrArg (fun z => z -ᶜ FUNCT_3.one) h31
    rw [← XCMPLX_1.th26 (XREAL_0.real_isComplex hPAc) one_isComplex, XCMPLX_1.th14 one_isComplex] at hsub
    exact hsub.symm

/-- PROB_2:18: P.([#] Sigma \ A) < 1 ↔ 0 < P.A. -/
theorem th18 {Omega Sigma P A : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) :
    FUNCT_1.apply P (PROB_1.topEvent Omega Sigma \ A) <ᵉ FUNCT_3.one ↔
      (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A := by
  have hAc := PROB_1.th20 hSi hA
  have hcc : PROB_1.topEvent Omega Sigma \ (PROB_1.topEvent Omega Sigma \ A) = A := by
    have hAO : A ⊆ Omega := (ZFMISC_1.def1 Omega A).mp (hSi.1 A hA)
    refine XBOOLE_0.eq_iff_subset.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨hxO, hnot⟩ := (XBOOLE_0.def5 _ _ _).mp hx
      exact Classical.byContradiction fun hna => hnot ((XBOOLE_0.def5 _ _ _).mpr ⟨hxO, hna⟩)
    · exact (XBOOLE_0.def5 _ _ _).mpr ⟨hAO x hx, fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 hx⟩
  have h := th17 hSi hP hAc
  unfold PROB_1.topEvent at hcc h ⊢
  rwa [hcc] at h

/-! ## Independence of Events (Def4-Def5, Th19-Th28) -/

/-- PROB_2:def 4 (Def4): A, B are_independent_respect_to P. -/
def areIndependent2 (P A B : TarskiSet.{u}) : Prop :=
  FUNCT_1.apply P (A ∩ B) = FUNCT_1.apply P A *ᶜ FUNCT_1.apply P B

/-- PROB_2:def 5 (Def5): A, B, C are_independent_respect_to P. -/
def areIndependent3 (P A B C : TarskiSet.{u}) : Prop :=
  FUNCT_1.apply P ((A ∩ B) ∩ C) = FUNCT_1.apply P A *ᶜ FUNCT_1.apply P B *ᶜ FUNCT_1.apply P C ∧
  FUNCT_1.apply P (A ∩ B) = FUNCT_1.apply P A *ᶜ FUNCT_1.apply P B ∧
  FUNCT_1.apply P (A ∩ C) = FUNCT_1.apply P A *ᶜ FUNCT_1.apply P C ∧
  FUNCT_1.apply P (B ∩ C) = FUNCT_1.apply P B *ᶜ FUNCT_1.apply P C

/-- PROB_2:19 (Th19): symmetry of pairwise independence. -/
theorem th19 {Omega Sigma P A B : TarskiSet.{u}}
    (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (h : areIndependent2 P A B) : areIndependent2 P B A := by
  unfold areIndependent2 at *
  rw [XBOOLE_0.inter_comm, h, XCMPLX_0.mul_comm (prob_isComplex hP hA) (prob_isComplex hP hB)]

/-- PROB_2:20 (Th20): characterization of 3-event independence. -/
theorem th20 {Omega Sigma P A B C : TarskiSet.{u}}
    (_hP : PROB_1.isProbability Omega Sigma P)
    (_hA : PROB_1.isEvent Sigma A) (_hB : PROB_1.isEvent Sigma B) (_hC : PROB_1.isEvent Sigma C) :
    areIndependent3 P A B C ↔
      FUNCT_1.apply P ((A ∩ B) ∩ C) = FUNCT_1.apply P A *ᶜ FUNCT_1.apply P B *ᶜ FUNCT_1.apply P C ∧
      areIndependent2 P A B ∧ areIndependent2 P B C ∧ areIndependent2 P A C :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h4, h3⟩, fun ⟨h1, h2, h4, h3⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- PROB_2:21: A, B, C independent → B, A, C independent. -/
theorem th21 {Omega Sigma P A B C : TarskiSet.{u}}
    (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) (_hC : PROB_1.isEvent Sigma C)
    (h : areIndependent3 P A B C) : areIndependent3 P B A C := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, th19 hP hA hB h2, h4, h3⟩
  rw [XBOOLE_0.inter_comm B A, h1, XCMPLX_0.mul_comm (prob_isComplex hP hA) (prob_isComplex hP hB)]

/-- PROB_2:22: A, B, C independent → A, C, B independent. -/
theorem th22 {Omega Sigma P A B C : TarskiSet.{u}}
    (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) (hC : PROB_1.isEvent Sigma C)
    (h : areIndependent3 P A B C) : areIndependent3 P A C B := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h3, h2, th19 hP hB hC h4⟩
  have heq : (A ∩ C) ∩ B = (A ∩ B) ∩ C := by
    rw [XBOOLE_1.th16, XBOOLE_0.inter_comm C B, ← XBOOLE_1.th16]
  rw [heq, h1, ← XCMPLX_1.th4 (prob_isComplex hP hA) (prob_isComplex hP hB) (prob_isComplex hP hC),
      XCMPLX_0.mul_comm (prob_isComplex hP hB) (prob_isComplex hP hC),
      XCMPLX_1.th4 (prob_isComplex hP hA) (prob_isComplex hP hC) (prob_isComplex hP hB)]

/-- PROB_2:23: A and ∅ are independent. -/
theorem th23 {Omega Sigma P A E : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hE : E = (∅ : TarskiSet.{u})) :
    areIndependent2 P A E := by
  subst hE
  unfold areIndependent2
  have h0 : FUNCT_1.apply P (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
    PROB_1.probability_isZeroed hSi hP
  have hint : A ∩ (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
    XBOOLE_0.empty_eq fun ⟨x, hx⟩ => (XBOOLE_0.empty_iff x).mp ((XBOOLE_0.def4 _ _ _).mp hx).2
  rw [hint, h0, real_mul_zero (prob_isReal hP hA)]

/-- PROB_2:24: A and [#] Sigma are independent. -/
theorem th24 {Omega Sigma P A : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) :
    areIndependent2 P A (PROB_1.topEvent Omega Sigma) := by
  unfold areIndependent2
  have hAO : A ⊆ Omega := (ZFMISC_1.def1 Omega A).mp (hSi.1 A hA)
  rw [PROB_1.topEvent, XBOOLE_1.th28 hAO, hP.2.2.1, real_mul_one (prob_isReal hP hA)]

/-- PROB_2:25 (Th25): A, B independent → A, ([#] Sigma \ B) independent. -/
theorem th25 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (h : areIndependent2 P A B) :
    areIndependent2 P A (PROB_1.topEvent Omega Sigma \ B) := by
  unfold areIndependent2 at *
  have h14 := th14 hSi hP hA hB (C := Omega \ B) rfl
  have hABc := PROB_1.th19 hSi hA (PROB_1.th20 hSi hB)
  have hPA := prob_isComplex hP hA
  have hPB := prob_isComplex hP hB
  have hPAB := prob_isComplex hP (PROB_1.th19 hSi hA hB)
  have hPABc := prob_isComplex hP hABc
  rw [PROB_1.th32 hSi hP hB, PROB_1.topEvent]
  rw [XCMPLX_1.th40 hPA one_isComplex hPB, real_mul_one (prob_isReal hP hA), ← h]
  rw [h14, XCMPLX_0.add_comm hPAB hPABc]
  exact XCMPLX_1.th26 hPABc hPAB

/-- PROB_2:26 (Th26): A, B independent → ([#] Sigma \ A), ([#] Sigma \ B) independent. -/
theorem th26 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (h : areIndependent2 P A B) :
    areIndependent2 P (PROB_1.topEvent Omega Sigma \ A) (PROB_1.topEvent Omega Sigma \ B) :=
  th19 hP (PROB_1.th20 hSi hB) (PROB_1.th20 hSi hA)
    (th25 hSi hP (PROB_1.th20 hSi hB) hA (th19 hP hA (PROB_1.th20 hSi hB) (th25 hSi hP hA hB h)))

/-- PROB_2:27: A, B independent ∧ A, C independent ∧ B misses C → A, B ∪ C independent. -/
theorem th27 {Omega Sigma P A B C : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) (hC : PROB_1.isEvent Sigma C)
    (hAB : areIndependent2 P A B) (hAC : areIndependent2 P A C) (hmiss : XBOOLE_0.misses B C) :
    areIndependent2 P A (B ∪ C) := by
  unfold areIndependent2 at *
  have hdist : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := XBOOLE_0.eq_iff_subset.mpr ⟨
    fun x hx => by
      obtain ⟨ha, hbc⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      rcases (XBOOLE_0.def3 _ _ _).mp hbc with hb | hc
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨ha, hb⟩))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨ha, hc⟩)),
    fun x hx => by
      rcases (XBOOLE_0.def3 _ _ _).mp hx with hab | hac
      · obtain ⟨ha, hb⟩ := (XBOOLE_0.def4 _ _ _).mp hab
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨ha, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hb)⟩
      · obtain ⟨ha, hc⟩ := (XBOOLE_0.def4 _ _ _).mp hac
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨ha, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hc)⟩⟩
  have hmiss' : XBOOLE_0.misses (A ∩ B) (A ∩ C) := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
    obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact (XBOOLE_0.empty_iff x).mp
      (hmiss ▸ (XBOOLE_0.def4 B C x).mpr ⟨((XBOOLE_0.def4 _ _ _).mp h1).2, ((XBOOLE_0.def4 _ _ _).mp h2).2⟩)
  rw [hdist, hP.2.2.2.1 _ _ (PROB_1.th19 hSi hA hB) (PROB_1.th19 hSi hA hC) hmiss',
      hAB, hAC, hP.2.2.2.1 B C hB hC hmiss,
      XCMPLX_1.th8 (prob_isComplex hP hA) (prob_isComplex hP hB) (prob_isComplex hP hC)]

/-- PROB_2:28: A, B independent ∧ P.A < 1 ∧ P.B < 1 → P.(A ∪ B) < 1. -/
theorem th28 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hind : areIndependent2 P A B)
    (hA1 : FUNCT_1.apply P A <ᵉ FUNCT_3.one) (hB1 : FUNCT_1.apply P B <ᵉ FUNCT_3.one) :
    FUNCT_1.apply P (A ∪ B) <ᵉ FUNCT_3.one := by
  have hAc := (th17 hSi hP hA).mp hA1
  have hBc := (th17 hSi hP hB).mp hB1
  have h26 := th26 hSi hP hA hB hind
  have hprod : (∅ : TarskiSet.{u}) <ᵉ
      FUNCT_1.apply P ((PROB_1.topEvent Omega Sigma \ A) ∩ (PROB_1.topEvent Omega Sigma \ B)) := by
    rw [h26]
    exact XREAL_1.th129 (prob_isReal hP (PROB_1.th20 hSi hA)) (prob_isReal hP (PROB_1.th20 hSi hB)) hAc hBc
  have hdm : (PROB_1.topEvent Omega Sigma \ A) ∩ (PROB_1.topEvent Omega Sigma \ B) =
      PROB_1.topEvent Omega Sigma \ (A ∪ B) := XBOOLE_0.eq_iff_subset.mpr ⟨
    fun x hx => by
      obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      obtain ⟨hxO, hna⟩ := (XBOOLE_0.def5 _ _ _).mp h1
      obtain ⟨_, hnb⟩ := (XBOOLE_0.def5 _ _ _).mp h2
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨hxO, fun h => ((XBOOLE_0.def3 _ _ _).mp h).elim hna hnb⟩,
    fun x hx => by
      obtain ⟨hxO, hnu⟩ := (XBOOLE_0.def5 _ _ _).mp hx
      exact (XBOOLE_0.def4 _ _ _).mpr
        ⟨(XBOOLE_0.def5 _ _ _).mpr ⟨hxO, fun ha => hnu ((XBOOLE_0.def3 _ _ _).mpr (Or.inl ha))⟩,
         (XBOOLE_0.def5 _ _ _).mpr ⟨hxO, fun hb => hnu ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hb))⟩⟩⟩
  rw [hdm] at hprod
  exact (th17 hSi hP (PROB_1.th21 hSi hA hB)).mpr hprod

/-! ## Conditional Probability P.|.B (Def6, Th29-Th39) -/

/-- PROB_2:def 6 (Def6): conditional probability P.|.B (A ↦ P.(A ∩ B) / P.B). -/
noncomputable def condProb (Sigma P B : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda Sigma (fun A => FUNCT_1.apply P (A ∩ B) /ᶜ FUNCT_1.apply P B))

/-- PROB_2:def 6 characterization. -/
theorem def6 {Sigma P B A : TarskiSet.{u}} (hA : PROB_1.isEvent Sigma A) :
    FUNCT_1.apply (condProb Sigma P B) A = FUNCT_1.apply P (A ∩ B) /ᶜ FUNCT_1.apply P B :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda Sigma
    (fun A => FUNCT_1.apply P (A ∩ B) /ᶜ FUNCT_1.apply P B))).2.2 A hA

/-- PROB_2:def 6 coherence: when 0 < P.B, P.|.B is a Probability of Sigma. -/
theorem condProb_isProbability {Omega Sigma P B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hB : PROB_1.isEvent Sigma B) (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B) :
    PROB_1.isProbability Omega Sigma (condProb Sigma P B) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda Sigma
    (fun A => FUNCT_1.apply P (A ∩ B) /ᶜ FUNCT_1.apply P B))
  have hPB := prob_isReal hP hB
  have hPBc := XREAL_0.real_isComplex hPB
  have hPB0 : FUNCT_1.apply P B ≠ (∅ : TarskiSet.{u}) := fun h => hBpos.2 h.symm
  have hfn : FUNCT_2.isFunctionOf (condProb Sigma P B) Sigma NUMBERS.REAL := by
    refine ⟨⟨hspec.1, fun z hz => ?_⟩, fun _ => hspec.2.1, fun h0 => (REAL_nonempty h0).elim⟩
    obtain ⟨A, y, rfl⟩ := hspec.1.1 z hz
    obtain ⟨hA, hy⟩ := (FUNCT_1.th1 hspec.1.2).mp hz
    have hAS : PROB_1.isEvent Sigma A := hspec.2.1 ▸ hA
    refine ZFMISC_1.th87.mpr ⟨hAS, ?_⟩
    rw [hy, hspec.2.2 A hAS]
    exact XREAL_0.div_isReal (prob_isReal hP (PROB_1.th19 hSi hAS hB)) hPB
  refine ⟨hfn, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [def6 hA]
    have hPAB := prob_isReal hP (PROB_1.th19 hSi hA hB)
    have hge := XREAL_1.th72 hPAB zero_isReal hPB hBpos.1 (hP.2.1 _ (PROB_1.th19 hSi hA hB))
    rwa [real_zero_div hPB] at hge
  · rw [def6 (PROB_1.th23 hSi)]
    have hBO : B ⊆ Omega := (ZFMISC_1.def1 Omega B).mp (hSi.1 B hB)
    rw [XBOOLE_0.inter_comm Omega B, XBOOLE_1.th28 hBO, XCMPLX_1.th60 hPBc hPB0]
  · intro A C hA hC hmiss
    rw [def6 (PROB_1.th21 hSi hA hC), def6 hA, def6 hC]
    have hdist : (A ∪ C) ∩ B = (A ∩ B) ∪ (C ∩ B) := XBOOLE_0.eq_iff_subset.mpr ⟨
      fun x hx => by
        obtain ⟨hac, hb⟩ := (XBOOLE_0.def4 _ _ _).mp hx
        rcases (XBOOLE_0.def3 _ _ _).mp hac with ha | hc
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨ha, hb⟩))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨hc, hb⟩)),
      fun x hx => by
        rcases (XBOOLE_0.def3 _ _ _).mp hx with hab | hcb
        · obtain ⟨ha, hb⟩ := (XBOOLE_0.def4 _ _ _).mp hab
          exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl ha), hb⟩
        · obtain ⟨hc, hb⟩ := (XBOOLE_0.def4 _ _ _).mp hcb
          exact (XBOOLE_0.def4 _ _ _).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr hc), hb⟩⟩
    have hmiss' : XBOOLE_0.misses (A ∩ B) (C ∩ B) := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
      obtain ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      exact (XBOOLE_0.empty_iff x).mp
        (hmiss ▸ (XBOOLE_0.def4 A C x).mpr ⟨((XBOOLE_0.def4 _ _ _).mp h1).1, ((XBOOLE_0.def4 _ _ _).mp h2).1⟩)
    rw [hdist, hP.2.2.2.1 _ _ (PROB_1.th19 hSi hA hB) (PROB_1.th19 hSi hC hB) hmiss']
    exact (XCMPLX_1.th62 (prob_isComplex hP (PROB_1.th19 hSi hA hB))
      (prob_isComplex hP (PROB_1.th19 hSi hC hB)) hPBc).symm
  · intro ASeq hAS hna
    obtain ⟨BSeq, hBS, hBeq⟩ := th3 hSi hAS hB
    have hBna := th4 hna hBeq
    obtain ⟨hBconv, hBlim⟩ := hP.2.2.2.2 BSeq hBS hBna
    have hPBseq := PROB_1.th29 hBS hP.1
    have hcpseq := PROB_1.th29 hAS hfn
    have hAf := FUNCT_2.functionOf_isFunction hAS.1
    have hBf := FUNCT_2.functionOf_isFunction hBS.1
    have hPf := FUNCT_2.functionOf_isFunction hP.1
    have hcf := FUNCT_2.functionOf_isFunction hfn
    -- Show condProb * ASeq = (1 / P.B) (#) (P * BSeq)
    have hinvR : XREAL_0.isReal (FUNCT_3.one /ᶜ FUNCT_1.apply P B) := XREAL_0.div_isReal one_isReal hPB
    have hsmul_eq : RELAT_1.comp ASeq (condProb Sigma P B) =
        VALUED_1.smul (FUNCT_3.one /ᶜ FUNCT_1.apply P B) (RELAT_1.comp BSeq P) := by
      have hsf := FUNCT_2.functionOf_isFunction hcpseq
      have hsmf := VALUED_1.smul_isFunction (FUNCT_3.one /ᶜ FUNCT_1.apply P B) (RELAT_1.comp BSeq P)
      have hdom1 : RELAT_1.dom (RELAT_1.comp ASeq (condProb Sigma P B)) = NUMBERS.NAT := hcpseq.2.1 REAL_nonempty
      have hdom2 : RELAT_1.dom (VALUED_1.smul (FUNCT_3.one /ᶜ FUNCT_1.apply P B) (RELAT_1.comp BSeq P)) = NUMBERS.NAT := by
        rw [VALUED_1.def5_dom, hPBseq.2.1 REAL_nonempty]
      refine FUNCT_1.th2 hsf hsmf (hdom1.trans hdom2.symm) fun n hn => ?_
      have hnN : n ∈ NUMBERS.NAT := hdom1 ▸ hn
      have hnB : n ∈ RELAT_1.dom (RELAT_1.comp BSeq P) := (hPBseq.2.1 REAL_nonempty).symm ▸ hnN
      rw [FUNCT_1.th13 hAf.2 hcf.2 ((setSeq_dom hAS.1).symm ▸ hnN),
          def6 ((PROB_1.th25 hAS.1).mp hAS n hnN),
          VALUED_1.def5_apply ((VALUED_1.def5_dom _ _).symm ▸ hnB),
          FUNCT_1.th13 hBf.2 hPf.2 ((setSeq_dom hBS.1).symm ▸ hnN),
          hBeq n hnN,
          XCMPLX_0.mul_comm (XREAL_0.real_isComplex hinvR) (prob_isComplex hP (PROB_1.th19 hSi ((PROB_1.th25 hAS.1).mp hAS n hnN) hB)),
          XCMPLX_1.th99 (prob_isComplex hP (PROB_1.th19 hSi ((PROB_1.th25 hAS.1).mp hAS n hnN) hB)) hPBc]
    rw [hsmul_eq]
    refine ⟨SEQ_2.th7 hinvR hPBseq hBconv, ?_⟩
    have hIE : PROB_1.isEvent Sigma (PROB_1.Intersection Omega ASeq) := atIntersection_isEvent hSi hAS
    have hIEB : PROB_1.isEvent Sigma (PROB_1.Intersection Omega ASeq ∩ B) := PROB_1.th19 hSi hIE hB
    rw [SEQ_2.th8 hinvR hPBseq hBconv, hBlim, ← th5 hAS.1 hBS.1 hBeq, def6 hIE,
        XCMPLX_0.mul_comm (XREAL_0.real_isComplex hinvR) (prob_isComplex hP hIEB),
        XCMPLX_1.th99 (prob_isComplex hP hIEB) hPBc]

/-- PROB_2:29 (Th29): 0 < P.B → P.(A ∩ B) = (P.|.B).A * P.B. -/
theorem th29 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B) :
    FUNCT_1.apply P (A ∩ B) = FUNCT_1.apply (condProb Sigma P B) A *ᶜ FUNCT_1.apply P B := by
  rw [def6 hA]
  exact (XCMPLX_1.th87 (prob_isComplex hP (PROB_1.th19 hSi hA hB)) (prob_isComplex hP hB)
    (fun h => hBpos.2 h.symm)).symm

/-- PROB_2:30: 0 < P.(A ∩ B) → P.(A ∩ B ∩ C) = P.A * (P.|.A).B * (P.|.(A ∩ B)).C. -/
theorem th30 {Omega Sigma P A B C : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B) (hC : PROB_1.isEvent Sigma C)
    (hpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P (A ∩ B)) :
    FUNCT_1.apply P ((A ∩ B) ∩ C) =
      FUNCT_1.apply P A *ᶜ FUNCT_1.apply (condProb Sigma P A) B *ᶜ
        FUNCT_1.apply (condProb Sigma P (A ∩ B)) C := by
  have hAB := PROB_1.th19 hSi hA hB
  have hApos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A := by
    have hle := (th13 hSi hP hA hB).2
    refine ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal zero_isReal)
      (XREAL_0.real_isExtReal (prob_isReal hP hAB)) (XREAL_0.real_isExtReal (prob_isReal hP hA))
      hpos.1 hle, fun h => hpos.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal zero_isReal)
        (XREAL_0.real_isExtReal (prob_isReal hP hAB)) hpos.1 (h ▸ hle))⟩
  have h1 := th29 hSi hP hC hAB hpos
  have h2 := th29 hSi hP hB hA hApos
  rw [XBOOLE_0.inter_comm C (A ∩ B)] at h1
  rw [XBOOLE_0.inter_comm B A] at h2
  rw [h1, h2, XCMPLX_0.mul_comm (prob_isComplex hP hA)
    (XREAL_0.real_isComplex (prob_isReal (condProb_isProbability hSi hP hA hApos) hB)),
    XCMPLX_0.mul_comm (XREAL_0.real_isComplex (prob_isReal (condProb_isProbability hSi hP hAB hpos) hC))
      (XCMPLX_0.mul_isComplex (XREAL_0.real_isComplex (prob_isReal (condProb_isProbability hSi hP hA hApos) hB)) (prob_isComplex hP hA))]

/-- PROB_2:31 (Th31, Law of Total Probability for 2 events):
C = Omega \ B ∧ 0 < P.B ∧ 0 < P.C → P.A = (P.|.B).A * P.B + (P.|.C).A * P.C. -/
theorem th31 {Omega Sigma P A B C : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hC : C = Omega \ B)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B)
    (hCpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P C) :
    FUNCT_1.apply P A =
      FUNCT_1.apply (condProb Sigma P B) A *ᶜ FUNCT_1.apply P B +ᶜ
      FUNCT_1.apply (condProb Sigma P C) A *ᶜ FUNCT_1.apply P C := by
  have hCe : PROB_1.isEvent Sigma C := hC ▸ PROB_1.th20 hSi hB
  rw [← th29 hSi hP hA hB hBpos, ← th29 hSi hP hA hCe hCpos]
  exact th14 hSi hP hA hB hC

/-- PROB_2:32 (Th32, Law of Total Probability for 3 events). -/
theorem th32 {Omega Sigma P A A1 A2 A3 : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A)
    (hA1 : PROB_1.isEvent Sigma A1) (hA2 : PROB_1.isEvent Sigma A2)
    (hmiss : XBOOLE_0.misses A1 A2) (hA3 : A3 = Omega \ (A1 ∪ A2))
    (h1 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A1)
    (h2 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A2)
    (h3 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A3) :
    FUNCT_1.apply P A =
      (FUNCT_1.apply (condProb Sigma P A1) A *ᶜ FUNCT_1.apply P A1 +ᶜ
       FUNCT_1.apply (condProb Sigma P A2) A *ᶜ FUNCT_1.apply P A2) +ᶜ
      FUNCT_1.apply (condProb Sigma P A3) A *ᶜ FUNCT_1.apply P A3 := by
  have hA3e : PROB_1.isEvent Sigma A3 := hA3 ▸ PROB_1.th20 hSi (PROB_1.th21 hSi hA1 hA2)
  rw [← th29 hSi hP hA hA1 h1, ← th29 hSi hP hA hA2 h2, ← th29 hSi hP hA hA3e h3]
  have h14 := th14 hSi hP hA (PROB_1.th21 hSi hA1 hA2) hA3
  have hdist : A ∩ (A1 ∪ A2) = (A ∩ A1) ∪ (A ∩ A2) := XBOOLE_0.eq_iff_subset.mpr ⟨
    fun x hx => by
      obtain ⟨ha, h12⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      rcases (XBOOLE_0.def3 _ _ _).mp h12 with h | h
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨ha, h⟩))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨ha, h⟩)),
    fun x hx => by
      rcases (XBOOLE_0.def3 _ _ _).mp hx with h | h
      · obtain ⟨ha, h'⟩ := (XBOOLE_0.def4 _ _ _).mp h
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨ha, (XBOOLE_0.def3 _ _ _).mpr (Or.inl h')⟩
      · obtain ⟨ha, h'⟩ := (XBOOLE_0.def4 _ _ _).mp h
        exact (XBOOLE_0.def4 _ _ _).mpr ⟨ha, (XBOOLE_0.def3 _ _ _).mpr (Or.inr h')⟩⟩
  have hmiss' : XBOOLE_0.misses (A ∩ A1) (A ∩ A2) := XBOOLE_0.empty_eq fun ⟨x, hx⟩ => by
    obtain ⟨p1, p2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact (XBOOLE_0.empty_iff x).mp
      (hmiss ▸ (XBOOLE_0.def4 A1 A2 x).mpr ⟨((XBOOLE_0.def4 _ _ _).mp p1).2, ((XBOOLE_0.def4 _ _ _).mp p2).2⟩)
  rw [h14, hdist, hP.2.2.2.1 _ _ (PROB_1.th19 hSi hA hA1) (PROB_1.th19 hSi hA hA2) hmiss']

/-- PROB_2:33: 0 < P.B → ((P.|.B).A = P.A ↔ A, B are_independent_respect_to P). -/
theorem th33 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B) :
    FUNCT_1.apply (condProb Sigma P B) A = FUNCT_1.apply P A ↔ areIndependent2 P A B := by
  have hPB0 : FUNCT_1.apply P B ≠ (∅ : TarskiSet.{u}) := fun h => hBpos.2 h.symm
  constructor
  · intro h
    unfold areIndependent2
    rw [th29 hSi hP hA hB hBpos, h]
  · intro h
    unfold areIndependent2 at h
    rw [def6 hA, h, ← XCMPLX_1.th89 (prob_isComplex hP hA) (prob_isComplex hP hB) hPB0]

/-- PROB_2:34: 0 < P.B ∧ P.B < 1 ∧ (P.|.B).A = (P.|.(Omega \ B)).A → A, B independent. -/
theorem th34 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B)
    (hB1 : FUNCT_1.apply P B <ᵉ FUNCT_3.one)
    (heq : FUNCT_1.apply (condProb Sigma P B) A =
      FUNCT_1.apply (condProb Sigma P (PROB_1.topEvent Omega Sigma \ B)) A) :
    areIndependent2 P A B := by
  have hBcpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P (PROB_1.topEvent Omega Sigma \ B) :=
    (th17 hSi hP hB).mp hB1
  have htot := th31 hSi hP hA hB (C := PROB_1.topEvent Omega Sigma \ B) rfl hBpos hBcpos
  rw [← heq] at htot
  have hcp := condProb_isProbability hSi hP hB hBpos
  have h31 := PROB_1.th31 hSi hP hB
  unfold PROB_1.topEvent at h31 htot
  rw [← XCMPLX_1.th8 (prob_isComplex hcp hA) (prob_isComplex hP hB) (prob_isComplex hP (PROB_1.th20 hSi hB)),
      XCMPLX_0.add_comm (prob_isComplex hP hB) (prob_isComplex hP (PROB_1.th20 hSi hB)),
      h31, real_mul_one (prob_isReal hcp hA)] at htot
  exact (th33 hSi hP hA hB hBpos).mp htot.symm

/-- PROB_2:35: 0 < P.B → (P.A + P.B - 1) / P.B ≤ (P.|.B).A. -/
theorem th35 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B) :
    ((FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) -ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply P B ≤ᵉ
      FUNCT_1.apply (condProb Sigma P B) A := by
  rw [def6 hA]
  exact XREAL_1.th72 (prob_isReal hP (PROB_1.th19 hSi hA hB))
    (XREAL_0.sub_isReal (XREAL_0.add_isReal (prob_isReal hP hA) (prob_isReal hP hB)) one_isReal)
    (prob_isReal hP hB) hBpos.1 (th15 hSi hP hA hB)

/-- PROB_2:36 (Th36, Bayes' rule): 0 < P.A ∧ 0 < P.B → (P.|.B).A = (P.|.A).B * P.A / P.B. -/
theorem th36 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hApos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A)
    (_hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B) :
    FUNCT_1.apply (condProb Sigma P B) A =
      (FUNCT_1.apply (condProb Sigma P A) B *ᶜ FUNCT_1.apply P A) /ᶜ FUNCT_1.apply P B := by
  rw [def6 hA, ← th29 hSi hP hB hA hApos, XBOOLE_0.inter_comm]

/-- PROB_2:37 (Bayes' Theorem for Two Events). -/
theorem th37 {Omega Sigma P B A1 A2 : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hB : PROB_1.isEvent Sigma B) (hA1 : PROB_1.isEvent Sigma A1)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B)
    (hA2 : A2 = Omega \ A1)
    (h1 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A1)
    (h2 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A2) :
    FUNCT_1.apply (condProb Sigma P B) A1 =
      (FUNCT_1.apply (condProb Sigma P A1) B *ᶜ FUNCT_1.apply P A1) /ᶜ
      (FUNCT_1.apply (condProb Sigma P A1) B *ᶜ FUNCT_1.apply P A1 +ᶜ
       FUNCT_1.apply (condProb Sigma P A2) B *ᶜ FUNCT_1.apply P A2) ∧
    FUNCT_1.apply (condProb Sigma P B) A2 =
      (FUNCT_1.apply (condProb Sigma P A2) B *ᶜ FUNCT_1.apply P A2) /ᶜ
      (FUNCT_1.apply (condProb Sigma P A1) B *ᶜ FUNCT_1.apply P A1 +ᶜ
       FUNCT_1.apply (condProb Sigma P A2) B *ᶜ FUNCT_1.apply P A2) := by
  have hA2e : PROB_1.isEvent Sigma A2 := hA2 ▸ PROB_1.th20 hSi hA1
  have htot := th31 hSi hP hB hA1 hA2 h1 h2
  exact ⟨by rw [← htot]; exact th36 hSi hP hA1 hB h1 hBpos,
         by rw [← htot]; exact th36 hSi hP hA2e hB h2 hBpos⟩

/-- PROB_2:38 (Bayes' Theorem for Three Events). -/
theorem th38 {Omega Sigma P B A1 A2 A3 : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hB : PROB_1.isEvent Sigma B)
    (hA1 : PROB_1.isEvent Sigma A1) (hA2 : PROB_1.isEvent Sigma A2)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B)
    (h1 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A1)
    (h2 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A2)
    (h3 : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P A3)
    (hmiss : XBOOLE_0.misses A1 A2) (hA3 : A3 = Omega \ (A1 ∪ A2)) :
    FUNCT_1.apply (condProb Sigma P B) A1 =
      (FUNCT_1.apply (condProb Sigma P A1) B *ᶜ FUNCT_1.apply P A1) /ᶜ
      ((FUNCT_1.apply (condProb Sigma P A1) B *ᶜ FUNCT_1.apply P A1 +ᶜ
        FUNCT_1.apply (condProb Sigma P A2) B *ᶜ FUNCT_1.apply P A2) +ᶜ
       FUNCT_1.apply (condProb Sigma P A3) B *ᶜ FUNCT_1.apply P A3) ∧
    FUNCT_1.apply (condProb Sigma P B) A2 =
      (FUNCT_1.apply (condProb Sigma P A2) B *ᶜ FUNCT_1.apply P A2) /ᶜ
      ((FUNCT_1.apply (condProb Sigma P A1) B *ᶜ FUNCT_1.apply P A1 +ᶜ
        FUNCT_1.apply (condProb Sigma P A2) B *ᶜ FUNCT_1.apply P A2) +ᶜ
       FUNCT_1.apply (condProb Sigma P A3) B *ᶜ FUNCT_1.apply P A3) ∧
    FUNCT_1.apply (condProb Sigma P B) A3 =
      (FUNCT_1.apply (condProb Sigma P A3) B *ᶜ FUNCT_1.apply P A3) /ᶜ
      ((FUNCT_1.apply (condProb Sigma P A1) B *ᶜ FUNCT_1.apply P A1 +ᶜ
        FUNCT_1.apply (condProb Sigma P A2) B *ᶜ FUNCT_1.apply P A2) +ᶜ
       FUNCT_1.apply (condProb Sigma P A3) B *ᶜ FUNCT_1.apply P A3) := by
  have hA3e : PROB_1.isEvent Sigma A3 := hA3 ▸ PROB_1.th20 hSi (PROB_1.th21 hSi hA1 hA2)
  have htot := th32 hSi hP hB hA1 hA2 hmiss hA3 h1 h2 h3
  exact ⟨by rw [← htot]; exact th36 hSi hP hA1 hB h1 hBpos,
         by rw [← htot]; exact th36 hSi hP hA2 hB h2 hBpos,
         by rw [← htot]; exact th36 hSi hP hA3e hB h3 hBpos⟩

/-- PROB_2:39: 0 < P.B → 1 - P.([#] Sigma \ A) / P.B ≤ (P.|.B).A. -/
theorem th39 {Omega Sigma P A B : TarskiSet.{u}}
    (hSi : PROB_1.isSigmaField Omega Sigma) (hP : PROB_1.isProbability Omega Sigma P)
    (hA : PROB_1.isEvent Sigma A) (hB : PROB_1.isEvent Sigma B)
    (hBpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply P B) :
    FUNCT_3.one -ᶜ FUNCT_1.apply P (PROB_1.topEvent Omega Sigma \ A) /ᶜ FUNCT_1.apply P B ≤ᵉ
      FUNCT_1.apply (condProb Sigma P B) A := by
  have hPB0 : FUNCT_1.apply P B ≠ (∅ : TarskiSet.{u}) := fun h => hBpos.2 h.symm
  have hPB := prob_isComplex hP hB
  have hPA := prob_isComplex hP hA
  have hPAc := prob_isComplex hP (PROB_1.th20 hSi hA)
  have h35 := th35 hSi hP hA hB hBpos
  have heq : FUNCT_3.one -ᶜ FUNCT_1.apply P (PROB_1.topEvent Omega Sigma \ A) /ᶜ FUNCT_1.apply P B =
      ((FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) -ᶜ FUNCT_3.one) /ᶜ FUNCT_1.apply P B := by
    have h32 := PROB_1.th32 hSi hP hA
    unfold PROB_1.topEvent at h32 ⊢
    have h1eq : FUNCT_3.one -ᶜ FUNCT_1.apply P (Omega \ A) /ᶜ FUNCT_1.apply P B =
        (FUNCT_1.apply P B -ᶜ FUNCT_1.apply P (Omega \ A)) /ᶜ FUNCT_1.apply P B := by
      rw [← XCMPLX_1.th120 hPB hPAc hPB, XCMPLX_1.th60 hPB hPB0]
    rw [h1eq, h32]
    -- P.B - (1 - P.A) = P.A + P.B - 1
    have hnum : FUNCT_1.apply P B -ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P A) =
        (FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) -ᶜ FUNCT_3.one := by
      have hL := XCMPLX_0.sub_isComplex hPB (XCMPLX_0.sub_isComplex one_isComplex hPA)
      have hR := XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex hPA hPB) one_isComplex
      have h1a := XCMPLX_0.sub_isComplex one_isComplex hPA
      have hkey : (FUNCT_1.apply P B -ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P A)) +ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P A) =
          ((FUNCT_1.apply P A +ᶜ FUNCT_1.apply P B) -ᶜ FUNCT_3.one) +ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P A) := by
        rw [← XCMPLX_1.th27 hPB h1a]
        -- RHS: ((a + b) - 1) + (1 - a) = (a + b - 1 + 1) - a = (a + b) - a = b
        rw [XCMPLX_0.add_comm hR h1a,
            ← XCMPLX_1.th29 one_isComplex hR hPA,
            XCMPLX_0.add_comm one_isComplex hR,
            ← XCMPLX_1.th27 (XCMPLX_0.add_isComplex hPA hPB) one_isComplex,
            XCMPLX_0.add_comm hPA hPB, ← XCMPLX_1.th26 hPB hPA]
      have hsub := congrArg (fun z => z -ᶜ (FUNCT_3.one -ᶜ FUNCT_1.apply P A)) hkey
      rwa [← XCMPLX_1.th26 hL h1a, ← XCMPLX_1.th26 hR h1a] at hsub
    rw [hnum]
  rwa [heq]

end PROB_2
