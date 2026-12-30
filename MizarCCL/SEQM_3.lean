module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.PBOOLE
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3

/-!
# SEQM_3 — Monotone Real Sequences. Subsequences

Mizar Mathematical Library article SEQM_3 (index 101).
Translates all 46 theorems (th1-th46, 0 canceled), the isMonotone attribute (def5),
and all 9 redefinitions (def1-def4, def6-def9, def10), plus cluster registrations.
-/

@[expose] public section

namespace SEQM_3

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local postfix:80 "⁻¹ᶜ" => XCMPLX_0.inv
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private arithmetic and sequence helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := NUMBERS.zero_mem_NAT

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem nat_mem_NAT {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : n ∈ NUMBERS.NAT :=
  (ORDINAL1.def12 n).mp hn

private theorem mem_NAT_isNatural {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n (nat_mem_NAT hn)

private theorem nat_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XCMPLX_0.isComplex n :=
  XREAL_0.real_isComplex (nat_isReal hn)

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XREAL_0.real_isExtReal (nat_isReal hn)

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal zero_isNatural
private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := XREAL_0.real_isComplex zero_isReal
private theorem zero_isExtReal : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) := XREAL_0.real_isExtReal zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_isNatural
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := XREAL_0.real_isComplex one_isReal
private theorem one_isExtReal : XXREAL_0.isExtReal (FUNCT_3.one : TarskiSet.{u}) := XREAL_0.real_isExtReal one_isReal

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0.symm ▸ hmem)

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ := fun h =>
  (XBOOLE_0.empty_iff ∅).mp (h ▸ zero_isReal)

private theorem NAT_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ := fun h =>
  (XBOOLE_0.empty_iff ∅).mp (h ▸ NUMBERS.zero_mem_NAT)

private theorem rC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem rE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem neg_zero_c : -ᶜ (∅ : TarskiSet.{u}) = ∅ :=
  XCMPLX_1.th3 zero_isComplex (XCMPLX_0.neg_isComplex zero_isComplex) (XCMPLX_0.def6 zero_isComplex).symm

private theorem add_zero_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : x +ᶜ ∅ = x := by
  have h := XCMPLX_1.th17 hx hx
  have h0 : x -ᶜ x = ∅ := by rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 hx
  rw [h0, XCMPLX_0.def8, neg_zero_c] at h
  exact h.symm

private theorem zero_add_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : ∅ +ᶜ x = x := by
  rw [XCMPLX_0.add_comm zero_isComplex hx]; exact add_zero_c hx

private theorem zero_mul_c {x : TarskiSet.{u}} (hx : XCMPLX_0.isComplex x) : (∅ : TarskiSet.{u}) *ᶜ x = ∅ := by
  have h := XCMPLX_1.th8 hx zero_isComplex zero_isComplex
  rw [add_zero_c zero_isComplex, XCMPLX_0.mul_comm hx zero_isComplex] at h
  have hc := XCMPLX_0.mul_isComplex zero_isComplex hx
  have hsub : ((∅ : TarskiSet.{u}) *ᶜ x +ᶜ (∅ : TarskiSet.{u}) *ᶜ x) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ x) =
      ((∅ : TarskiSet.{u}) *ᶜ x) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ x) := by rw [← h]
  rw [← XCMPLX_1.th26 hc hc, XCMPLX_0.def8, XCMPLX_0.def6 hc] at hsub
  exact hsub

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (rE ha) (rE hb) (rE hc) h1 h2

private theorem le_antisymm_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (rE ha) (rE hb) h1 h2

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1 h2.1, fun heq => h2.2 (le_antisymm_r hb hc h2.1 (heq ▸ h1))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2, fun heq => h1.2 (le_antisymm_r ha hb h1.1 (heq.symm ▸ h2))⟩

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le_r ha hb hc h1 h2.1

private theorem not_lt_of_le_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : a ≤ᵉ b) : ¬ b <ᵉ a := fun hlt =>
  hlt.2 (le_antisymm_r hb ha hlt.1 h)

private theorem le_or_lt_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : a ≤ᵉ b ∨ b <ᵉ a := by
  rcases XXREAL_0.le_connected (rE ha) (rE hb) with h | h
  · exact Or.inl h
  · by_cases heq : b = a
    · subst heq; exact Or.inl (XXREAL_0.le_refl (rE ha))
    · exact Or.inr ⟨h, heq⟩

private theorem lt_succ_nat {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n <ᵉ (n +ᶜ FUNCT_3.one) :=
  XREAL_1.th29 one_isReal (nat_isReal hn) zero_lt_one

private theorem nat_succ_le_of_lt {n m : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hm : ORDINAL1.isNatural m) (h : n <ᵉ m) : (n +ᶜ FUNCT_3.one) ≤ᵉ m := by
  rcases le_or_lt_r (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) (nat_isReal hm) with hle | hlt
  · exact hle
  · exact (not_lt_of_le_r (nat_isReal hm) (nat_isReal hn) ((NAT_1.th13 hm hn).mp hlt) h).elim

private theorem nat_one_le_of_ne_zero {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (h : n ≠ ∅) :
    FUNCT_3.one ≤ᵉ n := by
  rcases le_or_lt_r one_isReal (nat_isReal hn) with hle | hlt
  · exact hle
  · exact (h (NAT_1.th14 hn hlt)).elim

private theorem realSeq_apply_isReal {seq n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    XREAL_0.isReal (FUNCT_1.apply seq n) :=
  SEQ_1.isRealSequence_apply_isReal hs

private theorem realSeq_apply_isComplex {seq n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    XCMPLX_0.isComplex (FUNCT_1.apply seq n) :=
  rC (realSeq_apply_isReal hs)

private theorem realSeq_apply_isExtReal {seq n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    XXREAL_0.isExtReal (FUNCT_1.apply seq n) :=
  rE (realSeq_apply_isReal hs)

private theorem fadd_apply {s1 s2 n : TarskiSet.{u}} (h1 : SEQ_1.isRealSequence s1)
    (h2 : SEQ_1.isRealSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fadd s1 s2) n = FUNCT_1.apply s1 n +ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def1_apply (SEQ_1.isRealSequence_dom (SEQ_1.fadd_isRealSequence h1 h2) ▸ hn)

private theorem fneg_apply {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (_hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fneg s) n = -ᶜ FUNCT_1.apply s n :=
  (VALUED_1.th8 (SEQ_1.isRealSequence_isFunction hs) (SEQ_1.isRealSequence_isComplexValued hs)).2 n

private theorem fsub_apply {s1 s2 n : TarskiSet.{u}} (h1 : SEQ_1.isRealSequence s1)
    (h2 : SEQ_1.isRealSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fsub s1 s2) n = FUNCT_1.apply s1 n -ᶜ FUNCT_1.apply s2 n := by
  change FUNCT_1.apply (VALUED_1.fadd s1 (VALUED_1.fneg s2)) n = _
  rw [fadd_apply h1 (SEQ_1.fneg_isRealSequence h2) hn, fneg_apply h2 hn, XCMPLX_0.def8]

private theorem finv_apply {s n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.finv s) n = (FUNCT_1.apply s n)⁻¹ᶜ :=
  VALUED_1.def7_apply (SEQ_1.isRealSequence_dom (SEQ_1.finv_isRealSequence hs) ▸ hn)

private theorem fmul_apply {s1 s2 n : TarskiSet.{u}} (h1 : SEQ_1.isRealSequence s1)
    (h2 : SEQ_1.isRealSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fmul s1 s2) n = FUNCT_1.apply s1 n *ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def4_apply (SEQ_1.isRealSequence_dom (SEQ_1.fmul_isRealSequence h1 h2) ▸ hn)

private theorem fdiv_apply {s1 s2 n : TarskiSet.{u}} (h1 : SEQ_1.isRealSequence s1)
    (h2 : SEQ_1.isRealSequence s2) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fdiv s1 s2) n = FUNCT_1.apply s1 n /ᶜ FUNCT_1.apply s2 n := by
  change FUNCT_1.apply (VALUED_1.fmul s1 (VALUED_1.finv s2)) n = _
  rw [fmul_apply h1 (SEQ_1.finv_isRealSequence h2) hn, finv_apply h2 hn, XCMPLX_0.def9]

private theorem smul_apply {r s n : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.smul r s) n = r *ᶜ FUNCT_1.apply s n :=
  VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.smul_isRealSequence hr hs) ▸ hn)

private theorem fabs_apply {s n : TarskiSet.{u}} :
    FUNCT_1.apply (VALUED_1.fabs s) n = COMPLEX1.cabs (FUNCT_1.apply s n) :=
  VALUED_1.th18 s n

private theorem realSeq_eq {s1 s2 : TarskiSet.{u}} (h1 : SEQ_1.isRealSequence s1)
    (h2 : SEQ_1.isRealSequence s2)
    (h : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = FUNCT_1.apply s2 n) : s1 = s2 :=
  FUNCT_1.th2 (SEQ_1.isRealSequence_isFunction h1) (SEQ_1.isRealSequence_isFunction h2)
    ((SEQ_1.isRealSequence_dom h1).trans (SEQ_1.isRealSequence_dom h2).symm)
    (fun x hx => h x (SEQ_1.isRealSequence_dom h1 ▸ hx))

private theorem shift_isRealSequence {s k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s)
    (hk : ORDINAL1.isNatural k) : SEQ_1.isRealSequence (NAT_1.shift s k) :=
  NAT_1.shift_isSequence REAL_nonempty hs hk

/-! ## Redefinitions Def1-Def4 and Def5 (isMonotone) -/

/-- SEQM_3:def 1 — Redefinition of isIncreasing for NAT-defined REAL-valued functions. -/
theorem def1 {f : TarskiSet.{u}} (hdom : RELAT_1.dom f ⊆ NUMBERS.NAT) :
    VALUED_0.isIncreasing f ↔
      ∀ m n, m ∈ NUMBERS.NAT → n ∈ NUMBERS.NAT →
        m ∈ RELAT_1.dom f → n ∈ RELAT_1.dom f → m <ᵉ n →
          FUNCT_1.apply f m <ᵉ FUNCT_1.apply f n := by
  constructor
  · intro h m n hm hn hmd hnd hlt
    exact h m n (nat_isExtReal (mem_NAT_isNatural hm)) (nat_isExtReal (mem_NAT_isNatural hn)) hmd hnd hlt
  · intro h e1 e2 _ _ h1 h2 hlt
    exact h e1 e2 (hdom e1 h1) (hdom e2 h2) h1 h2 hlt

/-- SEQM_3:def 2 — Redefinition of isDecreasing for NAT-defined REAL-valued functions. -/
theorem def2 {f : TarskiSet.{u}} (hdom : RELAT_1.dom f ⊆ NUMBERS.NAT) :
    VALUED_0.isDecreasing f ↔
      ∀ m n, m ∈ NUMBERS.NAT → n ∈ NUMBERS.NAT →
        m ∈ RELAT_1.dom f → n ∈ RELAT_1.dom f → m <ᵉ n →
          FUNCT_1.apply f n <ᵉ FUNCT_1.apply f m := by
  constructor
  · intro h m n hm hn hmd hnd hlt
    exact h m n (nat_isExtReal (mem_NAT_isNatural hm)) (nat_isExtReal (mem_NAT_isNatural hn)) hmd hnd hlt
  · intro h e1 e2 _ _ h1 h2 hlt
    exact h e1 e2 (hdom e1 h1) (hdom e2 h2) h1 h2 hlt

/-- SEQM_3:def 3 — Redefinition of isNonDecreasing for NAT-defined REAL-valued functions. -/
theorem def3 {f : TarskiSet.{u}} (hdom : RELAT_1.dom f ⊆ NUMBERS.NAT) :
    VALUED_0.isNonDecreasing f ↔
      ∀ m n, m ∈ NUMBERS.NAT → n ∈ NUMBERS.NAT →
        m ∈ RELAT_1.dom f → n ∈ RELAT_1.dom f → m ≤ᵉ n →
          FUNCT_1.apply f m ≤ᵉ FUNCT_1.apply f n := by
  constructor
  · intro h m n hm hn hmd hnd hle
    exact h m n (nat_isExtReal (mem_NAT_isNatural hm)) (nat_isExtReal (mem_NAT_isNatural hn)) hmd hnd hle
  · intro h e1 e2 _ _ h1 h2 hle
    exact h e1 e2 (hdom e1 h1) (hdom e2 h2) h1 h2 hle

/-- SEQM_3:def 4 — Redefinition of isNonIncreasing for NAT-defined REAL-valued functions. -/
theorem def4 {f : TarskiSet.{u}} (hdom : RELAT_1.dom f ⊆ NUMBERS.NAT) :
    VALUED_0.isNonIncreasing f ↔
      ∀ m n, m ∈ NUMBERS.NAT → n ∈ NUMBERS.NAT →
        m ∈ RELAT_1.dom f → n ∈ RELAT_1.dom f → m ≤ᵉ n →
          FUNCT_1.apply f n ≤ᵉ FUNCT_1.apply f m := by
  constructor
  · intro h m n hm hn hmd hnd hle
    exact h m n (nat_isExtReal (mem_NAT_isNatural hm)) (nat_isExtReal (mem_NAT_isNatural hn)) hmd hnd hle
  · intro h e1 e2 _ _ h1 h2 hle
    exact h e1 e2 (hdom e1 h1) (hdom e2 h2) h1 h2 hle

/-- SEQM_3:def 5 — seq is monotone. -/
def isMonotone (seq : TarskiSet.{u}) : Prop :=
  VALUED_0.isNonDecreasing seq ∨ VALUED_0.isNonIncreasing seq

theorem def5 (seq : TarskiSet.{u}) :
    isMonotone seq ↔ VALUED_0.isNonDecreasing seq ∨ VALUED_0.isNonIncreasing seq := Iff.rfl

/-! ## Step-1 characterizations (Lm6-Lm9) and Theorems Th1-Th12 -/

private theorem inc_of_step {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hstep : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n <ᵉ FUNCT_1.apply seq (n +ᶜ FUNCT_3.one)) :
    ∀ n k, ORDINAL1.isNatural n → ORDINAL1.isNatural k →
      FUNCT_1.apply seq n <ᵉ FUNCT_1.apply seq ((n +ᶜ FUNCT_3.one) +ᶜ k) := by
  intro n k hn hk
  refine NAT_1.sch_NatInd
    (fun j => FUNCT_1.apply seq n <ᵉ FUNCT_1.apply seq ((n +ᶜ FUNCT_3.one) +ᶜ j)) ?_ ?_ k hk
  · rw [add_zero_c (nat_isComplex (NAT_1.add_isNatural hn one_isNatural))]
    exact hstep n (nat_mem_NAT hn)
  · intro j hj ih
    have hnj := NAT_1.add_isNatural (NAT_1.add_isNatural hn one_isNatural) hj
    exact lt_trans_r (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      ih (by rw [XCMPLX_1.th1 (nat_isComplex (NAT_1.add_isNatural hn one_isNatural)) (nat_isComplex hj) one_isComplex]
             exact hstep ((n +ᶜ FUNCT_3.one) +ᶜ j) (nat_mem_NAT hnj))

private theorem dec_of_step {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hstep : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq (n +ᶜ FUNCT_3.one) <ᵉ FUNCT_1.apply seq n) :
    ∀ n k, ORDINAL1.isNatural n → ORDINAL1.isNatural k →
      FUNCT_1.apply seq ((n +ᶜ FUNCT_3.one) +ᶜ k) <ᵉ FUNCT_1.apply seq n := by
  intro n k hn hk
  refine NAT_1.sch_NatInd
    (fun j => FUNCT_1.apply seq ((n +ᶜ FUNCT_3.one) +ᶜ j) <ᵉ FUNCT_1.apply seq n) ?_ ?_ k hk
  · rw [add_zero_c (nat_isComplex (NAT_1.add_isNatural hn one_isNatural))]
    exact hstep n (nat_mem_NAT hn)
  · intro j hj ih
    have hnj := NAT_1.add_isNatural (NAT_1.add_isNatural hn one_isNatural) hj
    exact lt_trans_r (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (by rw [XCMPLX_1.th1 (nat_isComplex (NAT_1.add_isNatural hn one_isNatural)) (nat_isComplex hj) one_isComplex]
          exact hstep ((n +ᶜ FUNCT_3.one) +ᶜ j) (nat_mem_NAT hnj)) ih

private theorem nondec_of_step {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hstep : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq (n +ᶜ FUNCT_3.one)) :
    ∀ n k, ORDINAL1.isNatural n → ORDINAL1.isNatural k →
      FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq (n +ᶜ k) := by
  intro n k hn hk
  refine NAT_1.sch_NatInd
    (fun j => FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq (n +ᶜ j)) ?_ ?_ k hk
  · rw [add_zero_c (nat_isComplex hn)]
    exact XXREAL_0.le_refl (realSeq_apply_isExtReal hs)
  · intro j hj ih
    have hnj := NAT_1.add_isNatural hn hj
    exact le_trans_r (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      ih (by rw [XCMPLX_1.th1 (nat_isComplex hn) (nat_isComplex hj) one_isComplex]
             exact hstep (n +ᶜ j) (nat_mem_NAT hnj))

private theorem noninc_of_step {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hstep : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq (n +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply seq n) :
    ∀ n k, ORDINAL1.isNatural n → ORDINAL1.isNatural k →
      FUNCT_1.apply seq (n +ᶜ k) ≤ᵉ FUNCT_1.apply seq n := by
  intro n k hn hk
  refine NAT_1.sch_NatInd
    (fun j => FUNCT_1.apply seq (n +ᶜ j) ≤ᵉ FUNCT_1.apply seq n) ?_ ?_ k hk
  · rw [add_zero_c (nat_isComplex hn)]
    exact XXREAL_0.le_refl (realSeq_apply_isExtReal hs)
  · intro j hj ih
    have hnj := NAT_1.add_isNatural hn hj
    exact le_trans_r (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (by rw [XCMPLX_1.th1 (nat_isComplex hn) (nat_isComplex hj) one_isComplex]
          exact hstep (n +ᶜ j) (nat_mem_NAT hnj)) ih

/-- SEQM_3:1 (Th1) — seq is increasing ↔ ∀ n m ∈ NAT, n < m → seq.n < seq.m. -/
theorem th1 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isIncreasing seq ↔
      ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n <ᵉ m →
        FUNCT_1.apply seq n <ᵉ FUNCT_1.apply seq m := by
  have hdom := SEQ_1.isRealSequence_dom hs
  rw [def1 (hdom ▸ subset_refl _)]
  constructor
  · intro h n m hn hm hlt; exact h n m hn hm (hdom ▸ hn) (hdom ▸ hm) hlt
  · intro h n m hn hm _ _ hlt; exact h n m hn hm hlt

/-- SEQM_3:2 (Th2) — seq is increasing ↔ ∀ n k ∈ NAT, seq.n < seq.(n + 1 + k). -/
theorem th2 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isIncreasing seq ↔
      ∀ n k, n ∈ NUMBERS.NAT → k ∈ NUMBERS.NAT →
        FUNCT_1.apply seq n <ᵉ FUNCT_1.apply seq ((n +ᶜ FUNCT_3.one) +ᶜ k) := by
  rw [th1 hs]
  constructor
  · intro h n k hn hk
    have hnN := mem_NAT_isNatural hn
    have hkN := mem_NAT_isNatural hk
    have hn1 := NAT_1.add_isNatural hnN one_isNatural
    have hnk := NAT_1.add_isNatural hn1 hkN
    have hle : (n +ᶜ FUNCT_3.one) ≤ᵉ ((n +ᶜ FUNCT_3.one) +ᶜ k) := NAT_1.th11 hn1 hkN
    exact h n ((n +ᶜ FUNCT_3.one) +ᶜ k) hn (nat_mem_NAT hnk)
      (lt_of_lt_of_le_r (nat_isReal hnN) (nat_isReal hn1) (nat_isReal hnk) (lt_succ_nat hnN) hle)
  · intro h n m hn hm hlt
    have hnN := mem_NAT_isNatural hn
    have hmN := mem_NAT_isNatural hm
    have hn1m : (n +ᶜ FUNCT_3.one) ≤ᵉ m := nat_succ_le_of_lt hnN hmN hlt
    obtain ⟨k, hkN, rfl⟩ := NAT_1.th10 (NAT_1.add_isNatural hnN one_isNatural) hmN hn1m
    exact h n k hn (nat_mem_NAT hkN)

/-- SEQM_3:3 (Th3) — seq is decreasing ↔ ∀ n k ∈ NAT, seq.(n + 1 + k) < seq.n. -/
theorem th3 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isDecreasing seq ↔
      ∀ n k, n ∈ NUMBERS.NAT → k ∈ NUMBERS.NAT →
        FUNCT_1.apply seq ((n +ᶜ FUNCT_3.one) +ᶜ k) <ᵉ FUNCT_1.apply seq n := by
  have hdom := SEQ_1.isRealSequence_dom hs
  rw [def2 (hdom ▸ subset_refl _)]
  constructor
  · intro h n k hn hk
    have hnN := mem_NAT_isNatural hn
    have hkN := mem_NAT_isNatural hk
    have hn1 := NAT_1.add_isNatural hnN one_isNatural
    have hnk := NAT_1.add_isNatural hn1 hkN
    have hlt := lt_of_lt_of_le_r (nat_isReal hnN) (nat_isReal hn1) (nat_isReal hnk)
      (lt_succ_nat hnN) (NAT_1.th11 hn1 hkN)
    exact h n ((n +ᶜ FUNCT_3.one) +ᶜ k) hn (nat_mem_NAT hnk) (hdom ▸ hn) (hdom ▸ nat_mem_NAT hnk) hlt
  · intro h n m hn hm _ _ hlt
    have hnN := mem_NAT_isNatural hn
    have hmN := mem_NAT_isNatural hm
    have hn1m : (n +ᶜ FUNCT_3.one) ≤ᵉ m := nat_succ_le_of_lt hnN hmN hlt
    obtain ⟨k, hkN, rfl⟩ := NAT_1.th10 (NAT_1.add_isNatural hnN one_isNatural) hmN hn1m
    exact h n k hn (nat_mem_NAT hkN)

/-- SEQM_3:4 (Th4) — seq is decreasing ↔ ∀ n m ∈ NAT, n < m → seq.m < seq.n. -/
theorem th4 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isDecreasing seq ↔
      ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n <ᵉ m →
        FUNCT_1.apply seq m <ᵉ FUNCT_1.apply seq n := by
  have hdom := SEQ_1.isRealSequence_dom hs
  rw [def2 (hdom ▸ subset_refl _)]
  constructor
  · intro h n m hn hm hlt; exact h n m hn hm (hdom ▸ hn) (hdom ▸ hm) hlt
  · intro h n m hn hm _ _ hlt; exact h n m hn hm hlt

/-- SEQM_3:5 (Th5) — seq is non-decreasing ↔ ∀ n k ∈ NAT, seq.n ≤ seq.(n + k). -/
theorem th5 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isNonDecreasing seq ↔
      ∀ n k, n ∈ NUMBERS.NAT → k ∈ NUMBERS.NAT →
        FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq (n +ᶜ k) := by
  have hdom := SEQ_1.isRealSequence_dom hs
  rw [def3 (hdom ▸ subset_refl _)]
  constructor
  · intro h n k hn hk
    have hnN := mem_NAT_isNatural hn
    have hkN := mem_NAT_isNatural hk
    have hnk := NAT_1.add_isNatural hnN hkN
    exact h n (n +ᶜ k) hn (nat_mem_NAT hnk) (hdom ▸ hn) (hdom ▸ nat_mem_NAT hnk) (NAT_1.th11 hnN hkN)
  · intro h n m hn hm _ _ hle
    obtain ⟨k, hkN, rfl⟩ := NAT_1.th10 (mem_NAT_isNatural hn) (mem_NAT_isNatural hm) hle
    exact h n k hn (nat_mem_NAT hkN)

/-- SEQM_3:6 (Th6) — seq is non-decreasing ↔ ∀ n m ∈ NAT, n ≤ m → seq.n ≤ seq.m. -/
theorem th6 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isNonDecreasing seq ↔
      ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
        FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq m := by
  have hdom := SEQ_1.isRealSequence_dom hs
  rw [def3 (hdom ▸ subset_refl _)]
  constructor
  · intro h n m hn hm hle; exact h n m hn hm (hdom ▸ hn) (hdom ▸ hm) hle
  · intro h n m hn hm _ _ hle; exact h n m hn hm hle

/-- SEQM_3:7 (Th7) — seq is non-increasing ↔ ∀ n k ∈ NAT, seq.(n + k) ≤ seq.n. -/
theorem th7 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isNonIncreasing seq ↔
      ∀ n k, n ∈ NUMBERS.NAT → k ∈ NUMBERS.NAT →
        FUNCT_1.apply seq (n +ᶜ k) ≤ᵉ FUNCT_1.apply seq n := by
  have hdom := SEQ_1.isRealSequence_dom hs
  rw [def4 (hdom ▸ subset_refl _)]
  constructor
  · intro h n k hn hk
    have hnN := mem_NAT_isNatural hn
    have hkN := mem_NAT_isNatural hk
    have hnk := NAT_1.add_isNatural hnN hkN
    exact h n (n +ᶜ k) hn (nat_mem_NAT hnk) (hdom ▸ hn) (hdom ▸ nat_mem_NAT hnk) (NAT_1.th11 hnN hkN)
  · intro h n m hn hm _ _ hle
    obtain ⟨k, hkN, rfl⟩ := NAT_1.th10 (mem_NAT_isNatural hn) (mem_NAT_isNatural hm) hle
    exact h n k hn (nat_mem_NAT hkN)

/-- SEQM_3:8 (Th8) — seq is non-increasing ↔ ∀ n m ∈ NAT, n ≤ m → seq.m ≤ seq.n. -/
theorem th8 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    VALUED_0.isNonIncreasing seq ↔
      ∀ n m, n ∈ NUMBERS.NAT → m ∈ NUMBERS.NAT → n ≤ᵉ m →
        FUNCT_1.apply seq m ≤ᵉ FUNCT_1.apply seq n := by
  have hdom := SEQ_1.isRealSequence_dom hs
  rw [def4 (hdom ▸ subset_refl _)]
  constructor
  · intro h n m hn hm hle; exact h n m hn hm (hdom ▸ hn) (hdom ▸ hm) hle
  · intro h n m hn hm _ _ hle; exact h n m hn hm hle

/-- SEQM_3:9 (Th9) — seq is increasing → ∀ n ∈ NAT, 0 < n → seq.0 < seq.n. -/
theorem th9 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hinc : VALUED_0.isIncreasing seq)
    {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hpos : (∅ : TarskiSet.{u}) <ᵉ n) :
    FUNCT_1.apply seq ∅ <ᵉ FUNCT_1.apply seq n :=
  (th1 hs).mp hinc ∅ n NUMBERS.zero_mem_NAT hn hpos

/-- SEQM_3:10 (Th10) — seq is decreasing → ∀ n ∈ NAT, 0 < n → seq.n < seq.0. -/
theorem th10 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hdec : VALUED_0.isDecreasing seq)
    {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) (hpos : (∅ : TarskiSet.{u}) <ᵉ n) :
    FUNCT_1.apply seq n <ᵉ FUNCT_1.apply seq ∅ :=
  (th4 hs).mp hdec ∅ n NUMBERS.zero_mem_NAT hn hpos

/-- SEQM_3:11 (Th11) — seq is non-decreasing → ∀ n ∈ NAT, seq.0 ≤ seq.n. -/
theorem th11 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hnd : VALUED_0.isNonDecreasing seq)
    {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply seq ∅ ≤ᵉ FUNCT_1.apply seq n :=
  (th6 hs).mp hnd ∅ n NUMBERS.zero_mem_NAT hn (NAT_1.th2 (mem_NAT_isNatural hn))

/-- SEQM_3:12 (Th12) — seq is non-increasing → ∀ n ∈ NAT, seq.n ≤ seq.0. -/
theorem th12 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hni : VALUED_0.isNonIncreasing seq)
    {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq ∅ :=
  (th8 hs).mp hni ∅ n NUMBERS.zero_mem_NAT hn (NAT_1.th2 (mem_NAT_isNatural hn))

/-! ## Cluster registrations & Th13, Redefinitions Def6-Def9 -/

theorem constant_isNonDecreasing_and_NonIncreasing {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfr : VALUED_0.isRealValued f) (hc : FUNCT_1.isConstant f) :
    VALUED_0.isNonDecreasing f ∧ VALUED_0.isNonIncreasing f :=
  ⟨VALUED_0.constant_isNonDecreasing hf (fun y hy => rE (hfr y hy)) hc,
   VALUED_0.constant_isNonIncreasing hf (fun y hy => rE (hfr y hy)) hc⟩

/-- SEQM_3:13 (Th13) — seq is sequence of NAT ↔ ∀ n ∈ NAT, seq.n ∈ NAT. -/
theorem th13 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    NAT_1.isSequence NUMBERS.NAT seq ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ∈ NUMBERS.NAT := by
  constructor
  · intro h n hn
    have hdom := FUNCT_2.functionOf_dom_eq h NAT_nonempty
    exact FUNCT_2.functionOf_rng_sub h _ (FUNCT_1.th3 (SEQ_1.isRealSequence_isFunction hs).2 (hdom.symm ▸ hn))
  · intro h
    have hf := SEQ_1.isRealSequence_isFunction hs
    have hdom := SEQ_1.isRealSequence_dom hs
    refine FUNCT_2.functionOf_of hf hdom ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    exact h x (hdom ▸ hx)

/-- SEQM_3:def 6 — Redefinition of isIncreasing for Real_Sequence: ∀ n ∈ NAT, f.n < f.(n + 1). -/
theorem def6 {f : TarskiSet.{u}} (hf : SEQ_1.isRealSequence f) :
    VALUED_0.isIncreasing f ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply f n <ᵉ FUNCT_1.apply f (n +ᶜ FUNCT_3.one) := by
  rw [th2 hf]
  constructor
  · intro h n hn
    have := h n ∅ hn NUMBERS.zero_mem_NAT
    rwa [add_zero_c (nat_isComplex (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural))] at this
  · intro h n k hn hk
    exact inc_of_step hf h n k (mem_NAT_isNatural hn) (mem_NAT_isNatural hk)

/-- SEQM_3:def 7 — Redefinition of isDecreasing for Real_Sequence: ∀ n ∈ NAT, f.(n + 1) < f.n. -/
theorem def7 {f : TarskiSet.{u}} (hf : SEQ_1.isRealSequence f) :
    VALUED_0.isDecreasing f ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply f (n +ᶜ FUNCT_3.one) <ᵉ FUNCT_1.apply f n := by
  rw [th3 hf]
  constructor
  · intro h n hn
    have := h n ∅ hn NUMBERS.zero_mem_NAT
    rwa [add_zero_c (nat_isComplex (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural))] at this
  · intro h n k hn hk
    exact dec_of_step hf h n k (mem_NAT_isNatural hn) (mem_NAT_isNatural hk)

/-- SEQM_3:def 8 — Redefinition of isNonDecreasing for Real_Sequence: ∀ n ∈ NAT, f.n ≤ f.(n + 1). -/
theorem def8 {f : TarskiSet.{u}} (hf : SEQ_1.isRealSequence f) :
    VALUED_0.isNonDecreasing f ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply f n ≤ᵉ FUNCT_1.apply f (n +ᶜ FUNCT_3.one) := by
  rw [th5 hf]
  constructor
  · intro h n hn
    exact h n FUNCT_3.one hn (nat_mem_NAT one_isNatural)
  · intro h n k hn hk
    exact nondec_of_step hf h n k (mem_NAT_isNatural hn) (mem_NAT_isNatural hk)

/-- SEQM_3:def 9 — Redefinition of isNonIncreasing for Real_Sequence: ∀ n ∈ NAT, f.(n + 1) ≤ f.n. -/
theorem def9 {f : TarskiSet.{u}} (hf : SEQ_1.isRealSequence f) :
    VALUED_0.isNonIncreasing f ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply f (n +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_1.apply f n := by
  rw [th7 hf]
  constructor
  · intro h n hn
    exact h n FUNCT_3.one hn (nat_mem_NAT one_isNatural)
  · intro h n k hn hk
    exact noninc_of_step hf h n k (mem_NAT_isNatural hn) (mem_NAT_isNatural hk)

/-! ## Theorems Th14-Th21 (Increasing NAT-sequences and shifts) -/

private theorem natSeq_isRealSequence {N : TarskiSet.{u}} (hN : NAT_1.isSequence NUMBERS.NAT N) :
    SEQ_1.isRealSequence N := by
  have hf := FUNCT_2.functionOf_isFunction hN
  have hdom := FUNCT_2.functionOf_dom_eq hN NAT_nonempty
  have hrng : RELAT_1.rng N ⊆ NUMBERS.REAL :=
    XBOOLE_1.th1 (FUNCT_2.functionOf_rng_sub hN) NUMBERS.NAT_sub_REAL
  exact FUNCT_2.functionOf_of hf hdom hrng

private theorem natSeq_apply_isNatural {N n : TarskiSet.{u}} (hN : NAT_1.isSequence NUMBERS.NAT N)
    (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural (FUNCT_1.apply N n) :=
  mem_NAT_isNatural ((th13 (natSeq_isRealSequence hN)).mp hN n hn)

/-- SEQM_3:14 (Th14) — For increasing Nseq : sequence of NAT, ∀ n ∈ NAT, n ≤ Nseq.n. -/
theorem th14 {Nseq : TarskiSet.{u}} (hN : NAT_1.isSequence NUMBERS.NAT Nseq)
    (hinc : VALUED_0.isIncreasing Nseq) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    n ≤ᵉ FUNCT_1.apply Nseq n := by
  have hR := natSeq_isRealSequence hN
  refine NAT_1.sch_NatInd (fun k => k ≤ᵉ FUNCT_1.apply Nseq k) ?_ ?_ n (mem_NAT_isNatural hn)
  · exact NAT_1.th2 (natSeq_apply_isNatural hN NUMBERS.zero_mem_NAT)
  · intro k hk ih
    have hkM := nat_mem_NAT hk
    have hNk := natSeq_apply_isNatural hN hkM
    have hNk1 := natSeq_apply_isNatural hN (nat_mem_NAT (NAT_1.add_isNatural hk one_isNatural))
    have hlt : FUNCT_1.apply Nseq k <ᵉ FUNCT_1.apply Nseq (k +ᶜ FUNCT_3.one) :=
      (def6 hR).mp hinc k hkM
    exact nat_succ_le_of_lt hk hNk1
      (lt_of_le_of_lt_r (nat_isReal hk) (nat_isReal hNk) (nat_isReal hNk1) ih hlt)

/-- SEQM_3:15 (Th15) — (seq + seq1) ^\ k = (seq ^\ k) + (seq1 ^\ k). -/
theorem th15 {seq seq1 k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (VALUED_1.fadd seq seq1) k =
      VALUED_1.fadd (NAT_1.shift seq k) (NAT_1.shift seq1 k) := by
  have hL := shift_isRealSequence (SEQ_1.fadd_isRealSequence hs hs1) hk
  have hR := SEQ_1.fadd_isRealSequence (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk)
  refine realSeq_eq hL hR (fun n hn => ?_)
  have hnN := mem_NAT_isNatural hn
  rw [NAT_1.def3 _ k hnN, fadd_apply hs hs1 (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
      fadd_apply (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk) hn,
      NAT_1.def3 seq k hnN, NAT_1.def3 seq1 k hnN]

/-- SEQM_3:16 (Th16) — (-seq) ^\ k = -(seq ^\ k). -/
theorem th16 {seq k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (VALUED_1.fneg seq) k = VALUED_1.fneg (NAT_1.shift seq k) := by
  have hL := shift_isRealSequence (SEQ_1.fneg_isRealSequence hs) hk
  have hR := SEQ_1.fneg_isRealSequence (shift_isRealSequence hs hk)
  refine realSeq_eq hL hR (fun n hn => ?_)
  have hnN := mem_NAT_isNatural hn
  rw [NAT_1.def3 _ k hnN, fneg_apply hs (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
      fneg_apply (shift_isRealSequence hs hk) hn, NAT_1.def3 seq k hnN]

/-- SEQM_3:17 (Th17) — (seq - seq1) ^\ k = (seq ^\ k) - (seq1 ^\ k). -/
theorem th17 {seq seq1 k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (VALUED_1.fsub seq seq1) k =
      VALUED_1.fsub (NAT_1.shift seq k) (NAT_1.shift seq1 k) := by
  have hL := shift_isRealSequence (SEQ_1.fsub_isRealSequence hs hs1) hk
  have hR := SEQ_1.fsub_isRealSequence (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk)
  refine realSeq_eq hL hR (fun n hn => ?_)
  have hnN := mem_NAT_isNatural hn
  rw [NAT_1.def3 _ k hnN, fsub_apply hs hs1 (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
      fsub_apply (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk) hn,
      NAT_1.def3 seq k hnN, NAT_1.def3 seq1 k hnN]

/-- SEQM_3:18 (Th18) — (seq") ^\ k = (seq ^\ k)". -/
theorem th18 {seq k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (VALUED_1.finv seq) k = VALUED_1.finv (NAT_1.shift seq k) := by
  have hL := shift_isRealSequence (SEQ_1.finv_isRealSequence hs) hk
  have hR := SEQ_1.finv_isRealSequence (shift_isRealSequence hs hk)
  refine realSeq_eq hL hR (fun n hn => ?_)
  have hnN := mem_NAT_isNatural hn
  rw [NAT_1.def3 _ k hnN, finv_apply hs (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
      finv_apply (shift_isRealSequence hs hk) hn, NAT_1.def3 seq k hnN]

/-- SEQM_3:19 (Th19) — (seq (#) seq1) ^\ k = (seq ^\ k) (#) (seq1 ^\ k). -/
theorem th19 {seq seq1 k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (VALUED_1.fmul seq seq1) k =
      VALUED_1.fmul (NAT_1.shift seq k) (NAT_1.shift seq1 k) := by
  have hL := shift_isRealSequence (SEQ_1.fmul_isRealSequence hs hs1) hk
  have hR := SEQ_1.fmul_isRealSequence (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk)
  refine realSeq_eq hL hR (fun n hn => ?_)
  have hnN := mem_NAT_isNatural hn
  rw [NAT_1.def3 _ k hnN, fmul_apply hs hs1 (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
      fmul_apply (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk) hn,
      NAT_1.def3 seq k hnN, NAT_1.def3 seq1 k hnN]

/-- SEQM_3:20 (Th20) — (seq /" seq1) ^\ k = (seq ^\ k) /" (seq1 ^\ k). -/
theorem th20 {seq seq1 k : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (VALUED_1.fdiv seq seq1) k =
      VALUED_1.fdiv (NAT_1.shift seq k) (NAT_1.shift seq1 k) := by
  have hL := shift_isRealSequence (SEQ_1.fdiv_isRealSequence hs hs1) hk
  have hR := SEQ_1.fdiv_isRealSequence (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk)
  refine realSeq_eq hL hR (fun n hn => ?_)
  have hnN := mem_NAT_isNatural hn
  rw [NAT_1.def3 _ k hnN, fdiv_apply hs hs1 (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
      fdiv_apply (shift_isRealSequence hs hk) (shift_isRealSequence hs1 hk) hn,
      NAT_1.def3 seq k hnN, NAT_1.def3 seq1 k hnN]

/-- SEQM_3:21 (Th21) — (r (#) seq) ^\ k = r (#) (seq ^\ k). -/
theorem th21 {r seq k : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : SEQ_1.isRealSequence seq)
    (hk : ORDINAL1.isNatural k) :
    NAT_1.shift (VALUED_1.smul r seq) k = VALUED_1.smul r (NAT_1.shift seq k) := by
  have hL := shift_isRealSequence (SEQ_1.smul_isRealSequence hr hs) hk
  have hR := SEQ_1.smul_isRealSequence hr (shift_isRealSequence hs hk)
  refine realSeq_eq hL hR (fun n hn => ?_)
  have hnN := mem_NAT_isNatural hn
  rw [NAT_1.def3 _ k hnN, smul_apply hr hs (nat_mem_NAT (NAT_1.add_isNatural hnN hk)),
      smul_apply hr (shift_isRealSequence hs hk) hn, NAT_1.def3 seq k hnN]

/-! ## Subsequences preserve monotonicity and boundedness (Th22-Th29) -/

private theorem subseq_apply {seq seq1 N n : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence seq) (hN : NAT_1.isSequence NUMBERS.NAT N)
    (heq : seq1 = RELAT_1.comp N seq) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply seq1 n = FUNCT_1.apply seq (FUNCT_1.apply N n) := by
  subst heq
  have hfN := FUNCT_2.functionOf_isFunction hN
  have hfs := SEQ_1.isRealSequence_isFunction hs
  have hdomN : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hN NAT_nonempty
  have hdom_comp : n ∈ RELAT_1.dom (RELAT_1.comp N seq) := by
    rw [RELAT_1.th27 (by rw [SEQ_1.isRealSequence_dom hs]; exact FUNCT_2.functionOf_rng_sub hN), hdomN]
    exact hn
  exact FUNCT_1.th12 hfN.2 hfs.2 hdom_comp

/-- SEQM_3:22 (Th22) — Subsequence of an increasing sequence is increasing. -/
theorem th22 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hinc : VALUED_0.isIncreasing seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : VALUED_0.isIncreasing seq1 := by
  obtain ⟨_, N, hN, hNinc, heq⟩ := hsub
  rw [def6 hs1]
  intro n hn
  have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
  rw [subseq_apply hs hN heq hn, subseq_apply hs hN heq hn1]
  exact (th1 hs).mp hinc (FUNCT_1.apply N n) (FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    (nat_mem_NAT (natSeq_apply_isNatural hN hn)) (nat_mem_NAT (natSeq_apply_isNatural hN hn1))
    ((def6 (natSeq_isRealSequence hN)).mp hNinc n hn)

/-- SEQM_3:23 (Th23) — Subsequence of a decreasing sequence is decreasing. -/
theorem th23 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hdec : VALUED_0.isDecreasing seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : VALUED_0.isDecreasing seq1 := by
  obtain ⟨_, N, hN, hNinc, heq⟩ := hsub
  rw [def7 hs1]
  intro n hn
  have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
  rw [subseq_apply hs hN heq hn, subseq_apply hs hN heq hn1]
  exact (th4 hs).mp hdec (FUNCT_1.apply N n) (FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    (nat_mem_NAT (natSeq_apply_isNatural hN hn)) (nat_mem_NAT (natSeq_apply_isNatural hN hn1))
    ((def6 (natSeq_isRealSequence hN)).mp hNinc n hn)

/-- SEQM_3:24 (Th24) — Subsequence of a non-decreasing sequence is non-decreasing. -/
theorem th24 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hnd : VALUED_0.isNonDecreasing seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : VALUED_0.isNonDecreasing seq1 := by
  obtain ⟨_, N, hN, hNinc, heq⟩ := hsub
  rw [def8 hs1]
  intro n hn
  have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
  rw [subseq_apply hs hN heq hn, subseq_apply hs hN heq hn1]
  exact (th6 hs).mp hnd (FUNCT_1.apply N n) (FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    (nat_mem_NAT (natSeq_apply_isNatural hN hn)) (nat_mem_NAT (natSeq_apply_isNatural hN hn1))
    ((def6 (natSeq_isRealSequence hN)).mp hNinc n hn).1

/-- SEQM_3:25 (Th25) — Subsequence of a non-increasing sequence is non-increasing. -/
theorem th25 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hni : VALUED_0.isNonIncreasing seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : VALUED_0.isNonIncreasing seq1 := by
  obtain ⟨_, N, hN, hNinc, heq⟩ := hsub
  rw [def9 hs1]
  intro n hn
  have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
  rw [subseq_apply hs hN heq hn, subseq_apply hs hN heq hn1]
  exact (th8 hs).mp hni (FUNCT_1.apply N n) (FUNCT_1.apply N (n +ᶜ FUNCT_3.one))
    (nat_mem_NAT (natSeq_apply_isNatural hN hn)) (nat_mem_NAT (natSeq_apply_isNatural hN hn1))
    ((def6 (natSeq_isRealSequence hN)).mp hNinc n hn).1

/-- SEQM_3:26 (Th26) — Subsequence of a monotone sequence is monotone. -/
theorem th26 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hmon : isMonotone seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : isMonotone seq1 := by
  rcases hmon with hnd | hni
  · exact Or.inl (th24 hs hs1 hnd hsub)
  · exact Or.inr (th25 hs hs1 hni hsub)

/-- SEQM_3:27 (Th27) — Subsequence of a bounded-above sequence is bounded above. -/
theorem th27 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hba : SEQ_2.isBoundedAbove seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : SEQ_2.isBoundedAbove seq1 := by
  obtain ⟨_, N, hN, _, heq⟩ := hsub
  obtain ⟨r, hr, hbound⟩ := (SEQ_2.def3 hs).mp hba
  refine (SEQ_2.def3 hs1).mpr ⟨r, hr, fun n hn => ?_⟩
  rw [subseq_apply hs hN heq hn]
  exact hbound (FUNCT_1.apply N n) (nat_mem_NAT (natSeq_apply_isNatural hN hn))

/-- SEQM_3:28 (Th28) — Subsequence of a bounded-below sequence is bounded below. -/
theorem th28 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hbb : SEQ_2.isBoundedBelow seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : SEQ_2.isBoundedBelow seq1 := by
  obtain ⟨_, N, hN, _, heq⟩ := hsub
  obtain ⟨r, hr, hbound⟩ := (SEQ_2.def4 hs).mp hbb
  refine (SEQ_2.def4 hs1).mpr ⟨r, hr, fun n hn => ?_⟩
  rw [subseq_apply hs hN heq hn]
  exact hbound (FUNCT_1.apply N n) (nat_mem_NAT (natSeq_apply_isNatural hN hn))

/-- SEQM_3:29 (Th29) — Subsequence of a bounded sequence is bounded. -/
theorem th29 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hb : COMSEQ_2.isBounded seq)
    (hsub : VALUED_0.isSubsequence seq seq1) : COMSEQ_2.isBounded seq1 := by
  have ⟨hba, hbb⟩ := SEQ_2.bounded_imp_boundedAbove_below
    (SEQ_1.isRealSequence_isFunction hs) (SEQ_1.isRealSequence_isRealValued hs) hb
  exact SEQ_2.boundedAbove_below_imp_bounded
    (SEQ_1.isRealSequence_isFunction hs1) (SEQ_1.isRealSequence_isRealValued hs1)
    (th27 hs hs1 hba hsub) (th28 hs hs1 hbb hsub)

/-! ## Scalar multiplication & addition of monotone / bounded sequences (Th30-Th40) -/

/-- SEQM_3:30 (Th30) — Scalar multiplication of an increasing sequence. -/
theorem th30 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r) :
    (VALUED_0.isIncreasing seq ∧ (∅ : TarskiSet.{u}) <ᵉ r → VALUED_0.isIncreasing (VALUED_1.smul r seq)) ∧
    ((∅ : TarskiSet.{u}) = r → FUNCT_1.isConstant (VALUED_1.smul r seq)) ∧
    (VALUED_0.isIncreasing seq ∧ r <ᵉ (∅ : TarskiSet.{u}) → VALUED_0.isDecreasing (VALUED_1.smul r seq)) := by
  have hsm := SEQ_1.smul_isRealSequence hr hs
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hinc, hpos⟩
    rw [def6 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th68 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      hpos ((def6 hs).mp hinc n hn)
  · intro h0
    subst h0
    intro x y hx hy
    have hxN : x ∈ NUMBERS.NAT := SEQ_1.isRealSequence_dom hsm ▸ hx
    have hyN : y ∈ NUMBERS.NAT := SEQ_1.isRealSequence_dom hsm ▸ hy
    rw [smul_apply zero_isReal hs hxN, smul_apply zero_isReal hs hyN,
        zero_mul_c (realSeq_apply_isComplex hs), zero_mul_c (realSeq_apply_isComplex hs)]
  · rintro ⟨hinc, hneg⟩
    rw [def7 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th69 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      hneg ((def6 hs).mp hinc n hn)

/-- SEQM_3:31 (Th31) — Scalar multiplication of a decreasing sequence. -/
theorem th31 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r) :
    (VALUED_0.isDecreasing seq ∧ (∅ : TarskiSet.{u}) <ᵉ r → VALUED_0.isDecreasing (VALUED_1.smul r seq)) ∧
    (VALUED_0.isDecreasing seq ∧ r <ᵉ (∅ : TarskiSet.{u}) → VALUED_0.isIncreasing (VALUED_1.smul r seq)) := by
  have hsm := SEQ_1.smul_isRealSequence hr hs
  refine ⟨?_, ?_⟩
  · rintro ⟨hdec, hpos⟩
    rw [def7 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th68 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      hpos ((def7 hs).mp hdec n hn)
  · rintro ⟨hdec, hneg⟩
    rw [def6 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th69 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      hneg ((def7 hs).mp hdec n hn)

/-- SEQM_3:32 (Th32) — Scalar multiplication of a non-decreasing sequence. -/
theorem th32 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r) :
    (VALUED_0.isNonDecreasing seq ∧ (∅ : TarskiSet.{u}) ≤ᵉ r → VALUED_0.isNonDecreasing (VALUED_1.smul r seq)) ∧
    (VALUED_0.isNonDecreasing seq ∧ r ≤ᵉ (∅ : TarskiSet.{u}) → VALUED_0.isNonIncreasing (VALUED_1.smul r seq)) := by
  have hsm := SEQ_1.smul_isRealSequence hr hs
  refine ⟨?_, ?_⟩
  · rintro ⟨hnd, hnn⟩
    rw [def8 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th64 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      ((def8 hs).mp hnd n hn) hnn
  · rintro ⟨hnd, hnp⟩
    rw [def9 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th65 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      ((def8 hs).mp hnd n hn) hnp

/-- SEQM_3:33 (Th33) — Scalar multiplication of a non-increasing sequence. -/
theorem th33 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r) :
    (VALUED_0.isNonIncreasing seq ∧ (∅ : TarskiSet.{u}) ≤ᵉ r → VALUED_0.isNonIncreasing (VALUED_1.smul r seq)) ∧
    (VALUED_0.isNonIncreasing seq ∧ r ≤ᵉ (∅ : TarskiSet.{u}) → VALUED_0.isNonDecreasing (VALUED_1.smul r seq)) := by
  have hsm := SEQ_1.smul_isRealSequence hr hs
  refine ⟨?_, ?_⟩
  · rintro ⟨hni, hnn⟩
    rw [def9 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th64 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      ((def9 hs).mp hni n hn) hnn
  · rintro ⟨hni, hnp⟩
    rw [def8 hsm]
    intro n hn
    have hn1 : (n +ᶜ FUNCT_3.one) ∈ NUMBERS.NAT := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [smul_apply hr hs hn, smul_apply hr hs hn1,
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs)]
    exact XREAL_1.th65 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs) hr
      ((def9 hs).mp hni n hn) hnp

/-- SEQM_3:34 (Th34) — Sum of two monotone sequences of the same kind. -/
theorem th34 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) :
    (VALUED_0.isIncreasing seq ∧ VALUED_0.isIncreasing seq1 → VALUED_0.isIncreasing (VALUED_1.fadd seq seq1)) ∧
    (VALUED_0.isDecreasing seq ∧ VALUED_0.isDecreasing seq1 → VALUED_0.isDecreasing (VALUED_1.fadd seq seq1)) ∧
    (VALUED_0.isNonDecreasing seq ∧ VALUED_0.isNonDecreasing seq1 → VALUED_0.isNonDecreasing (VALUED_1.fadd seq seq1)) ∧
    (VALUED_0.isNonIncreasing seq ∧ VALUED_0.isNonIncreasing seq1 → VALUED_0.isNonIncreasing (VALUED_1.fadd seq seq1)) := by
  have ha := SEQ_1.fadd_isRealSequence hs hs1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rw [def6 ha]; intro n hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [fadd_apply hs hs1 hn, fadd_apply hs hs1 hn1]
    exact XREAL_1.th8 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
      ((def6 hs).mp h1 n hn) ((def6 hs1).mp h2 n hn).1
  · rintro ⟨h1, h2⟩
    rw [def7 ha]; intro n hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [fadd_apply hs hs1 hn, fadd_apply hs hs1 hn1]
    exact XREAL_1.th8 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
      ((def7 hs).mp h1 n hn) ((def7 hs1).mp h2 n hn).1
  · rintro ⟨h1, h2⟩
    rw [def8 ha]; intro n hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [fadd_apply hs hs1 hn, fadd_apply hs hs1 hn1]
    exact XREAL_1.th7 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
      ((def8 hs).mp h1 n hn) ((def8 hs1).mp h2 n hn)
  · rintro ⟨h1, h2⟩
    rw [def9 ha]; intro n hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [fadd_apply hs hs1 hn, fadd_apply hs hs1 hn1]
    exact XREAL_1.th7 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
      ((def9 hs).mp h1 n hn) ((def9 hs1).mp h2 n hn)

/-- SEQM_3:35 (Th35) — Sum of a monotone sequence and a constant sequence. -/
theorem th35 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) :
    (VALUED_0.isIncreasing seq ∧ FUNCT_1.isConstant seq1 → VALUED_0.isIncreasing (VALUED_1.fadd seq seq1)) ∧
    (VALUED_0.isDecreasing seq ∧ FUNCT_1.isConstant seq1 → VALUED_0.isDecreasing (VALUED_1.fadd seq seq1)) ∧
    (VALUED_0.isNonDecreasing seq ∧ FUNCT_1.isConstant seq1 → VALUED_0.isNonDecreasing (VALUED_1.fadd seq seq1)) ∧
    (VALUED_0.isNonIncreasing seq ∧ FUNCT_1.isConstant seq1 → VALUED_0.isNonIncreasing (VALUED_1.fadd seq seq1)) := by
  have ha := SEQ_1.fadd_isRealSequence hs hs1
  have hdom1 := SEQ_1.isRealSequence_dom hs1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, hc⟩
    rw [def6 ha]; intro n hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [fadd_apply hs hs1 hn, fadd_apply hs hs1 hn1, hc n (n +ᶜ FUNCT_3.one) (hdom1 ▸ hn) (hdom1 ▸ hn1)]
    exact XREAL_1.th8 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
      ((def6 hs).mp h1 n hn) (XXREAL_0.le_refl (realSeq_apply_isExtReal hs1))
  · rintro ⟨h1, hc⟩
    rw [def7 ha]; intro n hn
    have hn1 := nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural hn) one_isNatural)
    rw [fadd_apply hs hs1 hn, fadd_apply hs hs1 hn1, hc n (n +ᶜ FUNCT_3.one) (hdom1 ▸ hn) (hdom1 ▸ hn1)]
    exact XREAL_1.th8 (realSeq_apply_isReal hs) (realSeq_apply_isReal hs)
      (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
      ((def7 hs).mp h1 n hn) (XXREAL_0.le_refl (realSeq_apply_isExtReal hs1))
  · rintro ⟨h1, hc⟩
    exact (th34 hs hs1).2.2.1 ⟨h1, (constant_isNonDecreasing_and_NonIncreasing
      (SEQ_1.isRealSequence_isFunction hs1) (SEQ_1.isRealSequence_isRealValued hs1) hc).1⟩
  · rintro ⟨h1, hc⟩
    exact (th34 hs hs1).2.2.2 ⟨h1, (constant_isNonDecreasing_and_NonIncreasing
      (SEQ_1.isRealSequence_isFunction hs1) (SEQ_1.isRealSequence_isRealValued hs1) hc).2⟩

/-- SEQM_3:36 (Th36) — Scalar multiplication of a bounded-above sequence. -/
theorem th36 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r) :
    (SEQ_2.isBoundedAbove seq ∧ (∅ : TarskiSet.{u}) <ᵉ r → SEQ_2.isBoundedAbove (VALUED_1.smul r seq)) ∧
    ((∅ : TarskiSet.{u}) = r → COMSEQ_2.isBounded (VALUED_1.smul r seq)) ∧
    (SEQ_2.isBoundedAbove seq ∧ r <ᵉ (∅ : TarskiSet.{u}) → SEQ_2.isBoundedBelow (VALUED_1.smul r seq)) := by
  have hsm := SEQ_1.smul_isRealSequence hr hs
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hba, hpos⟩
    obtain ⟨M, hM, hbound⟩ := (SEQ_2.def3 hs).mp hba
    refine (SEQ_2.def3 hsm).mpr ⟨r *ᶜ M, XREAL_0.mul_isReal hr hM, fun n hn => ?_⟩
    rw [smul_apply hr hs hn, XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (rC hM)]
    exact XREAL_1.th68 (realSeq_apply_isReal hs) hM hr hpos (hbound n hn)
  · intro h0
    subst h0
    refine (SEQ_2.th3 hsm).mpr ⟨FUNCT_3.one, one_isReal, zero_lt_one, fun n hn => ?_⟩
    rw [smul_apply zero_isReal hs hn, zero_mul_c (realSeq_apply_isComplex hs), COMPLEX1.th44]
    exact zero_lt_one
  · rintro ⟨hba, hneg⟩
    obtain ⟨M, hM, hbound⟩ := (SEQ_2.def3 hs).mp hba
    refine (SEQ_2.def4 hsm).mpr ⟨r *ᶜ M, XREAL_0.mul_isReal hr hM, fun n hn => ?_⟩
    rw [smul_apply hr hs hn, XCMPLX_0.mul_comm (rC hr) (realSeq_apply_isComplex hs),
        XCMPLX_0.mul_comm (rC hr) (rC hM)]
    exact XREAL_1.th69 (realSeq_apply_isReal hs) hM hr hneg (hbound n hn)

/-- SEQM_3:37 (Th37) — Boundedness under scalar multiplication, negation, and abs. -/
theorem th37 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    (COMSEQ_2.isBounded seq → ∀ r, XREAL_0.isReal r → COMSEQ_2.isBounded (VALUED_1.smul r seq)) ∧
    (COMSEQ_2.isBounded seq → COMSEQ_2.isBounded (VALUED_1.fneg seq)) ∧
    (COMSEQ_2.isBounded seq ↔ COMSEQ_2.isBounded (VALUED_1.fabs seq)) := by
  have hsm_bd : COMSEQ_2.isBounded seq → ∀ r, XREAL_0.isReal r → COMSEQ_2.isBounded (VALUED_1.smul r seq) := by
    intro hb r hr
    obtain ⟨M, hM, hMpos, hbound⟩ := (SEQ_2.th3 hs).mp hb
    have hsm := SEQ_1.smul_isRealSequence hr hs
    by_cases hr0 : r = ∅
    · exact (th36 hs hr).2.1 hr0.symm
    · have hrc : XREAL_0.isReal (COMPLEX1.cabs r) := COMPLEX1.cabs_isReal r
      have hrpos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs r :=
        ⟨COMPLEX1.th46 (rC hr), fun heq => hr0 (COMPLEX1.th45 (rC hr) heq.symm)⟩
      refine (SEQ_2.th3 hsm).mpr ⟨COMPLEX1.cabs r *ᶜ M, XREAL_0.mul_isReal hrc hM,
        XREAL_1.th129 hrc hM hrpos hMpos, fun n hn => ?_⟩
      rw [smul_apply hr hs hn, COMPLEX1.th65 (rC hr) (realSeq_apply_isComplex hs),
          XCMPLX_0.mul_comm (rC hrc) (rC (COMPLEX1.cabs_isReal _)),
          XCMPLX_0.mul_comm (rC hrc) (rC hM)]
      exact XREAL_1.th68 (COMPLEX1.cabs_isReal _) hM hrc hrpos (hbound n hn)
  refine ⟨hsm_bd, ?_, ?_⟩
  · intro hb
    have hneg1 : XREAL_0.isReal (-ᶜ FUNCT_3.one) := XREAL_0.neg_isReal one_isReal
    exact hsm_bd hb (-ᶜ FUNCT_3.one) hneg1
  · have hab := SEQ_1.fabs_isRealSequence hs
    rw [SEQ_2.th3 hs, SEQ_2.th3 hab]
    constructor
    · rintro ⟨r, hr, hrpos, hbound⟩
      refine ⟨r, hr, hrpos, fun n hn => ?_⟩
      rw [fabs_apply, ABSVALUE.def1 (COMPLEX1.cabs_isReal _), ite_eq_left (COMPLEX1.th46 (realSeq_apply_isComplex hs))]
      exact hbound n hn
    · rintro ⟨r, hr, hrpos, hbound⟩
      refine ⟨r, hr, hrpos, fun n hn => ?_⟩
      have h := hbound n hn
      rwa [fabs_apply, ABSVALUE.def1 (COMPLEX1.cabs_isReal _), ite_eq_left (COMPLEX1.th46 (realSeq_apply_isComplex hs))] at h

/-- SEQM_3:38 (Th38) — Sum of a bounded-above sequence and a non-increasing sequence is bounded above. -/
theorem th38 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hba : SEQ_2.isBoundedAbove seq)
    (hni : VALUED_0.isNonIncreasing seq1) :
    SEQ_2.isBoundedAbove (VALUED_1.fadd seq seq1) := by
  obtain ⟨r, hr, hbound⟩ := (SEQ_2.def3 hs).mp hba
  have ha := SEQ_1.fadd_isRealSequence hs hs1
  refine (SEQ_2.def3 ha).mpr ⟨r +ᶜ FUNCT_1.apply seq1 ∅,
    XREAL_0.add_isReal hr (realSeq_apply_isReal hs1), fun n hn => ?_⟩
  rw [fadd_apply hs hs1 hn]
  exact XREAL_1.th8 (realSeq_apply_isReal hs) hr
    (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
    (hbound n hn) (th12 hs1 hni hn)

/-- SEQM_3:39 (Th39) — Sum of a bounded-below sequence and a non-decreasing sequence is bounded below. -/
theorem th39 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1) (hbb : SEQ_2.isBoundedBelow seq)
    (hnd : VALUED_0.isNonDecreasing seq1) :
    SEQ_2.isBoundedBelow (VALUED_1.fadd seq seq1) := by
  obtain ⟨r, hr, hbound⟩ := (SEQ_2.def4 hs).mp hbb
  have ha := SEQ_1.fadd_isRealSequence hs hs1
  refine (SEQ_2.def4 ha).mpr ⟨r +ᶜ FUNCT_1.apply seq1 ∅,
    XREAL_0.add_isReal hr (realSeq_apply_isReal hs1), fun n hn => ?_⟩
  rw [fadd_apply hs hs1 hn]
  exact XREAL_1.th8 hr (realSeq_apply_isReal hs)
    (realSeq_apply_isReal hs1) (realSeq_apply_isReal hs1)
    (hbound n hn) (th11 hs1 hnd hn)

/-- SEQM_3:40 (Th40) — id NAT (incl NAT) is increasing and natural-valued. -/
theorem th40 :
    VALUED_0.isIncreasing (RELAT_1.id NUMBERS.NAT) ∧ VALUED_0.isNaturalValued (RELAT_1.id NUMBERS.NAT) := by
  refine ⟨?_, ?_⟩
  · intro e1 e2 _ _ h1 h2 hlt
    rw [RELAT_1.th45.1] at h1 h2
    rw [FUNCT_1.th18 h1, FUNCT_1.th18 h2]
    exact hlt
  · rw [VALUED_0.def6, RELAT_1.th45.2]

/-! ## Discrete Step Theorems (Th41-Th46) and FinSequence Constant Redefinition (Def10) -/

private theorem cabs_eq_of_nonneg {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) (h : (∅ : TarskiSet.{u}) ≤ᵉ x) :
    COMPLEX1.cabs x = x := by rw [ABSVALUE.def1 hx, ite_eq_left h]

private theorem cabs_eq_neg_of_nonpos {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) (h : x ≤ᵉ (∅ : TarskiSet.{u})) :
    COMPLEX1.cabs x = -ᶜ x := by
  by_cases h0 : x = ∅
  · subst h0; rw [COMPLEX1.th44, neg_zero_c]
  · rw [ABSVALUE.def1 hx, ite_eq_right (fun hnn => h0 (le_antisymm_r hx zero_isReal h hnn))]

/-- SEQM_3:41 (Th41) — |r - s| = 1 ↔ (s < r ∧ r = s + 1) ∨ (r < s ∧ s = r + 1). -/
theorem th41 {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : XREAL_0.isReal s) :
    COMPLEX1.cabs (r -ᶜ s) = FUNCT_3.one ↔
      (s <ᵉ r ∧ r = s +ᶜ FUNCT_3.one) ∨ (r <ᵉ s ∧ s = r +ᶜ FUNCT_3.one) := by
  have hrs := XREAL_0.sub_isReal hr hs
  constructor
  · intro habs
    rcases le_or_lt_r zero_isReal hrs with hnn | hneg
    · left
      have heq : r -ᶜ s = FUNCT_3.one := by rwa [cabs_eq_of_nonneg hrs hnn] at habs
      have hr_eq : r = s +ᶜ FUNCT_3.one := by
        calc r = (r -ᶜ s) +ᶜ s := XCMPLX_1.th27 (rC hr) (rC hs)
          _ = FUNCT_3.one +ᶜ s := by rw [heq]
          _ = s +ᶜ FUNCT_3.one := XCMPLX_0.add_comm one_isComplex (rC hs)
      refine ⟨?_, hr_eq⟩
      rw [hr_eq]; exact XREAL_1.th29 one_isReal hs zero_lt_one
    · right
      have heq : -ᶜ (r -ᶜ s) = FUNCT_3.one := by rwa [cabs_eq_neg_of_nonpos hrs hneg.1] at habs
      have hsr : s -ᶜ r = FUNCT_3.one := (XCMPLX_1.th142 (rC hr) (rC hs)).symm.trans heq
      have hs_eq : s = r +ᶜ FUNCT_3.one := by
        calc s = (s -ᶜ r) +ᶜ r := XCMPLX_1.th27 (rC hs) (rC hr)
          _ = FUNCT_3.one +ᶜ r := by rw [hsr]
          _ = r +ᶜ FUNCT_3.one := XCMPLX_0.add_comm one_isComplex (rC hr)
      refine ⟨?_, hs_eq⟩
      rw [hs_eq]; exact XREAL_1.th29 one_isReal hr zero_lt_one
  · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · rw [XCMPLX_0.add_comm (rC hs) one_isComplex, ← XCMPLX_1.th26 one_isComplex (rC hs), cabs_eq_of_nonneg one_isReal zero_lt_one.1]
    · have hsub : r -ᶜ (r +ᶜ FUNCT_3.one) = -ᶜ FUNCT_3.one := by
        rw [(XCMPLX_1.th142 (rC (XREAL_0.add_isReal hr one_isReal)) (rC hr)).symm,
            XCMPLX_0.add_comm (rC hr) one_isComplex, ← XCMPLX_1.th26 one_isComplex (rC hr)]
      rw [hsub, COMPLEX1.th52 one_isComplex, cabs_eq_of_nonneg one_isReal zero_lt_one.1]

private theorem cabs_nat_sub_isNatural {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) :
    ORDINAL1.isNatural (COMPLEX1.cabs (a -ᶜ b)) := by
  rcases le_or_lt_r (nat_isReal hb) (nat_isReal ha) with hba | hab
  · obtain ⟨k, hk, rfl⟩ := NAT_1.th10 hb ha hba
    rw [XCMPLX_0.add_comm (nat_isComplex hb) (nat_isComplex hk),
        ← XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex hb),
        cabs_eq_of_nonneg (nat_isReal hk) (NAT_1.th2 hk)]
    exact hk
  · obtain ⟨k, hk, rfl⟩ := NAT_1.th10 ha hb hab.1
    have hsub : a -ᶜ (a +ᶜ k) = -ᶜ k := by
      rw [(XCMPLX_1.th142 (nat_isComplex (NAT_1.add_isNatural ha hk)) (nat_isComplex ha)).symm,
          XCMPLX_0.add_comm (nat_isComplex ha) (nat_isComplex hk),
          ← XCMPLX_1.th26 (nat_isComplex hk) (nat_isComplex ha)]
    rw [hsub, COMPLEX1.th52 (nat_isComplex hk),
        cabs_eq_of_nonneg (nat_isReal hk) (NAT_1.th2 hk)]
    exact hk

/-- SEQM_3:42 (Th42) — For i, j, n, m ∈ NAT, |i - j| + |n - m| = 1 ↔ (|i - j| = 1 ∧ n = m) ∨ (|n - m| = 1 ∧ i = j). -/
theorem th42 {i j n m : TarskiSet.{u}} (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) :
    COMPLEX1.cabs (i -ᶜ j) +ᶜ COMPLEX1.cabs (n -ᶜ m) = FUNCT_3.one ↔
      (COMPLEX1.cabs (i -ᶜ j) = FUNCT_3.one ∧ n = m) ∨
      (COMPLEX1.cabs (n -ᶜ m) = FUNCT_3.one ∧ i = j) := by
  have haN := cabs_nat_sub_isNatural hi hj
  have hbN := cabs_nat_sub_isNatural hn hm
  constructor
  · intro hsum
    rcases NAT_1.th6 haN with ha0 | ⟨a', ha', haeq⟩
    · right
      rw [ha0, zero_add_c (nat_isComplex hbN)] at hsum
      have hij : i -ᶜ j = ∅ := COMPLEX1.th45 (XCMPLX_0.sub_isComplex (nat_isComplex hi) (nat_isComplex hj)) ha0
      exact ⟨hsum, XCMPLX_1.th15 (nat_isComplex hi) (nat_isComplex hj) hij⟩
    · rcases NAT_1.th6 hbN with hb0 | ⟨b', hb', hbeq⟩
      · left
        rw [hb0, add_zero_c (nat_isComplex haN)] at hsum
        have hnm : n -ᶜ m = ∅ := COMPLEX1.th45 (XCMPLX_0.sub_isComplex (nat_isComplex hn) (nat_isComplex hm)) hb0
        exact ⟨hsum, XCMPLX_1.th15 (nat_isComplex hn) (nat_isComplex hm) hnm⟩
      · exfalso
        have ha1 : FUNCT_3.one ≤ᵉ COMPLEX1.cabs (i -ᶜ j) := by
          rw [haeq, XCMPLX_0.add_comm (nat_isComplex ha') one_isComplex]
          exact NAT_1.th11 one_isNatural ha'
        have hb1 : FUNCT_3.one ≤ᵉ COMPLEX1.cabs (n -ᶜ m) := by
          rw [hbeq, XCMPLX_0.add_comm (nat_isComplex hb') one_isComplex]
          exact NAT_1.th11 one_isNatural hb'
        have h2 : (FUNCT_3.one +ᶜ FUNCT_3.one) ≤ᵉ FUNCT_3.one := by
          have h := XREAL_1.th7 one_isReal (nat_isReal haN) one_isReal (nat_isReal hbN) ha1 hb1
          rwa [hsum] at h
        exact not_lt_of_le_r (XREAL_0.add_isReal one_isReal one_isReal) one_isReal h2
          (XREAL_1.th29 one_isReal one_isReal zero_lt_one)
  · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · rw [h1, XCMPLX_1.th14 (nat_isComplex hn), COMPLEX1.th44, add_zero_c one_isComplex]
    · rw [h1, XCMPLX_1.th14 (nat_isComplex hi), COMPLEX1.th44, zero_add_c one_isComplex]

/-- SEQM_3:43 (Th43) — For n ∈ NAT, 1 < n ↔ ∃ m ∈ NAT, n = m + 1 ∧ 0 < m. -/
theorem th43 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_3.one <ᵉ n ↔ ∃ m, ORDINAL1.isNatural m ∧ n = m +ᶜ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) <ᵉ m := by
  constructor
  · intro h1n
    rcases NAT_1.th6 hn with rfl | ⟨m, hm, rfl⟩
    · exact (not_lt_of_le_r zero_isReal one_isReal zero_lt_one.1 h1n).elim
    · refine ⟨m, hm, rfl, ?_⟩
      by_cases hm0 : m = ∅
      · subst hm0; rw [zero_add_c one_isComplex] at h1n; exact (h1n.2 rfl).elim
      · exact NAT_1.th3 hm (Ne.symm hm0)
  · rintro ⟨m, hm, rfl, hpos⟩
    have h := XREAL_1.th8 zero_isReal (nat_isReal hm) one_isReal one_isReal hpos (XXREAL_0.le_refl one_isExtReal)
    rwa [zero_add_c one_isComplex] at h

/-- SEQM_3:44 (Th44) — For f : FinSequence, len f = m + 1 ∧ n ∈ dom f ∧ k ∈ Seg m → Del(f, n).k = f.k ∨ Del(f, n).k = f.(k + 1). -/
theorem th44 {f n m k : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f)
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m) (hk : ORDINAL1.isNatural k)
    (hlen : FINSEQ_1.len f = m +ᶜ FUNCT_3.one) (hndom : n ∈ RELAT_1.dom f) (hkS : k ∈ FINSEQ_1.Seg m) :
    FUNCT_1.apply (FINSEQ_3.Del f n) k = FUNCT_1.apply f k ∨
    FUNCT_1.apply (FINSEQ_3.Del f n) k = FUNCT_1.apply f (k +ᶜ FUNCT_3.one) := by
  have hkm : k ≤ᵉ m := ((FINSEQ_1.th1 hk).mp hkS).2
  rcases le_or_lt_r (nat_isReal hn) (nat_isReal hk) with hnk | hkn
  · exact Or.inr (FINSEQ_3.th111 hf hk hm hn hlen hndom hnk hkm)
  · exact Or.inl (FINSEQ_3.th110 hf hk hn hkn)

/-- SEQM_3:def 10 — Redefinition of isConstant for FinSequence. -/
theorem def10 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequence f) :
    FUNCT_1.isConstant f ↔
      ∀ n m, ORDINAL1.isNatural n → ORDINAL1.isNatural m →
        n ∈ RELAT_1.dom f → m ∈ RELAT_1.dom f → FUNCT_1.apply f n = FUNCT_1.apply f m := by
  constructor
  · intro hc n m _ _ hn hm; exact hc n m hn hm
  · intro h x y hx hy
    have hdom : RELAT_1.dom f = FINSEQ_1.Seg (FINSEQ_1.len f) := (FINSEQ_1.def3 hf).symm
    have hxS : x ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := hdom ▸ hx
    have hyS : y ∈ FINSEQ_1.Seg (FINSEQ_1.len f) := hdom ▸ hy
    have hxN : ORDINAL1.isNatural x := mem_NAT_isNatural (FINSEQ_1.seg_subset_NAT (FINSEQ_1.len f) x hxS)
    have hyN : ORDINAL1.isNatural y := mem_NAT_isNatural (FINSEQ_1.seg_subset_NAT (FINSEQ_1.len f) y hyS)
    exact h x y hxN hyN hx hy

/-! ## Discrete Intermediate Value Theorems (Th45-Th46) -/

private theorem seg_mem_isNatural {n k : TarskiSet.{u}} (hk : k ∈ FINSEQ_1.Seg n) :
    ORDINAL1.isNatural k :=
  mem_NAT_isNatural (FINSEQ_1.seg_subset_NAT n k hk)

private theorem len_pos_of_ne_empty {v : TarskiSet.{u}} (hv : FINSEQ_1.isFinSequence v)
    (hne : v ≠ ∅) : FUNCT_3.one ≤ᵉ FINSEQ_1.len v := by
  have hlenN := FINSEQ_1.len_isNatural hv
  by_cases h0 : FINSEQ_1.len v = ∅
  · exfalso
    have hdom0 : RELAT_1.dom v = ∅ := by rw [← FINSEQ_1.def3 hv, h0, FINSEQ_1.seg_zero]
    exact hne (RELAT_1.th41 hv.1.1 (Or.inl hdom0))
  · exact nat_one_le_of_ne_zero hlenN h0

/-- SEQM_3:45 (Th45) — At the last index m where v.m = i, if i + 1 ∈ Seg n and v.(len v) = n, then m + 1 ∈ dom v and v.(m + 1) = i + 1. -/
theorem th45 {v n i m : TarskiSet.{u}}
    (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v)
    (hn : ORDINAL1.isNatural n) (hi : ORDINAL1.isNatural i) (hm : ORDINAL1.isNatural m)
    (_hne : v ≠ ∅) (hrng : RELAT_1.rng v ⊆ FINSEQ_1.Seg n)
    (hend : FUNCT_1.apply v (FINSEQ_1.len v) = n)
    (hstep : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k ≤ᵉ (FINSEQ_1.len v -ᶜ FUNCT_3.one) →
      ∀ r s, XREAL_0.isReal r → XREAL_0.isReal s →
        r = FUNCT_1.apply v k → s = FUNCT_1.apply v (k +ᶜ FUNCT_3.one) →
          COMPLEX1.cabs (r -ᶜ s) = FUNCT_3.one ∨ r = s)
    (hiS : i ∈ FINSEQ_1.Seg n) (hi1S : (i +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg n)
    (hmdom : m ∈ RELAT_1.dom v) (hvm : FUNCT_1.apply v m = i)
    (hlast : ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom v → FUNCT_1.apply v k = i → k ≤ᵉ m) :
    (m +ᶜ FUNCT_3.one) ∈ RELAT_1.dom v ∧ FUNCT_1.apply v (m +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one := by
  have hlenN := FINSEQ_1.len_isNatural hv.1
  have ⟨h1m, hmlen⟩ := (FINSEQ_3.th25 hv.1 hm).mp hmdom
  have hi1N := NAT_1.add_isNatural hi one_isNatural
  have hmlt : m <ᵉ FINSEQ_1.len v := by
    refine ⟨hmlen, fun heq => ?_⟩
    have hin : i = n := hvm.symm.trans (heq ▸ hend)
    have hle : (i +ᶜ FUNCT_3.one) ≤ᵉ n := ((FINSEQ_1.th1 hi1N).mp hi1S).2
    rw [hin] at hle
    exact not_lt_of_le_r (nat_isReal (NAT_1.add_isNatural hn one_isNatural)) (nat_isReal hn) hle (lt_succ_nat hn)
  have hm1N := NAT_1.add_isNatural hm one_isNatural
  have hm1_le : (m +ᶜ FUNCT_3.one) ≤ᵉ FINSEQ_1.len v := nat_succ_le_of_lt hm hlenN hmlt
  have h1_le_m1 : FUNCT_3.one ≤ᵉ (m +ᶜ FUNCT_3.one) :=
    le_trans_r one_isReal (nat_isReal hm) (nat_isReal hm1N) h1m (lt_succ_nat hm).1
  have hm1dom : (m +ᶜ FUNCT_3.one) ∈ RELAT_1.dom v :=
    (FINSEQ_3.th25 hv.1 hm1N).mpr ⟨h1_le_m1, hm1_le⟩
  refine ⟨hm1dom, ?_⟩
  have hmlen_sub : m ≤ᵉ (FINSEQ_1.len v -ᶜ FUNCT_3.one) := by
    have h := (XREAL_1.th9 (nat_isReal hm1N) (nat_isReal hlenN) one_isReal).mp hm1_le
    rwa [← XCMPLX_1.th26 (nat_isComplex hm) one_isComplex] at h
  have hvm1_seg : FUNCT_1.apply v (m +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg n :=
    hrng _ (FUNCT_1.th3 hv.1.1.2 hm1dom)
  have hvm1N : ORDINAL1.isNatural (FUNCT_1.apply v (m +ᶜ FUNCT_3.one)) := seg_mem_isNatural hvm1_seg
  have hvm1R := nat_isReal hvm1N
  have hst := hstep m hm h1m hmlen_sub i (FUNCT_1.apply v (m +ᶜ FUNCT_3.one))
    (nat_isReal hi) hvm1R hvm.symm rfl
  rcases hst with habs | heq
  · rcases (th41 (nat_isReal hi) hvm1R).mp habs with ⟨_, hi_eq⟩ | ⟨_, hvm1_eq⟩
    · exfalso
      have hvm1_lt_i : FUNCT_1.apply v (m +ᶜ FUNCT_3.one) <ᵉ i := by
        rw [hi_eq]; exact lt_succ_nat hvm1N
      have hall_lt : ∀ d, ORDINAL1.isNatural d →
          ((m +ᶜ FUNCT_3.one) +ᶜ d) ≤ᵉ FINSEQ_1.len v →
            FUNCT_1.apply v ((m +ᶜ FUNCT_3.one) +ᶜ d) <ᵉ i := by
        intro d hd
        refine NAT_1.sch_NatInd (fun t =>
          ((m +ᶜ FUNCT_3.one) +ᶜ t) ≤ᵉ FINSEQ_1.len v →
            FUNCT_1.apply v ((m +ᶜ FUNCT_3.one) +ᶜ t) <ᵉ i) ?_ ?_ d hd
        · intro _
          rw [add_zero_c (nat_isComplex hm1N)]
          exact hvm1_lt_i
        · intro t ht ih hle_next
          let k := (m +ᶜ FUNCT_3.one) +ᶜ t
          have hkN : ORDINAL1.isNatural k := NAT_1.add_isNatural hm1N ht
          have hk1N : ORDINAL1.isNatural (k +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hkN one_isNatural
          have hle_next' : (k +ᶜ FUNCT_3.one) ≤ᵉ FINSEQ_1.len v := by
            rwa [XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex ht) one_isComplex] at hle_next
          have hk_le : k ≤ᵉ FINSEQ_1.len v :=
            le_trans_r (nat_isReal hkN) (nat_isReal hk1N) (nat_isReal hlenN) (lt_succ_nat hkN).1 hle_next'
          have hvk_lt_i : FUNCT_1.apply v k <ᵉ i := ih hk_le
          have h1k : FUNCT_3.one ≤ᵉ k :=
            le_trans_r one_isReal (nat_isReal hm1N) (nat_isReal hkN) h1_le_m1 (NAT_1.th11 hm1N ht)
          have hk_dom : k ∈ RELAT_1.dom v := (FINSEQ_3.th25 hv.1 hkN).mpr ⟨h1k, hk_le⟩
          have hk1_dom : (k +ᶜ FUNCT_3.one) ∈ RELAT_1.dom v :=
            (FINSEQ_3.th25 hv.1 hk1N).mpr ⟨le_trans_r one_isReal (nat_isReal hkN) (nat_isReal hk1N) h1k (lt_succ_nat hkN).1, hle_next'⟩
          have hvkN : ORDINAL1.isNatural (FUNCT_1.apply v k) :=
            seg_mem_isNatural (hrng _ (FUNCT_1.th3 hv.1.1.2 hk_dom))
          have hvk1N : ORDINAL1.isNatural (FUNCT_1.apply v (k +ᶜ FUNCT_3.one)) :=
            seg_mem_isNatural (hrng _ (FUNCT_1.th3 hv.1.1.2 hk1_dom))
          have hk_sub : k ≤ᵉ (FINSEQ_1.len v -ᶜ FUNCT_3.one) := by
            have h := (XREAL_1.th9 (nat_isReal hk1N) (nat_isReal hlenN) one_isReal).mp hle_next'
            rwa [← XCMPLX_1.th26 (nat_isComplex hkN) one_isComplex] at h
          have hvk1_ne_i : FUNCT_1.apply v (k +ᶜ FUNCT_3.one) ≠ i := by
            intro heqi
            have hle_m := hlast (k +ᶜ FUNCT_3.one) hk1N hk1_dom heqi
            have hm_lt : m <ᵉ (k +ᶜ FUNCT_3.one) :=
              lt_of_lt_of_le_r (nat_isReal hm) (nat_isReal hm1N) (nat_isReal hk1N)
                (lt_succ_nat hm) (le_trans_r (nat_isReal hm1N) (nat_isReal hkN) (nat_isReal hk1N)
                  (NAT_1.th11 hm1N ht) (lt_succ_nat hkN).1)
            exact not_lt_of_le_r (nat_isReal hk1N) (nat_isReal hm) hle_m hm_lt
          rw [XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex ht) one_isComplex]
          rcases hstep k hkN h1k hk_sub (FUNCT_1.apply v k) (FUNCT_1.apply v (k +ᶜ FUNCT_3.one))
              (nat_isReal hvkN) (nat_isReal hvk1N) rfl rfl with habs' | heq'
          · rcases (th41 (nat_isReal hvkN) (nat_isReal hvk1N)).mp habs' with ⟨hgt, _⟩ | ⟨_, hinc'⟩
            · exact lt_trans_r (nat_isReal hvk1N) (nat_isReal hvkN) (nat_isReal hi) hgt hvk_lt_i
            · have hle_i : FUNCT_1.apply v (k +ᶜ FUNCT_3.one) ≤ᵉ i := by
                rw [hinc']; exact nat_succ_le_of_lt hvkN hi hvk_lt_i
              exact ⟨hle_i, hvk1_ne_i⟩
          · rw [← heq']; exact hvk_lt_i
      obtain ⟨d, hdN, hdeq⟩ := NAT_1.th10 hm1N hlenN hm1_le
      have hlen_lt_i : FUNCT_1.apply v (FINSEQ_1.len v) <ᵉ i := by
        rw [hdeq]; exact hall_lt d hdN (hdeq ▸ XXREAL_0.le_refl (nat_isExtReal hlenN))
      rw [hend] at hlen_lt_i
      have hi_le_n : i ≤ᵉ n := ((FINSEQ_1.th1 hi).mp hiS).2
      exact not_lt_of_le_r (nat_isReal hi) (nat_isReal hn) hi_le_n hlen_lt_i
    · exact hvm1_eq
  · exfalso
    have hle_m := hlast (m +ᶜ FUNCT_3.one) hm1N hm1dom heq.symm
    exact not_lt_of_le_r (nat_isReal hm1N) (nat_isReal hm) hle_m (lt_succ_nat hm)

/-- SEQM_3:46 (Th46) — Discrete intermediate value theorem & strict positivity after last occurrence. -/
theorem th46 {v n : TarskiSet.{u}}
    (hv : FINSEQ_1.isFinSequenceOf NUMBERS.REAL v) (hn : ORDINAL1.isNatural n)
    (hne : v ≠ ∅) (hrng : RELAT_1.rng v ⊆ FINSEQ_1.Seg n)
    (hstart : FUNCT_1.apply v FUNCT_3.one = FUNCT_3.one)
    (hend : FUNCT_1.apply v (FINSEQ_1.len v) = n)
    (hstep : ∀ k, ORDINAL1.isNatural k → FUNCT_3.one ≤ᵉ k → k ≤ᵉ (FINSEQ_1.len v -ᶜ FUNCT_3.one) →
      ∀ r s, XREAL_0.isReal r → XREAL_0.isReal s →
        r = FUNCT_1.apply v k → s = FUNCT_1.apply v (k +ᶜ FUNCT_3.one) →
          COMPLEX1.cabs (r -ᶜ s) = FUNCT_3.one ∨ r = s) :
    (∀ i, ORDINAL1.isNatural i → i ∈ FINSEQ_1.Seg n → ∃ k, ORDINAL1.isNatural k ∧ k ∈ RELAT_1.dom v ∧ FUNCT_1.apply v k = i) ∧
    (∀ m k i r, ORDINAL1.isNatural m → ORDINAL1.isNatural k → ORDINAL1.isNatural i → XREAL_0.isReal r →
      m ∈ RELAT_1.dom v → FUNCT_1.apply v m = i →
      (∀ j, ORDINAL1.isNatural j → j ∈ RELAT_1.dom v → FUNCT_1.apply v j = i → j ≤ᵉ m) →
      m <ᵉ k → k ∈ RELAT_1.dom v → r = FUNCT_1.apply v k → i <ᵉ r) := by
  have hlenN := FINSEQ_1.len_isNatural hv.1
  have h1_le_len : FUNCT_3.one ≤ᵉ FINSEQ_1.len v := len_pos_of_ne_empty hv.1 hne
  have h1dom : FUNCT_3.one ∈ RELAT_1.dom v :=
    (FINSEQ_3.th25 hv.1 one_isNatural).mpr ⟨XXREAL_0.le_refl one_isExtReal, h1_le_len⟩
  have max_of_occ : ∀ i, (∃ k, ORDINAL1.isNatural k ∧ k ∈ RELAT_1.dom v ∧ FUNCT_1.apply v k = i) →
      ∃ m, ORDINAL1.isNatural m ∧ m ∈ RELAT_1.dom v ∧ FUNCT_1.apply v m = i ∧
        ∀ j, ORDINAL1.isNatural j → j ∈ RELAT_1.dom v → FUNCT_1.apply v j = i → j ≤ᵉ m := by
    intro i ⟨k0, hk0N, hk0dom, hk0eq⟩
    have haux : ∀ L, ORDINAL1.isNatural L →
        (∃ k, ORDINAL1.isNatural k ∧ k ≤ᵉ L ∧ k ∈ RELAT_1.dom v ∧ FUNCT_1.apply v k = i) →
        ∃ m, ORDINAL1.isNatural m ∧ m ≤ᵉ L ∧ m ∈ RELAT_1.dom v ∧ FUNCT_1.apply v m = i ∧
          ∀ j, ORDINAL1.isNatural j → j ≤ᵉ L → j ∈ RELAT_1.dom v → FUNCT_1.apply v j = i → j ≤ᵉ m := by
      intro L hL
      refine NAT_1.sch_NatInd (fun B =>
        (∃ k, ORDINAL1.isNatural k ∧ k ≤ᵉ B ∧ k ∈ RELAT_1.dom v ∧ FUNCT_1.apply v k = i) →
        ∃ m, ORDINAL1.isNatural m ∧ m ≤ᵉ B ∧ m ∈ RELAT_1.dom v ∧ FUNCT_1.apply v m = i ∧
          ∀ j, ORDINAL1.isNatural j → j ≤ᵉ B → j ∈ RELAT_1.dom v → FUNCT_1.apply v j = i → j ≤ᵉ m)
        ?_ ?_ L hL
      · rintro ⟨k, hkN, hk0, hkdom, hkeq⟩
        have hke0 : k = ∅ := le_antisymm_r (nat_isReal hkN) zero_isReal hk0 (NAT_1.th2 hkN)
        subst hke0
        exact ⟨∅, zero_isNatural, XXREAL_0.le_refl zero_isExtReal, hkdom, hkeq,
          fun j _ hj0 _ _ => hj0⟩
      · intro B hB ih hex
        have hB1 := NAT_1.add_isNatural hB one_isNatural
        by_cases htop : (B +ᶜ FUNCT_3.one) ∈ RELAT_1.dom v ∧ FUNCT_1.apply v (B +ᶜ FUNCT_3.one) = i
        · exact ⟨B +ᶜ FUNCT_3.one, hB1, XXREAL_0.le_refl (nat_isExtReal hB1), htop.1, htop.2,
            fun j _ hjle _ _ => hjle⟩
        · obtain ⟨k, hkN, hkle, hkdom, hkeq⟩ := hex
          have hkB : k ≤ᵉ B := by
            rcases NAT_1.th8 hkN hB hkle with h | heq
            · exact h
            · subst heq; exact (htop ⟨hkdom, hkeq⟩).elim
          obtain ⟨m, hmN, hmB, hmdom, hmeq, hmax⟩ := ih ⟨k, hkN, hkB, hkdom, hkeq⟩
          refine ⟨m, hmN, le_trans_r (nat_isReal hmN) (nat_isReal hB) (nat_isReal hB1) hmB (lt_succ_nat hB).1,
            hmdom, hmeq, fun j hjN hjle hjdom hjeq => ?_⟩
          rcases NAT_1.th8 hjN hB hjle with h | heq
          · exact hmax j hjN h hjdom hjeq
          · subst heq; exact (htop ⟨hjdom, hjeq⟩).elim
    obtain ⟨m, hmN, _, hmdom, hmeq, hmax⟩ :=
      haux (FINSEQ_1.len v) hlenN ⟨k0, hk0N, ((FINSEQ_3.th25 hv.1 hk0N).mp hk0dom).2, hk0dom, hk0eq⟩
    exact ⟨m, hmN, hmdom, hmeq, fun j hjN hjdom hjeq =>
      hmax j hjN ((FINSEQ_3.th25 hv.1 hjN).mp hjdom).2 hjdom hjeq⟩
  have hpart1 : ∀ i, ORDINAL1.isNatural i → i ∈ FINSEQ_1.Seg n →
      ∃ k, ORDINAL1.isNatural k ∧ k ∈ RELAT_1.dom v ∧ FUNCT_1.apply v k = i := by
    intro i hi
    refine NAT_1.sch_NatInd (fun j => j ∈ FINSEQ_1.Seg n →
        ∃ k, ORDINAL1.isNatural k ∧ k ∈ RELAT_1.dom v ∧ FUNCT_1.apply v k = j) ?_ ?_ i hi
    · intro h0
      have h10 := ((FINSEQ_1.th1 zero_isNatural).mp h0).1
      exact (not_lt_of_le_r one_isReal zero_isReal h10 zero_lt_one).elim
    · intro j hj ih hj1S
      by_cases hj0 : j = ∅
      · subst hj0
        rw [zero_add_c one_isComplex]
        exact ⟨FUNCT_3.one, one_isNatural, h1dom, hstart⟩
      · have h1j : FUNCT_3.one ≤ᵉ j := nat_one_le_of_ne_zero hj hj0
        have hj1N := NAT_1.add_isNatural hj one_isNatural
        have hj_le_n : j ≤ᵉ n :=
          le_trans_r (nat_isReal hj) (nat_isReal hj1N) (nat_isReal hn) (lt_succ_nat hj).1
            ((FINSEQ_1.th1 hj1N).mp hj1S).2
        have hjS : j ∈ FINSEQ_1.Seg n := (FINSEQ_1.th1 hj).mpr ⟨h1j, hj_le_n⟩
        obtain ⟨m, hmN, hmdom, hvm, hlast⟩ := max_of_occ j (ih hjS)
        have ⟨hm1dom, hvm1⟩ := th45 hv hn hj hmN hne hrng hend hstep hjS hj1S hmdom hvm hlast
        exact ⟨m +ᶜ FUNCT_3.one, NAT_1.add_isNatural hmN one_isNatural, hm1dom, hvm1⟩
  refine ⟨hpart1, ?_⟩
  intro m k i r hmN hkN hiN _hr hmdom hvm hlast hmk hkdom hr_eq
  rw [hr_eq]
  have hiS : i ∈ FINSEQ_1.Seg n := hvm ▸ hrng _ (FUNCT_1.th3 hv.1.1.2 hmdom)
  have ⟨h1m, _⟩ := (FINSEQ_3.th25 hv.1 hmN).mp hmdom
  have ⟨_, hklen⟩ := (FINSEQ_3.th25 hv.1 hkN).mp hkdom
  have hm1N := NAT_1.add_isNatural hmN one_isNatural
  have hm1_le_k : (m +ᶜ FUNCT_3.one) ≤ᵉ k := nat_succ_le_of_lt hmN hkN hmk
  have h1_le_m1 : FUNCT_3.one ≤ᵉ (m +ᶜ FUNCT_3.one) :=
    le_trans_r one_isReal (nat_isReal hmN) (nat_isReal hm1N) h1m (lt_succ_nat hmN).1
  have hi_ne_n : i ≠ n := by
    intro hin
    have hlen_dom : FINSEQ_1.len v ∈ RELAT_1.dom v :=
      (FINSEQ_3.th25 hv.1 hlenN).mpr ⟨h1_le_len, XXREAL_0.le_refl (nat_isExtReal hlenN)⟩
    have hlen_le_m := hlast (FINSEQ_1.len v) hlenN hlen_dom (hend.trans hin.symm)
    exact not_lt_of_le_r (nat_isReal hkN) (nat_isReal hmN)
      (le_trans_r (nat_isReal hkN) (nat_isReal hlenN) (nat_isReal hmN) hklen hlen_le_m) hmk
  have hi_lt_n : i <ᵉ n := ⟨((FINSEQ_1.th1 hiN).mp hiS).2, hi_ne_n⟩
  have hi1N := NAT_1.add_isNatural hiN one_isNatural
  have hi1S : (i +ᶜ FUNCT_3.one) ∈ FINSEQ_1.Seg n :=
    (FINSEQ_1.th1 hi1N).mpr ⟨le_trans_r one_isReal (nat_isReal hiN) (nat_isReal hi1N)
      ((FINSEQ_1.th1 hiN).mp hiS).1 (lt_succ_nat hiN).1, nat_succ_le_of_lt hiN hn hi_lt_n⟩
  have hvm1_eq : FUNCT_1.apply v (m +ᶜ FUNCT_3.one) = i +ᶜ FUNCT_3.one :=
    (th45 hv hn hiN hmN hne hrng hend hstep hiS hi1S hmdom hvm hlast).2
  have hall_gt : ∀ d, ORDINAL1.isNatural d →
      ((m +ᶜ FUNCT_3.one) +ᶜ d) ≤ᵉ FINSEQ_1.len v →
        i <ᵉ FUNCT_1.apply v ((m +ᶜ FUNCT_3.one) +ᶜ d) := by
    intro d hd
    refine NAT_1.sch_NatInd (fun t =>
      ((m +ᶜ FUNCT_3.one) +ᶜ t) ≤ᵉ FINSEQ_1.len v →
        i <ᵉ FUNCT_1.apply v ((m +ᶜ FUNCT_3.one) +ᶜ t)) ?_ ?_ d hd
    · intro _
      rw [add_zero_c (nat_isComplex hm1N), hvm1_eq]
      exact lt_succ_nat hiN
    · intro t ht ih hle_next
      let p := (m +ᶜ FUNCT_3.one) +ᶜ t
      have hpN : ORDINAL1.isNatural p := NAT_1.add_isNatural hm1N ht
      have hp1N : ORDINAL1.isNatural (p +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hpN one_isNatural
      have hle_next' : (p +ᶜ FUNCT_3.one) ≤ᵉ FINSEQ_1.len v := by
        rwa [XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex ht) one_isComplex] at hle_next
      have hp_le : p ≤ᵉ FINSEQ_1.len v :=
        le_trans_r (nat_isReal hpN) (nat_isReal hp1N) (nat_isReal hlenN) (lt_succ_nat hpN).1 hle_next'
      have hvp_gt_i : i <ᵉ FUNCT_1.apply v p := ih hp_le
      have h1p : FUNCT_3.one ≤ᵉ p :=
        le_trans_r one_isReal (nat_isReal hm1N) (nat_isReal hpN) h1_le_m1 (NAT_1.th11 hm1N ht)
      have hp_dom : p ∈ RELAT_1.dom v := (FINSEQ_3.th25 hv.1 hpN).mpr ⟨h1p, hp_le⟩
      have hp1_dom : (p +ᶜ FUNCT_3.one) ∈ RELAT_1.dom v :=
        (FINSEQ_3.th25 hv.1 hp1N).mpr ⟨le_trans_r one_isReal (nat_isReal hpN) (nat_isReal hp1N) h1p (lt_succ_nat hpN).1, hle_next'⟩
      have hvpN : ORDINAL1.isNatural (FUNCT_1.apply v p) :=
        seg_mem_isNatural (hrng _ (FUNCT_1.th3 hv.1.1.2 hp_dom))
      have hvp1N : ORDINAL1.isNatural (FUNCT_1.apply v (p +ᶜ FUNCT_3.one)) :=
        seg_mem_isNatural (hrng _ (FUNCT_1.th3 hv.1.1.2 hp1_dom))
      have hp_sub : p ≤ᵉ (FINSEQ_1.len v -ᶜ FUNCT_3.one) := by
        have h := (XREAL_1.th9 (nat_isReal hp1N) (nat_isReal hlenN) one_isReal).mp hle_next'
        rwa [← XCMPLX_1.th26 (nat_isComplex hpN) one_isComplex] at h
      have hvp1_ne_i : i ≠ FUNCT_1.apply v (p +ᶜ FUNCT_3.one) := by
        intro heqi
        have hle_m := hlast (p +ᶜ FUNCT_3.one) hp1N hp1_dom heqi.symm
        have hm_lt : m <ᵉ (p +ᶜ FUNCT_3.one) :=
          lt_of_lt_of_le_r (nat_isReal hmN) (nat_isReal hm1N) (nat_isReal hp1N)
            (lt_succ_nat hmN) (le_trans_r (nat_isReal hm1N) (nat_isReal hpN) (nat_isReal hp1N)
              (NAT_1.th11 hm1N ht) (lt_succ_nat hpN).1)
        exact not_lt_of_le_r (nat_isReal hp1N) (nat_isReal hmN) hle_m hm_lt
      rw [XCMPLX_1.th1 (nat_isComplex hm1N) (nat_isComplex ht) one_isComplex]
      rcases hstep p hpN h1p hp_sub (FUNCT_1.apply v p) (FUNCT_1.apply v (p +ᶜ FUNCT_3.one))
          (nat_isReal hvpN) (nat_isReal hvp1N) rfl rfl with habs' | heq'
      · rcases (th41 (nat_isReal hvpN) (nat_isReal hvp1N)).mp habs' with ⟨_, hdec'⟩ | ⟨hlt', _⟩
        · have hi_le : i ≤ᵉ FUNCT_1.apply v (p +ᶜ FUNCT_3.one) := by
            have h := nat_succ_le_of_lt hiN hvpN hvp_gt_i
            rw [hdec'] at h
            exact (XREAL_1.th6 (nat_isReal hiN) (nat_isReal hvp1N) one_isReal).mpr h
          exact ⟨hi_le, hvp1_ne_i⟩
        · exact lt_trans_r (nat_isReal hiN) (nat_isReal hvpN) (nat_isReal hvp1N) hvp_gt_i hlt'
      · rw [← heq']; exact hvp_gt_i
  obtain ⟨d, hdN, hdeq⟩ := NAT_1.th10 hm1N hkN hm1_le_k
  rw [hdeq]; exact hall_gt d hdN (hdeq ▸ hklen)

end SEQM_3
