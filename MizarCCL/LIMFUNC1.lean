module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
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
public import MizarCCL.FUNCOP_1
public import MizarCCL.PARTFUN1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.SEQ_2
public import MizarCCL.COMSEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.SEQ_4
public import MizarCCL.RFUNCT_1
public import MizarCCL.RFUNCT_2
public import MizarCCL.PROB_1

/-!
# LIMFUNC1 — The Limit of a Real Function at Infinity. Halflines. Real Sequence Divergent to Infinity

Translation of vendor/mml/limfunc1.miz (115 theorems, 13 definitions, 1 synonym,
0 registrations, 0 schemes, 0 canceled).
-/

@[expose] public section

namespace LIMFUNC1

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

private theorem mem_NAT_isNatural {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : ORDINAL1.isNatural n :=
  (ORDINAL1.def12 n).mpr hn

private theorem nat_isReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n hn

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := nat_isReal NUMBERS.zero_mem_NAT
private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := rc zero_isReal

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
  apply TARSKI.th1; intro x
  constructor
  · intro hx; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
  · intro hx; rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
    · exact ((XBOOLE_0.empty_iff x).mp h0).elim
    · exact h1

private theorem one_mem_NAT : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT := by
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := nat_isReal one_mem_NAT
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := rc one_isReal

private theorem two_isReal : XREAL_0.isReal (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.add_isReal one_isReal one_isReal

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  have h1 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one := NAT_1.th2 (mem_NAT_isNatural one_mem_NAT)
  refine ⟨h1, fun h => ?_⟩
  have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a := by
  have h := XCMPLX_1.th27 ha ha
  rw [XCMPLX_1.th14 ha] at h
  exact h.symm

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_comm ha zero_isComplex, zero_add_c ha]

private theorem neg_zero_c : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  have h := XCMPLX_0.def6 zero_isComplex
  rwa [zero_add_c (XCMPLX_0.neg_isComplex zero_isComplex)] at h

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a -ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.def8, neg_zero_c, add_zero_c ha]

private theorem neg_add_self_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (-ᶜ a) +ᶜ a = ∅ := by
  rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex ha) ha, XCMPLX_0.def6 ha]

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a *ᶜ FUNCT_3.one = a := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := zero_lt_one.2.symm
  have h := XCMPLX_1.th88 ha one_isComplex h1
  rw [XCMPLX_1.th60 one_isComplex h1] at h
  exact h.symm

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex ha, mul_one_c ha]

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  have hm := XCMPLX_0.mul_isComplex ha zero_isComplex
  exact XCMPLX_1.th3 hm hm (by rw [← XCMPLX_1.th8 ha zero_isComplex zero_isComplex, zero_add_c zero_isComplex])

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm zero_isComplex ha, mul_zero_c ha]

private theorem neg_mul_neg_c {a b : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) (hb : XCMPLX_0.isComplex b) :
    (-ᶜ a) *ᶜ (-ᶜ b) = a *ᶜ b := by
  rw [XCMPLX_1.th174 ha (XCMPLX_0.neg_isComplex hb),
      XCMPLX_0.mul_comm ha (XCMPLX_0.neg_isComplex hb),
      XCMPLX_1.th174 hb ha, XCMPLX_0.mul_comm hb ha,
      XCMPLX_0.neg_involutive (XCMPLX_0.mul_isComplex ha hb)]

private theorem zero_div_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) :
    (∅ : TarskiSet.{u}) /ᶜ a = ∅ := by
  rw [XCMPLX_0.def9, zero_mul_c (XCMPLX_0.inv_isComplex ha)]

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h := XREAL_1.th8 zero_isReal one_isReal zero_isReal one_isReal zero_lt_one zero_lt_one.1
  rwa [zero_add_c zero_isComplex] at h

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ := fun h => by
  have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
  rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

private theorem NAT_nonempty : (NUMBERS.NAT : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ NUMBERS.zero_mem_NAT)

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a ≤ᵉ a :=
  XXREAL_0.le_refl (re ha)

private theorem le_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (re ha) (re hb) (re hc) h1 h2

private theorem lt_trans_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a <ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2.1, fun heq =>
    h1.2 (XXREAL_0.th1 (re ha) (re hb) h1.1 (heq ▸ h2.1))⟩

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1 h2.1, fun heq =>
    h2.2 (XXREAL_0.th1 (re hb) (re hc) h2.1 (heq ▸ h1))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc h1.1 h2, fun heq =>
    h1.2 (XXREAL_0.th1 (re ha) (re hb) h1.1 (heq.symm ▸ h2))⟩

private theorem le_total_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (re ha) (re hb)

private theorem not_lt_of_le_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (h : a ≤ᵉ b) : ¬ b <ᵉ a :=
  fun hlt => hlt.2 (XXREAL_0.th1 (re hb) (re ha) hlt.1 h)

private theorem le_of_not_lt_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (h : ¬ b <ᵉ a) : a ≤ᵉ b := by
  rcases le_total_r ha hb with h1 | h2
  · exact h1
  · by_cases heq : b = a
    · subst heq; exact le_refl_r hb
    · exact (h ⟨h2, heq⟩).elim

private theorem lt_of_not_le_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (h : ¬ b ≤ᵉ a) : a <ᵉ b := by
  rcases le_total_r ha hb with h1 | h2
  · exact ⟨h1, fun heq => h (heq ▸ le_refl_r ha)⟩
  · exact (h h2).elim

private theorem neg_le_neg_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (h : a ≤ᵉ b) : (-ᶜ b) ≤ᵉ (-ᶜ a) :=
  (XREAL_1.th24 ha hb).mp h

private theorem neg_lt_neg_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hb : XREAL_0.isReal b) (h : a <ᵉ b) : (-ᶜ b) <ᵉ (-ᶜ a) := by
  refine ⟨neg_le_neg_r ha hb h.1, fun heq => h.2 ?_⟩
  have h1 := congrArg (fun z => -ᶜ z) heq
  rw [XCMPLX_0.neg_involutive (rc hb), XCMPLX_0.neg_involutive (rc ha)] at h1
  exact h1.symm

private theorem neg_lt_zero_iff {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (-ᶜ a) <ᵉ (∅ : TarskiSet.{u}) ↔ (∅ : TarskiSet.{u}) <ᵉ a := by
  constructor
  · intro h
    have h' := neg_lt_neg_r (XREAL_0.neg_isReal ha) zero_isReal h
    rwa [neg_zero_c, XCMPLX_0.neg_involutive (rc ha)] at h'
  · intro h
    have h' := neg_lt_neg_r zero_isReal ha h
    rwa [neg_zero_c] at h'

private theorem zero_lt_neg_iff {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) <ᵉ (-ᶜ a) ↔ a <ᵉ (∅ : TarskiSet.{u}) := by
  constructor
  · intro h
    have h' := neg_lt_neg_r zero_isReal (XREAL_0.neg_isReal ha) h
    rwa [neg_zero_c, XCMPLX_0.neg_involutive (rc ha)] at h'
  · intro h
    have h' := neg_lt_neg_r ha zero_isReal h
    rwa [neg_zero_c] at h'

private theorem max_real {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ∃ c, XREAL_0.isReal c ∧ a ≤ᵉ c ∧ b ≤ᵉ c := by
  rcases le_total_r ha hb with h | h
  · exact ⟨b, hb, h, le_refl_r hb⟩
  · exact ⟨a, ha, le_refl_r ha, h⟩

private theorem min_real {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    ∃ c, XREAL_0.isReal c ∧ c ≤ᵉ a ∧ c ≤ᵉ b := by
  rcases le_total_r ha hb with h | h
  · exact ⟨a, ha, le_refl_r ha, h⟩
  · exact ⟨b, hb, h, le_refl_r hb⟩

private theorem max_nat {a b : TarskiSet.{u}} (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) :
    ∃ c, c ∈ NUMBERS.NAT ∧ a ≤ᵉ c ∧ b ≤ᵉ c := by
  rcases le_total_r (nat_isReal ha) (nat_isReal hb) with h | h
  · exact ⟨b, hb, h, le_refl_r (nat_isReal hb)⟩
  · exact ⟨a, ha, le_refl_r (nat_isReal ha), h⟩

private theorem seq_dom {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    RELAT_1.dom s = NUMBERS.NAT := SEQ_1.isRealSequence_dom hs

private theorem seq_apply_isReal {s n : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    XREAL_0.isReal (FUNCT_1.apply s n) :=
  FUNCT_2.th5 hs REAL_nonempty hn

private theorem COMPLEX_nonempty : (NUMBERS.COMPLEX : TarskiSet.{u}) ≠ ∅ := fun h => by
  have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.COMPLEX := zero_isComplex
  rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

private theorem seq_isComplexSequence {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    COMSEQ_1.isComplexSequence s := by
  refine ⟨⟨hs.1.1, fun z hz => ?_⟩, fun _ => seq_dom hs, fun h => (COMPLEX_nonempty h).elim⟩
  obtain ⟨x, y, rfl⟩ := hs.1.1.1 z hz
  have hxy := (ZFMISC_1.th87).mp (hs.1.2 _ hz)
  exact (ZFMISC_1.th87).mpr ⟨hxy.1, rc hxy.2⟩

private theorem pf_dom_sub {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    RELAT_1.dom f ⊆ NUMBERS.REAL := fun x hx => by
  obtain ⟨y, hy⟩ := (RELAT_1.dom_iff f x).mp hx
  exact ((ZFMISC_1.th87).mp (hf.2 _ hy)).1

private theorem pf_rng_sub {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    RELAT_1.rng f ⊆ NUMBERS.REAL := fun y hy => by
  obtain ⟨x, hx⟩ := (RELAT_1.rng_iff f y).mp hy
  exact ((ZFMISC_1.th87).mp (hf.2 _ hx)).2

private theorem pf_apply_isReal {f x : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) (hx : x ∈ RELAT_1.dom f) :
    XREAL_0.isReal (FUNCT_1.apply f x) :=
  pf_rng_sub hf _ ((FUNCT_1.def3 hf.1.2).mpr ⟨x, hx, rfl⟩)

private theorem mkSeq_isRealSequence (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ n, n ∈ NUMBERS.NAT → XREAL_0.isReal (F n)) :
    SEQ_1.isRealSequence (VALUED_1.mkFun NUMBERS.NAT F) := by
  have hfn := VALUED_1.mkFun_isFunction NUMBERS.NAT F
  have hdom := VALUED_1.mkFun_dom NUMBERS.NAT F
  refine ⟨⟨hfn, fun z hz => ?_⟩, fun _ => hdom, fun h => (REAL_nonempty h).elim⟩
  obtain ⟨x, y, rfl⟩ := hfn.1 z hz
  have hx : x ∈ NUMBERS.NAT := hdom ▸ (RELAT_1.dom_iff _ _).mpr ⟨y, hz⟩
  have hy : y = FUNCT_1.apply (VALUED_1.mkFun NUMBERS.NAT F) x :=
    ((FUNCT_1.th1 hfn.2).mp hz).2
  rw [hy, VALUED_1.mkFun_apply hx]
  exact (ZFMISC_1.th87).mpr ⟨hx, hF x hx⟩

private theorem mkSeq_apply (F : TarskiSet.{u} → TarskiSet.{u}) {n : TarskiSet.{u}}
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.mkFun NUMBERS.NAT F) n = F n :=
  VALUED_1.mkFun_apply hn

private theorem composeAlong_isRealSequence {f seq : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hs : SEQ_1.isRealSequence seq) (hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f) :
    SEQ_1.isRealSequence (FUNCT_2.composeAlong f seq) := by
  have hfn := FUNCT_1.comp_isFunction hs.1.1 hf.1
  have hdom : RELAT_1.dom (FUNCT_2.composeAlong f seq) = NUMBERS.NAT :=
    (RELAT_1.th27 hrng).trans (seq_dom hs)
  refine ⟨⟨hfn, fun z hz => ?_⟩, fun _ => hdom, fun h => (REAL_nonempty h).elim⟩
  obtain ⟨x, y, rfl⟩ := hfn.1 z hz
  have hx : x ∈ RELAT_1.dom (FUNCT_2.composeAlong f seq) := (RELAT_1.dom_iff _ _).mpr ⟨y, hz⟩
  have hy : y ∈ RELAT_1.rng (FUNCT_2.composeAlong f seq) := (RELAT_1.rng_iff _ _).mpr ⟨x, hz⟩
  exact (ZFMISC_1.th87).mpr ⟨hdom ▸ hx, pf_rng_sub hf y (RELAT_1.th26 y hy)⟩

private theorem composeAlong_apply {f seq n : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hs : SEQ_1.isRealSequence seq) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (FUNCT_2.composeAlong f seq) n = FUNCT_1.apply f (FUNCT_1.apply seq n) :=
  FUNCT_1.th13 hs.1.1.2 hf.1.2 ((seq_dom hs).symm ▸ hn)

private theorem seq_rng_sub_iff {seq A : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    RELAT_1.rng seq ⊆ A ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ∈ A := by
  constructor
  · intro h n hn
    exact h _ ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, (seq_dom hs).symm ▸ hn, rfl⟩)
  · intro h y hy
    obtain ⟨n, hn, rfl⟩ := (FUNCT_1.def3 hs.1.1.2).mp hy
    exact h n (seq_dom hs ▸ hn)

private theorem shift_isRealSequence {seq k : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence seq) (hk : k ∈ NUMBERS.NAT) :
    SEQ_1.isRealSequence (NAT_1.shift seq k) :=
  NAT_1.shift_isSequence REAL_nonempty hs (mem_NAT_isNatural hk)

private theorem shift_apply {seq k n : TarskiSet.{u}}
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (NAT_1.shift seq k) n = FUNCT_1.apply seq (n +ᶜ k) :=
  NAT_1.def3 seq k hn

private theorem nat_add_mem_NAT {a b : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) : a +ᶜ b ∈ NUMBERS.NAT :=
  nat_mem_NAT (NAT_1.add_isNatural (mem_NAT_isNatural ha) (mem_NAT_isNatural hb))

private theorem nat_le_add_left {a b : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) : b ≤ᵉ a +ᶜ b := by
  have h := XREAL_1.th7 zero_isReal (nat_isReal ha) (nat_isReal hb) (nat_isReal hb)
    (NAT_1.th2 (mem_NAT_isNatural ha)) (le_refl_r (nat_isReal hb))
  rwa [zero_add_c (rc (nat_isReal hb))] at h

private theorem nat_le_add_right {a b : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) : a ≤ᵉ a +ᶜ b := by
  rw [XCMPLX_0.add_comm (rc (nat_isReal ha)) (rc (nat_isReal hb))]
  exact nat_le_add_left hb ha

private theorem nat_exists_add_of_le {a b : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.NAT) (hb : b ∈ NUMBERS.NAT) (hle : a ≤ᵉ b) :
    ∃ c, c ∈ NUMBERS.NAT ∧ b = c +ᶜ a := by
  obtain ⟨c, hc, hbc⟩ := NAT_1.th10 (mem_NAT_isNatural ha) (mem_NAT_isNatural hb) hle
  refine ⟨c, nat_mem_NAT hc, ?_⟩
  rw [hbc, XCMPLX_0.add_comm (rc (nat_isReal ha)) (rc (nat_isReal (nat_mem_NAT hc)))]

private theorem div_pos_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    (∅ : TarskiSet.{u}) <ᵉ a /ᶜ b :=
  XREAL_1.th139 ha hb ha0 hb0

private theorem mul_pos_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) <ᵉ a) (hb0 : (∅ : TarskiSet.{u}) <ᵉ b) :
    (∅ : TarskiSet.{u}) <ᵉ a *ᶜ b :=
  XREAL_1.th129 ha hb ha0 hb0

private theorem mul_lt_mul_left_r {c a b : TarskiSet.{u}}
    (hc : XREAL_0.isReal c) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc0 : (∅ : TarskiSet.{u}) <ᵉ c) (hab : a <ᵉ b) : c *ᶜ a <ᵉ c *ᶜ b := by
  rw [XCMPLX_0.mul_comm (rc hc) (rc ha), XCMPLX_0.mul_comm (rc hc) (rc hb)]
  exact XREAL_1.th68 ha hb hc hc0 hab

private theorem mul_le_mul_left_r {c a b : TarskiSet.{u}}
    (hc : XREAL_0.isReal c) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc0 : (∅ : TarskiSet.{u}) ≤ᵉ c) (hab : a ≤ᵉ b) : c *ᶜ a ≤ᵉ c *ᶜ b := by
  rw [XCMPLX_0.mul_comm (rc hc) (rc ha), XCMPLX_0.mul_comm (rc hc) (rc hb)]
  exact XREAL_1.th64 ha hb hc hab hc0

private theorem extReal_isReal_of_ne {x : TarskiSet.{u}} (hx : XXREAL_0.isExtReal x)
    (h1 : x ≠ XXREAL_0.posInfty) (h2 : x ≠ XXREAL_0.negInfty) : XREAL_0.isReal x := by
  rcases XXREAL_0.th14 hx with hR | hP | hN
  · exact hR
  · exact (h1 hP).elim
  · exact (h2 hN).elim

-- ============================================================================
-- Definitions 1–3: Halflines
-- ============================================================================

/-- LIMFUNC1 synonym: left_open_halfline r = PROB_1.halfline r = ].-infty, r.[. -/
noncomputable def left_open_halfline (r : TarskiSet.{u}) : TarskiSet.{u} :=
  PROB_1.halfline r

/-- LIMFUNC1:def 1: left_closed_halfline r = ].-infty, r.]. -/
noncomputable def left_closed_halfline (r : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_1.halfOpenL XXREAL_0.negInfty r

/-- LIMFUNC1:def 2: right_closed_halfline r = [.r, +infty.[. -/
noncomputable def right_closed_halfline (r : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_1.halfOpenR r XXREAL_0.posInfty

/-- LIMFUNC1:def 3: right_open_halfline r = ].r, +infty.[. -/
noncomputable def right_open_halfline (r : TarskiSet.{u}) : TarskiSet.{u} :=
  XXREAL_1.openInt r XXREAL_0.posInfty

theorem left_open_halfline_sub_REAL {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    left_open_halfline r ⊆ NUMBERS.REAL :=
  PROB_1.halfline_sub_REAL (re hr)

theorem left_closed_halfline_sub_REAL {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    left_closed_halfline r ⊆ NUMBERS.REAL := fun x hx => by
  have hx' := (XXREAL_1.sepSet_iff _ _ _).mp hx
  have hne_pos : x ≠ XXREAL_0.posInfty := fun heq => by
    rw [heq] at hx'
    exact (XXREAL_0.th9 hr).2
      (XXREAL_0.th1 XXREAL_0.posInfty_isExtReal (re hr) hx'.2.2 (XXREAL_0.th9 hr).1).symm
  have hne_neg : x ≠ XXREAL_0.negInfty := hx'.2.1.2.symm
  exact extReal_isReal_of_ne hx'.1 hne_pos hne_neg

theorem right_closed_halfline_sub_REAL {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    right_closed_halfline r ⊆ NUMBERS.REAL := fun x hx => by
  have hx' := (XXREAL_1.sepSet_iff _ _ _).mp hx
  have hne_pos : x ≠ XXREAL_0.posInfty := hx'.2.2.2
  have hne_neg : x ≠ XXREAL_0.negInfty := fun heq => by
    rw [heq] at hx'
    exact (XXREAL_0.th12 hr).2
      (XXREAL_0.th1 (re hr) XXREAL_0.negInfty_isExtReal hx'.2.1 (XXREAL_0.th12 hr).1).symm
  exact extReal_isReal_of_ne hx'.1 hne_pos hne_neg

theorem right_open_halfline_sub_REAL {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    right_open_halfline r ⊆ NUMBERS.REAL := fun x hx => by
  have hx' := (XXREAL_1.sepSet_iff _ _ _).mp hx
  have hne_pos : x ≠ XXREAL_0.posInfty := hx'.2.2.2
  have hne_neg : x ≠ XXREAL_0.negInfty := fun heq => by
    rw [heq] at hx'
    exact (XXREAL_0.th12 hr).2
      (XXREAL_0.th1 (re hr) XXREAL_0.negInfty_isExtReal hx'.2.1.1 (XXREAL_0.th12 hr).1).symm
  exact extReal_isReal_of_ne hx'.1 hne_pos hne_neg

theorem mem_left_open_halfline {r x : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    x ∈ left_open_halfline r ↔ XREAL_0.isReal x ∧ x <ᵉ r := by
  constructor
  · intro hx
    exact ⟨left_open_halfline_sub_REAL hr x hx, ((XXREAL_1.sepSet_iff _ _ _).mp hx).2.2⟩
  · rintro ⟨hxR, hlt⟩
    exact (XXREAL_1.sepSet_iff _ _ _).mpr ⟨re hxR, XXREAL_0.th12 hxR, hlt⟩

theorem mem_left_closed_halfline {r x : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    x ∈ left_closed_halfline r ↔ XREAL_0.isReal x ∧ x ≤ᵉ r := by
  constructor
  · intro hx
    exact ⟨left_closed_halfline_sub_REAL hr x hx, ((XXREAL_1.sepSet_iff _ _ _).mp hx).2.2⟩
  · rintro ⟨hxR, hle⟩
    exact (XXREAL_1.sepSet_iff _ _ _).mpr ⟨re hxR, XXREAL_0.th12 hxR, hle⟩

theorem mem_right_closed_halfline {r x : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    x ∈ right_closed_halfline r ↔ XREAL_0.isReal x ∧ r ≤ᵉ x := by
  constructor
  · intro hx
    exact ⟨right_closed_halfline_sub_REAL hr x hx, ((XXREAL_1.sepSet_iff _ _ _).mp hx).2.1⟩
  · rintro ⟨hxR, hle⟩
    exact (XXREAL_1.sepSet_iff _ _ _).mpr ⟨re hxR, hle, XXREAL_0.th9 hxR⟩

theorem mem_right_open_halfline {r x : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    x ∈ right_open_halfline r ↔ XREAL_0.isReal x ∧ r <ᵉ x := by
  constructor
  · intro hx
    exact ⟨right_open_halfline_sub_REAL hr x hx, ((XXREAL_1.sepSet_iff _ _ _).mp hx).2.1⟩
  · rintro ⟨hxR, hlt⟩
    exact (XXREAL_1.sepSet_iff _ _ _).mpr ⟨re hxR, hlt, XXREAL_0.th9 hxR⟩

-- ============================================================================
-- Theorems Th1–Th5: Monotonicity and sign of convergent sequences
-- ============================================================================

/-- LIMFUNC1:1: Non-decreasing sequences are bounded below, and non-increasing sequences
    are bounded above. -/
theorem th1 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    (VALUED_0.isNonDecreasing seq → SEQ_2.isBoundedBelow seq) ∧
    (VALUED_0.isNonIncreasing seq → SEQ_2.isBoundedAbove seq) := by
  constructor
  · intro hnd
    have h0R := seq_apply_isReal hs NUMBERS.zero_mem_NAT
    refine (SEQ_2.def4 hs).mpr ⟨FUNCT_1.apply seq ∅ -ᶜ FUNCT_3.one,
      XREAL_0.sub_isReal h0R one_isReal, fun n hn => ?_⟩
    have hnR := seq_apply_isReal hs hn
    have h0n : FUNCT_1.apply seq ∅ ≤ᵉ FUNCT_1.apply seq n :=
      (SEQM_3.th6 hs).mp hnd ∅ n NUMBERS.zero_mem_NAT hn (NAT_1.th2 (mem_NAT_isNatural hn))
    have hlt : FUNCT_1.apply seq ∅ -ᶜ FUNCT_3.one <ᵉ FUNCT_1.apply seq ∅ :=
      XREAL_1.th44 one_isReal h0R zero_lt_one
    exact lt_of_lt_of_le_r (XREAL_0.sub_isReal h0R one_isReal) h0R hnR hlt h0n
  · intro hni
    have h0R := seq_apply_isReal hs NUMBERS.zero_mem_NAT
    refine (SEQ_2.def3 hs).mpr ⟨FUNCT_1.apply seq ∅ +ᶜ FUNCT_3.one,
      XREAL_0.add_isReal h0R one_isReal, fun n hn => ?_⟩
    have hnR := seq_apply_isReal hs hn
    have h0n : FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq ∅ :=
      (SEQM_3.th8 hs).mp hni ∅ n NUMBERS.zero_mem_NAT hn (NAT_1.th2 (mem_NAT_isNatural hn))
    have hlt : FUNCT_1.apply seq ∅ <ᵉ FUNCT_1.apply seq ∅ +ᶜ FUNCT_3.one :=
      XREAL_1.th29 one_isReal h0R zero_lt_one
    exact lt_of_le_of_lt_r hnR h0R (XREAL_0.add_isReal h0R one_isReal) h0n hlt

/-- LIMFUNC1:2 (Th2): A non-zero, non-decreasing sequence converging to 0 is strictly negative. -/
theorem th2 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnz : SEQ_1.isNonZero seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq = ∅) (hnd : VALUED_0.isNonDecreasing seq) :
    ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n <ᵉ (∅ : TarskiSet.{u}) := by
  intro n hn
  have hnR := seq_apply_isReal hs hn
  have hne0 : FUNCT_1.apply seq n ≠ ∅ := fun h0 =>
    hnz ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, (seq_dom hs).symm ▸ hn, h0.symm⟩)
  exact Classical.byContradiction fun hnot => by
    have hge : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply seq n := le_of_not_lt_r zero_isReal hnR hnot
    have hpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply seq n := ⟨hge, hne0.symm⟩
    obtain ⟨m, hm, hball⟩ := (SEQ_2.def7 hs hc zero_isReal).mp hlim.symm (FUNCT_1.apply seq n) hnR hpos
    obtain ⟨k, hk, hnk, hmk⟩ := max_nat hn hm
    have hkR := seq_apply_isReal hs hk
    have hmono := (SEQM_3.th6 hs).mp hnd n k hn hk hnk
    have hlt := hball k hk hmk
    rw [sub_zero_c (rc hkR)] at hlt
    have h1 := lt_of_le_of_lt_r hkR (COMPLEX1.cabs_isReal (FUNCT_1.apply seq k)) hnR (ABSVALUE.th4 hkR).2 hlt
    exact not_lt_of_le_r hnR hkR hmono h1

/-- LIMFUNC1:3 (Th3): A non-zero, non-increasing sequence converging to 0 is strictly positive. -/
theorem th3 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnz : SEQ_1.isNonZero seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq = ∅) (hni : VALUED_0.isNonIncreasing seq) :
    ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply seq n := by
  intro n hn
  have hnR := seq_apply_isReal hs hn
  have hne0 : FUNCT_1.apply seq n ≠ ∅ := fun h0 =>
    hnz ((FUNCT_1.def3 hs.1.1.2).mpr ⟨n, (seq_dom hs).symm ▸ hn, h0.symm⟩)
  exact Classical.byContradiction fun hnot => by
    have hle : FUNCT_1.apply seq n ≤ᵉ (∅ : TarskiSet.{u}) := le_of_not_lt_r hnR zero_isReal hnot
    have hneg : FUNCT_1.apply seq n <ᵉ (∅ : TarskiSet.{u}) := ⟨hle, hne0⟩
    have hpos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ FUNCT_1.apply seq n := (zero_lt_neg_iff hnR).mpr hneg
    obtain ⟨m, hm, hball⟩ := (SEQ_2.def7 hs hc zero_isReal).mp hlim.symm
      (-ᶜ FUNCT_1.apply seq n) (XREAL_0.neg_isReal hnR) hpos
    obtain ⟨k, hk, hnk, hmk⟩ := max_nat hn hm
    have hkR := seq_apply_isReal hs hk
    have hmono := (SEQM_3.th8 hs).mp hni n k hn hk hnk
    have hlt := hball k hk hmk
    rw [sub_zero_c (rc hkR)] at hlt
    have h1 := neg_lt_neg_r (COMPLEX1.cabs_isReal (FUNCT_1.apply seq k)) (XREAL_0.neg_isReal hnR) hlt
    rw [XCMPLX_0.neg_involutive (rc hnR)] at h1
    have h2 := lt_of_lt_of_le_r hnR (XREAL_0.neg_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq k))) hkR h1 (ABSVALUE.th4 hkR).1
    exact not_lt_of_le_r hkR hnR hmono h2

/-- LIMFUNC1:4 (Th4): If seq is convergent and 0 < lim seq, then eventually 0 < seq.m. -/
theorem th4 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) (hpos : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim seq) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply seq m := by
  have hgR : XREAL_0.isReal (SEQ_2.lim seq) := SEQ_2.lim_isReal hs hc
  obtain ⟨n, hn, hball⟩ := (SEQ_2.def7 hs hc hgR).mp rfl (SEQ_2.lim seq) hgR hpos
  refine ⟨n, hn, fun m hm hle => ?_⟩
  have hmR := seq_apply_isReal hs hm
  have hlt := (SEQ_2.th1 hgR (XREAL_0.sub_isReal hmR hgR)).mpr (hball m hm hle)
  have h1 := XREAL_1.th8 (XREAL_0.neg_isReal hgR) (XREAL_0.sub_isReal hmR hgR) hgR hgR hlt.1 (le_refl_r hgR)
  rw [neg_add_self_c (rc hgR), ← XCMPLX_1.th27 (rc hmR) (rc hgR)] at h1
  exact h1

/-- LIMFUNC1:5 (Th5): If seq is convergent and 0 < lim seq, then eventually (lim seq)/2 < seq.m. -/
theorem th5 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) (hpos : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim seq) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
      SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) <ᵉ FUNCT_1.apply seq m := by
  have hgR : XREAL_0.isReal (SEQ_2.lim seq) := SEQ_2.lim_isReal hs hc
  have hhalfR : XREAL_0.isReal (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) :=
    XREAL_0.div_isReal hgR two_isReal
  have hhalfPos : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
    div_pos_r hgR two_isReal hpos zero_lt_two
  obtain ⟨n, hn, hball⟩ := (SEQ_2.def7 hs hc hgR).mp rfl _ hhalfR hhalfPos
  refine ⟨n, hn, fun m hm hle => ?_⟩
  have hmR := seq_apply_isReal hs hm
  have hlt := (SEQ_2.th1 hhalfR (XREAL_0.sub_isReal hmR hgR)).mpr (hball m hm hle)
  have h1 := XREAL_1.th8 (XREAL_0.neg_isReal hhalfR) (XREAL_0.sub_isReal hmR hgR) hgR hgR hlt.1 (le_refl_r hgR)
  rw [← XCMPLX_1.th27 (rc hmR) (rc hgR)] at h1
  have heq : (-ᶜ (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one))) +ᶜ SEQ_2.lim seq =
      SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
    have h2ne : (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := zero_lt_two.2.symm
    have hsum : (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) +ᶜ
        (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) = SEQ_2.lim seq := by
      rw [XCMPLX_1.th62 (rc hgR) (rc hgR) (rc two_isReal)]
      have hgg : SEQ_2.lim seq +ᶜ SEQ_2.lim seq = SEQ_2.lim seq *ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
        rw [XCMPLX_1.th8 (rc hgR) one_isComplex one_isComplex, mul_one_c (rc hgR)]
      rw [hgg, ← XCMPLX_1.th89 (rc hgR) (rc two_isReal) h2ne]
    calc (-ᶜ (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one))) +ᶜ SEQ_2.lim seq
        = SEQ_2.lim seq -ᶜ (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) := by
            rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rc hhalfR)) (rc hgR), ← XCMPLX_0.def8]
      _ = ((SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) +ᶜ
           (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one))) -ᶜ
           (SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) := by rw [hsum]
      _ = SEQ_2.lim seq /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
            (XCMPLX_1.th26 (rc hhalfR) (rc hhalfR)).symm
  rwa [heq] at h1

-- ============================================================================
-- Definitions 4–5: Sequences divergent to +infty / -infty
-- ============================================================================

/-- LIMFUNC1:def 4: seq is divergent_to+infty. -/
def isDivergentToPosInfty (seq : TarskiSet.{u}) : Prop :=
  ∀ r, XREAL_0.isReal r → ∃ n, n ∈ NUMBERS.NAT ∧
    ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → r <ᵉ FUNCT_1.apply seq m

/-- LIMFUNC1:def 5: seq is divergent_to-infty. -/
def isDivergentToNegInfty (seq : TarskiSet.{u}) : Prop :=
  ∀ r, XREAL_0.isReal r → ∃ n, n ∈ NUMBERS.NAT ∧
    ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m → FUNCT_1.apply seq m <ᵉ r

-- ============================================================================
-- Theorems Th6–Th43: Algebra, monotonicity, and reciprocals of divergent sequences
-- ============================================================================

/-- LIMFUNC1:6: A sequence divergent to +infty or -infty has eventually non-zero shifts. -/
theorem th6 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hdiv : isDivergentToPosInfty seq ∨ isDivergentToNegInfty seq) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
      SEQ_1.isNonZero (NAT_1.shift seq m) := by
  rcases hdiv with hpos | hneg
  · obtain ⟨n, hn, hgt⟩ := hpos ∅ zero_isReal
    refine ⟨n, hn, fun m hm hnm h0 => ?_⟩
    have hsm := shift_isRealSequence hs hm
    obtain ⟨k, hk, hval⟩ := (FUNCT_1.def3 hsm.1.1.2).mp h0
    have hkN : k ∈ NUMBERS.NAT := seq_dom hsm ▸ hk
    rw [shift_apply hkN] at hval
    have hkm : m ≤ᵉ k +ᶜ m := nat_le_add_left hkN hm
    have hnk : n ≤ᵉ k +ᶜ m := le_trans_r (nat_isReal hn) (nat_isReal hm)
      (nat_isReal (nat_add_mem_NAT hkN hm)) hnm hkm
    exact (hgt (k +ᶜ m) (nat_add_mem_NAT hkN hm) hnk).2 hval
  · obtain ⟨n, hn, hlt⟩ := hneg ∅ zero_isReal
    refine ⟨n, hn, fun m hm hnm h0 => ?_⟩
    have hsm := shift_isRealSequence hs hm
    obtain ⟨k, hk, hval⟩ := (FUNCT_1.def3 hsm.1.1.2).mp h0
    have hkN : k ∈ NUMBERS.NAT := seq_dom hsm ▸ hk
    rw [shift_apply hkN] at hval
    have hkm : m ≤ᵉ k +ᶜ m := nat_le_add_left hkN hm
    have hnk : n ≤ᵉ k +ᶜ m := le_trans_r (nat_isReal hn) (nat_isReal hm)
      (nat_isReal (nat_add_mem_NAT hkN hm)) hnm hkm
    exact (hlt (k +ᶜ m) (nat_add_mem_NAT hkN hm) hnk).2 hval.symm

/-- LIMFUNC1:7 (Th7): Divergence to +infty or -infty transfers back from seq^\k to seq. -/
theorem th7 {seq k : TarskiSet.{u}} (_hs : SEQ_1.isRealSequence seq) (hk : k ∈ NUMBERS.NAT) :
    (isDivergentToPosInfty (NAT_1.shift seq k) → isDivergentToPosInfty seq) ∧
    (isDivergentToNegInfty (NAT_1.shift seq k) → isDivergentToNegInfty seq) := by
  constructor
  · intro hdiv r hr
    obtain ⟨n, hn, hgt⟩ := hdiv r hr
    refine ⟨n +ᶜ k, nat_add_mem_NAT hn hk, fun m hm hle => ?_⟩
    obtain ⟨c, hc, hmc⟩ := nat_exists_add_of_le (nat_add_mem_NAT hn hk) hm hle
    have hcn : n ≤ᵉ c +ᶜ n := nat_le_add_left hc hn
    have hres := hgt (c +ᶜ n) (nat_add_mem_NAT hc hn) hcn
    rw [shift_apply (nat_add_mem_NAT hc hn)] at hres
    have heq : (c +ᶜ n) +ᶜ k = m := by
      rw [hmc, XCMPLX_1.th1 (rc (nat_isReal hc)) (rc (nat_isReal hn)) (rc (nat_isReal hk))]
    rwa [heq] at hres
  · intro hdiv r hr
    obtain ⟨n, hn, hlt⟩ := hdiv r hr
    refine ⟨n +ᶜ k, nat_add_mem_NAT hn hk, fun m hm hle => ?_⟩
    obtain ⟨c, hc, hmc⟩ := nat_exists_add_of_le (nat_add_mem_NAT hn hk) hm hle
    have hcn : n ≤ᵉ c +ᶜ n := nat_le_add_left hc hn
    have hres := hlt (c +ᶜ n) (nat_add_mem_NAT hc hn) hcn
    rw [shift_apply (nat_add_mem_NAT hc hn)] at hres
    have heq : (c +ᶜ n) +ᶜ k = m := by
      rw [hmc, XCMPLX_1.th1 (rc (nat_isReal hc)) (rc (nat_isReal hn)) (rc (nat_isReal hk))]
    rwa [heq] at hres

private theorem shift_divPos {seq k : TarskiSet.{u}} (hk : k ∈ NUMBERS.NAT)
    (hdiv : isDivergentToPosInfty seq) : isDivergentToPosInfty (NAT_1.shift seq k) := by
  intro r hr
  obtain ⟨n, hn, hgt⟩ := hdiv r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  rw [shift_apply hm]
  exact hgt (m +ᶜ k) (nat_add_mem_NAT hm hk)
    (le_trans_r (nat_isReal hn) (nat_isReal hm) (nat_isReal (nat_add_mem_NAT hm hk)) hnm
      (nat_le_add_right hm hk))

private theorem shift_divNeg {seq k : TarskiSet.{u}} (hk : k ∈ NUMBERS.NAT)
    (hdiv : isDivergentToNegInfty seq) : isDivergentToNegInfty (NAT_1.shift seq k) := by
  intro r hr
  obtain ⟨n, hn, hlt⟩ := hdiv r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  rw [shift_apply hm]
  exact hlt (m +ᶜ k) (nat_add_mem_NAT hm hk)
    (le_trans_r (nat_isReal hn) (nat_isReal hm) (nat_isReal (nat_add_mem_NAT hm hk)) hnm
      (nat_le_add_right hm hk))

/-- LIMFUNC1:8 (Th8): Sum of two sequences divergent to +infty is divergent to +infty. -/
theorem th8 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToPosInfty seq1) (h2 : isDivergentToPosInfty seq2) :
    isDivergentToPosInfty (VALUED_1.fadd seq1 seq2) := by
  intro r hr
  obtain ⟨n1, hn1, hgt1⟩ := h1 r hr
  obtain ⟨n2, hn2, hgt2⟩ := h2 ∅ zero_isReal
  obtain ⟨n, hn, h1n, h2n⟩ := max_nat hn1 hn2
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have ha := hgt1 m hm (le_trans_r (nat_isReal hn1) (nat_isReal hn) (nat_isReal hm) h1n hnm)
  have hb := hgt2 m hm (le_trans_r (nat_isReal hn2) (nat_isReal hn) (nat_isReal hm) h2n hnm)
  have hsum := XREAL_1.th8 hr (seq_apply_isReal hs1 hm) zero_isReal (seq_apply_isReal hs2 hm) ha hb.1
  rw [add_zero_c (rc hr)] at hsum
  have hdom : m ∈ RELAT_1.dom (VALUED_1.fadd seq1 seq2) := by
    rw [VALUED_1.def1_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rwa [VALUED_1.def1_apply hdom]

/-- LIMFUNC1:9 (Th9): Sum of a sequence divergent to +infty and a bounded-below sequence
    is divergent to +infty. -/
theorem th9 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToPosInfty seq1) (h2 : SEQ_2.isBoundedBelow seq2) :
    isDivergentToPosInfty (VALUED_1.fadd seq1 seq2) := by
  obtain ⟨b, hbR, hbd⟩ := (SEQ_2.def4 hs2).mp h2
  intro r hr
  obtain ⟨n, hn, hgt⟩ := h1 (r -ᶜ b) (XREAL_0.sub_isReal hr hbR)
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hsum := XREAL_1.th8 (XREAL_0.sub_isReal hr hbR) (seq_apply_isReal hs1 hm)
    hbR (seq_apply_isReal hs2 hm) (hgt m hm hnm) (hbd m hm).1
  rw [← XCMPLX_1.th27 (rc hr) (rc hbR)] at hsum
  have hdom : m ∈ RELAT_1.dom (VALUED_1.fadd seq1 seq2) := by
    rw [VALUED_1.def1_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rwa [VALUED_1.def1_apply hdom]

/-- LIMFUNC1:10 (Th10): Product of two sequences divergent to +infty is divergent to +infty. -/
theorem th10 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToPosInfty seq1) (h2 : isDivergentToPosInfty seq2) :
    isDivergentToPosInfty (VALUED_1.fmul seq1 seq2) := by
  intro r hr
  obtain ⟨M, hMR, hrM, h1M⟩ := max_real hr one_isReal
  have hMpos : (∅ : TarskiSet.{u}) <ᵉ M := lt_of_lt_of_le_r zero_isReal one_isReal hMR zero_lt_one h1M
  obtain ⟨n1, hn1, hgt1⟩ := h1 M hMR
  obtain ⟨n2, hn2, hgt2⟩ := h2 FUNCT_3.one one_isReal
  obtain ⟨n, hn, h1n, h2n⟩ := max_nat hn1 hn2
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hm1 := hgt1 m hm (le_trans_r (nat_isReal hn1) (nat_isReal hn) (nat_isReal hm) h1n hnm)
  have hm2 := hgt2 m hm (le_trans_r (nat_isReal hn2) (nat_isReal hn) (nat_isReal hm) h2n hnm)
  have hs1m := seq_apply_isReal hs1 hm
  have hs2m := seq_apply_isReal hs2 hm
  have hs1pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply seq1 m := lt_trans_r zero_isReal hMR hs1m hMpos hm1
  have hmul : FUNCT_1.apply seq1 m *ᶜ FUNCT_3.one <ᵉ FUNCT_1.apply seq1 m *ᶜ FUNCT_1.apply seq2 m :=
    mul_lt_mul_left_r hs1m one_isReal hs2m hs1pos hm2
  rw [mul_one_c (rc hs1m)] at hmul
  have hlt := lt_of_le_of_lt_r hr hMR (XREAL_0.mul_isReal hs1m hs2m) hrM
    (lt_trans_r hMR hs1m (XREAL_0.mul_isReal hs1m hs2m) hm1 hmul)
  have hdom : m ∈ RELAT_1.dom (VALUED_1.fmul seq1 seq2) := by
    rw [VALUED_1.def4_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rwa [VALUED_1.def4_apply hdom]

/-- LIMFUNC1:15: Negation swaps divergence to +infty and -infty. -/
theorem th15 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    (isDivergentToPosInfty seq → isDivergentToNegInfty (VALUED_1.fneg seq)) ∧
    (isDivergentToNegInfty seq → isDivergentToPosInfty (VALUED_1.fneg seq)) := by
  have hneg_app := (VALUED_1.th8 hs.1.1 (SEQ_1.isRealSequence_isComplexValued hs)).2
  constructor
  · intro hdiv r hr
    obtain ⟨n, hn, hgt⟩ := hdiv (-ᶜ r) (XREAL_0.neg_isReal hr)
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hlt := neg_lt_neg_r (XREAL_0.neg_isReal hr) (seq_apply_isReal hs hm) (hgt m hm hnm)
    rw [XCMPLX_0.neg_involutive (rc hr)] at hlt
    rwa [hneg_app m]
  · intro hdiv r hr
    obtain ⟨n, hn, hlt⟩ := hdiv (-ᶜ r) (XREAL_0.neg_isReal hr)
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hgt := neg_lt_neg_r (seq_apply_isReal hs hm) (XREAL_0.neg_isReal hr) (hlt m hm hnm)
    rw [XCMPLX_0.neg_involutive (rc hr)] at hgt
    rwa [hneg_app m]

/-- LIMFUNC1:11 (Th11): Sum of two sequences divergent to -infty is divergent to -infty. -/
theorem th11 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToNegInfty seq1) (h2 : isDivergentToNegInfty seq2) :
    isDivergentToNegInfty (VALUED_1.fadd seq1 seq2) := by
  intro r hr
  obtain ⟨n1, hn1, hlt1⟩ := h1 r hr
  obtain ⟨n2, hn2, hlt2⟩ := h2 ∅ zero_isReal
  obtain ⟨n, hn, h1n, h2n⟩ := max_nat hn1 hn2
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have ha := hlt1 m hm (le_trans_r (nat_isReal hn1) (nat_isReal hn) (nat_isReal hm) h1n hnm)
  have hb := hlt2 m hm (le_trans_r (nat_isReal hn2) (nat_isReal hn) (nat_isReal hm) h2n hnm)
  have hsum := XREAL_1.th8 (seq_apply_isReal hs1 hm) hr (seq_apply_isReal hs2 hm) zero_isReal ha hb.1
  rw [add_zero_c (rc hr)] at hsum
  have hdom : m ∈ RELAT_1.dom (VALUED_1.fadd seq1 seq2) := by
    rw [VALUED_1.def1_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rwa [VALUED_1.def1_apply hdom]

/-- LIMFUNC1:12 (Th12): Sum of a sequence divergent to -infty and a bounded-above sequence
    is divergent to -infty. -/
theorem th12 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToNegInfty seq1) (h2 : SEQ_2.isBoundedAbove seq2) :
    isDivergentToNegInfty (VALUED_1.fadd seq1 seq2) := by
  obtain ⟨b, hbR, hbd⟩ := (SEQ_2.def3 hs2).mp h2
  intro r hr
  obtain ⟨n, hn, hlt⟩ := h1 (r -ᶜ b) (XREAL_0.sub_isReal hr hbR)
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hsum := XREAL_1.th8 (seq_apply_isReal hs1 hm) (XREAL_0.sub_isReal hr hbR)
    (seq_apply_isReal hs2 hm) hbR (hlt m hm hnm) (hbd m hm).1
  rw [← XCMPLX_1.th27 (rc hr) (rc hbR)] at hsum
  have hdom : m ∈ RELAT_1.dom (VALUED_1.fadd seq1 seq2) := by
    rw [VALUED_1.def1_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rwa [VALUED_1.def1_apply hdom]

/-- LIMFUNC1:13 (Th13): Scalar multiple of a sequence divergent to +infty. -/
theorem th13 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r) :
    (isDivergentToPosInfty seq → (∅ : TarskiSet.{u}) <ᵉ r →
      isDivergentToPosInfty (VALUED_1.smul r seq)) ∧
    (isDivergentToPosInfty seq → r <ᵉ (∅ : TarskiSet.{u}) →
      isDivergentToNegInfty (VALUED_1.smul r seq)) ∧
    (r = ∅ → RELAT_1.rng (VALUED_1.smul r seq) = TARSKI.singleton ∅ ∧
      FUNCT_1.isConstant (VALUED_1.smul r seq)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdiv hrpos g hg
    obtain ⟨n, hn, hgt⟩ := hdiv (g /ᶜ r) (XREAL_0.div_isReal hg hr)
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmul := mul_lt_mul_left_r hr (XREAL_0.div_isReal hg hr) (seq_apply_isReal hs hm) hrpos (hgt m hm hnm)
    rw [XCMPLX_0.mul_comm (rc hr) (rc (XREAL_0.div_isReal hg hr)),
        XCMPLX_1.th87 (rc hg) (rc hr) hrpos.2.symm] at hmul
    rwa [VALUED_1.th6 (rc hr)]
  · intro hdiv hrneg g hg
    have hnrpos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ r := (zero_lt_neg_iff hr).mpr hrneg
    obtain ⟨n, hn, hgt⟩ := hdiv ((-ᶜ g) /ᶜ (-ᶜ r)) (XREAL_0.div_isReal (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hr))
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmul := mul_lt_mul_left_r (XREAL_0.neg_isReal hr)
      (XREAL_0.div_isReal (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hr))
      (seq_apply_isReal hs hm) hnrpos (hgt m hm hnm)
    rw [XCMPLX_0.mul_comm (rc (XREAL_0.neg_isReal hr)) (rc (XREAL_0.div_isReal (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hr))),
        XCMPLX_1.th87 (rc (XREAL_0.neg_isReal hg)) (rc (XREAL_0.neg_isReal hr)) hnrpos.2.symm] at hmul
    have hlt := neg_lt_neg_r (XREAL_0.neg_isReal hg)
      (XREAL_0.mul_isReal (XREAL_0.neg_isReal hr) (seq_apply_isReal hs hm)) hmul
    rw [XCMPLX_0.neg_involutive (rc hg),
        XCMPLX_1.th174 (rc hr) (rc (seq_apply_isReal hs hm)),
        XCMPLX_0.neg_involutive (rc (XREAL_0.mul_isReal hr (seq_apply_isReal hs hm)))] at hlt
    rwa [VALUED_1.th6 (rc hr)]
  · intro hr0
    subst hr0
    have hdom : RELAT_1.dom (VALUED_1.smul ∅ seq) = NUMBERS.NAT := by
      rw [VALUED_1.def5_dom, seq_dom hs]
    have hval : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply (VALUED_1.smul ∅ seq) n = ∅ := fun n hn => by
      rw [VALUED_1.th6 zero_isComplex, zero_mul_c (rc (seq_apply_isReal hs hn))]
    have hfn := VALUED_1.smul_isFunction (∅ : TarskiSet.{u}) seq
    constructor
    · apply TARSKI.th1; intro y
      rw [FUNCT_1.def3 hfn.2, TARSKI.def1]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact hval n (hdom ▸ hn)
      · intro hy; subst hy
        exact ⟨∅, hdom.symm ▸ NUMBERS.zero_mem_NAT, (hval ∅ NUMBERS.zero_mem_NAT).symm⟩
    · intro x y hx hy
      rw [hval x (hdom ▸ hx), hval y (hdom ▸ hy)]

/-- LIMFUNC1:14 (Th14): Scalar multiple of a sequence divergent to -infty. -/
theorem th14 {seq r : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hr : XREAL_0.isReal r) :
    (isDivergentToNegInfty seq → (∅ : TarskiSet.{u}) <ᵉ r →
      isDivergentToNegInfty (VALUED_1.smul r seq)) ∧
    (isDivergentToNegInfty seq → r <ᵉ (∅ : TarskiSet.{u}) →
      isDivergentToPosInfty (VALUED_1.smul r seq)) ∧
    (r = ∅ → RELAT_1.rng (VALUED_1.smul r seq) = TARSKI.singleton ∅ ∧
      FUNCT_1.isConstant (VALUED_1.smul r seq)) := by
  refine ⟨?_, ?_, (th13 hs hr).2.2⟩
  · intro hdiv hrpos g hg
    obtain ⟨n, hn, hlt⟩ := hdiv (g /ᶜ r) (XREAL_0.div_isReal hg hr)
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmul := mul_lt_mul_left_r hr (seq_apply_isReal hs hm) (XREAL_0.div_isReal hg hr) hrpos (hlt m hm hnm)
    rw [XCMPLX_0.mul_comm (rc hr) (rc (XREAL_0.div_isReal hg hr)),
        XCMPLX_1.th87 (rc hg) (rc hr) hrpos.2.symm] at hmul
    rwa [VALUED_1.th6 (rc hr)]
  · intro hdiv hrneg g hg
    have hnrpos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ r := (zero_lt_neg_iff hr).mpr hrneg
    obtain ⟨n, hn, hlt⟩ := hdiv ((-ᶜ g) /ᶜ (-ᶜ r)) (XREAL_0.div_isReal (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hr))
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmul := mul_lt_mul_left_r (XREAL_0.neg_isReal hr) (seq_apply_isReal hs hm)
      (XREAL_0.div_isReal (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hr)) hnrpos (hlt m hm hnm)
    rw [XCMPLX_0.mul_comm (rc (XREAL_0.neg_isReal hr)) (rc (XREAL_0.div_isReal (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal hr))),
        XCMPLX_1.th87 (rc (XREAL_0.neg_isReal hg)) (rc (XREAL_0.neg_isReal hr)) hnrpos.2.symm] at hmul
    have hgt := neg_lt_neg_r (XREAL_0.mul_isReal (XREAL_0.neg_isReal hr) (seq_apply_isReal hs hm))
      (XREAL_0.neg_isReal hg) hmul
    rw [XCMPLX_0.neg_involutive (rc hg),
        XCMPLX_1.th174 (rc hr) (rc (seq_apply_isReal hs hm)),
        XCMPLX_0.neg_involutive (rc (XREAL_0.mul_isReal hr (seq_apply_isReal hs hm)))] at hgt
    rwa [VALUED_1.th6 (rc hr)]

/-- LIMFUNC1:16: Bounded-below minus divergent-to-(-infty) is divergent to +infty. -/
theorem th16 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1)
    (hbb : SEQ_2.isBoundedBelow seq) (hdiv : isDivergentToNegInfty seq1) :
    isDivergentToPosInfty (VALUED_1.fsub seq seq1) := by
  have h1 := th9 (SEQ_1.fneg_isRealSequence hs1) hs ((th15 hs1).2 hdiv) hbb
  have hneg_dom := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).1
  have hneg_app := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).2
  intro r hr
  obtain ⟨n, hn, hgt⟩ := h1 r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have h := hgt m hm hnm
  have hd1 : m ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.fneg seq1) seq) := by
    rw [VALUED_1.def1_dom, hneg_dom, seq_dom hs1, seq_dom hs, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  have hd2 : m ∈ RELAT_1.dom (VALUED_1.fsub seq seq1) := by
    rw [VALUED_1.th12, seq_dom hs, seq_dom hs1, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rw [VALUED_1.def1_apply hd1, hneg_app m,
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rc (seq_apply_isReal hs1 hm))) (rc (seq_apply_isReal hs hm)),
      ← XCMPLX_0.def8] at h
  rwa [VALUED_1.th13 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1) hd2]

/-- LIMFUNC1:17: Bounded-above minus divergent-to-(+infty) is divergent to -infty. -/
theorem th17 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1)
    (hba : SEQ_2.isBoundedAbove seq) (hdiv : isDivergentToPosInfty seq1) :
    isDivergentToNegInfty (VALUED_1.fsub seq seq1) := by
  have h1 := th12 (SEQ_1.fneg_isRealSequence hs1) hs ((th15 hs1).1 hdiv) hba
  have hneg_dom := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).1
  have hneg_app := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).2
  intro r hr
  obtain ⟨n, hn, hlt⟩ := h1 r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have h := hlt m hm hnm
  have hd1 : m ∈ RELAT_1.dom (VALUED_1.fadd (VALUED_1.fneg seq1) seq) := by
    rw [VALUED_1.def1_dom, hneg_dom, seq_dom hs1, seq_dom hs, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  have hd2 : m ∈ RELAT_1.dom (VALUED_1.fsub seq seq1) := by
    rw [VALUED_1.th12, seq_dom hs, seq_dom hs1, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rw [VALUED_1.def1_apply hd1, hneg_app m,
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rc (seq_apply_isReal hs1 hm))) (rc (seq_apply_isReal hs hm)),
      ← XCMPLX_0.def8] at h
  rwa [VALUED_1.th13 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1) hd2]

/-- LIMFUNC1:18: Divergent-to-(+infty) plus convergent is divergent to +infty. -/
theorem th18 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1)
    (hdiv : isDivergentToPosInfty seq) (hc : COMSEQ_2.isConvergent seq1) :
    isDivergentToPosInfty (VALUED_1.fadd seq seq1) :=
  th9 hs hs1 hdiv (SEQ_2.bounded_imp_boundedAbove_below hs1.1.1
    (SEQ_1.isRealSequence_isRealValued hs1) (COMSEQ_2.convergent_isBounded (seq_isComplexSequence hs1) hc)).2

/-- LIMFUNC1:19: Divergent-to-(-infty) plus convergent is divergent to -infty. -/
theorem th19 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1)
    (hdiv : isDivergentToNegInfty seq) (hc : COMSEQ_2.isConvergent seq1) :
    isDivergentToNegInfty (VALUED_1.fadd seq seq1) :=
  th12 hs hs1 hdiv (SEQ_2.bounded_imp_boundedAbove_below hs1.1.1
    (SEQ_1.isRealSequence_isRealValued hs1) (COMSEQ_2.convergent_isBounded (seq_isComplexSequence hs1) hc)).1

/-- LIMFUNC1:20 (Th20): The identity sequence seq.n = n is divergent to +infty. -/
theorem th20 {seq : TarskiSet.{u}}
    (h : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = n) :
    isDivergentToPosInfty seq := by
  intro r hr
  obtain ⟨n, hn, hrn⟩ := SEQ_4.th3 hr
  refine ⟨n, nat_mem_NAT hn, fun m hm hnm => ?_⟩
  rw [h m hm]
  exact lt_of_lt_of_le_r hr (nat_isReal (nat_mem_NAT hn)) (nat_isReal hm) hrn hnm

/-- LIMFUNC1:21 (Th21): The sequence seq.n = -n is divergent to -infty. -/
theorem th21 {seq : TarskiSet.{u}}
    (h : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = -ᶜ n) :
    isDivergentToNegInfty seq := by
  intro r hr
  obtain ⟨n, hn, hrn⟩ := SEQ_4.th3 (XREAL_0.neg_isReal hr)
  refine ⟨n, nat_mem_NAT hn, fun m hm hnm => ?_⟩
  rw [h m hm]
  have hlt := lt_of_lt_of_le_r (XREAL_0.neg_isReal hr) (nat_isReal (nat_mem_NAT hn)) (nat_isReal hm) hrn hnm
  have hneg := neg_lt_neg_r (XREAL_0.neg_isReal hr) (nat_isReal hm) hlt
  rwa [XCMPLX_0.neg_involutive (rc hr)] at hneg

/-- LIMFUNC1:22 (Th22): Product of divergent-to-(+infty) and sequence bounded below by r > 0
    is divergent to +infty. -/
theorem th22 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToPosInfty seq1)
    (h2 : ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ n, n ∈ NUMBERS.NAT → r ≤ᵉ FUNCT_1.apply seq2 n) :
    isDivergentToPosInfty (VALUED_1.fmul seq1 seq2) := by
  obtain ⟨r, hrR, hrpos, hbd⟩ := h2
  intro g hg
  obtain ⟨M, hMR, hgM, h0M⟩ := max_real hg zero_isReal
  obtain ⟨n, hn, hgt⟩ := h1 (M /ᶜ r) (XREAL_0.div_isReal hMR hrR)
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hs1m := seq_apply_isReal hs1 hm
  have hs2m := seq_apply_isReal hs2 hm
  have hlt1 := hgt m hm hnm
  have hMr_nonneg : (∅ : TarskiSet.{u}) ≤ᵉ M /ᶜ r := by
    by_cases hM0 : M = ∅
    · rw [hM0, zero_div_c (rc hrR)]; exact le_refl_r zero_isReal
    · exact (div_pos_r hMR hrR ⟨h0M, fun h => hM0 h.symm⟩ hrpos).1
  have hs1pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply seq1 m :=
    lt_of_le_of_lt_r zero_isReal (XREAL_0.div_isReal hMR hrR) hs1m hMr_nonneg hlt1
  have hmul1 : (M /ᶜ r) *ᶜ r <ᵉ FUNCT_1.apply seq1 m *ᶜ r :=
    XREAL_1.th68 (XREAL_0.div_isReal hMR hrR) hs1m hrR hrpos hlt1
  rw [XCMPLX_1.th87 (rc hMR) (rc hrR) hrpos.2.symm] at hmul1
  have hmul2 : FUNCT_1.apply seq1 m *ᶜ r ≤ᵉ FUNCT_1.apply seq1 m *ᶜ FUNCT_1.apply seq2 m :=
    mul_le_mul_left_r hs1m hrR hs2m hs1pos.1 (hbd m hm)
  have hdom : m ∈ RELAT_1.dom (VALUED_1.fmul seq1 seq2) := by
    rw [VALUED_1.def4_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rw [VALUED_1.def4_apply hdom]
  exact lt_of_le_of_lt_r hg hMR (XREAL_0.mul_isReal hs1m hs2m) hgM
    (lt_of_lt_of_le_r hMR (XREAL_0.mul_isReal hs1m hrR) (XREAL_0.mul_isReal hs1m hs2m) hmul1 hmul2)

/-- LIMFUNC1:23: Product of divergent-to-(-infty) and sequence bounded below by r > 0
    is divergent to -infty. -/
theorem th23 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToNegInfty seq1)
    (h2 : ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ n, n ∈ NUMBERS.NAT → r ≤ᵉ FUNCT_1.apply seq2 n) :
    isDivergentToNegInfty (VALUED_1.fmul seq1 seq2) := by
  have hns1 := SEQ_1.fneg_isRealSequence hs1
  have hm1 := SEQ_1.fmul_isRealSequence hns1 hs2
  have hpos := th22 hns1 hs2 ((th15 hs1).2 h1) h2
  have hneg := (th15 hm1).1 hpos
  have hneg1_dom := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).1
  have hneg1_app := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).2
  have hneg2_app := (VALUED_1.th8 hm1.1.1 (SEQ_1.isRealSequence_isComplexValued hm1)).2
  intro g hg
  obtain ⟨n, hn, hlt⟩ := hneg g hg
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have h := hlt m hm hnm
  have hd_m1 : m ∈ RELAT_1.dom (VALUED_1.fmul (VALUED_1.fneg seq1) seq2) := by
    rw [VALUED_1.def4_dom, hneg1_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  have hd_m2 : m ∈ RELAT_1.dom (VALUED_1.fmul seq1 seq2) := by
    rw [VALUED_1.def4_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rw [hneg2_app m, VALUED_1.def4_apply hd_m1, hneg1_app m,
      XCMPLX_1.th174 (rc (seq_apply_isReal hs1 hm)) (rc (seq_apply_isReal hs2 hm)),
      XCMPLX_0.neg_involutive (rc (XREAL_0.mul_isReal (seq_apply_isReal hs1 hm) (seq_apply_isReal hs2 hm)))] at h
  rwa [VALUED_1.def4_apply hd_m2]

/-- LIMFUNC1:24 (Th24): Product of two sequences divergent to -infty is divergent to +infty. -/
theorem th24 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToNegInfty seq1) (h2 : isDivergentToNegInfty seq2) :
    isDivergentToPosInfty (VALUED_1.fmul seq1 seq2) := by
  have hpos := th10 (SEQ_1.fneg_isRealSequence hs1) (SEQ_1.fneg_isRealSequence hs2)
    ((th15 hs1).2 h1) ((th15 hs2).2 h2)
  have hneg1_dom := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).1
  have hneg1_app := (VALUED_1.th8 hs1.1.1 (SEQ_1.isRealSequence_isComplexValued hs1)).2
  have hneg2_dom := (VALUED_1.th8 hs2.1.1 (SEQ_1.isRealSequence_isComplexValued hs2)).1
  have hneg2_app := (VALUED_1.th8 hs2.1.1 (SEQ_1.isRealSequence_isComplexValued hs2)).2
  intro g hg
  obtain ⟨n, hn, hgt⟩ := hpos g hg
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have h := hgt m hm hnm
  have hdm1 : m ∈ RELAT_1.dom (VALUED_1.fmul (VALUED_1.fneg seq1) (VALUED_1.fneg seq2)) := by
    rw [VALUED_1.def4_dom, hneg1_dom, hneg2_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]
    exact ⟨hm, hm⟩
  have hdm2 : m ∈ RELAT_1.dom (VALUED_1.fmul seq1 seq2) := by
    rw [VALUED_1.def4_dom, seq_dom hs1, seq_dom hs2, XBOOLE_0.def4]; exact ⟨hm, hm⟩
  rw [VALUED_1.def4_apply hdm1, hneg1_app m, hneg2_app m,
      neg_mul_neg_c (rc (seq_apply_isReal hs1 hm)) (rc (seq_apply_isReal hs2 hm))] at h
  rwa [VALUED_1.def4_apply hdm2]

/-- LIMFUNC1:25 (Th25): Absolute value of a sequence divergent to +infty or -infty is
    divergent to +infty. -/
theorem th25 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hdiv : isDivergentToPosInfty seq ∨ isDivergentToNegInfty seq) :
    isDivergentToPosInfty (VALUED_1.fabs seq) := by
  intro r hr
  rcases hdiv with hpos | hneg
  · obtain ⟨n, hn, hgt⟩ := hpos r hr
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmR := seq_apply_isReal hs hm
    have hdom : m ∈ RELAT_1.dom (VALUED_1.fabs seq) := by rw [VALUED_1.def11_dom, seq_dom hs]; exact hm
    rw [VALUED_1.def11_apply hdom]
    exact lt_of_lt_of_le_r hr hmR (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)) (hgt m hm hnm) (ABSVALUE.th4 hmR).2
  · obtain ⟨n, hn, hlt⟩ := hneg (-ᶜ r) (XREAL_0.neg_isReal hr)
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmR := seq_apply_isReal hs hm
    have hgt := neg_lt_neg_r hmR (XREAL_0.neg_isReal hr) (hlt m hm hnm)
    rw [XCMPLX_0.neg_involutive (rc hr)] at hgt
    have hdom : m ∈ RELAT_1.dom (VALUED_1.fabs seq) := by rw [VALUED_1.def11_dom, seq_dom hs]; exact hm
    rw [VALUED_1.def11_apply hdom]
    have hle : (-ᶜ FUNCT_1.apply seq m) ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply seq m) := by
      have h1 := neg_le_neg_r (XREAL_0.neg_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m))) hmR (ABSVALUE.th4 hmR).1
      rwa [XCMPLX_0.neg_involutive (rc (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)))] at h1
    exact lt_of_lt_of_le_r hr (XREAL_0.neg_isReal hmR) (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)) hgt hle

/-- LIMFUNC1:26 (Th26): Every subsequence of a sequence divergent to +infty is divergent to +infty. -/
theorem th26 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hdiv : isDivergentToPosInfty seq) (hsub : VALUED_0.isSubsequence seq seq1) :
    isDivergentToPosInfty seq1 := by
  obtain ⟨Ns, hNs_seq, hNs_inc, heq⟩ := hsub.2
  intro r hr
  obtain ⟨n, hn, hgt⟩ := hdiv r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hNm : FUNCT_1.apply Ns m ∈ NUMBERS.NAT := FUNCT_2.th5 hNs_seq NAT_nonempty hm
  have hm_le_Nm : m ≤ᵉ FUNCT_1.apply Ns m := SEQM_3.th14 hNs_seq hNs_inc hm
  have hn_le_Nm : n ≤ᵉ FUNCT_1.apply Ns m :=
    le_trans_r (nat_isReal hn) (nat_isReal hm) (nat_isReal hNm) hnm hm_le_Nm
  rw [heq, FUNCT_1.th13 hNs_seq.1.1.2 hs.1.1.2 ((hNs_seq.2.1 NAT_nonempty).symm ▸ hm)]
  exact hgt _ hNm hn_le_Nm

/-- LIMFUNC1:27 (Th27): Every subsequence of a sequence divergent to -infty is divergent to -infty. -/
theorem th27 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hdiv : isDivergentToNegInfty seq) (hsub : VALUED_0.isSubsequence seq seq1) :
    isDivergentToNegInfty seq1 := by
  obtain ⟨Ns, hNs_seq, hNs_inc, heq⟩ := hsub.2
  intro r hr
  obtain ⟨n, hn, hlt⟩ := hdiv r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hNm : FUNCT_1.apply Ns m ∈ NUMBERS.NAT := FUNCT_2.th5 hNs_seq NAT_nonempty hm
  have hm_le_Nm : m ≤ᵉ FUNCT_1.apply Ns m := SEQM_3.th14 hNs_seq hNs_inc hm
  have hn_le_Nm : n ≤ᵉ FUNCT_1.apply Ns m :=
    le_trans_r (nat_isReal hn) (nat_isReal hm) (nat_isReal hNm) hnm hm_le_Nm
  rw [heq, FUNCT_1.th13 hNs_seq.1.1.2 hs.1.1.2 ((hNs_seq.2.1 NAT_nonempty).symm ▸ hm)]
  exact hlt _ hNm hn_le_Nm

/-- LIMFUNC1:28: Product of divergent-to-(+infty) and convergent sequence with positive limit
    is divergent to +infty. -/
theorem th28 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (h1 : isDivergentToPosInfty seq1) (h2c : COMSEQ_2.isConvergent seq2)
    (h2pos : (∅ : TarskiSet.{u}) <ᵉ SEQ_2.lim seq2) :
    isDivergentToPosInfty (VALUED_1.fmul seq1 seq2) := by
  obtain ⟨k, hk, hhalf⟩ := th5 hs2 h2c h2pos
  have hgR := SEQ_2.lim_isReal hs2 h2c
  have hhalfR := XREAL_0.div_isReal hgR two_isReal
  have hhalfPos := div_pos_r hgR two_isReal h2pos zero_lt_two
  have hsh_div : isDivergentToPosInfty (NAT_1.shift (VALUED_1.fmul seq1 seq2) k) := by
    rw [SEQM_3.th19 hs1 hs2 (mem_NAT_isNatural hk)]
    refine th22 (shift_isRealSequence hs1 hk) (shift_isRealSequence hs2 hk) (shift_divPos hk h1)
      ⟨SEQ_2.lim seq2 /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one), hhalfR, hhalfPos, fun n hn => ?_⟩
    rw [shift_apply hn]
    exact (hhalf (n +ᶜ k) (nat_add_mem_NAT hn hk) (nat_le_add_left hn hk)).1
  exact (th7 (SEQ_1.fmul_isRealSequence hs1 hs2) hk).1 hsh_div

/-- LIMFUNC1:29 (Th29): A non-decreasing sequence not bounded above is divergent to +infty. -/
theorem th29 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnd : VALUED_0.isNonDecreasing seq) (hnba : ¬ SEQ_2.isBoundedAbove seq) :
    isDivergentToPosInfty seq := by
  intro r hr
  exact Classical.byContradiction fun hno => hnba <|
    (SEQ_2.def3 hs).mpr ⟨r +ᶜ FUNCT_3.one, XREAL_0.add_isReal hr one_isReal, fun n hn =>
      Classical.byContradiction fun hge => by
  have hle : r +ᶜ FUNCT_3.one ≤ᵉ FUNCT_1.apply seq n :=
    le_of_not_lt_r (XREAL_0.add_isReal hr one_isReal) (seq_apply_isReal hs hn) hge
  apply hno
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hmono := (SEQM_3.th6 hs).mp hnd n m hn hm hnm
  have hrlt : r <ᵉ r +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal hr zero_lt_one
  exact lt_of_lt_of_le_r hr (XREAL_0.add_isReal hr one_isReal) (seq_apply_isReal hs hm) hrlt
    (le_trans_r (XREAL_0.add_isReal hr one_isReal) (seq_apply_isReal hs hn) (seq_apply_isReal hs hm) hle hmono)⟩

/-- LIMFUNC1:30 (Th30): A non-increasing sequence not bounded below is divergent to -infty. -/
theorem th30 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hni : VALUED_0.isNonIncreasing seq) (hnbb : ¬ SEQ_2.isBoundedBelow seq) :
    isDivergentToNegInfty seq := by
  intro r hr
  exact Classical.byContradiction fun hno => hnbb <|
    (SEQ_2.def4 hs).mpr ⟨r -ᶜ FUNCT_3.one, XREAL_0.sub_isReal hr one_isReal, fun n hn =>
      Classical.byContradiction fun hle => by
  have hge : FUNCT_1.apply seq n ≤ᵉ r -ᶜ FUNCT_3.one :=
    le_of_not_lt_r (seq_apply_isReal hs hn) (XREAL_0.sub_isReal hr one_isReal) hle
  apply hno
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hmono := (SEQM_3.th8 hs).mp hni n m hn hm hnm
  have hrlt : r -ᶜ FUNCT_3.one <ᵉ r := XREAL_1.th44 one_isReal hr zero_lt_one
  exact lt_of_le_of_lt_r (seq_apply_isReal hs hm) (XREAL_0.sub_isReal hr one_isReal) hr
    (le_trans_r (seq_apply_isReal hs hm) (seq_apply_isReal hs hn) (XREAL_0.sub_isReal hr one_isReal) hmono hge) hrlt⟩

/-- LIMFUNC1:31: An increasing sequence not bounded above is divergent to +infty. -/
theorem th31 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hinc : VALUED_0.isIncreasing seq) (hnba : ¬ SEQ_2.isBoundedAbove seq) :
    isDivergentToPosInfty seq :=
  th29 hs (VALUED_0.increasing_isNonDecreasing hs.1.1 (fun y hy => re (SEQ_1.isRealSequence_isRealValued hs y hy)) hinc) hnba

/-- LIMFUNC1:32: A decreasing sequence not bounded below is divergent to -infty. -/
theorem th32 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hdec : VALUED_0.isDecreasing seq) (hnbb : ¬ SEQ_2.isBoundedBelow seq) :
    isDivergentToNegInfty seq :=
  th30 hs (VALUED_0.decreasing_isNonIncreasing hs.1.1 (fun y hy => re (SEQ_1.isRealSequence_isRealValued hs y hy)) hdec) hnbb

/-- LIMFUNC1:33: Every monotone sequence is convergent, divergent to +infty, or divergent to -infty. -/
theorem th33 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hmono : SEQM_3.isMonotone seq) :
    COMSEQ_2.isConvergent seq ∨ isDivergentToPosInfty seq ∨ isDivergentToNegInfty seq := by
  rcases hmono with hnd | hni
  · by_cases hba : SEQ_2.isBoundedAbove seq
    · exact Or.inl (SEQ_4.nondec_boundedAbove_convergent hs hnd hba)
    · exact Or.inr (Or.inl (th29 hs hnd hba))
  · by_cases hbb : SEQ_2.isBoundedBelow seq
    · exact Or.inl (SEQ_4.noninc_boundedBelow_convergent hs hni hbb)
    · exact Or.inr (Or.inr (th30 hs hni hbb))

/-- LIMFUNC1:34 (Th34): Reciprocal of a sequence divergent to +infty or -infty converges to 0. -/
theorem th34 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hdiv : isDivergentToPosInfty seq ∨ isDivergentToNegInfty seq) :
    COMSEQ_2.isConvergent (VALUED_1.finv seq) ∧ SEQ_2.lim (VALUED_1.finv seq) = ∅ := by
  have hinv := SEQ_1.finv_isRealSequence hs
  have hconv : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply (VALUED_1.finv seq) m -ᶜ ∅) <ᵉ p := by
    intro p hpR hppos
    have hdivA := th25 hs hdiv
    obtain ⟨n, hn, hgt⟩ := hdivA (FUNCT_3.one /ᶜ p) (XREAL_0.div_isReal one_isReal hpR)
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hmR := seq_apply_isReal hs hm
    have hdomA : m ∈ RELAT_1.dom (VALUED_1.fabs seq) := by rw [VALUED_1.def11_dom, seq_dom hs]; exact hm
    have hdomI : m ∈ RELAT_1.dom (VALUED_1.finv seq) := by rw [VALUED_1.def7_dom, seq_dom hs]; exact hm
    have hlt := hgt m hm hnm
    rw [VALUED_1.def11_apply hdomA] at hlt
    have h1ppos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ p := div_pos_r one_isReal hpR zero_lt_one hppos
    have habspos : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (FUNCT_1.apply seq m) :=
      lt_trans_r zero_isReal (XREAL_0.div_isReal one_isReal hpR) (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)) h1ppos hlt
    rw [VALUED_1.def7_apply hdomI, sub_zero_c (XCMPLX_0.inv_isComplex (rc hmR)),
        COMPLEX1.th66 (rc hmR)]
    have hmul := XREAL_1.th68 (XREAL_0.div_isReal one_isReal hpR) (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)) hpR hppos hlt
    rw [XCMPLX_1.th87 one_isComplex (rc hpR) hppos.2.symm] at hmul
    have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv (COMPLEX1.cabs (FUNCT_1.apply seq m)) :=
      (XREAL_1.th122 (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m))).mp habspos
    have hmul2 := mul_lt_mul_left_r (XREAL_0.inv_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)))
      one_isReal (XREAL_0.mul_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)) hpR) hinv_pos hmul
    rw [mul_one_c (rc (XREAL_0.inv_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)))),
        XCMPLX_1.th4 (rc (XREAL_0.inv_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m))))
          (rc (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m))) (rc hpR),
        XCMPLX_0.mul_comm (rc (XREAL_0.inv_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)))) (rc (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m))),
        (XCMPLX_0.def7 (rc (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)))).1 habspos.2.symm,
        one_mul_c (rc hpR)] at hmul2
    exact hmul2
  have hc : COMSEQ_2.isConvergent (VALUED_1.finv seq) :=
    (SEQ_2.def6 hinv).mpr ⟨∅, zero_isReal, hconv⟩
  exact ⟨hc, ((SEQ_2.def7 hinv hc zero_isReal).mpr hconv).symm⟩

/-- LIMFUNC1:35 (Th35): Reciprocal of a sequence converging to 0 that is eventually positive
    is divergent to +infty. -/
theorem th35 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) (hlim : SEQ_2.lim seq = ∅)
    (hpos : ∃ k, k ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → k ≤ᵉ n → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply seq n) :
    isDivergentToPosInfty (VALUED_1.finv seq) := by
  obtain ⟨k, hk, hgt0⟩ := hpos
  intro r hr
  obtain ⟨M, hMR, hrM, h1M⟩ := max_real hr one_isReal
  have hMpos : (∅ : TarskiSet.{u}) <ᵉ M := lt_of_lt_of_le_r zero_isReal one_isReal hMR zero_lt_one h1M
  have h1Mpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one /ᶜ M := div_pos_r one_isReal hMR zero_lt_one hMpos
  obtain ⟨n1, hn1, hball⟩ := (SEQ_2.def7 hs hc zero_isReal).mp hlim.symm (FUNCT_3.one /ᶜ M)
    (XREAL_0.div_isReal one_isReal hMR) h1Mpos
  obtain ⟨n, hn, hkn, hn1n⟩ := max_nat hk hn1
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have hmR := seq_apply_isReal hs hm
  have hsm_pos := hgt0 m hm (le_trans_r (nat_isReal hk) (nat_isReal hn) (nat_isReal hm) hkn hnm)
  have hlt := hball m hm (le_trans_r (nat_isReal hn1) (nat_isReal hn) (nat_isReal hm) hn1n hnm)
  rw [sub_zero_c (rc hmR)] at hlt
  have hlt' : FUNCT_1.apply seq m <ᵉ FUNCT_3.one /ᶜ M :=
    lt_of_le_of_lt_r hmR (COMPLEX1.cabs_isReal (FUNCT_1.apply seq m)) (XREAL_0.div_isReal one_isReal hMR)
      (ABSVALUE.th4 hmR).2 hlt
  have hmul1 := XREAL_1.th68 hmR (XREAL_0.div_isReal one_isReal hMR) hMR hMpos hlt'
  rw [XCMPLX_1.th87 one_isComplex (rc hMR) hMpos.2.symm] at hmul1
  have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv (FUNCT_1.apply seq m) := (XREAL_1.th122 hmR).mp hsm_pos
  have hmul2 := mul_lt_mul_left_r (XREAL_0.inv_isReal hmR) (XREAL_0.mul_isReal hmR hMR) one_isReal hinv_pos hmul1
  rw [mul_one_c (rc (XREAL_0.inv_isReal hmR)),
      XCMPLX_1.th4 (rc (XREAL_0.inv_isReal hmR)) (rc hmR) (rc hMR),
      XCMPLX_0.mul_comm (rc (XREAL_0.inv_isReal hmR)) (rc hmR),
      (XCMPLX_0.def7 (rc hmR)).1 hsm_pos.2.symm, one_mul_c (rc hMR)] at hmul2
  have hdom : m ∈ RELAT_1.dom (VALUED_1.finv seq) := by rw [VALUED_1.def7_dom, seq_dom hs]; exact hm
  rw [VALUED_1.def7_apply hdom]
  exact lt_of_le_of_lt_r hr hMR (XREAL_0.inv_isReal hmR) hrM hmul2

/-- LIMFUNC1:36 (Th36): Reciprocal of a sequence converging to 0 that is eventually negative
    is divergent to -infty. -/
theorem th36 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) (hlim : SEQ_2.lim seq = ∅)
    (hneg : ∃ k, k ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → k ≤ᵉ n → FUNCT_1.apply seq n <ᵉ (∅ : TarskiSet.{u})) :
    isDivergentToNegInfty (VALUED_1.finv seq) := by
  have hns := SEQ_1.fneg_isRealSequence hs
  have hnc := SEQ_2.th9 hs hc
  have hnlim : SEQ_2.lim (VALUED_1.fneg seq) = ∅ := by
    rw [SEQ_2.th10 hs hc, hlim, neg_zero_c]
  have hneg_dom := (VALUED_1.th8 hs.1.1 (SEQ_1.isRealSequence_isComplexValued hs)).1
  have hneg_app := (VALUED_1.th8 hs.1.1 (SEQ_1.isRealSequence_isComplexValued hs)).2
  obtain ⟨k, hk, hlt0⟩ := hneg
  have hnpos : ∃ k, k ∈ NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → k ≤ᵉ n →
      (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply (VALUED_1.fneg seq) n := by
    refine ⟨k, hk, fun n hn hkn => ?_⟩
    rw [hneg_app n]
    exact (zero_lt_neg_iff (seq_apply_isReal hs hn)).mpr (hlt0 n hn hkn)
  have hinv_ns := SEQ_1.finv_isRealSequence hns
  have hneg2_app := (VALUED_1.th8 hinv_ns.1.1 (SEQ_1.isRealSequence_isComplexValued hinv_ns)).2
  have hdiv := (th15 hinv_ns).1 (th35 hns hnc hnlim hnpos)
  intro r hr
  obtain ⟨n, hn, hlt⟩ := hdiv r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  have h := hlt m hm hnm
  have hd_inv1 : m ∈ RELAT_1.dom (VALUED_1.finv (VALUED_1.fneg seq)) := by
    rw [VALUED_1.def7_dom, hneg_dom, seq_dom hs]; exact hm
  have hd_inv2 : m ∈ RELAT_1.dom (VALUED_1.finv seq) := by rw [VALUED_1.def7_dom, seq_dom hs]; exact hm
  rw [hneg2_app m, VALUED_1.def7_apply hd_inv1, hneg_app m,
      XCMPLX_1.th222 (rc (seq_apply_isReal hs hm)),
      XCMPLX_0.neg_involutive (XCMPLX_0.inv_isComplex (rc (seq_apply_isReal hs hm)))] at h
  rwa [VALUED_1.def7_apply hd_inv2]

/-- LIMFUNC1:37 (Th37): Reciprocal of a non-zero, non-decreasing sequence converging to 0
    is divergent to -infty. -/
theorem th37 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnz : SEQ_1.isNonZero seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq = ∅) (hnd : VALUED_0.isNonDecreasing seq) :
    isDivergentToNegInfty (VALUED_1.finv seq) :=
  th36 hs hc hlim ⟨∅, NUMBERS.zero_mem_NAT, fun n hn _ => th2 hs hnz hc hlim hnd n hn⟩

/-- LIMFUNC1:38 (Th38): Reciprocal of a non-zero, non-increasing sequence converging to 0
    is divergent to +infty. -/
theorem th38 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnz : SEQ_1.isNonZero seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq = ∅) (hni : VALUED_0.isNonIncreasing seq) :
    isDivergentToPosInfty (VALUED_1.finv seq) :=
  th35 hs hc hlim ⟨∅, NUMBERS.zero_mem_NAT, fun n hn _ => th3 hs hnz hc hlim hni n hn⟩

/-- LIMFUNC1:39: Reciprocal of a non-zero, increasing sequence converging to 0 is divergent to -infty. -/
theorem th39 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnz : SEQ_1.isNonZero seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq = ∅) (hinc : VALUED_0.isIncreasing seq) :
    isDivergentToNegInfty (VALUED_1.finv seq) :=
  th37 hs hnz hc hlim (VALUED_0.increasing_isNonDecreasing hs.1.1 (fun y hy => re (SEQ_1.isRealSequence_isRealValued hs y hy)) hinc)

/-- LIMFUNC1:40: Reciprocal of a non-zero, decreasing sequence converging to 0 is divergent to +infty. -/
theorem th40 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hnz : SEQ_1.isNonZero seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : SEQ_2.lim seq = ∅) (hdec : VALUED_0.isDecreasing seq) :
    isDivergentToPosInfty (VALUED_1.finv seq) :=
  th38 hs hnz hc hlim (VALUED_0.decreasing_isNonIncreasing hs.1.1 (fun y hy => re (SEQ_1.isRealSequence_isRealValued hs y hy)) hdec)

/-- LIMFUNC1:41: Quotient of a bounded sequence by a sequence divergent to +infty or -infty
    converges to 0. -/
theorem th41 {seq1 seq2 : TarskiSet.{u}} (hs1 : SEQ_1.isRealSequence seq1)
    (hs2 : SEQ_1.isRealSequence seq2)
    (hb : COMSEQ_2.isBounded seq1) (hdiv : isDivergentToPosInfty seq2 ∨ isDivergentToNegInfty seq2) :
    COMSEQ_2.isConvergent (VALUED_1.fdiv seq1 seq2) ∧ SEQ_2.lim (VALUED_1.fdiv seq1 seq2) = ∅ := by
  have ⟨hinv_c, hinv_l⟩ := th34 hs2 hdiv
  have hinv_s := SEQ_1.finv_isRealSequence hs2
  show COMSEQ_2.isConvergent (VALUED_1.fmul seq1 (VALUED_1.finv seq2)) ∧
    SEQ_2.lim (VALUED_1.fmul seq1 (VALUED_1.finv seq2)) = ∅
  have hmul_s := SEQ_1.fmul_isRealSequence hs1 hinv_s
  obtain ⟨B, hBR, hBpos, hBbd⟩ := (COMSEQ_2.th8 (seq_isComplexSequence hs1)).mp hb
  have hconv : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply (VALUED_1.fmul seq1 (VALUED_1.finv seq2)) m -ᶜ ∅) <ᵉ p := by
    intro p hpR hppos
    obtain ⟨n, hn, hball⟩ := (SEQ_2.def7 hinv_s hinv_c zero_isReal).mp hinv_l.symm
      (p /ᶜ B) (XREAL_0.div_isReal hpR hBR) (div_pos_r hpR hBR hppos hBpos)
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hm1 := seq_apply_isReal hs1 hm
    have hm2 := seq_apply_isReal hinv_s hm
    have hdm : m ∈ RELAT_1.dom (VALUED_1.fmul seq1 (VALUED_1.finv seq2)) := by
      rw [VALUED_1.def4_dom, seq_dom hs1, seq_dom hinv_s, XBOOLE_0.def4]; exact ⟨hm, hm⟩
    rw [VALUED_1.def4_apply hdm, sub_zero_c (rc (XREAL_0.mul_isReal hm1 hm2)),
        COMPLEX1.th65 (rc hm1) (rc hm2)]
    have hlt2 := hball m hm hnm
    rw [sub_zero_c (rc hm2)] at hlt2
    have hlt1 := hBbd m hm
    have h1 := XREAL_1.th64 (COMPLEX1.cabs_isReal (FUNCT_1.apply seq1 m)) hBR (COMPLEX1.cabs_isReal (FUNCT_1.apply (VALUED_1.finv seq2) m))
      hlt1.1 (COMPLEX1.th46 (rc hm2))
    have h2 := mul_lt_mul_left_r hBR (COMPLEX1.cabs_isReal (FUNCT_1.apply (VALUED_1.finv seq2) m)) (XREAL_0.div_isReal hpR hBR) hBpos hlt2
    rw [XCMPLX_0.mul_comm (rc hBR) (rc (XREAL_0.div_isReal hpR hBR)),
        XCMPLX_1.th87 (rc hpR) (rc hBR) hBpos.2.symm] at h2
    exact lt_of_le_of_lt_r (XREAL_0.mul_isReal (COMPLEX1.cabs_isReal (FUNCT_1.apply seq1 m)) (COMPLEX1.cabs_isReal (FUNCT_1.apply (VALUED_1.finv seq2) m)))
      (XREAL_0.mul_isReal hBR (COMPLEX1.cabs_isReal (FUNCT_1.apply (VALUED_1.finv seq2) m))) hpR h1 h2
  have hc : COMSEQ_2.isConvergent (VALUED_1.fmul seq1 (VALUED_1.finv seq2)) :=
    (SEQ_2.def6 hmul_s).mpr ⟨∅, zero_isReal, hconv⟩
  exact ⟨hc, ((SEQ_2.def7 hmul_s hc zero_isReal).mpr hconv).symm⟩

/-- LIMFUNC1:42 (Th42): Comparison test for divergence to +infty. -/
theorem th42 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1)
    (hdiv : isDivergentToPosInfty seq)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq1 n) :
    isDivergentToPosInfty seq1 := by
  intro r hr
  obtain ⟨n, hn, hgt⟩ := hdiv r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  exact lt_of_lt_of_le_r hr (seq_apply_isReal hs hm) (seq_apply_isReal hs1 hm) (hgt m hm hnm) (hle m hm)

/-- LIMFUNC1:43 (Th43): Comparison test for divergence to -infty. -/
theorem th43 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hs1 : SEQ_1.isRealSequence seq1)
    (hdiv : isDivergentToNegInfty seq)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n ≤ᵉ FUNCT_1.apply seq n) :
    isDivergentToNegInfty seq1 := by
  intro r hr
  obtain ⟨n, hn, hlt⟩ := hdiv r hr
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  exact lt_of_le_of_lt_r (seq_apply_isReal hs1 hm) (seq_apply_isReal hs hm) hr (hle m hm) (hlt m hm hnm)


-- ============================================================================
-- Definitions 6–11: Limits and divergence of real functions at +infty / -infty
-- ============================================================================

/-- LIMFUNC1:def 6: f is convergent_in+infty. -/
def isConvergentInPosInfty (f : TarskiSet.{u}) : Prop :=
  (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) ∧
  ∃ g, XREAL_0.isReal g ∧ ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
    RELAT_1.rng seq ⊆ RELAT_1.dom f →
    COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) ∧
    SEQ_2.lim (FUNCT_2.composeAlong f seq) = g

/-- LIMFUNC1:def 7: f is divergent_in+infty_to+infty. -/
def isDivergentInPosInftyToPosInfty (f : TarskiSet.{u}) : Prop :=
  (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) ∧
  ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
    RELAT_1.rng seq ⊆ RELAT_1.dom f →
    isDivergentToPosInfty (FUNCT_2.composeAlong f seq)

/-- LIMFUNC1:def 8: f is divergent_in+infty_to-infty. -/
def isDivergentInPosInftyToNegInfty (f : TarskiSet.{u}) : Prop :=
  (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) ∧
  ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
    RELAT_1.rng seq ⊆ RELAT_1.dom f →
    isDivergentToNegInfty (FUNCT_2.composeAlong f seq)

/-- LIMFUNC1:def 9: f is convergent_in-infty. -/
def isConvergentInNegInfty (f : TarskiSet.{u}) : Prop :=
  (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) ∧
  ∃ g, XREAL_0.isReal g ∧ ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
    RELAT_1.rng seq ⊆ RELAT_1.dom f →
    COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) ∧
    SEQ_2.lim (FUNCT_2.composeAlong f seq) = g

/-- LIMFUNC1:def 10: f is divergent_in-infty_to+infty. -/
def isDivergentInNegInftyToPosInfty (f : TarskiSet.{u}) : Prop :=
  (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) ∧
  ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
    RELAT_1.rng seq ⊆ RELAT_1.dom f →
    isDivergentToPosInfty (FUNCT_2.composeAlong f seq)

/-- LIMFUNC1:def 11: f is divergent_in-infty_to-infty. -/
def isDivergentInNegInftyToNegInfty (f : TarskiSet.{u}) : Prop :=
  (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) ∧
  ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
    RELAT_1.rng seq ⊆ RELAT_1.dom f →
    isDivergentToNegInfty (FUNCT_2.composeAlong f seq)

-- Helper: build a sequence diverging to +infty with predicate P on its terms
open Classical in
private theorem exists_divPosSeq {P : TarskiSet.{u} → Prop}
    (hP : ∀ r, XREAL_0.isReal r → ∃ x, XREAL_0.isReal x ∧ r <ᵉ x ∧ P x) :
    ∃ seq, SEQ_1.isRealSequence seq ∧ isDivergentToPosInfty seq ∧
      ∀ n, n ∈ NUMBERS.NAT → P (FUNCT_1.apply seq n) := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if hn : n ∈ NUMBERS.NAT then Classical.choose (hP n (nat_isReal hn)) else ∅
  have hF_spec : ∀ n (hn : n ∈ NUMBERS.NAT),
      XREAL_0.isReal (F n) ∧ n <ᵉ F n ∧ P (F n) := fun n hn => by
    simp only [F, dite_eq_left hn]; exact Classical.choose_spec (hP n (nat_isReal hn))
  let seq := VALUED_1.mkFun NUMBERS.NAT F
  have hs : SEQ_1.isRealSequence seq := mkSeq_isRealSequence F (fun n hn => (hF_spec n hn).1)
  have hid : SEQ_1.isRealSequence (VALUED_1.mkFun NUMBERS.NAT id) :=
    mkSeq_isRealSequence id (fun n hn => nat_isReal hn)
  have hid_div : isDivergentToPosInfty (VALUED_1.mkFun NUMBERS.NAT id) :=
    th20 (fun n hn => mkSeq_apply id hn)
  have hdiv : isDivergentToPosInfty seq :=
    th42 hid hs hid_div (fun n hn => by
      rw [mkSeq_apply id hn, mkSeq_apply F hn]; exact (hF_spec n hn).2.1.1)
  exact ⟨seq, hs, hdiv, fun n hn => by rw [mkSeq_apply F hn]; exact (hF_spec n hn).2.2⟩

-- Helper: build a sequence diverging to -infty with predicate P on its terms
open Classical in
private theorem exists_divNegSeq {P : TarskiSet.{u} → Prop}
    (hP : ∀ r, XREAL_0.isReal r → ∃ x, XREAL_0.isReal x ∧ x <ᵉ r ∧ P x) :
    ∃ seq, SEQ_1.isRealSequence seq ∧ isDivergentToNegInfty seq ∧
      ∀ n, n ∈ NUMBERS.NAT → P (FUNCT_1.apply seq n) := by
  let F : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if hn : n ∈ NUMBERS.NAT then Classical.choose (hP (-ᶜ n) (XREAL_0.neg_isReal (nat_isReal hn))) else ∅
  have hF_spec : ∀ n (hn : n ∈ NUMBERS.NAT),
      XREAL_0.isReal (F n) ∧ F n <ᵉ (-ᶜ n) ∧ P (F n) := fun n hn => by
    simp only [F, dite_eq_left hn]; exact Classical.choose_spec (hP (-ᶜ n) (XREAL_0.neg_isReal (nat_isReal hn)))
  let seq := VALUED_1.mkFun NUMBERS.NAT F
  have hs : SEQ_1.isRealSequence seq := mkSeq_isRealSequence F (fun n hn => (hF_spec n hn).1)
  have hnid : SEQ_1.isRealSequence (VALUED_1.mkFun NUMBERS.NAT (fun n => -ᶜ n)) :=
    mkSeq_isRealSequence (fun n => -ᶜ n) (fun n hn => XREAL_0.neg_isReal (nat_isReal hn))
  have hnid_div : isDivergentToNegInfty (VALUED_1.mkFun NUMBERS.NAT (fun n => -ᶜ n)) :=
    th21 (fun n hn => mkSeq_apply (fun n => -ᶜ n) hn)
  have hdiv : isDivergentToNegInfty seq :=
    th43 hnid hs hnid_div (fun n hn => by
      rw [mkSeq_apply (fun n => -ᶜ n) hn, mkSeq_apply F hn]; exact (hF_spec n hn).2.1.1)
  exact ⟨seq, hs, hdiv, fun n hn => by rw [mkSeq_apply F hn]; exact (hF_spec n hn).2.2⟩

-- ============================================================================
-- Theorems Th44–Th49: Epsilon-M / M-N characterizations at +infty and -infty
-- ============================================================================

/-- LIMFUNC1:44: Characterization of convergent_in+infty. -/
theorem th44 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    isConvergentInPosInfty f ↔
      (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) ∧
      ∃ g, XREAL_0.isReal g ∧ ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
        ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r <ᵉ r1 → r1 ∈ RELAT_1.dom f →
          COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g) <ᵉ g1 := by
  constructor
  · rintro ⟨hunb, g, hgR, hseq⟩
    refine ⟨hunb, g, hgR, fun g1 hg1R hg1pos => Classical.byContradiction fun hno => ?_⟩
    have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r <ᵉ r1 ∧
        (r1 ∈ RELAT_1.dom f ∧ g1 ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g)) := fun r hr =>
      Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
        Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
          le_of_not_lt_r hg1R (COMPLEX1.cabs_isReal _) hlt⟩⟩
    obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divPosSeq hP
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
    have ⟨hc, hlim⟩ := hseq seq hs hdiv hrng
    have hfs := composeAlong_isRealSequence hf hs hrng
    obtain ⟨n, hn, hball⟩ := (SEQ_2.def7 hfs hc hgR).mp hlim.symm g1 hg1R hg1pos
    have hlt := hball n hn (le_refl_r (nat_isReal hn))
    rw [composeAlong_apply hf hs hn] at hlt
    exact not_lt_of_le_r hg1R (COMPLEX1.cabs_isReal _) (hseqP n hn).2 hlt
  · rintro ⟨hunb, g, hgR, heps⟩
    refine ⟨hunb, g, hgR, fun seq hs hdiv hrng => ?_⟩
    have hfs := composeAlong_isRealSequence hf hs hrng
    have hconv : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (FUNCT_2.composeAlong f seq) m -ᶜ g) <ᵉ p := by
      intro p hpR hppos
      obtain ⟨r, hrR, hbd⟩ := heps p hpR hppos
      obtain ⟨n, hn, hgt⟩ := hdiv r hrR
      refine ⟨n, hn, fun m hm hnm => ?_⟩
      rw [composeAlong_apply hf hs hm]
      exact hbd _ (seq_apply_isReal hs hm) (hgt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)
    have hc : COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) := (SEQ_2.def6 hfs).mpr ⟨g, hgR, hconv⟩
    exact ⟨hc, ((SEQ_2.def7 hfs hc hgR).mpr hconv).symm⟩

/-- LIMFUNC1:45: Characterization of convergent_in-infty. -/
theorem th45 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    isConvergentInNegInfty f ↔
      (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) ∧
      ∃ g, XREAL_0.isReal g ∧ ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
        ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r1 <ᵉ r → r1 ∈ RELAT_1.dom f →
          COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g) <ᵉ g1 := by
  constructor
  · rintro ⟨hunb, g, hgR, hseq⟩
    refine ⟨hunb, g, hgR, fun g1 hg1R hg1pos => Classical.byContradiction fun hno => ?_⟩
    have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r1 <ᵉ r ∧
        (r1 ∈ RELAT_1.dom f ∧ g1 ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g)) := fun r hr =>
      Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
        Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
          le_of_not_lt_r hg1R (COMPLEX1.cabs_isReal _) hlt⟩⟩
    obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divNegSeq hP
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
    have ⟨hc, hlim⟩ := hseq seq hs hdiv hrng
    have hfs := composeAlong_isRealSequence hf hs hrng
    obtain ⟨n, hn, hball⟩ := (SEQ_2.def7 hfs hc hgR).mp hlim.symm g1 hg1R hg1pos
    have hlt := hball n hn (le_refl_r (nat_isReal hn))
    rw [composeAlong_apply hf hs hn] at hlt
    exact not_lt_of_le_r hg1R (COMPLEX1.cabs_isReal _) (hseqP n hn).2 hlt
  · rintro ⟨hunb, g, hgR, heps⟩
    refine ⟨hunb, g, hgR, fun seq hs hdiv hrng => ?_⟩
    have hfs := composeAlong_isRealSequence hf hs hrng
    have hconv : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (FUNCT_2.composeAlong f seq) m -ᶜ g) <ᵉ p := by
      intro p hpR hppos
      obtain ⟨r, hrR, hbd⟩ := heps p hpR hppos
      obtain ⟨n, hn, hlt⟩ := hdiv r hrR
      refine ⟨n, hn, fun m hm hnm => ?_⟩
      rw [composeAlong_apply hf hs hm]
      exact hbd _ (seq_apply_isReal hs hm) (hlt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)
    have hc : COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) := (SEQ_2.def6 hfs).mpr ⟨g, hgR, hconv⟩
    exact ⟨hc, ((SEQ_2.def7 hfs hc hgR).mpr hconv).symm⟩

/-- LIMFUNC1:46: Characterization of divergent_in+infty_to+infty. -/
theorem th46 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    isDivergentInPosInftyToPosInfty f ↔
      (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) ∧
      ∀ g, XREAL_0.isReal g → ∃ r, XREAL_0.isReal r ∧
        ∀ r1, XREAL_0.isReal r1 → r <ᵉ r1 → r1 ∈ RELAT_1.dom f → g <ᵉ FUNCT_1.apply f r1 := by
  constructor
  · rintro ⟨hunb, hseq⟩
    refine ⟨hunb, fun g hgR => Classical.byContradiction fun hno => ?_⟩
    have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r <ᵉ r1 ∧
        (r1 ∈ RELAT_1.dom f ∧ FUNCT_1.apply f r1 ≤ᵉ g) := fun r hr =>
      Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
        Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
          le_of_not_lt_r (pf_apply_isReal hf hdom) hgR hlt⟩⟩
    obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divPosSeq hP
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
    obtain ⟨n, hn, hgt⟩ := hseq seq hs hdiv hrng g hgR
    have hlt := hgt n hn (le_refl_r (nat_isReal hn))
    rw [composeAlong_apply hf hs hn] at hlt
    exact not_lt_of_le_r (pf_apply_isReal hf (hseqP n hn).1) hgR (hseqP n hn).2 hlt
  · rintro ⟨hunb, hbd⟩
    refine ⟨hunb, fun seq hs hdiv hrng g hgR => ?_⟩
    obtain ⟨r, hrR, hfr⟩ := hbd g hgR
    obtain ⟨n, hn, hgt⟩ := hdiv r hrR
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    rw [composeAlong_apply hf hs hm]
    exact hfr _ (seq_apply_isReal hs hm) (hgt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)

/-- LIMFUNC1:47: Characterization of divergent_in+infty_to-infty. -/
theorem th47 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    isDivergentInPosInftyToNegInfty f ↔
      (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) ∧
      ∀ g, XREAL_0.isReal g → ∃ r, XREAL_0.isReal r ∧
        ∀ r1, XREAL_0.isReal r1 → r <ᵉ r1 → r1 ∈ RELAT_1.dom f → FUNCT_1.apply f r1 <ᵉ g := by
  constructor
  · rintro ⟨hunb, hseq⟩
    refine ⟨hunb, fun g hgR => Classical.byContradiction fun hno => ?_⟩
    have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r <ᵉ r1 ∧
        (r1 ∈ RELAT_1.dom f ∧ g ≤ᵉ FUNCT_1.apply f r1) := fun r hr =>
      Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
        Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
          le_of_not_lt_r hgR (pf_apply_isReal hf hdom) hlt⟩⟩
    obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divPosSeq hP
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
    obtain ⟨n, hn, hlt⟩ := hseq seq hs hdiv hrng g hgR
    have h := hlt n hn (le_refl_r (nat_isReal hn))
    rw [composeAlong_apply hf hs hn] at h
    exact not_lt_of_le_r hgR (pf_apply_isReal hf (hseqP n hn).1) (hseqP n hn).2 h
  · rintro ⟨hunb, hbd⟩
    refine ⟨hunb, fun seq hs hdiv hrng g hgR => ?_⟩
    obtain ⟨r, hrR, hfr⟩ := hbd g hgR
    obtain ⟨n, hn, hgt⟩ := hdiv r hrR
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    rw [composeAlong_apply hf hs hm]
    exact hfr _ (seq_apply_isReal hs hm) (hgt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)

/-- LIMFUNC1:48: Characterization of divergent_in-infty_to+infty. -/
theorem th48 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    isDivergentInNegInftyToPosInfty f ↔
      (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) ∧
      ∀ g, XREAL_0.isReal g → ∃ r, XREAL_0.isReal r ∧
        ∀ r1, XREAL_0.isReal r1 → r1 <ᵉ r → r1 ∈ RELAT_1.dom f → g <ᵉ FUNCT_1.apply f r1 := by
  constructor
  · rintro ⟨hunb, hseq⟩
    refine ⟨hunb, fun g hgR => Classical.byContradiction fun hno => ?_⟩
    have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r1 <ᵉ r ∧
        (r1 ∈ RELAT_1.dom f ∧ FUNCT_1.apply f r1 ≤ᵉ g) := fun r hr =>
      Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
        Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
          le_of_not_lt_r (pf_apply_isReal hf hdom) hgR hlt⟩⟩
    obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divNegSeq hP
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
    obtain ⟨n, hn, hgt⟩ := hseq seq hs hdiv hrng g hgR
    have hlt := hgt n hn (le_refl_r (nat_isReal hn))
    rw [composeAlong_apply hf hs hn] at hlt
    exact not_lt_of_le_r (pf_apply_isReal hf (hseqP n hn).1) hgR (hseqP n hn).2 hlt
  · rintro ⟨hunb, hbd⟩
    refine ⟨hunb, fun seq hs hdiv hrng g hgR => ?_⟩
    obtain ⟨r, hrR, hfr⟩ := hbd g hgR
    obtain ⟨n, hn, hlt⟩ := hdiv r hrR
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    rw [composeAlong_apply hf hs hm]
    exact hfr _ (seq_apply_isReal hs hm) (hlt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)

/-- LIMFUNC1:49: Characterization of divergent_in-infty_to-infty. -/
theorem th49 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    isDivergentInNegInftyToNegInfty f ↔
      (∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) ∧
      ∀ g, XREAL_0.isReal g → ∃ r, XREAL_0.isReal r ∧
        ∀ r1, XREAL_0.isReal r1 → r1 <ᵉ r → r1 ∈ RELAT_1.dom f → FUNCT_1.apply f r1 <ᵉ g := by
  constructor
  · rintro ⟨hunb, hseq⟩
    refine ⟨hunb, fun g hgR => Classical.byContradiction fun hno => ?_⟩
    have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r1 <ᵉ r ∧
        (r1 ∈ RELAT_1.dom f ∧ g ≤ᵉ FUNCT_1.apply f r1) := fun r hr =>
      Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
        Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
          le_of_not_lt_r hgR (pf_apply_isReal hf hdom) hlt⟩⟩
    obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divNegSeq hP
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
    obtain ⟨n, hn, hlt⟩ := hseq seq hs hdiv hrng g hgR
    have h := hlt n hn (le_refl_r (nat_isReal hn))
    rw [composeAlong_apply hf hs hn] at h
    exact not_lt_of_le_r hgR (pf_apply_isReal hf (hseqP n hn).1) (hseqP n hn).2 h
  · rintro ⟨hunb, hbd⟩
    refine ⟨hunb, fun seq hs hdiv hrng g hgR => ?_⟩
    obtain ⟨r, hrR, hfr⟩ := hbd g hgR
    obtain ⟨n, hn, hlt⟩ := hdiv r hrR
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    rw [composeAlong_apply hf hs hm]
    exact hfr _ (seq_apply_isReal hs hm) (hlt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)

-- ============================================================================
-- Theorems Th50–Th77: Divergence laws, monotonicity, and comparison at ±infty
-- ============================================================================

/-- LIMFUNC1:50: Sum and product of functions divergent_in+infty_to+infty. -/
theorem th50 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInPosInftyToPosInfty f1) (h2 : isDivergentInPosInftyToPosInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2) :
    isDivergentInPosInftyToPosInfty (VALUED_1.fadd f1 f2) ∧
    isDivergentInPosInftyToPosInfty (VALUED_1.fmul f1 f2) := by
  constructor
  · refine ⟨by rw [VALUED_1.def1_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def1_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).1]
    exact th8 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)
  · refine ⟨by rw [VALUED_1.def4_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def4_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.2]
    exact th10 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)

/-- LIMFUNC1:51: Sum and product of functions divergent_in+infty_to-infty. -/
theorem th51 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInPosInftyToNegInfty f1) (h2 : isDivergentInPosInftyToNegInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2) :
    isDivergentInPosInftyToNegInfty (VALUED_1.fadd f1 f2) ∧
    isDivergentInPosInftyToPosInfty (VALUED_1.fmul f1 f2) := by
  constructor
  · refine ⟨by rw [VALUED_1.def1_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def1_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).1]
    exact th11 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)
  · refine ⟨by rw [VALUED_1.def4_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def4_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.2]
    exact th24 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)

/-- LIMFUNC1:52: Sum and product of functions divergent_in-infty_to+infty. -/
theorem th52 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInNegInftyToPosInfty f1) (h2 : isDivergentInNegInftyToPosInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2) :
    isDivergentInNegInftyToPosInfty (VALUED_1.fadd f1 f2) ∧
    isDivergentInNegInftyToPosInfty (VALUED_1.fmul f1 f2) := by
  constructor
  · refine ⟨by rw [VALUED_1.def1_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def1_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).1]
    exact th8 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)
  · refine ⟨by rw [VALUED_1.def4_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def4_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.2]
    exact th10 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)

/-- LIMFUNC1:53: Sum and product of functions divergent_in-infty_to-infty. -/
theorem th53 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInNegInftyToNegInfty f1) (h2 : isDivergentInNegInftyToNegInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2) :
    isDivergentInNegInftyToNegInfty (VALUED_1.fadd f1 f2) ∧
    isDivergentInNegInftyToPosInfty (VALUED_1.fmul f1 f2) := by
  constructor
  · refine ⟨by rw [VALUED_1.def1_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def1_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).1]
    exact th11 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)
  · refine ⟨by rw [VALUED_1.def4_dom]; exact hdom, fun seq hs hdiv hrng => ?_⟩
    rw [VALUED_1.def4_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.2]
    exact th24 (composeAlong_isRealSequence hf1 hs hr1) (composeAlong_isRealSequence hf2 hs hr2)
      (h1.2 seq hs hdiv hr1) (h2.2 seq hs hdiv hr2)

private theorem pf_fadd {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL) :
    PARTFUN1.isPartFunc (VALUED_1.fadd f1 f2) NUMBERS.REAL NUMBERS.REAL := by
  have hfn := VALUED_1.fadd_isFunction f1 f2
  refine ⟨hfn, fun z hz => ?_⟩
  obtain ⟨x, y, rfl⟩ := hfn.1 z hz
  have hx : x ∈ RELAT_1.dom (VALUED_1.fadd f1 f2) := (RELAT_1.dom_iff _ _).mpr ⟨y, hz⟩
  have hy : y = FUNCT_1.apply (VALUED_1.fadd f1 f2) x := ((FUNCT_1.th1 hfn.2).mp hz).2
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ hx)
  rw [hy, VALUED_1.def1_apply hx]
  exact (ZFMISC_1.th87).mpr ⟨pf_dom_sub hf1 x hx12.1,
    XREAL_0.add_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2)⟩

private theorem pf_fmul {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL) :
    PARTFUN1.isPartFunc (VALUED_1.fmul f1 f2) NUMBERS.REAL NUMBERS.REAL := by
  have hfn := VALUED_1.fmul_isFunction f1 f2
  refine ⟨hfn, fun z hz => ?_⟩
  obtain ⟨x, y, rfl⟩ := hfn.1 z hz
  have hx : x ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) := (RELAT_1.dom_iff _ _).mpr ⟨y, hz⟩
  have hy : y = FUNCT_1.apply (VALUED_1.fmul f1 f2) x := ((FUNCT_1.th1 hfn.2).mp hz).2
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hx)
  rw [hy, VALUED_1.def4_apply hx]
  exact (ZFMISC_1.th87).mpr ⟨pf_dom_sub hf1 x hx12.1,
    XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2)⟩

/-- LIMFUNC1:54: Sum of divergent_in+infty_to+infty and function bounded below on a right halfline. -/
theorem th54 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInPosInftyToPosInfty f1)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (VALUED_1.fadd f1 f2))
    (hbb : ∃ r, XREAL_0.isReal r ∧ SEQ_2.isBoundedBelow (RELAT_1.restrict f2 (right_open_halfline r))) :
    isDivergentInPosInftyToPosInfty (VALUED_1.fadd f1 f2) := by
  obtain ⟨r0, hr0R, b, hbR, hbd⟩ := hbb
  rw [th46 (pf_fadd hf1 hf2)]
  refine ⟨hdom, fun g hgR => ?_⟩
  obtain ⟨r1, hr1R, h1gt⟩ := ((th46 hf1).mp h1).2 (g -ᶜ b) (XREAL_0.sub_isReal hgR hbR)
  obtain ⟨R, hRR, hr0R', hr1R'⟩ := max_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ hxd)
  have h1lt := h1gt x hxR (lt_of_le_of_lt_r hr1R hRR hxR hr1R' hRx) hx12.1
  have hxin : x ∈ RELAT_1.dom (RELAT_1.restrict f2 (right_open_halfline r0)) := by
    rw [RELAT_1.th61, XBOOLE_0.def4]
    exact ⟨hx12.2, (mem_right_open_halfline hr0R).mpr ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR hr0R' hRx⟩⟩
  have h2lt := hbd x hxin
  rw [FUNCT_1.th47 hf2.1.2 hxin] at h2lt
  have hsum := XREAL_1.th8 (XREAL_0.sub_isReal hgR hbR) (pf_apply_isReal hf1 hx12.1)
    hbR (pf_apply_isReal hf2 hx12.2) h1lt h2lt.1
  rw [← XCMPLX_1.th27 (rc hgR) (rc hbR)] at hsum
  rwa [VALUED_1.def1_apply hxd]

/-- LIMFUNC1:55: Product of divergent_in+infty_to+infty and function bounded below by r > 0
    on a right halfline. -/
theorem th55 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInPosInftyToPosInfty f1)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (VALUED_1.fmul f1 f2))
    (hbd : ∃ r r1, XREAL_0.isReal r ∧ XREAL_0.isReal r1 ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ g, g ∈ RELAT_1.dom f2 ∩ right_open_halfline r1 → r ≤ᵉ FUNCT_1.apply f2 g) :
    isDivergentInPosInftyToPosInfty (VALUED_1.fmul f1 f2) := by
  obtain ⟨c, r0, hcR, hr0R, hcpos, hge⟩ := hbd
  rw [th46 (pf_fmul hf1 hf2)]
  refine ⟨hdom, fun g hgR => ?_⟩
  obtain ⟨M, hMR, hgM, h0M⟩ := max_real hgR zero_isReal
  obtain ⟨r1, hr1R, h1gt⟩ := ((th46 hf1).mp h1).2 (M /ᶜ c) (XREAL_0.div_isReal hMR hcR)
  obtain ⟨R, hRR, hr0R', hr1R'⟩ := max_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hxd)
  have h1lt := h1gt x hxR (lt_of_le_of_lt_r hr1R hRR hxR hr1R' hRx) hx12.1
  have hMc_nonneg : (∅ : TarskiSet.{u}) ≤ᵉ M /ᶜ c := by
    by_cases hM0 : M = ∅
    · rw [hM0, zero_div_c (rc hcR)]; exact le_refl_r zero_isReal
    · exact (div_pos_r hMR hcR ⟨h0M, fun h => hM0 h.symm⟩ hcpos).1
  have hf1pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply f1 x :=
    lt_of_le_of_lt_r zero_isReal (XREAL_0.div_isReal hMR hcR) (pf_apply_isReal hf1 hx12.1) hMc_nonneg h1lt
  have hxin : x ∈ RELAT_1.dom f2 ∩ right_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hx12.2, (mem_right_open_halfline hr0R).mpr ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR hr0R' hRx⟩⟩
  have hmul1 := XREAL_1.th68 (XREAL_0.div_isReal hMR hcR) (pf_apply_isReal hf1 hx12.1) hcR hcpos h1lt
  rw [XCMPLX_1.th87 (rc hMR) (rc hcR) hcpos.2.symm] at hmul1
  have hmul2 := mul_le_mul_left_r (pf_apply_isReal hf1 hx12.1) hcR (pf_apply_isReal hf2 hx12.2) hf1pos.1 (hge x hxin)
  rw [VALUED_1.def4_apply hxd]
  exact lt_of_le_of_lt_r hgR hMR (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2)) hgM
    (lt_of_lt_of_le_r hMR (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) hcR)
      (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2)) hmul1 hmul2)

/-- LIMFUNC1:56: Sum of divergent_in-infty_to+infty and function bounded below on a left halfline. -/
theorem th56 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInNegInftyToPosInfty f1)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (VALUED_1.fadd f1 f2))
    (hbb : ∃ r, XREAL_0.isReal r ∧ SEQ_2.isBoundedBelow (RELAT_1.restrict f2 (left_open_halfline r))) :
    isDivergentInNegInftyToPosInfty (VALUED_1.fadd f1 f2) := by
  obtain ⟨r0, hr0R, b, hbR, hbd⟩ := hbb
  rw [th48 (pf_fadd hf1 hf2)]
  refine ⟨hdom, fun g hgR => ?_⟩
  obtain ⟨r1, hr1R, h1gt⟩ := ((th48 hf1).mp h1).2 (g -ᶜ b) (XREAL_0.sub_isReal hgR hbR)
  obtain ⟨R, hRR, hRr0, hRr1⟩ := min_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ hxd)
  have h1lt := h1gt x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' hRr1) hx12.1
  have hxin : x ∈ RELAT_1.dom (RELAT_1.restrict f2 (left_open_halfline r0)) := by
    rw [RELAT_1.th61, XBOOLE_0.def4]
    exact ⟨hx12.2, (mem_left_open_halfline hr0R).mpr ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' hRr0⟩⟩
  have h2lt := hbd x hxin
  rw [FUNCT_1.th47 hf2.1.2 hxin] at h2lt
  have hsum := XREAL_1.th8 (XREAL_0.sub_isReal hgR hbR) (pf_apply_isReal hf1 hx12.1)
    hbR (pf_apply_isReal hf2 hx12.2) h1lt h2lt.1
  rw [← XCMPLX_1.th27 (rc hgR) (rc hbR)] at hsum
  rwa [VALUED_1.def1_apply hxd]

/-- LIMFUNC1:57: Product of divergent_in-infty_to+infty and function bounded below by r > 0
    on a left halfline. -/
theorem th57 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (h1 : isDivergentInNegInftyToPosInfty f1)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (VALUED_1.fmul f1 f2))
    (hbd : ∃ r r1, XREAL_0.isReal r ∧ XREAL_0.isReal r1 ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ g, g ∈ RELAT_1.dom f2 ∩ left_open_halfline r1 → r ≤ᵉ FUNCT_1.apply f2 g) :
    isDivergentInNegInftyToPosInfty (VALUED_1.fmul f1 f2) := by
  obtain ⟨c, r0, hcR, hr0R, hcpos, hge⟩ := hbd
  rw [th48 (pf_fmul hf1 hf2)]
  refine ⟨hdom, fun g hgR => ?_⟩
  obtain ⟨M, hMR, hgM, h0M⟩ := max_real hgR zero_isReal
  obtain ⟨r1, hr1R, h1gt⟩ := ((th48 hf1).mp h1).2 (M /ᶜ c) (XREAL_0.div_isReal hMR hcR)
  obtain ⟨R, hRR, hRr0, hRr1⟩ := min_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hxd)
  have h1lt := h1gt x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' hRr1) hx12.1
  have hMc_nonneg : (∅ : TarskiSet.{u}) ≤ᵉ M /ᶜ c := by
    by_cases hM0 : M = ∅
    · rw [hM0, zero_div_c (rc hcR)]; exact le_refl_r zero_isReal
    · exact (div_pos_r hMR hcR ⟨h0M, fun h => hM0 h.symm⟩ hcpos).1
  have hf1pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply f1 x :=
    lt_of_le_of_lt_r zero_isReal (XREAL_0.div_isReal hMR hcR) (pf_apply_isReal hf1 hx12.1) hMc_nonneg h1lt
  have hxin : x ∈ RELAT_1.dom f2 ∩ left_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hx12.2, (mem_left_open_halfline hr0R).mpr ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' hRr0⟩⟩
  have hmul1 := XREAL_1.th68 (XREAL_0.div_isReal hMR hcR) (pf_apply_isReal hf1 hx12.1) hcR hcpos h1lt
  rw [XCMPLX_1.th87 (rc hMR) (rc hcR) hcpos.2.symm] at hmul1
  have hmul2 := mul_le_mul_left_r (pf_apply_isReal hf1 hx12.1) hcR (pf_apply_isReal hf2 hx12.2) hf1pos.1 (hge x hxin)
  rw [VALUED_1.def4_apply hxd]
  exact lt_of_le_of_lt_r hgR hMR (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2)) hgM
    (lt_of_lt_of_le_r hMR (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) hcR)
      (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2)) hmul1 hmul2)

/-- LIMFUNC1:58: Scalar multiple of a function divergent at +infty. -/
theorem th58 {f r : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) (hr : XREAL_0.isReal r) :
    (isDivergentInPosInftyToPosInfty f → (∅ : TarskiSet.{u}) <ᵉ r →
      isDivergentInPosInftyToPosInfty (VALUED_1.smul r f)) ∧
    (isDivergentInPosInftyToPosInfty f → r <ᵉ (∅ : TarskiSet.{u}) →
      isDivergentInPosInftyToNegInfty (VALUED_1.smul r f)) ∧
    (isDivergentInPosInftyToNegInfty f → (∅ : TarskiSet.{u}) <ᵉ r →
      isDivergentInPosInftyToNegInfty (VALUED_1.smul r f)) ∧
    (isDivergentInPosInftyToNegInfty f → r <ᵉ (∅ : TarskiSet.{u}) →
      isDivergentInPosInftyToPosInfty (VALUED_1.smul r f)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hdiv hrpos
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th13 (composeAlong_isRealSequence hf hs hrng) hr).1 (hdiv.2 seq hs hds hrng) hrpos
  · intro hdiv hrneg
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th13 (composeAlong_isRealSequence hf hs hrng) hr).2.1 (hdiv.2 seq hs hds hrng) hrneg
  · intro hdiv hrpos
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th14 (composeAlong_isRealSequence hf hs hrng) hr).1 (hdiv.2 seq hs hds hrng) hrpos
  · intro hdiv hrneg
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th14 (composeAlong_isRealSequence hf hs hrng) hr).2.1 (hdiv.2 seq hs hds hrng) hrneg

/-- LIMFUNC1:59: Scalar multiple of a function divergent at -infty. -/
theorem th59 {f r : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) (hr : XREAL_0.isReal r) :
    (isDivergentInNegInftyToPosInfty f → (∅ : TarskiSet.{u}) <ᵉ r →
      isDivergentInNegInftyToPosInfty (VALUED_1.smul r f)) ∧
    (isDivergentInNegInftyToPosInfty f → r <ᵉ (∅ : TarskiSet.{u}) →
      isDivergentInNegInftyToNegInfty (VALUED_1.smul r f)) ∧
    (isDivergentInNegInftyToNegInfty f → (∅ : TarskiSet.{u}) <ᵉ r →
      isDivergentInNegInftyToNegInfty (VALUED_1.smul r f)) ∧
    (isDivergentInNegInftyToNegInfty f → r <ᵉ (∅ : TarskiSet.{u}) →
      isDivergentInNegInftyToPosInfty (VALUED_1.smul r f)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hdiv hrpos
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th13 (composeAlong_isRealSequence hf hs hrng) hr).1 (hdiv.2 seq hs hds hrng) hrpos
  · intro hdiv hrneg
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th13 (composeAlong_isRealSequence hf hs hrng) hr).2.1 (hdiv.2 seq hs hds hrng) hrneg
  · intro hdiv hrpos
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th14 (composeAlong_isRealSequence hf hs hrng) hr).1 (hdiv.2 seq hs hds hrng) hrpos
  · intro hdiv hrneg
    refine ⟨by rw [VALUED_1.def5_dom]; exact hdiv.1, fun seq hs hds hrng => ?_⟩
    rw [VALUED_1.def5_dom] at hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact (th14 (composeAlong_isRealSequence hf hs hrng) hr).2.1 (hdiv.2 seq hs hds hrng) hrneg

/-- LIMFUNC1:60: Absolute value of a function divergent at +infty is divergent_in+infty_to+infty. -/
theorem th60 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hdiv : isDivergentInPosInftyToPosInfty f ∨ isDivergentInPosInftyToNegInfty f) :
    isDivergentInPosInftyToPosInfty (VALUED_1.fabs f) := by
  refine ⟨by rw [VALUED_1.def11_dom]; rcases hdiv with h | h <;> exact h.1, fun seq hs hds hrng => ?_⟩
  rw [VALUED_1.def11_dom] at hrng
  rw [← (RFUNCT_2.th10 REAL_nonempty hf hs hrng).1]
  refine th25 (composeAlong_isRealSequence hf hs hrng) ?_
  rcases hdiv with h | h
  · exact Or.inl (h.2 seq hs hds hrng)
  · exact Or.inr (h.2 seq hs hds hrng)

/-- LIMFUNC1:61: Absolute value of a function divergent at -infty is divergent_in-infty_to+infty. -/
theorem th61 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hdiv : isDivergentInNegInftyToPosInfty f ∨ isDivergentInNegInftyToNegInfty f) :
    isDivergentInNegInftyToPosInfty (VALUED_1.fabs f) := by
  refine ⟨by rw [VALUED_1.def11_dom]; rcases hdiv with h | h <;> exact h.1, fun seq hs hds hrng => ?_⟩
  rw [VALUED_1.def11_dom] at hrng
  rw [← (RFUNCT_2.th10 REAL_nonempty hf hs hrng).1]
  refine th25 (composeAlong_isRealSequence hf hs hrng) ?_
  rcases hdiv with h | h
  · exact Or.inl (h.2 seq hs hds hrng)
  · exact Or.inr (h.2 seq hs hds hrng)

/-- LIMFUNC1:62 (Th62): Non-decreasing and unbounded above on a right halfline implies
    divergent_in+infty_to+infty. -/
theorem th62 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isNonDecreasing (RELAT_1.restrict f (right_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedAbove (RELAT_1.restrict f (right_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) :
    isDivergentInPosInftyToPosInfty f := by
  obtain ⟨r0, hr0R, hnd, hnba⟩ := hmono
  rw [th46 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  have hex : ∃ x, x ∈ RELAT_1.dom (RELAT_1.restrict f (right_open_halfline r0)) ∧
      g +ᶜ FUNCT_3.one ≤ᵉ FUNCT_1.apply (RELAT_1.restrict f (right_open_halfline r0)) x :=
    Classical.byContradiction fun hno => hnba ⟨g +ᶜ FUNCT_3.one, XREAL_0.add_isReal hgR one_isReal,
      fun y hy => Classical.byContradiction fun hlt => hno ⟨y, hy,
        le_of_not_lt_r (XREAL_0.add_isReal hgR one_isReal)
          (by rw [FUNCT_1.th47 hf.1.2 hy]; exact pf_apply_isReal hf ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)).1) hlt⟩⟩
  obtain ⟨x, hxdom, hgx⟩ := hex
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hxdom)
  have hxR := ((mem_right_open_halfline hr0R).mp hx12.2).1
  have hr0x := ((mem_right_open_halfline hr0R).mp hx12.2).2
  refine ⟨x, hxR, fun r1 hr1R hxr1 hr1dom => ?_⟩
  have hr1in : r1 ∈ RELAT_1.dom (RELAT_1.restrict f (right_open_halfline r0)) := by
    rw [RELAT_1.th61, XBOOLE_0.def4]
    exact ⟨hr1dom, (mem_right_open_halfline hr0R).mpr ⟨hr1R, lt_trans_r hr0R hxR hr1R hr0x hxr1⟩⟩
  have hle := hnd x r1 (re hxR) (re hr1R) hxdom hr1in hxr1.1
  rw [FUNCT_1.th47 hf.1.2 hxdom, FUNCT_1.th47 hf.1.2 hr1in] at hle
  rw [FUNCT_1.th47 hf.1.2 hxdom] at hgx
  have hglt : g <ᵉ g +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal hgR zero_lt_one
  exact lt_of_lt_of_le_r hgR (XREAL_0.add_isReal hgR one_isReal) (pf_apply_isReal hf hr1dom) hglt
    (le_trans_r (XREAL_0.add_isReal hgR one_isReal) (pf_apply_isReal hf hx12.1) (pf_apply_isReal hf hr1dom) hgx hle)

/-- LIMFUNC1:63: Increasing and unbounded above on a right halfline implies divergent_in+infty_to+infty. -/
theorem th63 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isIncreasing (RELAT_1.restrict f (right_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedAbove (RELAT_1.restrict f (right_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) :
    isDivergentInPosInftyToPosInfty f := by
  obtain ⟨r, hrR, hinc, hnba⟩ := hmono
  have hfn : FUNCT_1.isFunction (RELAT_1.restrict f (right_open_halfline r)) := FUNCT_1.restrict_isFunction hf.1
  have her : VALUED_0.isExtRealValued (RELAT_1.restrict f (right_open_halfline r)) :=
    fun y hy => re (pf_rng_sub hf y (RELAT_1.th70 y hy))
  exact th62 hf ⟨r, hrR, VALUED_0.increasing_isNonDecreasing hfn her hinc, hnba⟩ hunb

/-- LIMFUNC1:64 (Th64): Non-increasing and unbounded below on a right halfline implies
    divergent_in+infty_to-infty. -/
theorem th64 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isNonIncreasing (RELAT_1.restrict f (right_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedBelow (RELAT_1.restrict f (right_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) :
    isDivergentInPosInftyToNegInfty f := by
  obtain ⟨r0, hr0R, hni, hnbb⟩ := hmono
  rw [th47 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  have hex : ∃ x, x ∈ RELAT_1.dom (RELAT_1.restrict f (right_open_halfline r0)) ∧
      FUNCT_1.apply (RELAT_1.restrict f (right_open_halfline r0)) x ≤ᵉ g -ᶜ FUNCT_3.one :=
    Classical.byContradiction fun hno => hnbb ⟨g -ᶜ FUNCT_3.one, XREAL_0.sub_isReal hgR one_isReal,
      fun y hy => Classical.byContradiction fun hlt => hno ⟨y, hy,
        le_of_not_lt_r
          (by rw [FUNCT_1.th47 hf.1.2 hy]; exact pf_apply_isReal hf ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)).1)
          (XREAL_0.sub_isReal hgR one_isReal) hlt⟩⟩
  obtain ⟨x, hxdom, hxg⟩ := hex
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hxdom)
  have hxR := ((mem_right_open_halfline hr0R).mp hx12.2).1
  have hr0x := ((mem_right_open_halfline hr0R).mp hx12.2).2
  refine ⟨x, hxR, fun r1 hr1R hxr1 hr1dom => ?_⟩
  have hr1in : r1 ∈ RELAT_1.dom (RELAT_1.restrict f (right_open_halfline r0)) := by
    rw [RELAT_1.th61, XBOOLE_0.def4]
    exact ⟨hr1dom, (mem_right_open_halfline hr0R).mpr ⟨hr1R, lt_trans_r hr0R hxR hr1R hr0x hxr1⟩⟩
  have hle := hni x r1 (re hxR) (re hr1R) hxdom hr1in hxr1.1
  rw [FUNCT_1.th47 hf.1.2 hxdom, FUNCT_1.th47 hf.1.2 hr1in] at hle
  rw [FUNCT_1.th47 hf.1.2 hxdom] at hxg
  have hglt : g -ᶜ FUNCT_3.one <ᵉ g := XREAL_1.th44 one_isReal hgR zero_lt_one
  exact lt_of_le_of_lt_r (pf_apply_isReal hf hr1dom) (XREAL_0.sub_isReal hgR one_isReal) hgR
    (le_trans_r (pf_apply_isReal hf hr1dom) (pf_apply_isReal hf hx12.1) (XREAL_0.sub_isReal hgR one_isReal) hle hxg) hglt

/-- LIMFUNC1:65: Decreasing and unbounded below on a right halfline implies divergent_in+infty_to-infty. -/
theorem th65 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isDecreasing (RELAT_1.restrict f (right_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedBelow (RELAT_1.restrict f (right_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f) :
    isDivergentInPosInftyToNegInfty f := by
  obtain ⟨r, hrR, hdec, hnbb⟩ := hmono
  have hfn : FUNCT_1.isFunction (RELAT_1.restrict f (right_open_halfline r)) := FUNCT_1.restrict_isFunction hf.1
  have her : VALUED_0.isExtRealValued (RELAT_1.restrict f (right_open_halfline r)) :=
    fun y hy => re (pf_rng_sub hf y (RELAT_1.th70 y hy))
  exact th64 hf ⟨r, hrR, VALUED_0.decreasing_isNonIncreasing hfn her hdec, hnbb⟩ hunb

/-- LIMFUNC1:66 (Th66): Non-increasing and unbounded above on a left halfline implies
    divergent_in-infty_to+infty. -/
theorem th66 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isNonIncreasing (RELAT_1.restrict f (left_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedAbove (RELAT_1.restrict f (left_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) :
    isDivergentInNegInftyToPosInfty f := by
  obtain ⟨r0, hr0R, hni, hnba⟩ := hmono
  rw [th48 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  have hex : ∃ x, x ∈ RELAT_1.dom (RELAT_1.restrict f (left_open_halfline r0)) ∧
      g +ᶜ FUNCT_3.one ≤ᵉ FUNCT_1.apply (RELAT_1.restrict f (left_open_halfline r0)) x :=
    Classical.byContradiction fun hno => hnba ⟨g +ᶜ FUNCT_3.one, XREAL_0.add_isReal hgR one_isReal,
      fun y hy => Classical.byContradiction fun hlt => hno ⟨y, hy,
        le_of_not_lt_r (XREAL_0.add_isReal hgR one_isReal)
          (by rw [FUNCT_1.th47 hf.1.2 hy]; exact pf_apply_isReal hf ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)).1) hlt⟩⟩
  obtain ⟨x, hxdom, hgx⟩ := hex
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hxdom)
  have hxR := ((mem_left_open_halfline hr0R).mp hx12.2).1
  have hxr0 := ((mem_left_open_halfline hr0R).mp hx12.2).2
  refine ⟨x, hxR, fun r1 hr1R hr1x hr1dom => ?_⟩
  have hr1in : r1 ∈ RELAT_1.dom (RELAT_1.restrict f (left_open_halfline r0)) := by
    rw [RELAT_1.th61, XBOOLE_0.def4]
    exact ⟨hr1dom, (mem_left_open_halfline hr0R).mpr ⟨hr1R, lt_trans_r hr1R hxR hr0R hr1x hxr0⟩⟩
  have hle := hni r1 x (re hr1R) (re hxR) hr1in hxdom hr1x.1
  rw [FUNCT_1.th47 hf.1.2 hxdom, FUNCT_1.th47 hf.1.2 hr1in] at hle
  rw [FUNCT_1.th47 hf.1.2 hxdom] at hgx
  have hglt : g <ᵉ g +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal hgR zero_lt_one
  exact lt_of_lt_of_le_r hgR (XREAL_0.add_isReal hgR one_isReal) (pf_apply_isReal hf hr1dom) hglt
    (le_trans_r (XREAL_0.add_isReal hgR one_isReal) (pf_apply_isReal hf hx12.1) (pf_apply_isReal hf hr1dom) hgx hle)

/-- LIMFUNC1:67: Decreasing and unbounded above on a left halfline implies divergent_in-infty_to+infty. -/
theorem th67 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isDecreasing (RELAT_1.restrict f (left_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedAbove (RELAT_1.restrict f (left_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) :
    isDivergentInNegInftyToPosInfty f := by
  obtain ⟨r, hrR, hdec, hnba⟩ := hmono
  have hfn : FUNCT_1.isFunction (RELAT_1.restrict f (left_open_halfline r)) := FUNCT_1.restrict_isFunction hf.1
  have her : VALUED_0.isExtRealValued (RELAT_1.restrict f (left_open_halfline r)) :=
    fun y hy => re (pf_rng_sub hf y (RELAT_1.th70 y hy))
  exact th66 hf ⟨r, hrR, VALUED_0.decreasing_isNonIncreasing hfn her hdec, hnba⟩ hunb

/-- LIMFUNC1:68 (Th68): Non-decreasing and unbounded below on a left halfline implies
    divergent_in-infty_to-infty. -/
theorem th68 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isNonDecreasing (RELAT_1.restrict f (left_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedBelow (RELAT_1.restrict f (left_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) :
    isDivergentInNegInftyToNegInfty f := by
  obtain ⟨r0, hr0R, hnd, hnbb⟩ := hmono
  rw [th49 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  have hex : ∃ x, x ∈ RELAT_1.dom (RELAT_1.restrict f (left_open_halfline r0)) ∧
      FUNCT_1.apply (RELAT_1.restrict f (left_open_halfline r0)) x ≤ᵉ g -ᶜ FUNCT_3.one :=
    Classical.byContradiction fun hno => hnbb ⟨g -ᶜ FUNCT_3.one, XREAL_0.sub_isReal hgR one_isReal,
      fun y hy => Classical.byContradiction fun hlt => hno ⟨y, hy,
        le_of_not_lt_r
          (by rw [FUNCT_1.th47 hf.1.2 hy]; exact pf_apply_isReal hf ((XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hy)).1)
          (XREAL_0.sub_isReal hgR one_isReal) hlt⟩⟩
  obtain ⟨x, hxdom, hxg⟩ := hex
  have hx12 := (XBOOLE_0.def4 _ _ _).mp (RELAT_1.th61 ▸ hxdom)
  have hxR := ((mem_left_open_halfline hr0R).mp hx12.2).1
  have hxr0 := ((mem_left_open_halfline hr0R).mp hx12.2).2
  refine ⟨x, hxR, fun r1 hr1R hr1x hr1dom => ?_⟩
  have hr1in : r1 ∈ RELAT_1.dom (RELAT_1.restrict f (left_open_halfline r0)) := by
    rw [RELAT_1.th61, XBOOLE_0.def4]
    exact ⟨hr1dom, (mem_left_open_halfline hr0R).mpr ⟨hr1R, lt_trans_r hr1R hxR hr0R hr1x hxr0⟩⟩
  have hle := hnd r1 x (re hr1R) (re hxR) hr1in hxdom hr1x.1
  rw [FUNCT_1.th47 hf.1.2 hxdom, FUNCT_1.th47 hf.1.2 hr1in] at hle
  rw [FUNCT_1.th47 hf.1.2 hxdom] at hxg
  have hglt : g -ᶜ FUNCT_3.one <ᵉ g := XREAL_1.th44 one_isReal hgR zero_lt_one
  exact lt_of_le_of_lt_r (pf_apply_isReal hf hr1dom) (XREAL_0.sub_isReal hgR one_isReal) hgR
    (le_trans_r (pf_apply_isReal hf hr1dom) (pf_apply_isReal hf hx12.1) (XREAL_0.sub_isReal hgR one_isReal) hle hxg) hglt

/-- LIMFUNC1:69: Increasing and unbounded below on a left halfline implies divergent_in-infty_to-infty. -/
theorem th69 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hmono : ∃ r, XREAL_0.isReal r ∧
      VALUED_0.isIncreasing (RELAT_1.restrict f (left_open_halfline r)) ∧
      ¬ SEQ_2.isBoundedBelow (RELAT_1.restrict f (left_open_halfline r)))
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f) :
    isDivergentInNegInftyToNegInfty f := by
  obtain ⟨r, hrR, hinc, hnbb⟩ := hmono
  have hfn : FUNCT_1.isFunction (RELAT_1.restrict f (left_open_halfline r)) := FUNCT_1.restrict_isFunction hf.1
  have her : VALUED_0.isExtRealValued (RELAT_1.restrict f (left_open_halfline r)) :=
    fun y hy => re (pf_rng_sub hf y (RELAT_1.th70 y hy))
  exact th68 hf ⟨r, hrR, VALUED_0.increasing_isNonDecreasing hfn her hinc, hnbb⟩ hunb

/-- LIMFUNC1:70 (Th70): Comparison test for divergent_in+infty_to+infty. -/
theorem th70 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInPosInftyToPosInfty f1)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f)
    (hcmp : ∃ r, XREAL_0.isReal r ∧
      RELAT_1.dom f ∩ right_open_halfline r ⊆ RELAT_1.dom f1 ∩ right_open_halfline r ∧
      ∀ g, g ∈ RELAT_1.dom f ∩ right_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g) :
    isDivergentInPosInftyToPosInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  rw [th46 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  obtain ⟨r1, hr1R, h1gt⟩ := ((th46 hf1).mp hdiv1).2 g hgR
  obtain ⟨R, hRR, hr0R', hr1R'⟩ := max_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
  have hxin : x ∈ RELAT_1.dom f ∩ right_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxd, (mem_right_open_halfline hr0R).mpr ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR hr0R' hRx⟩⟩
  have hx1d : x ∈ RELAT_1.dom f1 := ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1
  exact lt_of_lt_of_le_r hgR (pf_apply_isReal hf1 hx1d) (pf_apply_isReal hf hxd)
    (h1gt x hxR (lt_of_le_of_lt_r hr1R hRR hxR hr1R' hRx) hx1d) (hle x hxin)

/-- LIMFUNC1:71 (Th71): Comparison test for divergent_in+infty_to-infty. -/
theorem th71 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInPosInftyToNegInfty f1)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f)
    (hcmp : ∃ r, XREAL_0.isReal r ∧
      RELAT_1.dom f ∩ right_open_halfline r ⊆ RELAT_1.dom f1 ∩ right_open_halfline r ∧
      ∀ g, g ∈ RELAT_1.dom f ∩ right_open_halfline r → FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f1 g) :
    isDivergentInPosInftyToNegInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  rw [th47 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  obtain ⟨r1, hr1R, h1lt⟩ := ((th47 hf1).mp hdiv1).2 g hgR
  obtain ⟨R, hRR, hr0R', hr1R'⟩ := max_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
  have hxin : x ∈ RELAT_1.dom f ∩ right_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxd, (mem_right_open_halfline hr0R).mpr ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR hr0R' hRx⟩⟩
  have hx1d : x ∈ RELAT_1.dom f1 := ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1
  exact lt_of_le_of_lt_r (pf_apply_isReal hf hxd) (pf_apply_isReal hf1 hx1d) hgR
    (hle x hxin) (h1lt x hxR (lt_of_le_of_lt_r hr1R hRR hxR hr1R' hRx) hx1d)

/-- LIMFUNC1:72 (Th72): Comparison test for divergent_in-infty_to+infty. -/
theorem th72 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInNegInftyToPosInfty f1)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f)
    (hcmp : ∃ r, XREAL_0.isReal r ∧
      RELAT_1.dom f ∩ left_open_halfline r ⊆ RELAT_1.dom f1 ∩ left_open_halfline r ∧
      ∀ g, g ∈ RELAT_1.dom f ∩ left_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g) :
    isDivergentInNegInftyToPosInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  rw [th48 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  obtain ⟨r1, hr1R, h1gt⟩ := ((th48 hf1).mp hdiv1).2 g hgR
  obtain ⟨R, hRR, hRr0, hRr1⟩ := min_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
  have hxin : x ∈ RELAT_1.dom f ∩ left_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxd, (mem_left_open_halfline hr0R).mpr ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' hRr0⟩⟩
  have hx1d : x ∈ RELAT_1.dom f1 := ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1
  exact lt_of_lt_of_le_r hgR (pf_apply_isReal hf1 hx1d) (pf_apply_isReal hf hxd)
    (h1gt x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' hRr1) hx1d) (hle x hxin)

/-- LIMFUNC1:73 (Th73): Comparison test for divergent_in-infty_to-infty. -/
theorem th73 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInNegInftyToNegInfty f1)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f)
    (hcmp : ∃ r, XREAL_0.isReal r ∧
      RELAT_1.dom f ∩ left_open_halfline r ⊆ RELAT_1.dom f1 ∩ left_open_halfline r ∧
      ∀ g, g ∈ RELAT_1.dom f ∩ left_open_halfline r → FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f1 g) :
    isDivergentInNegInftyToNegInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  rw [th49 hf]
  refine ⟨hunb, fun g hgR => ?_⟩
  obtain ⟨r1, hr1R, h1lt⟩ := ((th49 hf1).mp hdiv1).2 g hgR
  obtain ⟨R, hRR, hRr0, hRr1⟩ := min_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
  have hxin : x ∈ RELAT_1.dom f ∩ left_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxd, (mem_left_open_halfline hr0R).mpr ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' hRr0⟩⟩
  have hx1d : x ∈ RELAT_1.dom f1 := ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1
  exact lt_of_le_of_lt_r (pf_apply_isReal hf hxd) (pf_apply_isReal hf1 hx1d) hgR
    (hle x hxin) (h1lt x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' hRr1) hx1d)

/-- LIMFUNC1:74: Comparison on a full right open halfline for divergent_in+infty_to+infty. -/
theorem th74 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInPosInftyToPosInfty f1)
    (hcmp : ∃ r, XREAL_0.isReal r ∧ right_open_halfline r ⊆ RELAT_1.dom f ∩ RELAT_1.dom f1 ∧
      ∀ g, g ∈ right_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g) :
    isDivergentInPosInftyToPosInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  refine th70 hf hf1 hdiv1 (fun r hrR => ?_) ⟨r0, hr0R, fun x hx => ?_, fun g hg => hle g ((XBOOLE_0.def4 _ _ _).mp hg).2⟩
  · obtain ⟨M, hMR, hrM, hr0M⟩ := max_real hrR hr0R
    have hM1R := XREAL_0.add_isReal hMR one_isReal
    have hMlt : M <ᵉ M +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal hMR zero_lt_one
    have hin : M +ᶜ FUNCT_3.one ∈ right_open_halfline r0 :=
      (mem_right_open_halfline hr0R).mpr ⟨hM1R, lt_of_le_of_lt_r hr0R hMR hM1R hr0M hMlt⟩
    exact ⟨M +ᶜ FUNCT_3.one, hM1R, lt_of_le_of_lt_r hrR hMR hM1R hrM hMlt,
      ((XBOOLE_0.def4 _ _ _).mp (hsub _ hin)).1⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).2, hx2⟩

/-- LIMFUNC1:75: Comparison on a full right open halfline for divergent_in+infty_to-infty. -/
theorem th75 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInPosInftyToNegInfty f1)
    (hcmp : ∃ r, XREAL_0.isReal r ∧ right_open_halfline r ⊆ RELAT_1.dom f ∩ RELAT_1.dom f1 ∧
      ∀ g, g ∈ right_open_halfline r → FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f1 g) :
    isDivergentInPosInftyToNegInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  refine th71 hf hf1 hdiv1 (fun r hrR => ?_) ⟨r0, hr0R, fun x hx => ?_, fun g hg => hle g ((XBOOLE_0.def4 _ _ _).mp hg).2⟩
  · obtain ⟨M, hMR, hrM, hr0M⟩ := max_real hrR hr0R
    have hM1R := XREAL_0.add_isReal hMR one_isReal
    have hMlt : M <ᵉ M +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal hMR zero_lt_one
    have hin : M +ᶜ FUNCT_3.one ∈ right_open_halfline r0 :=
      (mem_right_open_halfline hr0R).mpr ⟨hM1R, lt_of_le_of_lt_r hr0R hMR hM1R hr0M hMlt⟩
    exact ⟨M +ᶜ FUNCT_3.one, hM1R, lt_of_le_of_lt_r hrR hMR hM1R hrM hMlt,
      ((XBOOLE_0.def4 _ _ _).mp (hsub _ hin)).1⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).2, hx2⟩

/-- LIMFUNC1:76: Comparison on a full left open halfline for divergent_in-infty_to+infty. -/
theorem th76 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInNegInftyToPosInfty f1)
    (hcmp : ∃ r, XREAL_0.isReal r ∧ left_open_halfline r ⊆ RELAT_1.dom f ∩ RELAT_1.dom f1 ∧
      ∀ g, g ∈ left_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g) :
    isDivergentInNegInftyToPosInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  refine th72 hf hf1 hdiv1 (fun r hrR => ?_) ⟨r0, hr0R, fun x hx => ?_, fun g hg => hle g ((XBOOLE_0.def4 _ _ _).mp hg).2⟩
  · obtain ⟨M, hMR, hMr, hMr0⟩ := min_real hrR hr0R
    have hM1R := XREAL_0.sub_isReal hMR one_isReal
    have hMlt : M -ᶜ FUNCT_3.one <ᵉ M := XREAL_1.th44 one_isReal hMR zero_lt_one
    have hin : M -ᶜ FUNCT_3.one ∈ left_open_halfline r0 :=
      (mem_left_open_halfline hr0R).mpr ⟨hM1R, lt_of_lt_of_le_r hM1R hMR hr0R hMlt hMr0⟩
    exact ⟨M -ᶜ FUNCT_3.one, hM1R, lt_of_lt_of_le_r hM1R hMR hrR hMlt hMr,
      ((XBOOLE_0.def4 _ _ _).mp (hsub _ hin)).1⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).2, hx2⟩

/-- LIMFUNC1:77: Comparison on a full left open halfline for divergent_in-infty_to-infty. -/
theorem th77 {f f1 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hdiv1 : isDivergentInNegInftyToNegInfty f1)
    (hcmp : ∃ r, XREAL_0.isReal r ∧ left_open_halfline r ⊆ RELAT_1.dom f ∩ RELAT_1.dom f1 ∧
      ∀ g, g ∈ left_open_halfline r → FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f1 g) :
    isDivergentInNegInftyToNegInfty f := by
  obtain ⟨r0, hr0R, hsub, hle⟩ := hcmp
  refine th73 hf hf1 hdiv1 (fun r hrR => ?_) ⟨r0, hr0R, fun x hx => ?_, fun g hg => hle g ((XBOOLE_0.def4 _ _ _).mp hg).2⟩
  · obtain ⟨M, hMR, hMr, hMr0⟩ := min_real hrR hr0R
    have hM1R := XREAL_0.sub_isReal hMR one_isReal
    have hMlt : M -ᶜ FUNCT_3.one <ᵉ M := XREAL_1.th44 one_isReal hMR zero_lt_one
    have hin : M -ᶜ FUNCT_3.one ∈ left_open_halfline r0 :=
      (mem_left_open_halfline hr0R).mpr ⟨hM1R, lt_of_lt_of_le_r hM1R hMR hr0R hMlt hMr0⟩
    exact ⟨M -ᶜ FUNCT_3.one, hM1R, lt_of_lt_of_le_r hM1R hMR hrR hMlt hMr,
      ((XBOOLE_0.def4 _ _ _).mp (hsub _ hin)).1⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).2, hx2⟩


-- ============================================================================
-- Definitions 12–13: lim_in+infty and lim_in-infty
-- ============================================================================

open Classical in
/-- LIMFUNC1:def 12: Limit of f as x -> +infty. -/
noncomputable def limInPosInfty (f : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConvergentInPosInfty f then Classical.choose h.2 else ∅

theorem limInPosInfty_isReal {f : TarskiSet.{u}} (hc : isConvergentInPosInfty f) :
    XREAL_0.isReal (limInPosInfty f) := by
  unfold limInPosInfty; rw [dite_eq_left hc]; exact (Classical.choose_spec hc.2).1

theorem def12 {f g : TarskiSet.{u}}
    (hc : isConvergentInPosInfty f) (hg : XREAL_0.isReal g) :
    limInPosInfty f = g ↔
      ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
        RELAT_1.rng seq ⊆ RELAT_1.dom f →
        COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) ∧
        SEQ_2.lim (FUNCT_2.composeAlong f seq) = g := by
  have hspec : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom f →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong f seq) = limInPosInfty f := by
    unfold limInPosInfty; rw [dite_eq_left hc]; exact (Classical.choose_spec hc.2).2
  constructor
  · intro heq; subst heq; exact hspec
  · intro hall
    obtain ⟨seq, hs, hdiv, hmem⟩ := exists_divPosSeq hc.1
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr hmem
    have h1 := (hspec seq hs hdiv hrng).2
    have h2 := (hall seq hs hdiv hrng).2
    exact h1.symm.trans h2

open Classical in
/-- LIMFUNC1:def 13: Limit of f as x -> -infty. -/
noncomputable def limInNegInfty (f : TarskiSet.{u}) : TarskiSet.{u} :=
  if h : isConvergentInNegInfty f then Classical.choose h.2 else ∅

theorem limInNegInfty_isReal {f : TarskiSet.{u}} (hc : isConvergentInNegInfty f) :
    XREAL_0.isReal (limInNegInfty f) := by
  unfold limInNegInfty; rw [dite_eq_left hc]; exact (Classical.choose_spec hc.2).1

theorem def13 {f g : TarskiSet.{u}}
    (hc : isConvergentInNegInfty f) (hg : XREAL_0.isReal g) :
    limInNegInfty f = g ↔
      ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
        RELAT_1.rng seq ⊆ RELAT_1.dom f →
        COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) ∧
        SEQ_2.lim (FUNCT_2.composeAlong f seq) = g := by
  have hspec : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom f →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong f seq) = limInNegInfty f := by
    unfold limInNegInfty; rw [dite_eq_left hc]; exact (Classical.choose_spec hc.2).2
  constructor
  · intro heq; subst heq; exact hspec
  · intro hall
    obtain ⟨seq, hs, hdiv, hmem⟩ := exists_divNegSeq hc.1
    have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr hmem
    have h1 := (hspec seq hs hdiv hrng).2
    have h2 := (hall seq hs hdiv hrng).2
    exact h1.symm.trans h2

-- ============================================================================
-- Theorems Th78–Th79: Epsilon-M characterizations of lim_in-infty and lim_in+infty
-- ============================================================================

/-- LIMFUNC1:78: Characterization of lim_in-infty f = g. -/
theorem th78 {f g : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) (hg : XREAL_0.isReal g) :
    limInNegInfty f = g ↔
      ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
        ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r1 <ᵉ r → r1 ∈ RELAT_1.dom f →
          COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g) <ᵉ g1 := by
  constructor
  · intro heq g1 hg1R hg1pos
    exact Classical.byContradiction fun hno => by
      have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r1 <ᵉ r ∧
          (r1 ∈ RELAT_1.dom f ∧ g1 ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g)) := fun r hr =>
        Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
          Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
            le_of_not_lt_r hg1R (COMPLEX1.cabs_isReal _) hlt⟩⟩
      obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divNegSeq hP
      have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
      have ⟨hcs, hlim⟩ := (def13 hc hg).mp heq seq hs hdiv hrng
      have hfs := composeAlong_isRealSequence hf hs hrng
      obtain ⟨n, hn, hball⟩ := (SEQ_2.def7 hfs hcs hg).mp hlim.symm g1 hg1R hg1pos
      have hlt := hball n hn (le_refl_r (nat_isReal hn))
      rw [composeAlong_apply hf hs hn] at hlt
      exact not_lt_of_le_r hg1R (COMPLEX1.cabs_isReal _) (hseqP n hn).2 hlt
  · intro heps
    refine (def13 hc hg).mpr fun seq hs hdiv hrng => ?_
    have hfs := composeAlong_isRealSequence hf hs hrng
    have hconv : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (FUNCT_2.composeAlong f seq) m -ᶜ g) <ᵉ p := by
      intro p hpR hppos
      obtain ⟨r, hrR, hbd⟩ := heps p hpR hppos
      obtain ⟨n, hn, hlt⟩ := hdiv r hrR
      refine ⟨n, hn, fun m hm hnm => ?_⟩
      rw [composeAlong_apply hf hs hm]
      exact hbd _ (seq_apply_isReal hs hm) (hlt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)
    have hcs : COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) := (SEQ_2.def6 hfs).mpr ⟨g, hg, hconv⟩
    exact ⟨hcs, ((SEQ_2.def7 hfs hcs hg).mpr hconv).symm⟩

/-- LIMFUNC1:79: Characterization of lim_in+infty f = g. -/
theorem th79 {f g : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) (hg : XREAL_0.isReal g) :
    limInPosInfty f = g ↔
      ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
        ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r <ᵉ r1 → r1 ∈ RELAT_1.dom f →
          COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g) <ᵉ g1 := by
  constructor
  · intro heq g1 hg1R hg1pos
    exact Classical.byContradiction fun hno => by
      have hP : ∀ r, XREAL_0.isReal r → ∃ r1, XREAL_0.isReal r1 ∧ r <ᵉ r1 ∧
          (r1 ∈ RELAT_1.dom f ∧ g1 ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ g)) := fun r hr =>
        Classical.byContradiction fun hno2 => hno ⟨r, hr, fun r1 hr1 hrr1 hdom =>
          Classical.byContradiction fun hlt => hno2 ⟨r1, hr1, hrr1, hdom,
            le_of_not_lt_r hg1R (COMPLEX1.cabs_isReal _) hlt⟩⟩
      obtain ⟨seq, hs, hdiv, hseqP⟩ := exists_divPosSeq hP
      have hrng : RELAT_1.rng seq ⊆ RELAT_1.dom f := (seq_rng_sub_iff hs).mpr (fun n hn => (hseqP n hn).1)
      have ⟨hcs, hlim⟩ := (def12 hc hg).mp heq seq hs hdiv hrng
      have hfs := composeAlong_isRealSequence hf hs hrng
      obtain ⟨n, hn, hball⟩ := (SEQ_2.def7 hfs hcs hg).mp hlim.symm g1 hg1R hg1pos
      have hlt := hball n hn (le_refl_r (nat_isReal hn))
      rw [composeAlong_apply hf hs hn] at hlt
      exact not_lt_of_le_r hg1R (COMPLEX1.cabs_isReal _) (hseqP n hn).2 hlt
  · intro heps
    refine (def12 hc hg).mpr fun seq hs hdiv hrng => ?_
    have hfs := composeAlong_isRealSequence hf hs hrng
    have hconv : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (FUNCT_2.composeAlong f seq) m -ᶜ g) <ᵉ p := by
      intro p hpR hppos
      obtain ⟨r, hrR, hbd⟩ := heps p hpR hppos
      obtain ⟨n, hn, hgt⟩ := hdiv r hrR
      refine ⟨n, hn, fun m hm hnm => ?_⟩
      rw [composeAlong_apply hf hs hm]
      exact hbd _ (seq_apply_isReal hs hm) (hgt m hm hnm) ((seq_rng_sub_iff hs).mp hrng m hm)
    have hcs : COMSEQ_2.isConvergent (FUNCT_2.composeAlong f seq) := (SEQ_2.def6 hfs).mpr ⟨g, hg, hconv⟩
    exact ⟨hcs, ((SEQ_2.def7 hfs hcs hg).mpr hconv).symm⟩

-- Helper: dom (pinv f) membership
private theorem mem_dom_pinv {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.dom (RFUNCT_1.pinv f) ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ≠ ∅ := by
  rw [RFUNCT_1.def2_dom, XBOOLE_0.def5]
  constructor
  · rintro ⟨hxd, hnot⟩
    refine ⟨hxd, fun h0 => hnot ?_⟩
    exact (RELAT_1.def14 _ _ _).mpr ⟨∅, (FUNCT_1.th1 hf.2).mpr ⟨hxd, h0.symm⟩, (TARSKI.def1 _ _).mpr rfl⟩
  · rintro ⟨hxd, hne⟩
    refine ⟨hxd, fun hin => ?_⟩
    obtain ⟨y, hxy, hy0⟩ := (RELAT_1.def14 _ _ _).mp hin
    have hy : y = ∅ := (TARSKI.def1 _ _).mp hy0
    subst hy
    exact hne ((FUNCT_1.th1 hf.2).mp hxy).2.symm

-- Helper: pf_pinv
private theorem pf_pinv {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL) :
    PARTFUN1.isPartFunc (RFUNCT_1.pinv f) NUMBERS.REAL NUMBERS.REAL := by
  have hfn := RFUNCT_1.pinv_isFunction f
  refine ⟨hfn, fun z hz => ?_⟩
  obtain ⟨x, y, rfl⟩ := hfn.1 z hz
  have hx : x ∈ RELAT_1.dom (RFUNCT_1.pinv f) := (RELAT_1.dom_iff _ _).mpr ⟨y, hz⟩
  have hy : y = FUNCT_1.apply (RFUNCT_1.pinv f) x := ((FUNCT_1.th1 hfn.2).mp hz).2
  have hxd : x ∈ RELAT_1.dom f := ((mem_dom_pinv hf.1).mp hx).1
  rw [hy, RFUNCT_1.def2_apply hx]
  exact (ZFMISC_1.th87).mpr ⟨pf_dom_sub hf x hxd, XREAL_0.inv_isReal (pf_apply_isReal hf hxd)⟩

-- ============================================================================
-- Theorems Th80–Th88: Limit laws at +infty
-- ============================================================================

/-- LIMFUNC1:80 (Th80): Scalar multiple limit law at +infty. -/
theorem th80 {f r : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hc : isConvergentInPosInfty f) :
    isConvergentInPosInfty (VALUED_1.smul r f) ∧
    limInPosInfty (VALUED_1.smul r f) = r *ᶜ limInPosInfty f := by
  have hL := limInPosInfty_isReal hc
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.smul r f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.smul r f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.smul r f) seq) = r *ᶜ limInPosInfty f := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def5_dom] at hrng
    have ⟨hcs, hls⟩ := (def12 hc hL).mp rfl seq hs hdiv hrng
    have hfs := composeAlong_isRealSequence hf hs hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact ⟨SEQ_2.th7 hr hfs hcs, by rw [SEQ_2.th8 hr hfs hcs, hls]⟩
  have hconv : isConvergentInPosInfty (VALUED_1.smul r f) :=
    ⟨by rw [VALUED_1.def5_dom]; exact hc.1, r *ᶜ limInPosInfty f, XREAL_0.mul_isReal hr hL, hseq⟩
  exact ⟨hconv, (def12 hconv (XREAL_0.mul_isReal hr hL)).mpr hseq⟩

/-- LIMFUNC1:81 (Th81): Negation limit law at +infty. -/
theorem th81 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) :
    isConvergentInPosInfty (VALUED_1.fneg f) ∧
    limInPosInfty (VALUED_1.fneg f) = -ᶜ limInPosInfty f := by
  have hL := limInPosInfty_isReal hc
  have ⟨h1, h2⟩ := th80 hf (XREAL_0.neg_isReal one_isReal) hc
  rw [VALUED_1.fneg]
  refine ⟨h1, ?_⟩
  rw [h2, XCMPLX_1.th174 one_isComplex (rc hL), one_mul_c (rc hL)]

/-- LIMFUNC1:82 (Th82): Sum limit law at +infty. -/
theorem th82 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hc2 : isConvergentInPosInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (VALUED_1.fadd f1 f2)) :
    isConvergentInPosInfty (VALUED_1.fadd f1 f2) ∧
    limInPosInfty (VALUED_1.fadd f1 f2) = limInPosInfty f1 +ᶜ limInPosInfty f2 := by
  have hL1 := limInPosInfty_isReal hc1
  have hL2 := limInPosInfty_isReal hc2
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fadd f1 f2) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fadd f1 f2) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fadd f1 f2) seq) = limInPosInfty f1 +ᶜ limInPosInfty f2 := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def1_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    have ⟨hcs1, hls1⟩ := (def12 hc1 hL1).mp rfl seq hs hdiv hr1
    have ⟨hcs2, hls2⟩ := (def12 hc2 hL2).mp rfl seq hs hdiv hr2
    have hfs1 := composeAlong_isRealSequence hf1 hs hr1
    have hfs2 := composeAlong_isRealSequence hf2 hs hr2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).1]
    exact ⟨SEQ_2.th5 hfs1 hfs2 hcs1 hcs2, by rw [SEQ_2.th6 hfs1 hfs2 hcs1 hcs2, hls1, hls2]⟩
  have hconv : isConvergentInPosInfty (VALUED_1.fadd f1 f2) :=
    ⟨hdom, limInPosInfty f1 +ᶜ limInPosInfty f2, XREAL_0.add_isReal hL1 hL2, hseq⟩
  exact ⟨hconv, (def12 hconv (XREAL_0.add_isReal hL1 hL2)).mpr hseq⟩

/-- LIMFUNC1:83: Difference limit law at +infty. -/
theorem th83 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hc2 : isConvergentInPosInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (VALUED_1.fsub f1 f2)) :
    isConvergentInPosInfty (VALUED_1.fsub f1 f2) ∧
    limInPosInfty (VALUED_1.fsub f1 f2) = limInPosInfty f1 -ᶜ limInPosInfty f2 := by
  have hL1 := limInPosInfty_isReal hc1
  have hL2 := limInPosInfty_isReal hc2
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fsub f1 f2) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fsub f1 f2) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fsub f1 f2) seq) = limInPosInfty f1 -ᶜ limInPosInfty f2 := by
    intro seq hs hdiv hrng
    rw [VALUED_1.th12] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    have ⟨hcs1, hls1⟩ := (def12 hc1 hL1).mp rfl seq hs hdiv hr1
    have ⟨hcs2, hls2⟩ := (def12 hc2 hL2).mp rfl seq hs hdiv hr2
    have hfs1 := composeAlong_isRealSequence hf1 hs hr1
    have hfs2 := composeAlong_isRealSequence hf2 hs hr2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.1]
    exact ⟨SEQ_2.th11 hfs1 hfs2 hcs1 hcs2, by rw [SEQ_2.th12 hfs1 hfs2 hcs1 hcs2, hls1, hls2]⟩
  have hconv : isConvergentInPosInfty (VALUED_1.fsub f1 f2) :=
    ⟨hdom, limInPosInfty f1 -ᶜ limInPosInfty f2, XREAL_0.sub_isReal hL1 hL2, hseq⟩
  exact ⟨hconv, (def12 hconv (XREAL_0.sub_isReal hL1 hL2)).mpr hseq⟩

/-- LIMFUNC1:86 (Th86): Reciprocal limit law at +infty. -/
theorem th86 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) (hne : limInPosInfty f ≠ ∅)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅) :
    isConvergentInPosInfty (RFUNCT_1.pinv f) ∧
    limInPosInfty (RFUNCT_1.pinv f) = XCMPLX_0.inv (limInPosInfty f) := by
  have hL := limInPosInfty_isReal hc
  have hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (RFUNCT_1.pinv f) := by
    intro r hr
    obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr
    exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (RFUNCT_1.pinv f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) = XCMPLX_0.inv (limInPosInfty f) := by
    intro seq hs hdiv hrng
    have hrng_f : RELAT_1.rng seq ⊆ RELAT_1.dom f := fun x hx => ((mem_dom_pinv hf.1).mp (hrng x hx)).1
    have ⟨hcs, hls⟩ := (def12 hc hL).mp rfl seq hs hdiv hrng_f
    have hfs := composeAlong_isRealSequence hf hs hrng_f
    have hnz : SEQ_1.isNonZero (FUNCT_2.composeAlong f seq) := RFUNCT_2.th11 REAL_nonempty hf hs hrng
    rw [RFUNCT_2.th12 REAL_nonempty hf hs hrng]
    exact ⟨SEQ_2.th21 hfs hcs (hls.symm ▸ hne) hnz, by rw [SEQ_2.th22 hfs hcs (hls.symm ▸ hne) hnz, hls]⟩
  have hconv : isConvergentInPosInfty (RFUNCT_1.pinv f) :=
    ⟨hdom, XCMPLX_0.inv (limInPosInfty f), XREAL_0.inv_isReal hL, hseq⟩
  exact ⟨hconv, (def12 hconv (XREAL_0.inv_isReal hL)).mpr hseq⟩

/-- LIMFUNC1:84: Reciprocal limit law at +infty when f"{0} = {}. -/
theorem th84 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f)
    (hpre : RELAT_1.invimage f (TARSKI.singleton ∅) = ∅)
    (hne : limInPosInfty f ≠ ∅) :
    isConvergentInPosInfty (RFUNCT_1.pinv f) ∧
    limInPosInfty (RFUNCT_1.pinv f) = XCMPLX_0.inv (limInPosInfty f) := by
  refine th86 hf hc hne fun r hr => ?_
  obtain ⟨g, hgR, hrg, hgd⟩ := hc.1 r hr
  refine ⟨g, hgR, hrg, hgd, fun h0 => ?_⟩
  have hin : g ∈ RELAT_1.invimage f (TARSKI.singleton ∅) :=
    (RELAT_1.def14 _ _ _).mpr ⟨∅, (FUNCT_1.th1 hf.1.2).mpr ⟨hgd, h0.symm⟩, (TARSKI.def1 _ _).mpr rfl⟩
  rw [hpre] at hin
  exact (XBOOLE_0.empty_iff g).mp hin

/-- LIMFUNC1:85: Absolute value limit law at +infty. -/
theorem th85 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) :
    isConvergentInPosInfty (VALUED_1.fabs f) ∧
    limInPosInfty (VALUED_1.fabs f) = COMPLEX1.cabs (limInPosInfty f) := by
  have hL := limInPosInfty_isReal hc
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fabs f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fabs f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fabs f) seq) = COMPLEX1.cabs (limInPosInfty f) := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def11_dom] at hrng
    have ⟨hcs, hls⟩ := (def12 hc hL).mp rfl seq hs hdiv hrng
    have hfs := composeAlong_isRealSequence hf hs hrng
    rw [← (RFUNCT_2.th10 REAL_nonempty hf hs hrng).1]
    exact ⟨SEQ_2.fabs_isConvergent (seq_isComplexSequence hfs) hcs, by rw [SEQ_2.th27 (seq_isComplexSequence hfs) hcs]; exact congrArg COMPLEX1.cabs hls⟩
  have hconv : isConvergentInPosInfty (VALUED_1.fabs f) :=
    ⟨by rw [VALUED_1.def11_dom]; exact hc.1, COMPLEX1.cabs (limInPosInfty f), COMPLEX1.cabs_isReal _, hseq⟩
  exact ⟨hconv, (def12 hconv (COMPLEX1.cabs_isReal _)).mpr hseq⟩

/-- LIMFUNC1:87 (Th87): Product limit law at +infty. -/
theorem th87 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hc2 : isConvergentInPosInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (VALUED_1.fmul f1 f2)) :
    isConvergentInPosInfty (VALUED_1.fmul f1 f2) ∧
    limInPosInfty (VALUED_1.fmul f1 f2) = limInPosInfty f1 *ᶜ limInPosInfty f2 := by
  have hL1 := limInPosInfty_isReal hc1
  have hL2 := limInPosInfty_isReal hc2
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fmul f1 f2) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fmul f1 f2) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fmul f1 f2) seq) = limInPosInfty f1 *ᶜ limInPosInfty f2 := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def4_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    have ⟨hcs1, hls1⟩ := (def12 hc1 hL1).mp rfl seq hs hdiv hr1
    have ⟨hcs2, hls2⟩ := (def12 hc2 hL2).mp rfl seq hs hdiv hr2
    have hfs1 := composeAlong_isRealSequence hf1 hs hr1
    have hfs2 := composeAlong_isRealSequence hf2 hs hr2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.2]
    exact ⟨SEQ_2.th14 hfs1 hfs2 hcs1 hcs2, by rw [SEQ_2.th15 hfs1 hfs2 hcs1 hcs2, hls1, hls2]⟩
  have hconv : isConvergentInPosInfty (VALUED_1.fmul f1 f2) :=
    ⟨hdom, limInPosInfty f1 *ᶜ limInPosInfty f2, XREAL_0.mul_isReal hL1 hL2, hseq⟩
  exact ⟨hconv, (def12 hconv (XREAL_0.mul_isReal hL1 hL2)).mpr hseq⟩

/-- LIMFUNC1:88: Quotient limit law at +infty. -/
theorem th88 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hc2 : isConvergentInPosInfty f2)
    (hne2 : limInPosInfty f2 ≠ ∅)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (RFUNCT_1.pdiv f1 f2)) :
    isConvergentInPosInfty (RFUNCT_1.pdiv f1 f2) ∧
    limInPosInfty (RFUNCT_1.pdiv f1 f2) = limInPosInfty f1 /ᶜ limInPosInfty f2 := by
  have hpdiv_eq : RFUNCT_1.pdiv f1 f2 = VALUED_1.fmul f1 (RFUNCT_1.pinv f2) :=
    RFUNCT_1.th31 f1 f2
  rw [hpdiv_eq] at hdom ⊢
  have hunb2 : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f2 ∧ FUNCT_1.apply f2 g ≠ ∅ := by
    intro r hr
    obtain ⟨g, hgR, hrg, hgd⟩ := hdom r hr
    rw [VALUED_1.def4_dom, XBOOLE_0.def4] at hgd
    have h2 := (mem_dom_pinv hf2.1).mp hgd.2
    exact ⟨g, hgR, hrg, h2.1, h2.2⟩
  have ⟨hinv_c, hinv_l⟩ := th86 hf2 hc2 hne2 hunb2
  have ⟨hmul_c, hmul_l⟩ := th87 hf1 (pf_pinv hf2) hc1 hinv_c hdom
  refine ⟨hmul_c, ?_⟩
  rw [hmul_l, hinv_l, ← XCMPLX_0.def9]

-- ============================================================================
-- Theorems Th89–Th97: Limit laws at -infty
-- ============================================================================

/-- LIMFUNC1:89 (Th89): Scalar multiple limit law at -infty. -/
theorem th89 {f r : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hr : XREAL_0.isReal r) (hc : isConvergentInNegInfty f) :
    isConvergentInNegInfty (VALUED_1.smul r f) ∧
    limInNegInfty (VALUED_1.smul r f) = r *ᶜ limInNegInfty f := by
  have hL := limInNegInfty_isReal hc
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.smul r f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.smul r f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.smul r f) seq) = r *ᶜ limInNegInfty f := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def5_dom] at hrng
    have ⟨hcs, hls⟩ := (def13 hc hL).mp rfl seq hs hdiv hrng
    have hfs := composeAlong_isRealSequence hf hs hrng
    rw [RFUNCT_2.th9 REAL_nonempty hf hs hr hrng]
    exact ⟨SEQ_2.th7 hr hfs hcs, by rw [SEQ_2.th8 hr hfs hcs, hls]⟩
  have hconv : isConvergentInNegInfty (VALUED_1.smul r f) :=
    ⟨by rw [VALUED_1.def5_dom]; exact hc.1, r *ᶜ limInNegInfty f, XREAL_0.mul_isReal hr hL, hseq⟩
  exact ⟨hconv, (def13 hconv (XREAL_0.mul_isReal hr hL)).mpr hseq⟩

/-- LIMFUNC1:90 (Th90): Negation limit law at -infty. -/
theorem th90 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) :
    isConvergentInNegInfty (VALUED_1.fneg f) ∧
    limInNegInfty (VALUED_1.fneg f) = -ᶜ limInNegInfty f := by
  have hL := limInNegInfty_isReal hc
  have ⟨h1, h2⟩ := th89 hf (XREAL_0.neg_isReal one_isReal) hc
  rw [VALUED_1.fneg]
  refine ⟨h1, ?_⟩
  rw [h2, XCMPLX_1.th174 one_isComplex (rc hL), one_mul_c (rc hL)]

/-- LIMFUNC1:91 (Th91): Sum limit law at -infty. -/
theorem th91 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hc2 : isConvergentInNegInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (VALUED_1.fadd f1 f2)) :
    isConvergentInNegInfty (VALUED_1.fadd f1 f2) ∧
    limInNegInfty (VALUED_1.fadd f1 f2) = limInNegInfty f1 +ᶜ limInNegInfty f2 := by
  have hL1 := limInNegInfty_isReal hc1
  have hL2 := limInNegInfty_isReal hc2
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fadd f1 f2) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fadd f1 f2) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fadd f1 f2) seq) = limInNegInfty f1 +ᶜ limInNegInfty f2 := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def1_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    have ⟨hcs1, hls1⟩ := (def13 hc1 hL1).mp rfl seq hs hdiv hr1
    have ⟨hcs2, hls2⟩ := (def13 hc2 hL2).mp rfl seq hs hdiv hr2
    have hfs1 := composeAlong_isRealSequence hf1 hs hr1
    have hfs2 := composeAlong_isRealSequence hf2 hs hr2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).1]
    exact ⟨SEQ_2.th5 hfs1 hfs2 hcs1 hcs2, by rw [SEQ_2.th6 hfs1 hfs2 hcs1 hcs2, hls1, hls2]⟩
  have hconv : isConvergentInNegInfty (VALUED_1.fadd f1 f2) :=
    ⟨hdom, limInNegInfty f1 +ᶜ limInNegInfty f2, XREAL_0.add_isReal hL1 hL2, hseq⟩
  exact ⟨hconv, (def13 hconv (XREAL_0.add_isReal hL1 hL2)).mpr hseq⟩

/-- LIMFUNC1:92: Difference limit law at -infty. -/
theorem th92 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hc2 : isConvergentInNegInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (VALUED_1.fsub f1 f2)) :
    isConvergentInNegInfty (VALUED_1.fsub f1 f2) ∧
    limInNegInfty (VALUED_1.fsub f1 f2) = limInNegInfty f1 -ᶜ limInNegInfty f2 := by
  have hL1 := limInNegInfty_isReal hc1
  have hL2 := limInNegInfty_isReal hc2
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fsub f1 f2) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fsub f1 f2) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fsub f1 f2) seq) = limInNegInfty f1 -ᶜ limInNegInfty f2 := by
    intro seq hs hdiv hrng
    rw [VALUED_1.th12] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    have ⟨hcs1, hls1⟩ := (def13 hc1 hL1).mp rfl seq hs hdiv hr1
    have ⟨hcs2, hls2⟩ := (def13 hc2 hL2).mp rfl seq hs hdiv hr2
    have hfs1 := composeAlong_isRealSequence hf1 hs hr1
    have hfs2 := composeAlong_isRealSequence hf2 hs hr2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.1]
    exact ⟨SEQ_2.th11 hfs1 hfs2 hcs1 hcs2, by rw [SEQ_2.th12 hfs1 hfs2 hcs1 hcs2, hls1, hls2]⟩
  have hconv : isConvergentInNegInfty (VALUED_1.fsub f1 f2) :=
    ⟨hdom, limInNegInfty f1 -ᶜ limInNegInfty f2, XREAL_0.sub_isReal hL1 hL2, hseq⟩
  exact ⟨hconv, (def13 hconv (XREAL_0.sub_isReal hL1 hL2)).mpr hseq⟩

/-- LIMFUNC1:95 (Th95): Reciprocal limit law at -infty. -/
theorem th95 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) (hne : limInNegInfty f ≠ ∅)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅) :
    isConvergentInNegInfty (RFUNCT_1.pinv f) ∧
    limInNegInfty (RFUNCT_1.pinv f) = XCMPLX_0.inv (limInNegInfty f) := by
  have hL := limInNegInfty_isReal hc
  have hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (RFUNCT_1.pinv f) := by
    intro r hr
    obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr
    exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (RFUNCT_1.pinv f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) = XCMPLX_0.inv (limInNegInfty f) := by
    intro seq hs hdiv hrng
    have hrng_f : RELAT_1.rng seq ⊆ RELAT_1.dom f := fun x hx => ((mem_dom_pinv hf.1).mp (hrng x hx)).1
    have ⟨hcs, hls⟩ := (def13 hc hL).mp rfl seq hs hdiv hrng_f
    have hfs := composeAlong_isRealSequence hf hs hrng_f
    have hnz : SEQ_1.isNonZero (FUNCT_2.composeAlong f seq) := RFUNCT_2.th11 REAL_nonempty hf hs hrng
    rw [RFUNCT_2.th12 REAL_nonempty hf hs hrng]
    exact ⟨SEQ_2.th21 hfs hcs (hls.symm ▸ hne) hnz, by rw [SEQ_2.th22 hfs hcs (hls.symm ▸ hne) hnz, hls]⟩
  have hconv : isConvergentInNegInfty (RFUNCT_1.pinv f) :=
    ⟨hdom, XCMPLX_0.inv (limInNegInfty f), XREAL_0.inv_isReal hL, hseq⟩
  exact ⟨hconv, (def13 hconv (XREAL_0.inv_isReal hL)).mpr hseq⟩

/-- LIMFUNC1:93: Reciprocal limit law at -infty when f"{0} = {}. -/
theorem th93 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f)
    (hpre : RELAT_1.invimage f (TARSKI.singleton ∅) = ∅)
    (hne : limInNegInfty f ≠ ∅) :
    isConvergentInNegInfty (RFUNCT_1.pinv f) ∧
    limInNegInfty (RFUNCT_1.pinv f) = XCMPLX_0.inv (limInNegInfty f) := by
  refine th95 hf hc hne fun r hr => ?_
  obtain ⟨g, hgR, hrg, hgd⟩ := hc.1 r hr
  refine ⟨g, hgR, hrg, hgd, fun h0 => ?_⟩
  have hin : g ∈ RELAT_1.invimage f (TARSKI.singleton ∅) :=
    (RELAT_1.def14 _ _ _).mpr ⟨∅, (FUNCT_1.th1 hf.1.2).mpr ⟨hgd, h0.symm⟩, (TARSKI.def1 _ _).mpr rfl⟩
  rw [hpre] at hin
  exact (XBOOLE_0.empty_iff g).mp hin

/-- LIMFUNC1:94: Absolute value limit law at -infty. -/
theorem th94 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) :
    isConvergentInNegInfty (VALUED_1.fabs f) ∧
    limInNegInfty (VALUED_1.fabs f) = COMPLEX1.cabs (limInNegInfty f) := by
  have hL := limInNegInfty_isReal hc
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fabs f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fabs f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fabs f) seq) = COMPLEX1.cabs (limInNegInfty f) := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def11_dom] at hrng
    have ⟨hcs, hls⟩ := (def13 hc hL).mp rfl seq hs hdiv hrng
    have hfs := composeAlong_isRealSequence hf hs hrng
    rw [← (RFUNCT_2.th10 REAL_nonempty hf hs hrng).1]
    exact ⟨SEQ_2.fabs_isConvergent (seq_isComplexSequence hfs) hcs, by rw [SEQ_2.th27 (seq_isComplexSequence hfs) hcs]; exact congrArg COMPLEX1.cabs hls⟩
  have hconv : isConvergentInNegInfty (VALUED_1.fabs f) :=
    ⟨by rw [VALUED_1.def11_dom]; exact hc.1, COMPLEX1.cabs (limInNegInfty f), COMPLEX1.cabs_isReal _, hseq⟩
  exact ⟨hconv, (def13 hconv (COMPLEX1.cabs_isReal _)).mpr hseq⟩

/-- LIMFUNC1:96 (Th96): Product limit law at -infty. -/
theorem th96 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hc2 : isConvergentInNegInfty f2)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (VALUED_1.fmul f1 f2)) :
    isConvergentInNegInfty (VALUED_1.fmul f1 f2) ∧
    limInNegInfty (VALUED_1.fmul f1 f2) = limInNegInfty f1 *ᶜ limInNegInfty f2 := by
  have hL1 := limInNegInfty_isReal hc1
  have hL2 := limInNegInfty_isReal hc2
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (VALUED_1.fmul f1 f2) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (VALUED_1.fmul f1 f2) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (VALUED_1.fmul f1 f2) seq) = limInNegInfty f1 *ᶜ limInNegInfty f2 := by
    intro seq hs hdiv hrng
    rw [VALUED_1.def4_dom] at hrng
    have hr1 : RELAT_1.rng seq ⊆ RELAT_1.dom f1 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).1
    have hr2 : RELAT_1.rng seq ⊆ RELAT_1.dom f2 := fun x hx => ((XBOOLE_0.def4 _ _ _).mp (hrng x hx)).2
    have ⟨hcs1, hls1⟩ := (def13 hc1 hL1).mp rfl seq hs hdiv hr1
    have ⟨hcs2, hls2⟩ := (def13 hc2 hL2).mp rfl seq hs hdiv hr2
    have hfs1 := composeAlong_isRealSequence hf1 hs hr1
    have hfs2 := composeAlong_isRealSequence hf2 hs hr2
    rw [(RFUNCT_2.th8 REAL_nonempty hf1 hf2 hs hrng).2.2]
    exact ⟨SEQ_2.th14 hfs1 hfs2 hcs1 hcs2, by rw [SEQ_2.th15 hfs1 hfs2 hcs1 hcs2, hls1, hls2]⟩
  have hconv : isConvergentInNegInfty (VALUED_1.fmul f1 f2) :=
    ⟨hdom, limInNegInfty f1 *ᶜ limInNegInfty f2, XREAL_0.mul_isReal hL1 hL2, hseq⟩
  exact ⟨hconv, (def13 hconv (XREAL_0.mul_isReal hL1 hL2)).mpr hseq⟩

/-- LIMFUNC1:97: Quotient limit law at -infty. -/
theorem th97 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hc2 : isConvergentInNegInfty f2)
    (hne2 : limInNegInfty f2 ≠ ∅)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (RFUNCT_1.pdiv f1 f2)) :
    isConvergentInNegInfty (RFUNCT_1.pdiv f1 f2) ∧
    limInNegInfty (RFUNCT_1.pdiv f1 f2) = limInNegInfty f1 /ᶜ limInNegInfty f2 := by
  have hpdiv_eq : RFUNCT_1.pdiv f1 f2 = VALUED_1.fmul f1 (RFUNCT_1.pinv f2) :=
    RFUNCT_1.th31 f1 f2
  rw [hpdiv_eq] at hdom ⊢
  have hunb2 : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f2 ∧ FUNCT_1.apply f2 g ≠ ∅ := by
    intro r hr
    obtain ⟨g, hgR, hrg, hgd⟩ := hdom r hr
    rw [VALUED_1.def4_dom, XBOOLE_0.def4] at hgd
    have h2 := (mem_dom_pinv hf2.1).mp hgd.2
    exact ⟨g, hgR, hrg, h2.1, h2.2⟩
  have ⟨hinv_c, hinv_l⟩ := th95 hf2 hc2 hne2 hunb2
  have ⟨hmul_c, hmul_l⟩ := th96 hf1 (pf_pinv hf2) hc1 hinv_c hdom
  refine ⟨hmul_c, ?_⟩
  rw [hmul_l, hinv_l, ← XCMPLX_0.def9]

-- ============================================================================
-- Theorems Th98–Th105: Zero*bounded, Squeeze theorem, and Order preservation
-- ============================================================================

/-- LIMFUNC1:98: Product of function with limit 0 at +infty and function bounded on a right halfline
    converges to 0 at +infty. -/
theorem th98 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hl1 : limInPosInfty f1 = ∅)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (VALUED_1.fmul f1 f2))
    (hb : ∃ r, XREAL_0.isReal r ∧ COMSEQ_2.isBounded (RELAT_1.restrict f2 (right_open_halfline r))) :
    isConvergentInPosInfty (VALUED_1.fmul f1 f2) ∧ limInPosInfty (VALUED_1.fmul f1 f2) = ∅ := by
  obtain ⟨r0, hr0R, B0, hB0R, hB0bd⟩ := hb
  obtain ⟨B, hBR, hB0le, h1le⟩ := max_real hB0R one_isReal
  have hBpos : (∅ : TarskiSet.{u}) <ᵉ B := lt_of_lt_of_le_r zero_isReal one_isReal hBR zero_lt_one h1le
  have heps : ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
      ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r <ᵉ r1 →
        r1 ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) →
        COMPLEX1.cabs (FUNCT_1.apply (VALUED_1.fmul f1 f2) r1 -ᶜ ∅) <ᵉ g1 := by
    intro g1 hg1R hg1pos
    obtain ⟨r1, hr1R, h1ball⟩ := (th79 hf1 hc1 zero_isReal).mp hl1
      (g1 /ᶜ B) (XREAL_0.div_isReal hg1R hBR) (div_pos_r hg1R hBR hg1pos hBpos)
    obtain ⟨R, hRR, hr0R', hr1R'⟩ := max_real hr0R hr1R
    refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
    have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hxd)
    have hlt1 := h1ball x hxR (lt_of_le_of_lt_r hr1R hRR hxR hr1R' hRx) hx12.1
    rw [sub_zero_c (rc (pf_apply_isReal hf1 hx12.1))] at hlt1
    have hxin : x ∈ RELAT_1.dom (RELAT_1.restrict f2 (right_open_halfline r0)) := by
      rw [RELAT_1.th61, XBOOLE_0.def4]
      exact ⟨hx12.2, (mem_right_open_halfline hr0R).mpr ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR hr0R' hRx⟩⟩
    have hlt2 : COMPLEX1.cabs (FUNCT_1.apply f2 x) <ᵉ B := by
      have h := hB0bd x hxin
      rw [FUNCT_1.th47 hf2.1.2 hxin] at h
      exact lt_of_lt_of_le_r (COMPLEX1.cabs_isReal _) hB0R hBR h hB0le
    rw [VALUED_1.def4_apply hxd,
        sub_zero_c (rc (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2))),
        COMPLEX1.th65 (rc (pf_apply_isReal hf1 hx12.1)) (rc (pf_apply_isReal hf2 hx12.2))]
    have h1 := mul_le_mul_left_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hBR
      (COMPLEX1.th46 (rc (pf_apply_isReal hf1 hx12.1))) hlt2.1
    have h2 := XREAL_1.th68 (COMPLEX1.cabs_isReal _) (XREAL_0.div_isReal hg1R hBR) hBR hBpos hlt1
    rw [XCMPLX_1.th87 (rc hg1R) (rc hBR) hBpos.2.symm] at h2
    exact lt_of_le_of_lt_r (XREAL_0.mul_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _))
      (XREAL_0.mul_isReal (COMPLEX1.cabs_isReal _) hBR) hg1R h1 h2
  have hconv : isConvergentInPosInfty (VALUED_1.fmul f1 f2) :=
    (th44 (pf_fmul hf1 hf2)).mpr ⟨hdom, ∅, zero_isReal, heps⟩
  exact ⟨hconv, (th79 (pf_fmul hf1 hf2) hconv zero_isReal).mpr heps⟩

/-- LIMFUNC1:99: Product of function with limit 0 at -infty and function bounded on a left halfline
    converges to 0 at -infty. -/
theorem th99 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hl1 : limInNegInfty f1 = ∅)
    (hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (VALUED_1.fmul f1 f2))
    (hb : ∃ r, XREAL_0.isReal r ∧ COMSEQ_2.isBounded (RELAT_1.restrict f2 (left_open_halfline r))) :
    isConvergentInNegInfty (VALUED_1.fmul f1 f2) ∧ limInNegInfty (VALUED_1.fmul f1 f2) = ∅ := by
  obtain ⟨r0, hr0R, B0, hB0R, hB0bd⟩ := hb
  obtain ⟨B, hBR, hB0le, h1le⟩ := max_real hB0R one_isReal
  have hBpos : (∅ : TarskiSet.{u}) <ᵉ B := lt_of_lt_of_le_r zero_isReal one_isReal hBR zero_lt_one h1le
  have heps : ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
      ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r1 <ᵉ r →
        r1 ∈ RELAT_1.dom (VALUED_1.fmul f1 f2) →
        COMPLEX1.cabs (FUNCT_1.apply (VALUED_1.fmul f1 f2) r1 -ᶜ ∅) <ᵉ g1 := by
    intro g1 hg1R hg1pos
    obtain ⟨r1, hr1R, h1ball⟩ := (th78 hf1 hc1 zero_isReal).mp hl1
      (g1 /ᶜ B) (XREAL_0.div_isReal hg1R hBR) (div_pos_r hg1R hBR hg1pos hBpos)
    obtain ⟨R, hRR, hRr0, hRr1⟩ := min_real hr0R hr1R
    refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
    have hx12 := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hxd)
    have hlt1 := h1ball x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' hRr1) hx12.1
    rw [sub_zero_c (rc (pf_apply_isReal hf1 hx12.1))] at hlt1
    have hxin : x ∈ RELAT_1.dom (RELAT_1.restrict f2 (left_open_halfline r0)) := by
      rw [RELAT_1.th61, XBOOLE_0.def4]
      exact ⟨hx12.2, (mem_left_open_halfline hr0R).mpr ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' hRr0⟩⟩
    have hlt2 : COMPLEX1.cabs (FUNCT_1.apply f2 x) <ᵉ B := by
      have h := hB0bd x hxin
      rw [FUNCT_1.th47 hf2.1.2 hxin] at h
      exact lt_of_lt_of_le_r (COMPLEX1.cabs_isReal _) hB0R hBR h hB0le
    rw [VALUED_1.def4_apply hxd,
        sub_zero_c (rc (XREAL_0.mul_isReal (pf_apply_isReal hf1 hx12.1) (pf_apply_isReal hf2 hx12.2))),
        COMPLEX1.th65 (rc (pf_apply_isReal hf1 hx12.1)) (rc (pf_apply_isReal hf2 hx12.2))]
    have h1 := mul_le_mul_left_r (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _) hBR
      (COMPLEX1.th46 (rc (pf_apply_isReal hf1 hx12.1))) hlt2.1
    have h2 := XREAL_1.th68 (COMPLEX1.cabs_isReal _) (XREAL_0.div_isReal hg1R hBR) hBR hBpos hlt1
    rw [XCMPLX_1.th87 (rc hg1R) (rc hBR) hBpos.2.symm] at h2
    exact lt_of_le_of_lt_r (XREAL_0.mul_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _))
      (XREAL_0.mul_isReal (COMPLEX1.cabs_isReal _) hBR) hg1R h1 h2
  have hconv : isConvergentInNegInfty (VALUED_1.fmul f1 f2) :=
    (th45 (pf_fmul hf1 hf2)).mpr ⟨hdom, ∅, zero_isReal, heps⟩
  exact ⟨hconv, (th78 (pf_fmul hf1 hf2) hconv zero_isReal).mpr heps⟩

/-- LIMFUNC1:100 (Th100): Squeeze theorem at +infty. -/
theorem th100 {f f1 f2 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hc2 : isConvergentInPosInfty f2)
    (heq : limInPosInfty f1 = limInPosInfty f2)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f)
    (hsq : ∃ r, XREAL_0.isReal r ∧
      ((RELAT_1.dom f1 ∩ right_open_halfline r ⊆ RELAT_1.dom f2 ∩ right_open_halfline r ∧
        RELAT_1.dom f ∩ right_open_halfline r ⊆ RELAT_1.dom f1 ∩ right_open_halfline r) ∨
       (RELAT_1.dom f2 ∩ right_open_halfline r ⊆ RELAT_1.dom f1 ∩ right_open_halfline r ∧
        RELAT_1.dom f ∩ right_open_halfline r ⊆ RELAT_1.dom f2 ∩ right_open_halfline r)) ∧
      ∀ g, g ∈ RELAT_1.dom f ∩ right_open_halfline r →
        FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g ∧ FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f2 g) :
    isConvergentInPosInfty f ∧ limInPosInfty f = limInPosInfty f1 := by
  have hL := limInPosInfty_isReal hc1
  obtain ⟨r0, hr0R, hdoms, hineq⟩ := hsq
  have heps : ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
      ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r <ᵉ r1 → r1 ∈ RELAT_1.dom f →
        COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ limInPosInfty f1) <ᵉ g1 := by
    intro g1 hg1R hg1pos
    obtain ⟨r1, hr1R, h1b⟩ := (th79 hf1 hc1 hL).mp rfl g1 hg1R hg1pos
    obtain ⟨r2, hr2R, h2b⟩ := (th79 hf2 hc2 hL).mp heq.symm g1 hg1R hg1pos
    obtain ⟨R1, hR1R, hr0le, hr1le⟩ := max_real hr0R hr1R
    obtain ⟨R, hRR, hR1le, hr2le⟩ := max_real hR1R hr2R
    refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
    have hxin : x ∈ RELAT_1.dom f ∩ right_open_halfline r0 :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨hxd, (mem_right_open_halfline hr0R).mpr
        ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR (le_trans_r hr0R hR1R hRR hr0le hR1le) hRx⟩⟩
    have ⟨hx1d, hx2d⟩ : x ∈ RELAT_1.dom f1 ∧ x ∈ RELAT_1.dom f2 := by
      rcases hdoms with ⟨h12, hf1s⟩ | ⟨h21, hf2s⟩
      · have h1 := hf1s x hxin
        exact ⟨((XBOOLE_0.def4 _ _ _).mp h1).1, ((XBOOLE_0.def4 _ _ _).mp (h12 x h1)).1⟩
      · have h2 := hf2s x hxin
        exact ⟨((XBOOLE_0.def4 _ _ _).mp (h21 x h2)).1, ((XBOOLE_0.def4 _ _ _).mp h2).1⟩
    have hlt1 := (SEQ_2.th1 hg1R (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL)).mpr
      (h1b x hxR (lt_of_le_of_lt_r hr1R hRR hxR (le_trans_r hr1R hR1R hRR hr1le hR1le) hRx) hx1d)
    have hlt2 := (SEQ_2.th1 hg1R (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL)).mpr
      (h2b x hxR (lt_of_le_of_lt_r hr2R hRR hxR hr2le hRx) hx2d)
    have ⟨hlo, hhi⟩ := hineq x hxin
    have hsub_lo := XREAL_1.th7 (pf_apply_isReal hf1 hx1d) (pf_apply_isReal hf hxd)
      (XREAL_0.neg_isReal hL) (XREAL_0.neg_isReal hL) hlo (le_refl_r (XREAL_0.neg_isReal hL))
    have hsub_hi := XREAL_1.th7 (pf_apply_isReal hf hxd) (pf_apply_isReal hf2 hx2d)
      (XREAL_0.neg_isReal hL) (XREAL_0.neg_isReal hL) hhi (le_refl_r (XREAL_0.neg_isReal hL))
    rw [← XCMPLX_0.def8, ← XCMPLX_0.def8] at hsub_lo hsub_hi
    exact (SEQ_2.th1 hg1R (XREAL_0.sub_isReal (pf_apply_isReal hf hxd) hL)).mp
      ⟨lt_of_lt_of_le_r (XREAL_0.neg_isReal hg1R) (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL)
         (XREAL_0.sub_isReal (pf_apply_isReal hf hxd) hL) hlt1.1 hsub_lo,
       lt_of_le_of_lt_r (XREAL_0.sub_isReal (pf_apply_isReal hf hxd) hL)
         (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL) hg1R hsub_hi hlt2.2⟩
  have hconv : isConvergentInPosInfty f := (th44 hf).mpr ⟨hunb, limInPosInfty f1, hL, heps⟩
  exact ⟨hconv, (th79 hf hconv hL).mpr heps⟩

/-- LIMFUNC1:101: Squeeze theorem on a full right open halfline. -/
theorem th101 {f f1 f2 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hc2 : isConvergentInPosInfty f2)
    (heq : limInPosInfty f1 = limInPosInfty f2)
    (hsq : ∃ r, XREAL_0.isReal r ∧
      right_open_halfline r ⊆ (RELAT_1.dom f1 ∩ RELAT_1.dom f2) ∩ RELAT_1.dom f ∧
      ∀ g, g ∈ right_open_halfline r →
        FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g ∧ FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f2 g) :
    isConvergentInPosInfty f ∧ limInPosInfty f = limInPosInfty f1 := by
  obtain ⟨r0, hr0R, hsub, hineq⟩ := hsq
  refine th100 hf hf1 hf2 hc1 hc2 heq (fun r hrR => ?_)
    ⟨r0, hr0R, Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩, fun g hg => hineq g ((XBOOLE_0.def4 _ _ _).mp hg).2⟩
  · obtain ⟨M, hMR, hrM, hr0M⟩ := max_real hrR hr0R
    have hM1R := XREAL_0.add_isReal hMR one_isReal
    have hMlt : M <ᵉ M +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal hMR zero_lt_one
    have hin : M +ᶜ FUNCT_3.one ∈ right_open_halfline r0 :=
      (mem_right_open_halfline hr0R).mpr ⟨hM1R, lt_of_le_of_lt_r hr0R hMR hM1R hr0M hMlt⟩
    exact ⟨M +ᶜ FUNCT_3.one, hM1R, lt_of_le_of_lt_r hrR hMR hM1R hrM hMlt,
      ((XBOOLE_0.def4 _ _ _).mp (hsub _ hin)).2⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).1).2, hx2⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).1).1, hx2⟩

/-- LIMFUNC1:102 (Th102): Squeeze theorem at -infty. -/
theorem th102 {f f1 f2 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hc2 : isConvergentInNegInfty f2)
    (heq : limInNegInfty f1 = limInNegInfty f2)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f)
    (hsq : ∃ r, XREAL_0.isReal r ∧
      ((RELAT_1.dom f1 ∩ left_open_halfline r ⊆ RELAT_1.dom f2 ∩ left_open_halfline r ∧
        RELAT_1.dom f ∩ left_open_halfline r ⊆ RELAT_1.dom f1 ∩ left_open_halfline r) ∨
       (RELAT_1.dom f2 ∩ left_open_halfline r ⊆ RELAT_1.dom f1 ∩ left_open_halfline r ∧
        RELAT_1.dom f ∩ left_open_halfline r ⊆ RELAT_1.dom f2 ∩ left_open_halfline r)) ∧
      ∀ g, g ∈ RELAT_1.dom f ∩ left_open_halfline r →
        FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g ∧ FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f2 g) :
    isConvergentInNegInfty f ∧ limInNegInfty f = limInNegInfty f1 := by
  have hL := limInNegInfty_isReal hc1
  obtain ⟨r0, hr0R, hdoms, hineq⟩ := hsq
  have heps : ∀ g1, XREAL_0.isReal g1 → (∅ : TarskiSet.{u}) <ᵉ g1 →
      ∃ r, XREAL_0.isReal r ∧ ∀ r1, XREAL_0.isReal r1 → r1 <ᵉ r → r1 ∈ RELAT_1.dom f →
        COMPLEX1.cabs (FUNCT_1.apply f r1 -ᶜ limInNegInfty f1) <ᵉ g1 := by
    intro g1 hg1R hg1pos
    obtain ⟨r1, hr1R, h1b⟩ := (th78 hf1 hc1 hL).mp rfl g1 hg1R hg1pos
    obtain ⟨r2, hr2R, h2b⟩ := (th78 hf2 hc2 hL).mp heq.symm g1 hg1R hg1pos
    obtain ⟨R1, hR1R, hR1r0, hR1r1⟩ := min_real hr0R hr1R
    obtain ⟨R, hRR, hRR1, hRr2⟩ := min_real hR1R hr2R
    refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
    have hxin : x ∈ RELAT_1.dom f ∩ left_open_halfline r0 :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨hxd, (mem_left_open_halfline hr0R).mpr
        ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' (le_trans_r hRR hR1R hr0R hRR1 hR1r0)⟩⟩
    have ⟨hx1d, hx2d⟩ : x ∈ RELAT_1.dom f1 ∧ x ∈ RELAT_1.dom f2 := by
      rcases hdoms with ⟨h12, hf1s⟩ | ⟨h21, hf2s⟩
      · have h1 := hf1s x hxin
        exact ⟨((XBOOLE_0.def4 _ _ _).mp h1).1, ((XBOOLE_0.def4 _ _ _).mp (h12 x h1)).1⟩
      · have h2 := hf2s x hxin
        exact ⟨((XBOOLE_0.def4 _ _ _).mp (h21 x h2)).1, ((XBOOLE_0.def4 _ _ _).mp h2).1⟩
    have hlt1 := (SEQ_2.th1 hg1R (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL)).mpr
      (h1b x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' (le_trans_r hRR hR1R hr1R hRR1 hR1r1)) hx1d)
    have hlt2 := (SEQ_2.th1 hg1R (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL)).mpr
      (h2b x hxR (lt_of_lt_of_le_r hxR hRR hr2R hxR' hRr2) hx2d)
    have ⟨hlo, hhi⟩ := hineq x hxin
    have hsub_lo := XREAL_1.th7 (pf_apply_isReal hf1 hx1d) (pf_apply_isReal hf hxd)
      (XREAL_0.neg_isReal hL) (XREAL_0.neg_isReal hL) hlo (le_refl_r (XREAL_0.neg_isReal hL))
    have hsub_hi := XREAL_1.th7 (pf_apply_isReal hf hxd) (pf_apply_isReal hf2 hx2d)
      (XREAL_0.neg_isReal hL) (XREAL_0.neg_isReal hL) hhi (le_refl_r (XREAL_0.neg_isReal hL))
    rw [← XCMPLX_0.def8, ← XCMPLX_0.def8] at hsub_lo hsub_hi
    exact (SEQ_2.th1 hg1R (XREAL_0.sub_isReal (pf_apply_isReal hf hxd) hL)).mp
      ⟨lt_of_lt_of_le_r (XREAL_0.neg_isReal hg1R) (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL)
         (XREAL_0.sub_isReal (pf_apply_isReal hf hxd) hL) hlt1.1 hsub_lo,
       lt_of_le_of_lt_r (XREAL_0.sub_isReal (pf_apply_isReal hf hxd) hL)
         (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL) hg1R hsub_hi hlt2.2⟩
  have hconv : isConvergentInNegInfty f := (th45 hf).mpr ⟨hunb, limInNegInfty f1, hL, heps⟩
  exact ⟨hconv, (th78 hf hconv hL).mpr heps⟩

/-- LIMFUNC1:103: Squeeze theorem on a full left open halfline. -/
theorem th103 {f f1 f2 : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hc2 : isConvergentInNegInfty f2)
    (heq : limInNegInfty f1 = limInNegInfty f2)
    (hsq : ∃ r, XREAL_0.isReal r ∧
      left_open_halfline r ⊆ (RELAT_1.dom f1 ∩ RELAT_1.dom f2) ∩ RELAT_1.dom f ∧
      ∀ g, g ∈ left_open_halfline r →
        FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f g ∧ FUNCT_1.apply f g ≤ᵉ FUNCT_1.apply f2 g) :
    isConvergentInNegInfty f ∧ limInNegInfty f = limInNegInfty f1 := by
  obtain ⟨r0, hr0R, hsub, hineq⟩ := hsq
  refine th102 hf hf1 hf2 hc1 hc2 heq (fun r hrR => ?_)
    ⟨r0, hr0R, Or.inl ⟨fun x hx => ?_, fun x hx => ?_⟩, fun g hg => hineq g ((XBOOLE_0.def4 _ _ _).mp hg).2⟩
  · obtain ⟨M, hMR, hMr, hMr0⟩ := min_real hrR hr0R
    have hM1R := XREAL_0.sub_isReal hMR one_isReal
    have hMlt : M -ᶜ FUNCT_3.one <ᵉ M := XREAL_1.th44 one_isReal hMR zero_lt_one
    have hin : M -ᶜ FUNCT_3.one ∈ left_open_halfline r0 :=
      (mem_left_open_halfline hr0R).mpr ⟨hM1R, lt_of_lt_of_le_r hM1R hMR hr0R hMlt hMr0⟩
    exact ⟨M -ᶜ FUNCT_3.one, hM1R, lt_of_lt_of_le_r hM1R hMR hrR hMlt hMr,
      ((XBOOLE_0.def4 _ _ _).mp (hsub _ hin)).2⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).1).2, hx2⟩
  · have hx2 := ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hsub x hx2)).1).1, hx2⟩

private theorem half_pos_diff {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hlt : b <ᵉ a) :
    (∅ : TarskiSet.{u}) <ᵉ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) ∧
    b +ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) = a -ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
  have hdR := XREAL_0.sub_isReal ha hb
  have hdpos : (∅ : TarskiSet.{u}) <ᵉ a -ᶜ b := XREAL_1.th50 hb ha hlt
  have heR := XREAL_0.div_isReal hdR two_isReal
  refine ⟨div_pos_r hdR two_isReal hdpos zero_lt_two, ?_⟩
  have h2ne : (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := zero_lt_two.2.symm
  have hsum : (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) +ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) = a -ᶜ b := by
    rw [XCMPLX_1.th62 (rc hdR) (rc hdR) (rc two_isReal)]
    have hdd : (a -ᶜ b) +ᶜ (a -ᶜ b) = (a -ᶜ b) *ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
      rw [XCMPLX_1.th8 (rc hdR) one_isComplex one_isComplex, mul_one_c (rc hdR)]
    rw [hdd, ← XCMPLX_1.th89 (rc hdR) (rc two_isReal) h2ne]
  have hkey : (b +ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) +ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) =
      (a -ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) +ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
    rw [← XCMPLX_1.th1 (rc hb) (rc heR) (rc heR), hsum,
        XCMPLX_0.add_comm (rc hb) (rc hdR), ← XCMPLX_1.th27 (rc ha) (rc hb),
        ← XCMPLX_1.th27 (rc ha) (rc heR)]
  have hsub := congrArg (fun z => z -ᶜ (a -ᶜ b) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) hkey
  rwa [← XCMPLX_1.th26 (rc (XREAL_0.add_isReal hb heR)) (rc heR),
       ← XCMPLX_1.th26 (rc (XREAL_0.sub_isReal ha heR)) (rc heR)] at hsub

/-- LIMFUNC1:104: Order preservation for lim_in+infty. -/
theorem th104 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInPosInfty f1) (hc2 : isConvergentInPosInfty f2)
    (hcmp : ∃ r, XREAL_0.isReal r ∧
      ((RELAT_1.dom f1 ∩ right_open_halfline r ⊆ RELAT_1.dom f2 ∩ right_open_halfline r ∧
        ∀ g, g ∈ RELAT_1.dom f1 ∩ right_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f2 g) ∨
       (RELAT_1.dom f2 ∩ right_open_halfline r ⊆ RELAT_1.dom f1 ∩ right_open_halfline r ∧
        ∀ g, g ∈ RELAT_1.dom f2 ∩ right_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f2 g))) :
    limInPosInfty f1 ≤ᵉ limInPosInfty f2 := by
  have hL1 := limInPosInfty_isReal hc1
  have hL2 := limInPosInfty_isReal hc2
  obtain ⟨r0, hr0R, hcases⟩ := hcmp
  exact le_of_not_lt_r hL1 hL2 fun hlt => by
    have ⟨hepos, hmid⟩ := half_pos_diff hL1 hL2 hlt
    let eps := (limInPosInfty f1 -ᶜ limInPosInfty f2) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)
    have heR : XREAL_0.isReal eps := XREAL_0.div_isReal (XREAL_0.sub_isReal hL1 hL2) two_isReal
    obtain ⟨r1, hr1R, h1b⟩ := (th79 hf1 hc1 hL1).mp rfl eps heR hepos
    obtain ⟨r2, hr2R, h2b⟩ := (th79 hf2 hc2 hL2).mp rfl eps heR hepos
    obtain ⟨R1, hR1R, hr0le, hr1le⟩ := max_real hr0R hr1R
    obtain ⟨R, hRR, hR1le, hr2le⟩ := max_real hR1R hr2R
    have ⟨x, hxR, hRx, hx1d, hx2d, hle⟩ : ∃ x, XREAL_0.isReal x ∧ R <ᵉ x ∧
        x ∈ RELAT_1.dom f1 ∧ x ∈ RELAT_1.dom f2 ∧ FUNCT_1.apply f1 x ≤ᵉ FUNCT_1.apply f2 x := by
      rcases hcases with ⟨hsub, hineq⟩ | ⟨hsub, hineq⟩
      · obtain ⟨x, hxR, hRx, hx1d⟩ := hc1.1 R hRR
        have hxin : x ∈ RELAT_1.dom f1 ∩ right_open_halfline r0 :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨hx1d, (mem_right_open_halfline hr0R).mpr
            ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR (le_trans_r hr0R hR1R hRR hr0le hR1le) hRx⟩⟩
        exact ⟨x, hxR, hRx, hx1d, ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1, hineq x hxin⟩
      · obtain ⟨x, hxR, hRx, hx2d⟩ := hc2.1 R hRR
        have hxin : x ∈ RELAT_1.dom f2 ∩ right_open_halfline r0 :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨hx2d, (mem_right_open_halfline hr0R).mpr
            ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR (le_trans_r hr0R hR1R hRR hr0le hR1le) hRx⟩⟩
        exact ⟨x, hxR, hRx, ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1, hx2d, hineq x hxin⟩
    have h1 := (SEQ_2.th1 heR (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL1)).mpr
      (h1b x hxR (lt_of_le_of_lt_r hr1R hRR hxR (le_trans_r hr1R hR1R hRR hr1le hR1le) hRx) hx1d)
    have h2 := (SEQ_2.th1 heR (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL2)).mpr
      (h2b x hxR (lt_of_le_of_lt_r hr2R hRR hxR hr2le hRx) hx2d)
    have hf1_gt : limInPosInfty f1 -ᶜ eps <ᵉ FUNCT_1.apply f1 x := by
      have ha := XREAL_1.th8 (XREAL_0.neg_isReal heR) (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL1) hL1 hL1 h1.1 (le_refl_r hL1)
      rw [← XCMPLX_1.th27 (rc (pf_apply_isReal hf1 hx1d)) (rc hL1),
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rc heR)) (rc hL1), ← XCMPLX_0.def8] at ha
      exact ha
    have hf2_lt : FUNCT_1.apply f2 x <ᵉ limInPosInfty f2 +ᶜ eps := by
      have ha := XREAL_1.th8 (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL2) heR hL2 hL2 h2.2 (le_refl_r hL2)
      rw [← XCMPLX_1.th27 (rc (pf_apply_isReal hf2 hx2d)) (rc hL2),
          XCMPLX_0.add_comm (rc heR) (rc hL2)] at ha
      exact ha
    rw [hmid] at hf2_lt
    exact not_lt_of_le_r (pf_apply_isReal hf1 hx1d) (pf_apply_isReal hf2 hx2d) hle
      (lt_trans_r (pf_apply_isReal hf2 hx2d) (XREAL_0.sub_isReal hL1 heR) (pf_apply_isReal hf1 hx1d) hf2_lt hf1_gt)

/-- LIMFUNC1:105: Order preservation for lim_in-infty. -/
theorem th105 {f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 NUMBERS.REAL NUMBERS.REAL)
    (hf2 : PARTFUN1.isPartFunc f2 NUMBERS.REAL NUMBERS.REAL)
    (hc1 : isConvergentInNegInfty f1) (hc2 : isConvergentInNegInfty f2)
    (hcmp : ∃ r, XREAL_0.isReal r ∧
      ((RELAT_1.dom f1 ∩ left_open_halfline r ⊆ RELAT_1.dom f2 ∩ left_open_halfline r ∧
        ∀ g, g ∈ RELAT_1.dom f1 ∩ left_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f2 g) ∨
       (RELAT_1.dom f2 ∩ left_open_halfline r ⊆ RELAT_1.dom f1 ∩ left_open_halfline r ∧
        ∀ g, g ∈ RELAT_1.dom f2 ∩ left_open_halfline r → FUNCT_1.apply f1 g ≤ᵉ FUNCT_1.apply f2 g))) :
    limInNegInfty f1 ≤ᵉ limInNegInfty f2 := by
  have hL1 := limInNegInfty_isReal hc1
  have hL2 := limInNegInfty_isReal hc2
  obtain ⟨r0, hr0R, hcases⟩ := hcmp
  exact le_of_not_lt_r hL1 hL2 fun hlt => by
    have ⟨hepos, hmid⟩ := half_pos_diff hL1 hL2 hlt
    let eps := (limInNegInfty f1 -ᶜ limInNegInfty f2) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)
    have heR : XREAL_0.isReal eps := XREAL_0.div_isReal (XREAL_0.sub_isReal hL1 hL2) two_isReal
    obtain ⟨r1, hr1R, h1b⟩ := (th78 hf1 hc1 hL1).mp rfl eps heR hepos
    obtain ⟨r2, hr2R, h2b⟩ := (th78 hf2 hc2 hL2).mp rfl eps heR hepos
    obtain ⟨R1, hR1R, hR1r0, hR1r1⟩ := min_real hr0R hr1R
    obtain ⟨R, hRR, hRR1, hRr2⟩ := min_real hR1R hr2R
    have ⟨x, hxR, hxR', hx1d, hx2d, hle⟩ : ∃ x, XREAL_0.isReal x ∧ x <ᵉ R ∧
        x ∈ RELAT_1.dom f1 ∧ x ∈ RELAT_1.dom f2 ∧ FUNCT_1.apply f1 x ≤ᵉ FUNCT_1.apply f2 x := by
      rcases hcases with ⟨hsub, hineq⟩ | ⟨hsub, hineq⟩
      · obtain ⟨x, hxR, hxR', hx1d⟩ := hc1.1 R hRR
        have hxin : x ∈ RELAT_1.dom f1 ∩ left_open_halfline r0 :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨hx1d, (mem_left_open_halfline hr0R).mpr
            ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' (le_trans_r hRR hR1R hr0R hRR1 hR1r0)⟩⟩
        exact ⟨x, hxR, hxR', hx1d, ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1, hineq x hxin⟩
      · obtain ⟨x, hxR, hxR', hx2d⟩ := hc2.1 R hRR
        have hxin : x ∈ RELAT_1.dom f2 ∩ left_open_halfline r0 :=
          (XBOOLE_0.def4 _ _ _).mpr ⟨hx2d, (mem_left_open_halfline hr0R).mpr
            ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' (le_trans_r hRR hR1R hr0R hRR1 hR1r0)⟩⟩
        exact ⟨x, hxR, hxR', ((XBOOLE_0.def4 _ _ _).mp (hsub x hxin)).1, hx2d, hineq x hxin⟩
    have h1 := (SEQ_2.th1 heR (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL1)).mpr
      (h1b x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' (le_trans_r hRR hR1R hr1R hRR1 hR1r1)) hx1d)
    have h2 := (SEQ_2.th1 heR (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL2)).mpr
      (h2b x hxR (lt_of_lt_of_le_r hxR hRR hr2R hxR' hRr2) hx2d)
    have hf1_gt : limInNegInfty f1 -ᶜ eps <ᵉ FUNCT_1.apply f1 x := by
      have ha := XREAL_1.th8 (XREAL_0.neg_isReal heR) (XREAL_0.sub_isReal (pf_apply_isReal hf1 hx1d) hL1) hL1 hL1 h1.1 (le_refl_r hL1)
      rw [← XCMPLX_1.th27 (rc (pf_apply_isReal hf1 hx1d)) (rc hL1),
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (rc heR)) (rc hL1), ← XCMPLX_0.def8] at ha
      exact ha
    have hf2_lt : FUNCT_1.apply f2 x <ᵉ limInNegInfty f2 +ᶜ eps := by
      have ha := XREAL_1.th8 (XREAL_0.sub_isReal (pf_apply_isReal hf2 hx2d) hL2) heR hL2 hL2 h2.2 (le_refl_r hL2)
      rw [← XCMPLX_1.th27 (rc (pf_apply_isReal hf2 hx2d)) (rc hL2),
          XCMPLX_0.add_comm (rc heR) (rc hL2)] at ha
      exact ha
    rw [hmid] at hf2_lt
    exact not_lt_of_le_r (pf_apply_isReal hf1 hx1d) (pf_apply_isReal hf2 hx2d) hle
      (lt_trans_r (pf_apply_isReal hf2 hx2d) (XREAL_0.sub_isReal hL1 heR) (pf_apply_isReal hf1 hx1d) hf2_lt hf1_gt)

-- ============================================================================
-- Theorems Th106–Th115: Reciprocals of divergent / zero-limit functions at ±infty
-- ============================================================================

/-- LIMFUNC1:106: Reciprocal of a function divergent at +infty converges to 0 at +infty. -/
theorem th106 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hdiv : isDivergentInPosInftyToPosInfty f ∨ isDivergentInPosInftyToNegInfty f)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅) :
    isConvergentInPosInfty (RFUNCT_1.pinv f) ∧ limInPosInfty (RFUNCT_1.pinv f) = ∅ := by
  have hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom (RFUNCT_1.pinv f) := by
    intro r hr; obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr
    exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToPosInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (RFUNCT_1.pinv f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) = ∅ := by
    intro seq hs hds hrng
    have hrng_f : RELAT_1.rng seq ⊆ RELAT_1.dom f := fun x hx => ((mem_dom_pinv hf.1).mp (hrng x hx)).1
    rw [RFUNCT_2.th12 REAL_nonempty hf hs hrng]
    refine th34 (composeAlong_isRealSequence hf hs hrng_f) ?_
    rcases hdiv with h | h
    · exact Or.inl (h.2 seq hs hds hrng_f)
    · exact Or.inr (h.2 seq hs hds hrng_f)
  have hconv : isConvergentInPosInfty (RFUNCT_1.pinv f) := ⟨hdom, ∅, zero_isReal, hseq⟩
  exact ⟨hconv, (def12 hconv zero_isReal).mpr hseq⟩

/-- LIMFUNC1:107: Reciprocal of a function divergent at -infty converges to 0 at -infty. -/
theorem th107 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hdiv : isDivergentInNegInftyToPosInfty f ∨ isDivergentInNegInftyToNegInfty f)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅) :
    isConvergentInNegInfty (RFUNCT_1.pinv f) ∧ limInNegInfty (RFUNCT_1.pinv f) = ∅ := by
  have hdom : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom (RFUNCT_1.pinv f) := by
    intro r hr; obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr
    exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩
  have hseq : ∀ seq, SEQ_1.isRealSequence seq → isDivergentToNegInfty seq →
      RELAT_1.rng seq ⊆ RELAT_1.dom (RFUNCT_1.pinv f) →
      COMSEQ_2.isConvergent (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) ∧
      SEQ_2.lim (FUNCT_2.composeAlong (RFUNCT_1.pinv f) seq) = ∅ := by
    intro seq hs hds hrng
    have hrng_f : RELAT_1.rng seq ⊆ RELAT_1.dom f := fun x hx => ((mem_dom_pinv hf.1).mp (hrng x hx)).1
    rw [RFUNCT_2.th12 REAL_nonempty hf hs hrng]
    refine th34 (composeAlong_isRealSequence hf hs hrng_f) ?_
    rcases hdiv with h | h
    · exact Or.inl (h.2 seq hs hds hrng_f)
    · exact Or.inr (h.2 seq hs hds hrng_f)
  have hconv : isConvergentInNegInfty (RFUNCT_1.pinv f) := ⟨hdom, ∅, zero_isReal, hseq⟩
  exact ⟨hconv, (def13 hconv zero_isReal).mpr hseq⟩

private theorem inv_gt_of_pos_lt {a M : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hM : XREAL_0.isReal M)
    (hapos : (∅ : TarskiSet.{u}) <ᵉ a) (hMpos : (∅ : TarskiSet.{u}) <ᵉ M)
    (hlt : a <ᵉ FUNCT_3.one /ᶜ M) : M <ᵉ XCMPLX_0.inv a := by
  have hmul1 := XREAL_1.th68 ha (XREAL_0.div_isReal one_isReal hM) hM hMpos hlt
  rw [XCMPLX_1.th87 one_isComplex (rc hM) hMpos.2.symm] at hmul1
  have hinv_pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_0.inv a := (XREAL_1.th122 ha).mp hapos
  have hmul2 := mul_lt_mul_left_r (XREAL_0.inv_isReal ha) (XREAL_0.mul_isReal ha hM) one_isReal hinv_pos hmul1
  rw [mul_one_c (rc (XREAL_0.inv_isReal ha)),
      XCMPLX_1.th4 (rc (XREAL_0.inv_isReal ha)) (rc ha) (rc hM),
      XCMPLX_0.mul_comm (rc (XREAL_0.inv_isReal ha)) (rc ha),
      (XCMPLX_0.def7 (rc ha)).1 hapos.2.symm, one_mul_c (rc hM)] at hmul2
  exact hmul2

/-- LIMFUNC1:108: Reciprocal of non-negative function with limit 0 at +infty is divergent_in+infty_to+infty. -/
theorem th108 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) (hl : limInPosInfty f = ∅)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅)
    (hnn : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ right_open_halfline r → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply f g) :
    isDivergentInPosInftyToPosInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hge0⟩ := hnn
  rw [th46 (pf_pinv hf)]
  refine ⟨fun r hr => by obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr; exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩,
    fun g hgR => ?_⟩
  obtain ⟨M, hMR, hgM, h1M⟩ := max_real hgR one_isReal
  have hMpos : (∅ : TarskiSet.{u}) <ᵉ M := lt_of_lt_of_le_r zero_isReal one_isReal hMR zero_lt_one h1M
  obtain ⟨r1, hr1R, hball⟩ := (th79 hf hc zero_isReal).mp hl
    (FUNCT_3.one /ᶜ M) (XREAL_0.div_isReal one_isReal hMR) (div_pos_r one_isReal hMR zero_lt_one hMpos)
  obtain ⟨R, hRR, hr0le, hr1le⟩ := max_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
  have ⟨hxdf, hxne⟩ := (mem_dom_pinv hf.1).mp hxd
  have hxin : x ∈ RELAT_1.dom f ∩ right_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxdf, (mem_right_open_halfline hr0R).mpr ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR hr0le hRx⟩⟩
  have hfxpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply f x := ⟨hge0 x hxin, hxne.symm⟩
  have hlt := hball x hxR (lt_of_le_of_lt_r hr1R hRR hxR hr1le hRx) hxdf
  rw [sub_zero_c (rc (pf_apply_isReal hf hxdf))] at hlt
  have hlt' : FUNCT_1.apply f x <ᵉ FUNCT_3.one /ᶜ M :=
    lt_of_le_of_lt_r (pf_apply_isReal hf hxdf) (COMPLEX1.cabs_isReal _) (XREAL_0.div_isReal one_isReal hMR)
      (ABSVALUE.th4 (pf_apply_isReal hf hxdf)).2 hlt
  rw [RFUNCT_1.def2_apply hxd]
  exact lt_of_le_of_lt_r hgR hMR (XREAL_0.inv_isReal (pf_apply_isReal hf hxdf)) hgM
    (inv_gt_of_pos_lt (pf_apply_isReal hf hxdf) hMR hfxpos hMpos hlt')

/-- LIMFUNC1:109: Reciprocal of non-positive function with limit 0 at +infty is divergent_in+infty_to-infty. -/
theorem th109 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) (hl : limInPosInfty f = ∅)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ r <ᵉ g ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅)
    (hnp : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ right_open_halfline r → FUNCT_1.apply f g ≤ᵉ (∅ : TarskiSet.{u})) :
    isDivergentInPosInftyToNegInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hle0⟩ := hnp
  rw [th47 (pf_pinv hf)]
  refine ⟨fun r hr => by obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr; exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩,
    fun g hgR => ?_⟩
  obtain ⟨M, hMR, hngM, h1M⟩ := max_real (XREAL_0.neg_isReal hgR) one_isReal
  have hMpos : (∅ : TarskiSet.{u}) <ᵉ M := lt_of_lt_of_le_r zero_isReal one_isReal hMR zero_lt_one h1M
  obtain ⟨r1, hr1R, hball⟩ := (th79 hf hc zero_isReal).mp hl
    (FUNCT_3.one /ᶜ M) (XREAL_0.div_isReal one_isReal hMR) (div_pos_r one_isReal hMR zero_lt_one hMpos)
  obtain ⟨R, hRR, hr0le, hr1le⟩ := max_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hRx hxd => ?_⟩
  have ⟨hxdf, hxne⟩ := (mem_dom_pinv hf.1).mp hxd
  have hfxR := pf_apply_isReal hf hxdf
  have hxin : x ∈ RELAT_1.dom f ∩ right_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxdf, (mem_right_open_halfline hr0R).mpr ⟨hxR, lt_of_le_of_lt_r hr0R hRR hxR hr0le hRx⟩⟩
  have hnfxpos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ FUNCT_1.apply f x := (zero_lt_neg_iff hfxR).mpr ⟨hle0 x hxin, hxne⟩
  have hlt := hball x hxR (lt_of_le_of_lt_r hr1R hRR hxR hr1le hRx) hxdf
  rw [sub_zero_c (rc hfxR)] at hlt
  have hlt' : (-ᶜ FUNCT_1.apply f x) <ᵉ FUNCT_3.one /ᶜ M := by
    have h1 := neg_le_neg_r (XREAL_0.neg_isReal (COMPLEX1.cabs_isReal _)) hfxR (ABSVALUE.th4 hfxR).1
    rw [XCMPLX_0.neg_involutive (rc (COMPLEX1.cabs_isReal _))] at h1
    exact lt_of_le_of_lt_r (XREAL_0.neg_isReal hfxR) (COMPLEX1.cabs_isReal _) (XREAL_0.div_isReal one_isReal hMR) h1 hlt
  have hinv := inv_gt_of_pos_lt (XREAL_0.neg_isReal hfxR) hMR hnfxpos hMpos hlt'
  rw [XCMPLX_1.th222 (rc hfxR)] at hinv
  have hneg := neg_lt_neg_r hMR (XREAL_0.neg_isReal (XREAL_0.inv_isReal hfxR)) hinv
  rw [XCMPLX_0.neg_involutive (rc (XREAL_0.inv_isReal hfxR))] at hneg
  have hMg : (-ᶜ M) ≤ᵉ g := by
    have h1 := neg_le_neg_r (XREAL_0.neg_isReal hgR) hMR hngM
    rwa [XCMPLX_0.neg_involutive (rc hgR)] at h1
  rw [RFUNCT_1.def2_apply hxd]
  exact lt_of_lt_of_le_r (XREAL_0.inv_isReal hfxR) (XREAL_0.neg_isReal hMR) hgR hneg hMg

/-- LIMFUNC1:110: Reciprocal of non-negative function with limit 0 at -infty is divergent_in-infty_to+infty. -/
theorem th110 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) (hl : limInNegInfty f = ∅)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅)
    (hnn : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ left_open_halfline r → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply f g) :
    isDivergentInNegInftyToPosInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hge0⟩ := hnn
  rw [th48 (pf_pinv hf)]
  refine ⟨fun r hr => by obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr; exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩,
    fun g hgR => ?_⟩
  obtain ⟨M, hMR, hgM, h1M⟩ := max_real hgR one_isReal
  have hMpos : (∅ : TarskiSet.{u}) <ᵉ M := lt_of_lt_of_le_r zero_isReal one_isReal hMR zero_lt_one h1M
  obtain ⟨r1, hr1R, hball⟩ := (th78 hf hc zero_isReal).mp hl
    (FUNCT_3.one /ᶜ M) (XREAL_0.div_isReal one_isReal hMR) (div_pos_r one_isReal hMR zero_lt_one hMpos)
  obtain ⟨R, hRR, hRr0, hRr1⟩ := min_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
  have ⟨hxdf, hxne⟩ := (mem_dom_pinv hf.1).mp hxd
  have hxin : x ∈ RELAT_1.dom f ∩ left_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxdf, (mem_left_open_halfline hr0R).mpr ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' hRr0⟩⟩
  have hfxpos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply f x := ⟨hge0 x hxin, hxne.symm⟩
  have hlt := hball x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' hRr1) hxdf
  rw [sub_zero_c (rc (pf_apply_isReal hf hxdf))] at hlt
  have hlt' : FUNCT_1.apply f x <ᵉ FUNCT_3.one /ᶜ M :=
    lt_of_le_of_lt_r (pf_apply_isReal hf hxdf) (COMPLEX1.cabs_isReal _) (XREAL_0.div_isReal one_isReal hMR)
      (ABSVALUE.th4 (pf_apply_isReal hf hxdf)).2 hlt
  rw [RFUNCT_1.def2_apply hxd]
  exact lt_of_le_of_lt_r hgR hMR (XREAL_0.inv_isReal (pf_apply_isReal hf hxdf)) hgM
    (inv_gt_of_pos_lt (pf_apply_isReal hf hxdf) hMR hfxpos hMpos hlt')

/-- LIMFUNC1:111: Reciprocal of non-positive function with limit 0 at -infty is divergent_in-infty_to-infty. -/
theorem th111 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) (hl : limInNegInfty f = ∅)
    (hunb : ∀ r, XREAL_0.isReal r → ∃ g, XREAL_0.isReal g ∧ g <ᵉ r ∧ g ∈ RELAT_1.dom f ∧ FUNCT_1.apply f g ≠ ∅)
    (hnp : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ left_open_halfline r → FUNCT_1.apply f g ≤ᵉ (∅ : TarskiSet.{u})) :
    isDivergentInNegInftyToNegInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hle0⟩ := hnp
  rw [th49 (pf_pinv hf)]
  refine ⟨fun r hr => by obtain ⟨g, hgR, hrg, hgd, hgne⟩ := hunb r hr; exact ⟨g, hgR, hrg, (mem_dom_pinv hf.1).mpr ⟨hgd, hgne⟩⟩,
    fun g hgR => ?_⟩
  obtain ⟨M, hMR, hngM, h1M⟩ := max_real (XREAL_0.neg_isReal hgR) one_isReal
  have hMpos : (∅ : TarskiSet.{u}) <ᵉ M := lt_of_lt_of_le_r zero_isReal one_isReal hMR zero_lt_one h1M
  obtain ⟨r1, hr1R, hball⟩ := (th78 hf hc zero_isReal).mp hl
    (FUNCT_3.one /ᶜ M) (XREAL_0.div_isReal one_isReal hMR) (div_pos_r one_isReal hMR zero_lt_one hMpos)
  obtain ⟨R, hRR, hRr0, hRr1⟩ := min_real hr0R hr1R
  refine ⟨R, hRR, fun x hxR hxR' hxd => ?_⟩
  have ⟨hxdf, hxne⟩ := (mem_dom_pinv hf.1).mp hxd
  have hfxR := pf_apply_isReal hf hxdf
  have hxin : x ∈ RELAT_1.dom f ∩ left_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxdf, (mem_left_open_halfline hr0R).mpr ⟨hxR, lt_of_lt_of_le_r hxR hRR hr0R hxR' hRr0⟩⟩
  have hnfxpos : (∅ : TarskiSet.{u}) <ᵉ -ᶜ FUNCT_1.apply f x := (zero_lt_neg_iff hfxR).mpr ⟨hle0 x hxin, hxne⟩
  have hlt := hball x hxR (lt_of_lt_of_le_r hxR hRR hr1R hxR' hRr1) hxdf
  rw [sub_zero_c (rc hfxR)] at hlt
  have hlt' : (-ᶜ FUNCT_1.apply f x) <ᵉ FUNCT_3.one /ᶜ M := by
    have h1 := neg_le_neg_r (XREAL_0.neg_isReal (COMPLEX1.cabs_isReal _)) hfxR (ABSVALUE.th4 hfxR).1
    rw [XCMPLX_0.neg_involutive (rc (COMPLEX1.cabs_isReal _))] at h1
    exact lt_of_le_of_lt_r (XREAL_0.neg_isReal hfxR) (COMPLEX1.cabs_isReal _) (XREAL_0.div_isReal one_isReal hMR) h1 hlt
  have hinv := inv_gt_of_pos_lt (XREAL_0.neg_isReal hfxR) hMR hnfxpos hMpos hlt'
  rw [XCMPLX_1.th222 (rc hfxR)] at hinv
  have hneg := neg_lt_neg_r hMR (XREAL_0.neg_isReal (XREAL_0.inv_isReal hfxR)) hinv
  rw [XCMPLX_0.neg_involutive (rc (XREAL_0.inv_isReal hfxR))] at hneg
  have hMg : (-ᶜ M) ≤ᵉ g := by
    have h1 := neg_le_neg_r (XREAL_0.neg_isReal hgR) hMR hngM
    rwa [XCMPLX_0.neg_involutive (rc hgR)] at h1
  rw [RFUNCT_1.def2_apply hxd]
  exact lt_of_lt_of_le_r (XREAL_0.inv_isReal hfxR) (XREAL_0.neg_isReal hMR) hgR hneg hMg

/-- LIMFUNC1:112: Reciprocal of strictly positive function on right halfline with limit 0 at +infty
    is divergent_in+infty_to+infty. -/
theorem th112 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) (hl : limInPosInfty f = ∅)
    (hpos : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ right_open_halfline r → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply f g) :
    isDivergentInPosInftyToPosInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hgt0⟩ := hpos
  refine th108 hf hc hl (fun r hrR => ?_) ⟨r0, hr0R, fun g hg => (hgt0 g hg).1⟩
  obtain ⟨M, hMR, hrM, hr0M⟩ := max_real hrR hr0R
  obtain ⟨g, hgR, hMg, hgd⟩ := hc.1 M hMR
  have hgin : g ∈ RELAT_1.dom f ∩ right_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hgd, (mem_right_open_halfline hr0R).mpr ⟨hgR, lt_of_le_of_lt_r hr0R hMR hgR hr0M hMg⟩⟩
  exact ⟨g, hgR, lt_of_le_of_lt_r hrR hMR hgR hrM hMg, hgd, (hgt0 g hgin).2.symm⟩

/-- LIMFUNC1:113: Reciprocal of strictly negative function on right halfline with limit 0 at +infty
    is divergent_in+infty_to-infty. -/
theorem th113 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInPosInfty f) (hl : limInPosInfty f = ∅)
    (hneg : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ right_open_halfline r → FUNCT_1.apply f g <ᵉ (∅ : TarskiSet.{u})) :
    isDivergentInPosInftyToNegInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hlt0⟩ := hneg
  refine th109 hf hc hl (fun r hrR => ?_) ⟨r0, hr0R, fun g hg => (hlt0 g hg).1⟩
  obtain ⟨M, hMR, hrM, hr0M⟩ := max_real hrR hr0R
  obtain ⟨g, hgR, hMg, hgd⟩ := hc.1 M hMR
  have hgin : g ∈ RELAT_1.dom f ∩ right_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hgd, (mem_right_open_halfline hr0R).mpr ⟨hgR, lt_of_le_of_lt_r hr0R hMR hgR hr0M hMg⟩⟩
  exact ⟨g, hgR, lt_of_le_of_lt_r hrR hMR hgR hrM hMg, hgd, (hlt0 g hgin).2⟩

/-- LIMFUNC1:114: Reciprocal of strictly positive function on left halfline with limit 0 at -infty
    is divergent_in-infty_to+infty. -/
theorem th114 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) (hl : limInNegInfty f = ∅)
    (hpos : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ left_open_halfline r → (∅ : TarskiSet.{u}) <ᵉ FUNCT_1.apply f g) :
    isDivergentInNegInftyToPosInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hgt0⟩ := hpos
  refine th110 hf hc hl (fun r hrR => ?_) ⟨r0, hr0R, fun g hg => (hgt0 g hg).1⟩
  obtain ⟨M, hMR, hMr, hMr0⟩ := min_real hrR hr0R
  obtain ⟨g, hgR, hgM, hgd⟩ := hc.1 M hMR
  have hgin : g ∈ RELAT_1.dom f ∩ left_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hgd, (mem_left_open_halfline hr0R).mpr ⟨hgR, lt_of_lt_of_le_r hgR hMR hr0R hgM hMr0⟩⟩
  exact ⟨g, hgR, lt_of_lt_of_le_r hgR hMR hrR hgM hMr, hgd, (hgt0 g hgin).2.symm⟩

/-- LIMFUNC1:115: Reciprocal of strictly negative function on left halfline with limit 0 at -infty
    is divergent_in-infty_to-infty. -/
theorem th115 {f : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f NUMBERS.REAL NUMBERS.REAL)
    (hc : isConvergentInNegInfty f) (hl : limInNegInfty f = ∅)
    (hneg : ∃ r, XREAL_0.isReal r ∧ ∀ g, g ∈ RELAT_1.dom f ∩ left_open_halfline r → FUNCT_1.apply f g <ᵉ (∅ : TarskiSet.{u})) :
    isDivergentInNegInftyToNegInfty (RFUNCT_1.pinv f) := by
  obtain ⟨r0, hr0R, hlt0⟩ := hneg
  refine th111 hf hc hl (fun r hrR => ?_) ⟨r0, hr0R, fun g hg => (hlt0 g hg).1⟩
  obtain ⟨M, hMR, hMr, hMr0⟩ := min_real hrR hr0R
  obtain ⟨g, hgR, hgM, hgd⟩ := hc.1 M hMR
  have hgin : g ∈ RELAT_1.dom f ∩ left_open_halfline r0 :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨hgd, (mem_left_open_halfline hr0R).mpr ⟨hgR, lt_of_lt_of_le_r hgR hMR hr0R hgM hMr0⟩⟩
  exact ⟨g, hgR, lt_of_lt_of_le_r hgR hMR hrR hgM hMr, hgd, (hlt0 g hgin).2⟩

end LIMFUNC1
