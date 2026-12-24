module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_1
public import MizarCCL.COMSEQ_2

/-!
# SEQ_2 — Convergent Sequences and the Limits of Sequences

Mizar Mathematical Library article `SEQ_2` (index 85).
Translates all 6 active definitions (`isBoundedAbove` / `def1`, `isBoundedBelow` / `def2`,
redefinitions `def3`, `def4`, `def6`, `lim` / `def7`; `def5` canceled in MML),
all 35 numbered theorems (`th1`–`th35`, 0 canceled), and all cluster registrations.
-/

@[expose] public section

namespace SEQ_2

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local postfix:80 "⁻¹ᶜ" => XCMPLX_0.inv
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Private helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) := NUMBERS.zero_mem_NAT

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  show (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.NAT
  rw [one_eq_succ_zero]
  exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := NUMBERS.NAT_sub_REAL ∅ zero_isNatural
private theorem zero_isExtReal : XXREAL_0.isExtReal (∅ : TarskiSet.{u}) := XREAL_0.real_isExtReal zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := NUMBERS.NAT_sub_REAL _ one_isNatural
private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := XREAL_0.real_isComplex zero_isReal
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := XREAL_0.real_isComplex one_isReal
private theorem real_isExtReal {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : XXREAL_0.isExtReal r :=
  XREAL_0.real_isExtReal hr
private theorem real_isComplex {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) : XCMPLX_0.isComplex r :=
  XREAL_0.real_isComplex hr
private theorem nat_isReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XREAL_0.isReal n :=
  NUMBERS.NAT_sub_REAL n hn
private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XXREAL_0.isExtReal n :=
  real_isExtReal (nat_isReal hn)
private theorem nat_isComplex {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) : XCMPLX_0.isComplex n :=
  real_isComplex (nat_isReal hn)
private theorem cabs_isReal (z : TarskiSet.{u}) : XREAL_0.isReal (COMPLEX1.cabs z) := COMPLEX1.cabs_isReal z
private theorem cabs_isComplex (z : TarskiSet.{u}) : XCMPLX_0.isComplex (COMPLEX1.cabs z) := real_isComplex (cabs_isReal z)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h0 => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by rw [one_eq_succ_zero]; exact ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0.symm ▸ hmem)

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  have h := XCMPLX_1.th17 ha ha
  have h0 : a -ᶜ a = ∅ := by rw [XCMPLX_0.def8]; exact XCMPLX_0.def6 ha
  rw [h0] at h
  have hneg0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ :=
    XCMPLX_1.th3 zero_isComplex (XCMPLX_0.neg_isComplex zero_isComplex) (XCMPLX_0.def6 zero_isComplex).symm
  rw [XCMPLX_0.def8, hneg0] at h; exact h.symm

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex ha]; exact add_zero_c ha

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : (∅ : TarskiSet.{u}) *ᶜ a = ∅ := by
  have h := XCMPLX_1.th8 ha zero_isComplex zero_isComplex
  rw [add_zero_c zero_isComplex, XCMPLX_0.mul_comm ha zero_isComplex] at h
  have hc := XCMPLX_0.mul_isComplex zero_isComplex ha
  have hsub : ((∅ : TarskiSet.{u}) *ᶜ a +ᶜ (∅ : TarskiSet.{u}) *ᶜ a) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ a) =
      ((∅ : TarskiSet.{u}) *ᶜ a) -ᶜ ((∅ : TarskiSet.{u}) *ᶜ a) := by rw [← h]
  rw [← XCMPLX_1.th26 hc hc, XCMPLX_0.def8, XCMPLX_0.def6 hc] at hsub
  exact hsub

private theorem lt_of_le_of_lt {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) hab hbc.1,
   fun heq => hbc.2 (XXREAL_0.th1 (real_isExtReal hb) (real_isExtReal hc) hbc.1 (heq ▸ hab))⟩

private theorem lt_of_lt_of_le {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) hab.1 hbc,
   fun heq => hab.2 (XXREAL_0.th1 (real_isExtReal ha) (real_isExtReal hb) hab.1 (heq.symm ▸ hbc))⟩

private theorem lt_trans {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_lt_of_le ha hb hc hab hbc.1

private theorem neg_lt_neg {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (h : a <ᵉ b) : (-ᶜ b) <ᵉ (-ᶜ a) := by
  refine ⟨(XREAL_1.th24 ha hb).mp h.1, fun heq => h.2 ?_⟩
  have h1 : -ᶜ (-ᶜ b) = -ᶜ (-ᶜ a) := congrArg XCMPLX_0.neg heq
  rw [XCMPLX_0.neg_involutive (real_isComplex hb), XCMPLX_0.neg_involutive (real_isComplex ha)] at h1
  exact h1.symm

private theorem realSeq_isComplexSeq {s : TarskiSet.{u}} (hs : SEQ_1.isRealSequence s) :
    COMSEQ_1.isComplexSequence s :=
  (COMSEQ_1.th1 hs.1.1).mpr ⟨SEQ_1.isRealSequence_dom hs, fun _ _ => SEQ_1.isRealSequence_apply_isComplex hs⟩

private theorem realValued_apply_isReal {f y : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f)
    (hfr : VALUED_0.isRealValued f) (hy : y ∈ RELAT_1.dom f) : XREAL_0.isReal (FUNCT_1.apply f y) :=
  hfr _ ((RELAT_1.rng_iff f _).mpr ⟨y, FUNCT_1.apply_spec hy⟩)

/-! ## Preliminaries (`th1`–`th2`) -/

/-- `SEQ_2:1` (`Th1`) — `-g < r ∧ r < g ↔ |r| < g`. -/
theorem th1 {g r : TarskiSet.{u}} (hg : XREAL_0.isReal g) (hr : XREAL_0.isReal r) :
    ((-ᶜ g) <ᵉ r ∧ r <ᵉ g) ↔ COMPLEX1.cabs r <ᵉ g := by
  have hne : ∀ h : COMPLEX1.cabs r = g, ¬ ((-ᶜ g) <ᵉ r ∧ r <ᵉ g) := fun heq ⟨h1, h2⟩ => by
    rcases XXREAL_0.le_connected zero_isExtReal (real_isExtReal hr) with hr0 | hr0
    · rw [COMPLEX1.th43 hr hr0] at heq; exact h2.2 heq
    · have hneg : COMPLEX1.cabs r = -ᶜ r := by
        rw [← COMPLEX1.th52 (real_isComplex hr)]
        have hnr0 : (∅ : TarskiSet.{u}) ≤ᵉ -ᶜ r := by
          have h := (XREAL_1.th24 hr zero_isReal).mp hr0
          have hneg0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ :=
            XCMPLX_1.th3 zero_isComplex (XCMPLX_0.neg_isComplex zero_isComplex) (XCMPLX_0.def6 zero_isComplex).symm
          rwa [hneg0] at h
        exact COMPLEX1.th43 (XREAL_0.neg_isReal hr) hnr0
      rw [hneg] at heq
      have hrg : -ᶜ g = r := by rw [← heq, XCMPLX_0.neg_involutive (real_isComplex hr)]
      exact h1.2 hrg
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(ABSVALUE.th5 hr hg).mp ⟨h1.1, h2.1⟩, fun heq => hne heq ⟨h1, h2⟩⟩
  · intro hlt
    have ⟨h1, h2⟩ := (ABSVALUE.th5 hr hg).mpr hlt.1
    refine ⟨⟨h1, fun heq => hlt.2 ?_⟩, ⟨h2, fun heq => hlt.2 ?_⟩⟩
    · have h0 : (∅ : TarskiSet.{u}) <ᵉ g :=
        lt_of_le_of_lt zero_isReal (cabs_isReal r) hg (COMPLEX1.th46 (real_isComplex hr)) hlt
      rw [← heq, COMPLEX1.th52 (real_isComplex hg), COMPLEX1.th43 hg h0.1]
    · have h0 : (∅ : TarskiSet.{u}) <ᵉ g :=
        lt_of_le_of_lt zero_isReal (cabs_isReal r) hg (COMPLEX1.th46 (real_isComplex hr)) hlt
      rw [heq, COMPLEX1.th43 hg h0.1]

/-- `SEQ_2:2` (`Th2`) — For `g ≠ 0` and `r ≠ 0`, `|g⁻¹ - r⁻¹| = |g - r| / (|g| * |r|)`. -/
theorem th2 {g r : TarskiSet.{u}} (hg : XREAL_0.isReal g) (hr : XREAL_0.isReal r)
    (hg0 : g ≠ ∅) (hr0 : r ≠ ∅) :
    COMPLEX1.cabs (g⁻¹ᶜ -ᶜ r⁻¹ᶜ) = COMPLEX1.cabs (g -ᶜ r) /ᶜ (COMPLEX1.cabs g *ᶜ COMPLEX1.cabs r) :=
  COMSEQ_2.th1 (real_isComplex hg) (real_isComplex hr) hg0 hr0

/-! ## Boundedness (`def1`–`def4`, registrations, `th3`–`th4`) -/

/-- `SEQ_2:def 1` — `f is bounded_above`. -/
def isBoundedAbove (f : TarskiSet.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ ∀ y, y ∈ RELAT_1.dom f → FUNCT_1.apply f y <ᵉ r

/-- `SEQ_2:def 2` — `f is bounded_below`. -/
def isBoundedBelow (f : TarskiSet.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ ∀ y, y ∈ RELAT_1.dom f → r <ᵉ FUNCT_1.apply f y

/-- `SEQ_2:def 3` — Redefinition of `isBoundedAbove` for `Real_Sequence`. -/
theorem def3 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    isBoundedAbove seq ↔ ∃ r, XREAL_0.isReal r ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n <ᵉ r := by
  unfold isBoundedAbove; rw [SEQ_1.isRealSequence_dom hs]

/-- `SEQ_2:def 4` — Redefinition of `isBoundedBelow` for `Real_Sequence`. -/
theorem def4 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    isBoundedBelow seq ↔ ∃ r, XREAL_0.isReal r ∧ ∀ n, n ∈ NUMBERS.NAT → r <ᵉ FUNCT_1.apply seq n := by
  unfold isBoundedBelow; rw [SEQ_1.isRealSequence_dom hs]

/-- `SEQ_2` registration: `bounded → bounded_above ∧ bounded_below` for real-valued functions. -/
theorem bounded_imp_boundedAbove_below {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfr : VALUED_0.isRealValued f) (hb : COMSEQ_2.isBounded f) :
    isBoundedAbove f ∧ isBoundedBelow f := by
  obtain ⟨r, hr, hbound⟩ := hb
  refine ⟨⟨r, hr, fun y hy => ?_⟩, ⟨-ᶜ COMPLEX1.cabs r, XREAL_0.neg_isReal (cabs_isReal r), fun y hy => ?_⟩⟩
  · have hfy := realValued_apply_isReal hf hfr hy
    exact lt_of_le_of_lt hfy (cabs_isReal _) hr (ABSVALUE.th4 hfy).2 (hbound y hy)
  · have hfy := realValued_apply_isReal hf hfr hy
    have h1 : (-ᶜ COMPLEX1.cabs r) ≤ᵉ (-ᶜ r) := (XREAL_1.th24 hr (cabs_isReal r)).mp (ABSVALUE.th4 hr).2
    have h2 : (-ᶜ r) <ᵉ (-ᶜ COMPLEX1.cabs (FUNCT_1.apply f y)) := neg_lt_neg (cabs_isReal _) hr (hbound y hy)
    have h3 : (-ᶜ COMPLEX1.cabs r) <ᵉ (-ᶜ COMPLEX1.cabs (FUNCT_1.apply f y)) :=
      lt_of_le_of_lt (XREAL_0.neg_isReal (cabs_isReal r)) (XREAL_0.neg_isReal hr) (XREAL_0.neg_isReal (cabs_isReal _)) h1 h2
    exact lt_of_lt_of_le (XREAL_0.neg_isReal (cabs_isReal r)) (XREAL_0.neg_isReal (cabs_isReal _)) hfy h3 (ABSVALUE.th4 hfy).1

/-- `SEQ_2` registration: `bounded_above ∧ bounded_below → bounded` for real-valued functions. -/
theorem boundedAbove_below_imp_bounded {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfr : VALUED_0.isRealValued f) (ha : isBoundedAbove f) (hb : isBoundedBelow f) :
    COMSEQ_2.isBounded f := by
  obtain ⟨r1, hr1, hba⟩ := ha
  obtain ⟨r2, hr2, hbb⟩ := hb
  let g := (COMPLEX1.cabs r1 +ᶜ COMPLEX1.cabs r2) +ᶜ FUNCT_3.one
  have h12 : XREAL_0.isReal (COMPLEX1.cabs r1 +ᶜ COMPLEX1.cabs r2) := XREAL_0.add_isReal (cabs_isReal r1) (cabs_isReal r2)
  have hg : XREAL_0.isReal g := XREAL_0.add_isReal h12 one_isReal
  refine ⟨g, hg, fun y hy => ?_⟩
  have hfy := realValued_apply_isReal hf hfr hy
  have hup : FUNCT_1.apply f y <ᵉ g := by
    have h1 := lt_of_lt_of_le hfy hr1 (cabs_isReal r1) (hba y hy) (ABSVALUE.th4 hr1).2
    have h2 : COMPLEX1.cabs r1 ≤ᵉ COMPLEX1.cabs r1 +ᶜ COMPLEX1.cabs r2 := by
      have h := (XREAL_1.th6 zero_isReal (cabs_isReal r2) (cabs_isReal r1)).mp (COMPLEX1.th46 (real_isComplex hr2))
      rw [zero_add_c (cabs_isComplex r1), XCMPLX_0.add_comm (cabs_isComplex r2) (cabs_isComplex r1)] at h
      exact h
    exact lt_trans hfy h12 hg (lt_of_lt_of_le hfy (cabs_isReal r1) h12 h1 h2) (XREAL_1.th29 one_isReal h12 zero_lt_one)
  have hlo : (-ᶜ g) <ᵉ FUNCT_1.apply f y := by
    have h1 := lt_of_le_of_lt (XREAL_0.neg_isReal (cabs_isReal r2)) hr2 hfy (ABSVALUE.th4 hr2).1 (hbb y hy)
    have h2 : COMPLEX1.cabs r2 <ᵉ g := by
      have h2a : COMPLEX1.cabs r2 ≤ᵉ COMPLEX1.cabs r1 +ᶜ COMPLEX1.cabs r2 := by
        have h := (XREAL_1.th6 zero_isReal (cabs_isReal r1) (cabs_isReal r2)).mp (COMPLEX1.th46 (real_isComplex hr1))
        rw [zero_add_c (cabs_isComplex r2)] at h; exact h
      exact lt_of_le_of_lt (cabs_isReal r2) h12 hg h2a (XREAL_1.th29 one_isReal h12 zero_lt_one)
    have h3 : (-ᶜ g) <ᵉ (-ᶜ COMPLEX1.cabs r2) := neg_lt_neg (cabs_isReal r2) hg h2
    exact lt_trans (XREAL_0.neg_isReal hg) (XREAL_0.neg_isReal (cabs_isReal r2)) hfy h3 h1
  exact (th1 hg hfy).mp ⟨hlo, hup⟩

/-- `SEQ_2` redefinition: `f is bounded ↔ f is bounded_above ∧ f is bounded_below`. -/
theorem bounded_iff_boundedAbove_below {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfr : VALUED_0.isRealValued f) :
    COMSEQ_2.isBounded f ↔ isBoundedAbove f ∧ isBoundedBelow f :=
  ⟨bounded_imp_boundedAbove_below hf hfr, fun ⟨ha, hb⟩ => boundedAbove_below_imp_bounded hf hfr ha hb⟩

/-- `SEQ_2:3` (`Th3`) — `seq is bounded ↔ ∃ r > 0, ∀ n ∈ NAT, |seq.n| < r`. -/
theorem th3 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    COMSEQ_2.isBounded seq ↔ ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ n, n ∈ NUMBERS.NAT → COMPLEX1.cabs (FUNCT_1.apply seq n) <ᵉ r :=
  COMSEQ_2.th8 (realSeq_isComplexSeq hs)

/-- `SEQ_2:4` (`Th4`) — For every `n ∈ NAT`, `∃ r > 0, ∀ m ≤ n, |seq.m| < r`. -/
theorem th4 {seq n : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hn : n ∈ NUMBERS.NAT) :
    ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ m, m ∈ NUMBERS.NAT → m ≤ᵉ n → COMPLEX1.cabs (FUNCT_1.apply seq m) <ᵉ r :=
  COMSEQ_2.th2 (realSeq_isComplexSeq hs) hn

/-! ## Convergent Real Sequences & Limit (`def6`, `def7`, registrations) -/

-- SEQ_2:def 5 is canceled in MML.

/-- `SEQ_2:def 6` — Redefinition of `isConvergent` for `Real_Sequence` (limit is real). -/
theorem def6 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) :
    COMSEQ_2.isConvergent seq ↔ ∃ g, XREAL_0.isReal g ∧
      ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ g) <ᵉ p := by
  constructor
  · rintro ⟨g, hg, hspec⟩
    have hg_real : XREAL_0.isReal g := by
      have him0 : COMPLEX1.Im g = ∅ := by
        apply Classical.byContradiction; intro hne
        have him_r := COMPLEX1.Im_mem_REAL hg
        have hp := cabs_isReal (COMPLEX1.Im g)
        have hp0 : (∅ : TarskiSet.{u}) <ᵉ COMPLEX1.cabs (COMPLEX1.Im g) :=
          (COMPLEX1.th47 (real_isComplex him_r)).mp hne
        obtain ⟨n, hn, hbound⟩ := hspec _ hp hp0
        have hlt := hbound n hn (XXREAL_0.le_refl (nat_isExtReal hn))
        have hsn_r := SEQ_1.isRealSequence_apply_isReal hs (n := n)
        have hsn_c := real_isComplex hsn_r
        have hsub_c := XCMPLX_0.sub_isComplex hsn_c hg
        have him_sub : COMPLEX1.Im (FUNCT_1.apply seq n -ᶜ g) = -ᶜ COMPLEX1.Im g := by
          rw [(COMPLEX1.th19 hsn_c hg).2, (COMPLEX1.def2 hsn_c).1 hsn_r, XCMPLX_0.def8, zero_add_c (XCMPLX_0.neg_isComplex (real_isComplex him_r))]
        have hge : COMPLEX1.cabs (COMPLEX1.Im g) ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply seq n -ᶜ g) := by
          have h79 := COMPLEX1.th79 (COMPLEX1.Im_mem_REAL hsub_c) (COMPLEX1.Re_mem_REAL hsub_c)
          rw [XCMPLX_0.add_comm (real_isComplex (SQUARE_1.sq_isReal (COMPLEX1.Im_mem_REAL hsub_c)))
              (real_isComplex (SQUARE_1.sq_isReal (COMPLEX1.Re_mem_REAL hsub_c)))] at h79
          change COMPLEX1.cabs (COMPLEX1.Im (FUNCT_1.apply seq n -ᶜ g)) ≤ᵉ
            COMPLEX1.cabs (FUNCT_1.apply seq n -ᶜ g) at h79
          rw [him_sub, COMPLEX1.th52 (real_isComplex him_r)] at h79
          exact h79
        exact (lt_of_le_of_lt hp (cabs_isReal _) hp hge hlt).2 rfl
      have h13 := COMPLEX1.th13 hg
      rw [him0, zero_mul_c XCMPLX_0.i_isComplex, add_zero_c (real_isComplex (COMPLEX1.Re_mem_REAL hg))] at h13
      rw [← h13]; exact COMPLEX1.Re_mem_REAL hg
    exact ⟨g, hg_real, hspec⟩
  · rintro ⟨g, hg, hspec⟩
    exact ⟨g, real_isComplex hg, hspec⟩

/-- `SEQ_2:def 7` — Limit `lim seq` of a convergent real sequence (coincides with `COMSEQ_2.lim`). -/
noncomputable def lim (seq : TarskiSet.{u}) : TarskiSet.{u} := COMSEQ_2.lim seq

theorem lim_isReal {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) : XREAL_0.isReal (lim seq) := by
  obtain ⟨g, hg, hspec⟩ := (def6 hs).mp hc
  have heq : g = lim seq := (COMSEQ_2.def6 (realSeq_isComplexSeq hs) hc (real_isComplex hg)).mpr hspec
  exact heq ▸ hg

/-- `SEQ_2:def 7` characterization. -/
theorem def7 {seq g : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) (hg : XREAL_0.isReal g) :
    g = lim seq ↔ ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply seq m -ᶜ g) <ᵉ p :=
  COMSEQ_2.def6 (realSeq_isComplexSeq hs) hc (real_isComplex hg)

/-- `SEQ_2` registration: every constant `Real_Sequence` is convergent. -/
theorem constant_isConvergent {seq g : TarskiSet.{u}} (hg : XREAL_0.isReal g)
    (hconst : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = g) : COMSEQ_2.isConvergent seq :=
  COMSEQ_2.th9 ⟨g, real_isComplex hg, hconst⟩

/-- `SEQ_2` registration: existence of a constant `Real_Sequence`. -/
theorem constant_realSequence_exists : ∃ s : TarskiSet.{u}, SEQ_1.isRealSequence s ∧ COMSEQ_2.isConvergent s := by
  let s := FUNCOP_1.mapsTo NUMBERS.NAT (∅ : TarskiSet.{u})
  have hs : SEQ_1.isRealSequence s := (SEQ_1.th1 (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT ∅)).mpr
    ⟨(FUNCOP_1.th13 _ _).1, fun x hx => by rw [FUNCOP_1.th7 hx]; exact zero_isReal⟩
  exact ⟨s, hs, constant_isConvergent zero_isReal (fun n hn => FUNCOP_1.th7 hn)⟩

/-! ## Limit Algebra for Real Sequences (`th5`–`th16`) -/

/-- `SEQ_2:5` (`Th5`) — `seq + seq9` is convergent. -/
theorem th5 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9) :
    COMSEQ_2.isConvergent (VALUED_1.fadd seq seq9) :=
  COMSEQ_2.add_isConvergent (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc hc9

/-- `SEQ_2:6` (`Th6`) — `lim (seq + seq9) = lim seq + lim seq9`. -/
theorem th6 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9) :
    lim (VALUED_1.fadd seq seq9) = lim seq +ᶜ lim seq9 :=
  COMSEQ_2.th14 (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc hc9

/-- `SEQ_2:7` (`Th7`) — `r (#) seq` is convergent. -/
theorem th7 {r seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) : COMSEQ_2.isConvergent (VALUED_1.smul r seq) :=
  COMSEQ_2.smul_isConvergent (real_isComplex hr) (realSeq_isComplexSeq hs) hc

/-- `SEQ_2:8` (`Th8`) — `lim (r (#) seq) = r * lim seq`. -/
theorem th8 {r seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : SEQ_1.isRealSequence seq)
    (hc : COMSEQ_2.isConvergent seq) : lim (VALUED_1.smul r seq) = r *ᶜ lim seq :=
  COMSEQ_2.th18 (real_isComplex hr) (realSeq_isComplexSeq hs) hc

/-- `SEQ_2:9` — `-seq` is convergent. -/
theorem th9 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq) :
    COMSEQ_2.isConvergent (VALUED_1.fneg seq) :=
  COMSEQ_2.neg_isConvergent (realSeq_isComplexSeq hs) hc

/-- `SEQ_2:10` (`Th10`) — `lim (-seq) = -(lim seq)`. -/
theorem th10 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq) :
    lim (VALUED_1.fneg seq) = -ᶜ lim seq :=
  COMSEQ_2.th22 (realSeq_isComplexSeq hs) hc

/-- `SEQ_2:11` (`Th11`) — `seq - seq9` is convergent. -/
theorem th11 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9) :
    COMSEQ_2.isConvergent (VALUED_1.fsub seq seq9) :=
  COMSEQ_2.sub_isConvergent (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc hc9

/-- `SEQ_2:12` (`Th12`) — `lim (seq - seq9) = lim seq - lim seq9`. -/
theorem th12 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9) :
    lim (VALUED_1.fsub seq seq9) = lim seq -ᶜ lim seq9 :=
  COMSEQ_2.th26 (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc hc9

/-- `SEQ_2:13` (`Th13`) — Every convergent real sequence is bounded. -/
theorem th13 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq) :
    COMSEQ_2.isBounded seq :=
  COMSEQ_2.convergent_isBounded (realSeq_isComplexSeq hs) hc

/-- `SEQ_2:14` (`Th14`) — `seq (#) seq9` is convergent. -/
theorem th14 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9) :
    COMSEQ_2.isConvergent (VALUED_1.fmul seq seq9) :=
  COMSEQ_2.mul_isConvergent (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc hc9

/-- `SEQ_2:15` (`Th15`) — `lim (seq (#) seq9) = lim seq * lim seq9`. -/
theorem th15 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9) :
    lim (VALUED_1.fmul seq seq9) = lim seq *ᶜ lim seq9 :=
  COMSEQ_2.th30 (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc hc9

/-- `SEQ_2:16` (`Th16`) — If `lim seq ≠ 0`, eventually `|lim seq| / 2 < |seq.m|`. -/
theorem th16 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : lim seq ≠ ∅) :
    ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
      COMPLEX1.cabs (lim seq) /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) <ᵉ COMPLEX1.cabs (FUNCT_1.apply seq m) :=
  COMSEQ_2.th33 (realSeq_isComplexSeq hs) hc hlim

/-! ## Order Preservation & Squeeze Theorem (`th17`–`th20`) -/

/-- `SEQ_2:17` (`Th17`) — If `seq` is convergent and `∀ n, 0 ≤ seq.n`, then `0 ≤ lim seq`. -/
theorem th17 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq)
    (hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply seq n) :
    (∅ : TarskiSet.{u}) ≤ᵉ lim seq := by
  have hlr := lim_isReal hs hc
  apply Classical.byContradiction; intro hnot
  rcases XXREAL_0.le_connected zero_isExtReal (real_isExtReal hlr) with hle | hge
  · exact hnot hle
  · have hlt : lim seq <ᵉ ∅ := ⟨hge, fun heq => hnot (heq.symm ▸ hge)⟩
    have hp : XREAL_0.isReal (-ᶜ lim seq) := XREAL_0.neg_isReal hlr
    have hp0 : (∅ : TarskiSet.{u}) <ᵉ -ᶜ lim seq := by
      have h := neg_lt_neg hlr zero_isReal hlt
      have hneg0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ :=
        XCMPLX_1.th3 zero_isComplex (XCMPLX_0.neg_isComplex zero_isComplex) (XCMPLX_0.def6 zero_isComplex).symm
      rwa [hneg0] at h
    obtain ⟨n, hn, hbound⟩ := COMSEQ_2.lim_spec hc (-ᶜ lim seq) hp hp0
    have hbn := hbound n hn (XXREAL_0.le_refl (nat_isExtReal hn))
    have hsn := SEQ_1.isRealSequence_apply_isReal hs (n := n)
    have h1 := ((th1 hp (XREAL_0.sub_isReal hsn hlr)).mpr hbn).2
    have h2 : (-ᶜ lim seq) ≤ᵉ FUNCT_1.apply seq n -ᶜ lim seq := by
      have h := (XREAL_1.th6 zero_isReal hsn (XREAL_0.neg_isReal hlr)).mp (hnn n hn)
      rw [zero_add_c (XCMPLX_0.neg_isComplex (real_isComplex hlr))] at h
      exact h
    exact (lt_of_le_of_lt hp (XREAL_0.sub_isReal hsn hlr) hp h2 h1).2 rfl

/-- `SEQ_2:18` — If `seq, seq9` are convergent and `∀ n, seq.n ≤ seq9.n`, then `lim seq ≤ lim seq9`. -/
theorem th18 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9)
    (hle : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq9 n) :
    lim seq ≤ᵉ lim seq9 := by
  have hsub_s : SEQ_1.isRealSequence (VALUED_1.fsub seq9 seq) := SEQ_1.fsub_isRealSequence hs9 hs
  have hsub_c := th11 hs9 hs hc9 hc
  have hnn : ∀ n, n ∈ NUMBERS.NAT → (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_1.apply (VALUED_1.fsub seq9 seq) n := fun n hn => by
    have hsn := SEQ_1.isRealSequence_apply_isReal hs (n := n)
    have hs9n := SEQ_1.isRealSequence_apply_isReal hs9 (n := n)
    have happ : FUNCT_1.apply (VALUED_1.fsub seq9 seq) n = FUNCT_1.apply seq9 n -ᶜ FUNCT_1.apply seq n := by
      rw [VALUED_1.fsub, VALUED_1.def1_apply (SEQ_1.isRealSequence_dom hsub_s ▸ hn)]
      rw [VALUED_1.fneg, VALUED_1.def5_apply (SEQ_1.isRealSequence_dom (SEQ_1.fneg_isRealSequence hs) ▸ hn),
          XCMPLX_1.th179 (real_isComplex hsn)]
      rfl
    rw [happ]
    have h := (XREAL_1.th6 hsn hs9n (XREAL_0.neg_isReal hsn)).mp (hle n hn)
    rw [XCMPLX_0.def6 (real_isComplex hsn)] at h
    exact h
  have h0 := th17 hsub_s hsub_c hnn
  rw [th12 hs9 hs hc9 hc] at h0
  have hlr := lim_isReal hs hc
  have hlr9 := lim_isReal hs9 hc9
  have h := (XREAL_1.th6 zero_isReal (XREAL_0.sub_isReal hlr9 hlr) hlr).mp h0
  rw [zero_add_c (real_isComplex hlr), ← XCMPLX_1.th27 (real_isComplex hlr9) (real_isComplex hlr)] at h
  exact h

private theorem squeeze_helper {seq seq1 seq9 : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9)
    (hsq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq1 n ∧ FUNCT_1.apply seq1 n ≤ᵉ FUNCT_1.apply seq9 n)
    (heq : lim seq = lim seq9) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply seq1 m -ᶜ lim seq) <ᵉ p := by
  have hlr := lim_isReal hs hc
  intro p hp hp0
  obtain ⟨n1, hn1, hb1⟩ := COMSEQ_2.lim_spec hc p hp hp0
  obtain ⟨n2, hn2, hb2⟩ := COMSEQ_2.lim_spec hc9 p hp hp0
  refine ⟨n1 +ᶜ n2, NAT_1.add_isNatural hn1 hn2, fun m hm hnm => ?_⟩
  have h1m := XXREAL_0.th2 (nat_isExtReal hn1) (nat_isExtReal (NAT_1.add_isNatural hn1 hn2))
    (nat_isExtReal hm) (NAT_1.th11 hn1 hn2) hnm
  have h2m := XXREAL_0.th2 (nat_isExtReal hn2) (nat_isExtReal (NAT_1.add_isNatural hn1 hn2))
    (nat_isExtReal hm) (by rw [XCMPLX_0.add_comm (nat_isComplex hn1) (nat_isComplex hn2)]; exact NAT_1.th11 hn2 hn1) hnm
  have hsm := SEQ_1.isRealSequence_apply_isReal hs (n := m)
  have hs1m := SEQ_1.isRealSequence_apply_isReal hs1 (n := m)
  have hs9m := SEQ_1.isRealSequence_apply_isReal hs9 (n := m)
  have hlo1 := ((th1 hp (XREAL_0.sub_isReal hsm hlr)).mpr (hb1 m hm h1m)).1
  have hup9 : FUNCT_1.apply seq9 m -ᶜ lim seq <ᵉ p := by
    have h := ((th1 hp (XREAL_0.sub_isReal hs9m (lim_isReal hs9 hc9))).mpr (hb2 m hm h2m)).2
    exact heq ▸ h
  have hle1 : FUNCT_1.apply seq m -ᶜ lim seq ≤ᵉ FUNCT_1.apply seq1 m -ᶜ lim seq :=
    (XREAL_1.th6 hsm hs1m (XREAL_0.neg_isReal hlr)).mp (hsq m hm).1
  have hle2 : FUNCT_1.apply seq1 m -ᶜ lim seq ≤ᵉ FUNCT_1.apply seq9 m -ᶜ lim seq :=
    (XREAL_1.th6 hs1m hs9m (XREAL_0.neg_isReal hlr)).mp (hsq m hm).2
  exact (th1 hp (XREAL_0.sub_isReal hs1m hlr)).mp
    ⟨lt_of_lt_of_le (XREAL_0.neg_isReal hp) (XREAL_0.sub_isReal hsm hlr) (XREAL_0.sub_isReal hs1m hlr) hlo1 hle1,
     lt_of_le_of_lt (XREAL_0.sub_isReal hs1m hlr) (XREAL_0.sub_isReal hs9m hlr) hp hle2 hup9⟩

/-- `SEQ_2:19` (`Th19`) — Squeeze theorem (convergence). -/
theorem th19 {seq seq1 seq9 : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9)
    (hsq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq1 n ∧ FUNCT_1.apply seq1 n ≤ᵉ FUNCT_1.apply seq9 n)
    (heq : lim seq = lim seq9) :
    COMSEQ_2.isConvergent seq1 :=
  ⟨lim seq, real_isComplex (lim_isReal hs hc), squeeze_helper hs hs1 hs9 hc hc9 hsq heq⟩

/-- `SEQ_2:20` — Squeeze theorem (limit). -/
theorem th20 {seq seq1 seq9 : TarskiSet.{u}}
    (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1) (hs9 : SEQ_1.isRealSequence seq9)
    (hc : COMSEQ_2.isConvergent seq) (hc9 : COMSEQ_2.isConvergent seq9)
    (hsq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≤ᵉ FUNCT_1.apply seq1 n ∧ FUNCT_1.apply seq1 n ≤ᵉ FUNCT_1.apply seq9 n)
    (heq : lim seq = lim seq9) :
    lim seq1 = lim seq :=
  ((def7 hs1 (th19 hs hs1 hs9 hc hc9 hsq heq) (lim_isReal hs hc)).mpr
    (squeeze_helper hs hs1 hs9 hc hc9 hsq heq)).symm

/-! ## Reciprocal, Quotient, and Zero × Bounded (`th21`–`th26`) -/

/-- `SEQ_2:21` (`Th21`) — `seq⁻¹` is convergent when `lim seq ≠ 0` and `seq` is non-zero. -/
theorem th21 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : lim seq ≠ ∅) (hnz : SEQ_1.isNonZero seq) : COMSEQ_2.isConvergent (VALUED_1.finv seq) :=
  COMSEQ_2.th34 (realSeq_isComplexSeq hs) hc hlim hnz

/-- `SEQ_2:22` (`Th22`) — `lim (seq⁻¹) = (lim seq)⁻¹`. -/
theorem th22 {seq : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hc : COMSEQ_2.isConvergent seq)
    (hlim : lim seq ≠ ∅) (hnz : SEQ_1.isNonZero seq) : lim (VALUED_1.finv seq) = (lim seq)⁻¹ᶜ :=
  COMSEQ_2.th35 (realSeq_isComplexSeq hs) hc hlim hnz

/-- `SEQ_2:23` — `seq9 /" seq` is convergent. -/
theorem th23 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc9 : COMSEQ_2.isConvergent seq9) (hc : COMSEQ_2.isConvergent seq)
    (hlim : lim seq ≠ ∅) (hnz : SEQ_1.isNonZero seq) : COMSEQ_2.isConvergent (VALUED_1.fdiv seq9 seq) :=
  COMSEQ_2.th38 (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc9 hc hlim hnz

/-- `SEQ_2:24` — `lim (seq9 /" seq) = lim seq9 / lim seq`. -/
theorem th24 {seq seq9 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs9 : SEQ_1.isRealSequence seq9)
    (hc9 : COMSEQ_2.isConvergent seq9) (hc : COMSEQ_2.isConvergent seq)
    (hlim : lim seq ≠ ∅) (hnz : SEQ_1.isNonZero seq) : lim (VALUED_1.fdiv seq9 seq) = lim seq9 /ᶜ lim seq :=
  COMSEQ_2.th39 (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs9) hc9 hc hlim hnz

/-- `SEQ_2:25` (`Th25`) — `seq` convergent to `0` and `seq1` bounded ⇒ `seq (#) seq1` is convergent. -/
theorem th25 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hc : COMSEQ_2.isConvergent seq) (hb : COMSEQ_2.isBounded seq1) (hlim : lim seq = ∅) :
    COMSEQ_2.isConvergent (VALUED_1.fmul seq seq1) :=
  COMSEQ_2.th42 (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs1) hc hb hlim

/-- `SEQ_2:26` — `seq` convergent to `0` and `seq1` bounded ⇒ `lim (seq (#) seq1) = 0`. -/
theorem th26 {seq seq1 : TarskiSet.{u}} (hs : SEQ_1.isRealSequence seq) (hs1 : SEQ_1.isRealSequence seq1)
    (hc : COMSEQ_2.isConvergent seq) (hb : COMSEQ_2.isBounded seq1) (hlim : lim seq = ∅) :
    lim (VALUED_1.fmul seq seq1) = ∅ :=
  COMSEQ_2.th43 (realSeq_isComplexSeq hs) (realSeq_isComplexSeq hs1) hc hb hlim

/-! ## Modulus of Convergent Complex Sequences (`th27`–`th35`) -/

private theorem cabs_sub_cabs_le {z1 z2 : TarskiSet.{u}}
    (hz1 : XCMPLX_0.isComplex z1) (hz2 : XCMPLX_0.isComplex z2) :
    COMPLEX1.cabs (COMPLEX1.cabs z1 -ᶜ COMPLEX1.cabs z2) ≤ᵉ COMPLEX1.cabs (z1 -ᶜ z2) := by
  refine (ABSVALUE.th5 (XREAL_0.sub_isReal (cabs_isReal z1) (cabs_isReal z2)) (cabs_isReal (z1 -ᶜ z2))).mp ⟨?_, COMPLEX1.th59 hz1 hz2⟩
  have h := COMPLEX1.th59 hz2 hz1
  rw [COMPLEX1.th60 hz2 hz1] at h
  have hneg := (XREAL_1.th24 (XREAL_0.sub_isReal (cabs_isReal z2) (cabs_isReal z1)) (cabs_isReal (z1 -ᶜ z2))).mp h
  rw [XCMPLX_1.th142 (cabs_isComplex z2) (cabs_isComplex z1)] at hneg
  exact hneg

private theorem fabs_lim_helper {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s)
    (hc : COMSEQ_2.isConvergent s) :
    ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply (VALUED_1.fabs s) m -ᶜ COMPLEX1.cabs (COMSEQ_2.lim s)) <ᵉ p := by
  intro p hp hp0
  obtain ⟨n, hn, hbound⟩ := COMSEQ_2.lim_spec hc p hp hp0
  refine ⟨n, hn, fun m hm hnm => ?_⟩
  rw [VALUED_1.th18]
  exact lt_of_le_of_lt (cabs_isReal _) (cabs_isReal _) hp
    (cabs_sub_cabs_le (COMSEQ_1.isComplexSequence_apply_isComplex hs) (COMSEQ_2.lim_isComplex hc))
    (hbound m hm hnm)

/-- `SEQ_2` registration: `s is convergent → |.s.| is convergent`. -/
theorem fabs_isConvergent {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s)
    (hc : COMSEQ_2.isConvergent s) : COMSEQ_2.isConvergent (VALUED_1.fabs s) :=
  ⟨COMPLEX1.cabs (COMSEQ_2.lim s), cabs_isComplex _, fabs_lim_helper hs hc⟩

/-- `SEQ_2:27` (`Th27`) — `s is convergent → lim |.s.| = |.lim s.|`. -/
theorem th27 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : COMSEQ_2.isConvergent s) :
    lim (VALUED_1.fabs s) = COMPLEX1.cabs (COMSEQ_2.lim s) :=
  ((def7 (COMSEQ_1.fabs_isRealSequence hs) (fabs_isConvergent hs hc) (cabs_isReal _)).mpr
    (fabs_lim_helper hs hc)).symm

/-- `SEQ_2:28` — `lim |.(s + s9).| = |.(lim s) + (lim s9).|`. -/
theorem th28 {s s9 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : COMSEQ_2.isConvergent s) (hc9 : COMSEQ_2.isConvergent s9) :
    lim (VALUED_1.fabs (VALUED_1.fadd s s9)) = COMPLEX1.cabs (COMSEQ_2.lim s +ᶜ COMSEQ_2.lim s9) := by
  rw [th27 (COMSEQ_1.fadd_isComplexSequence hs hs9) (COMSEQ_2.add_isConvergent hs hs9 hc hc9),
      COMSEQ_2.th14 hs hs9 hc hc9]

/-- `SEQ_2:29` — `lim |.(r (#) s).| = |.r.| * |.lim s.|`. -/
theorem th29 {r s : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hs : COMSEQ_1.isComplexSequence s)
    (hc : COMSEQ_2.isConvergent s) :
    lim (VALUED_1.fabs (VALUED_1.smul r s)) = COMPLEX1.cabs r *ᶜ COMPLEX1.cabs (COMSEQ_2.lim s) := by
  rw [th27 (COMSEQ_1.smul_isComplexSequence hr hs) (COMSEQ_2.smul_isConvergent hr hs hc),
      COMSEQ_2.th18 hr hs hc, COMPLEX1.th65 hr (COMSEQ_2.lim_isComplex hc)]

/-- `SEQ_2:30` — `lim |.-s.| = |.lim s.|`. -/
theorem th30 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : COMSEQ_2.isConvergent s) :
    lim (VALUED_1.fabs (VALUED_1.fneg s)) = COMPLEX1.cabs (COMSEQ_2.lim s) := by
  rw [th27 (COMSEQ_1.fneg_isComplexSequence hs) (COMSEQ_2.neg_isConvergent hs hc),
      COMSEQ_2.th22 hs hc, COMPLEX1.th52 (COMSEQ_2.lim_isComplex hc)]

/-- `SEQ_2:31` — `lim |.s - s9.| = |.(lim s) - (lim s9).|`. -/
theorem th31 {s s9 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : COMSEQ_2.isConvergent s) (hc9 : COMSEQ_2.isConvergent s9) :
    lim (VALUED_1.fabs (VALUED_1.fsub s s9)) = COMPLEX1.cabs (COMSEQ_2.lim s -ᶜ COMSEQ_2.lim s9) := by
  rw [th27 (COMSEQ_1.fsub_isComplexSequence hs hs9) (COMSEQ_2.sub_isConvergent hs hs9 hc hc9),
      COMSEQ_2.th26 hs hs9 hc hc9]

/-- `SEQ_2:32` — `lim |.s (#) s9.| = |.lim s.| * |.lim s9.|`. -/
theorem th32 {s s9 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc : COMSEQ_2.isConvergent s) (hc9 : COMSEQ_2.isConvergent s9) :
    lim (VALUED_1.fabs (VALUED_1.fmul s s9)) = COMPLEX1.cabs (COMSEQ_2.lim s) *ᶜ COMPLEX1.cabs (COMSEQ_2.lim s9) := by
  rw [th27 (COMSEQ_1.fmul_isComplexSequence hs hs9) (COMSEQ_2.mul_isConvergent hs hs9 hc hc9),
      COMSEQ_2.th30 hs hs9 hc hc9, COMPLEX1.th65 (COMSEQ_2.lim_isComplex hc) (COMSEQ_2.lim_isComplex hc9)]

/-- `SEQ_2:33` — `lim |.s⁻¹.| = (|.lim s.|)⁻¹`. -/
theorem th33 {s : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hc : COMSEQ_2.isConvergent s)
    (hlim : COMSEQ_2.lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    lim (VALUED_1.fabs (VALUED_1.finv s)) = (COMPLEX1.cabs (COMSEQ_2.lim s))⁻¹ᶜ := by
  rw [th27 (COMSEQ_1.finv_isComplexSequence hs) (COMSEQ_2.th34 hs hc hlim hnz),
      COMSEQ_2.th35 hs hc hlim hnz, COMPLEX1.th66 (COMSEQ_2.lim_isComplex hc)]

/-- `SEQ_2:34` — `lim |.(s9 /" s).| = |.lim s9.| / |.lim s.|`. -/
theorem th34 {s s9 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hs9 : COMSEQ_1.isComplexSequence s9)
    (hc9 : COMSEQ_2.isConvergent s9) (hc : COMSEQ_2.isConvergent s)
    (hlim : COMSEQ_2.lim s ≠ ∅) (hnz : COMSEQ_1.isNonZero s) :
    lim (VALUED_1.fabs (VALUED_1.fdiv s9 s)) = COMPLEX1.cabs (COMSEQ_2.lim s9) /ᶜ COMPLEX1.cabs (COMSEQ_2.lim s) := by
  rw [th27 (COMSEQ_1.fdiv_isComplexSequence hs9 hs) (COMSEQ_2.th38 hs hs9 hc9 hc hlim hnz),
      COMSEQ_2.th39 hs hs9 hc9 hc hlim hnz, ← COMPLEX1.th67 (COMSEQ_2.lim_isComplex hc9) (COMSEQ_2.lim_isComplex hc)]

/-- `SEQ_2:35` — `s` convergent to `0` and `s1` bounded ⇒ `lim |.s (#) s1.| = 0`. -/
theorem th35 {s s1 : TarskiSet.{u}} (hs : COMSEQ_1.isComplexSequence s) (hs1 : COMSEQ_1.isComplexSequence s1)
    (hc : COMSEQ_2.isConvergent s) (hb : COMSEQ_2.isBounded s1) (hlim : COMSEQ_2.lim s = ∅) :
    lim (VALUED_1.fabs (VALUED_1.fmul s s1)) = ∅ := by
  rw [th27 (COMSEQ_1.fmul_isComplexSequence hs hs1) (COMSEQ_2.th42 hs hs1 hc hb hlim),
      COMSEQ_2.th43 hs hs1 hc hb hlim, COMPLEX1.th44]

end SEQ_2
