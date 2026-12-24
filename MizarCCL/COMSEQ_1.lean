module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.COMPLEX1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.SEQ_1

@[expose] public section

/-!
# COMSEQ_1: Complex Sequences and Basic Operations on Them

Translation of Mizar MML article `COMSEQ_1` (index 81 in `mizarccl_translation_order.yaml`)
into pure `TarskiSet` Lean 4.

## Coverage
- Mode `isComplexSequence` (`Complex_Sequence`, synonym for `sequence of COMPLEX`).
- Synonym `isNonZero` (same as `SEQ_1.isNonZero`: `0 ∉ rng f`).
- Cluster registration `nonZero_complexSequence_exists`.
- Scheme `sch_ExComplexSeq`.
- All 49 non-canceled theorems `th1`–`th50` (`th28` is `canceled` in MML `COMSEQ_1`).
-/

namespace COMSEQ_1

open TarskiSet TARSKI

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local postfix:80 "⁻¹ᶜ" => XCMPLX_0.inv

/-! ## Local helpers -/

private theorem eq_of_sub {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  XBOOLE_0.def10.mpr ⟨h1, h2⟩

private theorem subset_refl (A : TarskiSet.{u}) : A ⊆ A := fun _ hx => hx

private theorem COMPLEX_nonempty : (NUMBERS.COMPLEX : TarskiSet.{u}) ≠ ∅ := fun h0 => by
  have hmem : (∅ : TarskiSet.{u}) ∈ NUMBERS.COMPLEX := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  rw [h0] at hmem
  exact (XBOOLE_0.empty_iff ∅).mp hmem

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL FUNCT_3.one (by
    rw [one_eq_succ_zero]
    exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1))

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := fun h0 => by
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := one_eq_succ_zero ▸ ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0 ▸ hmem)

private theorem neg_one_isComplex : XCMPLX_0.isComplex (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XCMPLX_0.neg_isComplex one_isComplex

private theorem mul_one_right {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    c *ᶜ FUNCT_3.one = c := by
  rw [XCMPLX_0.mul_comm hc one_isComplex, ← XCMPLX_0.neg_involutive one_isComplex,
      ← XCMPLX_1.th179 neg_one_isComplex, ← XCMPLX_1.th4 neg_one_isComplex neg_one_isComplex hc,
      XCMPLX_1.th179 hc, XCMPLX_1.th179 (XCMPLX_0.neg_isComplex hc), XCMPLX_0.neg_involutive hc]

private theorem apply_mem_rng {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩

/-! ## Mode `Complex_Sequence`, `isNonZero`, Scheme, Registration, `Th1`–`Th6` -/

/-- `COMSEQ_1` — Mode `Complex_Sequence`: a `sequence of COMPLEX` (`Function of NAT, COMPLEX`). -/
def isComplexSequence (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f NUMBERS.NAT NUMBERS.COMPLEX

/-- `COMSEQ_1` — Synonym `f is non-zero` (`0 ∉ rng f`). -/
def isNonZero (f : TarskiSet.{u}) : Prop :=
  SEQ_1.isNonZero f

theorem isComplexSequence_dom {f : TarskiSet.{u}} (hf : isComplexSequence f) :
    RELAT_1.dom f = NUMBERS.NAT := hf.2.1 COMPLEX_nonempty

theorem isComplexSequence_rng {f : TarskiSet.{u}} (hf : isComplexSequence f) :
    RELAT_1.rng f ⊆ NUMBERS.COMPLEX :=
  fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.apply_spec hx))).2

theorem isComplexSequence_isComplexValued {f : TarskiSet.{u}} (hf : isComplexSequence f) :
    VALUED_0.isComplexValued f := isComplexSequence_rng hf

theorem isComplexSequence_apply_isComplex {f n : TarskiSet.{u}} (hf : isComplexSequence f) :
    XCMPLX_0.isComplex (FUNCT_1.apply f n) :=
  (VALUED_0.th7 hf.1.1).mp (isComplexSequence_isComplexValued hf) n

/-- `COMSEQ_1:1` (`Th1`) — `f is Complex_Sequence ↔ dom f = NAT ∧ ∀ x ∈ NAT, f.x ∈ COMPLEX`. -/
theorem th1 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isComplexSequence f ↔ RELAT_1.dom f = NUMBERS.NAT ∧ ∀ x, x ∈ NUMBERS.NAT → XCMPLX_0.isComplex (FUNCT_1.apply f x) := by
  constructor
  · intro h
    exact ⟨isComplexSequence_dom h, fun _ _ => isComplexSequence_apply_isComplex h⟩
  · rintro ⟨hdom, hcmplx⟩
    have hrng : RELAT_1.rng f ⊆ NUMBERS.COMPLEX := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
      exact hcmplx x (hdom ▸ hx)
    exact ⟨⟨hf, RELSET_1.th4 hf.1 (fun _ hx => hdom ▸ hx) hrng⟩,
      ⟨fun _ => hdom, fun h => (COMPLEX_nonempty h).elim⟩⟩

/-- `COMSEQ_1:2` (`Th2`) — `f is Complex_Sequence ↔ dom f = NAT ∧ ∀ n ∈ NAT, f.n ∈ COMPLEX`. -/
theorem th2 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isComplexSequence f ↔ RELAT_1.dom f = NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XCMPLX_0.isComplex (FUNCT_1.apply f n) :=
  th1 hf

/-- `COMSEQ_1:sch 1` (`ExComplexSeq`) — Existence of a `Complex_Sequence` given `F : set → complex`. -/
theorem sch_ExComplexSeq (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ n, n ∈ NUMBERS.NAT → XCMPLX_0.isComplex (F n)) :
    ∃ seq : TarskiSet.{u}, isComplexSequence seq ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = F n := by
  refine ⟨VALUED_1.mkFun NUMBERS.NAT F, ?_, fun n hn => VALUED_1.mkFun_apply hn⟩
  exact (th1 (VALUED_1.mkFun_isFunction NUMBERS.NAT F)).mpr
    ⟨VALUED_1.mkFun_dom _ _, fun x hx => by rw [VALUED_1.mkFun_apply hx]; exact hF x hx⟩

/-- `COMSEQ_1` registration — Existence of a `non-zero Complex_Sequence`. -/
theorem nonZero_complexSequence_exists :
    ∃ seq : TarskiSet.{u}, isComplexSequence seq ∧ isNonZero seq := by
  refine ⟨FUNCOP_1.mapsTo NUMBERS.NAT FUNCT_3.one, ?_, ?_⟩
  · have hf := FUNCOP_1.mapsTo_isFunction NUMBERS.NAT FUNCT_3.one
    exact (th1 hf).mpr ⟨(FUNCOP_1.th13 _ _).1, fun x hx => by rw [FUNCOP_1.th7 hx]; exact one_isComplex⟩
  · intro h0
    have h1 := (FUNCOP_1.th13 NUMBERS.NAT FUNCT_3.one).2 ∅ h0
    exact one_ne_zero ((TARSKI.def1 _ _).mp h1).symm

/-- `COMSEQ_1:3` (`Th3`) — `seq is non-zero ↔ ∀ x ∈ NAT, seq.x ≠ 0`. -/
theorem th3 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) :
    isNonZero seq ↔ ∀ x, x ∈ NUMBERS.NAT → FUNCT_1.apply seq x ≠ ∅ := by
  constructor
  · intro hnz x hx h0
    exact hnz (h0 ▸ apply_mem_rng hs.1.1 (isComplexSequence_dom hs ▸ hx))
  · intro hall h0
    obtain ⟨x, hx, heq⟩ := (FUNCT_1.def3 hs.1.1.2).mp h0
    exact hall x (isComplexSequence_dom hs ▸ hx) heq.symm

/-- `COMSEQ_1:4` (`Th4`) — `seq is non-zero ↔ ∀ n ∈ NAT, seq.n ≠ 0`. -/
theorem th4 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) :
    isNonZero seq ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≠ ∅ :=
  th3 hs

/-- `COMSEQ_1:5` (`Th5`) — For `non-zero Complex_Sequence`, `rng seq ⊆ COMPLEX \ {0}`. -/
theorem th5 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) (hnz : isNonZero seq) :
    RELAT_1.rng seq ⊆ NUMBERS.COMPLEX \ TARSKI.singleton (∅ : TarskiSet.{u}) := fun y hy =>
  (XBOOLE_0.def5 _ _ y).mpr ⟨isComplexSequence_rng hs y hy, fun hy0 => hnz (by rw [← (TARSKI.def1 _ y).mp hy0]; exact hy)⟩

/-- `COMSEQ_1:6` (`Th6`) — For every complex `r`, there exists `seq : Complex_Sequence` with `rng seq = {r}`. -/
theorem th6 {r : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) :
    ∃ seq : TarskiSet.{u}, isComplexSequence seq ∧ RELAT_1.rng seq = TARSKI.singleton r := by
  refine ⟨FUNCOP_1.mapsTo NUMBERS.NAT r, ?_, ?_⟩
  · have hf := FUNCOP_1.mapsTo_isFunction NUMBERS.NAT r
    exact (th1 hf).mpr ⟨(FUNCOP_1.th13 _ _).1, fun x hx => by rw [FUNCOP_1.th7 hx]; exact hr⟩
  · apply eq_of_sub (FUNCOP_1.th13 _ _).2
    intro y hy
    rw [(TARSKI.def1 _ y).mp hy]
    have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCOP_1.mapsTo NUMBERS.NAT r) := by
      rw [(FUNCOP_1.th13 _ _).1]; exact NUMBERS.zero_mem_NAT
    have hval : FUNCT_1.apply (FUNCOP_1.mapsTo NUMBERS.NAT r) ∅ = r := FUNCOP_1.th7 NUMBERS.zero_mem_NAT
    have hmem := apply_mem_rng (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT r) h0
    rw [hval] at hmem; exact hmem

/-! ## Closure of `Complex_Sequence` under `VALUED_1` operations & extensionality -/

theorem seq_eq_iff {s1 s2 : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2) :
    s1 = s2 ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = FUNCT_1.apply s2 n := by
  constructor
  · rintro rfl _ _; rfl
  · intro hall
    exact FUNCT_1.th2 h1.1.1 h2.1.1 ((isComplexSequence_dom h1).trans (isComplexSequence_dom h2).symm)
      (fun n hn => hall n (isComplexSequence_dom h1 ▸ hn))

theorem fadd_isComplexSequence {s1 s2 : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2) :
    isComplexSequence (VALUED_1.fadd s1 s2) := by
  have hdom : RELAT_1.dom (VALUED_1.fadd s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def1_dom, isComplexSequence_dom h1, isComplexSequence_dom h2]
    exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)
  exact (th1 (VALUED_1.fadd_isFunction s1 s2)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def1_apply (hdom ▸ hn)]
      exact XCMPLX_0.add_isComplex (isComplexSequence_apply_isComplex h1) (isComplexSequence_apply_isComplex h2)⟩

theorem fmul_isComplexSequence {s1 s2 : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2) :
    isComplexSequence (VALUED_1.fmul s1 s2) := by
  have hdom : RELAT_1.dom (VALUED_1.fmul s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def4_dom, isComplexSequence_dom h1, isComplexSequence_dom h2]
    exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)
  exact (th1 (VALUED_1.fmul_isFunction s1 s2)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def4_apply (hdom ▸ hn)]
      exact XCMPLX_0.mul_isComplex (isComplexSequence_apply_isComplex h1) (isComplexSequence_apply_isComplex h2)⟩

theorem smul_isComplexSequence {r s : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hs : isComplexSequence s) :
    isComplexSequence (VALUED_1.smul r s) := by
  have hdom : RELAT_1.dom (VALUED_1.smul r s) = NUMBERS.NAT := by
    rw [VALUED_1.def5_dom, isComplexSequence_dom hs]
  exact (th1 (VALUED_1.smul_isFunction r s)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def5_apply (hdom ▸ hn)]
      exact XCMPLX_0.mul_isComplex hr (isComplexSequence_apply_isComplex hs)⟩

theorem fneg_isComplexSequence {s : TarskiSet.{u}} (hs : isComplexSequence s) :
    isComplexSequence (VALUED_1.fneg s) :=
  smul_isComplexSequence neg_one_isComplex hs

theorem finv_isComplexSequence {s : TarskiSet.{u}} (hs : isComplexSequence s) :
    isComplexSequence (VALUED_1.finv s) := by
  have hdom : RELAT_1.dom (VALUED_1.finv s) = NUMBERS.NAT := by
    rw [VALUED_1.def7_dom, isComplexSequence_dom hs]
  exact (th1 (VALUED_1.finv_isFunction s)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def7_apply (hdom ▸ hn)]
      exact XCMPLX_0.inv_isComplex (isComplexSequence_apply_isComplex hs)⟩

theorem fsub_isComplexSequence {s1 s2 : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2) :
    isComplexSequence (VALUED_1.fsub s1 s2) :=
  fadd_isComplexSequence h1 (fneg_isComplexSequence h2)

theorem fdiv_isComplexSequence {s1 s2 : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2) :
    isComplexSequence (VALUED_1.fdiv s1 s2) :=
  fmul_isComplexSequence h1 (finv_isComplexSequence h2)

theorem fabs_isRealSequence {s : TarskiSet.{u}} (hs : isComplexSequence s) :
    SEQ_1.isRealSequence (VALUED_1.fabs s) := by
  have hdom : RELAT_1.dom (VALUED_1.fabs s) = NUMBERS.NAT := by
    rw [VALUED_1.def11_dom, isComplexSequence_dom hs]
  exact (SEQ_1.th1 (VALUED_1.fabs_isFunction s)).mpr
    ⟨hdom, fun n _ => by rw [VALUED_1.th18]; exact COMPLEX1.cabs_isReal _⟩

theorem fabs_isComplexSequence {s : TarskiSet.{u}} (hs : isComplexSequence s) :
    isComplexSequence (VALUED_1.fabs s) := by
  have hr := fabs_isRealSequence hs
  exact (th1 (VALUED_1.fabs_isFunction s)).mpr
    ⟨SEQ_1.isRealSequence_dom hr, fun _ _ => SEQ_1.isRealSequence_apply_isComplex hr⟩

private theorem fadd_apply {s1 s2 n : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fadd s1 s2) n = FUNCT_1.apply s1 n +ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def1_apply (isComplexSequence_dom (fadd_isComplexSequence h1 h2) ▸ hn)

private theorem fmul_apply {s1 s2 n : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fmul s1 s2) n = FUNCT_1.apply s1 n *ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def4_apply (isComplexSequence_dom (fmul_isComplexSequence h1 h2) ▸ hn)

private theorem smul_apply {r s n : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hs : isComplexSequence s)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.smul r s) n = r *ᶜ FUNCT_1.apply s n :=
  VALUED_1.def5_apply (isComplexSequence_dom (smul_isComplexSequence hr hs) ▸ hn)

private theorem fneg_apply {s n : TarskiSet.{u}} (hs : isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fneg s) n = -ᶜ (FUNCT_1.apply s n) := by
  rw [VALUED_1.fneg, smul_apply neg_one_isComplex hs hn]
  exact XCMPLX_1.th179 (isComplexSequence_apply_isComplex hs)

private theorem fsub_apply {s1 s2 n : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fsub s1 s2) n = FUNCT_1.apply s1 n -ᶜ FUNCT_1.apply s2 n := by
  rw [VALUED_1.fsub, fadd_apply h1 (fneg_isComplexSequence h2) hn, fneg_apply h2 hn]
  rfl

private theorem finv_apply {s n : TarskiSet.{u}} (hs : isComplexSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.finv s) n = (FUNCT_1.apply s n)⁻¹ᶜ :=
  VALUED_1.def7_apply (isComplexSequence_dom (finv_isComplexSequence hs) ▸ hn)

private theorem fdiv_apply {s1 s2 n : TarskiSet.{u}} (h1 : isComplexSequence s1) (h2 : isComplexSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fdiv s1 s2) n = FUNCT_1.apply s1 n /ᶜ FUNCT_1.apply s2 n := by
  rw [VALUED_1.fdiv, fmul_apply h1 (finv_isComplexSequence h2) hn, finv_apply h2 hn]
  rfl

private theorem fabs_apply (s n : TarskiSet.{u}) :
    FUNCT_1.apply (VALUED_1.fabs s) n = COMPLEX1.cabs (FUNCT_1.apply s n) :=
  VALUED_1.th18 s n

/-! ## Basic Operations on Complex Sequences (`Th7`–`Th50`) -/

/-- `COMSEQ_1:7` (`Th7`) — `(seq1 + seq2) + seq3 = seq1 + (seq2 + seq3)`. -/
theorem th7 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fadd (VALUED_1.fadd seq1 seq2) seq3 = VALUED_1.fadd seq1 (VALUED_1.fadd seq2 seq3) := by
  refine (seq_eq_iff (fadd_isComplexSequence (fadd_isComplexSequence h1 h2) h3)
    (fadd_isComplexSequence h1 (fadd_isComplexSequence h2 h3))).mpr fun n hn => ?_
  rw [fadd_apply (fadd_isComplexSequence h1 h2) h3 hn, fadd_apply h1 h2 hn,
      fadd_apply h1 (fadd_isComplexSequence h2 h3) hn, fadd_apply h2 h3 hn]
  exact (XCMPLX_1.th1 (isComplexSequence_apply_isComplex h1)
    (isComplexSequence_apply_isComplex h2) (isComplexSequence_apply_isComplex h3)).symm

/-- `COMSEQ_1:8` (`Th8`) — `(seq1 (#) seq2) (#) seq3 = seq1 (#) (seq2 (#) seq3)`. -/
theorem th8 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fmul (VALUED_1.fmul seq1 seq2) seq3 = VALUED_1.fmul seq1 (VALUED_1.fmul seq2 seq3) := by
  refine (seq_eq_iff (fmul_isComplexSequence (fmul_isComplexSequence h1 h2) h3)
    (fmul_isComplexSequence h1 (fmul_isComplexSequence h2 h3))).mpr fun n hn => ?_
  rw [fmul_apply (fmul_isComplexSequence h1 h2) h3 hn, fmul_apply h1 h2 hn,
      fmul_apply h1 (fmul_isComplexSequence h2 h3) hn, fmul_apply h2 h3 hn]
  exact (XCMPLX_1.th4 (isComplexSequence_apply_isComplex h1)
    (isComplexSequence_apply_isComplex h2) (isComplexSequence_apply_isComplex h3)).symm

/-- `COMSEQ_1:9` (`Th9`) — `(seq1 + seq2) (#) seq3 = seq1 (#) seq3 + seq2 (#) seq3`. -/
theorem th9 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fmul (VALUED_1.fadd seq1 seq2) seq3 =
      VALUED_1.fadd (VALUED_1.fmul seq1 seq3) (VALUED_1.fmul seq2 seq3) := by
  refine (seq_eq_iff (fmul_isComplexSequence (fadd_isComplexSequence h1 h2) h3)
    (fadd_isComplexSequence (fmul_isComplexSequence h1 h3) (fmul_isComplexSequence h2 h3))).mpr fun n hn => ?_
  rw [fmul_apply (fadd_isComplexSequence h1 h2) h3 hn, fadd_apply h1 h2 hn,
      fadd_apply (fmul_isComplexSequence h1 h3) (fmul_isComplexSequence h2 h3) hn,
      fmul_apply h1 h3 hn, fmul_apply h2 h3 hn]
  have c1 := isComplexSequence_apply_isComplex (n := n) h1
  have c2 := isComplexSequence_apply_isComplex (n := n) h2
  have c3 := isComplexSequence_apply_isComplex (n := n) h3
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex c1 c2) c3,
      XCMPLX_1.th8 c3 c1 c2, XCMPLX_0.mul_comm c3 c1, XCMPLX_0.mul_comm c3 c2]

/-- `COMSEQ_1:10` (`Th10`) — `seq3 (#) (seq1 + seq2) = seq3 (#) seq1 + seq3 (#) seq2`. -/
theorem th10 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fmul seq3 (VALUED_1.fadd seq1 seq2) =
      VALUED_1.fadd (VALUED_1.fmul seq3 seq1) (VALUED_1.fmul seq3 seq2) := by
  refine (seq_eq_iff (fmul_isComplexSequence h3 (fadd_isComplexSequence h1 h2))
    (fadd_isComplexSequence (fmul_isComplexSequence h3 h1) (fmul_isComplexSequence h3 h2))).mpr fun n hn => ?_
  rw [fmul_apply h3 (fadd_isComplexSequence h1 h2) hn, fadd_apply h1 h2 hn,
      fadd_apply (fmul_isComplexSequence h3 h1) (fmul_isComplexSequence h3 h2) hn,
      fmul_apply h3 h1 hn, fmul_apply h3 h2 hn]
  exact XCMPLX_1.th8 (isComplexSequence_apply_isComplex h3)
    (isComplexSequence_apply_isComplex h1) (isComplexSequence_apply_isComplex h2)

/-- `COMSEQ_1:11` (`Th11`) — `-seq = (-1) (#) seq`. -/
theorem th11 (seq : TarskiSet.{u}) :
    VALUED_1.fneg seq = VALUED_1.smul (-ᶜ FUNCT_3.one) seq := rfl

/-- `COMSEQ_1:12` (`Th12`) — `r (#) (seq1 (#) seq2) = (r (#) seq1) (#) seq2`. -/
theorem th12 {r seq1 seq2 : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.smul r (VALUED_1.fmul seq1 seq2) = VALUED_1.fmul (VALUED_1.smul r seq1) seq2 := by
  refine (seq_eq_iff (smul_isComplexSequence hr (fmul_isComplexSequence h1 h2))
    (fmul_isComplexSequence (smul_isComplexSequence hr h1) h2)).mpr fun n hn => ?_
  rw [smul_apply hr (fmul_isComplexSequence h1 h2) hn, fmul_apply h1 h2 hn,
      fmul_apply (smul_isComplexSequence hr h1) h2 hn, smul_apply hr h1 hn]
  exact XCMPLX_1.th4 hr (isComplexSequence_apply_isComplex h1) (isComplexSequence_apply_isComplex h2)

/-- `COMSEQ_1:13` (`Th13`) — `r (#) (seq1 (#) seq2) = seq1 (#) (r (#) seq2)`. -/
theorem th13 {r seq1 seq2 : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.smul r (VALUED_1.fmul seq1 seq2) = VALUED_1.fmul seq1 (VALUED_1.smul r seq2) := by
  refine (seq_eq_iff (smul_isComplexSequence hr (fmul_isComplexSequence h1 h2))
    (fmul_isComplexSequence h1 (smul_isComplexSequence hr h2))).mpr fun n hn => ?_
  rw [smul_apply hr (fmul_isComplexSequence h1 h2) hn, fmul_apply h1 h2 hn,
      fmul_apply h1 (smul_isComplexSequence hr h2) hn, smul_apply hr h2 hn]
  have c1 := isComplexSequence_apply_isComplex (n := n) h1
  have c2 := isComplexSequence_apply_isComplex (n := n) h2
  rw [XCMPLX_1.th4 hr c1 c2, XCMPLX_0.mul_comm hr c1, ← XCMPLX_1.th4 c1 hr c2]

/-- `COMSEQ_1:14` (`Th14`) — `(seq1 - seq2) (#) seq3 = seq1 (#) seq3 - seq2 (#) seq3`. -/
theorem th14 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fmul (VALUED_1.fsub seq1 seq2) seq3 =
      VALUED_1.fsub (VALUED_1.fmul seq1 seq3) (VALUED_1.fmul seq2 seq3) := by
  rw [VALUED_1.fsub, th9 h1 (fneg_isComplexSequence h2) h3, VALUED_1.fsub, th11, ← th12 neg_one_isComplex h2 h3, ← th11]

/-- `COMSEQ_1:15` (`Th15`) — `seq3 (#) seq1 - seq3 (#) seq2 = seq3 (#) (seq1 - seq2)`. -/
theorem th15 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fsub (VALUED_1.fmul seq3 seq1) (VALUED_1.fmul seq3 seq2) =
      VALUED_1.fmul seq3 (VALUED_1.fsub seq1 seq2) := by
  rw [VALUED_1.fsub, VALUED_1.fsub, th10 h1 (fneg_isComplexSequence h2) h3]
  have hneg : VALUED_1.fmul seq3 (VALUED_1.fneg seq2) = VALUED_1.fneg (VALUED_1.fmul seq3 seq2) := by
    rw [th11, ← th13 neg_one_isComplex h3 h2, ← th11]
  rw [hneg]

/-- `COMSEQ_1:16` (`Th16`) — `r (#) (seq1 + seq2) = r (#) seq1 + r (#) seq2`. -/
theorem th16 {r seq1 seq2 : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.smul r (VALUED_1.fadd seq1 seq2) =
      VALUED_1.fadd (VALUED_1.smul r seq1) (VALUED_1.smul r seq2) := by
  refine (seq_eq_iff (smul_isComplexSequence hr (fadd_isComplexSequence h1 h2))
    (fadd_isComplexSequence (smul_isComplexSequence hr h1) (smul_isComplexSequence hr h2))).mpr fun n hn => ?_
  rw [smul_apply hr (fadd_isComplexSequence h1 h2) hn, fadd_apply h1 h2 hn,
      fadd_apply (smul_isComplexSequence hr h1) (smul_isComplexSequence hr h2) hn,
      smul_apply hr h1 hn, smul_apply hr h2 hn]
  exact XCMPLX_1.th8 hr (isComplexSequence_apply_isComplex h1) (isComplexSequence_apply_isComplex h2)

/-- `COMSEQ_1:17` (`Th17`) — `(r * p) (#) seq = r (#) (p (#) seq)`. -/
theorem th17 {r p seq : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hp : XCMPLX_0.isComplex p)
    (hs : isComplexSequence seq) :
    VALUED_1.smul (r *ᶜ p) seq = VALUED_1.smul r (VALUED_1.smul p seq) := by
  refine (seq_eq_iff (smul_isComplexSequence (XCMPLX_0.mul_isComplex hr hp) hs)
    (smul_isComplexSequence hr (smul_isComplexSequence hp hs))).mpr fun n hn => ?_
  rw [smul_apply (XCMPLX_0.mul_isComplex hr hp) hs hn,
      smul_apply hr (smul_isComplexSequence hp hs) hn, smul_apply hp hs hn]
  exact (XCMPLX_1.th4 hr hp (isComplexSequence_apply_isComplex hs)).symm

/-- `COMSEQ_1:18` (`Th18`) — `r (#) (seq1 - seq2) = r (#) seq1 - r (#) seq2`. -/
theorem th18 {r seq1 seq2 : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.smul r (VALUED_1.fsub seq1 seq2) =
      VALUED_1.fsub (VALUED_1.smul r seq1) (VALUED_1.smul r seq2) := by
  rw [VALUED_1.fsub, th16 hr h1 (fneg_isComplexSequence h2), VALUED_1.fsub, th11,
      ← th17 hr neg_one_isComplex h2, XCMPLX_0.mul_comm hr neg_one_isComplex,
      th17 neg_one_isComplex hr h2, ← th11]

/-- `COMSEQ_1:19` (`Th19`) — `r (#) (seq1 /" seq) = (r (#) seq1) /" seq`. -/
theorem th19 {r seq1 seq : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r)
    (h1 : isComplexSequence seq1) (hs : isComplexSequence seq) :
    VALUED_1.smul r (VALUED_1.fdiv seq1 seq) = VALUED_1.fdiv (VALUED_1.smul r seq1) seq :=
  th12 hr h1 (finv_isComplexSequence hs)

/-- `COMSEQ_1:20` (`Th20`) — `seq1 - (seq2 + seq3) = seq1 - seq2 - seq3`. -/
theorem th20 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fsub seq1 (VALUED_1.fadd seq2 seq3) = VALUED_1.fsub (VALUED_1.fsub seq1 seq2) seq3 := by
  rw [VALUED_1.fsub, th11, th16 neg_one_isComplex h2 h3, ← th11, ← th11,
      ← th7 h1 (fneg_isComplexSequence h2) (fneg_isComplexSequence h3)]
  rfl

/-- `COMSEQ_1:21` (`Th21`) — `1 (#) seq = seq`. -/
theorem th21 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) :
    VALUED_1.smul FUNCT_3.one seq = seq := by
  refine (seq_eq_iff (smul_isComplexSequence one_isComplex hs) hs).mpr fun n hn => ?_
  rw [smul_apply one_isComplex hs hn, XCMPLX_0.mul_comm one_isComplex (isComplexSequence_apply_isComplex hs)]
  exact mul_one_right (isComplexSequence_apply_isComplex hs)

/-- `COMSEQ_1:22` (`Th22`) — `--seq = seq`. -/
theorem th22 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) :
    VALUED_1.fneg (VALUED_1.fneg seq) = seq := by
  refine (seq_eq_iff (fneg_isComplexSequence (fneg_isComplexSequence hs)) hs).mpr fun n hn => ?_
  rw [fneg_apply (fneg_isComplexSequence hs) hn, fneg_apply hs hn]
  exact XCMPLX_0.neg_involutive (isComplexSequence_apply_isComplex hs)

/-- `COMSEQ_1:23` (`Th23`) — `seq1 - (-seq2) = seq1 + seq2`. -/
theorem th23 {seq1 seq2 : TarskiSet.{u}} (_h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.fsub seq1 (VALUED_1.fneg seq2) = VALUED_1.fadd seq1 seq2 := by
  rw [VALUED_1.fsub, th22 h2]

/-- `COMSEQ_1:24` (`Th24`) — `seq1 - (seq2 - seq3) = seq1 - seq2 + seq3`. -/
theorem th24 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fsub seq1 (VALUED_1.fsub seq2 seq3) = VALUED_1.fadd (VALUED_1.fsub seq1 seq2) seq3 := by
  refine (seq_eq_iff (fsub_isComplexSequence h1 (fsub_isComplexSequence h2 h3))
    (fadd_isComplexSequence (fsub_isComplexSequence h1 h2) h3)).mpr fun n hn => ?_
  rw [fsub_apply h1 (fsub_isComplexSequence h2 h3) hn, fsub_apply h2 h3 hn,
      fadd_apply (fsub_isComplexSequence h1 h2) h3 hn, fsub_apply h1 h2 hn]
  exact XCMPLX_1.th37 (isComplexSequence_apply_isComplex h1)
    (isComplexSequence_apply_isComplex h2) (isComplexSequence_apply_isComplex h3)

/-- `COMSEQ_1:25` (`Th25`) — `seq1 + (seq2 - seq3) = seq1 + seq2 - seq3`. -/
theorem th25 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isComplexSequence seq1)
    (h2 : isComplexSequence seq2) (h3 : isComplexSequence seq3) :
    VALUED_1.fadd seq1 (VALUED_1.fsub seq2 seq3) = VALUED_1.fsub (VALUED_1.fadd seq1 seq2) seq3 :=
  (th7 h1 h2 (fneg_isComplexSequence h3)).symm

/-- `COMSEQ_1:26` (`Th26`) — `(-seq1) (#) seq2 = -(seq1 (#) seq2) ∧ seq1 (#) (-seq2) = -(seq1 (#) seq2)`. -/
theorem th26 {seq1 seq2 : TarskiSet.{u}} (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.fmul (VALUED_1.fneg seq1) seq2 = VALUED_1.fneg (VALUED_1.fmul seq1 seq2) ∧
    VALUED_1.fmul seq1 (VALUED_1.fneg seq2) = VALUED_1.fneg (VALUED_1.fmul seq1 seq2) :=
  ⟨(th12 neg_one_isComplex h1 h2).symm, (th13 neg_one_isComplex h1 h2).symm⟩

/-- `COMSEQ_1:27` (`Th27`) — `seq is non-zero → seq" is non-zero`. -/
theorem th27 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.finv seq) := by
  refine (th3 (finv_isComplexSequence hs)).mpr fun n hn => ?_
  rw [finv_apply hs hn]
  exact XCMPLX_0.inv_nonzero (isComplexSequence_apply_isComplex hs) ((th3 hs).mp hnz n hn)

/-! `COMSEQ_1:28` is `canceled` in MML. -/

/-- `COMSEQ_1:29` (`Th29`) — `seq is non-zero ∧ seq1 is non-zero ↔ seq (#) seq1 is non-zero`. -/
theorem th29 {seq seq1 : TarskiSet.{u}} (hs : isComplexSequence seq) (h1 : isComplexSequence seq1) :
    (isNonZero seq ∧ isNonZero seq1) ↔ isNonZero (VALUED_1.fmul seq seq1) := by
  rw [th3 hs, th3 h1, th3 (fmul_isComplexSequence hs h1)]
  constructor
  · rintro ⟨ha, hb⟩ n hn
    rw [fmul_apply hs h1 hn]
    exact XCMPLX_0.mul_nonzero (isComplexSequence_apply_isComplex hs) (isComplexSequence_apply_isComplex h1) (ha n hn) (hb n hn)
  · intro hab
    refine ⟨fun n hn h0 => ?_, fun n hn h0 => ?_⟩
    · have h0c : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
      have h1c := isComplexSequence_apply_isComplex (n := n) h1
      have hmul0 : (∅ : TarskiSet.{u}) *ᶜ FUNCT_1.apply seq1 n = ∅ := by
        rw [XCMPLX_0.mul_comm h0c h1c, ← XCMPLX_0.def6 one_isComplex, XCMPLX_1.th8 h1c one_isComplex neg_one_isComplex,
            mul_one_right h1c, XCMPLX_0.mul_comm h1c neg_one_isComplex, XCMPLX_1.th179 h1c]
        exact (XCMPLX_0.def6 h1c).trans (XCMPLX_0.def6 one_isComplex).symm
      have hne := hab n hn
      rw [fmul_apply hs h1 hn, h0, hmul0] at hne
      exact hne rfl
    · have hsc := isComplexSequence_apply_isComplex (n := n) hs
      have hmul0 : FUNCT_1.apply seq n *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
        rw [← XCMPLX_0.def6 one_isComplex, XCMPLX_1.th8 hsc one_isComplex neg_one_isComplex,
            mul_one_right hsc, XCMPLX_0.mul_comm hsc neg_one_isComplex, XCMPLX_1.th179 hsc]
        exact (XCMPLX_0.def6 hsc).trans (XCMPLX_0.def6 one_isComplex).symm
      have hne := hab n hn
      rw [fmul_apply hs h1 hn, h0, hmul0] at hne
      exact hne rfl

/-- `COMSEQ_1:30` (`Th30`) — `seq" (#) seq1" = (seq (#) seq1)"`. -/
theorem th30 {seq seq1 : TarskiSet.{u}} (hs : isComplexSequence seq) (h1 : isComplexSequence seq1) :
    VALUED_1.fmul (VALUED_1.finv seq) (VALUED_1.finv seq1) = VALUED_1.finv (VALUED_1.fmul seq seq1) := by
  refine (seq_eq_iff (fmul_isComplexSequence (finv_isComplexSequence hs) (finv_isComplexSequence h1))
    (finv_isComplexSequence (fmul_isComplexSequence hs h1))).mpr fun n hn => ?_
  rw [fmul_apply (finv_isComplexSequence hs) (finv_isComplexSequence h1) hn,
      finv_apply hs hn, finv_apply h1 hn, finv_apply (fmul_isComplexSequence hs h1) hn,
      fmul_apply hs h1 hn]
  exact XCMPLX_1.th204 (isComplexSequence_apply_isComplex hs) (isComplexSequence_apply_isComplex h1)

/-- `COMSEQ_1:31` (`Th31`) — `seq is non-zero → (seq1 /" seq) (#) seq = seq1`. -/
theorem th31 {seq seq1 : TarskiSet.{u}} (hs : isComplexSequence seq) (h1 : isComplexSequence seq1)
    (hnz : isNonZero seq) :
    VALUED_1.fmul (VALUED_1.fdiv seq1 seq) seq = seq1 := by
  refine (seq_eq_iff (fmul_isComplexSequence (fdiv_isComplexSequence h1 hs) hs) h1).mpr fun n hn => ?_
  rw [fmul_apply (fdiv_isComplexSequence h1 hs) hs hn, fdiv_apply h1 hs hn]
  exact XCMPLX_1.th87 (isComplexSequence_apply_isComplex h1) (isComplexSequence_apply_isComplex hs)
    ((th3 hs).mp hnz n hn)

/-- `COMSEQ_1:32` (`Th32`) — `(seq9 /" seq) (#) (seq19 /" seq1) = (seq9 (#) seq19) /" (seq (#) seq1)`. -/
theorem th32 {seq seq1 seq9 seq19 : TarskiSet.{u}} (hs : isComplexSequence seq)
    (h1 : isComplexSequence seq1) (h9 : isComplexSequence seq9) (h19 : isComplexSequence seq19) :
    VALUED_1.fmul (VALUED_1.fdiv seq9 seq) (VALUED_1.fdiv seq19 seq1) =
      VALUED_1.fdiv (VALUED_1.fmul seq9 seq19) (VALUED_1.fmul seq seq1) := by
  refine (seq_eq_iff (fmul_isComplexSequence (fdiv_isComplexSequence h9 hs) (fdiv_isComplexSequence h19 h1))
    (fdiv_isComplexSequence (fmul_isComplexSequence h9 h19) (fmul_isComplexSequence hs h1))).mpr fun n hn => ?_
  rw [fmul_apply (fdiv_isComplexSequence h9 hs) (fdiv_isComplexSequence h19 h1) hn,
      fdiv_apply h9 hs hn, fdiv_apply h19 h1 hn,
      fdiv_apply (fmul_isComplexSequence h9 h19) (fmul_isComplexSequence hs h1) hn,
      fmul_apply h9 h19 hn, fmul_apply hs h1 hn]
  exact XCMPLX_1.th76 (isComplexSequence_apply_isComplex h9) (isComplexSequence_apply_isComplex hs)
    (isComplexSequence_apply_isComplex h19) (isComplexSequence_apply_isComplex h1)

/-- `COMSEQ_1:33` (`Th33`) — `seq is non-zero ∧ seq1 is non-zero → seq /" seq1 is non-zero`. -/
theorem th33 {seq seq1 : TarskiSet.{u}} (hs : isComplexSequence seq) (h1 : isComplexSequence seq1)
    (hnz : isNonZero seq) (hnz1 : isNonZero seq1) :
    isNonZero (VALUED_1.fdiv seq seq1) :=
  (th29 hs (finv_isComplexSequence h1)).mp ⟨hnz, th27 h1 hnz1⟩

/-- `COMSEQ_1:34` (`Th34`) — `(seq /" seq1)" = seq1 /" seq`. -/
theorem th34 {seq seq1 : TarskiSet.{u}} (hs : isComplexSequence seq) (h1 : isComplexSequence seq1) :
    VALUED_1.finv (VALUED_1.fdiv seq seq1) = VALUED_1.fdiv seq1 seq := by
  refine (seq_eq_iff (finv_isComplexSequence (fdiv_isComplexSequence hs h1))
    (fdiv_isComplexSequence h1 hs)).mpr fun n hn => ?_
  rw [finv_apply (fdiv_isComplexSequence hs h1) hn, fdiv_apply hs h1 hn, fdiv_apply h1 hs hn]
  exact XCMPLX_1.th213 (isComplexSequence_apply_isComplex hs) (isComplexSequence_apply_isComplex h1)

/-- `COMSEQ_1:35` (`Th35`) — `seq2 (#) (seq1 /" seq) = (seq2 (#) seq1) /" seq`. -/
theorem th35 {seq seq1 seq2 : TarskiSet.{u}} (hs : isComplexSequence seq)
    (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.fmul seq2 (VALUED_1.fdiv seq1 seq) = VALUED_1.fdiv (VALUED_1.fmul seq2 seq1) seq :=
  (th8 h2 h1 (finv_isComplexSequence hs)).symm

/-- `COMSEQ_1:36` (`Th36`) — `seq2 /" (seq /" seq1) = (seq2 (#) seq1) /" seq`. -/
theorem th36 {seq seq1 seq2 : TarskiSet.{u}} (hs : isComplexSequence seq)
    (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) :
    VALUED_1.fdiv seq2 (VALUED_1.fdiv seq seq1) = VALUED_1.fdiv (VALUED_1.fmul seq2 seq1) seq := by
  rw [VALUED_1.fdiv, th34 hs h1]
  exact th35 hs h1 h2

/-- `COMSEQ_1:37` (`Th37`) — `seq1 is non-zero → seq2 /" seq = (seq2 (#) seq1) /" (seq (#) seq1)`. -/
theorem th37 {seq seq1 seq2 : TarskiSet.{u}} (hs : isComplexSequence seq)
    (h1 : isComplexSequence seq1) (h2 : isComplexSequence seq2) (hnz1 : isNonZero seq1) :
    VALUED_1.fdiv seq2 seq = VALUED_1.fdiv (VALUED_1.fmul seq2 seq1) (VALUED_1.fmul seq seq1) := by
  refine (seq_eq_iff (fdiv_isComplexSequence h2 hs)
    (fdiv_isComplexSequence (fmul_isComplexSequence h2 h1) (fmul_isComplexSequence hs h1))).mpr fun n hn => ?_
  rw [fdiv_apply h2 hs hn,
      fdiv_apply (fmul_isComplexSequence h2 h1) (fmul_isComplexSequence hs h1) hn,
      fmul_apply h2 h1 hn, fmul_apply hs h1 hn]
  exact XCMPLX_1.th91 (isComplexSequence_apply_isComplex h2) (isComplexSequence_apply_isComplex hs)
    (isComplexSequence_apply_isComplex h1) ((th3 h1).mp hnz1 n hn)

/-- `COMSEQ_1:38` (`Th38`) — `r ≠ 0 ∧ seq is non-zero → r (#) seq is non-zero`. -/
theorem th38 {r seq : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hr0 : r ≠ ∅)
    (hs : isComplexSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.smul r seq) := by
  refine (th3 (smul_isComplexSequence hr hs)).mpr fun n hn => ?_
  rw [smul_apply hr hs hn]
  exact XCMPLX_0.mul_nonzero hr (isComplexSequence_apply_isComplex hs) hr0 ((th3 hs).mp hnz n hn)

/-- `COMSEQ_1:39` (`Th39`) — `seq is non-zero → -seq is non-zero`. -/
theorem th39 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.fneg seq) :=
  th38 neg_one_isComplex (XCMPLX_0.neg_nonzero one_isComplex one_ne_zero) hs hnz

/-- `COMSEQ_1:40` (`Th40`) — `(r (#) seq)" = r" (#) seq"`. -/
theorem th40 {r seq : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hs : isComplexSequence seq) :
    VALUED_1.finv (VALUED_1.smul r seq) = VALUED_1.smul (r⁻¹ᶜ) (VALUED_1.finv seq) := by
  refine (seq_eq_iff (finv_isComplexSequence (smul_isComplexSequence hr hs))
    (smul_isComplexSequence (XCMPLX_0.inv_isComplex hr) (finv_isComplexSequence hs))).mpr fun n hn => ?_
  rw [finv_apply (smul_isComplexSequence hr hs) hn, smul_apply hr hs hn,
      smul_apply (XCMPLX_0.inv_isComplex hr) (finv_isComplexSequence hs) hn, finv_apply hs hn]
  exact (XCMPLX_1.th204 hr (isComplexSequence_apply_isComplex hs)).symm

/-- `COMSEQ_1:41` (`Th41`) — `seq is non-zero → (-seq)" = (-1) (#) seq"`. -/
theorem th41 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) (_hnz : isNonZero seq) :
    VALUED_1.finv (VALUED_1.fneg seq) = VALUED_1.smul (-ᶜ FUNCT_3.one) (VALUED_1.finv seq) := by
  rw [th11, th40 neg_one_isComplex hs, SEQ_1.lm1]

/-- `COMSEQ_1:42` (`Th42`) — `-(seq1 /" seq) = (-seq1) /" seq ∧ seq1 /" (-seq) = -(seq1 /" seq)`. -/
theorem th42 {seq seq1 : TarskiSet.{u}} (hs : isComplexSequence seq) (h1 : isComplexSequence seq1)
    (hnz : isNonZero seq) :
    VALUED_1.fneg (VALUED_1.fdiv seq1 seq) = VALUED_1.fdiv (VALUED_1.fneg seq1) seq ∧
    VALUED_1.fdiv seq1 (VALUED_1.fneg seq) = VALUED_1.fneg (VALUED_1.fdiv seq1 seq) := by
  constructor
  · exact (th26 h1 (finv_isComplexSequence hs)).1.symm
  · rw [VALUED_1.fdiv, th41 hs hnz, ← th11]
    exact (th26 h1 (finv_isComplexSequence hs)).2

/-- `COMSEQ_1:43` (`Th43`) — `seq1 /" seq + seq19 /" seq = (seq1 + seq19) /" seq` and subtraction analogue. -/
theorem th43 {seq seq1 seq19 : TarskiSet.{u}} (hs : isComplexSequence seq)
    (h1 : isComplexSequence seq1) (h19 : isComplexSequence seq19) :
    VALUED_1.fadd (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq) =
      VALUED_1.fdiv (VALUED_1.fadd seq1 seq19) seq ∧
    VALUED_1.fsub (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq) =
      VALUED_1.fdiv (VALUED_1.fsub seq1 seq19) seq :=
  ⟨(th9 h1 h19 (finv_isComplexSequence hs)).symm, (th14 h1 h19 (finv_isComplexSequence hs)).symm⟩

/-- `COMSEQ_1:44` (`Th44`) — Addition and subtraction of complex sequence fractions. -/
theorem th44 {seq seq1 seq9 seq19 : TarskiSet.{u}} (hs : isComplexSequence seq)
    (h1 : isComplexSequence seq1) (h9 : isComplexSequence seq9) (h19 : isComplexSequence seq19)
    (hnz : isNonZero seq) (hnz9 : isNonZero seq9) :
    VALUED_1.fadd (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq9) =
      VALUED_1.fdiv (VALUED_1.fadd (VALUED_1.fmul seq1 seq9) (VALUED_1.fmul seq19 seq)) (VALUED_1.fmul seq seq9) ∧
    VALUED_1.fsub (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq9) =
      VALUED_1.fdiv (VALUED_1.fsub (VALUED_1.fmul seq1 seq9) (VALUED_1.fmul seq19 seq)) (VALUED_1.fmul seq seq9) := by
  have hcomm : VALUED_1.fmul seq9 seq = VALUED_1.fmul seq seq9 :=
    (seq_eq_iff (fmul_isComplexSequence h9 hs) (fmul_isComplexSequence hs h9)).mpr fun n hn => by
      rw [fmul_apply h9 hs hn, fmul_apply hs h9 hn]
      exact XCMPLX_0.mul_comm (isComplexSequence_apply_isComplex h9) (isComplexSequence_apply_isComplex hs)
  rw [th37 hs h9 h1 hnz9, th37 h9 hs h19 hnz, hcomm]
  exact th43 (fmul_isComplexSequence hs h9) (fmul_isComplexSequence h1 h9) (fmul_isComplexSequence h19 hs)

/-- `COMSEQ_1:45` (`Th45`) — `(seq19 /" seq) /" (seq9 /" seq1) = (seq19 (#) seq1) /" (seq (#) seq9)`. -/
theorem th45 {seq seq1 seq9 seq19 : TarskiSet.{u}} (hs : isComplexSequence seq)
    (h1 : isComplexSequence seq1) (h9 : isComplexSequence seq9) (h19 : isComplexSequence seq19) :
    VALUED_1.fdiv (VALUED_1.fdiv seq19 seq) (VALUED_1.fdiv seq9 seq1) =
      VALUED_1.fdiv (VALUED_1.fmul seq19 seq1) (VALUED_1.fmul seq seq9) := by
  rw [VALUED_1.fdiv, th34 h9 h1]
  exact th32 hs h9 h19 h1

/-- `COMSEQ_1:46` (`Th46`) — `|.seq (#) seq9.| = |.seq.| (#) |.seq9.|`. -/
theorem th46 {seq seq9 : TarskiSet.{u}} (hs : isComplexSequence seq) (h9 : isComplexSequence seq9) :
    VALUED_1.fabs (VALUED_1.fmul seq seq9) = VALUED_1.fmul (VALUED_1.fabs seq) (VALUED_1.fabs seq9) := by
  refine (seq_eq_iff (fabs_isComplexSequence (fmul_isComplexSequence hs h9))
    (fmul_isComplexSequence (fabs_isComplexSequence hs) (fabs_isComplexSequence h9))).mpr fun n hn => ?_
  rw [fabs_apply, fmul_apply hs h9 hn,
      fmul_apply (fabs_isComplexSequence hs) (fabs_isComplexSequence h9) hn,
      fabs_apply, fabs_apply]
  exact COMPLEX1.th65 (isComplexSequence_apply_isComplex hs) (isComplexSequence_apply_isComplex h9)

/-- `COMSEQ_1:47` (`Th47`) — `seq is non-zero → |.seq.| is non-zero`. -/
theorem th47 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.fabs seq) := by
  refine (th3 (fabs_isComplexSequence hs)).mpr fun n hn => ?_
  rw [fabs_apply]
  exact COMPLEX1.cabs_nonzero (isComplexSequence_apply_isComplex hs) ((th3 hs).mp hnz n hn)

/-- `COMSEQ_1:48` (`Th48`) — `|.seq.|" = |.seq".|`. -/
theorem th48 {seq : TarskiSet.{u}} (hs : isComplexSequence seq) :
    VALUED_1.finv (VALUED_1.fabs seq) = VALUED_1.fabs (VALUED_1.finv seq) := by
  refine (seq_eq_iff (finv_isComplexSequence (fabs_isComplexSequence hs))
    (fabs_isComplexSequence (finv_isComplexSequence hs))).mpr fun n hn => ?_
  rw [finv_apply (fabs_isComplexSequence hs) hn, fabs_apply,
      fabs_apply, finv_apply hs hn]
  exact (COMPLEX1.th66 (isComplexSequence_apply_isComplex hs)).symm

/-- `COMSEQ_1:49` (`Th49`) — `|.seq9 /" seq.| = |.seq9.| /" |.seq.|`. -/
theorem th49 {seq seq9 : TarskiSet.{u}} (hs : isComplexSequence seq) (h9 : isComplexSequence seq9) :
    VALUED_1.fabs (VALUED_1.fdiv seq9 seq) = VALUED_1.fdiv (VALUED_1.fabs seq9) (VALUED_1.fabs seq) := by
  rw [VALUED_1.fdiv, th46 h9 (finv_isComplexSequence hs), ← th48 hs]
  rfl

/-- `COMSEQ_1:50` (`Th50`) — `|.r (#) seq.| = |.r.| (#) |.seq.|`. -/
theorem th50 {r seq : TarskiSet.{u}} (hr : XCMPLX_0.isComplex r) (hs : isComplexSequence seq) :
    VALUED_1.fabs (VALUED_1.smul r seq) = VALUED_1.smul (COMPLEX1.cabs r) (VALUED_1.fabs seq) := by
  refine (seq_eq_iff (fabs_isComplexSequence (smul_isComplexSequence hr hs))
    (smul_isComplexSequence (XREAL_0.real_isComplex (COMPLEX1.cabs_isReal r)) (fabs_isComplexSequence hs))).mpr fun n hn => ?_
  rw [fabs_apply, smul_apply hr hs hn,
      smul_apply (XREAL_0.real_isComplex (COMPLEX1.cabs_isReal r)) (fabs_isComplexSequence hs) hn, fabs_apply]
  exact COMPLEX1.th65 hr (isComplexSequence_apply_isComplex hs)

end COMSEQ_1
