module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.NAT_1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.CLASSES1

@[expose] public section

/-!
# SEQ_1: Real Sequences and Basic Operations on Them

Translation of Mizar MML article `SEQ_1` (Jarosław Kotowicz, 1989) into pure
`TarskiSet` Lean 4.

## Coverage
- Mode `isRealSequence` (`Real_Sequence`, synonym for `sequence of REAL`).
- Predicate `isNonZero` (`0 ∉ rng f`, i.e., non-empty-yielding / `non-zero` function).
- Redefinition `redef_realValued_apply` (`f.x is Real` for real-valued `f`).
- Cluster registration `nonZero_partFunc_NAT_REAL_exists`.
- All 4 schemes: `sch_ExRealSeq`, `sch_PartFuncExD9`, `sch_LambdaPFD9`, `sch_UnPartFuncD9`.
- Local lemma `lm1` (`(-1)⁻¹ = -1`).
- All 54 non-canceled theorems `th1`–`th56` (`th28` and `th34` are `canceled` in MML `SEQ_1`).
-/

namespace SEQ_1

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

private theorem REAL_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ := fun h0 =>
  (XBOOLE_0.empty_iff ∅).mp (h0 ▸ NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)

private theorem one_eq_succ_zero : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ :=
  eq_of_sub
    (fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
    (fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h0 | h1
      · exact ((XBOOLE_0.empty_iff x).mp h0).elim
      · exact h1)

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.NAT_sub_REAL FUNCT_3.one (by
    rw [one_eq_succ_zero]
    exact (ORDINAL1.th28 ORDINAL1.def11.1).mp ORDINAL1.def11.2.2.1 ∅ ORDINAL1.def11.2.1)

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.real_isComplex one_isReal

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := fun h0 => by
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := one_eq_succ_zero ▸ ORDINAL1.th6 ∅
  exact (XBOOLE_0.empty_iff ∅).mp (h0 ▸ hmem)

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem neg_one_isComplex : XCMPLX_0.isComplex (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.real_isComplex neg_one_isReal

private theorem rC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem mul_one_right {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    c *ᶜ FUNCT_3.one = c := by
  rw [XCMPLX_0.mul_comm hc one_isComplex, ← XCMPLX_0.neg_involutive one_isComplex,
      ← XCMPLX_1.th179 neg_one_isComplex, ← XCMPLX_1.th4 neg_one_isComplex neg_one_isComplex hc,
      XCMPLX_1.th179 hc, XCMPLX_1.th179 (XCMPLX_0.neg_isComplex hc), XCMPLX_0.neg_involutive hc]

private theorem apply_mem_rng {f x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩

/-! ## Mode `Real_Sequence`, `isNonZero`, Redefinition, Registration, `Th1`–`Th6` -/

/-- `SEQ_1` — Mode `Real_Sequence`: a `sequence of REAL` (`Function of NAT, REAL`). -/
def isRealSequence (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f NUMBERS.NAT NUMBERS.REAL

/-- `SEQ_1` — `f is non-zero` (i.e. `0 ∉ rng f`). -/
def isNonZero (f : TarskiSet.{u}) : Prop :=
  (∅ : TarskiSet.{u}) ∉ RELAT_1.rng f

theorem isRealSequence_isFunction {f : TarskiSet.{u}} (hf : isRealSequence f) :
    FUNCT_1.isFunction f := hf.1.1

theorem isRealSequence_dom {f : TarskiSet.{u}} (hf : isRealSequence f) :
    RELAT_1.dom f = NUMBERS.NAT := hf.2.1 REAL_nonempty

theorem isRealSequence_rng {f : TarskiSet.{u}} (hf : isRealSequence f) :
    RELAT_1.rng f ⊆ NUMBERS.REAL :=
  fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ (FUNCT_1.apply_spec hx))).2

theorem isRealSequence_isRealValued {f : TarskiSet.{u}} (hf : isRealSequence f) :
    VALUED_0.isRealValued f := isRealSequence_rng hf

theorem isRealSequence_isComplexValued {f : TarskiSet.{u}} (hf : isRealSequence f) :
    VALUED_0.isComplexValued f :=
  fun y hy => XREAL_0.real_isComplex (isRealSequence_rng hf y hy)

theorem isRealSequence_apply_isReal {f n : TarskiSet.{u}} (hf : isRealSequence f) :
    XREAL_0.isReal (FUNCT_1.apply f n) :=
  (VALUED_0.th9 hf.1.1).mp (isRealSequence_isRealValued hf) n

theorem isRealSequence_apply_isComplex {f n : TarskiSet.{u}} (hf : isRealSequence f) :
    XCMPLX_0.isComplex (FUNCT_1.apply f n) :=
  rC (isRealSequence_apply_isReal hf)

/-- `SEQ_1:1` (`Th1`) — `f is Real_Sequence ↔ dom f = NAT ∧ ∀ x ∈ NAT, f.x is real`. -/
theorem th1 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isRealSequence f ↔ RELAT_1.dom f = NUMBERS.NAT ∧ ∀ x, x ∈ NUMBERS.NAT → XREAL_0.isReal (FUNCT_1.apply f x) := by
  constructor
  · intro h
    exact ⟨isRealSequence_dom h, fun x _ => isRealSequence_apply_isReal h⟩
  · rintro ⟨hdom, hreal⟩
    have hrng : RELAT_1.rng f ⊆ NUMBERS.REAL := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
      exact hreal x (hdom ▸ hx)
    exact ⟨⟨hf, RELSET_1.th4 hf.1 (hdom ▸ subset_refl _) hrng⟩,
      ⟨fun _ => hdom, fun h => (REAL_nonempty h).elim⟩⟩

/-- `SEQ_1:2` (`Th2`) — `f is Real_Sequence ↔ dom f = NAT ∧ ∀ n ∈ NAT, f.n is real`. -/
theorem th2 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isRealSequence f ↔ RELAT_1.dom f = NUMBERS.NAT ∧ ∀ n, n ∈ NUMBERS.NAT → XREAL_0.isReal (FUNCT_1.apply f n) :=
  th1 hf

/-- `SEQ_1` redefinition — For real-valued function `f` and any `x`, `f.x` is a `Real`. -/
theorem redef_realValued_apply {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hr : VALUED_0.isRealValued f) (x : TarskiSet.{u}) :
    XREAL_0.isReal (FUNCT_1.apply f x) :=
  (VALUED_0.th9 hf).mp hr x

/-- `SEQ_1` registration — Existence of a `non-zero PartFunc of NAT, REAL`. -/
theorem nonZero_partFunc_NAT_REAL_exists :
    ∃ f : TarskiSet.{u}, PARTFUN1.isPartFunc f NUMBERS.NAT NUMBERS.REAL ∧ isNonZero f := by
  refine ⟨FUNCOP_1.mapsTo NUMBERS.NAT FUNCT_3.one, ?_, ?_⟩
  · have hf := FUNCOP_1.mapsTo_isFunction NUMBERS.NAT FUNCT_3.one
    have hdom : RELAT_1.dom (FUNCOP_1.mapsTo NUMBERS.NAT FUNCT_3.one) = NUMBERS.NAT :=
      (FUNCOP_1.th13 _ _).1
    have hrng : RELAT_1.rng (FUNCOP_1.mapsTo NUMBERS.NAT FUNCT_3.one) ⊆ NUMBERS.REAL :=
      fun y hy => by
        have hsub : RELAT_1.rng (FUNCOP_1.mapsTo NUMBERS.NAT FUNCT_3.one) ⊆ TARSKI.singleton FUNCT_3.one := (FUNCOP_1.th13 _ _).2
        rw [(TARSKI.def1 _ y).mp (hsub y hy)]; exact one_isReal
    exact ⟨hf, RELSET_1.th4 hf.1 (fun _ hx => hdom ▸ hx) hrng⟩
  · intro h0
    have h1 := (FUNCOP_1.th13 NUMBERS.NAT FUNCT_3.one).2 ∅ h0
    exact one_ne_zero ((TARSKI.def1 _ _).mp h1).symm

/-- `SEQ_1:3` (`Th3`) — For `non-zero PartFunc of NAT, REAL`, `rng f ⊆ REAL \ {0}`. -/
theorem th3 {f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f NUMBERS.NAT NUMBERS.REAL) (hnz : isNonZero f) :
    RELAT_1.rng f ⊆ NUMBERS.REAL \ TARSKI.singleton (∅ : TarskiSet.{u}) := by
  intro y hy
  have hyR : y ∈ NUMBERS.REAL := by
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hy
    exact (ZFMISC_1.th87.mp (hf.2 _ (FUNCT_1.apply_spec hx))).2
  refine (XBOOLE_0.def5 _ _ y).mpr ⟨hyR, fun hy0 => hnz (by rw [← (TARSKI.def1 _ y).mp hy0]; exact hy)⟩

/-- `SEQ_1:4` (`Th4`) — `seq is non-zero ↔ ∀ x ∈ NAT, seq.x ≠ 0`. -/
theorem th4 {seq : TarskiSet.{u}} (hs : isRealSequence seq) :
    isNonZero seq ↔ ∀ x, x ∈ NUMBERS.NAT → FUNCT_1.apply seq x ≠ ∅ := by
  constructor
  · intro hnz x hx h0
    exact hnz (h0 ▸ apply_mem_rng hs.1.1 (isRealSequence_dom hs ▸ hx))
  · intro hall h0
    obtain ⟨x, hx, heq⟩ := (FUNCT_1.def3 hs.1.1.2).mp h0
    exact hall x (isRealSequence_dom hs ▸ hx) heq.symm

/-- `SEQ_1:5` (`Th5`) — `seq is non-zero ↔ ∀ n ∈ NAT, seq.n ≠ 0`. -/
theorem th5 {seq : TarskiSet.{u}} (hs : isRealSequence seq) :
    isNonZero seq ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n ≠ ∅ :=
  th4 hs

/-- `SEQ_1:6` (`Th6`) — For every real `r`, there exists `seq : Real_Sequence` with `rng seq = {r}`. -/
theorem th6 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    ∃ seq : TarskiSet.{u}, isRealSequence seq ∧ RELAT_1.rng seq = TARSKI.singleton r := by
  refine ⟨FUNCOP_1.mapsTo NUMBERS.NAT r, ?_, ?_⟩
  · have hf := FUNCOP_1.mapsTo_isFunction NUMBERS.NAT r
    have hdom : RELAT_1.dom (FUNCOP_1.mapsTo NUMBERS.NAT r) = NUMBERS.NAT := (FUNCOP_1.th13 _ _).1
    exact (th1 hf).mpr ⟨hdom, fun x hx => by rw [FUNCOP_1.th7 hx]; exact hr⟩
  · apply eq_of_sub (FUNCOP_1.th13 _ _).2
    intro y hy
    rw [(TARSKI.def1 _ y).mp hy]
    have h0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (FUNCOP_1.mapsTo NUMBERS.NAT r) := by
      rw [(FUNCOP_1.th13 _ _).1]; exact NUMBERS.zero_mem_NAT
    have hval : FUNCT_1.apply (FUNCOP_1.mapsTo NUMBERS.NAT r) ∅ = r := FUNCOP_1.th7 NUMBERS.zero_mem_NAT
    have hmem := apply_mem_rng (FUNCOP_1.mapsTo_isFunction NUMBERS.NAT r) h0
    rw [hval] at hmem; exact hmem

/-! ## Schemes (`ExRealSeq`, `PartFuncExD9`, `LambdaPFD9`, `UnPartFuncD9`) -/

/-- `SEQ_1:sch 1` (`ExRealSeq`) — Existence of a `Real_Sequence` given `F : set → real`. -/
theorem sch_ExRealSeq (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ n, n ∈ NUMBERS.NAT → XREAL_0.isReal (F n)) :
    ∃ seq : TarskiSet.{u}, isRealSequence seq ∧ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = F n := by
  refine ⟨VALUED_1.mkFun NUMBERS.NAT F, ?_, fun n hn => VALUED_1.mkFun_apply hn⟩
  exact (th1 (VALUED_1.mkFun_isFunction NUMBERS.NAT F)).mpr
    ⟨VALUED_1.mkFun_dom _ _, fun x hx => by rw [VALUED_1.mkFun_apply hx]; exact hF x hx⟩

/-- `SEQ_1:sch 2` (`PartFuncExD9`) — Existence of a `PartFunc of D, C` realizing a relation `P`. -/
theorem sch_PartFuncExD9 {D C : TarskiSet.{u}} (_hD : D ≠ ∅) (hC : C ≠ ∅)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ f : TarskiSet.{u}, PARTFUN1.isPartFunc f D C ∧
      (∀ d, d ∈ D → (d ∈ RELAT_1.dom f ↔ ∃ c, c ∈ C ∧ P d c)) ∧
      (∀ d, d ∈ D → d ∈ RELAT_1.dom f → P d (FUNCT_1.apply f d)) := by
  obtain ⟨c0, hc0⟩ := XBOOLE_0.th7 hC
  let X := CLASSES1.sep D (fun d => ∃ c, c ∈ C ∧ P d c)
  have hX : ∀ x, x ∈ X ↔ x ∈ D ∧ ∃ c, c ∈ C ∧ P x c :=
    fun x => Classical.choose_spec (CLASSES1.sep_exists D (fun d => ∃ c, c ∈ C ∧ P d c)) x
  letI : ∀ d, Decidable (∃ c, c ∈ C ∧ P d c) := fun _ => Classical.propDecidable _
  let G : TarskiSet.{u} → TarskiSet.{u} := fun d =>
    if h : ∃ c, c ∈ C ∧ P d c then Classical.choose h else c0
  have hG_mem : ∀ d, G d ∈ C := fun d => by
    dsimp only [G]
    by_cases h : ∃ c, c ∈ C ∧ P d c
    · rw [dite_eq_left h]; exact (Classical.choose_spec h).1
    · rw [dite_eq_right h]; exact hc0
  have hG_P : ∀ d, (∃ c, c ∈ C ∧ P d c) → P d (G d) := fun d h => by
    dsimp only [G]; rw [dite_eq_left h]; exact (Classical.choose_spec h).2
  let f := VALUED_1.mkFun X G
  have hf := VALUED_1.mkFun_isFunction X G
  have hdom : RELAT_1.dom f = X := VALUED_1.mkFun_dom X G
  have hdomSub : RELAT_1.dom f ⊆ D := fun d hd => ((hX d).mp (hdom ▸ hd)).1
  have hrngSub : RELAT_1.rng f ⊆ C := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
    rw [VALUED_1.mkFun_apply (hdom ▸ hd)]
    exact hG_mem d
  refine ⟨f, ⟨hf, RELSET_1.th4 hf.1 hdomSub hrngSub⟩, ?_, ?_⟩
  · intro d hd
    rw [hdom, hX d]
    exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
  · intro d _ hdf
    have hdX : d ∈ X := hdom ▸ hdf
    rw [VALUED_1.mkFun_apply hdX]
    exact hG_P d ((hX d).mp hdX).2

/-- `SEQ_1:sch 3` (`LambdaPFD9`) — Lambda construction of a `PartFunc of D, C` on `{d ∈ D | P d}`. -/
theorem sch_LambdaPFD9 {D C : TarskiSet.{u}} (hD : D ≠ ∅) (hC : C ≠ ∅)
    (F : TarskiSet.{u} → TarskiSet.{u}) (hF : ∀ d, d ∈ D → F d ∈ C)
    (P : TarskiSet.{u} → Prop) :
    ∃ f : TarskiSet.{u}, PARTFUN1.isPartFunc f D C ∧
      (∀ d, d ∈ D → (d ∈ RELAT_1.dom f ↔ P d)) ∧
      (∀ d, d ∈ D → d ∈ RELAT_1.dom f → FUNCT_1.apply f d = F d) := by
  obtain ⟨f, hf, hdom, hval⟩ := sch_PartFuncExD9 hD hC (fun d c => P d ∧ c = F d)
  refine ⟨f, hf, ?_, ?_⟩
  · intro d hd
    rw [hdom d hd]
    exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨F d, hF d hd, hp, rfl⟩⟩
  · intro d hd hdf
    exact (hval d hd hdf).2

/-- `SEQ_1:sch 4` (`UnPartFuncD9`) — Uniqueness of `PartFunc of C, D` with prescribed domain and values. -/
theorem sch_UnPartFuncD9 {C D X f g : TarskiSet.{u}} (F : TarskiSet.{u} → TarskiSet.{u})
    (hf : PARTFUN1.isPartFunc f C D) (hg : PARTFUN1.isPartFunc g C D)
    (hdf : RELAT_1.dom f = X) (hvf : ∀ c, c ∈ C → c ∈ RELAT_1.dom f → FUNCT_1.apply f c = F c)
    (hdg : RELAT_1.dom g = X) (hvg : ∀ c, c ∈ C → c ∈ RELAT_1.dom g → FUNCT_1.apply g c = F c) :
    f = g := by
  refine FUNCT_1.th2 hf.1 hg.1 (hdf.trans hdg.symm) fun c hc => ?_
  have hcC : c ∈ C := by
    exact (ZFMISC_1.th87.mp (hf.2 _ (FUNCT_1.apply_spec hc))).1
  have hcg : c ∈ RELAT_1.dom g := hdg.symm ▸ (hdf ▸ hc)
  exact (hvf c hcC hc).trans (hvg c hcC hcg).symm

/-! ## Closure of `Real_Sequence` under `VALUED_1` operations & extensionality -/

theorem seq_eq_iff {s1 s2 : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2) :
    s1 = s2 ↔ ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply s1 n = FUNCT_1.apply s2 n := by
  constructor
  · rintro rfl _ _; rfl
  · intro hall
    exact FUNCT_1.th2 h1.1.1 h2.1.1 ((isRealSequence_dom h1).trans (isRealSequence_dom h2).symm)
      (fun n hn => hall n (isRealSequence_dom h1 ▸ hn))

theorem fadd_isRealSequence {s1 s2 : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2) :
    isRealSequence (VALUED_1.fadd s1 s2) := by
  have hdom : RELAT_1.dom (VALUED_1.fadd s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def1_dom, isRealSequence_dom h1, isRealSequence_dom h2]
    exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)
  exact (th1 (VALUED_1.fadd_isFunction s1 s2)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def1_apply (hdom ▸ hn)]
      exact XREAL_0.add_isReal (isRealSequence_apply_isReal h1) (isRealSequence_apply_isReal h2)⟩

theorem fmul_isRealSequence {s1 s2 : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2) :
    isRealSequence (VALUED_1.fmul s1 s2) := by
  have hdom : RELAT_1.dom (VALUED_1.fmul s1 s2) = NUMBERS.NAT := by
    rw [VALUED_1.def4_dom, isRealSequence_dom h1, isRealSequence_dom h2]
    exact eq_of_sub XBOOLE_1.th17 (fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hx⟩)
  exact (th1 (VALUED_1.fmul_isFunction s1 s2)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def4_apply (hdom ▸ hn)]
      exact XREAL_0.mul_isReal (isRealSequence_apply_isReal h1) (isRealSequence_apply_isReal h2)⟩

theorem smul_isRealSequence {r s : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : isRealSequence s) :
    isRealSequence (VALUED_1.smul r s) := by
  have hdom : RELAT_1.dom (VALUED_1.smul r s) = NUMBERS.NAT := by
    rw [VALUED_1.def5_dom, isRealSequence_dom hs]
  exact (th1 (VALUED_1.smul_isFunction r s)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def5_apply (hdom ▸ hn)]
      exact XREAL_0.mul_isReal hr (isRealSequence_apply_isReal hs)⟩

theorem fneg_isRealSequence {s : TarskiSet.{u}} (hs : isRealSequence s) :
    isRealSequence (VALUED_1.fneg s) :=
  smul_isRealSequence neg_one_isReal hs

theorem finv_isRealSequence {s : TarskiSet.{u}} (hs : isRealSequence s) :
    isRealSequence (VALUED_1.finv s) := by
  have hdom : RELAT_1.dom (VALUED_1.finv s) = NUMBERS.NAT := by
    rw [VALUED_1.def7_dom, isRealSequence_dom hs]
  exact (th1 (VALUED_1.finv_isFunction s)).mpr
    ⟨hdom, fun n hn => by
      rw [VALUED_1.def7_apply (hdom ▸ hn)]
      exact XREAL_0.inv_isReal (isRealSequence_apply_isReal hs)⟩

theorem fsub_isRealSequence {s1 s2 : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2) :
    isRealSequence (VALUED_1.fsub s1 s2) :=
  fadd_isRealSequence h1 (fneg_isRealSequence h2)

theorem fdiv_isRealSequence {s1 s2 : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2) :
    isRealSequence (VALUED_1.fdiv s1 s2) :=
  fmul_isRealSequence h1 (finv_isRealSequence h2)

theorem fabs_isRealSequence {s : TarskiSet.{u}} (hs : isRealSequence s) :
    isRealSequence (VALUED_1.fabs s) := by
  have hdom : RELAT_1.dom (VALUED_1.fabs s) = NUMBERS.NAT := by
    rw [VALUED_1.def11_dom, isRealSequence_dom hs]
  exact (th1 (VALUED_1.fabs_isFunction s)).mpr
    ⟨hdom, fun n _ => by
      rw [VALUED_1.th18]
      exact COMPLEX1.cabs_isReal _⟩

private theorem fadd_apply {s1 s2 n : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fadd s1 s2) n = FUNCT_1.apply s1 n +ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def1_apply (isRealSequence_dom (fadd_isRealSequence h1 h2) ▸ hn)

private theorem fmul_apply {s1 s2 n : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fmul s1 s2) n = FUNCT_1.apply s1 n *ᶜ FUNCT_1.apply s2 n :=
  VALUED_1.def4_apply (isRealSequence_dom (fmul_isRealSequence h1 h2) ▸ hn)

private theorem smul_apply {r s n : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : isRealSequence s)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.smul r s) n = r *ᶜ FUNCT_1.apply s n :=
  VALUED_1.def5_apply (isRealSequence_dom (smul_isRealSequence hr hs) ▸ hn)

private theorem fneg_apply {s n : TarskiSet.{u}} (hs : isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fneg s) n = -ᶜ (FUNCT_1.apply s n) := by
  rw [VALUED_1.fneg, smul_apply neg_one_isReal hs hn]
  exact XCMPLX_1.th179 (isRealSequence_apply_isComplex hs)

private theorem fsub_apply {s1 s2 n : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fsub s1 s2) n = FUNCT_1.apply s1 n -ᶜ FUNCT_1.apply s2 n := by
  rw [VALUED_1.fsub, fadd_apply h1 (fneg_isRealSequence h2) hn, fneg_apply h2 hn]
  rfl

private theorem finv_apply {s n : TarskiSet.{u}} (hs : isRealSequence s) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.finv s) n = (FUNCT_1.apply s n)⁻¹ᶜ :=
  VALUED_1.def7_apply (isRealSequence_dom (finv_isRealSequence hs) ▸ hn)

private theorem fdiv_apply {s1 s2 n : TarskiSet.{u}} (h1 : isRealSequence s1) (h2 : isRealSequence s2)
    (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VALUED_1.fdiv s1 s2) n = FUNCT_1.apply s1 n /ᶜ FUNCT_1.apply s2 n := by
  rw [VALUED_1.fdiv, fmul_apply h1 (finv_isRealSequence h2) hn, finv_apply h2 hn]
  rfl

private theorem fabs_apply {s n : TarskiSet.{u}} (_hs : isRealSequence s) :
    FUNCT_1.apply (VALUED_1.fabs s) n = COMPLEX1.cabs (FUNCT_1.apply s n) :=
  VALUED_1.th18 s n

/-! ## Basic Operations on Sequences (`Th7`–`Th56`) -/

/-- `SEQ_1:7` (`Th7`) — `seq = seq1 + seq2 ↔ ∀ n ∈ NAT, seq.n = seq1.n + seq2.n`. -/
theorem th7 {seq seq1 seq2 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    seq = VALUED_1.fadd seq1 seq2 ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_1.apply seq1 n +ᶜ FUNCT_1.apply seq2 n := by
  rw [seq_eq_iff hs (fadd_isRealSequence h1 h2)]
  exact ⟨fun h n hn => (h n hn).trans (fadd_apply h1 h2 hn),
    fun h n hn => (h n hn).trans (fadd_apply h1 h2 hn).symm⟩

/-- `SEQ_1:8` (`Th8`) — `seq = seq1 (#) seq2 ↔ ∀ n ∈ NAT, seq.n = seq1.n * seq2.n`. -/
theorem th8 {seq seq1 seq2 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    seq = VALUED_1.fmul seq1 seq2 ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq n = FUNCT_1.apply seq1 n *ᶜ FUNCT_1.apply seq2 n := by
  rw [seq_eq_iff hs (fmul_isRealSequence h1 h2)]
  exact ⟨fun h n hn => (h n hn).trans (fmul_apply h1 h2 hn),
    fun h n hn => (h n hn).trans (fmul_apply h1 h2 hn).symm⟩

/-- `SEQ_1:9` (`Th9`) — `seq1 = r (#) seq2 ↔ ∀ n ∈ NAT, seq1.n = r * seq2.n`. -/
theorem th9 {r seq1 seq2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    seq1 = VALUED_1.smul r seq2 ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n = r *ᶜ FUNCT_1.apply seq2 n := by
  rw [seq_eq_iff h1 (smul_isRealSequence hr h2)]
  exact ⟨fun h n hn => (h n hn).trans (smul_apply hr h2 hn),
    fun h n hn => (h n hn).trans (smul_apply hr h2 hn).symm⟩

/-- `SEQ_1:10` (`Th10`) — `seq1 = -seq2 ↔ ∀ n ∈ NAT, seq1.n = -(seq2.n)`. -/
theorem th10 {seq1 seq2 : TarskiSet.{u}} (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    seq1 = VALUED_1.fneg seq2 ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n = -ᶜ (FUNCT_1.apply seq2 n) := by
  rw [seq_eq_iff h1 (fneg_isRealSequence h2)]
  exact ⟨fun h n hn => (h n hn).trans (fneg_apply h2 hn),
    fun h n hn => (h n hn).trans (fneg_apply h2 hn).symm⟩

/-- `SEQ_1:11` (`Th11`) — `seq1 - seq2 = seq1 + (-seq2)`. -/
theorem th11 (seq1 seq2 : TarskiSet.{u}) :
    VALUED_1.fsub seq1 seq2 = VALUED_1.fadd seq1 (VALUED_1.fneg seq2) := rfl

/-- `SEQ_1:12` (`Th12`) — `seq1 = abs seq ↔ ∀ n ∈ NAT, seq1.n = |.seq.n.|`. -/
theorem th12 {seq1 seq : TarskiSet.{u}} (h1 : isRealSequence seq1) (hs : isRealSequence seq) :
    seq1 = VALUED_1.fabs seq ↔
      ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply seq1 n = COMPLEX1.cabs (FUNCT_1.apply seq n) := by
  rw [seq_eq_iff h1 (fabs_isRealSequence hs)]
  exact ⟨fun h n hn => (h n hn).trans (fabs_apply hs),
    fun h n hn => (h n hn).trans (fabs_apply hs).symm⟩

/-- `SEQ_1:13` (`Th13`) — `(seq1 + seq2) + seq3 = seq1 + (seq2 + seq3)`. -/
theorem th13 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fadd (VALUED_1.fadd seq1 seq2) seq3 = VALUED_1.fadd seq1 (VALUED_1.fadd seq2 seq3) := by
  refine (seq_eq_iff (fadd_isRealSequence (fadd_isRealSequence h1 h2) h3)
    (fadd_isRealSequence h1 (fadd_isRealSequence h2 h3))).mpr fun n hn => ?_
  rw [fadd_apply (fadd_isRealSequence h1 h2) h3 hn, fadd_apply h1 h2 hn,
      fadd_apply h1 (fadd_isRealSequence h2 h3) hn, fadd_apply h2 h3 hn]
  exact (XCMPLX_1.th1 (isRealSequence_apply_isComplex h1)
    (isRealSequence_apply_isComplex h2) (isRealSequence_apply_isComplex h3)).symm

/-- `SEQ_1:14` (`Th14`) — `(seq1 (#) seq2) (#) seq3 = seq1 (#) (seq2 (#) seq3)`. -/
theorem th14 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fmul (VALUED_1.fmul seq1 seq2) seq3 = VALUED_1.fmul seq1 (VALUED_1.fmul seq2 seq3) := by
  refine (seq_eq_iff (fmul_isRealSequence (fmul_isRealSequence h1 h2) h3)
    (fmul_isRealSequence h1 (fmul_isRealSequence h2 h3))).mpr fun n hn => ?_
  rw [fmul_apply (fmul_isRealSequence h1 h2) h3 hn, fmul_apply h1 h2 hn,
      fmul_apply h1 (fmul_isRealSequence h2 h3) hn, fmul_apply h2 h3 hn]
  exact (XCMPLX_1.th4 (isRealSequence_apply_isComplex h1)
    (isRealSequence_apply_isComplex h2) (isRealSequence_apply_isComplex h3)).symm

/-- `SEQ_1:15` (`Th15`) — `(seq1 + seq2) (#) seq3 = seq1 (#) seq3 + seq2 (#) seq3`. -/
theorem th15 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fmul (VALUED_1.fadd seq1 seq2) seq3 =
      VALUED_1.fadd (VALUED_1.fmul seq1 seq3) (VALUED_1.fmul seq2 seq3) := by
  refine (seq_eq_iff (fmul_isRealSequence (fadd_isRealSequence h1 h2) h3)
    (fadd_isRealSequence (fmul_isRealSequence h1 h3) (fmul_isRealSequence h2 h3))).mpr fun n hn => ?_
  rw [fmul_apply (fadd_isRealSequence h1 h2) h3 hn, fadd_apply h1 h2 hn,
      fadd_apply (fmul_isRealSequence h1 h3) (fmul_isRealSequence h2 h3) hn,
      fmul_apply h1 h3 hn, fmul_apply h2 h3 hn]
  have c1 := isRealSequence_apply_isComplex (n := n) h1
  have c2 := isRealSequence_apply_isComplex (n := n) h2
  have c3 := isRealSequence_apply_isComplex (n := n) h3
  rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex c1 c2) c3,
      XCMPLX_1.th8 c3 c1 c2,
      XCMPLX_0.mul_comm c3 c1, XCMPLX_0.mul_comm c3 c2]

/-- `SEQ_1:16` (`Th16`) — `seq3 (#) (seq1 + seq2) = seq3 (#) seq1 + seq3 (#) seq2`. -/
theorem th16 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fmul seq3 (VALUED_1.fadd seq1 seq2) =
      VALUED_1.fadd (VALUED_1.fmul seq3 seq1) (VALUED_1.fmul seq3 seq2) := by
  refine (seq_eq_iff (fmul_isRealSequence h3 (fadd_isRealSequence h1 h2))
    (fadd_isRealSequence (fmul_isRealSequence h3 h1) (fmul_isRealSequence h3 h2))).mpr fun n hn => ?_
  rw [fmul_apply h3 (fadd_isRealSequence h1 h2) hn, fadd_apply h1 h2 hn,
      fadd_apply (fmul_isRealSequence h3 h1) (fmul_isRealSequence h3 h2) hn,
      fmul_apply h3 h1 hn, fmul_apply h3 h2 hn]
  exact XCMPLX_1.th8 (isRealSequence_apply_isComplex h3)
    (isRealSequence_apply_isComplex h1) (isRealSequence_apply_isComplex h2)

/-- `SEQ_1:17` (`Th17`) — `-seq = (-1) (#) seq`. -/
theorem th17 (seq : TarskiSet.{u}) :
    VALUED_1.fneg seq = VALUED_1.smul (-ᶜ FUNCT_3.one) seq := rfl

/-- `SEQ_1:18` (`Th18`) — `r (#) (seq1 (#) seq2) = (r (#) seq1) (#) seq2`. -/
theorem th18 {r seq1 seq2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.smul r (VALUED_1.fmul seq1 seq2) = VALUED_1.fmul (VALUED_1.smul r seq1) seq2 := by
  refine (seq_eq_iff (smul_isRealSequence hr (fmul_isRealSequence h1 h2))
    (fmul_isRealSequence (smul_isRealSequence hr h1) h2)).mpr fun n hn => ?_
  rw [smul_apply hr (fmul_isRealSequence h1 h2) hn, fmul_apply h1 h2 hn,
      fmul_apply (smul_isRealSequence hr h1) h2 hn, smul_apply hr h1 hn]
  exact XCMPLX_1.th4 (rC hr) (isRealSequence_apply_isComplex h1) (isRealSequence_apply_isComplex h2)

/-- `SEQ_1:19` (`Th19`) — `r (#) (seq1 (#) seq2) = seq1 (#) (r (#) seq2)`. -/
theorem th19 {r seq1 seq2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.smul r (VALUED_1.fmul seq1 seq2) = VALUED_1.fmul seq1 (VALUED_1.smul r seq2) := by
  refine (seq_eq_iff (smul_isRealSequence hr (fmul_isRealSequence h1 h2))
    (fmul_isRealSequence h1 (smul_isRealSequence hr h2))).mpr fun n hn => ?_
  rw [smul_apply hr (fmul_isRealSequence h1 h2) hn, fmul_apply h1 h2 hn,
      fmul_apply h1 (smul_isRealSequence hr h2) hn, smul_apply hr h2 hn]
  have c1 := isRealSequence_apply_isComplex (n := n) h1
  have c2 := isRealSequence_apply_isComplex (n := n) h2
  rw [XCMPLX_1.th4 (rC hr) c1 c2, XCMPLX_0.mul_comm (rC hr) c1, ← XCMPLX_1.th4 c1 (rC hr) c2]

/-- `SEQ_1:20` (`Th20`) — `(seq1 - seq2) (#) seq3 = seq1 (#) seq3 - seq2 (#) seq3`. -/
theorem th20 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fmul (VALUED_1.fsub seq1 seq2) seq3 =
      VALUED_1.fsub (VALUED_1.fmul seq1 seq3) (VALUED_1.fmul seq2 seq3) := by
  rw [th11, th15 h1 (fneg_isRealSequence h2) h3, th11, th17, ← th18 neg_one_isReal h2 h3, ← th17]

/-- `SEQ_1:21` (`Th21`) — `seq3 (#) seq1 - seq3 (#) seq2 = seq3 (#) (seq1 - seq2)`. -/
theorem th21 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fsub (VALUED_1.fmul seq3 seq1) (VALUED_1.fmul seq3 seq2) =
      VALUED_1.fmul seq3 (VALUED_1.fsub seq1 seq2) := by
  rw [th11, th11, th16 h1 (fneg_isRealSequence h2) h3]
  have hneg : VALUED_1.fmul seq3 (VALUED_1.fneg seq2) = VALUED_1.fneg (VALUED_1.fmul seq3 seq2) := by
    rw [th17, ← th19 neg_one_isReal h3 h2, ← th17]
  rw [hneg]

/-- `SEQ_1:22` (`Th22`) — `r (#) (seq1 + seq2) = r (#) seq1 + r (#) seq2`. -/
theorem th22 {r seq1 seq2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.smul r (VALUED_1.fadd seq1 seq2) =
      VALUED_1.fadd (VALUED_1.smul r seq1) (VALUED_1.smul r seq2) := by
  refine (seq_eq_iff (smul_isRealSequence hr (fadd_isRealSequence h1 h2))
    (fadd_isRealSequence (smul_isRealSequence hr h1) (smul_isRealSequence hr h2))).mpr fun n hn => ?_
  rw [smul_apply hr (fadd_isRealSequence h1 h2) hn, fadd_apply h1 h2 hn,
      fadd_apply (smul_isRealSequence hr h1) (smul_isRealSequence hr h2) hn,
      smul_apply hr h1 hn, smul_apply hr h2 hn]
  exact XCMPLX_1.th8 (rC hr) (isRealSequence_apply_isComplex h1) (isRealSequence_apply_isComplex h2)

/-- `SEQ_1:23` (`Th23`) — `(r * p) (#) seq = r (#) (p (#) seq)`. -/
theorem th23 {r p seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p)
    (hs : isRealSequence seq) :
    VALUED_1.smul (r *ᶜ p) seq = VALUED_1.smul r (VALUED_1.smul p seq) := by
  refine (seq_eq_iff (smul_isRealSequence (XREAL_0.mul_isReal hr hp) hs)
    (smul_isRealSequence hr (smul_isRealSequence hp hs))).mpr fun n hn => ?_
  rw [smul_apply (XREAL_0.mul_isReal hr hp) hs hn,
      smul_apply hr (smul_isRealSequence hp hs) hn, smul_apply hp hs hn]
  exact (XCMPLX_1.th4 (rC hr) (rC hp) (isRealSequence_apply_isComplex hs)).symm

/-- `SEQ_1:24` (`Th24`) — `r (#) (seq1 - seq2) = r (#) seq1 - r (#) seq2`. -/
theorem th24 {r seq1 seq2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.smul r (VALUED_1.fsub seq1 seq2) =
      VALUED_1.fsub (VALUED_1.smul r seq1) (VALUED_1.smul r seq2) := by
  rw [th11, th22 hr h1 (fneg_isRealSequence h2), th11, th17, ← th23 hr neg_one_isReal h2,
      XCMPLX_0.mul_comm (rC hr) neg_one_isComplex, th23 neg_one_isReal hr h2, ← th17]

/-- `SEQ_1:25` (`Th25`) — `r (#) (seq1 /" seq) = (r (#) seq1) /" seq`. -/
theorem th25 {r seq1 seq : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (h1 : isRealSequence seq1) (hs : isRealSequence seq) :
    VALUED_1.smul r (VALUED_1.fdiv seq1 seq) = VALUED_1.fdiv (VALUED_1.smul r seq1) seq :=
  th18 hr h1 (finv_isRealSequence hs)

/-- `SEQ_1:26` (`Th26`) — `seq1 - (seq2 + seq3) = seq1 - seq2 - seq3`. -/
theorem th26 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fsub seq1 (VALUED_1.fadd seq2 seq3) = VALUED_1.fsub (VALUED_1.fsub seq1 seq2) seq3 := by
  rw [th11, th17, th22 neg_one_isReal h2 h3, ← th17, ← th17,
      ← th13 h1 (fneg_isRealSequence h2) (fneg_isRealSequence h3)]
  rfl

/-- `SEQ_1:27` (`Th27`) — `1 (#) seq = seq`. -/
theorem th27 {seq : TarskiSet.{u}} (hs : isRealSequence seq) :
    VALUED_1.smul FUNCT_3.one seq = seq := by
  refine (seq_eq_iff (smul_isRealSequence one_isReal hs) hs).mpr fun n hn => ?_
  rw [smul_apply one_isReal hs hn]
  have hc := isRealSequence_apply_isComplex (n := n) hs
  rw [← XCMPLX_0.neg_involutive one_isComplex, ← XCMPLX_1.th179 neg_one_isComplex,
      ← XCMPLX_1.th4 neg_one_isComplex neg_one_isComplex hc,
      XCMPLX_1.th179 hc, XCMPLX_1.th179 (XCMPLX_0.neg_isComplex hc), XCMPLX_0.neg_involutive hc]

/-! `SEQ_1:28` is `canceled` in MML. -/

/-- `SEQ_1:29` (`Th29`) — `seq1 - (-seq2) = seq1 + seq2`. -/
theorem th29 {seq1 seq2 : TarskiSet.{u}} (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.fsub seq1 (VALUED_1.fneg seq2) = VALUED_1.fadd seq1 seq2 := by
  refine (seq_eq_iff (fsub_isRealSequence h1 (fneg_isRealSequence h2)) (fadd_isRealSequence h1 h2)).mpr fun n hn => ?_
  rw [fsub_apply h1 (fneg_isRealSequence h2) hn, fneg_apply h2 hn, fadd_apply h1 h2 hn]
  change FUNCT_1.apply seq1 n +ᶜ (-ᶜ (-ᶜ FUNCT_1.apply seq2 n)) = FUNCT_1.apply seq1 n +ᶜ FUNCT_1.apply seq2 n
  rw [XCMPLX_0.neg_involutive (isRealSequence_apply_isComplex h2)]

/-- `SEQ_1:30` (`Th30`) — `seq1 - (seq2 - seq3) = seq1 - seq2 + seq3`. -/
theorem th30 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fsub seq1 (VALUED_1.fsub seq2 seq3) = VALUED_1.fadd (VALUED_1.fsub seq1 seq2) seq3 := by
  refine (seq_eq_iff (fsub_isRealSequence h1 (fsub_isRealSequence h2 h3))
    (fadd_isRealSequence (fsub_isRealSequence h1 h2) h3)).mpr fun n hn => ?_
  rw [fsub_apply h1 (fsub_isRealSequence h2 h3) hn, fsub_apply h2 h3 hn,
      fadd_apply (fsub_isRealSequence h1 h2) h3 hn, fsub_apply h1 h2 hn]
  exact XCMPLX_1.th37 (isRealSequence_apply_isComplex h1)
    (isRealSequence_apply_isComplex h2) (isRealSequence_apply_isComplex h3)

/-- `SEQ_1:31` (`Th31`) — `seq1 + (seq2 - seq3) = seq1 + seq2 - seq3`. -/
theorem th31 {seq1 seq2 seq3 : TarskiSet.{u}} (h1 : isRealSequence seq1)
    (h2 : isRealSequence seq2) (h3 : isRealSequence seq3) :
    VALUED_1.fadd seq1 (VALUED_1.fsub seq2 seq3) = VALUED_1.fsub (VALUED_1.fadd seq1 seq2) seq3 :=
  (th13 h1 h2 (fneg_isRealSequence h3)).symm

/-- `SEQ_1:32` (`Th32`) — `(-seq1) (#) seq2 = -(seq1 (#) seq2) ∧ seq1 (#) (-seq2) = -(seq1 (#) seq2)`. -/
theorem th32 {seq1 seq2 : TarskiSet.{u}} (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.fmul (VALUED_1.fneg seq1) seq2 = VALUED_1.fneg (VALUED_1.fmul seq1 seq2) ∧
    VALUED_1.fmul seq1 (VALUED_1.fneg seq2) = VALUED_1.fneg (VALUED_1.fmul seq1 seq2) :=
  ⟨(th18 neg_one_isReal h1 h2).symm, (th19 neg_one_isReal h1 h2).symm⟩

/-- `SEQ_1:33` (`Th33`) — `seq is non-zero → seq" is non-zero`. -/
theorem th33 {seq : TarskiSet.{u}} (hs : isRealSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.finv seq) := by
  refine (th4 (finv_isRealSequence hs)).mpr fun n hn => ?_
  rw [finv_apply hs hn]
  exact XCMPLX_0.inv_nonzero (isRealSequence_apply_isComplex hs) ((th4 hs).mp hnz n hn)

/-! `SEQ_1:34` is `canceled` in MML. -/

/-- `SEQ_1:35` (`Th35`) — `seq is non-zero ∧ seq1 is non-zero ↔ seq (#) seq1 is non-zero`. -/
theorem th35 {seq seq1 : TarskiSet.{u}} (hs : isRealSequence seq) (h1 : isRealSequence seq1) :
    (isNonZero seq ∧ isNonZero seq1) ↔ isNonZero (VALUED_1.fmul seq seq1) := by
  rw [th4 hs, th4 h1, th4 (fmul_isRealSequence hs h1)]
  constructor
  · rintro ⟨ha, hb⟩ n hn
    rw [fmul_apply hs h1 hn]
    exact XCMPLX_0.mul_nonzero (isRealSequence_apply_isComplex hs) (isRealSequence_apply_isComplex h1) (ha n hn) (hb n hn)
  · intro hab
    refine ⟨fun n hn h0 => ?_, fun n hn h0 => ?_⟩
    · have hne := hab n hn
      have h0c : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := rC (NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
      have h1c := isRealSequence_apply_isComplex (n := n) h1
      have hmul0 : (∅ : TarskiSet.{u}) *ᶜ FUNCT_1.apply seq1 n = ∅ := by
        rw [XCMPLX_0.mul_comm h0c h1c, ← XCMPLX_0.def6 one_isComplex, XCMPLX_1.th8 h1c one_isComplex neg_one_isComplex,
            mul_one_right h1c, XCMPLX_0.mul_comm h1c neg_one_isComplex, XCMPLX_1.th179 h1c]
        exact (XCMPLX_0.def6 h1c).trans (XCMPLX_0.def6 one_isComplex).symm
      rw [fmul_apply hs h1 hn, h0, hmul0] at hne
      exact hne rfl
    · have hsc := isRealSequence_apply_isComplex (n := n) hs
      have hmul0 : FUNCT_1.apply seq n *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
        rw [← XCMPLX_0.def6 one_isComplex, XCMPLX_1.th8 hsc one_isComplex neg_one_isComplex,
            mul_one_right hsc, XCMPLX_0.mul_comm hsc neg_one_isComplex, XCMPLX_1.th179 hsc]
        exact (XCMPLX_0.def6 hsc).trans (XCMPLX_0.def6 one_isComplex).symm
      have hne := hab n hn
      rw [fmul_apply hs h1 hn, h0, hmul0] at hne
      exact hne rfl

/-- `SEQ_1:36` (`Th36`) — `seq" (#) seq1" = (seq (#) seq1)"`. -/
theorem th36 {seq seq1 : TarskiSet.{u}} (hs : isRealSequence seq) (h1 : isRealSequence seq1) :
    VALUED_1.fmul (VALUED_1.finv seq) (VALUED_1.finv seq1) = VALUED_1.finv (VALUED_1.fmul seq seq1) := by
  refine (seq_eq_iff (fmul_isRealSequence (finv_isRealSequence hs) (finv_isRealSequence h1))
    (finv_isRealSequence (fmul_isRealSequence hs h1))).mpr fun n hn => ?_
  rw [fmul_apply (finv_isRealSequence hs) (finv_isRealSequence h1) hn,
      finv_apply hs hn, finv_apply h1 hn, finv_apply (fmul_isRealSequence hs h1) hn,
      fmul_apply hs h1 hn]
  exact XCMPLX_1.th204 (isRealSequence_apply_isComplex hs) (isRealSequence_apply_isComplex h1)

/-- `SEQ_1:37` (`Th37`) — `seq is non-zero → (seq1 /" seq) (#) seq = seq1`. -/
theorem th37 {seq seq1 : TarskiSet.{u}} (hs : isRealSequence seq) (h1 : isRealSequence seq1)
    (hnz : isNonZero seq) :
    VALUED_1.fmul (VALUED_1.fdiv seq1 seq) seq = seq1 := by
  refine (seq_eq_iff (fmul_isRealSequence (fdiv_isRealSequence h1 hs) hs) h1).mpr fun n hn => ?_
  rw [fmul_apply (fdiv_isRealSequence h1 hs) hs hn, fdiv_apply h1 hs hn]
  exact XCMPLX_1.th87 (isRealSequence_apply_isComplex h1) (isRealSequence_apply_isComplex hs)
    ((th4 hs).mp hnz n hn)

/-- `SEQ_1:38` (`Th38`) — `(seq9 /" seq) (#) (seq19 /" seq1) = (seq9 (#) seq19) /" (seq (#) seq1)`. -/
theorem th38 {seq seq1 seq9 seq19 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h9 : isRealSequence seq9) (h19 : isRealSequence seq19) :
    VALUED_1.fmul (VALUED_1.fdiv seq9 seq) (VALUED_1.fdiv seq19 seq1) =
      VALUED_1.fdiv (VALUED_1.fmul seq9 seq19) (VALUED_1.fmul seq seq1) := by
  refine (seq_eq_iff (fmul_isRealSequence (fdiv_isRealSequence h9 hs) (fdiv_isRealSequence h19 h1))
    (fdiv_isRealSequence (fmul_isRealSequence h9 h19) (fmul_isRealSequence hs h1))).mpr fun n hn => ?_
  rw [fmul_apply (fdiv_isRealSequence h9 hs) (fdiv_isRealSequence h19 h1) hn,
      fdiv_apply h9 hs hn, fdiv_apply h19 h1 hn,
      fdiv_apply (fmul_isRealSequence h9 h19) (fmul_isRealSequence hs h1) hn,
      fmul_apply h9 h19 hn, fmul_apply hs h1 hn]
  exact XCMPLX_1.th76 (isRealSequence_apply_isComplex h9) (isRealSequence_apply_isComplex hs)
    (isRealSequence_apply_isComplex h19) (isRealSequence_apply_isComplex h1)

/-- `SEQ_1:39` (`Th39`) — `seq is non-zero ∧ seq1 is non-zero → seq /" seq1 is non-zero`. -/
theorem th39 {seq seq1 : TarskiSet.{u}} (hs : isRealSequence seq) (h1 : isRealSequence seq1)
    (hnz : isNonZero seq) (hnz1 : isNonZero seq1) :
    isNonZero (VALUED_1.fdiv seq seq1) :=
  (th35 hs (finv_isRealSequence h1)).mp ⟨hnz, th33 h1 hnz1⟩

/-- `SEQ_1:40` (`Th40`) — `(seq /" seq1)" = seq1 /" seq`. -/
theorem th40 {seq seq1 : TarskiSet.{u}} (hs : isRealSequence seq) (h1 : isRealSequence seq1) :
    VALUED_1.finv (VALUED_1.fdiv seq seq1) = VALUED_1.fdiv seq1 seq := by
  refine (seq_eq_iff (finv_isRealSequence (fdiv_isRealSequence hs h1))
    (fdiv_isRealSequence h1 hs)).mpr fun n hn => ?_
  rw [finv_apply (fdiv_isRealSequence hs h1) hn, fdiv_apply hs h1 hn, fdiv_apply h1 hs hn]
  exact XCMPLX_1.th213 (isRealSequence_apply_isComplex hs) (isRealSequence_apply_isComplex h1)

/-- `SEQ_1:41` (`Th41`) — `seq2 (#) (seq1 /" seq) = (seq2 (#) seq1) /" seq`. -/
theorem th41 {seq seq1 seq2 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.fmul seq2 (VALUED_1.fdiv seq1 seq) = VALUED_1.fdiv (VALUED_1.fmul seq2 seq1) seq :=
  (th14 h2 h1 (finv_isRealSequence hs)).symm

/-- `SEQ_1:42` (`Th42`) — `seq2 /" (seq /" seq1) = (seq2 (#) seq1) /" seq`. -/
theorem th42 {seq seq1 seq2 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) :
    VALUED_1.fdiv seq2 (VALUED_1.fdiv seq seq1) = VALUED_1.fdiv (VALUED_1.fmul seq2 seq1) seq := by
  rw [VALUED_1.fdiv, th40 hs h1]
  exact th41 hs h1 h2

/-- `SEQ_1:43` (`Th43`) — `seq1 is non-zero → seq2 /" seq = (seq2 (#) seq1) /" (seq (#) seq1)`. -/
theorem th43 {seq seq1 seq2 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h2 : isRealSequence seq2) (hnz1 : isNonZero seq1) :
    VALUED_1.fdiv seq2 seq = VALUED_1.fdiv (VALUED_1.fmul seq2 seq1) (VALUED_1.fmul seq seq1) := by
  refine (seq_eq_iff (fdiv_isRealSequence h2 hs)
    (fdiv_isRealSequence (fmul_isRealSequence h2 h1) (fmul_isRealSequence hs h1))).mpr fun n hn => ?_
  rw [fdiv_apply h2 hs hn,
      fdiv_apply (fmul_isRealSequence h2 h1) (fmul_isRealSequence hs h1) hn,
      fmul_apply h2 h1 hn, fmul_apply hs h1 hn]
  exact XCMPLX_1.th91 (isRealSequence_apply_isComplex h2) (isRealSequence_apply_isComplex hs)
    (isRealSequence_apply_isComplex h1) ((th4 h1).mp hnz1 n hn)

/-- `SEQ_1:44` (`Th44`) — `r ≠ 0 ∧ seq is non-zero → r (#) seq is non-zero`. -/
theorem th44 {r seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅)
    (hs : isRealSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.smul r seq) := by
  refine (th4 (smul_isRealSequence hr hs)).mpr fun n hn => ?_
  rw [smul_apply hr hs hn]
  exact XCMPLX_0.mul_nonzero (rC hr) (isRealSequence_apply_isComplex hs) hr0 ((th4 hs).mp hnz n hn)

/-- `SEQ_1:45` (`Th45`) — `seq is non-zero → -seq is non-zero`. -/
theorem th45 {seq : TarskiSet.{u}} (hs : isRealSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.fneg seq) :=
  th44 neg_one_isReal (XCMPLX_0.neg_nonzero one_isComplex one_ne_zero) hs hnz

/-- `SEQ_1:46` (`Th46`) — `(r (#) seq)" = r" (#) seq"`. -/
theorem th46 {r seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : isRealSequence seq) :
    VALUED_1.finv (VALUED_1.smul r seq) = VALUED_1.smul (r⁻¹ᶜ) (VALUED_1.finv seq) := by
  refine (seq_eq_iff (finv_isRealSequence (smul_isRealSequence hr hs))
    (smul_isRealSequence (XREAL_0.inv_isReal hr) (finv_isRealSequence hs))).mpr fun n hn => ?_
  rw [finv_apply (smul_isRealSequence hr hs) hn, smul_apply hr hs hn,
      smul_apply (XREAL_0.inv_isReal hr) (finv_isRealSequence hs) hn, finv_apply hs hn]
  exact (XCMPLX_1.th204 (rC hr) (isRealSequence_apply_isComplex hs)).symm

/-- `SEQ_1:lm 1` — `(-1)⁻¹ = -1`. -/
theorem lm1 : (-ᶜ (FUNCT_3.one : TarskiSet.{u}))⁻¹ᶜ = -ᶜ (FUNCT_3.one : TarskiSet.{u}) := by
  exact (XCMPLX_0.inv_uniq neg_one_isComplex neg_one_isComplex
    (fun _ => by rw [XCMPLX_1.th179 neg_one_isComplex, XCMPLX_0.neg_involutive one_isComplex])
    (fun h0 => (XCMPLX_0.neg_nonzero one_isComplex one_ne_zero h0).elim)).symm

/-- `SEQ_1:47` (`Th47`) — `(-seq)" = (-1) (#) seq"`. -/
theorem th47 {seq : TarskiSet.{u}} (hs : isRealSequence seq) :
    VALUED_1.finv (VALUED_1.fneg seq) = VALUED_1.smul (-ᶜ FUNCT_3.one) (VALUED_1.finv seq) := by
  rw [th17, th46 neg_one_isReal hs, lm1]

/-- `SEQ_1:48` (`Th48`) — `-(seq1 /" seq) = (-seq1) /" seq ∧ seq1 /" (-seq) = -(seq1 /" seq)`. -/
theorem th48 {seq seq1 : TarskiSet.{u}} (hs : isRealSequence seq) (h1 : isRealSequence seq1) :
    VALUED_1.fneg (VALUED_1.fdiv seq1 seq) = VALUED_1.fdiv (VALUED_1.fneg seq1) seq ∧
    VALUED_1.fdiv seq1 (VALUED_1.fneg seq) = VALUED_1.fneg (VALUED_1.fdiv seq1 seq) := by
  constructor
  · exact (th32 h1 (finv_isRealSequence hs)).1.symm
  · rw [VALUED_1.fdiv, th47 hs, ← th17]
    exact (th32 h1 (finv_isRealSequence hs)).2

/-- `SEQ_1:49` (`Th49`) — `seq1 /" seq + seq19 /" seq = (seq1 + seq19) /" seq` and subtraction analogue. -/
theorem th49 {seq seq1 seq19 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h19 : isRealSequence seq19) :
    VALUED_1.fadd (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq) =
      VALUED_1.fdiv (VALUED_1.fadd seq1 seq19) seq ∧
    VALUED_1.fsub (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq) =
      VALUED_1.fdiv (VALUED_1.fsub seq1 seq19) seq :=
  ⟨(th15 h1 h19 (finv_isRealSequence hs)).symm, (th20 h1 h19 (finv_isRealSequence hs)).symm⟩

/-- `SEQ_1:50` (`Th50`) — Addition and subtraction of fractions with non-zero denominators. -/
theorem th50 {seq seq1 seq9 seq19 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h9 : isRealSequence seq9) (h19 : isRealSequence seq19)
    (hnz : isNonZero seq) (hnz9 : isNonZero seq9) :
    VALUED_1.fadd (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq9) =
      VALUED_1.fdiv (VALUED_1.fadd (VALUED_1.fmul seq1 seq9) (VALUED_1.fmul seq19 seq)) (VALUED_1.fmul seq seq9) ∧
    VALUED_1.fsub (VALUED_1.fdiv seq1 seq) (VALUED_1.fdiv seq19 seq9) =
      VALUED_1.fdiv (VALUED_1.fsub (VALUED_1.fmul seq1 seq9) (VALUED_1.fmul seq19 seq)) (VALUED_1.fmul seq seq9) := by
  have hcomm : VALUED_1.fmul seq9 seq = VALUED_1.fmul seq seq9 :=
    (seq_eq_iff (fmul_isRealSequence h9 hs) (fmul_isRealSequence hs h9)).mpr fun n hn => by
      rw [fmul_apply h9 hs hn, fmul_apply hs h9 hn]
      exact XCMPLX_0.mul_comm (isRealSequence_apply_isComplex h9) (isRealSequence_apply_isComplex hs)
  rw [th43 hs h9 h1 hnz9, th43 h9 hs h19 hnz, hcomm]
  exact th49 (fmul_isRealSequence hs h9) (fmul_isRealSequence h1 h9) (fmul_isRealSequence h19 hs)

/-- `SEQ_1:51` (`Th51`) — `(seq19 /" seq) /" (seq9 /" seq1) = (seq19 (#) seq1) /" (seq (#) seq9)`. -/
theorem th51 {seq seq1 seq9 seq19 : TarskiSet.{u}} (hs : isRealSequence seq)
    (h1 : isRealSequence seq1) (h9 : isRealSequence seq9) (h19 : isRealSequence seq19) :
    VALUED_1.fdiv (VALUED_1.fdiv seq19 seq) (VALUED_1.fdiv seq9 seq1) =
      VALUED_1.fdiv (VALUED_1.fmul seq19 seq1) (VALUED_1.fmul seq seq9) := by
  rw [VALUED_1.fdiv, th40 h9 h1]
  exact th38 hs h9 h19 h1

/-- `SEQ_1:52` (`Th52`) — `abs (seq (#) seq9) = abs seq (#) abs seq9`. -/
theorem th52 {seq seq9 : TarskiSet.{u}} (hs : isRealSequence seq) (h9 : isRealSequence seq9) :
    VALUED_1.fabs (VALUED_1.fmul seq seq9) = VALUED_1.fmul (VALUED_1.fabs seq) (VALUED_1.fabs seq9) := by
  refine (seq_eq_iff (fabs_isRealSequence (fmul_isRealSequence hs h9))
    (fmul_isRealSequence (fabs_isRealSequence hs) (fabs_isRealSequence h9))).mpr fun n hn => ?_
  rw [fabs_apply (fmul_isRealSequence hs h9), fmul_apply hs h9 hn,
      fmul_apply (fabs_isRealSequence hs) (fabs_isRealSequence h9) hn,
      fabs_apply hs, fabs_apply h9]
  exact COMPLEX1.th65 (isRealSequence_apply_isComplex hs) (isRealSequence_apply_isComplex h9)

/-- `SEQ_1:53` (`Th53`) — `seq is non-zero → abs seq is non-zero`. -/
theorem th53 {seq : TarskiSet.{u}} (hs : isRealSequence seq) (hnz : isNonZero seq) :
    isNonZero (VALUED_1.fabs seq) := by
  refine (th4 (fabs_isRealSequence hs)).mpr fun n hn => ?_
  rw [fabs_apply hs]
  exact COMPLEX1.cabs_nonzero (isRealSequence_apply_isComplex hs) ((th4 hs).mp hnz n hn)

/-- `SEQ_1:54` (`Th54`) — `(abs seq)" = abs (seq")`. -/
theorem th54 {seq : TarskiSet.{u}} (hs : isRealSequence seq) :
    VALUED_1.finv (VALUED_1.fabs seq) = VALUED_1.fabs (VALUED_1.finv seq) := by
  refine (seq_eq_iff (finv_isRealSequence (fabs_isRealSequence hs))
    (fabs_isRealSequence (finv_isRealSequence hs))).mpr fun n hn => ?_
  rw [finv_apply (fabs_isRealSequence hs) hn, fabs_apply hs,
      fabs_apply (finv_isRealSequence hs), finv_apply hs hn]
  exact (COMPLEX1.th66 (isRealSequence_apply_isComplex hs)).symm

/-- `SEQ_1:55` (`Th55`) — `abs (seq9 /" seq) = abs seq9 /" abs seq`. -/
theorem th55 {seq seq9 : TarskiSet.{u}} (hs : isRealSequence seq) (h9 : isRealSequence seq9) :
    VALUED_1.fabs (VALUED_1.fdiv seq9 seq) = VALUED_1.fdiv (VALUED_1.fabs seq9) (VALUED_1.fabs seq) := by
  rw [VALUED_1.fdiv, th52 h9 (finv_isRealSequence hs), ← th54 hs]
  rfl

/-- `SEQ_1:56` (`Th56`) — `abs (r (#) seq) = |.r.| (#) abs seq`. -/
theorem th56 {r seq : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hs : isRealSequence seq) :
    VALUED_1.fabs (VALUED_1.smul r seq) = VALUED_1.smul (COMPLEX1.cabs r) (VALUED_1.fabs seq) := by
  refine (seq_eq_iff (fabs_isRealSequence (smul_isRealSequence hr hs))
    (smul_isRealSequence (COMPLEX1.cabs_isReal r) (fabs_isRealSequence hs))).mpr fun n hn => ?_
  rw [fabs_apply (smul_isRealSequence hr hs), smul_apply hr hs hn,
      smul_apply (COMPLEX1.cabs_isReal r) (fabs_isRealSequence hs) hn, fabs_apply hs]
  exact COMPLEX1.th65 (rC hr) (isRealSequence_apply_isComplex hs)

end SEQ_1
