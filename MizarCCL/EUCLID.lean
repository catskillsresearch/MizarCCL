module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.COMPLEX1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.BINOP_1
public import MizarCCL.BINOP_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.SQUARE_1
public import MizarCCL.RVSUM_1
public import MizarCCL.STRUCT_0
public import MizarCCL.METRIC_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.PCOMPS_1
public import MizarCCL.TOPMETR
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLVECT_4
public import MizarCCL.FUNCSDOM
public import MizarCCL.RLTOPSP1

/-!
# EUCLID — The Euclidean Space

Translation of Mizar MML article `EUCLID` (by Agata Darmochwał, 1991).
Covers all definitions (`REALn`, `absreal`, `zeroVec` `0*n`, `norm` `|.f.|`,
`Pitag_dist`, `Euclid`, `TOP_REAL`, `coord1`/`coord2`, `point2` `|[x,y]|`,
`oneVec` `1*n`, `oneREAL`), all theorems (`th4`–`th77`, with `th1`–`th3` and
`th35` canceled in MML), and all cluster registrations.
-/

@[expose] public section

universe u

namespace EUCLID

open PRE_TOPC RLVECT_1 RLTOPSP1

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 "-ᶜ " => XCMPLX_0.neg

/-! ## Local Helpers -/

theorem zero_isNatural : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp zero_isNatural)

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    simp only [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact False.elim ((XBOOLE_0.empty_iff x).mp h)
      · exact h
  rw [h1]; exact ORDINAL1.succ_isNatural zero_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp one_isNatural)

private theorem num1_isNatural : ORDINAL1.isNatural (CARD_1.num1 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural zero_isNatural

theorem two_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural num1_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp (ORDINAL1.succ_isNatural one_isNatural))

private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  NUMBERS.th11 _ hx

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  NUMBERS.th31 _ hx

private theorem real_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_isReal)

private theorem add_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem mul_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ (∅ : TarskiSet.{u}) = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal]; exact ARYTM_0.th12 ha zero_isReal rfl

private theorem one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_real one_isReal ha, ARYTM_0.mul_comm one_isReal ha]; exact ARYTM_0.th19 ha one_isReal rfl

private theorem mul_one_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_comm (real_isComplex ha) (real_isComplex one_isReal)]
  exact one_mul_real ha

private theorem sub_def (a b : TarskiSet.{u}) : a -ᶜ b = a +ᶜ (-ᶜ b) := rfl

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  (SUBSET_1.def1 x X).mpr (Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩)

private theorem elem_mem {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X := by
  rcases (SUBSET_1.def1 x X).mp hx with ⟨h0, _⟩ | ⟨_, hm⟩
  · exact False.elim (hX (TARSKI.th1 fun y => ⟨fun hy => False.elim (h0 ⟨y, hy⟩),
      fun hy => False.elim ((XBOOLE_0.empty_iff y).mp hy)⟩))
  · exact hm

private theorem neg_neg_complex {z : TarskiSet.{u}} (hz : XCMPLX_0.isComplex z) :
    -ᶜ (-ᶜ z) = z := by
  have h1 := XCMPLX_0.def6 (XCMPLX_0.neg_isComplex hz)
  have h2 := XCMPLX_0.def6 hz
  exact XCMPLX_1.th2 (XCMPLX_0.neg_isComplex (XCMPLX_0.neg_isComplex hz)) hz (XCMPLX_0.neg_isComplex hz)
    (by rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.neg_isComplex hz)) (XCMPLX_0.neg_isComplex hz),
            h1, h2])

private theorem inter_self (A : TarskiSet.{u}) : A ∩ A = A :=
  TARSKI.th1 fun x => ⟨fun h => ((XBOOLE_0.def4 A A x).mp h).1,
    fun h => (XBOOLE_0.def4 A A x).mpr ⟨h, h⟩⟩

private theorem isRealFinSeq_of_realValued {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hrv : VALUED_0.isRealValued f) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL f :=
  ⟨hf, hrv⟩

private theorem isComplexValued_of_realValued {f : TarskiSet.{u}}
    (hrv : VALUED_0.isRealValued f) : VALUED_0.isComplexValued f :=
  fun y hy => NUMBERS.th11 y (hrv y hy)

private theorem apply_isReal_of_realFinSeq {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) (i : TarskiSet.{u}) :
    XREAL_0.isReal (FUNCT_1.apply f i) := by
  by_cases hi : i ∈ RELAT_1.dom f
  · exact hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨i, hi, rfl⟩)
  · rw [FUNCT_1.apply_of_not_mem hi]; exact zero_isReal

private theorem isFinSeq_eq_ext {f g : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequence f) (hg : FINSEQ_1.isFinSequence g)
    (hdom : RELAT_1.dom f = RELAT_1.dom g)
    (happ : ∀ i, i ∈ RELAT_1.dom f → FUNCT_1.apply f i = FUNCT_1.apply g i) : f = g :=
  FUNCT_1.th2 hf.1 hg.1 hdom happ

private theorem tuple_dom {n x : TarskiSet.{u}} (hx : FINSEQ_2.isTupleOf n NUMBERS.REAL x) :
    RELAT_1.dom x = FINSEQ_1.Seg n := by
  rw [← hx.2]; exact (FINSEQ_1.def3 hx.1.1).symm

private theorem fadd_isTuple {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n NUMBERS.REAL x) (hy : FINSEQ_2.isTupleOf n NUMBERS.REAL y) :
    FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fadd x y) :=
  RVSUM_1.fadd_isTupleOf_REAL hn hx hy

private theorem fneg_isTuple {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n NUMBERS.REAL x) :
    FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fneg x) :=
  RVSUM_1.fneg_isTupleOf_REAL hn hx

private theorem fsub_isTuple {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n NUMBERS.REAL x) (hy : FINSEQ_2.isTupleOf n NUMBERS.REAL y) :
    FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fsub x y) := by
  have hfun := VALUED_1.fsub_isFunction x y
  have hdom : RELAT_1.dom (VALUED_1.fsub x y) = FINSEQ_1.Seg n := by
    rw [VALUED_1.th12, tuple_dom hx, tuple_dom hy, inter_self _]
  have hfs : FINSEQ_1.isFinSequence (VALUED_1.fsub x y) := ⟨hfun, n, hn, hdom⟩
  have hrng : RELAT_1.rng (VALUED_1.fsub x y) ⊆ NUMBERS.REAL := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hv
    rw [VALUED_1.th13 hy.1.1.1 (isComplexValued_of_realValued hy.1.2) hi]
    exact XREAL_0.sub_isReal (apply_isReal_of_realFinSeq hx.1 i) (apply_isReal_of_realFinSeq hy.1 i)
  exact ⟨⟨hfs, hrng⟩, FINSEQ_1.len_eq_of_dom hfs hn hdom⟩

private theorem smul_isTuple {n r x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hr : XREAL_0.isReal r) (hx : FINSEQ_2.isTupleOf n NUMBERS.REAL x) :
    FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.smul r x) := by
  have hfun := VALUED_1.smul_isFunction r x
  have hdom : RELAT_1.dom (VALUED_1.smul r x) = FINSEQ_1.Seg n := by
    rw [VALUED_1.def5_dom, tuple_dom hx]
  have hfs : FINSEQ_1.isFinSequence (VALUED_1.smul r x) := ⟨hfun, n, hn, hdom⟩
  have hrng : RELAT_1.rng (VALUED_1.smul r x) ⊆ NUMBERS.REAL := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hv
    rw [VALUED_1.def5_apply hi]
    exact XREAL_0.mul_isReal hr (apply_isReal_of_realFinSeq hx.1 i)
  exact ⟨⟨hfs, hrng⟩, FINSEQ_1.len_eq_of_dom hfs hn hdom⟩

private theorem fsq_isFinSeqOf_REAL {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.fsq f) := by
  have hfun := VALUED_1.fsq_isFunction f
  have hdom : RELAT_1.dom (VALUED_1.fsq f) = RELAT_1.dom f :=
    (VALUED_1.th11 hf.1.1 (isComplexValued_of_realValued hf.2)).1
  have hfs : FINSEQ_1.isFinSequence (VALUED_1.fsq f) := by
    obtain ⟨n, hn, hdn⟩ := hf.1.2
    exact ⟨hfun, n, hn, hdom.trans hdn⟩
  have hrng : RELAT_1.rng (VALUED_1.fsq f) ⊆ NUMBERS.REAL := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hv
    rw [(VALUED_1.th11 hf.1.1 (isComplexValued_of_realValued hf.2)).2 i]
    exact SQUARE_1.sq_isReal (apply_isReal_of_realFinSeq hf i)
  exact ⟨hfs, hrng⟩

private theorem fsq_isTuple {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n NUMBERS.REAL x) :
    FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fsq x) := by
  have hfs := fsq_isFinSeqOf_REAL hx.1
  have hdom : RELAT_1.dom (VALUED_1.fsq x) = FINSEQ_1.Seg n :=
    (VALUED_1.th11 hx.1.1.1 (isComplexValued_of_realValued hx.1.2)).1.trans (tuple_dom hx)
  exact ⟨hfs, FINSEQ_1.len_eq_of_dom hfs.1 hn hdom⟩

private theorem fabs_isFinSeqOf_REAL {f : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.fabs f) := by
  have hfun := VALUED_1.fabs_isFunction f
  have hdom : RELAT_1.dom (VALUED_1.fabs f) = RELAT_1.dom f := VALUED_1.def11_dom f
  have hfs : FINSEQ_1.isFinSequence (VALUED_1.fabs f) := by
    obtain ⟨n, hn, hdn⟩ := hf.1.2
    exact ⟨hfun, n, hn, hdom.trans hdn⟩
  have hrng : RELAT_1.rng (VALUED_1.fabs f) ⊆ NUMBERS.REAL := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hv
    rw [VALUED_1.def11_apply hi]
    exact COMPLEX1.cabs_isReal (FUNCT_1.apply f i)
  exact ⟨hfs, hrng⟩

private theorem fabs_isTuple {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : FINSEQ_2.isTupleOf n NUMBERS.REAL x) :
    FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fabs x) := by
  have hfs := fabs_isFinSeqOf_REAL hx.1
  have hdom : RELAT_1.dom (VALUED_1.fabs x) = FINSEQ_1.Seg n :=
    (VALUED_1.def11_dom x).trans (tuple_dom hx)
  exact ⟨hfs, FINSEQ_1.len_eq_of_dom hfs.1 hn hdom⟩

private theorem sq_cabs {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    SQUARE_1.sq (COMPLEX1.cabs a) = SQUARE_1.sq a :=
  COMPLEX1.th75 ha

private theorem sqrt_sq_eq_cabs {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    SQUARE_1.sqrt (SQUARE_1.sq a) = COMPLEX1.cabs a :=
  SQUARE_1.def2_uniq (SQUARE_1.sq_isReal ha) (COMPLEX1.cabs_isReal a) (XREAL_1.th63 ha)
    (COMPLEX1.th46 (real_isComplex ha)) (COMPLEX1.th75 ha)

/-! ## Section 1: `REAL n`, `absreal`, `0*n`, and Euclidean Norm `|.f.|` (`Def1`–`Def5`, `Th4`–`Th19`) -/

/-- `EUCLID:def 1`: `REAL n = n-tuples_on REAL`. -/
noncomputable def REALn (n : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_2.tuplesOn n NUMBERS.REAL

/-- Registration: `REAL n` is a `FinSequenceSet of REAL`. -/
theorem REALn_isFinSequenceSetOf (n : TarskiSet.{u}) :
    FINSEQ_2.isFinSequenceSetOf NUMBERS.REAL (REALn n) :=
  FINSEQ_2.tuplesOn_isFinSequenceSetOf n NUMBERS.REAL

/-- `EUCLID:def 4`: `0*n = n |-> 0`. -/
noncomputable def zeroVec (n : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_2.constSeq n (∅ : TarskiSet.{u})

theorem zeroVec_mem_REALn {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    zeroVec n ∈ REALn n := by
  rw [REALn, FINSEQ_2.mem_tuplesOn_iff]
  have hfs := FINSEQ_2.constSeq_isFinSequence hn (∅ : TarskiSet.{u})
  have hrng : RELAT_1.rng (zeroVec n) ⊆ NUMBERS.REAL := by
    intro y hy
    have hsub := (FUNCOP_1.th13 (FINSEQ_1.Seg n) (∅ : TarskiSet.{u})).2 y hy
    rw [(TARSKI.def1 _ _).mp hsub]; exact zero_isReal
  exact ⟨⟨hfs, hrng⟩, FINSEQ_2.constSeq_len hn _⟩

/-- Registration: `REAL n` is non-empty for every natural `n`. -/
theorem REALn_nonempty {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    REALn n ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (zeroVec n)).mp (h ▸ zeroVec_mem_REALn hn)

/-- Registration: every element of `REAL n` has length `n`. -/
theorem mem_REALn_len {n x : TarskiSet.{u}} (hx : x ∈ REALn n) :
    FINSEQ_1.len x = n :=
  ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx).2

/-- Registration: `REAL n` is `FinSequence`-membered and real-functions-membered. -/
theorem REALn_finSequence_membered (n : TarskiSet.{u}) :
    ∀ x, x ∈ REALn n → FINSEQ_1.isFinSequence x ∧ VALUED_0.isRealValued x := by
  intro x hx
  have h := ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx).1
  exact ⟨h.1, h.2⟩

/-- `EUCLID:def 2` existence: `absreal : REAL → REAL`, `r ↦ |r|`. -/
theorem absreal_exists :
    ∃ f, FUNCT_2.isFunctionOf f NUMBERS.REAL NUMBERS.REAL ∧
      ∀ r, XREAL_0.isReal r → FUNCT_1.apply f r = COMPLEX1.cabs r := by
  have hcond : ∀ r, r ∈ NUMBERS.REAL → COMPLEX1.cabs r ∈ NUMBERS.REAL :=
    fun r _ => COMPLEX1.cabs_isReal r
  obtain ⟨f, hfn, happ⟩ := FUNCT_2.sch_Lambda1 NUMBERS.REAL NUMBERS.REAL COMPLEX1.cabs hcond
  exact ⟨f, hfn, happ⟩

/-- `EUCLID:def 2`: `absreal : REAL → REAL`. -/
noncomputable def absreal : TarskiSet.{u} :=
  Classical.choose absreal_exists

theorem absreal_isFunctionOf :
    FUNCT_2.isFunctionOf (absreal : TarskiSet.{u}) NUMBERS.REAL NUMBERS.REAL :=
  (Classical.choose_spec absreal_exists).1

theorem def2 {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    FUNCT_1.apply (absreal : TarskiSet.{u}) r = COMPLEX1.cabs r :=
  (Classical.choose_spec absreal_exists).2 r hr

/-- `EUCLID:def 3`: for a real-valued `FinSequence` `x`, `abs x = absreal * x`. -/
theorem def3 {x : TarskiSet.{u}} (hx : FINSEQ_1.isFinSequenceOf NUMBERS.REAL x) :
    VALUED_1.fabs x = RELAT_1.comp x (absreal : TarskiSet.{u}) := by
  have hfun1 := VALUED_1.fabs_isFunction x
  have habs_fun := FUNCT_2.functionOf_isFunction absreal_isFunctionOf
  have habs_dom : RELAT_1.dom (absreal : TarskiSet.{u}) = NUMBERS.REAL :=
    absreal_isFunctionOf.2.1 real_nonempty
  have hfun2 := FUNCT_1.comp_isFunction hx.1.1 habs_fun
  have hdom : RELAT_1.dom (VALUED_1.fabs x) = RELAT_1.dom (RELAT_1.comp x absreal) := by
    rw [VALUED_1.def11_dom]
    apply TARSKI.th1; intro i
    rw [FUNCT_1.th11 hx.1.1.2, habs_dom]
    exact ⟨fun hi => ⟨hi, hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨i, hi, rfl⟩)⟩, fun h => h.1⟩
  apply FUNCT_1.th2 hfun1 hfun2 hdom
  intro i hi
  have hix : i ∈ RELAT_1.dom x := VALUED_1.def11_dom x ▸ hi
  rw [VALUED_1.def11_apply hi, FUNCT_1.th13 hx.1.1.2 habs_fun.2 hix, def2 (hx.2 _ ((FUNCT_1.def3 hx.1.1.2).mpr ⟨i, hix, rfl⟩))]

/-- Closure of `REAL n` under negation, addition, scalar multiplication, `fabs`, `fsq`. -/
theorem fneg_mem_REALn {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ REALn n) :
    VALUED_1.fneg x ∈ REALn n :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mpr
    (fneg_isTuple hn ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx))

theorem fadd_mem_REALn {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : x ∈ REALn n) (hy : y ∈ REALn n) : VALUED_1.fadd x y ∈ REALn n :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mpr
    (fadd_isTuple hn ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx)
      ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL y).mp hy))

theorem fsub_mem_REALn {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : x ∈ REALn n) (hy : y ∈ REALn n) : VALUED_1.fsub x y ∈ REALn n :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mpr
    (fsub_isTuple hn ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx)
      ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL y).mp hy))

theorem smul_mem_REALn {n r x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hr : XREAL_0.isReal r) (hx : x ∈ REALn n) : VALUED_1.smul r x ∈ REALn n :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mpr
    (smul_isTuple hn hr ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx))

theorem fabs_mem_REALn {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ REALn n) :
    VALUED_1.fabs x ∈ REALn n :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mpr
    (fabs_isTuple hn ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx))

theorem fsq_mem_REALn {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ REALn n) :
    VALUED_1.fsq x ∈ REALn n :=
  (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mpr
    (fsq_isTuple hn ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx))

/-- `EUCLID:def 5`: Euclidean norm `|.f.| = sqrt (Sum (sqr f))`. -/
noncomputable def norm (f : TarskiSet.{u}) : TarskiSet.{u} :=
  SQUARE_1.sqrt (RVSUM_1.Sum (VALUED_1.fsq f))

theorem norm_isReal (f : TarskiSet.{u}) : XREAL_0.isReal (norm f) :=
  SQUARE_1.sqrt_isReal _

/-- `EUCLID:Lm1`: every real-valued `FinSequence` `f` lies in `REAL (len f)`. -/
theorem lm1 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    f ∈ REALn (FINSEQ_1.len f) :=
  FINSEQ_2.th92 hf

-- Theorems 1–3 are canceled in MML (`canceled 3`).

/-- `EUCLID:4` (`Th4`): `abs (0*n) = n |-> 0`. -/
theorem th4 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    VALUED_1.fabs (zeroVec n) = FINSEQ_2.constSeq n (∅ : TarskiSet.{u}) := by
  have h0 := ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (zeroVec_mem_REALn hn))
  have hdom : RELAT_1.dom (VALUED_1.fabs (zeroVec n)) = RELAT_1.dom (zeroVec n) :=
    VALUED_1.def11_dom _
  apply isFinSeq_eq_ext (fabs_isFinSeqOf_REAL h0.1).1 h0.1.1 hdom
  intro i hi
  have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom h0 ▸ (VALUED_1.def11_dom _ ▸ hi)
  rw [VALUED_1.def11_apply hi, zeroVec, FINSEQ_2.th57 hiSeg, COMPLEX1.th44]

/-- `EUCLID:5` (`Th5`): for any complex-valued function `f`, `abs (-f) = abs f`. -/
theorem th5 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hcv : VALUED_0.isComplexValued f) :
    VALUED_1.fabs (VALUED_1.fneg f) = VALUED_1.fabs f := by
  have hdom : RELAT_1.dom (VALUED_1.fabs (VALUED_1.fneg f)) = RELAT_1.dom (VALUED_1.fabs f) := by
    rw [VALUED_1.def11_dom, (VALUED_1.th8 hf hcv).1, VALUED_1.def11_dom]
  apply FUNCT_1.th2 (VALUED_1.fabs_isFunction _) (VALUED_1.fabs_isFunction _) hdom
  intro i hi
  have hia : i ∈ RELAT_1.dom (VALUED_1.fabs f) := hdom ▸ hi
  rw [VALUED_1.def11_apply hi, VALUED_1.def11_apply hia, (VALUED_1.th8 hf hcv).2 i]
  have hi' : i ∈ RELAT_1.dom f := by rw [← VALUED_1.def11_dom f]; exact hia
  exact COMPLEX1.th52 (hcv _ ((FUNCT_1.def3 hf.2).mpr ⟨i, hi', rfl⟩))

/-- `EUCLID:6` (`Th6`): `abs (r * f) = |r| * (abs f)`. -/
theorem th6 {r f : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    VALUED_1.fabs (VALUED_1.smul r f) = VALUED_1.smul (COMPLEX1.cabs r) (VALUED_1.fabs f) := by
  have hdom : RELAT_1.dom (VALUED_1.fabs (VALUED_1.smul r f)) =
      RELAT_1.dom (VALUED_1.smul (COMPLEX1.cabs r) (VALUED_1.fabs f)) := by
    rw [VALUED_1.def11_dom, VALUED_1.def5_dom, VALUED_1.def5_dom, VALUED_1.def11_dom]
  apply FUNCT_1.th2 (VALUED_1.fabs_isFunction _) (VALUED_1.smul_isFunction _ _) hdom
  intro i hi
  have his : i ∈ RELAT_1.dom (VALUED_1.smul r f) := VALUED_1.def11_dom _ ▸ hi
  have hia : i ∈ RELAT_1.dom (VALUED_1.fabs f) := by rw [VALUED_1.def11_dom]; rw [VALUED_1.def5_dom] at his; exact his
  have hiR : i ∈ RELAT_1.dom (VALUED_1.smul (COMPLEX1.cabs r) (VALUED_1.fabs f)) := hdom ▸ hi
  rw [VALUED_1.def11_apply hi, VALUED_1.def5_apply his, VALUED_1.def5_apply hiR,
      VALUED_1.def11_apply hia]
  exact COMPLEX1.th65 (real_isComplex hr) (real_isComplex (apply_isReal_of_realFinSeq hf i))

/-- `EUCLID:7` (`Th7`): `|.0*n.| = 0`. -/
theorem th7 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    norm (zeroVec n) = (∅ : TarskiSet.{u}) := by
  have h0 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (zeroVec_mem_REALn hn)
  have hsq : VALUED_1.fsq (zeroVec n) = FINSEQ_2.constSeq n (∅ : TarskiSet.{u}) := by
    have hdom : RELAT_1.dom (VALUED_1.fsq (zeroVec n)) = RELAT_1.dom (zeroVec n) :=
      (VALUED_1.th11 h0.1.1.1 (isComplexValued_of_realValued h0.1.2)).1
    apply isFinSeq_eq_ext (fsq_isFinSeqOf_REAL h0.1).1 h0.1.1 hdom
    intro i hi
    have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom h0 ▸ (hdom ▸ hi)
    rw [(VALUED_1.th11 h0.1.1.1 (isComplexValued_of_realValued h0.1.2)).2 i,
        zeroVec, FINSEQ_2.th57 hiSeg, SQUARE_1.sq, mul_zero_real zero_isReal]
  unfold norm
  rw [hsq, RVSUM_1.th81 hn, SQUARE_1.th17]

/-- `EUCLID:8` (`Th8`): `|.x.| = 0 → x = 0*n` for `x ∈ REAL n`. -/
theorem th8 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ REALn n)
    (h0 : norm x = (∅ : TarskiSet.{u})) : x = zeroVec n := by
  have hxt := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx
  have hsum_r := RVSUM_1.Sum_isReal (fsq_isFinSeqOf_REAL hxt.1)
  have hsum_nn := RVSUM_1.th86 hxt.1
  have hsum0 : RVSUM_1.Sum (VALUED_1.fsq x) = ∅ := SQUARE_1.th24 hsum_r hsum_nn h0
  exact RVSUM_1.th91 hn hxt hsum0

/-- `EUCLID:9` (`Th9`): `0 ≤ |.f.|`. -/
theorem th9 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    (∅ : TarskiSet.{u}) ≤ᵉ norm f :=
  (SQUARE_1.def2 (RVSUM_1.Sum_isReal (fsq_isFinSeqOf_REAL hf)) (RVSUM_1.th86 hf)).1

/-- `EUCLID:10` (`Th10`): `|.-f.| = |.f.|`. -/
theorem th10 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    norm (VALUED_1.fneg f) = norm f := by
  have hnf := RVSUM_1.fneg_isFinSeqOf_REAL hf
  have hsq : VALUED_1.fsq (VALUED_1.fneg f) = VALUED_1.fsq f := by
    have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.fneg f)) = RELAT_1.dom (VALUED_1.fsq f) := by
      rw [(VALUED_1.th11 hnf.1.1 (isComplexValued_of_realValued hnf.2)).1,
          (VALUED_1.th11 hf.1.1 (isComplexValued_of_realValued hf.2)).1,
          (VALUED_1.th8 hf.1.1 (isComplexValued_of_realValued hf.2)).1]
    apply isFinSeq_eq_ext (fsq_isFinSeqOf_REAL hnf).1 (fsq_isFinSeqOf_REAL hf).1 hdom
    intro i _
    rw [(VALUED_1.th11 hnf.1.1 (isComplexValued_of_realValued hnf.2)).2 i,
        (VALUED_1.th11 hf.1.1 (isComplexValued_of_realValued hf.2)).2 i,
        (VALUED_1.th8 hf.1.1 (isComplexValued_of_realValued hf.2)).2 i, SQUARE_1.sq, SQUARE_1.sq]
    have hci := real_isComplex (apply_isReal_of_realFinSeq hf i)
    rw [XCMPLX_1.th174 hci (XCMPLX_0.neg_isComplex hci),
        XCMPLX_0.mul_comm hci (XCMPLX_0.neg_isComplex hci),
        XCMPLX_1.th174 hci hci,
        neg_neg_complex (XCMPLX_0.mul_isComplex hci hci)]
  unfold norm; rw [hsq]

/-- `EUCLID:11` (`Th11`): `|.r * f.| = |r| * |.f.|`. -/
theorem th11 {r f : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    norm (VALUED_1.smul r f) = COMPLEX1.cabs r *ᶜ norm f := by
  have hrf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL (VALUED_1.smul r f) := by
    have hfun := VALUED_1.smul_isFunction r f
    obtain ⟨n, hn, hdom⟩ := hf.1.2
    have hfs : FINSEQ_1.isFinSequence (VALUED_1.smul r f) := ⟨hfun, n, hn, (VALUED_1.def5_dom r f).trans hdom⟩
    have hrng : RELAT_1.rng (VALUED_1.smul r f) ⊆ NUMBERS.REAL := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hv
      rw [VALUED_1.def5_apply hi]
      exact XREAL_0.mul_isReal hr (apply_isReal_of_realFinSeq hf i)
    exact ⟨hfs, hrng⟩
  have hsq : VALUED_1.fsq (VALUED_1.smul r f) = VALUED_1.smul (SQUARE_1.sq r) (VALUED_1.fsq f) := by
    have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.smul r f)) =
        RELAT_1.dom (VALUED_1.smul (SQUARE_1.sq r) (VALUED_1.fsq f)) := by
      rw [(VALUED_1.th11 hrf.1.1 (isComplexValued_of_realValued hrf.2)).1,
          VALUED_1.def5_dom, VALUED_1.def5_dom,
          (VALUED_1.th11 hf.1.1 (isComplexValued_of_realValued hf.2)).1]
    apply FUNCT_1.th2 (VALUED_1.fsq_isFunction _) (VALUED_1.smul_isFunction _ _) hdom
    intro i hi
    have his : i ∈ RELAT_1.dom (VALUED_1.smul r f) := by
      rw [← (VALUED_1.th11 hrf.1.1 (isComplexValued_of_realValued hrf.2)).1]; exact hi
    have hiR : i ∈ RELAT_1.dom (VALUED_1.smul (SQUARE_1.sq r) (VALUED_1.fsq f)) := hdom ▸ hi
    rw [(VALUED_1.th11 hrf.1.1 (isComplexValued_of_realValued hrf.2)).2 i,
        VALUED_1.def5_apply his, VALUED_1.def5_apply hiR,
        (VALUED_1.th11 hf.1.1 (isComplexValued_of_realValued hf.2)).2 i,
        SQUARE_1.sq, SQUARE_1.sq, SQUARE_1.sq]
    have hcr := real_isComplex hr
    have hci := real_isComplex (apply_isReal_of_realFinSeq hf i)
    calc (r *ᶜ FUNCT_1.apply f i) *ᶜ (r *ᶜ FUNCT_1.apply f i)
        = ((r *ᶜ FUNCT_1.apply f i) *ᶜ r) *ᶜ FUNCT_1.apply f i :=
          XCMPLX_1.th4 (XCMPLX_0.mul_isComplex hcr hci) hcr hci
      _ = (r *ᶜ (r *ᶜ FUNCT_1.apply f i)) *ᶜ FUNCT_1.apply f i := by
          rw [XCMPLX_0.mul_comm (XCMPLX_0.mul_isComplex hcr hci) hcr]
      _ = ((r *ᶜ r) *ᶜ FUNCT_1.apply f i) *ᶜ FUNCT_1.apply f i := by
          rw [XCMPLX_1.th4 hcr hcr hci]
      _ = (r *ᶜ r) *ᶜ (FUNCT_1.apply f i *ᶜ FUNCT_1.apply f i) :=
          (XCMPLX_1.th4 (XCMPLX_0.mul_isComplex hcr hcr) hci hci).symm
  unfold norm
  rw [hsq, RVSUM_1.th87 (SQUARE_1.sq_isReal hr) (fsq_isFinSeqOf_REAL hf),
      SQUARE_1.th29 (SQUARE_1.sq_isReal hr) (RVSUM_1.Sum_isReal (fsq_isFinSeqOf_REAL hf))
        (XREAL_1.th63 hr) (RVSUM_1.th86 hf),
      sqrt_sq_eq_cabs hr]

/-- Helper: `(a + b)^2 = a^2 + 2*(a*b) + b^2`. -/
private theorem expand_sq_add {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    SQUARE_1.sq (a +ᶜ b) = (SQUARE_1.sq a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ SQUARE_1.sq b := by
  have hca := real_isComplex ha
  have hcb := real_isComplex hb
  have hcab := XCMPLX_0.add_isComplex hca hcb
  have haa := XCMPLX_0.mul_isComplex hca hca
  have hab := XCMPLX_0.mul_isComplex hca hcb
  have hbb := XCMPLX_0.mul_isComplex hcb hcb
  have h2c := real_isComplex two_isReal
  simp only [SQUARE_1.sq]
  calc (a +ᶜ b) *ᶜ (a +ᶜ b)
      = (a +ᶜ b) *ᶜ a +ᶜ (a +ᶜ b) *ᶜ b := XCMPLX_1.th8 hcab hca hcb
    _ = a *ᶜ (a +ᶜ b) +ᶜ b *ᶜ (a +ᶜ b) := by
          rw [XCMPLX_0.mul_comm hcab hca, XCMPLX_0.mul_comm hcab hcb]
    _ = (a *ᶜ a +ᶜ a *ᶜ b) +ᶜ (b *ᶜ a +ᶜ b *ᶜ b) := by
          rw [XCMPLX_1.th8 hca hca hcb, XCMPLX_1.th8 hcb hca hcb]
    _ = (a *ᶜ a +ᶜ a *ᶜ b) +ᶜ (a *ᶜ b +ᶜ b *ᶜ b) := by rw [XCMPLX_0.mul_comm hcb hca]
    _ = a *ᶜ a +ᶜ (a *ᶜ b +ᶜ (a *ᶜ b +ᶜ b *ᶜ b)) :=
          (XCMPLX_1.th1 haa hab (XCMPLX_0.add_isComplex hab hbb)).symm
    _ = a *ᶜ a +ᶜ ((a *ᶜ b +ᶜ a *ᶜ b) +ᶜ b *ᶜ b) := by
          rw [XCMPLX_1.th1 hab hab hbb]
    _ = a *ᶜ a +ᶜ (XCMPLX_1.two *ᶜ (a *ᶜ b) +ᶜ b *ᶜ b) := by
          rw [← XCMPLX_1.th11 hab]
    _ = (a *ᶜ a +ᶜ XCMPLX_1.two *ᶜ (a *ᶜ b)) +ᶜ b *ᶜ b :=
          XCMPLX_1.th1 haa (XCMPLX_0.mul_isComplex h2c hab) hbb

/-- `EUCLID:12` (`Th12`): Triangle inequality `|.x1 + x2.| ≤ |.x1.| + |.x2.|`. -/
theorem th12 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) :
    norm (VALUED_1.fadd x1 x2) ≤ᵉ norm x1 +ᶜ norm x2 := by
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x1).mp hx1
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  have ht12 := fadd_isTuple hn ht1 ht2
  have hmlt_t : FINSEQ_2.isTupleOf n NUMBERS.REAL (VALUED_1.fmul x1 x2) := by
    have hfun := VALUED_1.fmul_isFunction x1 x2
    have hdom : RELAT_1.dom (VALUED_1.fmul x1 x2) = FINSEQ_1.Seg n := by
      rw [VALUED_1.def4_dom, tuple_dom ht1, tuple_dom ht2, inter_self _]
    have hfs : FINSEQ_1.isFinSequence (VALUED_1.fmul x1 x2) := ⟨hfun, n, hn, hdom⟩
    have hrng : RELAT_1.rng (VALUED_1.fmul x1 x2) ⊆ NUMBERS.REAL := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hv
      rw [VALUED_1.def4_apply hi]
      exact XREAL_0.mul_isReal (apply_isReal_of_realFinSeq ht1.1 i) (apply_isReal_of_realFinSeq ht2.1 i)
    exact ⟨⟨hfs, hrng⟩, FINSEQ_1.len_eq_of_dom hfs hn hdom⟩
  -- sqr(x1 + x2) = (sqr x1 + 2 * (x1 * x2)) + sqr x2
  have hsq1 := fsq_isTuple hn ht1
  have hsq2 := fsq_isTuple hn ht2
  have h2m := smul_isTuple hn two_isReal hmlt_t
  have hsq_eq : VALUED_1.fsq (VALUED_1.fadd x1 x2) =
      VALUED_1.fadd (VALUED_1.fadd (VALUED_1.fsq x1) (VALUED_1.smul XCMPLX_1.two (VALUED_1.fmul x1 x2)))
        (VALUED_1.fsq x2) := by
    have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.fadd x1 x2)) =
        RELAT_1.dom (VALUED_1.fadd (VALUED_1.fadd (VALUED_1.fsq x1) (VALUED_1.smul XCMPLX_1.two (VALUED_1.fmul x1 x2))) (VALUED_1.fsq x2)) := by
      rw [tuple_dom (fsq_isTuple hn ht12), tuple_dom (fadd_isTuple hn (fadd_isTuple hn hsq1 h2m) hsq2)]
    apply isFinSeq_eq_ext (fsq_isTuple hn ht12).1.1 (fadd_isTuple hn (fadd_isTuple hn hsq1 h2m) hsq2).1.1 hdom
    intro i hi
    have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom (fsq_isTuple hn ht12) ▸ hi
    rw [(VALUED_1.th11 ht12.1.1.1 (isComplexValued_of_realValued ht12.1.2)).2 i,
        VALUED_1.def1_apply (tuple_dom ht12 ▸ hiSeg),
        VALUED_1.def1_apply (tuple_dom (fadd_isTuple hn (fadd_isTuple hn hsq1 h2m) hsq2) ▸ hiSeg),
        VALUED_1.def1_apply (tuple_dom (fadd_isTuple hn hsq1 h2m) ▸ hiSeg),
        (VALUED_1.th11 ht1.1.1.1 (isComplexValued_of_realValued ht1.1.2)).2 i,
        VALUED_1.def5_apply (tuple_dom h2m ▸ hiSeg),
        VALUED_1.def4_apply (tuple_dom hmlt_t ▸ hiSeg),
        (VALUED_1.th11 ht2.1.1.1 (isComplexValued_of_realValued ht2.1.2)).2 i]
    exact expand_sq_add (apply_isReal_of_realFinSeq ht1.1 i) (apply_isReal_of_realFinSeq ht2.1 i)
  -- Sum sqr(x1 + x2) = (Sum sqr x1 + 2 * Sum(x1 * x2)) + Sum sqr x2
  have hS1 := RVSUM_1.Sum_isReal hsq1.1
  have hS2 := RVSUM_1.Sum_isReal hsq2.1
  have hSm := RVSUM_1.Sum_isReal hmlt_t.1
  have hS1nn := RVSUM_1.th86 ht1.1
  have hS2nn := RVSUM_1.th86 ht2.1
  have hS12nn := RVSUM_1.th86 ht12.1
  have hsum_eq : RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fadd x1 x2)) =
      (RVSUM_1.Sum (VALUED_1.fsq x1) +ᶜ XCMPLX_1.two *ᶜ RVSUM_1.Sum (VALUED_1.fmul x1 x2)) +ᶜ
        RVSUM_1.Sum (VALUED_1.fsq x2) := by
    rw [hsq_eq, RVSUM_1.th89 hn (fadd_isTuple hn hsq1 h2m) hsq2,
        RVSUM_1.th89 hn hsq1 h2m, RVSUM_1.th87 two_isReal hmlt_t.1]
  -- By Cauchy-Schwarz (RVSUM_1.th92): (Sum(x1*x2))^2 ≤ (Sum sqr x1)*(Sum sqr x2)
  have hcs := RVSUM_1.th92 hn ht1 ht2
  -- Hence Sum(x1*x2) ≤ sqrt((Sum sqr x1)*(Sum sqr x2)) = norm x1 * norm x2
  have hprod_le : RVSUM_1.Sum (VALUED_1.fmul x1 x2) ≤ᵉ norm x1 *ᶜ norm x2 := by
    have hsqrt_le : SQUARE_1.sqrt (SQUARE_1.sq (RVSUM_1.Sum (VALUED_1.fmul x1 x2))) ≤ᵉ
        SQUARE_1.sqrt (RVSUM_1.Sum (VALUED_1.fsq x1) *ᶜ RVSUM_1.Sum (VALUED_1.fsq x2)) :=
      SQUARE_1.th26 (SQUARE_1.sq_isReal hSm) (XREAL_0.mul_isReal hS1 hS2) (XREAL_1.th63 hSm) hcs
    rw [SQUARE_1.th29 hS1 hS2 hS1nn hS2nn] at hsqrt_le
    rw [sqrt_sq_eq_cabs hSm] at hsqrt_le
    exact XXREAL_0.th2 (real_isExtReal hSm) (real_isExtReal (COMPLEX1.cabs_isReal _))
      (real_isExtReal (XREAL_0.mul_isReal (norm_isReal x1) (norm_isReal x2)))
      (COMPLEX1.th76 hSm).2 hsqrt_le
  -- Therefore Sum sqr(x1 + x2) ≤ (norm x1 + norm x2)^2
  have h2nn : (∅ : TarskiSet.{u}) ≤ᵉ XCMPLX_1.two :=
    NAT_1.th2 (ORDINAL1.succ_isNatural one_isNatural)
  have h2le : XCMPLX_1.two *ᶜ RVSUM_1.Sum (VALUED_1.fmul x1 x2) ≤ᵉ
      XCMPLX_1.two *ᶜ (norm x1 *ᶜ norm x2) := by
    have h := XREAL_1.th64 hSm (XREAL_0.mul_isReal (norm_isReal x1) (norm_isReal x2)) two_isReal hprod_le h2nn
    rwa [XCMPLX_0.mul_comm (real_isComplex hSm) (real_isComplex two_isReal),
         XCMPLX_0.mul_comm (real_isComplex (XREAL_0.mul_isReal (norm_isReal x1) (norm_isReal x2))) (real_isComplex two_isReal)] at h
  have hle_sq : RVSUM_1.Sum (VALUED_1.fsq (VALUED_1.fadd x1 x2)) ≤ᵉ
      SQUARE_1.sq (norm x1 +ᶜ norm x2) := by
    rw [hsum_eq, expand_sq_add (norm_isReal x1) (norm_isReal x2)]
    have hsqn1 : SQUARE_1.sq (norm x1) = RVSUM_1.Sum (VALUED_1.fsq x1) := (SQUARE_1.def2 hS1 hS1nn).2
    have hsqn2 : SQUARE_1.sq (norm x2) = RVSUM_1.Sum (VALUED_1.fsq x2) := (SQUARE_1.def2 hS2 hS2nn).2
    rw [hsqn1, hsqn2]
    have h1 := XREAL_1.th7 hS1 hS1
      (XREAL_0.mul_isReal two_isReal hSm)
      (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal (norm_isReal x1) (norm_isReal x2)))
      (XXREAL_0.le_refl (real_isExtReal hS1)) h2le
    exact XREAL_1.th7
      (XREAL_0.add_isReal hS1 (XREAL_0.mul_isReal two_isReal hSm))
      (XREAL_0.add_isReal hS1 (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal (norm_isReal x1) (norm_isReal x2))))
      hS2 hS2 h1 (XXREAL_0.le_refl (real_isExtReal hS2))
  -- Take sqrt of both sides
  have hnn_rhs : (∅ : TarskiSet.{u}) ≤ᵉ norm x1 +ᶜ norm x2 := by
    have h := XREAL_1.th7 zero_isReal (norm_isReal x1) zero_isReal (norm_isReal x2) (th9 ht1.1) (th9 ht2.1)
    rwa [add_zero_real zero_isReal] at h
  have hres := SQUARE_1.th26 (RVSUM_1.Sum_isReal (fsq_isFinSeqOf_REAL ht12.1))
    (SQUARE_1.sq_isReal (XREAL_0.add_isReal (norm_isReal x1) (norm_isReal x2))) hS12nn hle_sq
  rwa [SQUARE_1.th22 (XREAL_0.add_isReal (norm_isReal x1) (norm_isReal x2)) hnn_rhs] at hres

/-- Helper: `x1 - x2 = x1 + (-x2)` for tuples in `REAL n`. -/
private theorem fsub_eq_fadd_fneg {n x1 x2 : TarskiSet.{u}} (_hn : ORDINAL1.isNatural n)
    (_hx1 : x1 ∈ REALn n) (_hx2 : x2 ∈ REALn n) :
    VALUED_1.fsub x1 x2 = VALUED_1.fadd x1 (VALUED_1.fneg x2) := rfl

/-- `EUCLID:13` (`Th13`): `|.x1 - x2.| ≤ |.x1.| + |.x2.|`. -/
theorem th13 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) :
    norm (VALUED_1.fsub x1 x2) ≤ᵉ norm x1 +ᶜ norm x2 := by
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  rw [fsub_eq_fadd_fneg hn hx1 hx2, ← th10 ht2.1]
  exact th12 hn hx1 (fneg_mem_REALn hn hx2)

/-- `EUCLID:14` (`Th14`): `|.x1.| - |.x2.| ≤ |.x1 + x2.|`. -/
theorem th14 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) :
    norm x1 -ᶜ norm x2 ≤ᵉ norm (VALUED_1.fadd x1 x2) := by
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x1).mp hx1
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  have h12 := fadd_mem_REALn hn hx1 hx2
  have hx1_eq : VALUED_1.fsub (VALUED_1.fadd x1 x2) x2 = x1 := by
    have hsub := fsub_isTuple hn (fadd_isTuple hn ht1 ht2) ht2
    apply isFinSeq_eq_ext hsub.1.1 ht1.1.1 (by rw [tuple_dom hsub, tuple_dom ht1])
    intro i hi
    have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom hsub ▸ hi
    rw [VALUED_1.th13 ht2.1.1.1 (isComplexValued_of_realValued ht2.1.2) hi,
        VALUED_1.def1_apply (tuple_dom (fadd_isTuple hn ht1 ht2) ▸ hiSeg)]
    exact (XCMPLX_1.th26 (real_isComplex (apply_isReal_of_realFinSeq ht1.1 i))
      (real_isComplex (apply_isReal_of_realFinSeq ht2.1 i))).symm
  have htri : norm x1 ≤ᵉ norm x2 +ᶜ norm (VALUED_1.fadd x1 x2) := by
    have h := th13 hn h12 hx2
    rw [hx1_eq, XCMPLX_0.add_comm (real_isComplex (norm_isReal _)) (real_isComplex (norm_isReal x2))] at h
    exact h
  exact (XREAL_1.th20 (norm_isReal x1) (norm_isReal x2) (norm_isReal (VALUED_1.fadd x1 x2))).mp htri

/-- `EUCLID:15` (`Th15`): `|.x1.| - |.x2.| ≤ |.x1 - x2.|`. -/
theorem th15 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) :
    norm x1 -ᶜ norm x2 ≤ᵉ norm (VALUED_1.fsub x1 x2) := by
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  rw [fsub_eq_fadd_fneg hn hx1 hx2, ← th10 ht2.1]
  exact th14 hn hx1 (fneg_mem_REALn hn hx2)

/-- `EUCLID:16` (`Th16`): `|.x1 - x2.| = 0 ↔ x1 = x2`. -/
theorem th16 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) :
    norm (VALUED_1.fsub x1 x2) = (∅ : TarskiSet.{u}) ↔ x1 = x2 := by
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x1).mp hx1
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  constructor
  · intro h0
    have hsub0 : VALUED_1.fsub x1 x2 = zeroVec n := th8 hn (fsub_mem_REALn hn hx1 hx2) h0
    apply isFinSeq_eq_ext ht1.1.1 ht2.1.1 (by rw [tuple_dom ht1, tuple_dom ht2])
    intro i hi
    have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom ht1 ▸ hi
    have heq : FUNCT_1.apply (VALUED_1.fsub x1 x2) i = ∅ := by
      rw [hsub0, zeroVec, FINSEQ_2.th57 hiSeg]
    rw [VALUED_1.th13 ht2.1.1.1 (isComplexValued_of_realValued ht2.1.2) (tuple_dom (fsub_isTuple hn ht1 ht2) ▸ hiSeg)] at heq
    have hr1 := apply_isReal_of_realFinSeq ht1.1 i
    have hr2 := apply_isReal_of_realFinSeq ht2.1 i
    have h := congrArg (fun z => z +ᶜ FUNCT_1.apply x2 i) heq
    rw [← XCMPLX_1.th27 (real_isComplex hr1) (real_isComplex hr2),
        XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex hr2), add_zero_real hr2] at h
    exact h
  · rintro rfl
    have hsub0 : VALUED_1.fsub x1 x1 = zeroVec n := by
      have h0 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (zeroVec_mem_REALn hn)
      apply isFinSeq_eq_ext (fsub_isTuple hn ht1 ht1).1.1 h0.1.1
        (by rw [tuple_dom (fsub_isTuple hn ht1 ht1), tuple_dom h0])
      intro i hi
      have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom (fsub_isTuple hn ht1 ht1) ▸ hi
      rw [VALUED_1.th13 ht1.1.1.1 (isComplexValued_of_realValued ht1.1.2) hi, zeroVec, FINSEQ_2.th57 hiSeg]
      exact XCMPLX_1.th14 (real_isComplex (apply_isReal_of_realFinSeq ht1.1 i))
    rw [hsub0]; exact th7 hn

/-- Registration: `|.x1 - x1.| = 0`. -/
theorem norm_sub_self {n x1 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx1 : x1 ∈ REALn n) :
    norm (VALUED_1.fsub x1 x1) = (∅ : TarskiSet.{u}) :=
  (th16 hn hx1 hx1).mpr rfl

/-- `EUCLID:17` (`Th17`): `x1 ≠ x2 → 0 < |.x1 - x2.|`. -/
theorem th17 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) (hne : x1 ≠ x2) :
    (∅ : TarskiSet.{u}) <ᵉ norm (VALUED_1.fsub x1 x2) :=
  ⟨th9 (fsub_isTuple hn ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x1).mp hx1)
    ((FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2)).1,
   fun h => hne ((th16 hn hx1 hx2).mp h.symm)⟩

/-- `EUCLID:18` (`Th18`): `|.x1 - x2.| = |.x2 - x1.|`. -/
theorem th18 {n x1 x2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) :
    norm (VALUED_1.fsub x1 x2) = norm (VALUED_1.fsub x2 x1) := by
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x1).mp hx1
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  have h12 := fsub_isTuple hn ht1 ht2
  have h21 := fsub_isTuple hn ht2 ht1
  have hneg : VALUED_1.fsub x1 x2 = VALUED_1.fneg (VALUED_1.fsub x2 x1) := by
    apply isFinSeq_eq_ext h12.1.1 (fneg_isTuple hn h21).1.1
      (by rw [tuple_dom h12, tuple_dom (fneg_isTuple hn h21)])
    intro i hi
    have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom h12 ▸ hi
    rw [VALUED_1.th13 ht2.1.1.1 (isComplexValued_of_realValued ht2.1.2) hi,
        (VALUED_1.th8 h21.1.1.1 (isComplexValued_of_realValued h21.1.2)).2 i,
        VALUED_1.th13 ht1.1.1.1 (isComplexValued_of_realValued ht1.1.2) (tuple_dom h21 ▸ hiSeg)]
    exact (XCMPLX_1.th142 (real_isComplex (apply_isReal_of_realFinSeq ht2.1 i))
      (real_isComplex (apply_isReal_of_realFinSeq ht1.1 i))).symm
  rw [hneg]; exact th10 h21.1

/-- `EUCLID:19` (`Th19`): `|.x1 - x2.| ≤ |.x1 - x.| + |.x - x2.|`. -/
theorem th19 {n x1 x2 x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx1 : x1 ∈ REALn n) (hx2 : x2 ∈ REALn n) (hx : x ∈ REALn n) :
    norm (VALUED_1.fsub x1 x2) ≤ᵉ norm (VALUED_1.fsub x1 x) +ᶜ norm (VALUED_1.fsub x x2) := by
  have ht1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x1).mp hx1
  have ht2 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x2).mp hx2
  have ht := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx
  have hsplit : VALUED_1.fsub x1 x2 = VALUED_1.fadd (VALUED_1.fsub x1 x) (VALUED_1.fsub x x2) := by
    have hL := fsub_isTuple hn ht1 ht2
    have hR := fadd_isTuple hn (fsub_isTuple hn ht1 ht) (fsub_isTuple hn ht ht2)
    apply isFinSeq_eq_ext hL.1.1 hR.1.1 (by rw [tuple_dom hL, tuple_dom hR])
    intro i hi
    have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom hL ▸ hi
    rw [VALUED_1.th13 ht2.1.1.1 (isComplexValued_of_realValued ht2.1.2) hi,
        VALUED_1.def1_apply (tuple_dom hR ▸ hiSeg),
        VALUED_1.th13 ht.1.1.1 (isComplexValued_of_realValued ht.1.2) (tuple_dom (fsub_isTuple hn ht1 ht) ▸ hiSeg),
        VALUED_1.th13 ht2.1.1.1 (isComplexValued_of_realValued ht2.1.2) (tuple_dom (fsub_isTuple hn ht ht2) ▸ hiSeg)]
    have hc1 := real_isComplex (apply_isReal_of_realFinSeq ht1.1 i)
    have hc2 := real_isComplex (apply_isReal_of_realFinSeq ht2.1 i)
    have hc := real_isComplex (apply_isReal_of_realFinSeq ht.1 i)
    calc FUNCT_1.apply x1 i -ᶜ FUNCT_1.apply x2 i
        = ((FUNCT_1.apply x1 i -ᶜ FUNCT_1.apply x i) +ᶜ FUNCT_1.apply x i) -ᶜ FUNCT_1.apply x2 i := by
            rw [← XCMPLX_1.th27 hc1 hc]
      _ = (FUNCT_1.apply x1 i -ᶜ FUNCT_1.apply x i) +ᶜ (FUNCT_1.apply x i -ᶜ FUNCT_1.apply x2 i) := by
            exact (XCMPLX_1.th1 (XCMPLX_0.sub_isComplex hc1 hc) hc (XCMPLX_0.neg_isComplex hc2)).symm
  rw [hsplit]
  exact th12 hn (fsub_mem_REALn hn hx1 hx) (fsub_mem_REALn hn hx hx2)

/-! ## Section 2: `Pitag_dist`, `Euclid n`, and `TOP-REAL n` (`Def6`–`Def8`, `Th20`–`Th25`) -/

/-- `EUCLID:def 6` existence: `Pitag_dist n : [:REAL n, REAL n:] → REAL`. -/
theorem Pitag_dist_exists (n : TarskiSet.{u}) :
    ∃ f, FUNCT_2.isFunctionOf f (ZFMISC_1.product (REALn n) (REALn n)) NUMBERS.REAL ∧
      ∀ x y, x ∈ REALn n → y ∈ REALn n → BINOP_1.apply2 f x y = norm (VALUED_1.fsub x y) := by
  have hcond : ∀ x y, x ∈ REALn n → y ∈ REALn n → norm (VALUED_1.fsub x y) ∈ NUMBERS.REAL :=
    fun x y _ _ => norm_isReal _
  exact BINOP_1.sch_Lambda2 (REALn n) (REALn n) NUMBERS.REAL (fun x y => norm (VALUED_1.fsub x y)) hcond

/-- `EUCLID:def 6`: Euclidean distance `Pitag_dist n`. -/
noncomputable def Pitag_dist (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (Pitag_dist_exists n)

theorem Pitag_dist_isFunctionOf (n : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (Pitag_dist n) (ZFMISC_1.product (REALn n) (REALn n)) NUMBERS.REAL :=
  (Classical.choose_spec (Pitag_dist_exists n)).1

theorem def6 {n x y : TarskiSet.{u}} (hx : x ∈ REALn n) (hy : y ∈ REALn n) :
    BINOP_1.apply2 (Pitag_dist n) x y = norm (VALUED_1.fsub x y) :=
  (Classical.choose_spec (Pitag_dist_exists n)).2 x y hx hy

/-- `EUCLID:20` (`Th20`): `sqr (x - y) = sqr (y - x)`. -/
theorem th20 {x y : TarskiSet.{u}}
    (hx : FINSEQ_1.isFinSequenceOf NUMBERS.REAL x)
    (hy : FINSEQ_1.isFinSequenceOf NUMBERS.REAL y) :
    VALUED_1.fsq (VALUED_1.fsub x y) = VALUED_1.fsq (VALUED_1.fsub y x) := by
  have hcxv := isComplexValued_of_realValued hx.2
  have hcyv := isComplexValued_of_realValued hy.2
  have hcv1 : VALUED_0.isComplexValued (VALUED_1.fsub x y) := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fsub_isFunction x y).2).mp hv
    rw [VALUED_1.th13 hy.1.1 hcyv hi]
    exact real_isComplex (XREAL_0.sub_isReal (apply_isReal_of_realFinSeq hx i) (apply_isReal_of_realFinSeq hy i))
  have hcv2 : VALUED_0.isComplexValued (VALUED_1.fsub y x) := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (VALUED_1.fsub_isFunction y x).2).mp hv
    rw [VALUED_1.th13 hx.1.1 hcxv hi]
    exact real_isComplex (XREAL_0.sub_isReal (apply_isReal_of_realFinSeq hy i) (apply_isReal_of_realFinSeq hx i))
  have hdom : RELAT_1.dom (VALUED_1.fsq (VALUED_1.fsub x y)) =
      RELAT_1.dom (VALUED_1.fsq (VALUED_1.fsub y x)) := by
    rw [(VALUED_1.th11 (VALUED_1.fsub_isFunction x y) hcv1).1,
        (VALUED_1.th11 (VALUED_1.fsub_isFunction y x) hcv2).1,
        VALUED_1.th12, VALUED_1.th12, XBOOLE_0.inter_comm]
  apply FUNCT_1.th2 (VALUED_1.fsq_isFunction _) (VALUED_1.fsq_isFunction _) hdom
  intro i hi
  have hi1 : i ∈ RELAT_1.dom (VALUED_1.fsub x y) := by
    rw [← (VALUED_1.th11 (VALUED_1.fsub_isFunction x y) hcv1).1]; exact hi
  have hi2 : i ∈ RELAT_1.dom (VALUED_1.fsub y x) := by
    rw [← (VALUED_1.th11 (VALUED_1.fsub_isFunction y x) hcv2).1, ← hdom]; exact hi
  rw [(VALUED_1.th11 (VALUED_1.fsub_isFunction x y) hcv1).2 i,
      (VALUED_1.th11 (VALUED_1.fsub_isFunction y x) hcv2).2 i,
      VALUED_1.th13 hy.1.1 hcyv hi1, VALUED_1.th13 hx.1.1 hcxv hi2, SQUARE_1.sq, SQUARE_1.sq]
  have hcx := real_isComplex (apply_isReal_of_realFinSeq hx i)
  have hcy := real_isComplex (apply_isReal_of_realFinSeq hy i)
  have hd := XCMPLX_0.sub_isComplex hcy hcx
  rw [← XCMPLX_1.th142 hcy hcx,
      XCMPLX_1.th174 hd (XCMPLX_0.neg_isComplex hd),
      XCMPLX_0.mul_comm hd (XCMPLX_0.neg_isComplex hd),
      XCMPLX_1.th174 hd hd,
      neg_neg_complex (XCMPLX_0.mul_isComplex hd hd)]

/-- `EUCLID:21` (`Th21`): `Pitag_dist n` is a metric on `REAL n`. -/
theorem th21 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    PCOMPS_1.isMetricOf (Pitag_dist n) (REALn n) := by
  refine ⟨Pitag_dist_isFunctionOf n, fun a b c ha hb hc => ?_⟩
  have ha' := elem_mem (REALn_nonempty hn) ha
  have hb' := elem_mem (REALn_nonempty hn) hb
  have hc' := elem_mem (REALn_nonempty hn) hc
  rw [def6 ha' hb', def6 hb' ha', def6 ha' hc', def6 hb' hc']
  exact ⟨th16 hn ha' hb', th18 hn ha' hb', th19 hn ha' hc' hb'⟩

/-- `EUCLID:def 7`: Euclidean metric space `Euclid n = MetrStruct(# REAL n, Pitag_dist n #)`. -/
noncomputable def Euclid (n : TarskiSet.{u}) : METRIC_1.MetrStruct.{u} where
  toOneSorted := ⟨REALn n⟩
  distance := Pitag_dist n
  distance_isFunctionOf := Pitag_dist_isFunctionOf n

theorem Euclid_isMetrSpace {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    METRIC_1.isMetrSpace (Euclid n) :=
  (PCOMPS_1.th35 (Pitag_dist_isFunctionOf n)).mp (th21 hn)

theorem Euclid_nonempty {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (Euclid n).carrier ≠ (∅ : TarskiSet.{u}) :=
  REALn_nonempty hn

/-- `EUCLID:def 8`: `TOP-REAL n` as an `RLTopStruct` with `TopSpaceMetr (Euclid n)`
    and `RealVectSpace (Seg n)`. -/
noncomputable def TOP_REAL (n : TarskiSet.{u}) (hn : ORDINAL1.isNatural n) :
    RLTOPSP1.RLTopStruct.{u} where
  toRLSStruct := FUNCSDOM.RealVectSpace (FINSEQ_1.Seg n)
  topology := (PCOMPS_1.TopSpaceMetr (Euclid n)).topology
  topology_family := by
    have hcar : (PCOMPS_1.TopSpaceMetr (Euclid n)).carrier =
        (FUNCSDOM.RealVectSpace (FINSEQ_1.Seg n)).carrier :=
      FINSEQ_2.th93 hn NUMBERS.REAL
    rw [← hcar]
    exact (PCOMPS_1.TopSpaceMetr (Euclid n)).topology_family

/-- `EUCLID:def 8` characterization: `the TopStruct of TOP-REAL n = TopSpaceMetr (Euclid n)`. -/
theorem def8_top {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (TOP_REAL n hn).toTopStruct = PCOMPS_1.TopSpaceMetr (Euclid n) := by
  have hcar : (TOP_REAL n hn).carrier = (Euclid n).carrier :=
    (FINSEQ_2.th93 hn NUMBERS.REAL).symm
  cases htop : (TOP_REAL n hn).toTopStruct with
  | mk os top hfam =>
    cases os with
    | mk car =>
      have hc : car = REALn n := by
        have : (TOP_REAL n hn).toTopStruct.carrier = REALn n := hcar
        rw [htop] at this; exact this
      subst hc
      have ht : top = PCOMPS_1.Family_open_set (Euclid n) := by
        have : (TOP_REAL n hn).toTopStruct.topology = PCOMPS_1.Family_open_set (Euclid n) := rfl
        rw [htop] at this; exact this
      subst ht; rfl

/-- `EUCLID:def 8` characterization: `the RLSStruct of TOP-REAL n = RealVectSpace (Seg n)`. -/
theorem def8_rls {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (TOP_REAL n hn).toRLSStruct = FUNCSDOM.RealVectSpace (FINSEQ_1.Seg n) := rfl

/-- `EUCLID:22` (`Th22`): `the carrier of TOP-REAL n = REAL n`. -/
theorem th22 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (TOP_REAL n hn).carrier = REALn n :=
  (FINSEQ_2.th93 hn NUMBERS.REAL).symm

/-- Registration: `TOP-REAL n` is non-empty, `TopSpace`, and `RealLinearSpace`. -/
theorem TOP_REAL_nonempty {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (TOP_REAL n hn).carrier ≠ (∅ : TarskiSet.{u}) := by
  rw [th22 hn]; exact REALn_nonempty hn

theorem TOP_REAL_isTopSpace {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    PRE_TOPC.isTopSpace (TOP_REAL n hn).toTopStruct := by
  rw [def8_top hn]; exact PCOMPS_1.th33 (Euclid n)

theorem TOP_REAL_isRealLinearSpace {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    RLVECT_1.isRealLinearSpace (TOP_REAL n hn).toRLSStruct :=
  FUNCSDOM.RealVectSpace_isRealLinearSpace (FINSEQ_1.Seg n)

/-- `EUCLID:23` (`Th23`): every point of `TOP-REAL n` is a `Function of Seg n, REAL`. -/
theorem th23 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    FUNCT_2.isFunctionOf p (FINSEQ_1.Seg n) NUMBERS.REAL := by
  obtain ⟨f, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 (FINSEQ_1.Seg n) NUMBERS.REAL p).mp hp
  exact FUNCT_2.functionOf_of hfun hdom hrng

/-- `EUCLID:24` (`Th24`): every point of `TOP-REAL n` is a `FinSequence of REAL`. -/
theorem th24 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    FINSEQ_1.isFinSequenceOf NUMBERS.REAL p := by
  rw [th22 hn, REALn, FINSEQ_2.mem_tuplesOn_iff] at hp; exact hp.1

/-- `EUCLID:25` (`Th25`): `sqr (abs x) = sqr x` for `x ∈ REAL n`. -/
theorem th25 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : x ∈ REALn n) :
    VALUED_1.fsq (VALUED_1.fabs x) = VALUED_1.fsq x := by
  have ht := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL x).mp hx
  have ha := fabs_isTuple hn ht
  apply isFinSeq_eq_ext (fsq_isTuple hn ha).1.1 (fsq_isTuple hn ht).1.1
    (by rw [tuple_dom (fsq_isTuple hn ha), tuple_dom (fsq_isTuple hn ht)])
  intro i hi
  have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom (fsq_isTuple hn ha) ▸ hi
  rw [(VALUED_1.th11 ha.1.1.1 (isComplexValued_of_realValued ha.1.2)).2 i,
      (VALUED_1.th11 ht.1.1.1 (isComplexValued_of_realValued ht.1.2)).2 i,
      VALUED_1.def11_apply (tuple_dom ha ▸ hiSeg)]
  exact sq_cabs (apply_isReal_of_realFinSeq ht.1 i)

/-! ## Section 3: Compatibility Identifications and Vector Space Identities (`Th26`–`Th50`, `Th64`–`Th71`) -/

/-- `EUCLID:66` (`Th66`): `0.REAL n = 0.TOP-REAL n`. -/
theorem th66 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    zeroVec n = (TOP_REAL n hn).ZeroF := rfl

/-- `EUCLID:70` (`Th70`): `0.TOP-REAL n = 0*n`. -/
theorem th70 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (TOP_REAL n hn).ZeroF = zeroVec n := rfl

/-- `EUCLID:67` (`Th67`): `the carrier of Euclid n = the carrier of TOP-REAL n`. -/
theorem th67 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    (Euclid n).carrier = (TOP_REAL n hn).carrier :=
  (th22 hn).symm

/-- `EUCLID:64` (`Th64`): addition in `TOP-REAL n` agrees with `VALUED_1.fadd`. -/
theorem th64 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 p2 = VALUED_1.fadd p1 p2 := by
  change BINOP_1.apply2 (FUNCSDOM.RealFuncAdd (FINSEQ_1.Seg n)) p1 p2 = VALUED_1.fadd p1 p2
  rw [FUNCSDOM.def1 hp1 hp2]
  have ht1 : FINSEQ_2.isTupleOf n NUMBERS.REAL p1 := by rw [th22 hn, REALn, FINSEQ_2.mem_tuplesOn_iff] at hp1; exact hp1
  have ht2 : FINSEQ_2.isTupleOf n NUMBERS.REAL p2 := by rw [th22 hn, REALn, FINSEQ_2.mem_tuplesOn_iff] at hp2; exact hp2
  have hL_fn := FUNCOP_1.applied_isFunctionOf real_nonempty BINOP_2.addreal_isBinOp
    (th23 hn hp1) (th23 hn hp2)
  have hR := fadd_isTuple hn ht1 ht2
  have hdom : RELAT_1.dom (FUNCOP_1.applied BINOP_2.addreal p1 p2) = RELAT_1.dom (VALUED_1.fadd p1 p2) := by
    rw [hL_fn.2.1 real_nonempty, tuple_dom hR]
  apply FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hL_fn) hR.1.1.1 hdom
  intro i hi
  rw [FUNCOP_1.th22 (FUNCT_2.functionOf_isFunction BINOP_2.addreal_isBinOp) ht1.1.1.1 ht2.1.1.1 hi,
      VALUED_1.def1_apply (hdom ▸ hi)]
  exact BINOP_2.def9 (apply_isReal_of_realFinSeq ht1.1 i) (apply_isReal_of_realFinSeq ht2.1 i)

/-- `EUCLID:65` (`Th65`): scalar multiplication in `TOP-REAL n` agrees with `VALUED_1.smul`. -/
theorem th65 {n x p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x) (hp : p ∈ (TOP_REAL n hn).carrier) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p = VALUED_1.smul x p := by
  change BINOP_1.apply2 (FUNCSDOM.RealFuncExtMult (FINSEQ_1.Seg n)) x p = VALUED_1.smul x p
  rw [FUNCSDOM.def3 hx hp]
  have ht : FINSEQ_2.isTupleOf n NUMBERS.REAL p := by rw [th22 hn, REALn, FINSEQ_2.mem_tuplesOn_iff] at hp; exact hp
  have hL_fn := FUNCOP_1.appliedLeft_isFunctionOf real_nonempty BINOP_2.multreal_isBinOp
    (th23 hn hp) (mem_elem hx)
  have hR := smul_isTuple hn hx ht
  have hdom : RELAT_1.dom (FUNCOP_1.appliedLeft BINOP_2.multreal x p) = RELAT_1.dom (VALUED_1.smul x p) := by
    rw [hL_fn.2.1 real_nonempty, tuple_dom hR]
  apply FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hL_fn) hR.1.1.1 hdom
  intro i hi
  have hiSeg : i ∈ FINSEQ_1.Seg n := by rw [← hL_fn.2.1 real_nonempty]; exact hi
  have hSeg_ne : FINSEQ_1.Seg n ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff i).mp (h0 ▸ hiSeg)
  rw [FUNCOP_1.th53 real_nonempty hSeg_ne BINOP_2.multreal_isBinOp (th23 hn hp) (mem_elem hx) hiSeg,
      VALUED_1.def5_apply (hdom ▸ hi)]
  exact BINOP_2.def11 hx (apply_isReal_of_realFinSeq ht.1 i)

/-- `EUCLID:68` (`Th68`): negation in `TOP-REAL n` agrees with `VALUED_1.fneg`. -/
theorem th68 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p = VALUED_1.fneg p := by
  have hV := TOP_REAL_isRealLinearSpace hn
  have hpe := mem_elem hp
  have hm1 := XREAL_0.neg_isReal one_isReal
  rw [RLVECT_1.th16 hV hpe, th65 hn hm1 hp]
  have ht : FINSEQ_2.isTupleOf n NUMBERS.REAL p := by rw [th22 hn, REALn, FINSEQ_2.mem_tuplesOn_iff] at hp; exact hp
  apply isFinSeq_eq_ext (smul_isTuple hn hm1 ht).1.1 (fneg_isTuple hn ht).1.1
    (by rw [tuple_dom (smul_isTuple hn hm1 ht), tuple_dom (fneg_isTuple hn ht)])
  intro i hi
  --
  rw [VALUED_1.def5_apply hi, (VALUED_1.th8 ht.1.1.1 (isComplexValued_of_realValued ht.1.2)).2 i,
      XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex (apply_isReal_of_realFinSeq ht.1 i)),
      one_mul_real (apply_isReal_of_realFinSeq ht.1 i)]

/-- `EUCLID:69` (`Th69`): subtraction in `TOP-REAL n` agrees with `VALUED_1.fsub`. -/
theorem th69 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2 = VALUED_1.fsub p1 p2 := by
  rw [ALGSTR_0.sub, th68 hn hp2, th64 hn hp1 (th22 hn ▸ fneg_mem_REALn hn (th22 hn ▸ hp2))]
  exact (fsub_eq_fadd_fneg hn (th22 hn ▸ hp1) (th22 hn ▸ hp2)).symm

/-- `EUCLID:71` (`Th71`): `|.-p.| = |.p.|` for a point `p` of `TOP-REAL n`. -/
theorem th71 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    norm (ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p) = norm p := by
  rw [th68 hn hp]; exact th10 (th24 hn hp)

-- Vector space identities `EUCLID:26`–`EUCLID:50` (with `EUCLID:35` canceled in MML)

/-- `EUCLID:26` (`Th26`): `(p1 + p2) + p3 = p1 + (p2 + p3)`. -/
theorem th26 {n p1 p2 p3 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier)
    (hp3 : p3 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.add (TOP_REAL n hn).toAddMagma (ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 p2) p3 =
      ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 (ALGSTR_0.add (TOP_REAL n hn).toAddMagma p2 p3) :=
  (TOP_REAL_isRealLinearSpace hn).2.2.1 p1 p2 p3
    (mem_elem hp1) (mem_elem hp2) (mem_elem hp3)

/-- `EUCLID:27` (`Th27`): `0 + p = p ∧ p + 0 = p`. -/
theorem th27 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.add (TOP_REAL n hn).toAddMagma (TOP_REAL n hn).ZeroF p = p ∧
    ALGSTR_0.add (TOP_REAL n hn).toAddMagma p (TOP_REAL n hn).ZeroF = p := by
  have hV := TOP_REAL_isRealLinearSpace hn
  exact ⟨(RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp)).2, hV.2.2.2.1 p (mem_elem hp)⟩

/-- `EUCLID:28` (`Th28`): `x * 0 = 0`. -/
theorem th28 {n x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (hx : XREAL_0.isReal x) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x (TOP_REAL n hn).ZeroF = (TOP_REAL n hn).ZeroF :=
  RLVECT_1.th10 (TOP_REAL_isRealLinearSpace hn) hx
    (mem_elem (th22 hn ▸ zeroVec_mem_REALn hn)) (Or.inr rfl)

/-- `EUCLID:29` (`Th29`): `1 * p = p ∧ 0 * p = 0`. -/
theorem th29 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct FUNCT_3.one p = p ∧
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct (∅ : TarskiSet.{u}) p = (TOP_REAL n hn).ZeroF := by
  have hV := TOP_REAL_isRealLinearSpace hn
  exact ⟨hV.2.2.2.2.2.2.2.2 p (mem_elem hp),
    RLVECT_1.th10 hV zero_isReal (mem_elem hp) (Or.inl rfl)⟩

/-- `EUCLID:30` (`Th30`): `(x * y) * p = x * (y * p)`. -/
theorem th30 {n x y p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hp : p ∈ (TOP_REAL n hn).carrier) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct (x *ᶜ y) p =
      RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct y p) :=
  (TOP_REAL_isRealLinearSpace hn).2.2.2.2.2.2.2.1 x y p hx hy (mem_elem hp)

/-- `EUCLID:31` (`Th31`): `x * p = 0 → x = 0 ∨ p = 0`. -/
theorem th31 {n x p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x) (hp : p ∈ (TOP_REAL n hn).carrier)
    (h0 : RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p = (TOP_REAL n hn).ZeroF) :
    x = (∅ : TarskiSet.{u}) ∨ p = (TOP_REAL n hn).ZeroF :=
  RLVECT_1.th11 (TOP_REAL_isRealLinearSpace hn) hx (mem_elem hp) h0

/-- `EUCLID:32` (`Th32`): `x * (p1 + p2) = x * p1 + x * p2`. -/
theorem th32 {n x p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x (ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 p2) =
      ALGSTR_0.add (TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p1)
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p2) :=
  (TOP_REAL_isRealLinearSpace hn).2.2.2.2.2.1 x p1 p2 hx
    (mem_elem hp1) (mem_elem hp2)

/-- `EUCLID:33` (`Th33`): `(x + y) * p = x * p + y * p`. -/
theorem th33 {n x y p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hp : p ∈ (TOP_REAL n hn).carrier) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct (x +ᶜ y) p =
      ALGSTR_0.add (TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p)
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct y p) :=
  (TOP_REAL_isRealLinearSpace hn).2.2.2.2.2.2.1 x y p hx hy (mem_elem hp)

/-- `EUCLID:34` (`Th34`): `x * p1 = x * p2 → x = 0 ∨ p1 = p2`. -/
theorem th34 {n x p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier)
    (heq : RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p1 =
      RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p2) :
    x = (∅ : TarskiSet.{u}) ∨ p1 = p2 :=
  Classical.byCases (fun h0 : x = ∅ => Or.inl h0) (fun hne =>
    Or.inr (RLVECT_1.th36 (TOP_REAL_isRealLinearSpace hn) hx (mem_elem hp1) (mem_elem hp2) hne heq))

-- Theorem 35 is canceled in MML.

/-- `EUCLID:36` (`Th36`): `p + (-p) = 0`. -/
theorem th36 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.add (TOP_REAL n hn).toAddMagma p (ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p) =
      (TOP_REAL n hn).ZeroF :=
  let hV := TOP_REAL_isRealLinearSpace hn
  (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp)).1

/-- `EUCLID:37` (`Th37`): `p1 + p2 = 0 → p1 = -p2`. -/
theorem th37 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier)
    (h0 : ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 p2 = (TOP_REAL n hn).ZeroF) :
    p1 = ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p2 :=
  let hV := TOP_REAL_isRealLinearSpace hn
  RLVECT_1.th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp1) (mem_elem hp2) h0

/-- `EUCLID:38` (`Th38`): `-(p1 + p2) = (-p1) - p2`. -/
theorem th38 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr (ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 p2) =
      ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr (ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p1) p2 := by
  let hV := TOP_REAL_isRealLinearSpace hn
  rw [hV.2.1 p1 p2 (mem_elem hp1) (mem_elem hp2)]
  exact RLVECT_1.th30 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp2) (mem_elem hp1)

/-- `EUCLID:39` (`Th39`): `-p = (-1) * p`. -/
theorem th39 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p =
      RLVECT_1.smul (TOP_REAL n hn).toRLSStruct (-ᶜ FUNCT_3.one) p :=
  RLVECT_1.th16 (TOP_REAL_isRealLinearSpace hn) (mem_elem hp)

/-- `EUCLID:40` (`Th40`): `-(x * p) = (-x) * p ∧ -(x * p) = x * (-p)`. -/
theorem th40 {n x p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x) (hp : p ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p) =
      RLVECT_1.smul (TOP_REAL n hn).toRLSStruct (-ᶜ x) p ∧
    ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p) =
      RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x (ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p) := by
  have hV := TOP_REAL_isRealLinearSpace hn
  have hpe := mem_elem hp
  have h1 : ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p) =
      RLVECT_1.smul (TOP_REAL n hn).toRLSStruct (-ᶜ x) p := by
    have hxp : RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p ∈ (TOP_REAL n hn).carrier := by
      rw [th65 hn hx hp, th22 hn]; exact smul_mem_REALn hn hx (th22 hn ▸ hp)
    rw [th39 hn hxp, ← th30 hn (XREAL_0.neg_isReal one_isReal) hx hp,
        XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex hx), one_mul_real hx]
  exact ⟨h1, (RLVECT_1.th25 hV hx hpe).symm⟩

/-- `EUCLID:41` (`Th41`): `p1 - p2 = p1 + (-p2)`. -/
theorem th41 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2 =
      ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 (ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p2) :=
  rfl

/-- `EUCLID:42` (`Th42`): `p - p = 0`. -/
theorem th42 {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p p = (TOP_REAL n hn).ZeroF :=
  th36 hn hp

/-- `EUCLID:43` (`Th43`): `p1 - p2 = 0 → p1 = p2`. -/
theorem th43 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier)
    (h0 : ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2 = (TOP_REAL n hn).ZeroF) :
    p1 = p2 :=
  let hV := TOP_REAL_isRealLinearSpace hn
  RLVECT_1.th21 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp1) (mem_elem hp2) h0

/-- `EUCLID:44` (`Th44`): `-(p1 - p2) = p2 - p1 ∧ -(p1 - p2) = (-p1) + p2`. -/
theorem th44 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2) =
      ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p2 p1 ∧
    ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2) =
      ALGSTR_0.add (TOP_REAL n hn).toAddMagma (ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p1) p2 := by
  have hV := TOP_REAL_isRealLinearSpace hn
  have h1 := RLVECT_1.th33 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp1) (mem_elem hp2)
  have hneg1 : ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p1 ∈ (TOP_REAL n hn).carrier := by
    rw [th68 hn hp1, th22 hn]; exact fneg_mem_REALn hn (th22 hn ▸ hp1)
  exact ⟨h1, h1.trans (hV.2.1 p2 _ (mem_elem hp2) (mem_elem hneg1))⟩

/-- `EUCLID:45` (`Th45`): `p1 + (p2 - p3) = (p1 + p2) - p3`. -/
theorem th45 {n p1 p2 p3 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier)
    (hp3 : p3 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p2 p3) =
      ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr (ALGSTR_0.add (TOP_REAL n hn).toAddMagma p1 p2) p3 := by
  have hneg3 : ALGSTR_0.neg (TOP_REAL n hn).toAddLoopStr p3 ∈ (TOP_REAL n hn).carrier := by
    rw [th68 hn hp3, th22 hn]; exact fneg_mem_REALn hn (th22 hn ▸ hp3)
  exact (th26 hn hp1 hp2 hneg3).symm

/-- `EUCLID:46` (`Th46`): `p1 - (p2 + p3) = (p1 - p2) - p3`. -/
theorem th46 {n p1 p2 p3 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier)
    (hp3 : p3 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 (ALGSTR_0.add (TOP_REAL n hn).toAddMagma p2 p3) =
      ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2) p3 := by
  let hV := TOP_REAL_isRealLinearSpace hn
  rw [hV.2.1 p2 p3 (mem_elem hp2) (mem_elem hp3)]
  exact RLVECT_1.th27 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp1) (mem_elem hp3) (mem_elem hp2)

/-- `EUCLID:47` (`Th47`): `p1 - (p2 - p3) = (p1 - p2) + p3`. -/
theorem th47 {n p1 p2 p3 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier)
    (hp3 : p3 ∈ (TOP_REAL n hn).carrier) :
    ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p2 p3) =
      ALGSTR_0.add (TOP_REAL n hn).toAddMagma (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2) p3 :=
  let hV := TOP_REAL_isRealLinearSpace hn
  RLVECT_1.th29 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hp1) (mem_elem hp2) (mem_elem hp3)

/-- `EUCLID:48` (`Th48`): `p = (p + p1) - p1 ∧ p = (p - p1) + p1`. -/
theorem th48 {n p p1 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (TOP_REAL n hn).carrier) (hp1 : p1 ∈ (TOP_REAL n hn).carrier) :
    p = ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr (ALGSTR_0.add (TOP_REAL n hn).toAddMagma p p1) p1 ∧
    p = ALGSTR_0.add (TOP_REAL n hn).toAddMagma (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p p1) p1 := by
  have hV := TOP_REAL_isRealLinearSpace hn
  have h1 := (RLVECT_4.th1 hV hp1 hp).1
  rw [hV.2.1 p1 p (mem_elem hp1) (mem_elem hp)] at h1
  have h2 := (RLVECT_4.th1 hV hp1 hp).2.2.2.1
  exact ⟨h1.symm, h2.symm⟩

/-- `EUCLID:49` (`Th49`): `x * (p1 - p2) = x * p1 - x * p2`. -/
theorem th49 {n x p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x)
    (hp1 : p1 ∈ (TOP_REAL n hn).carrier) (hp2 : p2 ∈ (TOP_REAL n hn).carrier) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x (ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr p1 p2) =
      ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p1)
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p2) :=
  RLVECT_1.th34 (TOP_REAL_isRealLinearSpace hn) hx (mem_elem hp1) (mem_elem hp2)

/-- `EUCLID:50` (`Th50`): `(x - y) * p = x * p - y * p`. -/
theorem th50 {n x y p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hp : p ∈ (TOP_REAL n hn).carrier) :
    RLVECT_1.smul (TOP_REAL n hn).toRLSStruct (x -ᶜ y) p =
      ALGSTR_0.sub (TOP_REAL n hn).toAddLoopStr
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct x p)
        (RLVECT_1.smul (TOP_REAL n hn).toRLSStruct y p) :=
  RLVECT_1.th35 (TOP_REAL_isRealLinearSpace hn) hx hy (mem_elem hp)

/-! ## Section 4: The Plane `TOP-REAL 2` (`Def9`, `Def10`, `Th51`–`Th62`) -/

/-- `EUCLID:def 9`: first coordinate `p`1 = p.1`. -/
noncomputable def coord1 (p : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply p (FUNCT_3.one : TarskiSet.{u})

/-- `EUCLID:def 10`: second coordinate `p`2 = p.2`. -/
noncomputable def coord2 (p : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply p (CARD_1.num2 : TarskiSet.{u})

/-- `EUCLID` synonym: `|[x, y]| = <*x, y*>`. -/
noncomputable def point2 (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_1.pairSeq x y

private theorem seg2_iff (i : TarskiSet.{u}) :
    i ∈ FINSEQ_1.Seg (CARD_1.num2 : TarskiSet.{u}) ↔ i = FUNCT_3.one ∨ i = CARD_1.num2 := by
  rw [FINSEQ_1.th2.2, TARSKI.def2]

theorem point2_mem_TOP_REAL_2 {x y : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) :
    point2 x y ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier := by
  rw [th22 two_isNatural, REALn, FINSEQ_2.mem_tuplesOn_iff]
  have hfs := FINSEQ_1.pairSeq_isFinSequence x y
  have h44 := (FINSEQ_1.th44 hfs).mp rfl
  have hrng : RELAT_1.rng (point2 x y) ⊆ NUMBERS.REAL := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfs.1.2).mp hv
    have hiSeg : i ∈ FINSEQ_1.Seg (CARD_1.num2 : TarskiSet.{u}) := by
      rw [← h44.1, FINSEQ_1.def3 hfs]; exact hi
    rcases (seg2_iff i).mp hiSeg with rfl | rfl
    · rw [h44.2.1]; exact hx
    · rw [h44.2.2]; exact hy
  exact ⟨⟨hfs, hrng⟩, h44.1⟩

/-- `EUCLID:52` (`Th52`): `|[x, y]|`1 = x ∧ |[x, y]|`2 = y`. -/
theorem th52 (x y : TarskiSet.{u}) :
    coord1 (point2 x y) = x ∧ coord2 (point2 x y) = y :=
  ((FINSEQ_1.th44 (FINSEQ_1.pairSeq_isFinSequence x y)).mp rfl).2

/-- `EUCLID:53` (`Th53`): `p = |[p`1, p`2]|` for `p ∈ TOP-REAL 2`. -/
theorem th53 {p : TarskiSet.{u}}
    (hp : p ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier) :
    p = point2 (coord1 p) (coord2 p) := by
  have ht : FINSEQ_2.isTupleOf CARD_1.num2 NUMBERS.REAL p := by
    rw [th22 two_isNatural, REALn, FINSEQ_2.mem_tuplesOn_iff] at hp; exact hp
  exact (FINSEQ_1.th44 ht.1.1).mpr ⟨ht.2, rfl, rfl⟩

/-- `EUCLID:51` (`Th51`): `∃ x y : Real, p = <*x, y*>` for `p ∈ TOP-REAL 2`. -/
theorem th51 {p : TarskiSet.{u}}
    (hp : p ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier) :
    ∃ x y, XREAL_0.isReal x ∧ XREAL_0.isReal y ∧ p = point2 x y :=
  ⟨coord1 p, coord2 p,
   apply_isReal_of_realFinSeq (th24 two_isNatural hp) _,
   apply_isReal_of_realFinSeq (th24 two_isNatural hp) _,
   th53 hp⟩

/-- `EUCLID:54` (`Th54`): `0.TOP-REAL 2 = |[0, 0]|`. -/
theorem th54 :
    (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).ZeroF = point2 (∅ : TarskiSet.{u}) ∅ := by
  have h0mem : (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).ZeroF ∈
      (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier :=
    th22 two_isNatural ▸ zeroVec_mem_REALn two_isNatural
  have h1 : coord1 (zeroVec (CARD_1.num2 : TarskiSet.{u})) = ∅ :=
    FINSEQ_2.th57 ((seg2_iff FUNCT_3.one).mpr (Or.inl rfl))
  have h2 : coord2 (zeroVec (CARD_1.num2 : TarskiSet.{u})) = ∅ :=
    FINSEQ_2.th57 ((seg2_iff CARD_1.num2).mpr (Or.inr rfl))
  calc (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).ZeroF
      = point2 (coord1 (zeroVec CARD_1.num2)) (coord2 (zeroVec CARD_1.num2)) := th53 h0mem
    _ = point2 ∅ ∅ := by rw [h1, h2]

/-- `EUCLID:55` (`Th55`): `p1 + p2 = |[p1`1 + p2`1, p1`2 + p2`2]|`. -/
theorem th55 {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier)
    (hp2 : p2 ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier) :
    ALGSTR_0.add (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddMagma p1 p2 =
      point2 (coord1 p1 +ᶜ coord1 p2) (coord2 p1 +ᶜ coord2 p2) := by
  have h12 : ALGSTR_0.add (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddMagma p1 p2 ∈
      (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier := by
    rw [th64 two_isNatural hp1 hp2, th22 two_isNatural]
    exact fadd_mem_REALn two_isNatural (th22 two_isNatural ▸ hp1) (th22 two_isNatural ▸ hp2)
  have ht12 : FINSEQ_2.isTupleOf CARD_1.num2 NUMBERS.REAL (VALUED_1.fadd p1 p2) := by
    have h := h12; rw [th64 two_isNatural hp1 hp2, th22 two_isNatural, REALn, FINSEQ_2.mem_tuplesOn_iff] at h; exact h
  have hc1 : coord1 (VALUED_1.fadd p1 p2) = coord1 p1 +ᶜ coord1 p2 :=
    VALUED_1.def1_apply (tuple_dom ht12 ▸ (seg2_iff FUNCT_3.one).mpr (Or.inl rfl))
  have hc2 : coord2 (VALUED_1.fadd p1 p2) = coord2 p1 +ᶜ coord2 p2 :=
    VALUED_1.def1_apply (tuple_dom ht12 ▸ (seg2_iff CARD_1.num2).mpr (Or.inr rfl))
  calc ALGSTR_0.add (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddMagma p1 p2
      = point2 (coord1 (VALUED_1.fadd p1 p2)) (coord2 (VALUED_1.fadd p1 p2)) := by
          rw [← th64 two_isNatural hp1 hp2]; exact th53 h12
    _ = point2 (coord1 p1 +ᶜ coord1 p2) (coord2 p1 +ᶜ coord2 p2) := by rw [hc1, hc2]

/-- `EUCLID:56` (`Th56`): `|[x1, y1]| + |[x2, y2]| = |[x1 + x2, y1 + y2]|`. -/
theorem th56 {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1)
    (hx2 : XREAL_0.isReal x2) (hy2 : XREAL_0.isReal y2) :
    ALGSTR_0.add (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddMagma
        (point2 x1 y1) (point2 x2 y2) =
      point2 (x1 +ᶜ x2) (y1 +ᶜ y2) := by
  rw [th55 (point2_mem_TOP_REAL_2 hx1 hy1) (point2_mem_TOP_REAL_2 hx2 hy2),
      (th52 x1 y1).1, (th52 x1 y1).2, (th52 x2 y2).1, (th52 x2 y2).2]

/-- `EUCLID:57` (`Th57`): `x * p = |[x * p`1, x * p`2]|`. -/
theorem th57 {x p : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (hp : p ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier) :
    RLVECT_1.smul (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toRLSStruct x p =
      point2 (x *ᶜ coord1 p) (x *ᶜ coord2 p) := by
  have hxp : RLVECT_1.smul (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toRLSStruct x p ∈
      (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier := by
    rw [th65 two_isNatural hx hp, th22 two_isNatural]
    exact smul_mem_REALn two_isNatural hx (th22 two_isNatural ▸ hp)
  have htxp : FINSEQ_2.isTupleOf CARD_1.num2 NUMBERS.REAL (VALUED_1.smul x p) := by
    have h := hxp; rw [th65 two_isNatural hx hp, th22 two_isNatural, REALn, FINSEQ_2.mem_tuplesOn_iff] at h; exact h
  have hc1 : coord1 (VALUED_1.smul x p) = x *ᶜ coord1 p :=
    VALUED_1.def5_apply (tuple_dom htxp ▸ (seg2_iff FUNCT_3.one).mpr (Or.inl rfl))
  have hc2 : coord2 (VALUED_1.smul x p) = x *ᶜ coord2 p :=
    VALUED_1.def5_apply (tuple_dom htxp ▸ (seg2_iff CARD_1.num2).mpr (Or.inr rfl))
  calc RLVECT_1.smul (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toRLSStruct x p
      = point2 (coord1 (VALUED_1.smul x p)) (coord2 (VALUED_1.smul x p)) := by
          rw [← th65 two_isNatural hx hp]; exact th53 hxp
    _ = point2 (x *ᶜ coord1 p) (x *ᶜ coord2 p) := by rw [hc1, hc2]

/-- `EUCLID:58` (`Th58`): `x * |[x1, y1]| = |[x * x1, x * y1]|`. -/
theorem th58 {x x1 y1 : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1) :
    RLVECT_1.smul (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toRLSStruct x (point2 x1 y1) =
      point2 (x *ᶜ x1) (x *ᶜ y1) := by
  rw [th57 hx (point2_mem_TOP_REAL_2 hx1 hy1), (th52 x1 y1).1, (th52 x1 y1).2]

/-- `EUCLID:59` (`Th59`): `-p = |[-p`1, -p`2]|`. -/
theorem th59 {p : TarskiSet.{u}}
    (hp : p ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier) :
    ALGSTR_0.neg (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddLoopStr p =
      point2 (-ᶜ coord1 p) (-ᶜ coord2 p) := by
  have h1 : XREAL_0.isReal (coord1 p) := apply_isReal_of_realFinSeq (th24 two_isNatural hp) FUNCT_3.one
  have h2 : XREAL_0.isReal (coord2 p) := apply_isReal_of_realFinSeq (th24 two_isNatural hp) CARD_1.num2
  rw [th39 two_isNatural hp, th57 (XREAL_0.neg_isReal one_isReal) hp,
      XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex h1), one_mul_real h1,
      XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex h2), one_mul_real h2]

/-- `EUCLID:60` (`Th60`): `-|[x1, y1]| = |[-x1, -y1]|`. -/
theorem th60 {x1 y1 : TarskiSet.{u}} (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1) :
    ALGSTR_0.neg (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddLoopStr (point2 x1 y1) =
      point2 (-ᶜ x1) (-ᶜ y1) := by
  rw [th59 (point2_mem_TOP_REAL_2 hx1 hy1), (th52 x1 y1).1, (th52 x1 y1).2]

/-- `EUCLID:61` (`Th61`): `p1 - p2 = |[p1`1 - p2`1, p1`2 - p2`2]|`. -/
theorem th61 {p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier)
    (hp2 : p2 ∈ (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).carrier) :
    ALGSTR_0.sub (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddLoopStr p1 p2 =
      point2 (coord1 p1 -ᶜ coord1 p2) (coord2 p1 -ᶜ coord2 p2) := by
  have g1 : XREAL_0.isReal (coord1 p2) := apply_isReal_of_realFinSeq (th24 two_isNatural hp2) FUNCT_3.one
  have g2 : XREAL_0.isReal (coord2 p2) := apply_isReal_of_realFinSeq (th24 two_isNatural hp2) CARD_1.num2
  rw [ALGSTR_0.sub, th59 hp2, th55 hp1 (point2_mem_TOP_REAL_2 (XREAL_0.neg_isReal g1) (XREAL_0.neg_isReal g2)),
      (th52 _ _).1, (th52 _ _).2, ← sub_def _ _, ← sub_def _ _]

/-- `EUCLID:62` (`Th62`): `|[x1, y1]| - |[x2, y2]| = |[x1 - x2, y1 - y2]|`. -/
theorem th62 {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : XREAL_0.isReal x1) (hy1 : XREAL_0.isReal y1)
    (hx2 : XREAL_0.isReal x2) (hy2 : XREAL_0.isReal y2) :
    ALGSTR_0.sub (TOP_REAL (CARD_1.num2 : TarskiSet.{u}) two_isNatural).toAddLoopStr
        (point2 x1 y1) (point2 x2 y2) =
      point2 (x1 -ᶜ x2) (y1 -ᶜ y2) := by
  rw [th61 (point2_mem_TOP_REAL_2 hx1 hy1) (point2_mem_TOP_REAL_2 hx2 hy2),
      (th52 x1 y1).1, (th52 x1 y1).2, (th52 x2 y2).1, (th52 x2 y2).2]

/-! ## Section 5: Metric Subspaces, `1*n`, and Remaining Theorems (`Def11`–`Def12`, `Th63`, `Th72`–`Th77`) -/

/-- `EUCLID:63` (`Th63`): for `P = Q ⊆ REAL n`, `(TOP-REAL n)|P = TopSpaceMetr ((Euclid n)|Q)`. -/
theorem th63 {n P Q : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hQ : Q ⊆ (Euclid n).carrier) (hQne : Q ≠ (∅ : TarskiSet.{u})) (hPQ : P = Q) :
    PRE_TOPC.restrictTop (TOP_REAL n hn).toTopStruct P =
      PCOMPS_1.TopSpaceMetr (TOPMETR.metrRestrict (Euclid n) Q hQ) := by
  subst hPQ
  rw [def8_top hn]
  have hsub : PRE_TOPC.isSubSpace
      (PCOMPS_1.TopSpaceMetr (TOPMETR.metrRestrict (Euclid n) P hQ))
      (PCOMPS_1.TopSpaceMetr (Euclid n)) :=
    TOPMETR.th13 (Euclid_isMetrSpace hn) (TOPMETR.metrSub_isMetrSubSpace hQ)
      (TOPMETR.metrSub_isMetrSpace hQ hQne (Euclid_isMetrSpace hn))
  exact (PRE_TOPC.restrictTop_unique hsub rfl).symm

/-- `EUCLID:def 11`: `1*n = n |-> 1`. -/
noncomputable def oneVec (n : TarskiSet.{u}) : TarskiSet.{u} :=
  FINSEQ_2.constSeq n (FUNCT_3.one : TarskiSet.{u})

theorem oneVec_mem_REALn {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    oneVec n ∈ REALn n := by
  rw [REALn, FINSEQ_2.mem_tuplesOn_iff]
  have hfs := FINSEQ_2.constSeq_isFinSequence hn (FUNCT_3.one : TarskiSet.{u})
  have hrng : RELAT_1.rng (oneVec n) ⊆ NUMBERS.REAL := by
    intro y hy
    have hsub := (FUNCOP_1.th13 (FINSEQ_1.Seg n) (FUNCT_3.one : TarskiSet.{u})).2 y hy
    rw [(TARSKI.def1 _ _).mp hsub]; exact one_isReal
  exact ⟨⟨hfs, hrng⟩, FINSEQ_2.constSeq_len hn _⟩

/-- `EUCLID:def 12`: `1.REAL n = 1*n` as a point of `TOP-REAL n`. -/
noncomputable def oneREAL (n : TarskiSet.{u}) : TarskiSet.{u} :=
  oneVec n

theorem oneREAL_mem_TOP_REAL {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    oneREAL n ∈ (TOP_REAL n hn).carrier :=
  th22 hn ▸ oneVec_mem_REALn hn

/-- `EUCLID:72` (`Th72`): `abs (1*n) = n |-> 1`. -/
theorem th72 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    VALUED_1.fabs (oneVec n) = FINSEQ_2.constSeq n (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (oneVec_mem_REALn hn)
  have hdom : RELAT_1.dom (VALUED_1.fabs (oneVec n)) = RELAT_1.dom (oneVec n) :=
    VALUED_1.def11_dom _
  apply isFinSeq_eq_ext (fabs_isFinSeqOf_REAL h1.1).1 h1.1.1 hdom
  intro i hi
  have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom h1 ▸ (VALUED_1.def11_dom _ ▸ hi)
  rw [VALUED_1.def11_apply hi, oneVec, FINSEQ_2.th57 hiSeg, COMPLEX1.th43 one_isReal (NAT_1.th2 one_isNatural)]

/-- `EUCLID:73` (`Th73`): `|.1*n.| = sqrt n`. -/
theorem th73 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    norm (oneVec n) = SQUARE_1.sqrt n := by
  have h1 := (FINSEQ_2.mem_tuplesOn_iff n NUMBERS.REAL _).mp (oneVec_mem_REALn hn)
  have hsq : VALUED_1.fsq (oneVec n) = FINSEQ_2.constSeq n (FUNCT_3.one : TarskiSet.{u}) := by
    have hdom : RELAT_1.dom (VALUED_1.fsq (oneVec n)) = RELAT_1.dom (oneVec n) :=
      (VALUED_1.th11 h1.1.1.1 (isComplexValued_of_realValued h1.1.2)).1
    apply isFinSeq_eq_ext (fsq_isFinSeqOf_REAL h1.1).1 h1.1.1 hdom
    intro i hi
    have hiSeg : i ∈ FINSEQ_1.Seg n := tuple_dom h1 ▸ (hdom ▸ hi)
    rw [(VALUED_1.th11 h1.1.1.1 (isComplexValued_of_realValued h1.1.2)).2 i,
        oneVec, FINSEQ_2.th57 hiSeg, SQUARE_1.sq, one_mul_real one_isReal]
  unfold norm
  rw [hsq, RVSUM_1.th80 hn one_isReal, mul_one_real (NUMBERS.th19 n ((ORDINAL1.def12 n).mp hn))]

/-- `EUCLID:74` (`Th74`): `|.1.REAL n.| = sqrt n`. -/
theorem th74 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    norm (oneREAL n) = SQUARE_1.sqrt n :=
  th73 hn

/-- `EUCLID:75` (`Th75`): `1 ≤ n → 1 ≤ |.1.REAL n.|`. -/
theorem th75 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1n : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ n) :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ norm (oneREAL n) := by
  rw [th74 hn, ← SQUARE_1.th18]
  exact SQUARE_1.th26 one_isReal (NUMBERS.th19 n ((ORDINAL1.def12 n).mp hn))
    (NAT_1.th2 one_isNatural) h1n

/-- `EUCLID:76` (`Th76`): every `FinSequence of REAL` `f` is an element of `REAL (len f)`
    and a point of `TOP-REAL (len f)`. -/
theorem th76 {f : TarskiSet.{u}} (hf : FINSEQ_1.isFinSequenceOf NUMBERS.REAL f) :
    f ∈ REALn (FINSEQ_1.len f) ∧
    f ∈ (TOP_REAL (FINSEQ_1.len f) (FINSEQ_1.len_isNatural hf.1)).carrier :=
  ⟨lm1 hf, th22 (FINSEQ_1.len_isNatural hf.1) ▸ lm1 hf⟩

/-- `EUCLID:77` (`Th77`): `REAL 0 = {0.TOP-REAL 0}`. -/
theorem th77 :
    REALn (∅ : TarskiSet.{u}) =
      TARSKI.singleton (TOP_REAL (∅ : TarskiSet.{u}) zero_isNatural).ZeroF := by
  rw [REALn, FINSEQ_2.th94 NUMBERS.REAL, th70 zero_isNatural, zeroVec, FINSEQ_2.th58]

end EUCLID
