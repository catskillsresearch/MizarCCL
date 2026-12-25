module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.SQUARE_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.BINOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.NORMSP_1
public import MizarCCL.VFUNCT_1

/-!
# MizarCCL.BHSP_1 — Real Unitary Space. Preliminary Concepts

Formalization of Mizar MML article BHSP_1 (Jan Popiolek, 1991):
UNITSTR, inner product x .|. y (Def1), RealUnitarySpace-like (Def2),
RealUnitarySpace mode and existence registration, orthogonality (Def3),
induced norm ||.x.|| (Def4), induced distance dist(x, y) (Def5),
sequence shift seq + x (Def6), and all 63 theorems (th1..th63).
-/

@[expose] public section

namespace BHSP_1

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff x).mp he)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ two_isNatural

private theorem neg_one_isReal : XREAL_0.isReal (XCMPLX_0.neg (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XCMPLX_0.real_isComplex ha

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add a (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) (rC ha), add_zero_r ha]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal, ARYTM_0.th19 ha one_isReal rfl]

private theorem one_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul FUNCT_3.one a = a := by
  rw [XCMPLX_0.mul_comm (rC one_isReal) (rC ha), mul_one_r ha]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem zero_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul (∅ : TarskiSet.{u}) a = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_comm (rC zero_isReal) (rC ha), mul_zero_r ha]

private theorem neg_zero_r : XCMPLX_0.neg (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have h := XCMPLX_0.def6 (rC zero_isReal)
  rw [zero_add_r (XREAL_0.neg_isReal zero_isReal)] at h
  exact h

private theorem sub_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.sub a (∅ : TarskiSet.{u}) = a := by
  change XCMPLX_0.add a (XCMPLX_0.neg ∅) = a
  rw [neg_zero_r, add_zero_r ha]

private theorem neg_mul_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XCMPLX_0.mul (XCMPLX_0.neg a) b = XCMPLX_0.neg (XCMPLX_0.mul a b) :=
  XCMPLX_1.th174 (rC ha) (rC hb)

private theorem mul_neg_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XCMPLX_0.mul a (XCMPLX_0.neg b) = XCMPLX_0.neg (XCMPLX_0.mul a b) := by
  rw [XCMPLX_0.mul_comm (rC ha) (XCMPLX_0.neg_isComplex (rC hb)),
      neg_mul_r hb ha, XCMPLX_0.mul_comm (rC hb) (rC ha)]

private theorem neg_one_mul_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul (XCMPLX_0.neg FUNCT_3.one) a = XCMPLX_0.neg a := by
  rw [neg_mul_r one_isReal ha, one_mul_r ha]

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h1 h2

private theorem le_refl_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.le a a :=
  XXREAL_0.le_refl (XXREAL_0.real_isExtReal ha)

private theorem sqrt_sq_eq_abs {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    SQUARE_1.sqrt (SQUARE_1.sq a) = COMPLEX1.cabs a := by
  rcases XXREAL_0.le_connected (XXREAL_0.real_isExtReal zero_isReal) (XXREAL_0.real_isExtReal ha) with h0 | h0
  · rw [SQUARE_1.th22 ha h0, COMPLEX1.th43 ha h0]
  · rw [SQUARE_1.th23 ha h0, COMPLEX1.th70 ha h0]

private theorem ne_empty_not_isEmpty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X :=
  fun hE => hE (XBOOLE_0.th7 hX)

private theorem elem_mem {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  (SUBSET_1.isElement_iff_mem (ne_empty_not_isEmpty hX)).mp hx

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  SUBSET_1.isElement_of hx

private theorem seq_eq_of_apply {X : STRUCT_0.OneSorted.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X) (h2 : NORMSP_1.isSequenceOf S2 X)
    (heq : ∀ n, n ∈ NUMBERS.NAT → FUNCT_1.apply S1 n = FUNCT_1.apply S2 n) :
    S1 = S2 := by
  have hf1 : FUNCT_1.isFunction S1 := h1.1.1
  have hf2 : FUNCT_1.isFunction S2 := h2.1.1
  have hd1 : RELAT_1.dom S1 = NUMBERS.NAT := h1.2.1 hX
  have hd2 : RELAT_1.dom S2 = NUMBERS.NAT := h2.2.1 hX
  exact FUNCT_1.th2 hf1 hf2 (hd1.trans hd2.symm) (fun n hn => heq n (hd1 ▸ hn))

-- ============================================================================
-- Structure UNITSTR and Inner Product (Def1, Def2, Registrations)
-- ============================================================================

/-- Mizar BHSP_1:struct 1 (UNITSTR): real linear space structure with scalar inner product. -/
structure UNITSTR.{u} extends RLVECT_1.RLSStruct.{u} where
  scalar : TarskiSet.{u}
  scalar_isFunctionOf :
    FUNCT_2.isFunctionOf scalar (ZFMISC_1.product carrier carrier) NUMBERS.REAL

/-- Mizar BHSP_1:def 1: inner product x .|. y = (the scalar of X).[x, y]. -/
noncomputable def inner (X : UNITSTR.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 X.scalar x y

theorem inner_isReal {X : UNITSTR.{u}} (_hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XREAL_0.isReal (inner X x y) := by
  have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0 ▸ zero_isReal)
  have hpair : TARSKI.pair x y ∈ ZFMISC_1.product X.carrier X.carrier :=
    (ZFMISC_1.th87).mpr ⟨hx, hy⟩
  have hdom : RELAT_1.dom X.scalar = ZFMISC_1.product X.carrier X.carrier :=
    X.scalar_isFunctionOf.2.1 hRne
  have hd : TARSKI.pair x y ∈ RELAT_1.dom X.scalar := hdom.symm ▸ hpair
  have hmem : TARSKI.pair (TARSKI.pair x y) (FUNCT_1.apply X.scalar (TARSKI.pair x y)) ∈ X.scalar :=
    (@FUNCT_1.def2 X.scalar (TARSKI.pair x y)).1 hd
  exact ((ZFMISC_1.th87).mp (X.scalar_isFunctionOf.1.2 _ hmem)).2

/-- Mizar BHSP_1:def 2 (RealUnitarySpace-like). -/
def isRealUnitarySpaceLike (X : UNITSTR.{u}) : Prop :=
  ∀ x y z a, x ∈ X.carrier → y ∈ X.carrier → z ∈ X.carrier → XREAL_0.isReal a →
    (inner X x x = (∅ : TarskiSet.{u}) ↔ x = X.ZeroF) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (inner X x x) ∧
    inner X x y = inner X y x ∧
    inner X (ALGSTR_0.add X.toAddMagma x y) z = XCMPLX_0.add (inner X x z) (inner X y z) ∧
    inner X (RLVECT_1.smul X.toRLSStruct a x) y = XCMPLX_0.mul a (inner X x y)

/-- Mizar BHSP_1 mode RealUnitarySpace. -/
def isRealUnitarySpace (X : UNITSTR.{u}) : Prop :=
  isRealUnitarySpaceLike X ∧ RLVECT_1.isRealLinearSpace X.toRLSStruct

/-- Trivial 1-point RealUnitarySpace on 1 = {∅}. -/
noncomputable def trivialUNITSTR : UNITSTR.{u} where
  toRLSStruct := RLVECT_1.TrivialRLSStruct
  scalar := FUNCOP_1.mapsTo (ZFMISC_1.product CARD_1.num1 CARD_1.num1) (∅ : TarskiSet.{u})
  scalar_isFunctionOf := by
    have hfn := FUNCOP_1.mapsTo_isFunction (ZFMISC_1.product CARD_1.num1 CARD_1.num1) (∅ : TarskiSet.{u})
    have hdom := FUNCOP_1.mapsTo_dom (ZFMISC_1.product CARD_1.num1 CARD_1.num1) (∅ : TarskiSet.{u})
    have hrng : RELAT_1.rng (FUNCOP_1.mapsTo (ZFMISC_1.product CARD_1.num1 CARD_1.num1) (∅ : TarskiSet.{u})) ⊆ NUMBERS.REAL := by
      intro y hy
      rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨z, hz, rfl⟩
      rw [hdom] at hz
      rw [FUNCOP_1.th7 hz]
      exact zero_isReal
    exact FUNCT_2.functionOf_of hfn hdom hrng

/-- Registration 1: existence of a non-empty strict UNITSTR. -/
private theorem num1_eq_sing : (CARD_1.num1 : TarskiSet.{u}) = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  change x ∈ ORDINAL1.succ (∅ : TarskiSet.{u}) ↔ x ∈ TARSKI.singleton (∅ : TarskiSet.{u})
  rw [ORDINAL1.succ, XBOOLE_0.def3]
  exact ⟨fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff x).mp he)) id, Or.inr⟩

private theorem mem_num1_iff {x : TarskiSet.{u}} : x ∈ (CARD_1.num1 : TarskiSet.{u}) ↔ x = (∅ : TarskiSet.{u}) := by
  rw [num1_eq_sing, TARSKI.def1]

private theorem num1_ne_empty : (CARD_1.num1 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  have hm : (∅ : TarskiSet.{u}) ∈ (CARD_1.num1 : TarskiSet.{u}) := mem_num1_iff.mpr rfl
  rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem TrivialRLSStruct_isRealLinearSpace :
    RLVECT_1.isRealLinearSpace (RLVECT_1.TrivialRLSStruct.{u}) := by
  have h1 : ∀ x, STRUCT_0.isElement x RLVECT_1.TrivialRLSStruct.toOneSorted → x = (∅ : TarskiSet.{u}) :=
    fun x hx => mem_num1_iff.mp (elem_mem num1_ne_empty hx)
  have hadd0 : ∀ x y, STRUCT_0.isElement x RLVECT_1.TrivialRLSStruct.toOneSorted →
      STRUCT_0.isElement y RLVECT_1.TrivialRLSStruct.toOneSorted →
      ALGSTR_0.add RLVECT_1.TrivialRLSStruct.toAddMagma x y = (∅ : TarskiSet.{u}) :=
    fun x y hx hy => h1 _ (ALGSTR_0.add_isElement RLVECT_1.TrivialRLSStruct.toAddMagma hx hy)
  have hsmul0 : ∀ a x, XREAL_0.isReal a → STRUCT_0.isElement x RLVECT_1.TrivialRLSStruct.toOneSorted →
      RLVECT_1.smul RLVECT_1.TrivialRLSStruct a x = (∅ : TarskiSet.{u}) :=
    fun a x ha hx => h1 _ (RLVECT_1.smul_isElement RLVECT_1.TrivialRLSStruct ha hx)
  have h0e : STRUCT_0.isElement (∅ : TarskiSet.{u}) RLVECT_1.TrivialRLSStruct.toOneSorted :=
    mem_elem (mem_num1_iff.mpr rfl)
  refine ⟨num1_ne_empty, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy; rw [hadd0 x y hx hy, hadd0 y x hy hx]
  · intro x y z hx hy hz
    rw [hadd0 _ z (ALGSTR_0.add_isElement _ hx hy) hz, hadd0 x _ hx (ALGSTR_0.add_isElement _ hy hz)]
  · intro x hx; rw [hadd0 x _ hx (STRUCT_0.zero_isElement _), h1 x hx]
  · intro x hx; exact ⟨∅, h0e, hadd0 x _ hx h0e⟩
  · intro a v w ha hv hw
    rw [hsmul0 a _ ha (ALGSTR_0.add_isElement RLVECT_1.TrivialRLSStruct.toAddMagma hv hw),
        hadd0 _ _ (RLVECT_1.smul_isElement _ ha hv) (RLVECT_1.smul_isElement _ ha hw)]
  · intro a b v ha hb hv
    rw [hsmul0 _ v (XREAL_0.add_isReal ha hb) hv,
        hadd0 _ _ (RLVECT_1.smul_isElement _ ha hv) (RLVECT_1.smul_isElement _ hb hv)]
  · intro a b v ha hb hv
    rw [hsmul0 _ v (XREAL_0.mul_isReal ha hb) hv,
        hsmul0 a _ ha (RLVECT_1.smul_isElement _ hb hv)]
  · intro v hv; rw [hsmul0 _ v one_isReal hv, h1 v hv]

/-- Registration 1: existence of a non-empty strict UNITSTR. -/
theorem UNITSTR_nonempty_exists : ∃ X : UNITSTR.{u}, X.carrier ≠ (∅ : TarskiSet.{u}) :=
  ⟨trivialUNITSTR, num1_ne_empty⟩

/-- Registration 2: existence of a RealUnitarySpace. -/
theorem RealUnitarySpace_exists : ∃ X : UNITSTR.{u}, isRealUnitarySpace X := by
  refine ⟨trivialUNITSTR, ?_, TrivialRLSStruct_isRealLinearSpace⟩
  intro x y z a hx hy hz ha
  have hx0 : x = (∅ : TarskiSet.{u}) := mem_num1_iff.mp hx
  have hval : ∀ u v, u ∈ CARD_1.num1 → v ∈ CARD_1.num1 → inner trivialUNITSTR u v = (∅ : TarskiSet.{u}) :=
    fun u v hu hv => FUNCOP_1.th7 ((ZFMISC_1.th87).mpr ⟨hu, hv⟩)
  have hadd : ALGSTR_0.add trivialUNITSTR.toAddMagma x y ∈ CARD_1.num1 :=
    elem_mem TrivialRLSStruct_isRealLinearSpace.1
      (ALGSTR_0.add_isElement trivialUNITSTR.toAddMagma (mem_elem hx) (mem_elem hy))
  have hsm : RLVECT_1.smul trivialUNITSTR.toRLSStruct a x ∈ CARD_1.num1 :=
    elem_mem TrivialRLSStruct_isRealLinearSpace.1
      (RLVECT_1.smul_isElement trivialUNITSTR.toRLSStruct ha (mem_elem hx))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hval x x hx hx, hx0]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · rw [hval x x hx hx]; exact le_refl_r zero_isReal
  · rw [hval x y hx hy, hval y x hy hx]
  · rw [hval _ z hadd hz, hval x z hx hz, hval y z hy hz, add_zero_r zero_isReal]
  · rw [hval _ y hsm hy, hval x y hx hy, mul_zero_r ha]

-- Convenient vector-space closure helpers for a RealUnitarySpace
private theorem zero_mem {X : UNITSTR.{u}} (hX : isRealUnitarySpace X) : X.ZeroF ∈ X.carrier :=
  elem_mem hX.2.1 X.zeroF_elem

private theorem add_mem {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    ALGSTR_0.add X.toAddMagma x y ∈ X.carrier :=
  elem_mem hX.2.1 (ALGSTR_0.add_isElement X.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem neg_mem {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} : ALGSTR_0.neg X.toAddLoopStr x ∈ X.carrier :=
  elem_mem hX.2.1 (ALGSTR_0.neg_isElement X.toAddLoopStr x)

private theorem sub_mem {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (y : TarskiSet.{u}) (hx : x ∈ X.carrier) :
    ALGSTR_0.sub X.toAddLoopStr x y ∈ X.carrier :=
  add_mem hX hx (neg_mem hX)

private theorem smul_mem {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier) :
    RLVECT_1.smul X.toRLSStruct a x ∈ X.carrier :=
  elem_mem hX.2.1 (RLVECT_1.smul_isElement X.toRLSStruct ha (mem_elem hx))

private theorem sub_add_cancel {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x y) y = x := by
  have hass := hX.2.2.2.1; have h0 := hX.2.2.2.2.1; have hrc := hX.2.2.2.2.2.1
  change ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr y)) y = x
  rw [hass x (ALGSTR_0.neg X.toAddLoopStr y) y (mem_elem hx) (ALGSTR_0.neg_isElement _ y) (mem_elem hy),
      (RLVECT_1.th5 hass h0 hrc (mem_elem hy)).2, h0 x (mem_elem hx)]

private theorem inner_symm {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X x y = inner X y x :=
  (hX.1 x y x (∅ : TarskiSet.{u}) hx hy hx zero_isReal).2.2.1

private theorem inner_add_left {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    inner X (ALGSTR_0.add X.toAddMagma x y) z = XCMPLX_0.add (inner X x z) (inner X y z) :=
  (hX.1 x y z (∅ : TarskiSet.{u}) hx hy hz zero_isReal).2.2.2.1

private theorem inner_smul_left {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {a x y : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (RLVECT_1.smul X.toRLSStruct a x) y = XCMPLX_0.mul a (inner X x y) :=
  (hX.1 x y x a hx hy hx ha).2.2.2.2

private theorem inner_self_nonneg {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    XXREAL_0.le (∅ : TarskiSet.{u}) (inner X x x) :=
  (hX.1 x x x (∅ : TarskiSet.{u}) hx hx hx zero_isReal).2.1

private theorem inner_self_eq_zero_iff {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    inner X x x = (∅ : TarskiSet.{u}) ↔ x = X.ZeroF :=
  (hX.1 x x x (∅ : TarskiSet.{u}) hx hx hx zero_isReal).1

-- ============================================================================
-- Inner Product Theorems (Th1 - Th19)
-- ============================================================================

/-- Mizar BHSP_1:1: (0.X) .|. (0.X) = 0. -/
theorem th1 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X) :
    inner X X.ZeroF X.ZeroF = (∅ : TarskiSet.{u}) :=
  (inner_self_eq_zero_iff hX (zero_mem hX)).mpr rfl

/-- Mizar BHSP_1:2: x .|. (y + z) = x .|. y + x .|. z. -/
theorem th2 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    inner X x (ALGSTR_0.add X.toAddMagma y z) = XCMPLX_0.add (inner X x y) (inner X x z) := by
  rw [inner_symm hX hx (add_mem hX hy hz), inner_add_left hX hy hz hx,
      inner_symm hX hy hx, inner_symm hX hz hx]

/-- Mizar BHSP_1:3: x .|. (a * y) = a * (x .|. y). -/
theorem th3 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {a x y : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X x (RLVECT_1.smul X.toRLSStruct a y) = XCMPLX_0.mul a (inner X x y) := by
  rw [inner_symm hX hx (smul_mem hX ha hy), inner_smul_left hX ha hy hx, inner_symm hX hy hx]

/-- Mizar BHSP_1:4: (a * x) .|. y = x .|. (a * y). -/
theorem th4 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {a x y : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (RLVECT_1.smul X.toRLSStruct a x) y = inner X x (RLVECT_1.smul X.toRLSStruct a y) := by
  rw [inner_smul_left hX ha hx hy, th3 hX ha hx hy]

/-- Mizar BHSP_1:5: (a * x + b * y) .|. z = a * (x .|. z) + b * (y .|. z). -/
theorem th5 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {a b x y z : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    inner X (ALGSTR_0.add X.toAddMagma (RLVECT_1.smul X.toRLSStruct a x) (RLVECT_1.smul X.toRLSStruct b y)) z =
      XCMPLX_0.add (XCMPLX_0.mul a (inner X x z)) (XCMPLX_0.mul b (inner X y z)) := by
  rw [inner_add_left hX (smul_mem hX ha hx) (smul_mem hX hb hy) hz,
      inner_smul_left hX ha hx hz, inner_smul_left hX hb hy hz]

/-- Mizar BHSP_1:6: x .|. (a * y + b * z) = a * (x .|. y) + b * (x .|. z). -/
theorem th6 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {a b x y z : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    inner X x (ALGSTR_0.add X.toAddMagma (RLVECT_1.smul X.toRLSStruct a y) (RLVECT_1.smul X.toRLSStruct b z)) =
      XCMPLX_0.add (XCMPLX_0.mul a (inner X x y)) (XCMPLX_0.mul b (inner X x z)) := by
  rw [inner_symm hX hx (add_mem hX (smul_mem hX ha hy) (smul_mem hX hb hz)),
      th5 hX ha hb hy hz hx, inner_symm hX hy hx, inner_symm hX hz hx]

/-- Mizar BHSP_1:8: (-x) .|. y = -(x .|. y). -/
theorem th8 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (ALGSTR_0.neg X.toAddLoopStr x) y = XCMPLX_0.neg (inner X x y) := by
  rw [RLVECT_1.th16 hX.2 (mem_elem hx), inner_smul_left hX neg_one_isReal hx hy,
      neg_one_mul_r (inner_isReal hX.2.1 hx hy)]

/-- Mizar BHSP_1:9: x .|. (-y) = -(x .|. y). -/
theorem th9 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X x (ALGSTR_0.neg X.toAddLoopStr y) = XCMPLX_0.neg (inner X x y) := by
  rw [inner_symm hX hx (neg_mem hX), th8 hX hy hx, inner_symm hX hy hx]

/-- Mizar BHSP_1:7: (-x) .|. y = x .|. (-y). -/
theorem th7 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (ALGSTR_0.neg X.toAddLoopStr x) y = inner X x (ALGSTR_0.neg X.toAddLoopStr y) := by
  rw [th8 hX hx hy, th9 hX hx hy]

/-- Mizar BHSP_1:10: (-x) .|. (-y) = x .|. y. -/
theorem th10 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (ALGSTR_0.neg X.toAddLoopStr x) (ALGSTR_0.neg X.toAddLoopStr y) = inner X x y := by
  rw [th8 hX hx (neg_mem hX), th9 hX hx hy, XCMPLX_0.neg_involutive (rC (inner_isReal hX.2.1 hx hy))]

/-- Mizar BHSP_1:11: (x - y) .|. z = x .|. z - y .|. z. -/
theorem th11 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    inner X (ALGSTR_0.sub X.toAddLoopStr x y) z = XCMPLX_0.sub (inner X x z) (inner X y z) := by
  change inner X (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr y)) z = _
  rw [inner_add_left hX hx (neg_mem hX) hz, th8 hX hy hz]
  rfl

/-- Mizar BHSP_1:12: x .|. (y - z) = x .|. y - x .|. z. -/
theorem th12 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    inner X x (ALGSTR_0.sub X.toAddLoopStr y z) = XCMPLX_0.sub (inner X x y) (inner X x z) := by
  rw [inner_symm hX hx (sub_mem hX _ hy), th11 hX hy hz hx, inner_symm hX hy hx, inner_symm hX hz hx]

/-- Mizar BHSP_1:13: (x - y) .|. (u - v) = x .|. u - x .|. v - y .|. u + y .|. v. -/
theorem th13 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y u v : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (hu : u ∈ X.carrier) (hv : v ∈ X.carrier) :
    inner X (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr u v) =
      XCMPLX_0.add (XCMPLX_0.sub (XCMPLX_0.sub (inner X x u) (inner X x v)) (inner X y u)) (inner X y v) := by
  rw [th11 hX hx hy (sub_mem hX _ hu), th12 hX hx hu hv, th12 hX hy hu hv]
  exact XCMPLX_1.th37 (rC (XREAL_0.sub_isReal (inner_isReal hX.2.1 hx hu) (inner_isReal hX.2.1 hx hv)))
                      (rC (inner_isReal hX.2.1 hy hu)) (rC (inner_isReal hX.2.1 hy hv))

/-- Mizar BHSP_1:14: (0.X) .|. x = 0. -/
theorem th14 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    inner X X.ZeroF x = (∅ : TarskiSet.{u}) := by
  change inner X (STRUCT_0.zero X.toZeroStr) x = _
  rw [← RLVECT_1.th10 hX.2 zero_isReal (mem_elem hx) (Or.inl rfl), inner_smul_left hX zero_isReal hx hx,
      zero_mul_r (inner_isReal hX.2.1 hx hx)]

/-- Mizar BHSP_1:15: x .|. (0.X) = 0. -/
theorem th15 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    inner X x X.ZeroF = (∅ : TarskiSet.{u}) := by
  rw [inner_symm hX hx (zero_mem hX), th14 hX hx]

/-- Mizar BHSP_1:16: (x + y) .|. (x + y) = x .|. x + 2 * (x .|. y) + y .|. y. -/
theorem th16 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (ALGSTR_0.add X.toAddMagma x y) (ALGSTR_0.add X.toAddMagma x y) =
      XCMPLX_0.add (XCMPLX_0.add (inner X x x) (XCMPLX_0.mul XCMPLX_1.two (inner X x y))) (inner X y y) := by
  rw [inner_add_left hX hx hy (add_mem hX hx hy), th2 hX hx hx hy, th2 hX hy hx hy,
      inner_symm hX hy hx]
  have hxx := rC (inner_isReal hX.2.1 hx hx)
  have hxy := rC (inner_isReal hX.2.1 hx hy)
  have hyy := rC (inner_isReal hX.2.1 hy hy)
  rw [← XCMPLX_1.th1 hxx hxy (XCMPLX_0.add_isComplex hxy hyy),
      XCMPLX_1.th1 hxy hxy hyy,
      ← XCMPLX_1.th11 hxy,
      XCMPLX_1.th1 hxx (XCMPLX_0.mul_isComplex (rC two_isReal) hxy) hyy]

/-- Mizar BHSP_1:17: (x + y) .|. (x - y) = x .|. x - y .|. y. -/
theorem th17 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (ALGSTR_0.add X.toAddMagma x y) (ALGSTR_0.sub X.toAddLoopStr x y) =
      XCMPLX_0.sub (inner X x x) (inner X y y) := by
  rw [inner_add_left hX hx hy (sub_mem hX _ hx), th12 hX hx hx hy, th12 hX hy hx hy, inner_symm hX hy hx]
  have hxx := rC (inner_isReal hX.2.1 hx hx)
  have hxy := rC (inner_isReal hX.2.1 hx hy)
  have hyy := rC (inner_isReal hX.2.1 hy hy)
  change XCMPLX_0.add (XCMPLX_0.add (inner X x x) (XCMPLX_0.neg (inner X x y)))
           (XCMPLX_0.add (inner X x y) (XCMPLX_0.neg (inner X y y))) =
         XCMPLX_0.add (inner X x x) (XCMPLX_0.neg (inner X y y))
  rw [← XCMPLX_1.th1 hxx (XCMPLX_0.neg_isComplex hxy) (XCMPLX_0.add_isComplex hxy (XCMPLX_0.neg_isComplex hyy)),
      XCMPLX_1.th1 (XCMPLX_0.neg_isComplex hxy) hxy (XCMPLX_0.neg_isComplex hyy),
      XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hxy) hxy,
      XCMPLX_0.def6 hxy,
      zero_add_r (XREAL_0.neg_isReal (inner_isReal hX.2.1 hy hy))]

/-- Mizar BHSP_1:18: (x - y) .|. (x - y) = x .|. x - 2 * (x .|. y) + y .|. y. -/
theorem th18 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    inner X (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr x y) =
      XCMPLX_0.add (XCMPLX_0.sub (inner X x x) (XCMPLX_0.mul XCMPLX_1.two (inner X x y))) (inner X y y) := by
  change inner X (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr y))
                 (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr y)) = _
  rw [th16 hX hx (neg_mem hX), th9 hX hx hy, th10 hX hy hy,
      mul_neg_r two_isReal (inner_isReal hX.2.1 hx hy)]
  rfl

/-- Mizar BHSP_1:19 (Cauchy–Schwarz inequality): abs (x .|. y) ≤ sqrt (x .|. x) * sqrt (y .|. y). -/
theorem th19 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XXREAL_0.le (COMPLEX1.cabs (inner X x y))
      (XCMPLX_0.mul (SQUARE_1.sqrt (inner X x x)) (SQUARE_1.sqrt (inner X y y))) := by
  have hxxR := inner_isReal hX.2.1 hx hx
  have hyyR := inner_isReal hX.2.1 hy hy
  have hxyR := inner_isReal hX.2.1 hx hy
  have hxx0 := inner_self_nonneg hX hx
  have hyy0 := inner_self_nonneg hX hy
  by_cases hy0 : y = X.ZeroF
  · rw [hy0, th15 hX hx, th1 hX, COMPLEX1.th44, SQUARE_1.th17, mul_zero_r (SQUARE_1.sqrt_isReal _)]
    exact le_refl_r zero_isReal
  · have hyy_ne0 : inner X y y ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => hy0 ((inner_self_eq_zero_iff hX hy).mp h0)
    let t := XCMPLX_0.neg (XCMPLX_0.div (inner X x y) (inner X y y))
    have htR : XREAL_0.isReal t := XREAL_0.neg_isReal (XREAL_0.div_isReal hxyR hyyR)
    have hty_mem := smul_mem hX htR hy
    have hnonneg := inner_self_nonneg hX (add_mem hX hx hty_mem)
    rw [th16 hX hx hty_mem, th3 hX htR hx hy, inner_smul_left hX htR hy hty_mem, th3 hX htR hy hy] at hnonneg
    let q := XCMPLX_0.div (SQUARE_1.sq (inner X x y)) (inner X y y)
    have hqR : XREAL_0.isReal q := XREAL_0.div_isReal (SQUARE_1.sq_isReal hxyR) hyyR
    have hsimp : XCMPLX_0.add (XCMPLX_0.add (inner X x x)
                   (XCMPLX_0.mul XCMPLX_1.two (XCMPLX_0.mul t (inner X x y))))
                   (XCMPLX_0.mul t (XCMPLX_0.mul t (inner X y y))) =
                 XCMPLX_0.sub (inner X x x) q := by
      have hdivR := XREAL_0.div_isReal hxyR hyyR
      have hdivC := rC hdivR
      have hxyC := rC hxyR
      have hyyC := rC hyyR
      have hterm1 : XCMPLX_0.mul t (inner X x y) = XCMPLX_0.neg q := by
        change XCMPLX_0.mul (XCMPLX_0.neg (XCMPLX_0.div (inner X x y) (inner X y y))) (inner X x y) = _
        rw [neg_mul_r hdivR hxyR, XCMPLX_0.mul_comm hdivC hxyC, XCMPLX_1.th74 hxyC hxyC hyyC]
        rfl
      have hterm2 : XCMPLX_0.mul t (XCMPLX_0.mul t (inner X y y)) = q := by
        have ht_yy : XCMPLX_0.mul t (inner X y y) = XCMPLX_0.neg (inner X x y) := by
          change XCMPLX_0.mul (XCMPLX_0.neg (XCMPLX_0.div (inner X x y) (inner X y y))) (inner X y y) = _
          rw [neg_mul_r hdivR hyyR, XCMPLX_1.th87 hxyC hyyC hyy_ne0]
        rw [ht_yy, mul_neg_r htR hxyR, hterm1, XCMPLX_0.neg_involutive (rC hqR)]
      rw [hterm1, hterm2, mul_neg_r two_isReal hqR]
      have h2q : XCMPLX_0.add (XCMPLX_0.neg (XCMPLX_0.mul XCMPLX_1.two q)) q = XCMPLX_0.neg q := by
        have h2q_sub : XCMPLX_0.add (XCMPLX_0.mul XCMPLX_1.two q) (XCMPLX_0.neg q) = q := by
          rw [XCMPLX_1.th11 (rC hqR),
              ← XCMPLX_1.th1 (rC hqR) (rC hqR) (XCMPLX_0.neg_isComplex (rC hqR)),
              XCMPLX_0.def6 (rC hqR), add_zero_r hqR]
        have h2qC := XCMPLX_0.mul_isComplex (rC two_isReal) (rC hqR)
        calc XCMPLX_0.add (XCMPLX_0.neg (XCMPLX_0.mul XCMPLX_1.two q)) q
            = XCMPLX_0.add (XCMPLX_0.neg (XCMPLX_0.mul XCMPLX_1.two q)) (XCMPLX_0.add (XCMPLX_0.mul XCMPLX_1.two q) (XCMPLX_0.neg q)) := by
              rw [h2q_sub]
          _ = XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.neg (XCMPLX_0.mul XCMPLX_1.two q)) (XCMPLX_0.mul XCMPLX_1.two q)) (XCMPLX_0.neg q) :=
              XCMPLX_1.th1 (XCMPLX_0.neg_isComplex h2qC) h2qC (XCMPLX_0.neg_isComplex (rC hqR))
          _ = XCMPLX_0.neg q := by
              rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex h2qC) h2qC,
                  XCMPLX_0.def6 h2qC, zero_add_r (XREAL_0.neg_isReal hqR)]
      rw [← XCMPLX_1.th1 (rC hxxR) (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex (rC two_isReal) (rC hqR))) (rC hqR), h2q]
      rfl
    rw [hsimp] at hnonneg
    have hq_le : XXREAL_0.le q (inner X x x) := by
      have h := XREAL_1.th7 zero_isReal (XREAL_0.sub_isReal hxxR hqR) hqR hqR hnonneg (le_refl_r hqR)
      rw [zero_add_r hqR, ← XCMPLX_1.th27 (rC hxxR) (rC hqR)] at h
      exact h
    have hsq_le : XXREAL_0.le (SQUARE_1.sq (inner X x y)) (XCMPLX_0.mul (inner X x x) (inner X y y)) := by
      have hm := XREAL_1.th64 hqR hxxR hyyR hq_le hyy0
      rw [XCMPLX_1.th87 (rC (SQUARE_1.sq_isReal hxyR)) (rC hyyR) hyy_ne0] at hm
      exact hm
    have hsqrt_le := SQUARE_1.th26 (SQUARE_1.sq_isReal hxyR) (XREAL_0.mul_isReal hxxR hyyR)
                       (XREAL_1.th63 hxyR) hsq_le
    rw [sqrt_sq_eq_abs hxyR, SQUARE_1.th29 hxxR hyyR hxx0 hyy0] at hsqrt_le
    exact hsqrt_le

-- ============================================================================
-- Orthogonality (Def3, Th20 - Th25)
-- ============================================================================

/-- Mizar BHSP_1:def 3: x, y are_orthogonal iff x .|. y = 0. -/
def areOrthogonal (X : UNITSTR.{u}) (x y : TarskiSet.{u}) : Prop :=
  inner X x y = (∅ : TarskiSet.{u})

theorem areOrthogonal_symm {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (h : areOrthogonal X x y) : areOrthogonal X y x := by
  unfold areOrthogonal at *; rw [inner_symm hX hy hx]; exact h

/-- Mizar BHSP_1:20: x ⊥ y → x ⊥ -y. -/
theorem th20 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (h : areOrthogonal X x y) : areOrthogonal X x (ALGSTR_0.neg X.toAddLoopStr y) := by
  unfold areOrthogonal at *; rw [th9 hX hx hy, h, neg_zero_r]

/-- Mizar BHSP_1:21: x ⊥ y → -x ⊥ y. -/
theorem th21 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (h : areOrthogonal X x y) : areOrthogonal X (ALGSTR_0.neg X.toAddLoopStr x) y := by
  unfold areOrthogonal at *; rw [th8 hX hx hy, h, neg_zero_r]

/-- Mizar BHSP_1:22: x ⊥ y → -x ⊥ -y. -/
theorem th22 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (h : areOrthogonal X x y) :
    areOrthogonal X (ALGSTR_0.neg X.toAddLoopStr x) (ALGSTR_0.neg X.toAddLoopStr y) := by
  unfold areOrthogonal at *; rw [th10 hX hx hy]; exact h

/-- Mizar BHSP_1:23: x ⊥ 0.X. -/
theorem th23 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    areOrthogonal X x X.ZeroF :=
  th15 hX hx

/-- Mizar BHSP_1:24 (Pythagorean theorem +): x ⊥ y → (x + y) .|. (x + y) = x .|. x + y .|. y. -/
theorem th24 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (h : areOrthogonal X x y) :
    inner X (ALGSTR_0.add X.toAddMagma x y) (ALGSTR_0.add X.toAddMagma x y) =
      XCMPLX_0.add (inner X x x) (inner X y y) := by
  rw [th16 hX hx hy, h, mul_zero_r two_isReal, add_zero_r (inner_isReal hX.2.1 hx hx)]

/-- Mizar BHSP_1:25 (Pythagorean theorem -): x ⊥ y → (x - y) .|. (x - y) = x .|. x + y .|. y. -/
theorem th25 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (h : areOrthogonal X x y) :
    inner X (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr x y) =
      XCMPLX_0.add (inner X x x) (inner X y y) := by
  rw [th18 hX hx hy, h, mul_zero_r two_isReal, sub_zero_r (inner_isReal hX.2.1 hx hx)]

-- ============================================================================
-- Induced Norm (Def4, Th26 - Th33)
-- ============================================================================

/-- Mizar BHSP_1:def 4: induced norm ||.x.|| = sqrt (x .|. x). -/
noncomputable def norm (X : UNITSTR.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  SQUARE_1.sqrt (inner X x x)

theorem norm_isReal (X : UNITSTR.{u}) (x : TarskiSet.{u}) : XREAL_0.isReal (norm X x) :=
  SQUARE_1.sqrt_isReal _

/-- Mizar BHSP_1:26: ||.x.|| = 0 ↔ x = 0.X. -/
theorem th26 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    norm X x = (∅ : TarskiSet.{u}) ↔ x = X.ZeroF := by
  unfold norm
  constructor
  · intro h
    exact (inner_self_eq_zero_iff hX hx).mp
      (SQUARE_1.th24 (inner_isReal hX.2.1 hx hx) (inner_self_nonneg hX hx) h)
  · intro h; rw [h, th1 hX]; exact SQUARE_1.th17

/-- Mizar BHSP_1:27: ||.a * x.|| = abs a * ||.x.||. -/
theorem th27 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier) :
    norm X (RLVECT_1.smul X.toRLSStruct a x) = XCMPLX_0.mul (COMPLEX1.cabs a) (norm X x) := by
  unfold norm
  rw [inner_smul_left hX ha hx (smul_mem hX ha hx), th3 hX ha hx hx,
      XCMPLX_1.th4 (rC ha) (rC ha) (rC (inner_isReal hX.2.1 hx hx))]
  change SQUARE_1.sqrt (XCMPLX_0.mul (SQUARE_1.sq a) (inner X x x)) = _
  rw [SQUARE_1.th29 (SQUARE_1.sq_isReal ha) (inner_isReal hX.2.1 hx hx) (XREAL_1.th63 ha) (inner_self_nonneg hX hx),
      sqrt_sq_eq_abs ha]

/-- Mizar BHSP_1:28: 0 ≤ ||.x.||. -/
theorem th28 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    XXREAL_0.le (∅ : TarskiSet.{u}) (norm X x) :=
  (SQUARE_1.def2 (inner_isReal hX.2.1 hx hx) (inner_self_nonneg hX hx)).1

/-- Mizar BHSP_1:29: abs (x .|. y) ≤ ||.x.|| * ||.y.||. -/
theorem th29 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XXREAL_0.le (COMPLEX1.cabs (inner X x y)) (XCMPLX_0.mul (norm X x) (norm X y)) :=
  th19 hX hx hy

/-- Mizar BHSP_1:30 (Triangle inequality): ||.x + y.|| ≤ ||.x.|| + ||.y.||. -/
theorem th30 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XXREAL_0.le (norm X (ALGSTR_0.add X.toAddMagma x y)) (XCMPLX_0.add (norm X x) (norm X y)) := by
  have hxxR := inner_isReal hX.2.1 hx hx
  have hyyR := inner_isReal hX.2.1 hy hy
  have hxyR := inner_isReal hX.2.1 hx hy
  have hnxR := norm_isReal X x
  have hnyR := norm_isReal X y
  have hnx0 := th28 hX hx
  have hny0 := th28 hX hy
  have hcs := th29 hX hx hy
  have hxy_le : XXREAL_0.le (inner X x y) (XCMPLX_0.mul (norm X x) (norm X y)) :=
    le_trans_r hxyR (COMPLEX1.cabs_isReal _) (XREAL_0.mul_isReal hnxR hnyR)
      (ABSVALUE.th4 hxyR).2 hcs
  have h2xy_le : XXREAL_0.le (XCMPLX_0.mul XCMPLX_1.two (inner X x y))
                             (XCMPLX_0.mul XCMPLX_1.two (XCMPLX_0.mul (norm X x) (norm X y))) := by
    have h20 : XXREAL_0.le (∅ : TarskiSet.{u}) XCMPLX_1.two := NAT_1.th2 two_isNatural
    have h := XREAL_1.th64 hxyR (XREAL_0.mul_isReal hnxR hnyR) two_isReal hxy_le h20
    rw [XCMPLX_0.mul_comm (rC hxyR) (rC two_isReal),
        XCMPLX_0.mul_comm (rC (XREAL_0.mul_isReal hnxR hnyR)) (rC two_isReal)] at h
    exact h
  have hsum_le : XXREAL_0.le (inner X (ALGSTR_0.add X.toAddMagma x y) (ALGSTR_0.add X.toAddMagma x y))
                             (SQUARE_1.sq (XCMPLX_0.add (norm X x) (norm X y))) := by
    rw [th16 hX hx hy, SQUARE_1.th4 (rC hnxR) (rC hnyR)]
    have hnxsq : SQUARE_1.sq (norm X x) = inner X x x := (SQUARE_1.def2 hxxR (inner_self_nonneg hX hx)).2
    have hnysq : SQUARE_1.sq (norm X y) = inner X y y := (SQUARE_1.def2 hyyR (inner_self_nonneg hX hy)).2
    rw [hnxsq, hnysq, ← XCMPLX_1.th4 (rC two_isReal) (rC hnxR) (rC hnyR)]
    have h1 := XREAL_1.th7 hxxR hxxR (XREAL_0.mul_isReal two_isReal hxyR)
                 (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hnxR hnyR)) (le_refl_r hxxR) h2xy_le
    exact XREAL_1.th7 (XREAL_0.add_isReal hxxR (XREAL_0.mul_isReal two_isReal hxyR))
      (XREAL_0.add_isReal hxxR (XREAL_0.mul_isReal two_isReal (XREAL_0.mul_isReal hnxR hnyR)))
      hyyR hyyR h1 (le_refl_r hyyR)
  have hadd0 : XXREAL_0.le (∅ : TarskiSet.{u}) (XCMPLX_0.add (norm X x) (norm X y)) := by
    have h := XREAL_1.th7 zero_isReal hnxR zero_isReal hnyR hnx0 hny0
    rw [add_zero_r zero_isReal] at h; exact h
  have hsq := SQUARE_1.th26 (inner_isReal hX.2.1 (add_mem hX hx hy) (add_mem hX hx hy))
                (SQUARE_1.sq_isReal (XREAL_0.add_isReal hnxR hnyR))
                (inner_self_nonneg hX (add_mem hX hx hy)) hsum_le
  rw [SQUARE_1.th22 (XREAL_0.add_isReal hnxR hnyR) hadd0] at hsq
  exact hsq

/-- Mizar BHSP_1:31: ||.-x.|| = ||.x.||. -/
theorem th31 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    norm X (ALGSTR_0.neg X.toAddLoopStr x) = norm X x := by
  unfold norm; rw [th10 hX hx hx]

/-- Mizar BHSP_1:32: ||.x.|| - ||.y.|| ≤ ||.x - y.||. -/
theorem th32 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XXREAL_0.le (XCMPLX_0.sub (norm X x) (norm X y)) (norm X (ALGSTR_0.sub X.toAddLoopStr x y)) := by
  have heq : ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x y) y = x :=
    sub_add_cancel hX hx hy
  have htri := th30 hX (sub_mem hX y hx) hy
  rw [heq] at htri
  have h := XREAL_1.th7 (norm_isReal X x) (XREAL_0.add_isReal (norm_isReal X (ALGSTR_0.sub X.toAddLoopStr x y)) (norm_isReal X y))
              (XREAL_0.neg_isReal (norm_isReal X y)) (XREAL_0.neg_isReal (norm_isReal X y)) htri (le_refl_r (XREAL_0.neg_isReal (norm_isReal X y)))
  rw [← XCMPLX_1.th1 (rC (norm_isReal X (ALGSTR_0.sub X.toAddLoopStr x y))) (rC (norm_isReal X y)) (XCMPLX_0.neg_isComplex (rC (norm_isReal X y))),
      XCMPLX_0.def6 (rC (norm_isReal X y)), add_zero_r (norm_isReal X (ALGSTR_0.sub X.toAddLoopStr x y))] at h
  exact h

/-- Mizar BHSP_1:33: abs (||.x.|| - ||.y.||) ≤ ||.x - y.||. -/
theorem th33 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    XXREAL_0.le (COMPLEX1.cabs (XCMPLX_0.sub (norm X x) (norm X y)))
                (norm X (ALGSTR_0.sub X.toAddLoopStr x y)) := by
  have h1 := th32 hX hx hy
  have h2 := th32 hX hy hx
  have hsym : norm X (ALGSTR_0.sub X.toAddLoopStr y x) = norm X (ALGSTR_0.sub X.toAddLoopStr x y) := by
    have hneg : ALGSTR_0.sub X.toAddLoopStr y x = ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr x y) :=
      (RLVECT_1.th33 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 (mem_elem hx) (mem_elem hy)).symm
    rw [hneg, th31 hX (sub_mem hX y hx)]
  rw [hsym] at h2
  have h2' : XXREAL_0.le (XCMPLX_0.neg (norm X (ALGSTR_0.sub X.toAddLoopStr x y)))
                         (XCMPLX_0.sub (norm X x) (norm X y)) := by
    have hneg_le := (XREAL_1.th24 (XREAL_0.sub_isReal (norm_isReal X y) (norm_isReal X x))
                      (norm_isReal X (ALGSTR_0.sub X.toAddLoopStr x y))).mp h2
    rw [XCMPLX_1.th142 (rC (norm_isReal X y)) (rC (norm_isReal X x))] at hneg_le
    exact hneg_le
  exact (ABSVALUE.th5 (XREAL_0.sub_isReal (norm_isReal X x) (norm_isReal X y))
          (norm_isReal X (ALGSTR_0.sub X.toAddLoopStr x y))).mp ⟨h2', h1⟩

-- ============================================================================
-- Induced Distance (Def5, Th34 - Th43)
-- ============================================================================

/-- Mizar BHSP_1:def 5: induced distance dist(x, y) = ||.x - y.||. -/
noncomputable def dist (X : UNITSTR.{u}) (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  norm X (ALGSTR_0.sub X.toAddLoopStr x y)

theorem dist_symm {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    dist X x y = dist X y x := by
  unfold dist
  have hneg : ALGSTR_0.sub X.toAddLoopStr x y = ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr y x) :=
    (RLVECT_1.th33 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 (mem_elem hy) (mem_elem hx)).symm
  rw [hneg, th31 hX (sub_mem hX x hy)]

/-- Mizar BHSP_1:34: dist(x, x) = 0. -/
theorem th34 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    dist X x x = (∅ : TarskiSet.{u}) := by
  unfold dist
  have h0 : ALGSTR_0.sub X.toAddLoopStr x x = X.ZeroF :=
    RLVECT_1.th15 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 (mem_elem hx)
  rw [h0]
  exact (th26 hX (zero_mem hX)).mpr rfl

/-- Mizar BHSP_1:35: dist(x, z) ≤ dist(x, y) + dist(y, z). -/
theorem th35 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    XXREAL_0.le (dist X x z) (XCMPLX_0.add (dist X x y) (dist X y z)) := by
  unfold dist
  have heq : ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr y z) =
             ALGSTR_0.sub X.toAddLoopStr x z := by
    have h1 := sub_add_cancel hX hx hy
    have h2 := RLVECT_1.th28 hX.2.2.2.1 (mem_elem (sub_mem hX y hx)) (mem_elem hy) (mem_elem hz)
    rw [← h2, h1]
  rw [← heq]
  exact th30 hX (sub_mem hX _ hx) (sub_mem hX _ hy)

/-- Mizar BHSP_1:36: x ≠ y ↔ dist(x, y) ≠ 0. -/
theorem th36 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    x ≠ y ↔ dist X x y ≠ (∅ : TarskiSet.{u}) := by
  unfold dist
  constructor
  · intro hne h0
    exact hne (RLVECT_1.th21 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 (mem_elem hx) (mem_elem hy) ((th26 hX (sub_mem hX y hx)).mp h0))
  · intro hne heq
    rw [heq] at hne
    exact hne ((th26 hX (sub_mem hX y hy)).mpr (RLVECT_1.th15 hX.2.2.2.1 hX.2.2.2.2.1 hX.2.2.2.2.2.1 (mem_elem hy)))

/-- Mizar BHSP_1:37: 0 ≤ dist(x, y). -/
theorem th37 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    XXREAL_0.le (∅ : TarskiSet.{u}) (dist X x y) :=
  th28 hX (sub_mem hX y hx)

/-- Mizar BHSP_1:38: x ≠ y ↔ 0 < dist(x, y). -/
theorem th38 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    x ≠ y ↔ XXREAL_0.lt (∅ : TarskiSet.{u}) (dist X x y) := by
  constructor
  · intro hne
    exact ⟨th37 hX hx, fun h0 => (th36 hX hx hy).mp hne h0.symm⟩
  · intro hlt
    exact (th36 hX hx hy).mpr (fun h0 => hlt.2 h0.symm)

/-- Mizar BHSP_1:39: dist(x, y) = sqrt ((x - y) .|. (x - y)). -/
theorem th39 (X : UNITSTR.{u}) (x y : TarskiSet.{u}) :
    dist X x y = SQUARE_1.sqrt (inner X (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr x y)) :=
  rfl

/-- Mizar BHSP_1:40: dist(x + y, u + v) ≤ dist(x, u) + dist(y, v). -/
theorem th40 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y u v : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (hu : u ∈ X.carrier) (hv : v ∈ X.carrier) :
    XXREAL_0.le (dist X (ALGSTR_0.add X.toAddMagma x y) (ALGSTR_0.add X.toAddMagma u v))
                (XCMPLX_0.add (dist X x u) (dist X y v)) := by
  unfold dist
  have h2 := hX.2.2.1; have h3 := hX.2.2.2.1
  have h4 := hX.2.2.2.2.1; have h5 := hX.2.2.2.2.2.1
  have heq : ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.add X.toAddMagma x y) (ALGSTR_0.add X.toAddMagma u v) =
             ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x u) (ALGSTR_0.sub X.toAddLoopStr y v) := by
    have ha := sub_add_cancel hX hx hu
    have hb := sub_add_cancel hX hy hv
    have hsum : ALGSTR_0.add X.toAddMagma
                  (ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x u) (ALGSTR_0.sub X.toAddLoopStr y v))
                  (ALGSTR_0.add X.toAddMagma u v) =
                ALGSTR_0.add X.toAddMagma x y := by
      rw [h3 _ _ _ (mem_elem (sub_mem hX u hx)) (mem_elem (sub_mem hX v hy)) (mem_elem (add_mem hX hu hv)),
          ← h3 _ _ _ (mem_elem (sub_mem hX v hy)) (mem_elem hu) (mem_elem hv),
          h2 _ _ (mem_elem (sub_mem hX v hy)) (mem_elem hu),
          h3 _ _ _ (mem_elem hu) (mem_elem (sub_mem hX v hy)) (mem_elem hv),
          hb,
          ← h3 _ _ _ (mem_elem (sub_mem hX u hx)) (mem_elem hu) (mem_elem hy),
          ha]
    have hsub := RLVECT_1.th28 h3
                   (mem_elem (add_mem hX (sub_mem hX u hx) (sub_mem hX v hy)))
                   (mem_elem (add_mem hX hu hv)) (mem_elem (add_mem hX hu hv))
    rw [hsum, RLVECT_1.th15 h3 h4 h5 (mem_elem (add_mem hX hu hv)),
        h4 _ (mem_elem (add_mem hX (sub_mem hX u hx) (sub_mem hX v hy)))] at hsub
    exact hsub
  rw [heq]
  exact th30 hX (sub_mem hX _ hx) (sub_mem hX _ hy)

/-- Mizar BHSP_1:41: dist(x - y, u - v) ≤ dist(x, u) + dist(y, v). -/
theorem th41 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y u v : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (hu : u ∈ X.carrier) (hv : v ∈ X.carrier) :
    XXREAL_0.le (dist X (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr u v))
                (XCMPLX_0.add (dist X x u) (dist X y v)) := by
  have h := @th40 _ hX x (ALGSTR_0.neg X.toAddLoopStr y) u (ALGSTR_0.neg X.toAddLoopStr v) hx (neg_mem hX) hu (neg_mem hX)
  have hneg_dist : dist X (ALGSTR_0.neg X.toAddLoopStr y) (ALGSTR_0.neg X.toAddLoopStr v) = dist X y v := by
    unfold dist
    have h2 := hX.2.2.1; have h3 := hX.2.2.2.1
    have h4 := hX.2.2.2.2.1; have h5 := hX.2.2.2.2.2.1
    have heq : ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr y) (ALGSTR_0.neg X.toAddLoopStr v) =
               ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr y v) := by
      rw [RLVECT_1.th33 h3 h4 h5 (mem_elem hy) (mem_elem hv)]
      change ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr y)
               (ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr v)) =
             ALGSTR_0.add X.toAddMagma v (ALGSTR_0.neg X.toAddLoopStr y)
      rw [RLVECT_1.th17 h3 h4 h5 (mem_elem hv), h2 _ _ (mem_elem (neg_mem hX)) (mem_elem hv)]
    rw [heq, th31 hX (sub_mem hX v hy)]
  rw [hneg_dist] at h
  exact h

/-- Mizar BHSP_1:42: dist(x - z, y - z) = dist(x, y). -/
theorem th42 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    dist X (ALGSTR_0.sub X.toAddLoopStr x z) (ALGSTR_0.sub X.toAddLoopStr y z) = dist X x y := by
  unfold dist
  have h2 := hX.2.2.1; have h3 := hX.2.2.2.1
  have h4 := hX.2.2.2.2.1; have h5 := hX.2.2.2.2.2.1
  have heq : ALGSTR_0.sub X.toAddLoopStr (ALGSTR_0.sub X.toAddLoopStr x z) (ALGSTR_0.sub X.toAddLoopStr y z) =
             ALGSTR_0.sub X.toAddLoopStr x y := by
    have hsum : ALGSTR_0.add X.toAddMagma (ALGSTR_0.sub X.toAddLoopStr x y) (ALGSTR_0.sub X.toAddLoopStr y z) =
                ALGSTR_0.sub X.toAddLoopStr x z := by
      have ha := sub_add_cancel hX hx hy
      have hb := RLVECT_1.th28 h3 (mem_elem (sub_mem hX y hx)) (mem_elem hy) (mem_elem hz)
      rw [← hb, ha]
    have hsub := RLVECT_1.th28 h3 (mem_elem (sub_mem hX y hx)) (mem_elem (sub_mem hX z hy)) (mem_elem (sub_mem hX z hy))
    rw [hsum, RLVECT_1.th15 h3 h4 h5 (mem_elem (sub_mem hX z hy)),
        h4 _ (mem_elem (sub_mem hX y hx))] at hsub
    exact hsub
  rw [heq]

/-- Mizar BHSP_1:43: dist(x - z, y - z) ≤ dist(z, x) + dist(z, y). -/
theorem th43 {X : UNITSTR.{u}} (hX : isRealUnitarySpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    XXREAL_0.le (dist X (ALGSTR_0.sub X.toAddLoopStr x z) (ALGSTR_0.sub X.toAddLoopStr y z))
                (XCMPLX_0.add (dist X z x) (dist X z y)) := by
  rw [th42 hX hx hy hz, dist_symm hX hz hx]
  exact th35 hX hx hz hy

-- ============================================================================
-- Sequences in Real Linear Spaces (Def6, Th44 - Th63)
-- ============================================================================

/-- Mizar BHSP_1:def 6: shifted sequence seq + x where (seq + x).n = seq.n + x. -/
noncomputable def seqAddPt {X : ALGSTR_0.AddLoopStr.{u}} (_hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda NUMBERS.NAT (fun n => ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S n) x))

theorem seqAddPt_apply {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    (S x : TarskiSet.{u}) {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (seqAddPt hX S x) n = ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S n) x :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S n) x))).2.2 n hn

theorem seqAddPt_isSequenceOf {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hx : x ∈ X.carrier) :
    NORMSP_1.isSequenceOf (seqAddPt hX S x) X.toOneSorted := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda NUMBERS.NAT
    (fun n => ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S n) x))
  exact (NORMSP_1.th12 hX hspec.1).mpr ⟨hspec.2.1, fun n hn => by
    rw [hspec.2.2 n hn]
    exact elem_mem hX (ALGSTR_0.add_isElement X.toAddMagma
      (mem_elem (NORMSP_1.seq_apply_mem hX hS hn)) (mem_elem hx))⟩

theorem seqNeg_isSequenceOf {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    NORMSP_1.isSequenceOf (VFUNCT_1.fNeg X S) X.toOneSorted := by
  refine (NORMSP_1.th12 hX (VFUNCT_1.fNeg_isFunction X S)).mpr ⟨?_, ?_⟩
  · rw [VFUNCT_1.fNeg_dom, hS.2.1 hX]
  · intro n hn
    rw [VFUNCT_1.fNeg_apply X S ((hS.2.1 hX).symm ▸ hn)]
    exact elem_mem hX (ALGSTR_0.neg_isElement X (FUNCT_1.apply S n))

/-- Mizar BHSP_1:44: (-seq).n = -seq.n. -/
theorem th44 {X : ALGSTR_0.AddLoopStr.{u}} (hX : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S n : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) (hn : n ∈ NUMBERS.NAT) :
    FUNCT_1.apply (VFUNCT_1.fNeg X S) n = ALGSTR_0.neg X (FUNCT_1.apply S n) :=
  VFUNCT_1.fNeg_apply X S ((hS.2.1 hX).symm ▸ hn)

/-- Mizar BHSP_1 sequence addition commutativity. -/
theorem seqAdd_comm {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted) :
    NORMSP_1.seqAdd hX.1 S1 S2 = NORMSP_1.seqAdd hX.1 S2 S1 :=
  seq_eq_of_apply hX.1 (NORMSP_1.seqAdd_isSequenceOf hX.1 h1 h2) (NORMSP_1.seqAdd_isSequenceOf hX.1 h2 h1)
    fun n hn => by
      rw [NORMSP_1.seqAdd_apply hX.1 S1 S2 hn, NORMSP_1.seqAdd_apply hX.1 S2 S1 hn]
      exact hX.2.1 _ _ (mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn))
                       (mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn))

/-- Mizar BHSP_1:45: seq1 + (seq2 + seq3) = (seq1 + seq2) + seq3. -/
theorem th45 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 S3 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted)
    (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (h3 : NORMSP_1.isSequenceOf S3 X.toOneSorted) :
    NORMSP_1.seqAdd hX.1 S1 (NORMSP_1.seqAdd hX.1 S2 S3) =
      NORMSP_1.seqAdd hX.1 (NORMSP_1.seqAdd hX.1 S1 S2) S3 :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqAdd_isSequenceOf hX.1 h1 (NORMSP_1.seqAdd_isSequenceOf hX.1 h2 h3))
    (NORMSP_1.seqAdd_isSequenceOf hX.1 (NORMSP_1.seqAdd_isSequenceOf hX.1 h1 h2) h3)
    fun n hn => by
      rw [NORMSP_1.seqAdd_apply hX.1 _ _ hn, NORMSP_1.seqAdd_apply hX.1 _ _ hn,
          NORMSP_1.seqAdd_apply hX.1 _ _ hn, NORMSP_1.seqAdd_apply hX.1 _ _ hn]
      exact (hX.2.2.1 _ _ _ (mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn))
                            (mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn))
                            (mem_elem (NORMSP_1.seq_apply_mem hX.1 h3 hn))).symm

/-- Mizar BHSP_1:46: seq1 is constant ∧ seq2 is constant → seq1 + seq2 is constant. -/
theorem th46 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : FUNCT_1.isConstant S1) (hc2 : FUNCT_1.isConstant S2) :
    FUNCT_1.isConstant (NORMSP_1.seqAdd hX.1 S1 S2) := by
  have hS := NORMSP_1.seqAdd_isSequenceOf hX.1 h1 h2
  change ∀ n m, n ∈ RELAT_1.dom _ → m ∈ RELAT_1.dom _ → _
  intro n m hn hm
  rw [hS.2.1 hX.1] at hn hm
  rw [NORMSP_1.seqAdd_apply hX.1 S1 S2 hn, NORMSP_1.seqAdd_apply hX.1 S1 S2 hm,
      hc1 n m ((h1.2.1 hX.1).symm ▸ hn) ((h1.2.1 hX.1).symm ▸ hm),
      hc2 n m ((h2.2.1 hX.1).symm ▸ hn) ((h2.2.1 hX.1).symm ▸ hm)]

/-- Mizar BHSP_1:47: seq1 is constant ∧ seq2 is constant → seq1 - seq2 is constant. -/
theorem th47 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (hc1 : FUNCT_1.isConstant S1) (hc2 : FUNCT_1.isConstant S2) :
    FUNCT_1.isConstant (NORMSP_1.seqSub hX.1 S1 S2) := by
  have hS := NORMSP_1.seqSub_isSequenceOf hX.1 h1 h2
  change ∀ n m, n ∈ RELAT_1.dom _ → m ∈ RELAT_1.dom _ → _
  intro n m hn hm
  rw [hS.2.1 hX.1] at hn hm
  rw [NORMSP_1.seqSub_apply hX.1 S1 S2 hn, NORMSP_1.seqSub_apply hX.1 S1 S2 hm,
      hc1 n m ((h1.2.1 hX.1).symm ▸ hn) ((h1.2.1 hX.1).symm ▸ hm),
      hc2 n m ((h2.2.1 hX.1).symm ▸ hn) ((h2.2.1 hX.1).symm ▸ hm)]

/-- Mizar BHSP_1:48: seq1 is constant → a * seq1 is constant. -/
theorem th48 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {a S1 : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (hc1 : FUNCT_1.isConstant S1) :
    FUNCT_1.isConstant (NORMSP_1.seqSmul hX.1 a S1) := by
  have hS := NORMSP_1.seqSmul_isSequenceOf hX.1 ha h1
  change ∀ n m, n ∈ RELAT_1.dom _ → m ∈ RELAT_1.dom _ → _
  intro n m hn hm
  rw [hS.2.1 hX.1] at hn hm
  rw [NORMSP_1.seqSmul_apply hX.1 a S1 hn, NORMSP_1.seqSmul_apply hX.1 a S1 hm,
      hc1 n m ((h1.2.1 hX.1).symm ▸ hn) ((h1.2.1 hX.1).symm ▸ hm)]

/-- Mizar BHSP_1:49: seq1 - seq2 = seq1 + -seq2. -/
theorem th49 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted) :
    NORMSP_1.seqSub hX.1 S1 S2 = NORMSP_1.seqAdd hX.1 S1 (VFUNCT_1.fNeg X.toAddLoopStr S2) :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSub_isSequenceOf hX.1 h1 h2)
    (NORMSP_1.seqAdd_isSequenceOf hX.1 h1 (seqNeg_isSequenceOf hX.1 h2))
    fun n hn => by
      rw [NORMSP_1.seqSub_apply hX.1 S1 S2 hn, NORMSP_1.seqAdd_apply hX.1 _ _ hn,
          th44 hX.1 h2 hn]
      rfl

/-- Mizar BHSP_1:50: seq = seq + 0.X. -/
theorem th50 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    S = seqAddPt hX.1 S X.ZeroF :=
  seq_eq_of_apply hX.1 hS (seqAddPt_isSequenceOf hX.1 hS (elem_mem hX.1 X.zeroF_elem))
    fun n hn => by
      rw [seqAddPt_apply hX.1 S X.ZeroF hn]
      exact (hX.2.2.2.1 _ (mem_elem (NORMSP_1.seq_apply_mem hX.1 hS hn))).symm

/-- Mizar BHSP_1:51: a * (seq1 + seq2) = a * seq1 + a * seq2. -/
theorem th51 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {a S1 S2 : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted) :
    NORMSP_1.seqSmul hX.1 a (NORMSP_1.seqAdd hX.1 S1 S2) =
      NORMSP_1.seqAdd hX.1 (NORMSP_1.seqSmul hX.1 a S1) (NORMSP_1.seqSmul hX.1 a S2) :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSmul_isSequenceOf hX.1 ha (NORMSP_1.seqAdd_isSequenceOf hX.1 h1 h2))
    (NORMSP_1.seqAdd_isSequenceOf hX.1 (NORMSP_1.seqSmul_isSequenceOf hX.1 ha h1)
                                       (NORMSP_1.seqSmul_isSequenceOf hX.1 ha h2))
    fun n hn => by
      rw [NORMSP_1.seqSmul_apply hX.1 _ _ hn, NORMSP_1.seqAdd_apply hX.1 _ _ hn,
          NORMSP_1.seqAdd_apply hX.1 _ _ hn, NORMSP_1.seqSmul_apply hX.1 _ _ hn,
          NORMSP_1.seqSmul_apply hX.1 _ _ hn]
      exact hX.2.2.2.2.2.1 a _ _ ha (mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn))
                                    (mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn))

/-- Mizar BHSP_1:52: (a + b) * seq = a * seq + b * seq. -/
theorem th52 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {a b S : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    NORMSP_1.seqSmul hX.1 (XCMPLX_0.add a b) S =
      NORMSP_1.seqAdd hX.1 (NORMSP_1.seqSmul hX.1 a S) (NORMSP_1.seqSmul hX.1 b S) :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSmul_isSequenceOf hX.1 (XREAL_0.add_isReal ha hb) hS)
    (NORMSP_1.seqAdd_isSequenceOf hX.1 (NORMSP_1.seqSmul_isSequenceOf hX.1 ha hS)
                                       (NORMSP_1.seqSmul_isSequenceOf hX.1 hb hS))
    fun n hn => by
      rw [NORMSP_1.seqSmul_apply hX.1 _ _ hn, NORMSP_1.seqAdd_apply hX.1 _ _ hn,
          NORMSP_1.seqSmul_apply hX.1 _ _ hn, NORMSP_1.seqSmul_apply hX.1 _ _ hn]
      exact hX.2.2.2.2.2.2.1 a b _ ha hb (mem_elem (NORMSP_1.seq_apply_mem hX.1 hS hn))

/-- Mizar BHSP_1:53: (a * b) * seq = a * (b * seq). -/
theorem th53 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {a b S : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    NORMSP_1.seqSmul hX.1 (XCMPLX_0.mul a b) S =
      NORMSP_1.seqSmul hX.1 a (NORMSP_1.seqSmul hX.1 b S) :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSmul_isSequenceOf hX.1 (XREAL_0.mul_isReal ha hb) hS)
    (NORMSP_1.seqSmul_isSequenceOf hX.1 ha (NORMSP_1.seqSmul_isSequenceOf hX.1 hb hS))
    fun n hn => by
      rw [NORMSP_1.seqSmul_apply hX.1 _ _ hn, NORMSP_1.seqSmul_apply hX.1 _ _ hn,
          NORMSP_1.seqSmul_apply hX.1 _ _ hn]
      exact hX.2.2.2.2.2.2.2.1 a b _ ha hb (mem_elem (NORMSP_1.seq_apply_mem hX.1 hS hn))

/-- Mizar BHSP_1:54: 1 * seq = seq. -/
theorem th54 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    NORMSP_1.seqSmul hX.1 FUNCT_3.one S = S :=
  seq_eq_of_apply hX.1 (NORMSP_1.seqSmul_isSequenceOf hX.1 one_isReal hS) hS
    fun n hn => by
      rw [NORMSP_1.seqSmul_apply hX.1 _ _ hn]
      exact hX.2.2.2.2.2.2.2.2 _ (mem_elem (NORMSP_1.seq_apply_mem hX.1 hS hn))

/-- Mizar BHSP_1:55: (-1) * seq = -seq. -/
theorem th55 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    NORMSP_1.seqSmul hX.1 (XCMPLX_0.neg FUNCT_3.one) S = VFUNCT_1.fNeg X.toAddLoopStr S :=
  seq_eq_of_apply hX.1 (NORMSP_1.seqSmul_isSequenceOf hX.1 neg_one_isReal hS)
    (seqNeg_isSequenceOf hX.1 hS)
    fun n hn => by
      rw [NORMSP_1.seqSmul_apply hX.1 _ _ hn, th44 hX.1 hS hn]
      exact (RLVECT_1.th16 hX (mem_elem (NORMSP_1.seq_apply_mem hX.1 hS hn))).symm

/-- Mizar BHSP_1:56: seq - x = seq + -x. -/
theorem th56 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S x : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    NORMSP_1.seqSubPt hX.1 S x = seqAddPt hX.1 S (ALGSTR_0.neg X.toAddLoopStr x) :=
  seq_eq_of_apply hX.1 (NORMSP_1.seqSubPt_isSequenceOf hX.1 hS)
    (seqAddPt_isSequenceOf hX.1 hS (elem_mem hX.1 (ALGSTR_0.neg_isElement X.toAddLoopStr x)))
    fun n hn => by
      rw [NORMSP_1.seqSubPt_apply hX.1 S x hn, seqAddPt_apply hX.1 S _ hn]
      rfl

/-- Mizar BHSP_1:57: seq1 - seq2 = -(seq2 - seq1). -/
theorem th57 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted) :
    NORMSP_1.seqSub hX.1 S1 S2 = VFUNCT_1.fNeg X.toAddLoopStr (NORMSP_1.seqSub hX.1 S2 S1) :=
  seq_eq_of_apply hX.1 (NORMSP_1.seqSub_isSequenceOf hX.1 h1 h2)
    (seqNeg_isSequenceOf hX.1 (NORMSP_1.seqSub_isSequenceOf hX.1 h2 h1))
    fun n hn => by
      rw [NORMSP_1.seqSub_apply hX.1 S1 S2 hn,
          th44 hX.1 (NORMSP_1.seqSub_isSequenceOf hX.1 h2 h1) hn,
          NORMSP_1.seqSub_apply hX.1 S2 S1 hn]
      exact (RLVECT_1.th33 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn))
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn))).symm

/-- Mizar BHSP_1:58: seq = seq - 0.X. -/
theorem th58 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    S = NORMSP_1.seqSubPt hX.1 S X.ZeroF :=
  seq_eq_of_apply hX.1 hS (NORMSP_1.seqSubPt_isSequenceOf hX.1 hS)
    fun n hn => by
      rw [NORMSP_1.seqSubPt_apply hX.1 S X.ZeroF hn]
      exact (RLVECT_1.th13 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 hS hn))).symm

/-- Mizar BHSP_1:59: seq = -(-seq). -/
theorem th59 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S : TarskiSet.{u}} (hS : NORMSP_1.isSequenceOf S X.toOneSorted) :
    S = VFUNCT_1.fNeg X.toAddLoopStr (VFUNCT_1.fNeg X.toAddLoopStr S) :=
  seq_eq_of_apply hX.1 hS (seqNeg_isSequenceOf hX.1 (seqNeg_isSequenceOf hX.1 hS))
    fun n hn => by
      rw [th44 hX.1 (seqNeg_isSequenceOf hX.1 hS) hn, th44 hX.1 hS hn]
      exact (RLVECT_1.th17 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 hS hn))).symm

/-- Mizar BHSP_1:60: seq1 - (seq2 + seq3) = (seq1 - seq2) - seq3. -/
theorem th60 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 S3 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted)
    (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (h3 : NORMSP_1.isSequenceOf S3 X.toOneSorted) :
    NORMSP_1.seqSub hX.1 S1 (NORMSP_1.seqAdd hX.1 S2 S3) =
      NORMSP_1.seqSub hX.1 (NORMSP_1.seqSub hX.1 S1 S2) S3 :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSub_isSequenceOf hX.1 h1 (NORMSP_1.seqAdd_isSequenceOf hX.1 h2 h3))
    (NORMSP_1.seqSub_isSequenceOf hX.1 (NORMSP_1.seqSub_isSequenceOf hX.1 h1 h2) h3)
    fun n hn => by
      rw [NORMSP_1.seqSub_apply hX.1 _ _ hn, NORMSP_1.seqAdd_apply hX.1 _ _ hn,
          NORMSP_1.seqSub_apply hX.1 _ _ hn, NORMSP_1.seqSub_apply hX.1 _ _ hn]
      have ha := mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn)
      have hb := mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn)
      have hc := mem_elem (NORMSP_1.seq_apply_mem hX.1 h3 hn)
      change ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S1 n)
               (ALGSTR_0.neg X.toAddLoopStr (ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S2 n) (FUNCT_1.apply S3 n))) =
             ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma (FUNCT_1.apply S1 n) (ALGSTR_0.neg X.toAddLoopStr (FUNCT_1.apply S2 n)))
               (ALGSTR_0.neg X.toAddLoopStr (FUNCT_1.apply S3 n))
      rw [RLVECT_1.th31 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1 hb hc,
          hX.2.2.1 _ _ _ ha (ALGSTR_0.neg_isElement X.toAddLoopStr _) (ALGSTR_0.neg_isElement X.toAddLoopStr _)]
      rfl

/-- Mizar BHSP_1:61: (seq1 + seq2) - seq3 = seq1 + (seq2 - seq3). -/
theorem th61 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 S3 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted)
    (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (h3 : NORMSP_1.isSequenceOf S3 X.toOneSorted) :
    NORMSP_1.seqSub hX.1 (NORMSP_1.seqAdd hX.1 S1 S2) S3 =
      NORMSP_1.seqAdd hX.1 S1 (NORMSP_1.seqSub hX.1 S2 S3) :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSub_isSequenceOf hX.1 (NORMSP_1.seqAdd_isSequenceOf hX.1 h1 h2) h3)
    (NORMSP_1.seqAdd_isSequenceOf hX.1 h1 (NORMSP_1.seqSub_isSequenceOf hX.1 h2 h3))
    fun n hn => by
      rw [NORMSP_1.seqSub_apply hX.1 _ _ hn, NORMSP_1.seqAdd_apply hX.1 _ _ hn,
          NORMSP_1.seqAdd_apply hX.1 _ _ hn, NORMSP_1.seqSub_apply hX.1 _ _ hn]
      exact RLVECT_1.th28 hX.2.2.1
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn))
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn))
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h3 hn))

/-- Mizar BHSP_1:62: seq1 - (seq2 - seq3) = (seq1 - seq2) + seq3. -/
theorem th62 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {S1 S2 S3 : TarskiSet.{u}}
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted)
    (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted)
    (h3 : NORMSP_1.isSequenceOf S3 X.toOneSorted) :
    NORMSP_1.seqSub hX.1 S1 (NORMSP_1.seqSub hX.1 S2 S3) =
      NORMSP_1.seqAdd hX.1 (NORMSP_1.seqSub hX.1 S1 S2) S3 :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSub_isSequenceOf hX.1 h1 (NORMSP_1.seqSub_isSequenceOf hX.1 h2 h3))
    (NORMSP_1.seqAdd_isSequenceOf hX.1 (NORMSP_1.seqSub_isSequenceOf hX.1 h1 h2) h3)
    fun n hn => by
      rw [NORMSP_1.seqSub_apply hX.1 _ _ hn, NORMSP_1.seqSub_apply hX.1 _ _ hn,
          NORMSP_1.seqAdd_apply hX.1 _ _ hn, NORMSP_1.seqSub_apply hX.1 _ _ hn]
      exact RLVECT_1.th29 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2.1
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn))
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn))
              (mem_elem (NORMSP_1.seq_apply_mem hX.1 h3 hn))

/-- Mizar BHSP_1:63: a * (seq1 - seq2) = a * seq1 - a * seq2. -/
theorem th63 {X : RLVECT_1.RLSStruct.{u}} (hX : RLVECT_1.isRealLinearSpace X)
    {a S1 S2 : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (h1 : NORMSP_1.isSequenceOf S1 X.toOneSorted) (h2 : NORMSP_1.isSequenceOf S2 X.toOneSorted) :
    NORMSP_1.seqSmul hX.1 a (NORMSP_1.seqSub hX.1 S1 S2) =
      NORMSP_1.seqSub hX.1 (NORMSP_1.seqSmul hX.1 a S1) (NORMSP_1.seqSmul hX.1 a S2) :=
  seq_eq_of_apply hX.1
    (NORMSP_1.seqSmul_isSequenceOf hX.1 ha (NORMSP_1.seqSub_isSequenceOf hX.1 h1 h2))
    (NORMSP_1.seqSub_isSequenceOf hX.1 (NORMSP_1.seqSmul_isSequenceOf hX.1 ha h1)
                                       (NORMSP_1.seqSmul_isSequenceOf hX.1 ha h2))
    fun n hn => by
      rw [NORMSP_1.seqSmul_apply hX.1 _ _ hn, NORMSP_1.seqSub_apply hX.1 _ _ hn,
          NORMSP_1.seqSub_apply hX.1 _ _ hn, NORMSP_1.seqSmul_apply hX.1 _ _ hn,
          NORMSP_1.seqSmul_apply hX.1 _ _ hn]
      exact RLVECT_1.th34 hX ha (mem_elem (NORMSP_1.seq_apply_mem hX.1 h1 hn))
                                (mem_elem (NORMSP_1.seq_apply_mem hX.1 h2 hn))

end BHSP_1

end
