module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL3
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.RFUNCT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.NORMSP_0
public import MizarCCL.NORMSP_1

@[expose] public section

namespace VFUNCT_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
    rw [CARD_1.th49]; exact ORDINAL3.th15
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNatural

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem cabs_isReal (x : TarskiSet.{u}) : XREAL_0.isReal (COMPLEX1.cabs x) :=
  COMPLEX1.cabs_isReal x

private theorem dom_sub_of_pf {f C Y : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f C Y) : RELAT_1.dom f ⊆ C := by
  intro a ha
  rcases (RELAT_1.dom_iff f a).mp ha with ⟨b, hab⟩
  rcases (ZFMISC_1.def2 C Y _).mp (hf.2 _ hab) with ⟨a', b', ha', _, hpair⟩
  exact (XTUPLE_0.th1 hpair).1 ▸ ha'

private theorem rng_sub_of_pf {f C Y : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f C Y) : RELAT_1.rng f ⊆ Y := by
  intro b hb
  rcases (RELAT_1.rng_iff f b).mp hb with ⟨a, hab⟩
  rcases (ZFMISC_1.def2 C Y _).mp (hf.2 _ hab) with ⟨a', b', _, hb', hpair⟩
  exact (XTUPLE_0.th1 hpair).2 ▸ hb'

private theorem pf_apply_mem {f C Y c : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f C Y) (hc : c ∈ RELAT_1.dom f) :
    FUNCT_1.apply f c ∈ Y :=
  rng_sub_of_pf hf _ (FUNCT_1.th3 hf.1.2 hc)

private theorem mkFun_isPartFunc {C Y D : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hD : D ⊆ C) (hF : ∀ c, c ∈ D → F c ∈ Y) :
    PARTFUN1.isPartFunc (VALUED_1.mkFun D F) C Y := by
  refine ⟨VALUED_1.mkFun_isFunction D F, RELSET_1.th4 (VALUED_1.mkFun_isFunction D F).1 ?_ ?_⟩
  · rw [VALUED_1.mkFun_dom]; exact hD
  · intro y hy
    rcases (FUNCT_1.def3 (VALUED_1.mkFun_isFunction D F).2).mp hy with ⟨c, hc, rfl⟩
    rw [VALUED_1.mkFun_dom] at hc
    rw [VALUED_1.mkFun_apply hc]
    exact hF c hc

private theorem invimage_sing_iff {f y x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f (TARSKI.singleton y) ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x = y := by
  rw [FUNCT_1.def7 hf.2]
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨hx, (TARSKI.def1 y _).mp hy⟩
  · rintro ⟨hx, rfl⟩; exact ⟨hx, (TARSKI.def1 _ _).mpr rfl⟩

private theorem restrict_dom {f X : TarskiSet.{u}} :
    RELAT_1.dom (RELAT_1.restrict f X) = RELAT_1.dom f ∩ X :=
  RELAT_1.th61

private theorem restrict_apply {f X c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hc : c ∈ RELAT_1.dom f ∩ X) :
    FUNCT_1.apply (RELAT_1.restrict f X) c = FUNCT_1.apply f c :=
  FUNCT_1.th49 hf.2 ((XBOOLE_0.def4 _ _ c).mp hc).2

private theorem restrict_isFunction {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunction (RELAT_1.restrict f X) :=
  FUNCT_1.restrict_isFunction hf

private theorem add_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.add_isElement V.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem neg_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x : TarskiSet.{u}} (_hx : x ∈ V.carrier) :
    ALGSTR_0.neg V.toAddLoopStr x ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.neg_isElement V.toAddLoopStr x)

private theorem sub_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.sub V.toAddLoopStr x y ∈ V.carrier :=
  add_mem hV hx (neg_mem hV hy)

private theorem smul_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ V.carrier) :
    RLVECT_1.smul V a x ∈ V.carrier :=
  elem_mem hV.1 (RLVECT_1.smul_isElement V ha (mem_elem hx))

private theorem norm_r {V : NORMSP_1.NORMSTR.{u}} {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    XREAL_0.isReal (NORMSP_0.norm V.toNStr x) :=
  NORMSP_0.norm_isReal (X := V.toNStr) hx

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) h1 h2

private theorem mul_one_l {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    (FUNCT_3.one : TarskiSet.{u}) *ᶜ x = x := by
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex hx),
      XCMPLX_0.mul_real hx one_isReal, ARYTM_0.th19 hx one_isReal rfl]

private theorem add_zero_r {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x +ᶜ (∅ : TarskiSet.{u}) = x := by
  rw [XCMPLX_0.add_real hx zero_isReal, ARYTM_0.th11 hx zero_isReal rfl]

private theorem mul_zero_l {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    (∅ : TarskiSet.{u}) *ᶜ x = (∅ : TarskiSet.{u}) := by
  have h1 := XCMPLX_1.th8 (XREAL_0.real_isComplex hx) (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex zero_isReal)
  rw [add_zero_r zero_isReal] at h1
  have h2 : (x *ᶜ (∅ : TarskiSet.{u})) +ᶜ (x *ᶜ (∅ : TarskiSet.{u})) =
      (∅ : TarskiSet.{u}) +ᶜ (x *ᶜ (∅ : TarskiSet.{u})) := by
    rw [← h1, XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex (XREAL_0.mul_isReal hx zero_isReal)),
        add_zero_r (XREAL_0.mul_isReal hx zero_isReal)]
  have h3 := XCMPLX_1.th2 (XREAL_0.real_isComplex (XREAL_0.mul_isReal hx zero_isReal))
    (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex (XREAL_0.mul_isReal hx zero_isReal)) h2
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex hx)]
  exact h3

-- ============================================================================
-- Section 1: Pointwise Operations on Vector Partial Functions (Def1 - Def5)
-- ============================================================================

/-- Mizar `VFUNCT_1:def 1`: pointwise sum `f1 + f2` of partial functions into an `AddLoopStr`. -/
noncomputable def fAdd (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f1 ∩ RELAT_1.dom f2)
    (fun c => ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c))

theorem fAdd_isFunction (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) :
    FUNCT_1.isFunction (fAdd V f1 f2) := VALUED_1.mkFun_isFunction _ _

theorem fAdd_dom (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (fAdd V f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := VALUED_1.mkFun_dom _ _

theorem fAdd_apply (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) {c : TarskiSet.{u}}
    (hc : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2) :
    FUNCT_1.apply (fAdd V f1 f2) c = ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c) :=
  VALUED_1.mkFun_apply hc

theorem fAdd_isPartFunc {V : ALGSTR_0.AddLoopStr.{u}} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    PARTFUN1.isPartFunc (fAdd V f1 f2) C V.carrier :=
  mkFun_isPartFunc (fun c hc => dom_sub_of_pf hf1 c ((XBOOLE_0.def4 _ _ c).mp hc).1)
    (fun c hc => by
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
      exact elem_mem hVne (ALGSTR_0.add_isElement V.toAddMagma
        (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2))))

/-- Mizar `VFUNCT_1:def 2`: pointwise difference `f1 - f2`. -/
noncomputable def fSub (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f1 ∩ RELAT_1.dom f2)
    (fun c => ALGSTR_0.sub V (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c))

theorem fSub_isFunction (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) :
    FUNCT_1.isFunction (fSub V f1 f2) := VALUED_1.mkFun_isFunction _ _

theorem fSub_dom (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (fSub V f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := VALUED_1.mkFun_dom _ _

theorem fSub_apply (V : ALGSTR_0.AddLoopStr.{u}) (f1 f2 : TarskiSet.{u}) {c : TarskiSet.{u}}
    (hc : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2) :
    FUNCT_1.apply (fSub V f1 f2) c = ALGSTR_0.sub V (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c) :=
  VALUED_1.mkFun_apply hc

theorem fSub_isPartFunc {V : ALGSTR_0.AddLoopStr.{u}} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (_hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    PARTFUN1.isPartFunc (fSub V f1 f2) C V.carrier :=
  mkFun_isPartFunc (fun c hc => dom_sub_of_pf hf1 c ((XBOOLE_0.def4 _ _ c).mp hc).1)
    (fun c hc => by
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, _⟩
      exact elem_mem hVne (ALGSTR_0.add_isElement V.toAddMagma
        (mem_elem (pf_apply_mem hf1 h1)) (ALGSTR_0.neg_isElement V (FUNCT_1.apply f2 c))))

/-- Registration: `f1 + f2` is total when `f1` and `f2` are total on `C`. -/
theorem fAdd_isTotal {V : ALGSTR_0.AddLoopStr.{u}} {C f1 f2 : TarskiSet.{u}}
    (ht1 : PARTFUN1.isTotal f1 C) (ht2 : PARTFUN1.isTotal f2 C) :
    PARTFUN1.isTotal (fAdd V f1 f2) C := by
  unfold PARTFUN1.isTotal at ht1 ht2 ⊢
  rw [fAdd_dom, ht1, ht2]
  exact TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4]; exact ⟨And.left, fun h => ⟨h, h⟩⟩)

/-- Mizar `VFUNCT_1:def 3`: pointwise scalar-function product `f1 (#) f2`. -/
noncomputable def fMul (V : RLVECT_1.RLSStruct.{u}) (f1 f2 : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f1 ∩ RELAT_1.dom f2)
    (fun c => RLVECT_1.smul V (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c))

theorem fMul_isFunction (V : RLVECT_1.RLSStruct.{u}) (f1 f2 : TarskiSet.{u}) :
    FUNCT_1.isFunction (fMul V f1 f2) := VALUED_1.mkFun_isFunction _ _

theorem fMul_dom (V : RLVECT_1.RLSStruct.{u}) (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (fMul V f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := VALUED_1.mkFun_dom _ _

theorem fMul_apply (V : RLVECT_1.RLSStruct.{u}) (f1 f2 : TarskiSet.{u}) {c : TarskiSet.{u}}
    (hc : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2) :
    FUNCT_1.apply (fMul V f1 f2) c = RLVECT_1.smul V (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c) :=
  VALUED_1.mkFun_apply hc

theorem fMul_isPartFunc {V : RLVECT_1.RLSStruct.{u}} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    PARTFUN1.isPartFunc (fMul V f1 f2) C V.carrier :=
  mkFun_isPartFunc (fun c hc => dom_sub_of_pf hf1 c ((XBOOLE_0.def4 _ _ c).mp hc).1)
    (fun c hc => by
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
      exact elem_mem hVne (RLVECT_1.smul_isElement V (pf_apply_mem hf1 h1)
        (mem_elem (pf_apply_mem hf2 h2))))

/-- Registration: `f1 (#) f2` is total when `f1` and `f2` are total on `C`. -/
theorem fMul_isTotal {V : RLVECT_1.RLSStruct.{u}} {C f1 f2 : TarskiSet.{u}}
    (ht1 : PARTFUN1.isTotal f1 C) (ht2 : PARTFUN1.isTotal f2 C) :
    PARTFUN1.isTotal (fMul V f1 f2) C := by
  unfold PARTFUN1.isTotal at ht1 ht2 ⊢
  rw [fMul_dom, ht1, ht2]
  exact TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4]; exact ⟨And.left, fun h => ⟨h, h⟩⟩)

/-- Mizar `VFUNCT_1:def 4`: pointwise scalar multiple `r (#) f`. -/
noncomputable def fSmul (V : RLVECT_1.RLSStruct.{u}) (r f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun c => RLVECT_1.smul V r (FUNCT_1.apply f c))

theorem fSmul_isFunction (V : RLVECT_1.RLSStruct.{u}) (r f : TarskiSet.{u}) :
    FUNCT_1.isFunction (fSmul V r f) := VALUED_1.mkFun_isFunction _ _

theorem fSmul_dom (V : RLVECT_1.RLSStruct.{u}) (r f : TarskiSet.{u}) :
    RELAT_1.dom (fSmul V r f) = RELAT_1.dom f := VALUED_1.mkFun_dom _ _

theorem fSmul_apply (V : RLVECT_1.RLSStruct.{u}) (r f : TarskiSet.{u}) {c : TarskiSet.{u}}
    (hc : c ∈ RELAT_1.dom f) :
    FUNCT_1.apply (fSmul V r f) c = RLVECT_1.smul V r (FUNCT_1.apply f c) :=
  VALUED_1.mkFun_apply hc

theorem fSmul_isPartFunc {V : RLVECT_1.RLSStruct.{u}} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {C r f : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hf : PARTFUN1.isPartFunc f C V.carrier) :
    PARTFUN1.isPartFunc (fSmul V r f) C V.carrier :=
  mkFun_isPartFunc (dom_sub_of_pf hf)
    (fun _ hc => elem_mem hVne (RLVECT_1.smul_isElement V hr (mem_elem (pf_apply_mem hf hc))))

/-- Registration: `r (#) f` is total when `f` is total on `C`. -/
theorem fSmul_isTotal {V : RLVECT_1.RLSStruct.{u}} {C r f : TarskiSet.{u}}
    (ht : PARTFUN1.isTotal f C) : PARTFUN1.isTotal (fSmul V r f) C :=
  (fSmul_dom V r f).trans ht

/-- Mizar `VFUNCT_1:def 5`: pointwise negation `-f`. -/
noncomputable def fNeg (V : ALGSTR_0.AddLoopStr.{u}) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun c => ALGSTR_0.neg V (FUNCT_1.apply f c))

theorem fNeg_isFunction (V : ALGSTR_0.AddLoopStr.{u}) (f : TarskiSet.{u}) :
    FUNCT_1.isFunction (fNeg V f) := VALUED_1.mkFun_isFunction _ _

theorem fNeg_dom (V : ALGSTR_0.AddLoopStr.{u}) (f : TarskiSet.{u}) :
    RELAT_1.dom (fNeg V f) = RELAT_1.dom f := VALUED_1.mkFun_dom _ _

theorem fNeg_apply (V : ALGSTR_0.AddLoopStr.{u}) (f : TarskiSet.{u}) {c : TarskiSet.{u}}
    (hc : c ∈ RELAT_1.dom f) :
    FUNCT_1.apply (fNeg V f) c = ALGSTR_0.neg V (FUNCT_1.apply f c) :=
  VALUED_1.mkFun_apply hc

theorem fNeg_isPartFunc {V : ALGSTR_0.AddLoopStr.{u}} (hVne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {C f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier) :
    PARTFUN1.isPartFunc (fNeg V f) C V.carrier :=
  mkFun_isPartFunc (dom_sub_of_pf hf)
    (fun c _ => elem_mem hVne (ALGSTR_0.neg_isElement V (FUNCT_1.apply f c)))

/-- Registration: `-f` is total when `f` is total on `C`. -/
theorem fNeg_isTotal {V : ALGSTR_0.AddLoopStr.{u}} {C f : TarskiSet.{u}}
    (ht : PARTFUN1.isTotal f C) : PARTFUN1.isTotal (fNeg V f) C :=
  (fNeg_dom V f).trans ht

-- ============================================================================
-- Section 2: Zero Sets and Algebraic Identities (Th1 - Th26)
-- ============================================================================

/-- Mizar `VFUNCT_1:1`: `dom(f1(#)f2) \ (f1(#)f2)"{0.V} = (dom f1 \ f1"{0}) /\ (dom f2 \ f2"{0.V})`. -/
theorem th1 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    (RELAT_1.dom (fMul V f1 f2) \
        RELAT_1.invimage (fMul V f1 f2) (TARSKI.singleton (STRUCT_0.zero V.toZeroStr))) =
      (RELAT_1.dom f1 \ RELAT_1.invimage f1 (TARSKI.singleton (∅ : TarskiSet.{u}))) ∩
      (RELAT_1.dom f2 \ RELAT_1.invimage f2 (TARSKI.singleton (STRUCT_0.zero V.toZeroStr))) := by
  apply TARSKI.extensionality; intro c
  rw [XBOOLE_0.def5, XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5,
      invimage_sing_iff (fMul_isFunction V f1 f2),
      invimage_sing_iff hf1.1, invimage_sing_iff hf2.1, fMul_dom, XBOOLE_0.def4]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, hne⟩
    have hc12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨hc1, hc2⟩
    have hsm : RLVECT_1.smul V (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c) ≠ STRUCT_0.zero V.toZeroStr := by
      intro h0; exact hne ⟨⟨hc1, hc2⟩, (fMul_apply V f1 f2 hc12).trans h0⟩
    refine ⟨⟨hc1, fun ⟨_, h10⟩ => hsm ?_⟩, ⟨hc2, fun ⟨_, h20⟩ => hsm ?_⟩⟩
    · exact RLVECT_1.th10 hV (pf_apply_mem hf1 hc1) (mem_elem (pf_apply_mem hf2 hc2)) (Or.inl h10)
    · exact RLVECT_1.th10 hV (pf_apply_mem hf1 hc1) (mem_elem (pf_apply_mem hf2 hc2)) (Or.inr h20)
  · rintro ⟨⟨hc1, hne1⟩, ⟨hc2, hne2⟩⟩
    have hc12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨hc1, hc2⟩
    refine ⟨⟨hc1, hc2⟩, fun ⟨_, h0⟩ => ?_⟩
    rw [fMul_apply V f1 f2 hc12] at h0
    rcases RLVECT_1.th11 hV (pf_apply_mem hf1 hc1) (mem_elem (pf_apply_mem hf2 hc2)) h0 with h10 | h20
    · exact hne1 ⟨hc1, h10⟩
    · exact hne2 ⟨hc2, h20⟩

/-- Mizar `VFUNCT_1:2`: `(||.f.||)"{0} = f"{0.V} ∧ (-f)"{0.V} = f"{0.V}`. -/
theorem th2 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier) :
    RELAT_1.invimage (NORMSP_0.normFun V.toNStr f) (TARSKI.singleton (∅ : TarskiSet.{u})) =
      RELAT_1.invimage f (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) ∧
    RELAT_1.invimage (fNeg V.toAddLoopStr f) (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) =
      RELAT_1.invimage f (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) := by
  constructor
  · apply TARSKI.extensionality; intro c
    rw [invimage_sing_iff (NORMSP_0.normFun_isFunction V.toNStr f), invimage_sing_iff hf.1,
        NORMSP_0.normFun_dom]
    constructor
    · rintro ⟨hc, h0⟩
      rw [NORMSP_0.normFun_apply V.toNStr f hc] at h0
      exact ⟨hc, hV.2.2.1 _ (pf_apply_mem hf hc) h0⟩
    · rintro ⟨hc, h0⟩
      exact ⟨hc, by rw [NORMSP_0.normFun_apply V.toNStr f hc, h0, NORMSP_1.th1 hV]⟩
  · apply TARSKI.extensionality; intro c
    rw [invimage_sing_iff (fNeg_isFunction V.toAddLoopStr f), invimage_sing_iff hf.1, fNeg_dom]
    constructor
    · rintro ⟨hc, h0⟩
      rw [fNeg_apply V.toAddLoopStr f hc] at h0
      have h1 := congrArg (ALGSTR_0.neg V.toAddLoopStr) h0
      rw [RLVECT_1.th17 hV.1.2.2.1 hV.1.2.2.2.1 hV.1.2.2.2.2.1 (mem_elem (pf_apply_mem hf hc)),
          RLVECT_1.th12 hV.1.2.2.1 hV.1.2.2.2.1 hV.1.2.2.2.2.1] at h1
      exact ⟨hc, h1⟩
    · rintro ⟨hc, h0⟩
      exact ⟨hc, by rw [fNeg_apply V.toAddLoopStr f hc, h0, RLVECT_1.th12 hV.1.2.2.1 hV.1.2.2.2.1 hV.1.2.2.2.2.1]⟩

/-- Mizar `VFUNCT_1:3`: `r ≠ 0 → (r(#)f)"{0.V} = f"{0.V}`. -/
theorem th3 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C r f : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u}))
    (hf : PARTFUN1.isPartFunc f C V.carrier) :
    RELAT_1.invimage (fSmul V r f) (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) =
      RELAT_1.invimage f (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) := by
  apply TARSKI.extensionality; intro c
  rw [invimage_sing_iff (fSmul_isFunction V r f), invimage_sing_iff hf.1, fSmul_dom]
  constructor
  · rintro ⟨hc, h0⟩
    rw [fSmul_apply V r f hc] at h0
    rcases RLVECT_1.th11 hV hr (mem_elem (pf_apply_mem hf hc)) h0 with hr0' | hfc0
    · exact absurd hr0' hr0
    · exact ⟨hc, hfc0⟩
  · rintro ⟨hc, h0⟩
    exact ⟨hc, by rw [fSmul_apply V r f hc, h0]; exact RLVECT_1.th10 hV hr (mem_elem (elem_mem hV.1 V.zeroF_elem)) (Or.inr rfl)⟩

/-- Mizar `VFUNCT_1:4`: `f1 + f2 = f2 + f1`. -/
theorem th4 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    fAdd V.toAddLoopStr f1 f2 = fAdd V.toAddLoopStr f2 f1 := by
  refine FUNCT_1.th2 (fAdd_isFunction _ _ _) (fAdd_isFunction _ _ _) ?_ ?_
  · rw [fAdd_dom, fAdd_dom]
    exact TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4, XBOOLE_0.def4]; exact and_comm)
  · intro c hc
    rw [fAdd_dom] at hc
    have hc' : c ∈ RELAT_1.dom f2 ∩ RELAT_1.dom f1 :=
      (XBOOLE_0.def4 _ _ c).mpr ((XBOOLE_0.def4 _ _ c).mp hc).symm
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    rw [fAdd_apply _ _ _ hc, fAdd_apply _ _ _ hc']
    exact hV.2.1 _ _ (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2))

/-- Mizar `VFUNCT_1:5`: `(f1 + f2) + f3 = f1 + (f2 + f3)`. -/
theorem th5 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hf3 : PARTFUN1.isPartFunc f3 C V.carrier) :
    fAdd V.toAddLoopStr (fAdd V.toAddLoopStr f1 f2) f3 =
      fAdd V.toAddLoopStr f1 (fAdd V.toAddLoopStr f2 f3) := by
  refine FUNCT_1.th2 (fAdd_isFunction _ _ _) (fAdd_isFunction _ _ _) ?_ ?_
  · rw [fAdd_dom, fAdd_dom, fAdd_dom, fAdd_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩)
  · intro c hc
    rw [fAdd_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, h3⟩
    rw [fAdd_dom] at h12
    rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
    have h23 : c ∈ RELAT_1.dom f2 ∩ RELAT_1.dom f3 := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, h3⟩
    have h1_23 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom (fAdd V.toAddLoopStr f2 f3) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨h1, (fAdd_dom V.toAddLoopStr f2 f3).symm ▸ h23⟩
    rw [fAdd_apply _ _ _ hc, fAdd_apply _ _ _ h12, fAdd_apply _ _ _ h1_23, fAdd_apply _ _ _ h23]
    exact hV.2.2.1 _ _ _ (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2))
      (mem_elem (pf_apply_mem hf3 h3))

/-- Mizar `VFUNCT_1:6`: `(f1 (#) f2) (#) f3 = f1 (#) (f2 (#) f3)`. -/
theorem th6 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C NUMBERS.REAL)
    (hf3 : PARTFUN1.isPartFunc f3 C V.carrier) :
    fMul V (VALUED_1.fmul f1 f2) f3 = fMul V f1 (fMul V f2 f3) := by
  refine FUNCT_1.th2 (fMul_isFunction _ _ _) (fMul_isFunction _ _ _) ?_ ?_
  · rw [fMul_dom, VALUED_1.def4_dom, fMul_dom, fMul_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩)
  · intro c hc
    rw [fMul_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, h3⟩
    rw [VALUED_1.def4_dom] at h12
    rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
    have h23 : c ∈ RELAT_1.dom f2 ∩ RELAT_1.dom f3 := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, h3⟩
    have h1_23 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom (fMul V f2 f3) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨h1, (fMul_dom V f2 f3).symm ▸ h23⟩
    rw [fMul_apply _ _ _ hc, VALUED_1.def4_apply ((VALUED_1.def4_dom f1 f2).symm ▸ h12), fMul_apply _ _ _ h1_23, fMul_apply _ _ _ h23]
    exact hV.2.2.2.2.2.2.2.1 _ _ _ (pf_apply_mem hf1 h1) (pf_apply_mem hf2 h2)
      (mem_elem (pf_apply_mem hf3 h3))

/-- Mizar `VFUNCT_1:7`: `(f1 + f2) (#) f3 = f1 (#) f3 + f2 (#) f3`. -/
theorem th7 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C NUMBERS.REAL)
    (hf3 : PARTFUN1.isPartFunc f3 C V.carrier) :
    fMul V (VALUED_1.fadd f1 f2) f3 = fAdd V.toAddLoopStr (fMul V f1 f3) (fMul V f2 f3) := by
  refine FUNCT_1.th2 (fMul_isFunction _ _ _) (fAdd_isFunction _ _ _) ?_ ?_
  · rw [fMul_dom, VALUED_1.def1_dom, fAdd_dom, fMul_dom, fMul_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, c⟩⟩)
  · intro c hc
    rw [fMul_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, h3⟩
    rw [VALUED_1.def1_dom] at h12
    rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
    have h13 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f3 := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, h3⟩
    have h23 : c ∈ RELAT_1.dom f2 ∩ RELAT_1.dom f3 := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, h3⟩
    have hr : c ∈ RELAT_1.dom (fMul V f1 f3) ∩ RELAT_1.dom (fMul V f2 f3) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fMul_dom V f1 f3).symm ▸ h13, (fMul_dom V f2 f3).symm ▸ h23⟩
    rw [fMul_apply _ _ _ hc, VALUED_1.def1_apply ((VALUED_1.def1_dom f1 f2).symm ▸ h12),
        fAdd_apply _ _ _ hr, fMul_apply _ _ _ h13, fMul_apply _ _ _ h23]
    exact hV.2.2.2.2.2.2.1 _ _ _ (pf_apply_mem hf1 h1) (pf_apply_mem hf2 h2)
      (mem_elem (pf_apply_mem hf3 h3))

/-- Mizar `VFUNCT_1:8`: `f3 (#) (f1 + f2) = f3 (#) f1 + f3 (#) f2`. -/
theorem th8 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hf3 : PARTFUN1.isPartFunc f3 C NUMBERS.REAL) :
    fMul V f3 (fAdd V.toAddLoopStr f1 f2) = fAdd V.toAddLoopStr (fMul V f3 f1) (fMul V f3 f2) := by
  refine FUNCT_1.th2 (fMul_isFunction _ _ _) (fAdd_isFunction _ _ _) ?_ ?_
  · rw [fMul_dom, fAdd_dom, fAdd_dom, fMul_dom, fMul_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, ⟨a, c⟩⟩, fun ⟨⟨a, b⟩, ⟨_, c⟩⟩ => ⟨a, b, c⟩⟩)
  · intro c hc
    rw [fMul_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h3, h12⟩
    rw [fAdd_dom] at h12
    rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
    have h31 : c ∈ RELAT_1.dom f3 ∩ RELAT_1.dom f1 := (XBOOLE_0.def4 _ _ c).mpr ⟨h3, h1⟩
    have h32 : c ∈ RELAT_1.dom f3 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨h3, h2⟩
    have hr : c ∈ RELAT_1.dom (fMul V f3 f1) ∩ RELAT_1.dom (fMul V f3 f2) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fMul_dom V f3 f1).symm ▸ h31, (fMul_dom V f3 f2).symm ▸ h32⟩
    rw [fMul_apply _ _ _ hc, fAdd_apply _ _ _ h12,
        fAdd_apply _ _ _ hr, fMul_apply _ _ _ h31, fMul_apply _ _ _ h32]
    exact hV.2.2.2.2.2.1 _ _ _ (pf_apply_mem hf3 h3)
      (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2))

/-- Mizar `VFUNCT_1:9`: `r (#) (f1 (#) f2) = (r (#) f1) (#) f2`. -/
theorem th9 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C r f1 f2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    fSmul V r (fMul V f1 f2) = fMul V (VALUED_1.smul r f1) f2 := by
  refine FUNCT_1.th2 (fSmul_isFunction _ _ _) (fMul_isFunction _ _ _) ?_ ?_
  · rw [fSmul_dom, fMul_dom, fMul_dom, VALUED_1.def5_dom]
  · intro c hc
    rw [fSmul_dom, fMul_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    have hr' : c ∈ RELAT_1.dom (VALUED_1.smul r f1) ∩ RELAT_1.dom f2 :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(VALUED_1.def5_dom r f1).symm ▸ h1, h2⟩
    rw [fSmul_apply _ _ _ ((fMul_dom V f1 f2).symm ▸ hc), fMul_apply _ _ _ hc,
        fMul_apply _ _ _ hr', VALUED_1.def5_apply ((VALUED_1.def5_dom r f1).symm ▸ h1)]
    exact (hV.2.2.2.2.2.2.2.1 r _ _ hr (pf_apply_mem hf1 h1) (mem_elem (pf_apply_mem hf2 h2))).symm

/-- Mizar `VFUNCT_1:10`: `r (#) (f1 (#) f2) = f1 (#) (r (#) f2)`. -/
theorem th10 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C r f1 f2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    fSmul V r (fMul V f1 f2) = fMul V f1 (fSmul V r f2) := by
  refine FUNCT_1.th2 (fSmul_isFunction _ _ _) (fMul_isFunction _ _ _) ?_ ?_
  · rw [fSmul_dom, fMul_dom, fMul_dom, fSmul_dom]
  · intro c hc
    rw [fSmul_dom, fMul_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    have hr' : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom (fSmul V r f2) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨h1, (fSmul_dom V r f2).symm ▸ h2⟩
    rw [fSmul_apply _ _ _ ((fMul_dom V f1 f2).symm ▸ hc), fMul_apply _ _ _ hc,
        fMul_apply _ _ _ hr', fSmul_apply _ _ _ h2,
        ← hV.2.2.2.2.2.2.2.1 r _ _ hr (pf_apply_mem hf1 h1) (mem_elem (pf_apply_mem hf2 h2)),
        ← hV.2.2.2.2.2.2.2.1 _ r _ (pf_apply_mem hf1 h1) hr (mem_elem (pf_apply_mem hf2 h2)),
        XCMPLX_0.mul_comm (XREAL_0.real_isComplex hr) (XREAL_0.real_isComplex (pf_apply_mem hf1 h1))]

/-- Mizar `VFUNCT_1:11`: `(f1 - f2) (#) f3 = f1 (#) f3 - f2 (#) f3`. -/
theorem th11 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C NUMBERS.REAL)
    (hf3 : PARTFUN1.isPartFunc f3 C V.carrier) :
    fMul V (VALUED_1.fsub f1 f2) f3 = fSub V.toAddLoopStr (fMul V f1 f3) (fMul V f2 f3) := by
  refine FUNCT_1.th2 (fMul_isFunction _ _ _) (fSub_isFunction _ _ _) ?_ ?_
  · rw [fMul_dom, VALUED_1.th12, fSub_dom, fMul_dom, fMul_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, c⟩⟩)
  · intro c hc
    rw [fMul_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, h3⟩
    rw [VALUED_1.th12] at h12
    rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
    have h13 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f3 := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, h3⟩
    have h23 : c ∈ RELAT_1.dom f2 ∩ RELAT_1.dom f3 := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, h3⟩
    have hr : c ∈ RELAT_1.dom (fMul V f1 f3) ∩ RELAT_1.dom (fMul V f2 f3) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fMul_dom V f1 f3).symm ▸ h13, (fMul_dom V f2 f3).symm ▸ h23⟩
    rw [fMul_apply _ _ _ hc, VALUED_1.th13 hf2.1 (XBOOLE_1.th1 (rng_sub_of_pf hf2) NUMBERS.th11) ((VALUED_1.th12 f1 f2).symm ▸ h12),
        fSub_apply _ _ _ hr, fMul_apply _ _ _ h13, fMul_apply _ _ _ h23]
    exact RLVECT_1.th35 hV (pf_apply_mem hf1 h1) (pf_apply_mem hf2 h2) (mem_elem (pf_apply_mem hf3 h3))

/-- Mizar `VFUNCT_1:12`: `f3 (#) f1 - f3 (#) f2 = f3 (#) (f1 - f2)`. -/
theorem th12 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hf3 : PARTFUN1.isPartFunc f3 C NUMBERS.REAL) :
    fSub V.toAddLoopStr (fMul V f3 f1) (fMul V f3 f2) = fMul V f3 (fSub V.toAddLoopStr f1 f2) := by
  refine FUNCT_1.th2 (fSub_isFunction _ _ _) (fMul_isFunction _ _ _) ?_ ?_
  · rw [fSub_dom, fMul_dom, fMul_dom, fMul_dom, fSub_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨⟨a, b⟩, ⟨_, c⟩⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, ⟨a, c⟩⟩⟩)
  · intro c hc
    rw [fSub_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h31, h32⟩
    rw [fMul_dom] at h31 h32
    rcases (XBOOLE_0.def4 _ _ c).mp h31 with ⟨h3, h1⟩
    rcases (XBOOLE_0.def4 _ _ c).mp h32 with ⟨_, h2⟩
    have h12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, h2⟩
    have hr : c ∈ RELAT_1.dom f3 ∩ RELAT_1.dom (fSub V.toAddLoopStr f1 f2) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨h3, (fSub_dom V.toAddLoopStr f1 f2).symm ▸ h12⟩
    rw [fSub_apply _ _ _ hc, fMul_apply _ _ _ h31, fMul_apply _ _ _ h32,
        fMul_apply _ _ _ hr, fSub_apply _ _ _ h12]
    exact (RLVECT_1.th34 hV (pf_apply_mem hf3 h3)
      (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2))).symm

/-- Mizar `VFUNCT_1:13`: `r (#) (f1 + f2) = r (#) f1 + r (#) f2`. -/
theorem th13 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C r f1 f2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    fSmul V r (fAdd V.toAddLoopStr f1 f2) = fAdd V.toAddLoopStr (fSmul V r f1) (fSmul V r f2) := by
  refine FUNCT_1.th2 (fSmul_isFunction _ _ _) (fAdd_isFunction _ _ _) ?_ ?_
  · rw [fSmul_dom, fAdd_dom, fAdd_dom, fSmul_dom, fSmul_dom]
  · intro c hc
    rw [fSmul_dom, fAdd_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    have hr' : c ∈ RELAT_1.dom (fSmul V r f1) ∩ RELAT_1.dom (fSmul V r f2) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fSmul_dom V r f1).symm ▸ h1, (fSmul_dom V r f2).symm ▸ h2⟩
    rw [fSmul_apply _ _ _ ((fAdd_dom V.toAddLoopStr f1 f2).symm ▸ hc), fAdd_apply _ _ _ hc,
        fAdd_apply _ _ _ hr', fSmul_apply _ _ _ h1, fSmul_apply _ _ _ h2]
    exact hV.2.2.2.2.2.1 r _ _ hr (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2))

/-- Mizar `VFUNCT_1:14`: `(r * p) (#) f = r (#) (p (#) f)`. -/
theorem th14 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C r p f : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p)
    (hf : PARTFUN1.isPartFunc f C V.carrier) :
    fSmul V (r *ᶜ p) f = fSmul V r (fSmul V p f) := by
  refine FUNCT_1.th2 (fSmul_isFunction _ _ _) (fSmul_isFunction _ _ _) ?_ ?_
  · rw [fSmul_dom, fSmul_dom, fSmul_dom]
  · intro c hc
    rw [fSmul_dom] at hc
    rw [fSmul_apply _ _ _ hc, fSmul_apply _ _ _ ((fSmul_dom V p f).symm ▸ hc), fSmul_apply _ _ _ hc]
    exact hV.2.2.2.2.2.2.2.1 r p _ hr hp (mem_elem (pf_apply_mem hf hc))

/-- Mizar `VFUNCT_1:15`: `r (#) (f1 - f2) = r (#) f1 - r (#) f2`. -/
theorem th15 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C r f1 f2 : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    fSmul V r (fSub V.toAddLoopStr f1 f2) = fSub V.toAddLoopStr (fSmul V r f1) (fSmul V r f2) := by
  refine FUNCT_1.th2 (fSmul_isFunction _ _ _) (fSub_isFunction _ _ _) ?_ ?_
  · rw [fSmul_dom, fSub_dom, fSub_dom, fSmul_dom, fSmul_dom]
  · intro c hc
    rw [fSmul_dom, fSub_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    have hr' : c ∈ RELAT_1.dom (fSmul V r f1) ∩ RELAT_1.dom (fSmul V r f2) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fSmul_dom V r f1).symm ▸ h1, (fSmul_dom V r f2).symm ▸ h2⟩
    rw [fSmul_apply _ _ _ ((fSub_dom V.toAddLoopStr f1 f2).symm ▸ hc), fSub_apply _ _ _ hc,
        fSub_apply _ _ _ hr', fSmul_apply _ _ _ h1, fSmul_apply _ _ _ h2]
    exact RLVECT_1.th34 hV hr (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2))

/-- Mizar `VFUNCT_1:16`: `f1 - f2 = (-1) (#) (f2 - f1)`. -/
theorem th16 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    fSub V.toAddLoopStr f1 f2 = fSmul V (-ᶜ FUNCT_3.one) (fSub V.toAddLoopStr f2 f1) := by
  refine FUNCT_1.th2 (fSub_isFunction _ _ _) (fSmul_isFunction _ _ _) ?_ ?_
  · rw [fSub_dom, fSmul_dom, fSub_dom]
    exact TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4, XBOOLE_0.def4]; exact and_comm)
  · intro c hc
    rw [fSub_dom] at hc
    have hc' : c ∈ RELAT_1.dom f2 ∩ RELAT_1.dom f1 :=
      (XBOOLE_0.def4 _ _ c).mpr ((XBOOLE_0.def4 _ _ c).mp hc).symm
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    rw [fSub_apply _ _ _ hc, fSmul_apply _ _ _ ((fSub_dom V.toAddLoopStr f2 f1).symm ▸ hc'),
        fSub_apply _ _ _ hc',
        ← RLVECT_1.th16 hV (mem_elem (sub_mem hV (pf_apply_mem hf2 h2) (pf_apply_mem hf1 h1))),
        RLVECT_1.th33 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
          (mem_elem (pf_apply_mem hf2 h2)) (mem_elem (pf_apply_mem hf1 h1))]; rfl

/-- Mizar `VFUNCT_1:17`: `f1 - (f2 + f3) = f1 - f2 - f3`. -/
theorem th17 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hf3 : PARTFUN1.isPartFunc f3 C V.carrier) :
    fSub V.toAddLoopStr f1 (fAdd V.toAddLoopStr f2 f3) =
      fSub V.toAddLoopStr (fSub V.toAddLoopStr f1 f2) f3 := by
  refine FUNCT_1.th2 (fSub_isFunction _ _ _) (fSub_isFunction _ _ _) ?_ ?_
  · rw [fSub_dom, fAdd_dom, fSub_dom, fSub_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩)
  · intro c hc
    rw [fSub_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h23⟩
    rw [fAdd_dom] at h23
    rcases (XBOOLE_0.def4 _ _ c).mp h23 with ⟨h2, h3⟩
    have h12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, h2⟩
    have h12_3 : c ∈ RELAT_1.dom (fSub V.toAddLoopStr f1 f2) ∩ RELAT_1.dom f3 :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fSub_dom V.toAddLoopStr f1 f2).symm ▸ h12, h3⟩
    rw [fSub_apply _ _ _ hc, fAdd_apply _ _ _ h23, fSub_apply _ _ _ h12_3, fSub_apply _ _ _ h12]
    rw [hV.2.1 _ _ (mem_elem (pf_apply_mem hf2 h2)) (mem_elem (pf_apply_mem hf3 h3))]
    exact RLVECT_1.th27 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
      (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf3 h3)) (mem_elem (pf_apply_mem hf2 h2))

/-- Mizar `VFUNCT_1:18`: `1 (#) f = f`. -/
theorem th18 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier) :
    fSmul V FUNCT_3.one f = f := by
  refine FUNCT_1.th2 (fSmul_isFunction _ _ _) hf.1 (fSmul_dom V _ f) (fun c hc => ?_)
  rw [fSmul_dom] at hc
  rw [fSmul_apply _ _ _ hc]
  exact hV.2.2.2.2.2.2.2.2 _ (mem_elem (pf_apply_mem hf hc))

/-- Mizar `VFUNCT_1:19`: `f1 - (f2 - f3) = f1 - f2 + f3`. -/
theorem th19 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hf3 : PARTFUN1.isPartFunc f3 C V.carrier) :
    fSub V.toAddLoopStr f1 (fSub V.toAddLoopStr f2 f3) =
      fAdd V.toAddLoopStr (fSub V.toAddLoopStr f1 f2) f3 := by
  refine FUNCT_1.th2 (fSub_isFunction _ _ _) (fAdd_isFunction _ _ _) ?_ ?_
  · rw [fSub_dom, fSub_dom, fAdd_dom, fSub_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩)
  · intro c hc
    rw [fSub_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h23⟩
    rw [fSub_dom] at h23
    rcases (XBOOLE_0.def4 _ _ c).mp h23 with ⟨h2, h3⟩
    have h12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, h2⟩
    have h12_3 : c ∈ RELAT_1.dom (fSub V.toAddLoopStr f1 f2) ∩ RELAT_1.dom f3 :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fSub_dom V.toAddLoopStr f1 f2).symm ▸ h12, h3⟩
    rw [fSub_apply _ _ _ hc, fSub_apply _ _ _ h23, fAdd_apply _ _ _ h12_3, fSub_apply _ _ _ h12]
    exact RLVECT_1.th29 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
      (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2)) (mem_elem (pf_apply_mem hf3 h3))

/-- Mizar `VFUNCT_1:20`: `f1 + (f2 - f3) = f1 + f2 - f3`. -/
theorem th20 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 f3 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hf3 : PARTFUN1.isPartFunc f3 C V.carrier) :
    fAdd V.toAddLoopStr f1 (fSub V.toAddLoopStr f2 f3) =
      fSub V.toAddLoopStr (fAdd V.toAddLoopStr f1 f2) f3 := by
  refine FUNCT_1.th2 (fAdd_isFunction _ _ _) (fSub_isFunction _ _ _) ?_ ?_
  · rw [fAdd_dom, fSub_dom, fSub_dom, fAdd_dom]
    exact TARSKI.extensionality (fun x => by
      rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩)
  · intro c hc
    rw [fAdd_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h23⟩
    rw [fSub_dom] at h23
    rcases (XBOOLE_0.def4 _ _ c).mp h23 with ⟨h2, h3⟩
    have h12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, h2⟩
    have h12_3 : c ∈ RELAT_1.dom (fAdd V.toAddLoopStr f1 f2) ∩ RELAT_1.dom f3 :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(fAdd_dom V.toAddLoopStr f1 f2).symm ▸ h12, h3⟩
    rw [fAdd_apply _ _ _ hc, fSub_apply _ _ _ h23, fSub_apply _ _ _ h12_3, fAdd_apply _ _ _ h12]
    exact (RLVECT_1.th28 hV.2.2.1
      (mem_elem (pf_apply_mem hf1 h1)) (mem_elem (pf_apply_mem hf2 h2)) (mem_elem (pf_apply_mem hf3 h3))).symm

/-- Mizar `VFUNCT_1:21`: `||.f1 (#) f2.|| = |f1| (#) ||.f2.||`. -/
theorem th21 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    NORMSP_0.normFun V.toNStr (fMul V.toRLSStruct f1 f2) =
      VALUED_1.fmul (VALUED_1.fabs f1) (NORMSP_0.normFun V.toNStr f2) := by
  refine FUNCT_1.th2 (NORMSP_0.normFun_isFunction _ _) (VALUED_1.fmul_isFunction _ _) ?_ ?_
  · rw [NORMSP_0.normFun_dom, fMul_dom, VALUED_1.def4_dom, VALUED_1.def11_dom, NORMSP_0.normFun_dom]
  · intro c hc
    rw [NORMSP_0.normFun_dom, fMul_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    have hr' : c ∈ RELAT_1.dom (VALUED_1.fabs f1) ∩ RELAT_1.dom (NORMSP_0.normFun V.toNStr f2) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨(VALUED_1.def11_dom f1).symm ▸ h1, (NORMSP_0.normFun_dom V.toNStr f2).symm ▸ h2⟩
    rw [NORMSP_0.normFun_apply V.toNStr _ ((fMul_dom V.toRLSStruct f1 f2).symm ▸ hc),
        fMul_apply _ _ _ hc, VALUED_1.def4_apply ((VALUED_1.def4_dom _ _).symm ▸ hr'),
        VALUED_1.def11_apply ((VALUED_1.def11_dom f1).symm ▸ h1), NORMSP_0.normFun_apply V.toNStr f2 h2]
    exact (hV.2.2.2 _ _ _ (pf_apply_mem hf2 h2) (pf_apply_mem hf2 h2) (pf_apply_mem hf1 h1)).1

/-- Mizar `VFUNCT_1:22`: `||.r (#) f.|| = |r| (#) ||.f.||`. -/
theorem th22 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C r f : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hf : PARTFUN1.isPartFunc f C V.carrier) :
    NORMSP_0.normFun V.toNStr (fSmul V.toRLSStruct r f) =
      VALUED_1.smul (COMPLEX1.cabs r) (NORMSP_0.normFun V.toNStr f) := by
  refine FUNCT_1.th2 (NORMSP_0.normFun_isFunction _ _) (VALUED_1.smul_isFunction _ _) ?_ ?_
  · rw [NORMSP_0.normFun_dom, fSmul_dom, VALUED_1.def5_dom, NORMSP_0.normFun_dom]
  · intro c hc
    rw [NORMSP_0.normFun_dom, fSmul_dom] at hc
    rw [NORMSP_0.normFun_apply V.toNStr _ ((fSmul_dom V.toRLSStruct r f).symm ▸ hc),
        fSmul_apply _ _ _ hc,
        VALUED_1.def5_apply ((VALUED_1.def5_dom _ _).symm ▸ (NORMSP_0.normFun_dom V.toNStr f).symm ▸ hc),
        NORMSP_0.normFun_apply V.toNStr f hc]
    exact (hV.2.2.2 _ _ r (pf_apply_mem hf hc) (pf_apply_mem hf hc) hr).1

/-- Mizar `VFUNCT_1:23`: `-f = (-1) (#) f`. -/
theorem th23 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier) :
    fNeg V.toAddLoopStr f = fSmul V (-ᶜ FUNCT_3.one) f := by
  refine FUNCT_1.th2 (fNeg_isFunction _ _) (fSmul_isFunction _ _ _) (by rw [fNeg_dom, fSmul_dom]) (fun c hc => ?_)
  rw [fNeg_dom] at hc
  rw [fNeg_apply _ _ hc, fSmul_apply _ _ _ hc]
  exact RLVECT_1.th16 hV (mem_elem (pf_apply_mem hf hc))

/-- Mizar `VFUNCT_1:24`: `-(-f) = f`. -/
theorem th24 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier) :
    fNeg V.toAddLoopStr (fNeg V.toAddLoopStr f) = f := by
  refine FUNCT_1.th2 (fNeg_isFunction _ _) hf.1 (by rw [fNeg_dom, fNeg_dom]) (fun c hc => ?_)
  rw [fNeg_dom, fNeg_dom] at hc
  rw [fNeg_apply _ _ ((fNeg_dom V.toAddLoopStr f).symm ▸ hc), fNeg_apply _ _ hc]
  exact RLVECT_1.th17 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem (pf_apply_mem hf hc))

/-- Mizar `VFUNCT_1:25`: `f1 - f2 = f1 + (-f2)`. -/
theorem th25 {V : ALGSTR_0.AddLoopStr.{u}} (f1 f2 : TarskiSet.{u}) :
    fSub V f1 f2 = fAdd V f1 (fNeg V f2) := by
  refine FUNCT_1.th2 (fSub_isFunction _ _ _) (fAdd_isFunction _ _ _) ?_ ?_
  · rw [fSub_dom, fAdd_dom, fNeg_dom]
  · intro c hc
    rw [fSub_dom] at hc
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h1, h2⟩
    have hr : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom (fNeg V f2) :=
      (XBOOLE_0.def4 _ _ c).mpr ⟨h1, (fNeg_dom V f2).symm ▸ h2⟩
    rw [fSub_apply _ _ _ hc, fAdd_apply _ _ _ hr, fNeg_apply _ _ h2]; rfl

/-- Mizar `VFUNCT_1:26`: `f1 - (-f2) = f1 + f2`. -/
theorem th26 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {C f1 f2 : TarskiSet.{u}}
    (_hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    fSub V.toAddLoopStr f1 (fNeg V.toAddLoopStr f2) = fAdd V.toAddLoopStr f1 f2 := by
  rw [th25, th24 hV hf2]

-- ============================================================================
-- Section 3: Restrictions and Totality (Th27 - Th40)
-- ============================================================================

/-- Mizar `VFUNCT_1:27`: `(f1 + f2)|X = f1|X + f2|X ∧ (f1 + f2)|X = f1|X + f2 ∧ (f1 + f2)|X = f1 + f2|X`. -/
theorem th27 {V : ALGSTR_0.AddLoopStr.{u}} {f1 f2 X : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.restrict (fAdd V f1 f2) X = fAdd V (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X) ∧
    RELAT_1.restrict (fAdd V f1 f2) X = fAdd V (RELAT_1.restrict f1 X) f2 ∧
    RELAT_1.restrict (fAdd V f1 f2) X = fAdd V f1 (RELAT_1.restrict f2 X) := by
  refine ⟨?_, ?_, ?_⟩
  · refine FUNCT_1.th2 (restrict_isFunction (fAdd_isFunction _ _ _)) (fAdd_isFunction _ _ _) ?_ ?_
    · rw [restrict_dom, fAdd_dom, fAdd_dom, restrict_dom, restrict_dom]
      exact TARSKI.extensionality (fun x => by
        rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, c⟩⟩)
    · intro c hc
      rw [restrict_dom] at hc
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, hX⟩
      rw [fAdd_dom] at h12
      rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
      have h1X : c ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, hX⟩
      have h2X : c ∈ RELAT_1.dom f2 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, hX⟩
      have hr : c ∈ RELAT_1.dom (RELAT_1.restrict f1 X) ∩ RELAT_1.dom (RELAT_1.restrict f2 X) :=
        (XBOOLE_0.def4 _ _ c).mpr ⟨restrict_dom.symm ▸ h1X, restrict_dom.symm ▸ h2X⟩
      rw [restrict_apply (fAdd_isFunction _ _ _) hc, fAdd_apply _ _ _ h12,
          fAdd_apply _ _ _ hr, restrict_apply hf1 h1X, restrict_apply hf2 h2X]
  · refine FUNCT_1.th2 (restrict_isFunction (fAdd_isFunction _ _ _)) (fAdd_isFunction _ _ _) ?_ ?_
    · rw [restrict_dom, fAdd_dom, fAdd_dom, restrict_dom]
      exact TARSKI.extensionality (fun x => by
        rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩)
    · intro c hc
      rw [restrict_dom] at hc
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, hX⟩
      rw [fAdd_dom] at h12
      rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
      have h1X : c ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, hX⟩
      have hr : c ∈ RELAT_1.dom (RELAT_1.restrict f1 X) ∩ RELAT_1.dom f2 :=
        (XBOOLE_0.def4 _ _ c).mpr ⟨restrict_dom.symm ▸ h1X, h2⟩
      rw [restrict_apply (fAdd_isFunction _ _ _) hc, fAdd_apply _ _ _ h12,
          fAdd_apply _ _ _ hr, restrict_apply hf1 h1X]
  · refine FUNCT_1.th2 (restrict_isFunction (fAdd_isFunction _ _ _)) (fAdd_isFunction _ _ _) ?_ ?_
    · rw [restrict_dom, fAdd_dom, fAdd_dom, restrict_dom]
      exact TARSKI.extensionality (fun x => by
        rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩)
    · intro c hc
      rw [restrict_dom] at hc
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, hX⟩
      rw [fAdd_dom] at h12
      rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
      have h2X : c ∈ RELAT_1.dom f2 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, hX⟩
      have hr : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom (RELAT_1.restrict f2 X) :=
        (XBOOLE_0.def4 _ _ c).mpr ⟨h1, restrict_dom.symm ▸ h2X⟩
      rw [restrict_apply (fAdd_isFunction _ _ _) hc, fAdd_apply _ _ _ h12,
          fAdd_apply _ _ _ hr, restrict_apply hf2 h2X]

/-- Mizar `VFUNCT_1:28`: `(f1 (#) f2)|X = f1|X (#) f2|X ∧ (f1 (#) f2)|X = f1|X (#) f2 ∧ (f1 (#) f2)|X = f1 (#) f2|X`. -/
theorem th28 {V : RLVECT_1.RLSStruct.{u}} {f1 f2 X : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.restrict (fMul V f1 f2) X = fMul V (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X) ∧
    RELAT_1.restrict (fMul V f1 f2) X = fMul V (RELAT_1.restrict f1 X) f2 ∧
    RELAT_1.restrict (fMul V f1 f2) X = fMul V f1 (RELAT_1.restrict f2 X) := by
  refine ⟨?_, ?_, ?_⟩
  · refine FUNCT_1.th2 (restrict_isFunction (fMul_isFunction _ _ _)) (fMul_isFunction _ _ _) ?_ ?_
    · rw [restrict_dom, fMul_dom, fMul_dom, restrict_dom, restrict_dom]
      exact TARSKI.extensionality (fun x => by
        rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, ⟨b, c⟩⟩, fun ⟨⟨a, c⟩, ⟨b, _⟩⟩ => ⟨⟨a, b⟩, c⟩⟩)
    · intro c hc
      rw [restrict_dom] at hc
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, hX⟩
      rw [fMul_dom] at h12
      rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
      have h1X : c ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, hX⟩
      have h2X : c ∈ RELAT_1.dom f2 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, hX⟩
      have hr : c ∈ RELAT_1.dom (RELAT_1.restrict f1 X) ∩ RELAT_1.dom (RELAT_1.restrict f2 X) :=
        (XBOOLE_0.def4 _ _ c).mpr ⟨restrict_dom.symm ▸ h1X, restrict_dom.symm ▸ h2X⟩
      rw [restrict_apply (fMul_isFunction _ _ _) hc, fMul_apply _ _ _ h12,
          fMul_apply _ _ _ hr, restrict_apply hf1 h1X, restrict_apply hf2 h2X]
  · refine FUNCT_1.th2 (restrict_isFunction (fMul_isFunction _ _ _)) (fMul_isFunction _ _ _) ?_ ?_
    · rw [restrict_dom, fMul_dom, fMul_dom, restrict_dom]
      exact TARSKI.extensionality (fun x => by
        rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩)
    · intro c hc
      rw [restrict_dom] at hc
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, hX⟩
      rw [fMul_dom] at h12
      rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
      have h1X : c ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h1, hX⟩
      have hr : c ∈ RELAT_1.dom (RELAT_1.restrict f1 X) ∩ RELAT_1.dom f2 :=
        (XBOOLE_0.def4 _ _ c).mpr ⟨restrict_dom.symm ▸ h1X, h2⟩
      rw [restrict_apply (fMul_isFunction _ _ _) hc, fMul_apply _ _ _ h12,
          fMul_apply _ _ _ hr, restrict_apply hf1 h1X]
  · refine FUNCT_1.th2 (restrict_isFunction (fMul_isFunction _ _ _)) (fMul_isFunction _ _ _) ?_ ?_
    · rw [restrict_dom, fMul_dom, fMul_dom, restrict_dom]
      exact TARSKI.extensionality (fun x => by
        rw [XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4, XBOOLE_0.def4]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩)
    · intro c hc
      rw [restrict_dom] at hc
      rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨h12, hX⟩
      rw [fMul_dom] at h12
      rcases (XBOOLE_0.def4 _ _ c).mp h12 with ⟨h1, h2⟩
      have h2X : c ∈ RELAT_1.dom f2 ∩ X := (XBOOLE_0.def4 _ _ c).mpr ⟨h2, hX⟩
      have hr : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom (RELAT_1.restrict f2 X) :=
        (XBOOLE_0.def4 _ _ c).mpr ⟨h1, restrict_dom.symm ▸ h2X⟩
      rw [restrict_apply (fMul_isFunction _ _ _) hc, fMul_apply _ _ _ h12,
          fMul_apply _ _ _ hr, restrict_apply hf2 h2X]

/-- Mizar `VFUNCT_1:29`: `(-f)|X = -(f|X) ∧ (||.f.||)|X = ||.(f|X).||`. -/
theorem th29 {V : NORMSP_1.NORMSTR.{u}} {f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.restrict (fNeg V.toAddLoopStr f) X = fNeg V.toAddLoopStr (RELAT_1.restrict f X) ∧
    RELAT_1.restrict (NORMSP_0.normFun V.toNStr f) X = NORMSP_0.normFun V.toNStr (RELAT_1.restrict f X) := by
  constructor
  · refine FUNCT_1.th2 (restrict_isFunction (fNeg_isFunction _ _)) (fNeg_isFunction _ _) ?_ ?_
    · rw [restrict_dom, fNeg_dom, fNeg_dom, restrict_dom]
    · intro c hc
      rw [restrict_dom] at hc
      have hc' : c ∈ RELAT_1.dom f ∩ X := by rwa [fNeg_dom] at hc
      rw [restrict_apply (fNeg_isFunction _ _) hc, fNeg_apply _ _ ((XBOOLE_0.def4 _ _ c).mp hc').1,
          fNeg_apply _ _ (restrict_dom.symm ▸ hc'), restrict_apply hf hc']
  · refine FUNCT_1.th2 (restrict_isFunction (NORMSP_0.normFun_isFunction _ _)) (NORMSP_0.normFun_isFunction _ _) ?_ ?_
    · rw [restrict_dom, NORMSP_0.normFun_dom, NORMSP_0.normFun_dom, restrict_dom]
    · intro c hc
      rw [restrict_dom] at hc
      have hc' : c ∈ RELAT_1.dom f ∩ X := by rwa [NORMSP_0.normFun_dom] at hc
      rw [restrict_apply (NORMSP_0.normFun_isFunction _ _) hc,
          NORMSP_0.normFun_apply V.toNStr f ((XBOOLE_0.def4 _ _ c).mp hc').1,
          NORMSP_0.normFun_apply V.toNStr (RELAT_1.restrict f X) (restrict_dom.symm ▸ hc'),
          restrict_apply hf hc']

/-- Mizar `VFUNCT_1:30`: `(f1 - f2)|X = f1|X - f2|X ∧ (f1 - f2)|X = f1|X - f2 ∧ (f1 - f2)|X = f1 - f2|X`. -/
theorem th30 {V : NORMSP_1.NORMSTR.{u}} {f1 f2 X : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2) :
    RELAT_1.restrict (fSub V.toAddLoopStr f1 f2) X =
      fSub V.toAddLoopStr (RELAT_1.restrict f1 X) (RELAT_1.restrict f2 X) ∧
    RELAT_1.restrict (fSub V.toAddLoopStr f1 f2) X =
      fSub V.toAddLoopStr (RELAT_1.restrict f1 X) f2 ∧
    RELAT_1.restrict (fSub V.toAddLoopStr f1 f2) X =
      fSub V.toAddLoopStr f1 (RELAT_1.restrict f2 X) := by
  rw [th25, th25, th25, th25, ← (th29 (V := V) hf2).1]
  exact th27 hf1 (fNeg_isFunction _ _)

/-- Mizar `VFUNCT_1:31`: `(r (#) f)|X = r (#) (f|X)`. -/
theorem th31 {V : RLVECT_1.RLSStruct.{u}} {r f X : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.restrict (fSmul V r f) X = fSmul V r (RELAT_1.restrict f X) := by
  refine FUNCT_1.th2 (restrict_isFunction (fSmul_isFunction _ _ _)) (fSmul_isFunction _ _ _) ?_ ?_
  · rw [restrict_dom, fSmul_dom, fSmul_dom, restrict_dom]
  · intro c hc
    rw [restrict_dom] at hc
    have hc' : c ∈ RELAT_1.dom f ∩ X := by rwa [fSmul_dom] at hc
    rw [restrict_apply (fSmul_isFunction _ _ _) hc, fSmul_apply _ _ _ ((XBOOLE_0.def4 _ _ c).mp hc').1,
        fSmul_apply _ _ _ (restrict_dom.symm ▸ hc'), restrict_apply hf hc']

/-- Mizar `VFUNCT_1:32`: `(f1, f2 total ↔ f1 + f2 total) ∧ (f1, f2 total ↔ f1 - f2 total)`. -/
theorem th32 {V : ALGSTR_0.AddLoopStr.{u}} {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    ((PARTFUN1.isTotal f1 C ∧ PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal (fAdd V f1 f2) C) ∧
    ((PARTFUN1.isTotal f1 C ∧ PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal (fSub V f1 f2) C) := by
  have haux : ∀ g, RELAT_1.dom g = RELAT_1.dom f1 ∩ RELAT_1.dom f2 →
      ((PARTFUN1.isTotal f1 C ∧ PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal g C) := by
    intro g hg
    unfold PARTFUN1.isTotal
    rw [hg]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]
      exact TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4]; exact ⟨And.left, fun h => ⟨h, h⟩⟩)
    · intro h12
      refine ⟨TARSKI.extensionality (fun x => ⟨dom_sub_of_pf hf1 x, fun hx => ((XBOOLE_0.def4 _ _ x).mp (h12 ▸ hx)).1⟩),
              TARSKI.extensionality (fun x => ⟨dom_sub_of_pf hf2 x, fun hx => ((XBOOLE_0.def4 _ _ x).mp (h12 ▸ hx)).2⟩)⟩
  exact ⟨haux _ (fAdd_dom V f1 f2), haux _ (fSub_dom V f1 f2)⟩

/-- Mizar `VFUNCT_1:33`: `f1, f2 total ↔ f1 (#) f2 total`. -/
theorem th33 {V : RLVECT_1.RLSStruct.{u}} {C f1 f2 : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier) :
    (PARTFUN1.isTotal f1 C ∧ PARTFUN1.isTotal f2 C) ↔ PARTFUN1.isTotal (fMul V f1 f2) C := by
  unfold PARTFUN1.isTotal; rw [fMul_dom]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]
    exact TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4]; exact ⟨And.left, fun h => ⟨h, h⟩⟩)
  · intro h12
    refine ⟨TARSKI.extensionality (fun x => ⟨dom_sub_of_pf hf1 x, fun hx => ((XBOOLE_0.def4 _ _ x).mp (h12 ▸ hx)).1⟩),
            TARSKI.extensionality (fun x => ⟨dom_sub_of_pf hf2 x, fun hx => ((XBOOLE_0.def4 _ _ x).mp (h12 ▸ hx)).2⟩)⟩

/-- Mizar `VFUNCT_1:34`: `f total ↔ r (#) f total`. -/
theorem th34 {V : RLVECT_1.RLSStruct.{u}} {C r f : TarskiSet.{u}} :
    PARTFUN1.isTotal f C ↔ PARTFUN1.isTotal (fSmul V r f) C := by
  unfold PARTFUN1.isTotal; rw [fSmul_dom]

/-- Mizar `VFUNCT_1:35`: `f total ↔ -f total`. -/
theorem th35 {V : ALGSTR_0.AddLoopStr.{u}} {C f : TarskiSet.{u}} :
    PARTFUN1.isTotal f C ↔ PARTFUN1.isTotal (fNeg V f) C := by
  unfold PARTFUN1.isTotal; rw [fNeg_dom]

/-- Mizar `VFUNCT_1:36`: `f total ↔ ||.f.|| total`. -/
theorem th36 {V : NORMSP_0.NStr.{u}} {C f : TarskiSet.{u}} :
    PARTFUN1.isTotal f C ↔ PARTFUN1.isTotal (NORMSP_0.normFun V f) C := by
  unfold PARTFUN1.isTotal; rw [NORMSP_0.normFun_dom]

/-- Mizar `VFUNCT_1:37`: evaluation of total `f1 + f2` and `f1 - f2`. -/
theorem th37 {V : ALGSTR_0.AddLoopStr.{u}} {C f1 f2 c : TarskiSet.{u}}
    (ht1 : PARTFUN1.isTotal f1 C) (ht2 : PARTFUN1.isTotal f2 C) (hc : c ∈ C) :
    FUNCT_1.apply (fAdd V f1 f2) c = ALGSTR_0.add V.toAddMagma (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c) ∧
    FUNCT_1.apply (fSub V f1 f2) c = ALGSTR_0.sub V (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c) := by
  have hc12 : c ∈ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := (XBOOLE_0.def4 _ _ c).mpr ⟨ht1.symm ▸ hc, ht2.symm ▸ hc⟩
  exact ⟨fAdd_apply V f1 f2 hc12, fSub_apply V f1 f2 hc12⟩

/-- Mizar `VFUNCT_1:38`: evaluation of total `f1 (#) f2`. -/
theorem th38 {V : RLVECT_1.RLSStruct.{u}} {C f1 f2 c : TarskiSet.{u}}
    (ht1 : PARTFUN1.isTotal f1 C) (ht2 : PARTFUN1.isTotal f2 C) (hc : c ∈ C) :
    FUNCT_1.apply (fMul V f1 f2) c = RLVECT_1.smul V (FUNCT_1.apply f1 c) (FUNCT_1.apply f2 c) :=
  fMul_apply V f1 f2 ((XBOOLE_0.def4 _ _ c).mpr ⟨ht1.symm ▸ hc, ht2.symm ▸ hc⟩)

/-- Mizar `VFUNCT_1:39`: evaluation of total `r (#) f`. -/
theorem th39 {V : RLVECT_1.RLSStruct.{u}} {C r f c : TarskiSet.{u}}
    (ht : PARTFUN1.isTotal f C) (hc : c ∈ C) :
    FUNCT_1.apply (fSmul V r f) c = RLVECT_1.smul V r (FUNCT_1.apply f c) :=
  fSmul_apply V r f (ht.symm ▸ hc)

/-- Mizar `VFUNCT_1:40`: evaluation of total `-f` and `||.f.||`. -/
theorem th40 {V : NORMSP_1.NORMSTR.{u}} {C f c : TarskiSet.{u}}
    (ht : PARTFUN1.isTotal f C) (hc : c ∈ C) :
    FUNCT_1.apply (fNeg V.toAddLoopStr f) c = ALGSTR_0.neg V.toAddLoopStr (FUNCT_1.apply f c) ∧
    FUNCT_1.apply (NORMSP_0.normFun V.toNStr f) c = NORMSP_0.norm V.toNStr (FUNCT_1.apply f c) :=
  ⟨fNeg_apply V.toAddLoopStr f (ht.symm ▸ hc), NORMSP_0.normFun_apply V.toNStr f (ht.symm ▸ hc)⟩

-- ============================================================================
-- Section 4: Boundedness and Constancy of Vector Partial Functions (Def6 & Th41 - Th57)
-- ============================================================================

/-- Mizar `VFUNCT_1:def 6`: `f is_bounded_on Y`. -/
def isBoundedOn (V : NORMSP_1.NORMSTR.{u}) (f Y : TarskiSet.{u}) : Prop :=
  ∃ r, XREAL_0.isReal r ∧ ∀ c, c ∈ Y ∩ RELAT_1.dom f →
    NORMSP_0.norm V.toNStr (FUNCT_1.apply f c) ≤ᵉ r

/-- Mizar `VFUNCT_1:41`: `Y ⊆ X ∧ f is_bounded_on X → f is_bounded_on Y`. -/
theorem th41 {V : NORMSP_1.NORMSTR.{u}} {f X Y : TarskiSet.{u}}
    (hYX : Y ⊆ X) (hb : isBoundedOn V f X) : isBoundedOn V f Y := by
  rcases hb with ⟨r, hr, hbound⟩
  refine ⟨r, hr, fun c hc => hbound c ?_⟩
  rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hY, hf⟩
  exact (XBOOLE_0.def4 _ _ c).mpr ⟨hYX c hY, hf⟩

/-- Mizar `VFUNCT_1:42`: `X ∩ dom f = ∅ → f is_bounded_on X`. -/
theorem th42 {V : NORMSP_1.NORMSTR.{u}} {f X : TarskiSet.{u}}
    (hmiss : X ∩ RELAT_1.dom f = (∅ : TarskiSet.{u})) : isBoundedOn V f X :=
  ⟨∅, zero_isReal, fun c hc => False.elim ((XBOOLE_0.empty_iff c).mp (hmiss ▸ hc))⟩

/-- Mizar `VFUNCT_1:43`: `0 (#) f is_bounded_on Y`. -/
theorem th43 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f Y : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier) :
    isBoundedOn V (fSmul V.toRLSStruct (∅ : TarskiSet.{u}) f) Y := by
  refine ⟨∅, zero_isReal, fun c hc => ?_⟩
  rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨_, hdom⟩
  rw [fSmul_dom] at hdom
  rw [fSmul_apply _ _ _ hdom,
      RLVECT_1.th10 hV.1 zero_isReal (mem_elem (pf_apply_mem hf hdom)) (Or.inl rfl),
      NORMSP_1.th1 hV]
  exact XXREAL_0.le_refl (real_isExtReal zero_isReal)

/-- Mizar `VFUNCT_1:44`: `f is_bounded_on Y → r (#) f is_bounded_on Y`. -/
theorem th44 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C r f Y : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hf : PARTFUN1.isPartFunc f C V.carrier) (hb : isBoundedOn V f Y) :
    isBoundedOn V (fSmul V.toRLSStruct r f) Y := by
  rcases hb with ⟨p, hp, hbound⟩
  refine ⟨COMPLEX1.cabs r *ᶜ p, XREAL_0.mul_isReal (cabs_isReal r) hp, fun c hc => ?_⟩
  rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hY, hdom⟩
  rw [fSmul_dom] at hdom
  rw [fSmul_apply _ _ _ hdom, (hV.2.2.2 _ _ r (pf_apply_mem hf hdom) (pf_apply_mem hf hdom) hr).1]
  have hle := hbound c ((XBOOLE_0.def4 _ _ c).mpr ⟨hY, hdom⟩)
  have h0abs : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs r := COMPLEX1.th46 (XREAL_0.real_isComplex hr)
  have hmul := XREAL_1.th64 (norm_r (pf_apply_mem hf hdom)) hp (cabs_isReal r) hle h0abs
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex (norm_r (pf_apply_mem hf hdom))) (XREAL_0.real_isComplex (cabs_isReal r)),
      XCMPLX_0.mul_comm (XREAL_0.real_isComplex hp) (XREAL_0.real_isComplex (cabs_isReal r))] at hmul
  exact hmul

/-- Mizar `VFUNCT_1:45`: `f is_bounded_on Y → ||.f.|||Y is bounded ∧ -f is_bounded_on Y`. -/
theorem th45 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f Y : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier) (hb : isBoundedOn V f Y) :
    COMSEQ_2.isBounded (RELAT_1.restrict (NORMSP_0.normFun V.toNStr f) Y) ∧
    isBoundedOn V (fNeg V.toAddLoopStr f) Y := by
  rcases hb with ⟨r, hr, hbound⟩
  constructor
  · have hpf : PARTFUN1.isPartFunc (NORMSP_0.normFun V.toNStr f) C NUMBERS.REAL :=
      NORMSP_0.normFun_isPartFunc (X := V.toNStr) hf
    refine (RFUNCT_1.th73 hpf.1 (rng_sub_of_pf hpf)).mpr ⟨r, hr, fun c hc => ?_⟩
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hY, hdom⟩
    rw [NORMSP_0.normFun_dom] at hdom
    rw [NORMSP_0.normFun_apply V.toNStr f hdom,
        COMPLEX1.th43 (norm_r (pf_apply_mem hf hdom)) (NORMSP_1.th4 hV (pf_apply_mem hf hdom))]
    exact hbound c ((XBOOLE_0.def4 _ _ c).mpr ⟨hY, hdom⟩)
  · refine ⟨r, hr, fun c hc => ?_⟩
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hY, hdom⟩
    rw [fNeg_dom] at hdom
    rw [fNeg_apply _ _ hdom, NORMSP_1.th2 hV (pf_apply_mem hf hdom)]
    exact hbound c ((XBOOLE_0.def4 _ _ c).mpr ⟨hY, hdom⟩)

/-- Mizar `VFUNCT_1:46`: `f1 is_bounded_on X ∧ f2 is_bounded_on Y → f1 + f2 is_bounded_on (X /\ Y)`. -/
theorem th46 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f1 f2 X Y : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hb1 : isBoundedOn V f1 X) (hb2 : isBoundedOn V f2 Y) :
    isBoundedOn V (fAdd V.toAddLoopStr f1 f2) (X ∩ Y) := by
  rcases hb1 with ⟨r1, hr1, h1⟩
  rcases hb2 with ⟨r2, hr2, h2⟩
  refine ⟨r1 +ᶜ r2, XREAL_0.add_isReal hr1 hr2, fun c hc => ?_⟩
  rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hXY, hdom⟩
  rcases (XBOOLE_0.def4 _ _ c).mp hXY with ⟨hX, hY⟩
  rw [fAdd_dom] at hdom
  rcases (XBOOLE_0.def4 _ _ c).mp hdom with ⟨h1d, h2d⟩
  rw [fAdd_apply _ _ _ hdom]
  have htri := (hV.2.2.2 _ _ (∅ : TarskiSet.{u}) (pf_apply_mem hf1 h1d) (pf_apply_mem hf2 h2d) zero_isReal).2
  have hsum := XREAL_1.th7 (norm_r (pf_apply_mem hf1 h1d)) hr1 (norm_r (pf_apply_mem hf2 h2d)) hr2
    (h1 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hX, h1d⟩))
    (h2 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hY, h2d⟩))
  exact le_trans_r (norm_r (add_mem hV.1 (pf_apply_mem hf1 h1d) (pf_apply_mem hf2 h2d)))
    (XREAL_0.add_isReal (norm_r (pf_apply_mem hf1 h1d)) (norm_r (pf_apply_mem hf2 h2d)))
    (XREAL_0.add_isReal hr1 hr2) htri hsum

/-- Mizar `VFUNCT_1:47`: `f1|X is bounded ∧ f2 is_bounded_on Y → f1 (#) f2 is_bounded_on (X /\ Y)`. -/
theorem th47 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f1 f2 X Y : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C NUMBERS.REAL) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hb1 : COMSEQ_2.isBounded (RELAT_1.restrict f1 X)) (hb2 : isBoundedOn V f2 Y) :
    isBoundedOn V (fMul V.toRLSStruct f1 f2) (X ∩ Y) := by
  rcases (RFUNCT_1.th73 hf1.1 (rng_sub_of_pf hf1)).mp hb1 with ⟨r1, hr1, h1⟩
  rcases hb2 with ⟨r2, hr2, h2⟩
  refine ⟨r1 *ᶜ r2, XREAL_0.mul_isReal hr1 hr2, fun c hc => ?_⟩
  rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hXY, hdom⟩
  rcases (XBOOLE_0.def4 _ _ c).mp hXY with ⟨hX, hY⟩
  rw [fMul_dom] at hdom
  rcases (XBOOLE_0.def4 _ _ c).mp hdom with ⟨h1d, h2d⟩
  rw [fMul_apply _ _ _ hdom, (hV.2.2.2 _ _ _ (pf_apply_mem hf2 h2d) (pf_apply_mem hf2 h2d) (pf_apply_mem hf1 h1d)).1]
  have hle1 := h1 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hX, h1d⟩)
  have hle2 := h2 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hY, h2d⟩)
  have h01 : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs (FUNCT_1.apply f1 c) :=
    COMPLEX1.th46 (XREAL_0.real_isComplex (pf_apply_mem hf1 h1d))
  have h02 : (∅ : TarskiSet.{u}) ≤ᵉ NORMSP_0.norm V.toNStr (FUNCT_1.apply f2 c) :=
    NORMSP_1.th4 hV (pf_apply_mem hf2 h2d)
  exact XREAL_1.th66 (cabs_isReal _) hr1 (norm_r (pf_apply_mem hf2 h2d)) hr2 h01 hle1 h02 hle2

/-- Mizar `VFUNCT_1:48`: `f1 is_bounded_on X ∧ f2 is_bounded_on Y → f1 - f2 is_bounded_on (X /\ Y)`. -/
theorem th48 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f1 f2 X Y : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hb1 : isBoundedOn V f1 X) (hb2 : isBoundedOn V f2 Y) :
    isBoundedOn V (fSub V.toAddLoopStr f1 f2) (X ∩ Y) := by
  rw [th25]
  exact th46 hV hf1 (fNeg_isPartFunc hV.1.1 hf2) hb1 (th45 hV hf2 hb2).2

/-- Mizar `VFUNCT_1:49`: `f is_bounded_on X ∧ f is_bounded_on Y → f is_bounded_on (X \/ Y)`. -/
theorem th49 {V : NORMSP_1.NORMSTR.{u}} {C f X Y : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f C V.carrier)
    (hb1 : isBoundedOn V f X) (hb2 : isBoundedOn V f Y) :
    isBoundedOn V f (X ∪ Y) := by
  rcases hb1 with ⟨r1, hr1, h1⟩
  rcases hb2 with ⟨r2, hr2, h2⟩
  rcases XXREAL_0.le_connected (real_isExtReal hr1) (real_isExtReal hr2) with h12 | h21
  · refine ⟨r2, hr2, fun c hc => ?_⟩
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hXY, hd⟩
    rcases (XBOOLE_0.def3 _ _ c).mp hXY with hX | hY
    · exact le_trans_r (norm_r (pf_apply_mem hf hd)) hr1 hr2 (h1 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hX, hd⟩)) h12
    · exact h2 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hY, hd⟩)
  · refine ⟨r1, hr1, fun c hc => ?_⟩
    rcases (XBOOLE_0.def4 _ _ c).mp hc with ⟨hXY, hd⟩
    rcases (XBOOLE_0.def3 _ _ c).mp hXY with hX | hY
    · exact h1 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hX, hd⟩)
    · exact le_trans_r (norm_r (pf_apply_mem hf hd)) hr2 hr1 (h2 c ((XBOOLE_0.def4 _ _ c).mpr ⟨hY, hd⟩)) h21

/-- Mizar `VFUNCT_1:50`: `f1|X constant ∧ f2|Y constant → (f1+f2)|(X/\Y) constant ∧ (f1-f2)|(X/\Y) constant`. -/
theorem th50 {V : ALGSTR_0.AddLoopStr.{u}} {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : FUNCT_1.isConstant (RELAT_1.restrict f1 X))
    (hc2 : FUNCT_1.isConstant (RELAT_1.restrict f2 Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (fAdd V f1 f2) (X ∩ Y)) ∧
    FUNCT_1.isConstant (RELAT_1.restrict (fSub V f1 f2) (X ∩ Y)) := by
  have h1 := FUNCT_1.def10.mp hc1
  have h2 := FUNCT_1.def10.mp hc2
  constructor
  · refine FUNCT_1.def10.mpr (fun a b ha hb => ?_)
    rw [restrict_dom] at ha hb
    rcases (XBOOLE_0.def4 _ _ a).mp ha with ⟨ha12, haXY⟩
    rcases (XBOOLE_0.def4 _ _ b).mp hb with ⟨hb12, hbXY⟩
    rcases (XBOOLE_0.def4 _ _ a).mp haXY with ⟨haX, haY⟩
    rcases (XBOOLE_0.def4 _ _ b).mp hbXY with ⟨hbX, hbY⟩
    rw [fAdd_dom] at ha12 hb12
    rcases (XBOOLE_0.def4 _ _ a).mp ha12 with ⟨ha1, ha2⟩
    rcases (XBOOLE_0.def4 _ _ b).mp hb12 with ⟨hb1, hb2⟩
    rw [restrict_apply (fAdd_isFunction _ _ _) ha, restrict_apply (fAdd_isFunction _ _ _) hb,
        fAdd_apply _ _ _ ha12, fAdd_apply _ _ _ hb12]
    have ha1X : a ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ a).mpr ⟨ha1, haX⟩
    have hb1X : b ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ b).mpr ⟨hb1, hbX⟩
    have ha2Y : a ∈ RELAT_1.dom f2 ∩ Y := (XBOOLE_0.def4 _ _ a).mpr ⟨ha2, haY⟩
    have hb2Y : b ∈ RELAT_1.dom f2 ∩ Y := (XBOOLE_0.def4 _ _ b).mpr ⟨hb2, hbY⟩
    have heq1 := h1 a b (restrict_dom.symm ▸ ha1X) (restrict_dom.symm ▸ hb1X)
    have heq2 := h2 a b (restrict_dom.symm ▸ ha2Y) (restrict_dom.symm ▸ hb2Y)
    rw [restrict_apply hf1 ha1X, restrict_apply hf1 hb1X] at heq1
    rw [restrict_apply hf2 ha2Y, restrict_apply hf2 hb2Y] at heq2
    rw [heq1, heq2]
  · refine FUNCT_1.def10.mpr (fun a b ha hb => ?_)
    rw [restrict_dom] at ha hb
    rcases (XBOOLE_0.def4 _ _ a).mp ha with ⟨ha12, haXY⟩
    rcases (XBOOLE_0.def4 _ _ b).mp hb with ⟨hb12, hbXY⟩
    rcases (XBOOLE_0.def4 _ _ a).mp haXY with ⟨haX, haY⟩
    rcases (XBOOLE_0.def4 _ _ b).mp hbXY with ⟨hbX, hbY⟩
    rw [fSub_dom] at ha12 hb12
    rcases (XBOOLE_0.def4 _ _ a).mp ha12 with ⟨ha1, ha2⟩
    rcases (XBOOLE_0.def4 _ _ b).mp hb12 with ⟨hb1, hb2⟩
    rw [restrict_apply (fSub_isFunction _ _ _) ha, restrict_apply (fSub_isFunction _ _ _) hb,
        fSub_apply _ _ _ ha12, fSub_apply _ _ _ hb12]
    have ha1X : a ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ a).mpr ⟨ha1, haX⟩
    have hb1X : b ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ b).mpr ⟨hb1, hbX⟩
    have ha2Y : a ∈ RELAT_1.dom f2 ∩ Y := (XBOOLE_0.def4 _ _ a).mpr ⟨ha2, haY⟩
    have hb2Y : b ∈ RELAT_1.dom f2 ∩ Y := (XBOOLE_0.def4 _ _ b).mpr ⟨hb2, hbY⟩
    have heq1 := h1 a b (restrict_dom.symm ▸ ha1X) (restrict_dom.symm ▸ hb1X)
    have heq2 := h2 a b (restrict_dom.symm ▸ ha2Y) (restrict_dom.symm ▸ hb2Y)
    rw [restrict_apply hf1 ha1X, restrict_apply hf1 hb1X] at heq1
    rw [restrict_apply hf2 ha2Y, restrict_apply hf2 hb2Y] at heq2
    rw [heq1, heq2]

/-- Mizar `VFUNCT_1:51`: `f1|X constant ∧ f2|Y constant → (f1 (#) f2)|(X /\ Y) constant`. -/
theorem th51 {V : RLVECT_1.RLSStruct.{u}} {f1 f2 X Y : TarskiSet.{u}}
    (hf1 : FUNCT_1.isFunction f1) (hf2 : FUNCT_1.isFunction f2)
    (hc1 : FUNCT_1.isConstant (RELAT_1.restrict f1 X))
    (hc2 : FUNCT_1.isConstant (RELAT_1.restrict f2 Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (fMul V f1 f2) (X ∩ Y)) := by
  have h1 := FUNCT_1.def10.mp hc1
  have h2 := FUNCT_1.def10.mp hc2
  refine FUNCT_1.def10.mpr (fun a b ha hb => ?_)
  rw [restrict_dom] at ha hb
  rcases (XBOOLE_0.def4 _ _ a).mp ha with ⟨ha12, haXY⟩
  rcases (XBOOLE_0.def4 _ _ b).mp hb with ⟨hb12, hbXY⟩
  rcases (XBOOLE_0.def4 _ _ a).mp haXY with ⟨haX, haY⟩
  rcases (XBOOLE_0.def4 _ _ b).mp hbXY with ⟨hbX, hbY⟩
  rw [fMul_dom] at ha12 hb12
  rcases (XBOOLE_0.def4 _ _ a).mp ha12 with ⟨ha1, ha2⟩
  rcases (XBOOLE_0.def4 _ _ b).mp hb12 with ⟨hb1, hb2⟩
  rw [restrict_apply (fMul_isFunction _ _ _) ha, restrict_apply (fMul_isFunction _ _ _) hb,
      fMul_apply _ _ _ ha12, fMul_apply _ _ _ hb12]
  have ha1X : a ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ a).mpr ⟨ha1, haX⟩
  have hb1X : b ∈ RELAT_1.dom f1 ∩ X := (XBOOLE_0.def4 _ _ b).mpr ⟨hb1, hbX⟩
  have ha2Y : a ∈ RELAT_1.dom f2 ∩ Y := (XBOOLE_0.def4 _ _ a).mpr ⟨ha2, haY⟩
  have hb2Y : b ∈ RELAT_1.dom f2 ∩ Y := (XBOOLE_0.def4 _ _ b).mpr ⟨hb2, hbY⟩
  have heq1 := h1 a b (restrict_dom.symm ▸ ha1X) (restrict_dom.symm ▸ hb1X)
  have heq2 := h2 a b (restrict_dom.symm ▸ ha2Y) (restrict_dom.symm ▸ hb2Y)
  rw [restrict_apply hf1 ha1X, restrict_apply hf1 hb1X] at heq1
  rw [restrict_apply hf2 ha2Y, restrict_apply hf2 hb2Y] at heq2
  rw [heq1, heq2]

/-- Mizar `VFUNCT_1:52`: `f|Y constant → (p (#) f)|Y constant`. -/
theorem th52 {V : RLVECT_1.RLSStruct.{u}} {p f Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (fSmul V p f) Y) := by
  have h1 := FUNCT_1.def10.mp hc
  refine FUNCT_1.def10.mpr (fun a b ha hb => ?_)
  rw [restrict_dom] at ha hb
  have ha' : a ∈ RELAT_1.dom f ∩ Y := by rwa [fSmul_dom] at ha
  have hb' : b ∈ RELAT_1.dom f ∩ Y := by rwa [fSmul_dom] at hb
  rw [restrict_apply (fSmul_isFunction _ _ _) ha, restrict_apply (fSmul_isFunction _ _ _) hb,
      fSmul_apply _ _ _ ((XBOOLE_0.def4 _ _ a).mp ha').1,
      fSmul_apply _ _ _ ((XBOOLE_0.def4 _ _ b).mp hb').1]
  have heq := h1 a b (restrict_dom.symm ▸ ha') (restrict_dom.symm ▸ hb')
  rw [restrict_apply hf ha', restrict_apply hf hb'] at heq
  rw [heq]

/-- Mizar `VFUNCT_1:53`: `f|Y constant → ||.f.|||Y constant ∧ (-f)|Y constant`. -/
theorem th53 {V : NORMSP_1.NORMSTR.{u}} {f Y : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    FUNCT_1.isConstant (RELAT_1.restrict (NORMSP_0.normFun V.toNStr f) Y) ∧
    FUNCT_1.isConstant (RELAT_1.restrict (fNeg V.toAddLoopStr f) Y) := by
  have h1 := FUNCT_1.def10.mp hc
  constructor
  · refine FUNCT_1.def10.mpr (fun a b ha hb => ?_)
    rw [restrict_dom] at ha hb
    have ha' : a ∈ RELAT_1.dom f ∩ Y := by rwa [NORMSP_0.normFun_dom] at ha
    have hb' : b ∈ RELAT_1.dom f ∩ Y := by rwa [NORMSP_0.normFun_dom] at hb
    rw [restrict_apply (NORMSP_0.normFun_isFunction _ _) ha,
        restrict_apply (NORMSP_0.normFun_isFunction _ _) hb,
        NORMSP_0.normFun_apply V.toNStr f ((XBOOLE_0.def4 _ _ a).mp ha').1,
        NORMSP_0.normFun_apply V.toNStr f ((XBOOLE_0.def4 _ _ b).mp hb').1]
    have heq := h1 a b (restrict_dom.symm ▸ ha') (restrict_dom.symm ▸ hb')
    rw [restrict_apply hf ha', restrict_apply hf hb'] at heq
    rw [heq]
  · refine FUNCT_1.def10.mpr (fun a b ha hb => ?_)
    rw [restrict_dom] at ha hb
    have ha' : a ∈ RELAT_1.dom f ∩ Y := by rwa [fNeg_dom] at ha
    have hb' : b ∈ RELAT_1.dom f ∩ Y := by rwa [fNeg_dom] at hb
    rw [restrict_apply (fNeg_isFunction _ _) ha, restrict_apply (fNeg_isFunction _ _) hb,
        fNeg_apply _ _ ((XBOOLE_0.def4 _ _ a).mp ha').1,
        fNeg_apply _ _ ((XBOOLE_0.def4 _ _ b).mp hb').1]
    have heq := h1 a b (restrict_dom.symm ▸ ha') (restrict_dom.symm ▸ hb')
    rw [restrict_apply hf ha', restrict_apply hf hb'] at heq
    rw [heq]

/-- Mizar `VFUNCT_1:54`: `f|Y is constant → f is_bounded_on Y`. -/
theorem th54 {V : NORMSP_1.NORMSTR.{u}} {C f Y : TarskiSet.{u}}
    (hf : PARTFUN1.isPartFunc f C V.carrier) (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    isBoundedOn V f Y := by
  by_cases hne : Y ∩ RELAT_1.dom f = (∅ : TarskiSet.{u})
  · exact th42 hne
  · rcases XBOOLE_0.th7 hne with ⟨c0, hc0⟩
    rcases (XBOOLE_0.def4 _ _ c0).mp hc0 with ⟨hc0Y, hc0d⟩
    have hc0' : c0 ∈ RELAT_1.dom f ∩ Y := (XBOOLE_0.def4 _ _ c0).mpr ⟨hc0d, hc0Y⟩
    refine ⟨NORMSP_0.norm V.toNStr (FUNCT_1.apply f c0), norm_r (pf_apply_mem hf hc0d), fun c hcm => ?_⟩
    rcases (XBOOLE_0.def4 _ _ c).mp hcm with ⟨hcY, hcd⟩
    have hc' : c ∈ RELAT_1.dom f ∩ Y := (XBOOLE_0.def4 _ _ c).mpr ⟨hcd, hcY⟩
    have heq := (FUNCT_1.def10.mp hc) c c0 (restrict_dom.symm ▸ hc') (restrict_dom.symm ▸ hc0')
    rw [restrict_apply hf.1 hc', restrict_apply hf.1 hc0'] at heq
    rw [heq]
    exact XXREAL_0.le_refl (real_isExtReal (norm_r (pf_apply_mem hf hc0d)))

/-- Mizar `VFUNCT_1:55`: `f|Y constant → (∀ r, r(#)f bounded on Y) ∧ -f bounded on Y ∧ ||.f.|||Y bounded`. -/
theorem th55 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f Y : TarskiSet.{u}} (hf : PARTFUN1.isPartFunc f C V.carrier)
    (hc : FUNCT_1.isConstant (RELAT_1.restrict f Y)) :
    (∀ r, XREAL_0.isReal r → isBoundedOn V (fSmul V.toRLSStruct r f) Y) ∧
    isBoundedOn V (fNeg V.toAddLoopStr f) Y ∧
    COMSEQ_2.isBounded (RELAT_1.restrict (NORMSP_0.normFun V.toNStr f) Y) := by
  have hb := th54 hf hc
  exact ⟨fun r hr => th44 hV hr hf hb, (th45 hV hf hb).2, (th45 hV hf hb).1⟩

/-- Mizar `VFUNCT_1:56`: `f1 is_bounded_on X ∧ f2|Y constant → f1 + f2 is_bounded_on (X /\ Y)`. -/
theorem th56 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f1 f2 X Y : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hb1 : isBoundedOn V f1 X) (hc2 : FUNCT_1.isConstant (RELAT_1.restrict f2 Y)) :
    isBoundedOn V (fAdd V.toAddLoopStr f1 f2) (X ∩ Y) :=
  th46 hV hf1 hf2 hb1 (th54 hf2 hc2)

/-- Mizar `VFUNCT_1:57`: `f1 is_bounded_on X ∧ f2|Y constant → f1 - f2 and f2 - f1 bounded on X /\ Y`. -/
theorem th57 {V : NORMSP_1.NORMSTR.{u}} (hV : NORMSP_1.isRealNormSpace V)
    {C f1 f2 X Y : TarskiSet.{u}}
    (hf1 : PARTFUN1.isPartFunc f1 C V.carrier) (hf2 : PARTFUN1.isPartFunc f2 C V.carrier)
    (hb1 : isBoundedOn V f1 X) (hc2 : FUNCT_1.isConstant (RELAT_1.restrict f2 Y)) :
    isBoundedOn V (fSub V.toAddLoopStr f1 f2) (X ∩ Y) ∧
    isBoundedOn V (fSub V.toAddLoopStr f2 f1) (X ∩ Y) := by
  have hb2 := th54 hf2 hc2
  have hXY : Y ∩ X = X ∩ Y := TARSKI.extensionality (fun x => by rw [XBOOLE_0.def4, XBOOLE_0.def4]; exact and_comm)
  exact ⟨th48 hV hf1 hf2 hb1 hb2, hXY ▸ th48 hV hf2 hf1 hb2 hb1⟩

end VFUNCT_1
