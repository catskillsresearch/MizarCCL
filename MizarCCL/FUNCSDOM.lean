module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.RELSET_1
public import MizarCCL.ARYTM_0
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.BINOP_2
public import MizarCCL.FUNCT_3
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.RLVECT_1
public import MizarCCL.VECTSP_1

@[expose] public section

namespace FUNCSDOM

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem elem_mem {X x : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  VECTSP_1.elem_mem hne hx

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  VECTSP_1.mem_elem hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := VECTSP_1.zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := VECTSP_1.one_isReal

private theorem real_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := zero_isReal
  exact (XBOOLE_0.empty_iff _).mp (h ▸ h0)

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    change (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u})
    exact (TARSKI.def1 _ _).mpr rfl
  exact (XBOOLE_0.empty_iff _).mp (h ▸ hm)

private theorem r_add_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal]; exact ARYTM_0.th11 ha zero_isReal rfl

private theorem r_zero_add {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex ha)]
  exact r_add_zero ha

private theorem r_mul_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal]; exact ARYTM_0.th19 ha one_isReal rfl

private theorem r_one_mul {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex ha)]
  exact r_mul_one ha

private theorem r_mul_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  rw [XCMPLX_0.mul_real ha zero_isReal]; exact ARYTM_0.th12 ha zero_isReal rfl

private theorem funcs_mem_iff {A f : TarskiSet.{u}} :
    f ∈ FUNCT_2.Funcs A NUMBERS.REAL ↔ FUNCT_2.isFunctionOf f A NUMBERS.REAL := by
  constructor
  · intro hf
    rcases (FUNCT_2.def2 A NUMBERS.REAL f).mp hf with ⟨g, hfn, rfl, hdom, hrng⟩
    exact FUNCT_2.functionOf_of hfn hdom hrng
  · intro hf
    exact (FUNCT_2.def2 A NUMBERS.REAL f).mpr
      ⟨f, FUNCT_2.functionOf_isFunction hf, rfl,
       FUNCT_2.functionOf_dom_eq hf real_nonempty,
       RELSET_1.relationOf_valued hf.1.2⟩

private theorem funcs_apply_isReal {A f x : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hx : x ∈ A) :
    XREAL_0.isReal (FUNCT_1.apply f x) := by
  have hfn := funcs_mem_iff.mp hf
  have hdom := FUNCT_2.functionOf_dom_eq hfn real_nonempty
  have hy : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hfn).2).mpr ⟨x, hdom ▸ hx, rfl⟩
  exact RELSET_1.relationOf_valued hfn.1.2 _ hy

private theorem funcs_ext {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (h : ∀ x, x ∈ A → FUNCT_1.apply f x = FUNCT_1.apply g x) : f = g := by
  have hfn := funcs_mem_iff.mp hf
  have hgn := funcs_mem_iff.mp hg
  have hfd := FUNCT_2.functionOf_dom_eq hfn real_nonempty
  have hgd := FUNCT_2.functionOf_dom_eq hgn real_nonempty
  exact FUNCT_1.th2 (FUNCT_2.functionOf_isFunction hfn) (FUNCT_2.functionOf_isFunction hgn)
    (hfd.trans hgd.symm) (fun x hx => h x (hfd ▸ hx))

private theorem pair_mem_fst {A B p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product A B) : XTUPLE_0.fst p ∈ A := by
  rcases (ZFMISC_1.def2 A B p).mp hp with ⟨a, b, ha, _, rfl⟩
  rw [XTUPLE_0.fst_pair]; exact ha

private theorem pair_mem_snd {A B p : TarskiSet.{u}}
    (hp : p ∈ ZFMISC_1.product A B) : XTUPLE_0.snd p ∈ B := by
  rcases (ZFMISC_1.def2 A B p).mp hp with ⟨a, b, _, hb, rfl⟩
  rw [XTUPLE_0.snd_pair]; exact hb

private theorem real_isComplex {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.isComplex a :=
  XREAL_0.real_isComplex ha

-- ============================================================================
-- Pointwise operations on Funcs(A, REAL) (Def 1 - Def 5)
-- ============================================================================

theorem RealFuncAdd_exists (A : TarskiSet.{u}) :
    ∃ F, BINOP_1.isBinOp F (FUNCT_2.Funcs A NUMBERS.REAL) ∧
      ∀ f g, f ∈ FUNCT_2.Funcs A NUMBERS.REAL → g ∈ FUNCT_2.Funcs A NUMBERS.REAL →
        BINOP_1.apply2 F f g = FUNCOP_1.applied BINOP_2.addreal f g := by
  let S := FUNCT_2.Funcs A NUMBERS.REAL
  rcases FUNCT_1.sch_Lambda (ZFMISC_1.product S S)
    (fun p => FUNCOP_1.applied BINOP_2.addreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)) with
    ⟨F, hfn, hdom, happ⟩
  have hrng : RELAT_1.rng F ⊆ S := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rw [happ p hp]
    exact funcs_mem_iff.mpr (FUNCOP_1.applied_isFunctionOf real_nonempty BINOP_2.addreal_isBinOp
      (funcs_mem_iff.mp (pair_mem_fst hp)) (funcs_mem_iff.mp (pair_mem_snd hp)))
  refine ⟨F, FUNCT_2.functionOf_of hfn hdom hrng, fun f g hf hg => ?_⟩
  have hp : TARSKI.pair f g ∈ ZFMISC_1.product S S :=
    (ZFMISC_1.def2 S S _).mpr ⟨f, g, hf, hg, rfl⟩
  change FUNCT_1.apply F (TARSKI.pair f g) = _
  rw [happ _ hp]
  show FUNCOP_1.applied BINOP_2.addreal (XTUPLE_0.fst (TARSKI.pair f g))
    (XTUPLE_0.snd (TARSKI.pair f g)) = _
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `FUNCSDOM:def 1`: `RealFuncAdd(A)`, pointwise addition on `Funcs(A, REAL)`. -/
noncomputable def RealFuncAdd (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (RealFuncAdd_exists A)

theorem RealFuncAdd_isBinOp (A : TarskiSet.{u}) :
    BINOP_1.isBinOp (RealFuncAdd A) (FUNCT_2.Funcs A NUMBERS.REAL) :=
  (Classical.choose_spec (RealFuncAdd_exists A)).1

theorem def1 {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A) f g = FUNCOP_1.applied BINOP_2.addreal f g :=
  (Classical.choose_spec (RealFuncAdd_exists A)).2 f g hf hg

theorem RealFuncAdd_mem {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A) f g ∈ FUNCT_2.Funcs A NUMBERS.REAL := by
  rw [def1 hf hg]
  exact funcs_mem_iff.mpr (FUNCOP_1.applied_isFunctionOf real_nonempty BINOP_2.addreal_isBinOp
    (funcs_mem_iff.mp hf) (funcs_mem_iff.mp hg))

theorem RealFuncMult_exists (A : TarskiSet.{u}) :
    ∃ F, BINOP_1.isBinOp F (FUNCT_2.Funcs A NUMBERS.REAL) ∧
      ∀ f g, f ∈ FUNCT_2.Funcs A NUMBERS.REAL → g ∈ FUNCT_2.Funcs A NUMBERS.REAL →
        BINOP_1.apply2 F f g = FUNCOP_1.applied BINOP_2.multreal f g := by
  let S := FUNCT_2.Funcs A NUMBERS.REAL
  rcases FUNCT_1.sch_Lambda (ZFMISC_1.product S S)
    (fun p => FUNCOP_1.applied BINOP_2.multreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)) with
    ⟨F, hfn, hdom, happ⟩
  have hrng : RELAT_1.rng F ⊆ S := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rw [happ p hp]
    exact funcs_mem_iff.mpr (FUNCOP_1.applied_isFunctionOf real_nonempty BINOP_2.multreal_isBinOp
      (funcs_mem_iff.mp (pair_mem_fst hp)) (funcs_mem_iff.mp (pair_mem_snd hp)))
  refine ⟨F, FUNCT_2.functionOf_of hfn hdom hrng, fun f g hf hg => ?_⟩
  have hp : TARSKI.pair f g ∈ ZFMISC_1.product S S :=
    (ZFMISC_1.def2 S S _).mpr ⟨f, g, hf, hg, rfl⟩
  change FUNCT_1.apply F (TARSKI.pair f g) = _
  rw [happ _ hp]
  show FUNCOP_1.applied BINOP_2.multreal (XTUPLE_0.fst (TARSKI.pair f g))
    (XTUPLE_0.snd (TARSKI.pair f g)) = _
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `FUNCSDOM:def 2`: `RealFuncMult(A)`, pointwise multiplication on `Funcs(A, REAL)`. -/
noncomputable def RealFuncMult (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (RealFuncMult_exists A)

theorem RealFuncMult_isBinOp (A : TarskiSet.{u}) :
    BINOP_1.isBinOp (RealFuncMult A) (FUNCT_2.Funcs A NUMBERS.REAL) :=
  (Classical.choose_spec (RealFuncMult_exists A)).1

theorem def2 {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncMult A) f g = FUNCOP_1.applied BINOP_2.multreal f g :=
  (Classical.choose_spec (RealFuncMult_exists A)).2 f g hf hg

theorem RealFuncMult_mem {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncMult A) f g ∈ FUNCT_2.Funcs A NUMBERS.REAL := by
  rw [def2 hf hg]
  exact funcs_mem_iff.mpr (FUNCOP_1.applied_isFunctionOf real_nonempty BINOP_2.multreal_isBinOp
    (funcs_mem_iff.mp hf) (funcs_mem_iff.mp hg))

theorem RealFuncExtMult_exists (A : TarskiSet.{u}) :
    ∃ F, FUNCT_2.isFunctionOf F (ZFMISC_1.product NUMBERS.REAL (FUNCT_2.Funcs A NUMBERS.REAL))
        (FUNCT_2.Funcs A NUMBERS.REAL) ∧
      ∀ a f, XREAL_0.isReal a → f ∈ FUNCT_2.Funcs A NUMBERS.REAL →
        BINOP_1.apply2 F a f = FUNCOP_1.appliedLeft BINOP_2.multreal a f := by
  let S := FUNCT_2.Funcs A NUMBERS.REAL
  rcases FUNCT_1.sch_Lambda (ZFMISC_1.product NUMBERS.REAL S)
    (fun p => FUNCOP_1.appliedLeft BINOP_2.multreal (XTUPLE_0.fst p) (XTUPLE_0.snd p)) with
    ⟨F, hfn, hdom, happ⟩
  have hrng : RELAT_1.rng F ⊆ S := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rw [happ p hp]
    exact funcs_mem_iff.mpr (FUNCOP_1.appliedLeft_isFunctionOf real_nonempty BINOP_2.multreal_isBinOp
      (funcs_mem_iff.mp (pair_mem_snd hp)) (mem_elem (pair_mem_fst hp)))
  refine ⟨F, FUNCT_2.functionOf_of hfn hdom hrng, fun a f ha hf => ?_⟩
  have hp : TARSKI.pair a f ∈ ZFMISC_1.product NUMBERS.REAL S :=
    (ZFMISC_1.def2 NUMBERS.REAL S _).mpr ⟨a, f, ha, hf, rfl⟩
  change FUNCT_1.apply F (TARSKI.pair a f) = _
  rw [happ _ hp]
  show FUNCOP_1.appliedLeft BINOP_2.multreal (XTUPLE_0.fst (TARSKI.pair a f))
    (XTUPLE_0.snd (TARSKI.pair a f)) = _
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `FUNCSDOM:def 3`: `RealFuncExtMult(A)`, scalar multiplication on `Funcs(A, REAL)`. -/
noncomputable def RealFuncExtMult (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (RealFuncExtMult_exists A)

theorem RealFuncExtMult_isFunctionOf (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RealFuncExtMult A)
      (ZFMISC_1.product NUMBERS.REAL (FUNCT_2.Funcs A NUMBERS.REAL))
      (FUNCT_2.Funcs A NUMBERS.REAL) :=
  (Classical.choose_spec (RealFuncExtMult_exists A)).1

theorem def3 {A a f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncExtMult A) a f = FUNCOP_1.appliedLeft BINOP_2.multreal a f :=
  (Classical.choose_spec (RealFuncExtMult_exists A)).2 a f ha hf

theorem RealFuncExtMult_mem {A a f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncExtMult A) a f ∈ FUNCT_2.Funcs A NUMBERS.REAL := by
  rw [def3 ha hf]
  exact funcs_mem_iff.mpr (FUNCOP_1.appliedLeft_isFunctionOf real_nonempty BINOP_2.multreal_isBinOp
    (funcs_mem_iff.mp hf) (mem_elem ha))

/-- Mizar `FUNCSDOM:def 4`: `RealFuncZero A = A --> 0`. -/
noncomputable def RealFuncZero (A : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo A (∅ : TarskiSet.{u})

theorem RealFuncZero_mem (A : TarskiSet.{u}) :
    RealFuncZero A ∈ FUNCT_2.Funcs A NUMBERS.REAL :=
  funcs_mem_iff.mpr (FUNCOP_1.mapsTo_isFunctionOf_element real_nonempty (mem_elem zero_isReal))

theorem RealFuncZero_isElement (A : TarskiSet.{u}) :
    SUBSET_1.isElement (RealFuncZero A) (FUNCT_2.Funcs A NUMBERS.REAL) :=
  mem_elem (RealFuncZero_mem A)

theorem Funcs_REAL_nonempty (A : TarskiSet.{u}) :
    FUNCT_2.Funcs A NUMBERS.REAL ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ RealFuncZero_mem A)

/-- Mizar `FUNCSDOM:def 5`: `RealFuncUnit A = A --> 1`. -/
noncomputable def RealFuncUnit (A : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCOP_1.mapsTo A FUNCT_3.one

theorem RealFuncUnit_mem (A : TarskiSet.{u}) :
    RealFuncUnit A ∈ FUNCT_2.Funcs A NUMBERS.REAL :=
  funcs_mem_iff.mpr (FUNCOP_1.mapsTo_isFunctionOf_element real_nonempty (mem_elem one_isReal))

theorem RealFuncUnit_isElement (A : TarskiSet.{u}) :
    SUBSET_1.isElement (RealFuncUnit A) (FUNCT_2.Funcs A NUMBERS.REAL) :=
  mem_elem (RealFuncUnit_mem A)

-- ============================================================================
-- Pointwise evaluation and algebraic laws (Th1 - Th16)
-- ============================================================================

private theorem add_apply {A f g x : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hx : x ∈ A) :
    FUNCT_1.apply (BINOP_1.apply2 (RealFuncAdd A) f g) x =
      FUNCT_1.apply f x +ᶜ FUNCT_1.apply g x := by
  have hA : A ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hx)
  rw [def1 hf hg,
      FUNCOP_1.th37 real_nonempty hA BINOP_2.addreal_isBinOp
        (funcs_mem_iff.mp hf) (funcs_mem_iff.mp hg) hx,
      BINOP_2.def9 (funcs_apply_isReal hf hx) (funcs_apply_isReal hg hx)]

private theorem mult_apply {A f g x : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hx : x ∈ A) :
    FUNCT_1.apply (BINOP_1.apply2 (RealFuncMult A) f g) x =
      FUNCT_1.apply f x *ᶜ FUNCT_1.apply g x := by
  have hA : A ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hx)
  rw [def2 hf hg,
      FUNCOP_1.th37 real_nonempty hA BINOP_2.multreal_isBinOp
        (funcs_mem_iff.mp hf) (funcs_mem_iff.mp hg) hx,
      BINOP_2.def11 (funcs_apply_isReal hf hx) (funcs_apply_isReal hg hx)]

private theorem extMult_apply {A a f x : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hx : x ∈ A) :
    FUNCT_1.apply (BINOP_1.apply2 (RealFuncExtMult A) a f) x =
      a *ᶜ FUNCT_1.apply f x := by
  have hA : A ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hx)
  rw [def3 ha hf,
      FUNCOP_1.th53 real_nonempty hA BINOP_2.multreal_isBinOp
        (funcs_mem_iff.mp hf) (mem_elem ha) hx,
      BINOP_2.def11 ha (funcs_apply_isReal hf hx)]

/-- Mizar `FUNCSDOM:1`: `h = (RealFuncAdd A).(f, g) ↔ ∀ x ∈ A, h.x = f.x + g.x`. -/
theorem th1 {A f g h : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    h = BINOP_1.apply2 (RealFuncAdd A) f g ↔
      ∀ x, x ∈ A → FUNCT_1.apply h x = FUNCT_1.apply f x +ᶜ FUNCT_1.apply g x :=
  ⟨fun heq _x hx => heq ▸ add_apply hf hg hx,
   fun hall => funcs_ext hh (RealFuncAdd_mem hf hg) (fun x hx => (hall x hx).trans (add_apply hf hg hx).symm)⟩

/-- Mizar `FUNCSDOM:2`: `h = (RealFuncMult A).(f, g) ↔ ∀ x ∈ A, h.x = f.x * g.x`. -/
theorem th2 {A f g h : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    h = BINOP_1.apply2 (RealFuncMult A) f g ↔
      ∀ x, x ∈ A → FUNCT_1.apply h x = FUNCT_1.apply f x *ᶜ FUNCT_1.apply g x :=
  ⟨fun heq _x hx => heq ▸ mult_apply hf hg hx,
   fun hall => funcs_ext hh (RealFuncMult_mem hf hg) (fun x hx => (hall x hx).trans (mult_apply hf hg hx).symm)⟩

/-- Mizar `FUNCSDOM:3`: `RealFuncZero(A) ≠ RealFuncUnit(A)` (for non-empty `A`). -/
theorem th3 {A : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u})) :
    RealFuncZero A ≠ RealFuncUnit A := by
  intro h
  rcases XBOOLE_0.th7 hA with ⟨x, hx⟩
  have h0 : FUNCT_1.apply (RealFuncZero A) x = (∅ : TarskiSet.{u}) := FUNCOP_1.th7 hx
  have h1 : FUNCT_1.apply (RealFuncUnit A) x = FUNCT_3.one := FUNCOP_1.th7 hx
  exact one_ne_zero (h1.symm.trans ((congrArg (fun f => FUNCT_1.apply f x) h.symm).trans h0))

/-- Mizar `FUNCSDOM:4`: `h = (RealFuncExtMult A).(a, f) ↔ ∀ x ∈ A, h.x = a * f.x`. -/
theorem th4 {A a f h : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    h = BINOP_1.apply2 (RealFuncExtMult A) a f ↔
      ∀ x, x ∈ A → FUNCT_1.apply h x = a *ᶜ FUNCT_1.apply f x :=
  ⟨fun heq _x hx => heq ▸ extMult_apply ha hf hx,
   fun hall => funcs_ext hh (RealFuncExtMult_mem ha hf)
     (fun x hx => (hall x hx).trans (extMult_apply ha hf hx).symm)⟩

/-- Mizar `FUNCSDOM:5`: commutativity of `RealFuncAdd A`. -/
theorem th5 {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A) f g = BINOP_1.apply2 (RealFuncAdd A) g f :=
  funcs_ext (RealFuncAdd_mem hf hg) (RealFuncAdd_mem hg hf) fun x hx => by
    rw [add_apply hf hg hx, add_apply hg hf hx]
    exact XCMPLX_0.add_comm (real_isComplex (funcs_apply_isReal hf hx))
      (real_isComplex (funcs_apply_isReal hg hx))

/-- Mizar `FUNCSDOM:6`: associativity of `RealFuncAdd A`. -/
theorem th6 {A f g h : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A) f (BINOP_1.apply2 (RealFuncAdd A) g h) =
    BINOP_1.apply2 (RealFuncAdd A) (BINOP_1.apply2 (RealFuncAdd A) f g) h :=
  funcs_ext (RealFuncAdd_mem hf (RealFuncAdd_mem hg hh))
    (RealFuncAdd_mem (RealFuncAdd_mem hf hg) hh) fun x hx => by
    rw [add_apply hf (RealFuncAdd_mem hg hh) hx, add_apply hg hh hx,
        add_apply (RealFuncAdd_mem hf hg) hh hx, add_apply hf hg hx]
    exact XCMPLX_1.th1 (real_isComplex (funcs_apply_isReal hf hx))
      (real_isComplex (funcs_apply_isReal hg hx))
      (real_isComplex (funcs_apply_isReal hh hx))

/-- Mizar `FUNCSDOM:7`: commutativity of `RealFuncMult A`. -/
theorem th7 {A f g : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncMult A) f g = BINOP_1.apply2 (RealFuncMult A) g f :=
  funcs_ext (RealFuncMult_mem hf hg) (RealFuncMult_mem hg hf) fun x hx => by
    rw [mult_apply hf hg hx, mult_apply hg hf hx]
    exact XCMPLX_0.mul_comm (real_isComplex (funcs_apply_isReal hf hx))
      (real_isComplex (funcs_apply_isReal hg hx))

/-- Mizar `FUNCSDOM:8`: associativity of `RealFuncMult A`. -/
theorem th8 {A f g h : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncMult A) f (BINOP_1.apply2 (RealFuncMult A) g h) =
    BINOP_1.apply2 (RealFuncMult A) (BINOP_1.apply2 (RealFuncMult A) f g) h :=
  funcs_ext (RealFuncMult_mem hf (RealFuncMult_mem hg hh))
    (RealFuncMult_mem (RealFuncMult_mem hf hg) hh) fun x hx => by
    rw [mult_apply hf (RealFuncMult_mem hg hh) hx, mult_apply hg hh hx,
        mult_apply (RealFuncMult_mem hf hg) hh hx, mult_apply hf hg hx]
    exact XCMPLX_1.th4 (real_isComplex (funcs_apply_isReal hf hx))
      (real_isComplex (funcs_apply_isReal hg hx))
      (real_isComplex (funcs_apply_isReal hh hx))

/-- Mizar `FUNCSDOM:9`: `(RealFuncMult A).(RealFuncUnit A, f) = f`. -/
theorem th9 {A f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncMult A) (RealFuncUnit A) f = f :=
  funcs_ext (RealFuncMult_mem (RealFuncUnit_mem A) hf) hf fun x hx => by
    rw [mult_apply (RealFuncUnit_mem A) hf hx]
    have h1 : FUNCT_1.apply (RealFuncUnit A) x = FUNCT_3.one := FUNCOP_1.th7 hx
    rw [h1]
    exact r_one_mul (funcs_apply_isReal hf hx)

/-- Mizar `FUNCSDOM:10`: `(RealFuncAdd A).(RealFuncZero A, f) = f`. -/
theorem th10 {A f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A) (RealFuncZero A) f = f :=
  funcs_ext (RealFuncAdd_mem (RealFuncZero_mem A) hf) hf fun x hx => by
    rw [add_apply (RealFuncZero_mem A) hf hx]
    have h0 : FUNCT_1.apply (RealFuncZero A) x = (∅ : TarskiSet.{u}) := FUNCOP_1.th7 hx
    rw [h0]
    exact r_zero_add (funcs_apply_isReal hf hx)

/-- Mizar `FUNCSDOM:11`: `(RealFuncAdd A).(f, (RealFuncExtMult A).(-1, f)) = RealFuncZero A`. -/
theorem th11 {A f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A) f (BINOP_1.apply2 (RealFuncExtMult A) (-ᶜ FUNCT_3.one) f) =
      RealFuncZero A := by
  have hm1 : XREAL_0.isReal (-ᶜ FUNCT_3.one) := XREAL_0.neg_isReal one_isReal
  refine funcs_ext (RealFuncAdd_mem hf (RealFuncExtMult_mem hm1 hf)) (RealFuncZero_mem A) fun x hx => ?_
  rw [add_apply hf (RealFuncExtMult_mem hm1 hf) hx, extMult_apply hm1 hf hx]
  have h0 : FUNCT_1.apply (RealFuncZero A) x = (∅ : TarskiSet.{u}) := FUNCOP_1.th7 hx
  rw [h0]
  have hfx := real_isComplex (funcs_apply_isReal hf hx)
  rw [XCMPLX_1.th179 hfx]
  exact XCMPLX_0.def6 hfx

/-- Mizar `FUNCSDOM:12`: `(RealFuncExtMult A).(1, f) = f`. -/
theorem th12 {A f : TarskiSet.{u}} (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncExtMult A) FUNCT_3.one f = f :=
  funcs_ext (RealFuncExtMult_mem one_isReal hf) hf fun x hx => by
    rw [extMult_apply one_isReal hf hx]
    exact r_one_mul (funcs_apply_isReal hf hx)

/-- Mizar `FUNCSDOM:13`: `a * (b * f) = (a * b) * f`. -/
theorem th13 {A a b f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncExtMult A) a (BINOP_1.apply2 (RealFuncExtMult A) b f) =
    BINOP_1.apply2 (RealFuncExtMult A) (a *ᶜ b) f :=
  funcs_ext (RealFuncExtMult_mem ha (RealFuncExtMult_mem hb hf))
    (RealFuncExtMult_mem (XREAL_0.mul_isReal ha hb) hf) fun x hx => by
    rw [extMult_apply ha (RealFuncExtMult_mem hb hf) hx, extMult_apply hb hf hx,
        extMult_apply (XREAL_0.mul_isReal ha hb) hf hx]
    exact XCMPLX_1.th4 (real_isComplex ha) (real_isComplex hb)
      (real_isComplex (funcs_apply_isReal hf hx))

/-- Mizar `FUNCSDOM:14`: `(a * f) + (b * f) = (a + b) * f`. -/
theorem th14 {A a b f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A)
      (BINOP_1.apply2 (RealFuncExtMult A) a f)
      (BINOP_1.apply2 (RealFuncExtMult A) b f) =
    BINOP_1.apply2 (RealFuncExtMult A) (a +ᶜ b) f :=
  funcs_ext (RealFuncAdd_mem (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem hb hf))
    (RealFuncExtMult_mem (XREAL_0.add_isReal ha hb) hf) fun x hx => by
    rw [add_apply (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem hb hf) hx,
        extMult_apply ha hf hx, extMult_apply hb hf hx,
        extMult_apply (XREAL_0.add_isReal ha hb) hf hx]
    have hfx := real_isComplex (funcs_apply_isReal hf hx)
    have hac := real_isComplex ha
    have hbc := real_isComplex hb
    rw [XCMPLX_0.mul_comm (XCMPLX_0.add_isComplex hac hbc) hfx,
        XCMPLX_1.th8 hfx hac hbc,
        XCMPLX_0.mul_comm hfx hac, XCMPLX_0.mul_comm hfx hbc]

private theorem lm2 {A a f g : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncAdd A)
      (BINOP_1.apply2 (RealFuncExtMult A) a f)
      (BINOP_1.apply2 (RealFuncExtMult A) a g) =
    BINOP_1.apply2 (RealFuncExtMult A) a (BINOP_1.apply2 (RealFuncAdd A) f g) :=
  funcs_ext (RealFuncAdd_mem (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem ha hg))
    (RealFuncExtMult_mem ha (RealFuncAdd_mem hf hg)) fun x hx => by
    rw [add_apply (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem ha hg) hx,
        extMult_apply ha hf hx, extMult_apply ha hg hx,
        extMult_apply ha (RealFuncAdd_mem hf hg) hx, add_apply hf hg hx]
    exact (XCMPLX_1.th8 (real_isComplex ha)
      (real_isComplex (funcs_apply_isReal hf hx))
      (real_isComplex (funcs_apply_isReal hg hx))).symm

/-- Mizar `FUNCSDOM:15`: `f * (g + h) = (f * g) + (f * h)`. -/
theorem th15 {A f g h : TarskiSet.{u}}
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncMult A) f (BINOP_1.apply2 (RealFuncAdd A) g h) =
    BINOP_1.apply2 (RealFuncAdd A)
      (BINOP_1.apply2 (RealFuncMult A) f g)
      (BINOP_1.apply2 (RealFuncMult A) f h) :=
  funcs_ext (RealFuncMult_mem hf (RealFuncAdd_mem hg hh))
    (RealFuncAdd_mem (RealFuncMult_mem hf hg) (RealFuncMult_mem hf hh)) fun x hx => by
    rw [mult_apply hf (RealFuncAdd_mem hg hh) hx, add_apply hg hh hx,
        add_apply (RealFuncMult_mem hf hg) (RealFuncMult_mem hf hh) hx,
        mult_apply hf hg hx, mult_apply hf hh hx]
    exact XCMPLX_1.th8 (real_isComplex (funcs_apply_isReal hf hx))
      (real_isComplex (funcs_apply_isReal hg hx))
      (real_isComplex (funcs_apply_isReal hh hx))

/-- Mizar `FUNCSDOM:16`: `(a * f) * g = a * (f * g)`. -/
theorem th16 {A a f g : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    BINOP_1.apply2 (RealFuncMult A) (BINOP_1.apply2 (RealFuncExtMult A) a f) g =
    BINOP_1.apply2 (RealFuncExtMult A) a (BINOP_1.apply2 (RealFuncMult A) f g) :=
  funcs_ext (RealFuncMult_mem (RealFuncExtMult_mem ha hf) hg)
    (RealFuncExtMult_mem ha (RealFuncMult_mem hf hg)) fun x hx => by
    rw [mult_apply (RealFuncExtMult_mem ha hf) hg hx, extMult_apply ha hf hx,
        extMult_apply ha (RealFuncMult_mem hf hg) hx, mult_apply hf hg hx]
    exact (XCMPLX_1.th4 (real_isComplex ha)
      (real_isComplex (funcs_apply_isReal hf hx))
      (real_isComplex (funcs_apply_isReal hg hx))).symm

-- ============================================================================
-- Two-point basis functions (Th17 - Th22)
-- ============================================================================

/-- Mizar `FUNCSDOM:17`: existence of indicator functions `f` (1 at `x1`, 0 elsewhere) and `g` (0 at `x1`, 1 elsewhere). -/
theorem th17 (A x1 : TarskiSet.{u}) :
    ∃ f g, f ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧ g ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧
      (∀ z, z ∈ A → (z = x1 → FUNCT_1.apply f z = FUNCT_3.one) ∧
                    (z ≠ x1 → FUNCT_1.apply f z = (∅ : TarskiSet.{u}))) ∧
      (∀ z, z ∈ A → (z = x1 → FUNCT_1.apply g z = (∅ : TarskiSet.{u})) ∧
                    (z ≠ x1 → FUNCT_1.apply g z = FUNCT_3.one)) := by
  let Ff : TarskiSet.{u} → TarskiSet.{u} := fun z =>
    have := Classical.propDecidable (z = x1)
    if z = x1 then FUNCT_3.one else (∅ : TarskiSet.{u})
  let Fg : TarskiSet.{u} → TarskiSet.{u} := fun z =>
    have := Classical.propDecidable (z = x1)
    if z = x1 then (∅ : TarskiSet.{u}) else FUNCT_3.one
  rcases FUNCT_1.sch_Lambda A Ff with ⟨f, hfn, hdomf, happf⟩
  rcases FUNCT_1.sch_Lambda A Fg with ⟨g, hgn, hdomg, happg⟩
  have hrngf : RELAT_1.rng f ⊆ NUMBERS.REAL := by
    intro y hy
    rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨z, hz, rfl⟩
    rw [hdomf] at hz; rw [happf z hz]
    dsimp only [Ff]
    by_cases h : z = x1
    · rw [ite_eq_left h]; exact one_isReal
    · rw [ite_eq_right h]; exact zero_isReal
  have hrngg : RELAT_1.rng g ⊆ NUMBERS.REAL := by
    intro y hy
    rcases (FUNCT_1.def3 hgn.2).mp hy with ⟨z, hz, rfl⟩
    rw [hdomg] at hz; rw [happg z hz]
    dsimp only [Fg]
    by_cases h : z = x1
    · rw [ite_eq_left h]; exact zero_isReal
    · rw [ite_eq_right h]; exact one_isReal
  refine ⟨f, g, funcs_mem_iff.mpr (FUNCT_2.functionOf_of hfn hdomf hrngf),
    funcs_mem_iff.mpr (FUNCT_2.functionOf_of hgn hdomg hrngg),
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [happf z hz]
    dsimp only [Ff]
    exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩
  · rw [happg z hz]
    dsimp only [Fg]
    exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩

/-- Mizar `FUNCSDOM:18`: linear independence of the indicator pair `(f, g)`. -/
theorem th18 {A x1 x2 f g : TarskiSet.{u}}
    (hx1 : x1 ∈ A) (hx2 : x2 ∈ A) (hne : x1 ≠ x2)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hfs : ∀ z, z ∈ A → (z = x1 → FUNCT_1.apply f z = FUNCT_3.one) ∧
                        (z ≠ x1 → FUNCT_1.apply f z = (∅ : TarskiSet.{u})))
    (hgs : ∀ z, z ∈ A → (z = x1 → FUNCT_1.apply g z = (∅ : TarskiSet.{u})) ∧
                        (z ≠ x1 → FUNCT_1.apply g z = FUNCT_3.one))
    {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h0 : BINOP_1.apply2 (RealFuncAdd A)
            (BINOP_1.apply2 (RealFuncExtMult A) a f)
            (BINOP_1.apply2 (RealFuncExtMult A) b g) = RealFuncZero A) :
    a = (∅ : TarskiSet.{u}) ∧ b = (∅ : TarskiSet.{u}) := by
  have hev1 : FUNCT_1.apply (BINOP_1.apply2 (RealFuncAdd A)
      (BINOP_1.apply2 (RealFuncExtMult A) a f)
      (BINOP_1.apply2 (RealFuncExtMult A) b g)) x1 = (∅ : TarskiSet.{u}) := by
    rw [h0]; exact FUNCOP_1.th7 hx1
  have hev2 : FUNCT_1.apply (BINOP_1.apply2 (RealFuncAdd A)
      (BINOP_1.apply2 (RealFuncExtMult A) a f)
      (BINOP_1.apply2 (RealFuncExtMult A) b g)) x2 = (∅ : TarskiSet.{u}) := by
    rw [h0]; exact FUNCOP_1.th7 hx2
  rw [add_apply (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem hb hg) hx1,
      extMult_apply ha hf hx1, extMult_apply hb hg hx1,
      (hfs x1 hx1).1 rfl, (hgs x1 hx1).1 rfl,
      r_mul_one ha, r_mul_zero hb,
      r_add_zero ha] at hev1
  rw [add_apply (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem hb hg) hx2,
      extMult_apply ha hf hx2, extMult_apply hb hg hx2,
      (hfs x2 hx2).2 hne.symm, (hgs x2 hx2).2 hne.symm,
      r_mul_zero ha, r_mul_one hb,
      r_zero_add hb] at hev2
  exact ⟨hev1, hev2⟩

/-- Mizar `FUNCSDOM:19`: if `A` has two distinct points, `Funcs(A, REAL)` has two linearly independent functions. -/
theorem th19 {A x1 x2 : TarskiSet.{u}} (hx1 : x1 ∈ A) (hx2 : x2 ∈ A) (hne : x1 ≠ x2) :
    ∃ f g, f ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧ g ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧
      ∀ a b, XREAL_0.isReal a → XREAL_0.isReal b →
        BINOP_1.apply2 (RealFuncAdd A)
          (BINOP_1.apply2 (RealFuncExtMult A) a f)
          (BINOP_1.apply2 (RealFuncExtMult A) b g) = RealFuncZero A →
        a = (∅ : TarskiSet.{u}) ∧ b = (∅ : TarskiSet.{u}) := by
  rcases th17 A x1 with ⟨f, g, hf, hg, hfs, hgs⟩
  exact ⟨f, g, hf, hg, fun a b ha hb h0 => th18 hx1 hx2 hne hf hg hfs hgs ha hb h0⟩

/-- Mizar `FUNCSDOM:20`: when `A = {x1, x2}` (`x1 ≠ x2`), the indicator pair `(f, g)` spans `Funcs(A, REAL)`. -/
theorem th20 {A x1 x2 f g : TarskiSet.{u}}
    (hA : A = TARSKI.upair x1 x2) (hne : x1 ≠ x2)
    (hf : f ∈ FUNCT_2.Funcs A NUMBERS.REAL) (hg : g ∈ FUNCT_2.Funcs A NUMBERS.REAL)
    (hfs : ∀ z, z ∈ A → (z = x1 → FUNCT_1.apply f z = FUNCT_3.one) ∧
                        (z ≠ x1 → FUNCT_1.apply f z = (∅ : TarskiSet.{u})))
    (hgs : ∀ z, z ∈ A → (z = x1 → FUNCT_1.apply g z = (∅ : TarskiSet.{u})) ∧
                        (z ≠ x1 → FUNCT_1.apply g z = FUNCT_3.one))
    {h : TarskiSet.{u}} (hh : h ∈ FUNCT_2.Funcs A NUMBERS.REAL) :
    ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
      h = BINOP_1.apply2 (RealFuncAdd A)
            (BINOP_1.apply2 (RealFuncExtMult A) a f)
            (BINOP_1.apply2 (RealFuncExtMult A) b g) := by
  have hx1 : x1 ∈ A := hA ▸ (TARSKI.def2 x1 x2 x1).mpr (Or.inl rfl)
  have hx2 : x2 ∈ A := hA ▸ (TARSKI.def2 x1 x2 x2).mpr (Or.inr rfl)
  let a := FUNCT_1.apply h x1
  let b := FUNCT_1.apply h x2
  have ha : XREAL_0.isReal a := funcs_apply_isReal hh hx1
  have hb : XREAL_0.isReal b := funcs_apply_isReal hh hx2
  refine ⟨a, b, ha, hb, funcs_ext hh (RealFuncAdd_mem (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem hb hg)) fun z hz => ?_⟩
  rw [add_apply (RealFuncExtMult_mem ha hf) (RealFuncExtMult_mem hb hg) hz,
      extMult_apply ha hf hz, extMult_apply hb hg hz]
  rcases (TARSKI.def2 x1 x2 z).mp (hA ▸ hz) with rfl | rfl
  · rw [(hfs z hz).1 rfl, (hgs z hz).1 rfl,
        r_mul_one ha, r_mul_zero hb,
        r_add_zero ha]
  · rw [(hfs z hz).2 hne.symm, (hgs z hz).2 hne.symm,
        r_mul_zero ha, r_mul_one hb,
        r_zero_add hb]

/-- Mizar `FUNCSDOM:21`: existence of a 2-element spanning pair on `{x1, x2}`. -/
theorem th21 {A x1 x2 : TarskiSet.{u}} (hA : A = TARSKI.upair x1 x2) (hne : x1 ≠ x2) :
    ∃ f g, f ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧ g ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧
      ∀ h, h ∈ FUNCT_2.Funcs A NUMBERS.REAL →
        ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
          h = BINOP_1.apply2 (RealFuncAdd A)
                (BINOP_1.apply2 (RealFuncExtMult A) a f)
                (BINOP_1.apply2 (RealFuncExtMult A) b g) := by
  rcases th17 A x1 with ⟨f, g, hf, hg, hfs, hgs⟩
  exact ⟨f, g, hf, hg, fun h hh => th20 hA hne hf hg hfs hgs hh⟩

/-- Mizar `FUNCSDOM:22`: existence of a 2-element basis on `{x1, x2}`. -/
theorem th22 {A x1 x2 : TarskiSet.{u}} (hA : A = TARSKI.upair x1 x2) (hne : x1 ≠ x2) :
    ∃ f g, f ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧ g ∈ FUNCT_2.Funcs A NUMBERS.REAL ∧
      (∀ a b, XREAL_0.isReal a → XREAL_0.isReal b →
        BINOP_1.apply2 (RealFuncAdd A)
          (BINOP_1.apply2 (RealFuncExtMult A) a f)
          (BINOP_1.apply2 (RealFuncExtMult A) b g) = RealFuncZero A →
        a = (∅ : TarskiSet.{u}) ∧ b = (∅ : TarskiSet.{u})) ∧
      (∀ h, h ∈ FUNCT_2.Funcs A NUMBERS.REAL →
        ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
          h = BINOP_1.apply2 (RealFuncAdd A)
                (BINOP_1.apply2 (RealFuncExtMult A) a f)
                (BINOP_1.apply2 (RealFuncExtMult A) b g)) := by
  have hx1 : x1 ∈ A := hA ▸ (TARSKI.def2 x1 x2 x1).mpr (Or.inl rfl)
  have hx2 : x2 ∈ A := hA ▸ (TARSKI.def2 x1 x2 x2).mpr (Or.inr rfl)
  rcases th17 A x1 with ⟨f, g, hf, hg, hfs, hgs⟩
  exact ⟨f, g, hf, hg,
    fun a b ha hb h0 => th18 hx1 hx2 hne hf hg hfs hgs ha hb h0,
    fun h hh => th20 hA hne hf hg hfs hgs hh⟩

-- ============================================================================
-- RealVectSpace(A) (Def 6 & Th23)
-- ============================================================================

/-- Mizar `FUNCSDOM:def 6`: `RealVectSpace(A) = RLSStruct (# Funcs(A, REAL), RealFuncZero A, RealFuncAdd A, RealFuncExtMult A #)`. -/
noncomputable def RealVectSpace (A : TarskiSet.{u}) : RLVECT_1.RLSStruct.{u} :=
  { carrier := FUNCT_2.Funcs A NUMBERS.REAL
    ZeroF := RealFuncZero A
    zeroF_elem := RealFuncZero_isElement A
    addF := RealFuncAdd A
    addF_binOp := RealFuncAdd_isBinOp A
    Mult := RealFuncExtMult A
    Mult_isFunctionOf := RealFuncExtMult_isFunctionOf A }

theorem RealVectSpace_isRealLinearSpace (A : TarskiSet.{u}) :
    RLVECT_1.isRealLinearSpace (RealVectSpace A) := by
  have hne := Funcs_REAL_nonempty A
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact th5 (elem_mem hne hx) (elem_mem hne hy)
  · intro x y z hx hy hz
    exact (th6 (elem_mem hne hx) (elem_mem hne hy) (elem_mem hne hz)).symm
  · intro x hx
    exact (th5 (elem_mem hne hx) (RealFuncZero_mem A)).trans (th10 (elem_mem hne hx))
  · intro x hx
    have hx' := elem_mem hne hx
    have hm1 := XREAL_0.neg_isReal one_isReal
    exact ⟨BINOP_1.apply2 (RealFuncExtMult A) (-ᶜ FUNCT_3.one) x,
      mem_elem (RealFuncExtMult_mem hm1 hx'), th11 hx'⟩
  · intro a u v ha hu hv
    exact (lm2 ha (elem_mem hne hu) (elem_mem hne hv)).symm
  · intro a b v ha hb hv
    exact (th14 ha hb (elem_mem hne hv)).symm
  · intro a b v ha hb hv
    exact (th13 ha hb (elem_mem hne hv)).symm
  · intro v hv
    exact th12 (elem_mem hne hv)

/-- Mizar `FUNCSDOM:23`: existence of a 2-dimensional real linear space. -/
theorem th23 :
    ∃ V : RLVECT_1.RLSStruct.{u}, RLVECT_1.isRealLinearSpace V ∧
      ∃ u v, u ∈ V.carrier ∧ v ∈ V.carrier ∧
        (∀ a b, XREAL_0.isReal a → XREAL_0.isReal b →
          ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u) (RLVECT_1.smul V b v) =
            STRUCT_0.zero V.toZeroStr →
          a = (∅ : TarskiSet.{u}) ∧ b = (∅ : TarskiSet.{u})) ∧
        (∀ w, w ∈ V.carrier →
          ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
            w = ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u) (RLVECT_1.smul V b v)) := by
  let A := TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one
  rcases th22 (rfl : A = TARSKI.upair (∅ : TarskiSet.{u}) FUNCT_3.one) one_ne_zero.symm with
    ⟨u, v, hu, hv, hind, hspan⟩
  exact ⟨RealVectSpace A, RealVectSpace_isRealLinearSpace A, u, v, hu, hv, hind, hspan⟩

-- ============================================================================
-- RRing(A) & Ring (Def 7, mode Ring & Th24 - Th26)
-- ============================================================================

/-- Mizar `FUNCSDOM:def 7`: `RRing(A) = doubleLoopStr (# Funcs(A, REAL), RealFuncAdd A, RealFuncMult A, RealFuncUnit A, RealFuncZero A #)`. -/
noncomputable def RRing (A : TarskiSet.{u}) : ALGSTR_0.DoubleLoopStr.{u} :=
  { carrier := FUNCT_2.Funcs A NUMBERS.REAL
    ZeroF := RealFuncZero A
    zeroF_elem := RealFuncZero_isElement A
    addF := RealFuncAdd A
    addF_binOp := RealFuncAdd_isBinOp A
    OneF := RealFuncUnit A
    oneF_elem := RealFuncUnit_isElement A
    multF := RealFuncMult A
    multF_binOp := RealFuncMult_isBinOp A }

/-- Mizar `FUNCSDOM:24`: `1.(RRing A) = RealFuncUnit A`. -/
theorem th24 (A : TarskiSet.{u}) :
    STRUCT_0.one (RRing A).toOneStr = RealFuncUnit A := rfl

/-- Mizar `FUNCSDOM:25`: ring axioms for elements of `RRing(A)`. -/
theorem th25 {A x y z : TarskiSet.{u}}
    (hx : x ∈ (RRing A).carrier) (hy : y ∈ (RRing A).carrier) (hz : z ∈ (RRing A).carrier) :
    ALGSTR_0.add (RRing A).toAddMagma x y = ALGSTR_0.add (RRing A).toAddMagma y x ∧
    ALGSTR_0.add (RRing A).toAddMagma (ALGSTR_0.add (RRing A).toAddMagma x y) z =
      ALGSTR_0.add (RRing A).toAddMagma x (ALGSTR_0.add (RRing A).toAddMagma y z) ∧
    ALGSTR_0.add (RRing A).toAddMagma x (STRUCT_0.zero (RRing A).toZeroStr) = x ∧
    (∃ t, t ∈ (RRing A).carrier ∧
      ALGSTR_0.add (RRing A).toAddMagma x t = STRUCT_0.zero (RRing A).toZeroStr) ∧
    ALGSTR_0.mul (RRing A).toMultMagma x y = ALGSTR_0.mul (RRing A).toMultMagma y x ∧
    ALGSTR_0.mul (RRing A).toMultMagma (ALGSTR_0.mul (RRing A).toMultMagma x y) z =
      ALGSTR_0.mul (RRing A).toMultMagma x (ALGSTR_0.mul (RRing A).toMultMagma y z) ∧
    ALGSTR_0.mul (RRing A).toMultMagma x (STRUCT_0.one (RRing A).toOneStr) = x ∧
    ALGSTR_0.mul (RRing A).toMultMagma (STRUCT_0.one (RRing A).toOneStr) x = x ∧
    ALGSTR_0.mul (RRing A).toMultMagma x (ALGSTR_0.add (RRing A).toAddMagma y z) =
      ALGSTR_0.add (RRing A).toAddMagma
        (ALGSTR_0.mul (RRing A).toMultMagma x y) (ALGSTR_0.mul (RRing A).toMultMagma x z) ∧
    ALGSTR_0.mul (RRing A).toMultMagma (ALGSTR_0.add (RRing A).toAddMagma y z) x =
      ALGSTR_0.add (RRing A).toAddMagma
        (ALGSTR_0.mul (RRing A).toMultMagma y x) (ALGSTR_0.mul (RRing A).toMultMagma z x) := by
  have hm1 := XREAL_0.neg_isReal one_isReal
  refine ⟨th5 hx hy, (th6 hx hy hz).symm,
    (th5 hx (RealFuncZero_mem A)).trans (th10 hx),
    ⟨BINOP_1.apply2 (RealFuncExtMult A) (-ᶜ FUNCT_3.one) x, RealFuncExtMult_mem hm1 hx, th11 hx⟩,
    th7 hx hy, (th8 hx hy hz).symm,
    (th7 hx (RealFuncUnit_mem A)).trans (th9 hx),
    th9 hx,
    th15 hx hy hz,
    ?_⟩
  calc BINOP_1.apply2 (RealFuncMult A) (BINOP_1.apply2 (RealFuncAdd A) y z) x
      = BINOP_1.apply2 (RealFuncMult A) x (BINOP_1.apply2 (RealFuncAdd A) y z) :=
          th7 (RealFuncAdd_mem hy hz) hx
    _ = BINOP_1.apply2 (RealFuncAdd A) (BINOP_1.apply2 (RealFuncMult A) x y)
          (BINOP_1.apply2 (RealFuncMult A) x z) := th15 hx hy hz
    _ = BINOP_1.apply2 (RealFuncAdd A) (BINOP_1.apply2 (RealFuncMult A) y x)
          (BINOP_1.apply2 (RealFuncMult A) z x) := by rw [th7 hx hy, th7 hx hz]

/-- Mizar `FUNCSDOM:mode 1`: `Ring` = Abelian, add-associative, right_zeroed, right_complementable,
associative, well-unital, distributive, non empty `doubleLoopStr`. -/
def isRing (R : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  R.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAbelian R.toAddMagma ∧
  RLVECT_1.isAddAssociative R.toAddMagma ∧
  RLVECT_1.isRightZeroed R.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable R.toAddLoopStr ∧
  GROUP_1.isAssociative R.toMultMagma ∧
  VECTSP_1.isWellUnital R.toMultLoopStr ∧
  VECTSP_1.isDistributive R

/-- Mizar `FUNCSDOM:26`: `RRing(A)` is a commutative Ring. -/
theorem th26 (A : TarskiSet.{u}) :
    GROUP_1.isCommutative (RRing A).toMultMagma ∧ isRing (RRing A) := by
  have hne := Funcs_REAL_nonempty A
  refine ⟨fun x y hx hy => th7 (elem_mem hne hx) (elem_mem hne hy),
    hne,
    fun x y hx hy => th5 (elem_mem hne hx) (elem_mem hne hy),
    fun x y z hx hy hz => (th6 (elem_mem hne hx) (elem_mem hne hy) (elem_mem hne hz)).symm,
    fun x hx => (th5 (elem_mem hne hx) (RealFuncZero_mem A)).trans (th10 (elem_mem hne hx)),
    fun x hx => by
      have hx' := elem_mem hne hx
      have hm1 := XREAL_0.neg_isReal one_isReal
      exact ⟨BINOP_1.apply2 (RealFuncExtMult A) (-ᶜ FUNCT_3.one) x,
        mem_elem (RealFuncExtMult_mem hm1 hx'), th11 hx'⟩,
    fun x y z hx hy hz => (th8 (elem_mem hne hx) (elem_mem hne hy) (elem_mem hne hz)).symm,
    fun x hx => ⟨(th7 (elem_mem hne hx) (RealFuncUnit_mem A)).trans (th9 (elem_mem hne hx)),
                 th9 (elem_mem hne hx)⟩,
    fun x y z hx hy hz => ?_⟩
  have h25 := th25 (elem_mem hne hx) (elem_mem hne hy) (elem_mem hne hz)
  exact ⟨h25.2.2.2.2.2.2.2.2.1, h25.2.2.2.2.2.2.2.2.2⟩

-- ============================================================================
-- AlgebraStr, RAlgebra(A), and Algebra (Struct 1, Def 8 - Def 9 & Th27)
-- ============================================================================

/-- Mizar `FUNCSDOM:struct 1`: `AlgebraStr` extending both `doubleLoopStr` and `RLSStruct`. -/
structure AlgebraStr.{u} extends ALGSTR_0.DoubleLoopStr.{u}, RLVECT_1.RLSStruct.{u}

/-- Mizar `FUNCSDOM:def 8`: `RAlgebra A = AlgebraStr (# Funcs(A, REAL), RealFuncMult A, RealFuncAdd A, RealFuncExtMult A, RealFuncUnit A, RealFuncZero A #)`. -/
noncomputable def RAlgebra (A : TarskiSet.{u}) : AlgebraStr.{u} :=
  { carrier := FUNCT_2.Funcs A NUMBERS.REAL
    ZeroF := RealFuncZero A
    zeroF_elem := RealFuncZero_isElement A
    addF := RealFuncAdd A
    addF_binOp := RealFuncAdd_isBinOp A
    OneF := RealFuncUnit A
    oneF_elem := RealFuncUnit_isElement A
    multF := RealFuncMult A
    multF_binOp := RealFuncMult_isBinOp A
    Mult := RealFuncExtMult A
    Mult_isFunctionOf := RealFuncExtMult_isFunctionOf A }

/-- Mizar `FUNCSDOM:27`: `1.(RAlgebra A) = RealFuncUnit A`. -/
theorem th27 (A : TarskiSet.{u}) :
    STRUCT_0.one (RAlgebra A).toOneStr = RealFuncUnit A := rfl

/-- Mizar `FUNCSDOM:def 9`: `IT is vector-associative` (`a * (x * y) = (a * x) * y`). -/
def isVectorAssociative (L : AlgebraStr.{u}) : Prop :=
  ∀ x y a, SUBSET_1.isElement x L.carrier → SUBSET_1.isElement y L.carrier →
    XREAL_0.isReal a →
    RLVECT_1.smul L.toRLSStruct a (ALGSTR_0.mul L.toMultMagma x y) =
      ALGSTR_0.mul L.toMultMagma (RLVECT_1.smul L.toRLSStruct a x) y

/-- Mizar `FUNCSDOM:mode 2`: `Algebra`. -/
def isAlgebra (L : AlgebraStr.{u}) : Prop :=
  L.carrier ≠ (∅ : TarskiSet.{u}) ∧
  RLVECT_1.isAbelian L.toAddMagma ∧
  RLVECT_1.isAddAssociative L.toAddMagma ∧
  RLVECT_1.isRightZeroed L.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable L.toAddLoopStr ∧
  GROUP_1.isCommutative L.toMultMagma ∧
  GROUP_1.isAssociative L.toMultMagma ∧
  VECTSP_1.isRightUnital L.toMultLoopStr ∧
  VECTSP_1.isRightDistributive L.toDoubleLoopStr ∧
  isVectorAssociative L ∧
  RLVECT_1.isScalarAssociative L.toRLSStruct ∧
  RLVECT_1.isVectorDistributive L.toRLSStruct ∧
  RLVECT_1.isScalarDistributive L.toRLSStruct

theorem RAlgebra_isAlgebra (A : TarskiSet.{u}) : isAlgebra (RAlgebra A) := by
  have hne := Funcs_REAL_nonempty A
  have hr := th26 A
  have hv := RealVectSpace_isRealLinearSpace A
  refine ⟨hne, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
    hr.1, hr.2.2.2.2.2.2.1,
    fun x hx => (hr.2.2.2.2.2.2.2.1 x hx).1,
    fun x y z hx hy hz => (hr.2.2.2.2.2.2.2.2 x y z hx hy hz).1,
    fun x y a hx hy ha => (th16 ha (elem_mem hne hx) (elem_mem hne hy)).symm,
    hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1⟩

end FUNCSDOM
