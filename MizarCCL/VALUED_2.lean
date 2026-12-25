module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.RAT_1
public import MizarCCL.INT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.COMPLEX1
public import MizarCCL.VALUED_0
public import MizarCCL.VALUED_1

/-!
# VALUED_2 — Arithmetic Operations on Functions of Functions

Faithful Lean 4 translation of Mizar Mathematical Library article VALUED_2
(vendor/mml/valued_2.miz, by Artur Kornilowicz).

Contains:
- All 97 theorems (th1–th97, 0 canceled)
- All 48 definitions (DOMS, 6 *-functions-membered attributes, 12 *_PFuncs/*_Funcs spaces,
  6 *-functions-valued attributes, fdivc, and 16 lifted function-of-functions operations)
- Redefinitions of *-functions-valued on functions and PartFunc typings for lifted operations
-/

@[expose] public section

namespace VALUED_2

universe u

open TarskiSet

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div

/-! ## Local helpers -/

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem apply_isComplex {g x : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hx : x ∈ RELAT_1.dom g) :
    XCMPLX_0.isComplex (FUNCT_1.apply g x) :=
  hgc _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hx, rfl⟩)

private theorem exists_nonzero_of_nonempty {g : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hne : g ≠ (∅ : TarskiSet.{u})) (hnonempty : ∀ y, y ∈ RELAT_1.rng g → y ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ RELAT_1.dom g ∧ FUNCT_1.apply g x ≠ (∅ : TarskiSet.{u}) := by
  have hdom_ne : RELAT_1.dom g ≠ ∅ := fun h0 => hne (RELAT_1.th41 hg.1 (Or.inl h0))
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hdom_ne
  exact ⟨x, hx, hnonempty _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hx, rfl⟩)⟩

private theorem exists_dom_of_ne_empty {g : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hne : g ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ RELAT_1.dom g :=
  XBOOLE_0.th7 (fun h0 => hne (RELAT_1.th41 hg.1 (Or.inl h0)))

private theorem fneg_dom (f : TarskiSet.{u}) : RELAT_1.dom (VALUED_1.fneg f) = RELAT_1.dom f :=
  VALUED_1.def5_dom _ f

private theorem fneg_apply {f c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfc : VALUED_0.isComplexValued f) (hc : c ∈ RELAT_1.dom f) :
    FUNCT_1.apply (VALUED_1.fneg f) c = XCMPLX_0.neg (FUNCT_1.apply f c) := by
  have hdom : c ∈ RELAT_1.dom (VALUED_1.fneg f) := (fneg_dom f).symm ▸ hc
  have h := VALUED_1.def5_apply hdom
  rw [XCMPLX_1.th179 (apply_isComplex hf hfc hc)] at h
  exact h

private theorem fsub_dom (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (VALUED_1.fsub f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by
  show RELAT_1.dom (VALUED_1.fadd f1 (VALUED_1.fneg f2)) = RELAT_1.dom f1 ∩ RELAT_1.dom f2
  rw [VALUED_1.def1_dom, fneg_dom]

private theorem fsub_apply {f1 f2 c : TarskiSet.{u}} (_hf1 : FUNCT_1.isFunction f1)
    (hf2 : FUNCT_1.isFunction f2) (_hc1 : VALUED_0.isComplexValued f1)
    (hc2 : VALUED_0.isComplexValued f2) (hc : c ∈ RELAT_1.dom (VALUED_1.fsub f1 f2)) :
    FUNCT_1.apply (VALUED_1.fsub f1 f2) c = FUNCT_1.apply f1 c -ᶜ FUNCT_1.apply f2 c := by
  have ⟨h1, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (fsub_dom f1 f2 ▸ hc)
  have h := VALUED_1.def1_apply (f1 := f1) (f2 := VALUED_1.fneg f2) hc
  rw [fneg_apply hf2 hc2 h2] at h
  exact h

private theorem fsubr_dom (f r : TarskiSet.{u}) :
    RELAT_1.dom (VALUED_1.fsubr f r) = RELAT_1.dom f :=
  VALUED_1.def2_dom _ f

private theorem fsubr_apply {f r c : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfc : VALUED_0.isComplexValued f) (hr : XCMPLX_0.isComplex r)
    (hc : c ∈ RELAT_1.dom f) :
    FUNCT_1.apply (VALUED_1.fsubr f r) c = FUNCT_1.apply f c -ᶜ r := by
  have h := VALUED_1.def2_apply (r := XCMPLX_0.neg r) (f := f) ((fsubr_dom f r).symm ▸ hc)
  rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hr) (apply_isComplex hf hfc hc)] at h
  exact h

private theorem fdiv_dom (f1 f2 : TarskiSet.{u}) :
    RELAT_1.dom (VALUED_1.fdiv f1 f2) = RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by
  show RELAT_1.dom (VALUED_1.fmul f1 (VALUED_1.finv f2)) = RELAT_1.dom f1 ∩ RELAT_1.dom f2
  rw [VALUED_1.def4_dom, VALUED_1.def7_dom]

private theorem fdiv_apply {f1 f2 c : TarskiSet.{u}} (_hf1 : FUNCT_1.isFunction f1)
    (_hf2 : FUNCT_1.isFunction f2) (_hc1 : VALUED_0.isComplexValued f1)
    (_hc2 : VALUED_0.isComplexValued f2) (hc : c ∈ RELAT_1.dom (VALUED_1.fdiv f1 f2)) :
    FUNCT_1.apply (VALUED_1.fdiv f1 f2) c = FUNCT_1.apply f1 c /ᶜ FUNCT_1.apply f2 c := by
  have ⟨_, h2⟩ := (XBOOLE_0.def4 _ _ _).mp (fdiv_dom f1 f2 ▸ hc)
  have h := VALUED_1.def4_apply (f1 := f1) (f2 := VALUED_1.finv f2) hc
  rw [VALUED_1.def7_apply ((VALUED_1.def7_dom f2).symm ▸ h2)] at h
  exact h

/-! ## Definitions 1–19 and Theorems 1–6: Functional Sets and Function Spaces -/

/-- VALUED_2:def 1 — DOMS(Y) = ⋃ { dom f | f ∈ Y }. -/
noncomputable def DOMS (Y : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.union (RELAT_1.rng (VALUED_1.mkFun Y RELAT_1.dom))

theorem mem_DOMS (Y x : TarskiSet.{u}) :
    x ∈ DOMS Y ↔ ∃ f, f ∈ Y ∧ x ∈ RELAT_1.dom f := by
  unfold DOMS
  rw [TARSKI.def4]
  constructor
  · rintro ⟨A, hxA, hA⟩
    obtain ⟨f, hf, rfl⟩ := (FUNCT_1.def3 (VALUED_1.mkFun_isFunction Y RELAT_1.dom).2).mp hA
    rw [VALUED_1.mkFun_dom] at hf
    rw [VALUED_1.mkFun_apply hf] at hxA
    exact ⟨f, hf, hxA⟩
  · rintro ⟨f, hfY, hxf⟩
    refine ⟨RELAT_1.dom f, hxf, ?_⟩
    rw [FUNCT_1.def3 (VALUED_1.mkFun_isFunction Y RELAT_1.dom).2]
    exact ⟨f, (VALUED_1.mkFun_dom Y RELAT_1.dom).symm ▸ hfY, (VALUED_1.mkFun_apply hfY).symm⟩

/-- VALUED_2:def 2 — complex-functions-membered set. -/
def isComplexFunctionsMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → FUNCT_1.isFunction x ∧ VALUED_0.isComplexValued x

/-- VALUED_2:def 3 — ext-real-functions-membered set. -/
def isExtRealFunctionsMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → FUNCT_1.isFunction x ∧ VALUED_0.isExtRealValued x

/-- VALUED_2:def 4 — real-functions-membered set. -/
def isRealFunctionsMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → FUNCT_1.isFunction x ∧ VALUED_0.isRealValued x

/-- VALUED_2:def 5 — rational-functions-membered set. -/
def isRatFunctionsMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → FUNCT_1.isFunction x ∧ VALUED_0.isRatValued x

/-- VALUED_2:def 6 — integer-functions-membered set. -/
def isIntFunctionsMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → FUNCT_1.isFunction x ∧ VALUED_0.isIntValued x

/-- VALUED_2:def 7 — natural-functions-membered set. -/
def isNatFunctionsMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → FUNCT_1.isFunction x ∧ VALUED_0.isNaturalValued x


private theorem zero_mem_NAT : (∅ : TarskiSet.{u}) ∈ NUMBERS.NAT :=
  ORDINAL1.def11.2.1

private theorem mem_PFuncs_iff (D A f : TarskiSet.{u}) :
    f ∈ PARTFUN1.PFuncs D A ↔ PARTFUN1.isPartFunc f D A := by
  constructor
  · intro hf
    obtain ⟨g, hg, rfl, hd, hr⟩ := (PARTFUN1.def3 D A f).mp hf
    exact PARTFUN1.partFunc_of hg hd hr
  · exact PARTFUN1.th45

private theorem mem_Funcs_iff (D A f : TarskiSet.{u}) (hAne : A ≠ (∅ : TarskiSet.{u})) :
    f ∈ FUNCT_2.Funcs D A ↔ FUNCT_2.isFunctionOf f D A := by
  constructor
  · intro hf
    obtain ⟨g, hg, rfl, hd, hr⟩ := (FUNCT_2.def2 D A f).mp hf
    exact ⟨PARTFUN1.partFunc_of hg (hd ▸ fun _ h => h) hr, (FUNCT_2.def1 f D A).mpr ⟨fun _ => hd, fun hA => absurd hA hAne⟩⟩
  · intro hf
    exact (FUNCT_2.def2 D A f).mpr
      ⟨f, FUNCT_2.functionOf_isFunction hf, rfl, FUNCT_2.functionOf_dom_eq hf hAne,
        FUNCT_2.functionOf_rng_sub hf⟩

/-- VALUED_2:def 8 — C_PFuncs(D) = PFuncs(D, COMPLEX). -/
noncomputable def C_PFuncs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  PARTFUN1.PFuncs D NUMBERS.COMPLEX

theorem def8 (D f : TarskiSet.{u}) :
    f ∈ C_PFuncs D ↔ PARTFUN1.isPartFunc f D NUMBERS.COMPLEX :=
  mem_PFuncs_iff D NUMBERS.COMPLEX f

/-- VALUED_2:def 9 — C_Funcs(D) = Funcs(D, COMPLEX). -/
noncomputable def C_Funcs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs D NUMBERS.COMPLEX

theorem def9 (D f : TarskiSet.{u}) :
    f ∈ C_Funcs D ↔ FUNCT_2.isFunctionOf f D NUMBERS.COMPLEX :=
  mem_Funcs_iff D NUMBERS.COMPLEX f (fun h0 => not_mem_empty ∅ (by have h : (∅ : TarskiSet.{u}) ∈ NUMBERS.COMPLEX := XREAL_0.real_isComplex (XREAL_0.natural_isReal zero_mem_NAT); rwa [h0] at h))

/-- VALUED_2:def 10 — E_PFuncs(D) = PFuncs(D, ExtREAL). -/
noncomputable def E_PFuncs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  PARTFUN1.PFuncs D NUMBERS.ExtREAL

theorem def10 (D f : TarskiSet.{u}) :
    f ∈ E_PFuncs D ↔ PARTFUN1.isPartFunc f D NUMBERS.ExtREAL :=
  mem_PFuncs_iff D NUMBERS.ExtREAL f

/-- VALUED_2:def 11 — E_Funcs(D) = Funcs(D, ExtREAL). -/
noncomputable def E_Funcs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs D NUMBERS.ExtREAL

theorem def11 (D f : TarskiSet.{u}) :
    f ∈ E_Funcs D ↔ FUNCT_2.isFunctionOf f D NUMBERS.ExtREAL :=
  mem_Funcs_iff D NUMBERS.ExtREAL f (fun h0 => not_mem_empty ∅ (by have h : (∅ : TarskiSet.{u}) ∈ NUMBERS.ExtREAL := XXREAL_0.real_isExtReal (XREAL_0.natural_isReal zero_mem_NAT); rwa [h0] at h))

/-- VALUED_2:def 12 — R_PFuncs(D) = PFuncs(D, REAL). -/
noncomputable def R_PFuncs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  PARTFUN1.PFuncs D NUMBERS.REAL

theorem def12 (D f : TarskiSet.{u}) :
    f ∈ R_PFuncs D ↔ PARTFUN1.isPartFunc f D NUMBERS.REAL :=
  mem_PFuncs_iff D NUMBERS.REAL f

/-- VALUED_2:def 13 — R_Funcs(D) = Funcs(D, REAL). -/
noncomputable def R_Funcs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs D NUMBERS.REAL

theorem def13 (D f : TarskiSet.{u}) :
    f ∈ R_Funcs D ↔ FUNCT_2.isFunctionOf f D NUMBERS.REAL :=
  mem_Funcs_iff D NUMBERS.REAL f (fun h0 => not_mem_empty ∅ (by have h : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := XREAL_0.natural_isReal zero_mem_NAT; rwa [h0] at h))

/-- VALUED_2:def 14 — Q_PFuncs(D) = PFuncs(D, RAT). -/
noncomputable def Q_PFuncs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  PARTFUN1.PFuncs D NUMBERS.RAT

theorem def14 (D f : TarskiSet.{u}) :
    f ∈ Q_PFuncs D ↔ PARTFUN1.isPartFunc f D NUMBERS.RAT :=
  mem_PFuncs_iff D NUMBERS.RAT f

/-- VALUED_2:def 15 — Q_Funcs(D) = Funcs(D, RAT). -/
noncomputable def Q_Funcs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs D NUMBERS.RAT

theorem def15 (D f : TarskiSet.{u}) :
    f ∈ Q_Funcs D ↔ FUNCT_2.isFunctionOf f D NUMBERS.RAT :=
  mem_Funcs_iff D NUMBERS.RAT f (fun h0 => not_mem_empty ∅ (by have h : (∅ : TarskiSet.{u}) ∈ NUMBERS.RAT := NUMBERS.th14 ∅ (NUMBERS.th17 ∅ zero_mem_NAT); rwa [h0] at h))

/-- VALUED_2:def 16 — I_PFuncs(D) = PFuncs(D, INT). -/
noncomputable def I_PFuncs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  PARTFUN1.PFuncs D NUMBERS.INT

theorem def16 (D f : TarskiSet.{u}) :
    f ∈ I_PFuncs D ↔ PARTFUN1.isPartFunc f D NUMBERS.INT :=
  mem_PFuncs_iff D NUMBERS.INT f

/-- VALUED_2:def 17 — I_Funcs(D) = Funcs(D, INT). -/
noncomputable def I_Funcs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs D NUMBERS.INT

theorem def17 (D f : TarskiSet.{u}) :
    f ∈ I_Funcs D ↔ FUNCT_2.isFunctionOf f D NUMBERS.INT :=
  mem_Funcs_iff D NUMBERS.INT f (fun h0 => not_mem_empty ∅ (by have h : (∅ : TarskiSet.{u}) ∈ NUMBERS.INT := NUMBERS.th17 ∅ zero_mem_NAT; rwa [h0] at h))

/-- VALUED_2:def 18 — N_PFuncs(D) = PFuncs(D, NAT). -/
noncomputable def N_PFuncs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  PARTFUN1.PFuncs D NUMBERS.NAT

theorem def18 (D f : TarskiSet.{u}) :
    f ∈ N_PFuncs D ↔ PARTFUN1.isPartFunc f D NUMBERS.NAT :=
  mem_PFuncs_iff D NUMBERS.NAT f

/-- VALUED_2:def 19 — N_Funcs(D) = Funcs(D, NAT). -/
noncomputable def N_Funcs (D : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_2.Funcs D NUMBERS.NAT

theorem def19 (D f : TarskiSet.{u}) :
    f ∈ N_Funcs D ↔ FUNCT_2.isFunctionOf f D NUMBERS.NAT :=
  mem_Funcs_iff D NUMBERS.NAT f (fun h0 => not_mem_empty ∅ (h0 ▸ zero_mem_NAT))

/-- VALUED_2:1 (Th1) — C_Funcs(X) ⊆ C_PFuncs(X). -/
theorem th1 (X : TarskiSet.{u}) : C_Funcs X ⊆ C_PFuncs X :=
  fun f hf => (def8 X f).mpr ((def9 X f).mp hf).1

/-- VALUED_2:2 (Th2) — E_Funcs(X) ⊆ E_PFuncs(X). -/
theorem th2 (X : TarskiSet.{u}) : E_Funcs X ⊆ E_PFuncs X :=
  fun f hf => (def10 X f).mpr ((def11 X f).mp hf).1

/-- VALUED_2:3 (Th3) — R_Funcs(X) ⊆ R_PFuncs(X). -/
theorem th3 (X : TarskiSet.{u}) : R_Funcs X ⊆ R_PFuncs X :=
  fun f hf => (def12 X f).mpr ((def13 X f).mp hf).1

/-- VALUED_2:4 (Th4) — Q_Funcs(X) ⊆ Q_PFuncs(X). -/
theorem th4 (X : TarskiSet.{u}) : Q_Funcs X ⊆ Q_PFuncs X :=
  fun f hf => (def14 X f).mpr ((def15 X f).mp hf).1

/-- VALUED_2:5 (Th5) — I_Funcs(X) ⊆ I_PFuncs(X). -/
theorem th5 (X : TarskiSet.{u}) : I_Funcs X ⊆ I_PFuncs X :=
  fun f hf => (def16 X f).mpr ((def17 X f).mp hf).1

/-- VALUED_2:6 (Th6) — N_Funcs(X) ⊆ N_PFuncs(X). -/
theorem th6 (X : TarskiSet.{u}) : N_Funcs X ⊆ N_PFuncs X :=
  fun f hf => (def18 X f).mpr ((def19 X f).mp hf).1

/-! ## Definitions 20–31: *-functions-valued Relations and Functions -/

/-- VALUED_2:def 20 — complex-functions-valued relation. -/
def isComplexFunctionsValued (R : TarskiSet.{u}) : Prop :=
  isComplexFunctionsMembered (RELAT_1.rng R)

/-- VALUED_2:def 21 — ext-real-functions-valued relation. -/
def isExtRealFunctionsValued (R : TarskiSet.{u}) : Prop :=
  isExtRealFunctionsMembered (RELAT_1.rng R)

/-- VALUED_2:def 22 — real-functions-valued relation. -/
def isRealFunctionsValued (R : TarskiSet.{u}) : Prop :=
  isRealFunctionsMembered (RELAT_1.rng R)

/-- VALUED_2:def 23 — rational-functions-valued relation. -/
def isRatFunctionsValued (R : TarskiSet.{u}) : Prop :=
  isRatFunctionsMembered (RELAT_1.rng R)

/-- VALUED_2:def 24 — integer-functions-valued relation. -/
def isIntFunctionsValued (R : TarskiSet.{u}) : Prop :=
  isIntFunctionsMembered (RELAT_1.rng R)

/-- VALUED_2:def 25 — natural-functions-valued relation. -/
def isNatFunctionsValued (R : TarskiSet.{u}) : Prop :=
  isNatFunctionsMembered (RELAT_1.rng R)

/-- VALUED_2:def 26 (redef) — complex-functions-valued function characterization. -/
theorem def26 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isComplexFunctionsValued f ↔
      ∀ x, x ∈ RELAT_1.dom f → FUNCT_1.isFunction (FUNCT_1.apply f x) ∧ VALUED_0.isComplexValued (FUNCT_1.apply f x) := by
  constructor
  · intro h x hx; exact h _ ((FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩)
  · intro h y hy; obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy; exact h x hx

/-! ## Theorems 7–40 and Definition 32 (f (/) c) — Scalar-Valued Function Algebra -/

/-- VALUED_2:7 (Th7) — g ≠ ∅ ∧ g + c1 = g + c2 → c1 = c2. -/
theorem th7 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : g ≠ (∅ : TarskiSet.{u})) (heq : VALUED_1.sadd c1 g = VALUED_1.sadd c2 g) :
    c1 = c2 := by
  obtain ⟨x, hx⟩ := exists_dom_of_ne_empty hg hne
  have h := congrArg (fun f => FUNCT_1.apply f x) heq
  rw [VALUED_1.def2_apply ((VALUED_1.def2_dom c1 g).symm ▸ hx),
      VALUED_1.def2_apply ((VALUED_1.def2_dom c2 g).symm ▸ hx)] at h
  exact XCMPLX_1.th2 hc1 hc2 (apply_isComplex hg hgc hx) h

/-- VALUED_2:8 (Th8) — g ≠ ∅ ∧ g - c1 = g - c2 → c1 = c2. -/
theorem th8 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : g ≠ (∅ : TarskiSet.{u})) (heq : VALUED_1.fsubr g c1 = VALUED_1.fsubr g c2) :
    c1 = c2 := by
  have hneg := th7 hg hgc (XCMPLX_0.neg_isComplex hc1) (XCMPLX_0.neg_isComplex hc2) hne heq
  have := congrArg XCMPLX_0.neg hneg
  rwa [XCMPLX_0.neg_involutive hc1, XCMPLX_0.neg_involutive hc2] at this

/-- VALUED_2:9 (Th9) — g ≠ ∅ ∧ g is non-empty ∧ g (#) c1 = g (#) c2 → c1 = c2. -/
theorem th9 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : g ≠ (∅ : TarskiSet.{u})) (hnonempty : ∀ y, y ∈ RELAT_1.rng g → y ≠ (∅ : TarskiSet.{u}))
    (heq : VALUED_1.smul c1 g = VALUED_1.smul c2 g) :
    c1 = c2 := by
  obtain ⟨x, hx, hgxne⟩ := exists_nonzero_of_nonempty hg hne hnonempty
  have h := congrArg (fun f => FUNCT_1.apply f x) heq
  rw [VALUED_1.def5_apply ((VALUED_1.def5_dom c1 g).symm ▸ hx),
      VALUED_1.def5_apply ((VALUED_1.def5_dom c2 g).symm ▸ hx)] at h
  exact XCMPLX_1.th5 hc1 hc2 (apply_isComplex hg hgc hx) hgxne h

/-- VALUED_2:10 (Th10) — -(g + c) = -g - c. -/
theorem th10 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    VALUED_1.fneg (VALUED_1.sadd c g) = VALUED_1.fsubr (VALUED_1.fneg g) c := by
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) (VALUED_1.fsubr_isFunction _ _)
    (by rw [fneg_dom, VALUED_1.def2_dom, fsubr_dom, fneg_dom]) fun x hx => ?_
  rw [fneg_dom, VALUED_1.def2_dom] at hx
  rw [fneg_apply (VALUED_1.sadd_isFunction c g) (VALUED_1.sadd_isComplexValued hc hg hgc) ((VALUED_1.def2_dom c g).symm ▸ hx),
      VALUED_1.def2_apply ((VALUED_1.def2_dom c g).symm ▸ hx),
      fsubr_apply (VALUED_1.fneg_isFunction g) (VALUED_1.fneg_isComplexValued hg hgc) hc ((fneg_dom g).symm ▸ hx),
      fneg_apply hg hgc hx]
  have hgx := apply_isComplex hg hgc hx
  rw [XCMPLX_1.th160 hc hgx]

/-- VALUED_2:11 (Th11) — -(g - c) = -g + c. -/
theorem th11 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    VALUED_1.fneg (VALUED_1.fsubr g c) = VALUED_1.sadd c (VALUED_1.fneg g) := by
  have h := th10 hg hgc (XCMPLX_0.neg_isComplex hc)
  change VALUED_1.fneg (VALUED_1.fsubr g c) = VALUED_1.sadd (XCMPLX_0.neg (XCMPLX_0.neg c)) (VALUED_1.fneg g) at h
  rwa [XCMPLX_0.neg_involutive hc] at h

/-- VALUED_2:12 (Th12) — (g + c1) + c2 = g + (c1 + c2). -/
theorem th12 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    VALUED_1.sadd c2 (VALUED_1.sadd c1 g) = VALUED_1.sadd (c1 +ᶜ c2) g := by
  refine FUNCT_1.th2 (VALUED_1.sadd_isFunction _ _) (VALUED_1.sadd_isFunction _ _)
    (by rw [VALUED_1.def2_dom, VALUED_1.def2_dom, VALUED_1.def2_dom]) fun x hx => ?_
  rw [VALUED_1.def2_dom, VALUED_1.def2_dom] at hx
  rw [VALUED_1.def2_apply ((VALUED_1.def2_dom c2 _).symm ▸ (VALUED_1.def2_dom c1 g).symm ▸ hx),
      VALUED_1.def2_apply ((VALUED_1.def2_dom c1 g).symm ▸ hx),
      VALUED_1.def2_apply ((VALUED_1.def2_dom (c1 +ᶜ c2) g).symm ▸ hx)]
  have hgx := apply_isComplex hg hgc hx
  rw [XCMPLX_0.add_comm hc2 (XCMPLX_0.add_isComplex hc1 hgx),
      XCMPLX_0.add_comm hc1 hgx,
      ← XCMPLX_1.th1 hgx hc1 hc2,
      XCMPLX_0.add_comm hgx (XCMPLX_0.add_isComplex hc1 hc2)]

/-- VALUED_2:13 (Th13) — (g + c1) - c2 = g + (c1 - c2). -/
theorem th13 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    VALUED_1.fsubr (VALUED_1.sadd c1 g) c2 = VALUED_1.sadd (c1 -ᶜ c2) g :=
  th12 hg hgc hc1 (XCMPLX_0.neg_isComplex hc2)

/-- VALUED_2:14 (Th14) — (g - c1) + c2 = g - (c1 - c2). -/
theorem th14 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    VALUED_1.sadd c2 (VALUED_1.fsubr g c1) = VALUED_1.fsubr g (c1 -ᶜ c2) := by
  have h := th12 hg hgc (XCMPLX_0.neg_isComplex hc1) hc2
  have heq : XCMPLX_0.neg c1 +ᶜ c2 = XCMPLX_0.neg (c1 -ᶜ c2) := by
    rw [XCMPLX_1.th142 hc1 hc2]; exact XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hc1) hc2
  rw [heq] at h; exact h

/-- VALUED_2:15 (Th15) — (g - c1) - c2 = g - (c1 + c2). -/
theorem th15 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    VALUED_1.fsubr (VALUED_1.fsubr g c1) c2 = VALUED_1.fsubr g (c1 +ᶜ c2) := by
  have h := th12 hg hgc (XCMPLX_0.neg_isComplex hc1) (XCMPLX_0.neg_isComplex hc2)
  have heq : XCMPLX_0.neg c1 +ᶜ XCMPLX_0.neg c2 = XCMPLX_0.neg (c1 +ᶜ c2) := by
    rw [XCMPLX_0.add_comm hc1 hc2, XCMPLX_1.th160 hc2 hc1]; rfl
  rw [heq] at h; exact h

/-- VALUED_2:16 (Th16) — (g (#) c1) (#) c2 = g (#) (c1 * c2). -/
theorem th16 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    VALUED_1.smul c2 (VALUED_1.smul c1 g) = VALUED_1.smul (c1 *ᶜ c2) g := by
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.smul_isFunction _ _)
    (by rw [VALUED_1.def5_dom, VALUED_1.def5_dom, VALUED_1.def5_dom]) fun x hx => ?_
  rw [VALUED_1.def5_dom, VALUED_1.def5_dom] at hx
  rw [VALUED_1.def5_apply ((VALUED_1.def5_dom c2 _).symm ▸ (VALUED_1.def5_dom c1 g).symm ▸ hx),
      VALUED_1.def5_apply ((VALUED_1.def5_dom c1 g).symm ▸ hx),
      VALUED_1.def5_apply ((VALUED_1.def5_dom (c1 *ᶜ c2) g).symm ▸ hx)]
  have hgx := apply_isComplex hg hgc hx
  rw [XCMPLX_1.th4 hc2 hc1 hgx, XCMPLX_0.mul_comm hc2 hc1]

/-- VALUED_2:17 (Th17) — -(g + h) = (-g) - h. -/
theorem th17 {g h : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    VALUED_1.fneg (VALUED_1.fadd g h) = VALUED_1.fsub (VALUED_1.fneg g) h := by
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) (VALUED_1.fsub_isFunction _ _)
    (by rw [fneg_dom, VALUED_1.def1_dom, fsub_dom, fneg_dom]) fun x hx => ?_
  rw [fneg_dom, VALUED_1.def1_dom] at hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [fneg_apply (VALUED_1.fadd_isFunction g h) (VALUED_1.fadd_isComplexValued hg hgc hh hhc)
        ((VALUED_1.def1_dom g h).symm ▸ hx),
      VALUED_1.def1_apply ((VALUED_1.def1_dom g h).symm ▸ hx),
      fsub_apply (VALUED_1.fneg_isFunction g) hh (VALUED_1.fneg_isComplexValued hg hgc) hhc
        (by rw [fsub_dom, fneg_dom]; exact hx),
      fneg_apply hg hgc hxg]
  have ha := apply_isComplex hg hgc hxg; have hb := apply_isComplex hh hhc hxh
  rw [XCMPLX_0.add_comm ha hb]; exact XCMPLX_1.th160 hb ha

/-- VALUED_2:18 (Th18) — g - h = -(h - g). -/
theorem th18 {g h : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    VALUED_1.fsub g h = VALUED_1.fneg (VALUED_1.fsub h g) := by
  refine FUNCT_1.th2 (VALUED_1.fsub_isFunction _ _) (VALUED_1.fneg_isFunction _)
    (by rw [fsub_dom, fneg_dom, fsub_dom, XBOOLE_0.inter_comm]) fun x hx => ?_
  rw [fsub_dom] at hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have hx' : x ∈ RELAT_1.dom (VALUED_1.fsub h g) := by
    rw [fsub_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxh, hxg⟩
  rw [fsub_apply hg hh hgc hhc (by rw [fsub_dom]; exact hx),
      fneg_apply (VALUED_1.fsub_isFunction h g) (VALUED_1.fadd_isComplexValued hh hhc (VALUED_1.fneg_isFunction g) (VALUED_1.fneg_isComplexValued hg hgc)) hx',
      fsub_apply hh hg hhc hgc hx']
  exact (XCMPLX_1.th142 (apply_isComplex hh hhc hxh) (apply_isComplex hg hgc hxg)).symm

/-- VALUED_2:19 (Th19) — (g (#) h) /" k = g (#) (h /" k). -/
theorem th19 {g h k : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hk : FUNCT_1.isFunction k) (hgc : VALUED_0.isComplexValued g)
    (hhc : VALUED_0.isComplexValued h) (hkc : VALUED_0.isComplexValued k) :
    VALUED_1.fdiv (VALUED_1.fmul g h) k = VALUED_1.fmul g (VALUED_1.fdiv h k) := by
  refine FUNCT_1.th2 (VALUED_1.fdiv_isFunction _ _) (VALUED_1.fmul_isFunction _ _)
    (by rw [fdiv_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, fdiv_dom, XBOOLE_1.th16]) fun x hx => ?_
  rw [fdiv_dom, VALUED_1.def4_dom] at hx
  have ⟨hxgh, hxk⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hxgh
  have hxhk : x ∈ RELAT_1.dom (VALUED_1.fdiv h k) := by rw [fdiv_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxh, hxk⟩
  rw [fdiv_apply (VALUED_1.fmul_isFunction g h) hk (VALUED_1.fmul_isComplexValued hg hgc hh hhc) hkc
        (by rw [fdiv_dom, VALUED_1.def4_dom]; exact hx),
      VALUED_1.def4_apply ((VALUED_1.def4_dom g h).symm ▸ hxgh),
      VALUED_1.def4_apply (by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxg, hxhk⟩),
      fdiv_apply hh hk hhc hkc hxhk]
  exact (XCMPLX_1.th74 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh) (apply_isComplex hk hkc hxk)).symm

/-- VALUED_2:20 (Th20) — (g /" h) (#) k = (g (#) k) /" h. -/
theorem th20 {g h k : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hk : FUNCT_1.isFunction k) (hgc : VALUED_0.isComplexValued g)
    (hhc : VALUED_0.isComplexValued h) (hkc : VALUED_0.isComplexValued k) :
    VALUED_1.fmul (VALUED_1.fdiv g h) k = VALUED_1.fdiv (VALUED_1.fmul g k) h := by
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fdiv_isFunction _ _)
    (by
      rw [VALUED_1.def4_dom, fdiv_dom, fdiv_dom, VALUED_1.def4_dom]
      apply eq_of_mem; intro x; simp only [XBOOLE_0.def4]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩) fun x hx => ?_
  rw [VALUED_1.def4_dom, fdiv_dom] at hx
  have ⟨hxgh, hxk⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hxgh
  have hxgk : x ∈ RELAT_1.dom (VALUED_1.fmul g k) := by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxg, hxk⟩
  rw [VALUED_1.def4_apply (by rw [VALUED_1.def4_dom, fdiv_dom]; exact hx),
      fdiv_apply hg hh hgc hhc (by rw [fdiv_dom]; exact hxgh),
      fdiv_apply (VALUED_1.fmul_isFunction g k) hh (VALUED_1.fmul_isComplexValued hg hgc hk hkc) hhc
        (by rw [fdiv_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxgk, hxh⟩),
      VALUED_1.def4_apply hxgk]
  have ha := apply_isComplex hg hgc hxg
  have hb := apply_isComplex hh hhc hxh
  have hc := apply_isComplex hk hkc hxk
  rw [XCMPLX_0.mul_comm (XCMPLX_0.div_isComplex ha hb) hc,
      XCMPLX_1.th74 hc ha hb, XCMPLX_0.mul_comm hc ha]

/-- VALUED_2:21 (Th21) — (g /" h) /" k = g /" (h (#) k). -/
theorem th21 {g h k : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hk : FUNCT_1.isFunction k) (hgc : VALUED_0.isComplexValued g)
    (hhc : VALUED_0.isComplexValued h) (hkc : VALUED_0.isComplexValued k) :
    VALUED_1.fdiv (VALUED_1.fdiv g h) k = VALUED_1.fdiv g (VALUED_1.fmul h k) := by
  refine FUNCT_1.th2 (VALUED_1.fdiv_isFunction _ _) (VALUED_1.fdiv_isFunction _ _)
    (by rw [fdiv_dom, fdiv_dom, fdiv_dom, VALUED_1.def4_dom, XBOOLE_1.th16]) fun x hx => ?_
  rw [fdiv_dom, fdiv_dom] at hx
  have ⟨hxgh, hxk⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hxgh
  have hxhk : x ∈ RELAT_1.dom (VALUED_1.fmul h k) := by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxh, hxk⟩
  rw [fdiv_apply (VALUED_1.fdiv_isFunction g h) hk
        (VALUED_1.fmul_isComplexValued hg hgc (VALUED_1.finv_isFunction h) (VALUED_1.finv_isComplexValued hh hhc)) hkc
        (by rw [fdiv_dom, fdiv_dom]; exact hx),
      fdiv_apply hg hh hgc hhc (by rw [fdiv_dom]; exact hxgh),
      fdiv_apply hg (VALUED_1.fmul_isFunction h k) hgc (VALUED_1.fmul_isComplexValued hh hhc hk hkc)
        (by rw [fdiv_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxg, hxhk⟩),
      VALUED_1.def4_apply hxhk]
  exact (XCMPLX_1.th78 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh) (apply_isComplex hk hkc hxk)).symm

/-- VALUED_2:22 (Th22) — c (#) (-g) = (-c) (#) g. -/
theorem th22 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    VALUED_1.smul c (VALUED_1.fneg g) = VALUED_1.smul (XCMPLX_0.neg c) g := by
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.smul_isFunction _ _)
    (by rw [VALUED_1.def5_dom, fneg_dom, VALUED_1.def5_dom]) fun x hx => ?_
  rw [VALUED_1.def5_dom, fneg_dom] at hx
  rw [VALUED_1.def5_apply ((VALUED_1.def5_dom c _).symm ▸ (fneg_dom g).symm ▸ hx),
      fneg_apply hg hgc hx,
      VALUED_1.def5_apply ((VALUED_1.def5_dom (XCMPLX_0.neg c) g).symm ▸ hx)]
  have hgx := apply_isComplex hg hgc hx
  exact (XCMPLX_1.th175 hc hgx).symm

/-- VALUED_2:23 (Th23) — c (#) (-g) = -(c (#) g). -/
theorem th23 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    VALUED_1.smul c (VALUED_1.fneg g) = VALUED_1.fneg (VALUED_1.smul c g) := by
  refine FUNCT_1.th2 (VALUED_1.smul_isFunction _ _) (VALUED_1.fneg_isFunction _)
    (by rw [VALUED_1.def5_dom, fneg_dom, fneg_dom, VALUED_1.def5_dom]) fun x hx => ?_
  rw [VALUED_1.def5_dom, fneg_dom] at hx
  rw [VALUED_1.def5_apply ((VALUED_1.def5_dom c _).symm ▸ (fneg_dom g).symm ▸ hx),
      fneg_apply hg hgc hx,
      fneg_apply (VALUED_1.smul_isFunction c g) (VALUED_1.smul_isComplexValued hc hg hgc) ((VALUED_1.def5_dom c g).symm ▸ hx),
      VALUED_1.def5_apply ((VALUED_1.def5_dom c g).symm ▸ hx)]
  have hgx := apply_isComplex hg hgc hx
  rw [← XCMPLX_1.th175 hc hgx]; exact XCMPLX_1.th174 hc hgx

/-- VALUED_2:24 (Th24) — (-c) (#) g = -(c (#) g). -/
theorem th24 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    VALUED_1.smul (XCMPLX_0.neg c) g = VALUED_1.fneg (VALUED_1.smul c g) :=
  (th22 hg hgc hc).symm.trans (th23 hg hgc hc)

/-- VALUED_2:25 (Th25) — -(g (#) h) = (-g) (#) h. -/
theorem th25 {g h : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    VALUED_1.fneg (VALUED_1.fmul g h) = VALUED_1.fmul (VALUED_1.fneg g) h := by
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) (VALUED_1.fmul_isFunction _ _)
    (by rw [fneg_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, fneg_dom]) fun x hx => ?_
  rw [fneg_dom, VALUED_1.def4_dom] at hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [fneg_apply (VALUED_1.fmul_isFunction g h) (VALUED_1.fmul_isComplexValued hg hgc hh hhc)
        ((VALUED_1.def4_dom g h).symm ▸ hx),
      VALUED_1.def4_apply ((VALUED_1.def4_dom g h).symm ▸ hx),
      VALUED_1.def4_apply (by rw [VALUED_1.def4_dom, fneg_dom]; exact hx),
      fneg_apply hg hgc hxg]
  exact (XCMPLX_1.th174 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh)).symm

/-- VALUED_2:26 (Th26) — -(g /" h) = (-g) /" h. -/
theorem th26 {g h : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    VALUED_1.fneg (VALUED_1.fdiv g h) = VALUED_1.fdiv (VALUED_1.fneg g) h :=
  th25 hg (VALUED_1.finv_isFunction h) hgc (VALUED_1.finv_isComplexValued hh hhc)

/-- VALUED_2:27 (Th27) — -(g /" h) = g /" (-h). -/
theorem th27 {g h : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    VALUED_1.fneg (VALUED_1.fdiv g h) = VALUED_1.fdiv g (VALUED_1.fneg h) := by
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) (VALUED_1.fdiv_isFunction _ _)
    (by rw [fneg_dom, fdiv_dom, fdiv_dom, fneg_dom]) fun x hx => ?_
  rw [fneg_dom, fdiv_dom] at hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [fneg_apply (VALUED_1.fdiv_isFunction g h)
        (VALUED_1.fmul_isComplexValued hg hgc (VALUED_1.finv_isFunction h) (VALUED_1.finv_isComplexValued hh hhc))
        ((fdiv_dom g h).symm ▸ hx),
      fdiv_apply hg hh hgc hhc ((fdiv_dom g h).symm ▸ hx),
      fdiv_apply hg (VALUED_1.fneg_isFunction h) hgc (VALUED_1.fneg_isComplexValued hh hhc)
        (by rw [fdiv_dom, fneg_dom]; exact hx),
      fneg_apply hh hhc hxh]
  exact (XCMPLX_1.th188 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh)).symm

/-- VALUED_2:def 32 — g (/) c = c" (#) g. -/
noncomputable def fdivc (g c : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.smul (XCMPLX_0.inv c) g

theorem fdivc_isFunction (g c : TarskiSet.{u}) : FUNCT_1.isFunction (fdivc g c) :=
  VALUED_1.smul_isFunction _ _

/-- VALUED_2:28 (Th28) — dom (g (/) c) = dom g. -/
theorem th28 (g c : TarskiSet.{u}) : RELAT_1.dom (fdivc g c) = RELAT_1.dom g :=
  VALUED_1.def5_dom _ g

/-- VALUED_2:29 (Th29) — x ∈ dom g → (g (/) c).x = g.x / c. -/
theorem th29 {g c x : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) (hx : x ∈ RELAT_1.dom g) :
    FUNCT_1.apply (fdivc g c) x = FUNCT_1.apply g x /ᶜ c := by
  unfold fdivc
  rw [VALUED_1.def5_apply ((VALUED_1.def5_dom _ g).symm ▸ hx),
      XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hc) (apply_isComplex hg hgc hx)]
  rfl

/-- VALUED_2:30 (Th30) — (-g) (/) c = -(g (/) c). -/
theorem th30 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    fdivc (VALUED_1.fneg g) c = VALUED_1.fneg (fdivc g c) :=
  th23 hg hgc (XCMPLX_0.inv_isComplex hc)

/-- VALUED_2:31 (Th31) — g (/) (-c) = -(g (/) c). -/
theorem th31 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    fdivc g (XCMPLX_0.neg c) = VALUED_1.fneg (fdivc g c) := by
  unfold fdivc
  rw [XCMPLX_1.th222 hc]
  exact th24 hg hgc (XCMPLX_0.inv_isComplex hc)

/-- VALUED_2:32 (Th32) — g (/) (-c) = (-g) (/) c. -/
theorem th32 {g c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc : XCMPLX_0.isComplex c) :
    fdivc g (XCMPLX_0.neg c) = fdivc (VALUED_1.fneg g) c :=
  (th31 hg hgc hc).trans (th30 hg hgc hc).symm

/-- VALUED_2:33 (Th33) — g ≠ ∅ ∧ g is non-empty ∧ g (/) c1 = g (/) c2 → c1 = c2. -/
theorem th33 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : g ≠ (∅ : TarskiSet.{u})) (hnonempty : ∀ y, y ∈ RELAT_1.rng g → y ≠ (∅ : TarskiSet.{u}))
    (heq : fdivc g c1 = fdivc g c2) :
    c1 = c2 := by
  have hinv := th9 hg hgc (XCMPLX_0.inv_isComplex hc1) (XCMPLX_0.inv_isComplex hc2) hne hnonempty heq
  have := congrArg XCMPLX_0.inv hinv
  rwa [XCMPLX_0.inv_involutive hc1, XCMPLX_0.inv_involutive hc2] at this

/-- VALUED_2:34 (Th34) — (g (#) c1) (/) c2 = g (#) (c1 / c2). -/
theorem th34 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fdivc (VALUED_1.smul c1 g) c2 = VALUED_1.smul (c1 /ᶜ c2) g :=
  th16 hg hgc hc1 (XCMPLX_0.inv_isComplex hc2)

/-- VALUED_2:35 (Th35) — (g (/) c1) (#) c2 = (g (#) c2) (/) c1. -/
theorem th35 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    VALUED_1.smul c2 (fdivc g c1) = fdivc (VALUED_1.smul c2 g) c1 := by
  unfold fdivc
  rw [th16 hg hgc (XCMPLX_0.inv_isComplex hc1) hc2, th16 hg hgc hc2 (XCMPLX_0.inv_isComplex hc1),
      XCMPLX_0.mul_comm (XCMPLX_0.inv_isComplex hc1) hc2]

/-- VALUED_2:36 (Th36) — (g (/) c1) (/) c2 = g (/) (c1 * c2). -/
theorem th36 {g c1 c2 : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fdivc (fdivc g c1) c2 = fdivc g (c1 *ᶜ c2) := by
  unfold fdivc
  rw [th16 hg hgc (XCMPLX_0.inv_isComplex hc1) (XCMPLX_0.inv_isComplex hc2), XCMPLX_1.th204 hc1 hc2]

/-- VALUED_2:37 (Th37) — (g + h) (/) c = g (/) c + h (/) c. -/
theorem th37 {g h c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) (hc : XCMPLX_0.isComplex c) :
    fdivc (VALUED_1.fadd g h) c = VALUED_1.fadd (fdivc g c) (fdivc h c) := by
  refine FUNCT_1.th2 (fdivc_isFunction _ _) (VALUED_1.fadd_isFunction _ _)
    (by rw [th28, VALUED_1.def1_dom, VALUED_1.def1_dom, th28, th28]) fun x hx => ?_
  rw [th28, VALUED_1.def1_dom] at hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [th29 (VALUED_1.fadd_isFunction g h) (VALUED_1.fadd_isComplexValued hg hgc hh hhc) hc ((VALUED_1.def1_dom g h).symm ▸ hx),
      VALUED_1.def1_apply ((VALUED_1.def1_dom g h).symm ▸ hx),
      VALUED_1.def1_apply (by rw [VALUED_1.def1_dom, th28, th28]; exact hx),
      th29 hg hgc hc hxg, th29 hh hhc hc hxh]
  exact (XCMPLX_1.th62 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh) hc).symm

/-- VALUED_2:38 (Th38) — (g - h) (/) c = g (/) c - h (/) c. -/
theorem th38 {g h c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) (hc : XCMPLX_0.isComplex c) :
    fdivc (VALUED_1.fsub g h) c = VALUED_1.fsub (fdivc g c) (fdivc h c) := by
  show fdivc (VALUED_1.fadd g (VALUED_1.fneg h)) c = VALUED_1.fadd (fdivc g c) (VALUED_1.fneg (fdivc h c))
  rw [th37 hg (VALUED_1.fneg_isFunction h) hgc (VALUED_1.fneg_isComplexValued hh hhc) hc, th30 hh hhc hc]

/-- VALUED_2:39 (Th39) — (g (#) h) (/) c = g (#) (h (/) c). -/
theorem th39 {g h c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) (hc : XCMPLX_0.isComplex c) :
    fdivc (VALUED_1.fmul g h) c = VALUED_1.fmul g (fdivc h c) := by
  refine FUNCT_1.th2 (fdivc_isFunction _ _) (VALUED_1.fmul_isFunction _ _)
    (by rw [th28, VALUED_1.def4_dom, VALUED_1.def4_dom, th28]) fun x hx => ?_
  rw [th28, VALUED_1.def4_dom] at hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [th29 (VALUED_1.fmul_isFunction g h) (VALUED_1.fmul_isComplexValued hg hgc hh hhc) hc ((VALUED_1.def4_dom g h).symm ▸ hx),
      VALUED_1.def4_apply ((VALUED_1.def4_dom g h).symm ▸ hx),
      VALUED_1.def4_apply (by rw [VALUED_1.def4_dom, th28]; exact hx),
      th29 hh hhc hc hxh]
  exact (XCMPLX_1.th74 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh) hc).symm

/-- VALUED_2:40 (Th40) — (g /" h) (/) c = g /" (h (#) c). -/
theorem th40 {g h c : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hh : FUNCT_1.isFunction h)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) (hc : XCMPLX_0.isComplex c) :
    fdivc (VALUED_1.fdiv g h) c = VALUED_1.fdiv g (VALUED_1.smul c h) := by
  refine FUNCT_1.th2 (fdivc_isFunction _ _) (VALUED_1.fdiv_isFunction _ _)
    (by rw [th28, fdiv_dom, fdiv_dom, VALUED_1.def5_dom]) fun x hx => ?_
  rw [th28, fdiv_dom] at hx
  have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [th29 (VALUED_1.fdiv_isFunction g h)
        (VALUED_1.fmul_isComplexValued hg hgc (VALUED_1.finv_isFunction h) (VALUED_1.finv_isComplexValued hh hhc)) hc
        ((fdiv_dom g h).symm ▸ hx),
      fdiv_apply hg hh hgc hhc ((fdiv_dom g h).symm ▸ hx),
      fdiv_apply hg (VALUED_1.smul_isFunction c h) hgc (VALUED_1.smul_isComplexValued hc hh hhc)
        (by rw [fdiv_dom, VALUED_1.def5_dom]; exact hx),
      VALUED_1.def5_apply ((VALUED_1.def5_dom c h).symm ▸ hxh),
      XCMPLX_0.mul_comm hc (apply_isComplex hh hhc hxh)]
  exact (XCMPLX_1.th78 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh) hc).symm

/-! ## Definitions 33–48 and Theorems 41–97 — Operations on Functions of Functions -/

/-- VALUED_2:def 33 — <->f : pointwise negation of a complex-functions-valued function. -/
noncomputable def fneg2 (f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun x => VALUED_1.fneg (FUNCT_1.apply f x))

theorem fneg2_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (fneg2 f) :=
  VALUED_1.mkFun_isFunction _ _

theorem def33_dom (f : TarskiSet.{u}) : RELAT_1.dom (fneg2 f) = RELAT_1.dom f :=
  VALUED_1.mkFun_dom _ _

theorem def33_apply {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (fneg2 f) x = VALUED_1.fneg (FUNCT_1.apply f x) :=
  VALUED_1.mkFun_apply hx

theorem fneg2_isComplexFunctionsValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfc : isComplexFunctionsValued f) : isComplexFunctionsValued (fneg2 f) :=
  (def26 (fneg2_isFunction f)).mpr fun x hx => by
    rw [def33_dom] at hx; rw [def33_apply hx]
    have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
    exact ⟨VALUED_1.fneg_isFunction _, VALUED_1.fneg_isComplexValued h1 h2⟩

/-- VALUED_2:41 (Th41) — <-><->f = f. -/
theorem th41 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f) :
    fneg2 (fneg2 f) = f := by
  refine FUNCT_1.th2 (fneg2_isFunction _) hf (by rw [def33_dom, def33_dom]) fun x hx => ?_
  rw [def33_dom, def33_dom] at hx
  rw [def33_apply ((def33_dom f).symm ▸ hx), def33_apply hx]
  have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
  refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) h1 (by rw [fneg_dom, fneg_dom]) fun y hy => ?_
  rw [fneg_dom, fneg_dom] at hy
  rw [fneg_apply (VALUED_1.fneg_isFunction _) (VALUED_1.fneg_isComplexValued h1 h2) ((fneg_dom _).symm ▸ hy),
      fneg_apply h1 h2 hy, XCMPLX_0.neg_involutive (apply_isComplex h1 h2 hy)]

/-- VALUED_2:42 (Th42) — <->f1 = <->f2 → f1 = f2. -/
theorem th42 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2)
    (heq : fneg2 f1 = fneg2 f2) : f1 = f2 := by
  rw [← th41 h1 hc1, ← th41 h2 hc2, heq]

/-- VALUED_2:def 34 — f(-) : pre-composition with pointwise negation on a complex-functions-membered domain. -/
noncomputable def fnegArg (f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun x => FUNCT_1.apply f (VALUED_1.fneg x))

theorem def34_dom (f : TarskiSet.{u}) : RELAT_1.dom (fnegArg f) = RELAT_1.dom f :=
  VALUED_1.mkFun_dom _ _

theorem def34_apply {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (fnegArg f) x = FUNCT_1.apply f (VALUED_1.fneg x) :=
  VALUED_1.mkFun_apply hx

/-- VALUED_2:def 35 — </>f : pointwise reciprocal of a complex-functions-valued function. -/
noncomputable def finv2 (f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun x => VALUED_1.finv (FUNCT_1.apply f x))

theorem finv2_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (finv2 f) :=
  VALUED_1.mkFun_isFunction _ _

theorem def35_dom (f : TarskiSet.{u}) : RELAT_1.dom (finv2 f) = RELAT_1.dom f :=
  VALUED_1.mkFun_dom _ _

theorem def35_apply {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (finv2 f) x = VALUED_1.finv (FUNCT_1.apply f x) :=
  VALUED_1.mkFun_apply hx

/-- VALUED_2:43 (Th43) — </></>f = f. -/
theorem th43 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f) :
    finv2 (finv2 f) = f := by
  refine FUNCT_1.th2 (finv2_isFunction _) hf (by rw [def35_dom, def35_dom]) fun x hx => ?_
  rw [def35_dom, def35_dom] at hx
  rw [def35_apply ((def35_dom f).symm ▸ hx), def35_apply hx]
  have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
  refine FUNCT_1.th2 (VALUED_1.finv_isFunction _) h1 (by rw [VALUED_1.def7_dom, VALUED_1.def7_dom]) fun y hy => ?_
  rw [VALUED_1.def7_dom, VALUED_1.def7_dom] at hy
  rw [VALUED_1.def7_apply ((VALUED_1.def7_dom _).symm ▸ (VALUED_1.def7_dom _).symm ▸ hy),
      VALUED_1.def7_apply ((VALUED_1.def7_dom _).symm ▸ hy),
      XCMPLX_0.inv_involutive (apply_isComplex h1 h2 hy)]

/-- VALUED_2:def 36 — abs(f) : pointwise absolute value of a complex-functions-valued function. -/
noncomputable def fabs2 (f : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun x => VALUED_1.fabs (FUNCT_1.apply f x))

theorem fabs2_isFunction (f : TarskiSet.{u}) : FUNCT_1.isFunction (fabs2 f) :=
  VALUED_1.mkFun_isFunction _ _

theorem def36_dom (f : TarskiSet.{u}) : RELAT_1.dom (fabs2 f) = RELAT_1.dom f :=
  VALUED_1.mkFun_dom _ _

theorem def36_apply {f x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (fabs2 f) x = VALUED_1.fabs (FUNCT_1.apply f x) :=
  VALUED_1.mkFun_apply hx

/-- VALUED_2:44 (Th44) — abs(abs(f)) = abs(f). -/
theorem th44 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f) :
    fabs2 (fabs2 f) = fabs2 f := by
  refine FUNCT_1.th2 (fabs2_isFunction _) (fabs2_isFunction _)
    (by rw [def36_dom, def36_dom]) fun x hx => ?_
  rw [def36_dom, def36_dom] at hx
  rw [def36_apply ((def36_dom f).symm ▸ hx), def36_apply hx]
  have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
  refine FUNCT_1.th2 (VALUED_1.fabs_isFunction _) (VALUED_1.fabs_isFunction _)
    (by rw [VALUED_1.def11_dom, VALUED_1.def11_dom]) fun y hy => ?_
  rw [VALUED_1.def11_dom, VALUED_1.def11_dom] at hy
  have hy1 : y ∈ RELAT_1.dom (VALUED_1.fabs (FUNCT_1.apply f x)) := (VALUED_1.def11_dom _).symm ▸ hy
  have hy2 : y ∈ RELAT_1.dom (VALUED_1.fabs (VALUED_1.fabs (FUNCT_1.apply f x))) := (VALUED_1.def11_dom _).symm ▸ hy1
  rw [VALUED_1.def11_apply hy2, VALUED_1.def11_apply hy1]
  exact COMPLEX1.th43 (COMPLEX1.cabs_isReal _) (COMPLEX1.th46 (apply_isComplex h1 h2 hy))

/-- VALUED_2:def 37 — f [+] c : pointwise scalar shift of each function value. -/
noncomputable def fsadd2 (f c : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun x => VALUED_1.sadd c (FUNCT_1.apply f x))

theorem fsadd2_isFunction (f c : TarskiSet.{u}) : FUNCT_1.isFunction (fsadd2 f c) :=
  VALUED_1.mkFun_isFunction _ _

theorem def37_dom (f c : TarskiSet.{u}) : RELAT_1.dom (fsadd2 f c) = RELAT_1.dom f :=
  VALUED_1.mkFun_dom _ _

theorem def37_apply {f c x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (fsadd2 f c) x = VALUED_1.sadd c (FUNCT_1.apply f x) :=
  VALUED_1.mkFun_apply hx

/-- VALUED_2:45 (Th45) — (f [+] c1) [+] c2 = f [+] (c1 + c2). -/
theorem th45 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fsadd2 (fsadd2 f c1) c2 = fsadd2 f (c1 +ᶜ c2) := by
  refine FUNCT_1.th2 (fsadd2_isFunction _ _) (fsadd2_isFunction _ _)
    (by rw [def37_dom, def37_dom, def37_dom]) fun x hx => ?_
  rw [def37_dom, def37_dom] at hx
  rw [def37_apply ((def37_dom f c1).symm ▸ hx), def37_apply hx, def37_apply hx]
  have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
  exact th12 h1 h2 hc1 hc2

/-- VALUED_2:46 (Th46) — f ≠ ∅ ∧ f is non-empty ∧ f [+] c1 = f [+] c2 → c1 = c2. -/
theorem th46 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hnonempty : ∀ y, y ∈ RELAT_1.rng f → y ≠ (∅ : TarskiSet.{u}))
    (heq : fsadd2 f c1 = fsadd2 f c2) : c1 = c2 := by
  obtain ⟨x, hx, hfxne⟩ := exists_nonzero_of_nonempty hf hne hnonempty
  have h := congrArg (fun g => FUNCT_1.apply g x) heq
  rw [def37_apply hx, def37_apply hx] at h
  have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
  exact th7 h1 h2 hc1 hc2 hfxne h

/-- VALUED_2:def 38 — f [-] c = f [+] (-c). -/
noncomputable def fssub2 (f c : TarskiSet.{u}) : TarskiSet.{u} :=
  fsadd2 f (XCMPLX_0.neg c)

/-- VALUED_2:47 (Th47) — dom (f [-] c) = dom f. -/
theorem th47 (f c : TarskiSet.{u}) : RELAT_1.dom (fssub2 f c) = RELAT_1.dom f :=
  def37_dom f _

/-- VALUED_2:48 (Th48) — x ∈ dom (f [-] c) → (f [-] c).x = f.x - c. -/
theorem th48 {f c x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (fssub2 f c)) :
    FUNCT_1.apply (fssub2 f c) x = VALUED_1.fsubr (FUNCT_1.apply f x) c :=
  def37_apply (th47 f c ▸ hx)

/-- VALUED_2:49 (Th49) — f ≠ ∅ ∧ f is non-empty ∧ f [-] c1 = f [-] c2 → c1 = c2. -/
theorem th49 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hnonempty : ∀ y, y ∈ RELAT_1.rng f → y ≠ (∅ : TarskiSet.{u}))
    (heq : fssub2 f c1 = fssub2 f c2) : c1 = c2 := by
  have hneg := th46 hf hfc (XCMPLX_0.neg_isComplex hc1) (XCMPLX_0.neg_isComplex hc2) hne hnonempty heq
  have := congrArg XCMPLX_0.neg hneg
  rwa [XCMPLX_0.neg_involutive hc1, XCMPLX_0.neg_involutive hc2] at this

/-- VALUED_2:50 (Th50) — (f [+] c1) [-] c2 = f [+] (c1 - c2). -/
theorem th50 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fssub2 (fsadd2 f c1) c2 = fsadd2 f (c1 -ᶜ c2) :=
  th45 hf hfc hc1 (XCMPLX_0.neg_isComplex hc2)

/-- VALUED_2:51 (Th51) — (f [-] c1) [+] c2 = f [-] (c1 - c2). -/
theorem th51 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fsadd2 (fssub2 f c1) c2 = fssub2 f (c1 -ᶜ c2) := by
  unfold fssub2
  rw [th45 hf hfc (XCMPLX_0.neg_isComplex hc1) hc2]
  have heq : XCMPLX_0.neg c1 +ᶜ c2 = XCMPLX_0.neg (c1 -ᶜ c2) := by
    rw [XCMPLX_1.th142 hc1 hc2]; exact XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex hc1) hc2
  rw [heq]

/-- VALUED_2:52 (Th52) — (f [-] c1) [-] c2 = f [-] (c1 + c2). -/
theorem th52 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fssub2 (fssub2 f c1) c2 = fssub2 f (c1 +ᶜ c2) := by
  unfold fssub2
  rw [th45 hf hfc (XCMPLX_0.neg_isComplex hc1) (XCMPLX_0.neg_isComplex hc2)]
  have heq : XCMPLX_0.neg c1 +ᶜ XCMPLX_0.neg c2 = XCMPLX_0.neg (c1 +ᶜ c2) := by
    rw [XCMPLX_0.add_comm hc1 hc2, XCMPLX_1.th160 hc2 hc1]; rfl
  rw [heq]

/-- VALUED_2:def 39 — f [#] c : pointwise scalar multiplication of each function value. -/
noncomputable def fsmul2 (f c : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f) (fun x => VALUED_1.smul c (FUNCT_1.apply f x))

theorem fsmul2_isFunction (f c : TarskiSet.{u}) : FUNCT_1.isFunction (fsmul2 f c) :=
  VALUED_1.mkFun_isFunction _ _

theorem def39_dom (f c : TarskiSet.{u}) : RELAT_1.dom (fsmul2 f c) = RELAT_1.dom f :=
  VALUED_1.mkFun_dom _ _

theorem def39_apply {f c x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom f) :
    FUNCT_1.apply (fsmul2 f c) x = VALUED_1.smul c (FUNCT_1.apply f x) :=
  VALUED_1.mkFun_apply hx

/-- VALUED_2:53 (Th53) — (f [#] c1) [#] c2 = f [#] (c1 * c2). -/
theorem th53 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fsmul2 (fsmul2 f c1) c2 = fsmul2 f (c1 *ᶜ c2) := by
  refine FUNCT_1.th2 (fsmul2_isFunction _ _) (fsmul2_isFunction _ _)
    (by rw [def39_dom, def39_dom, def39_dom]) fun x hx => ?_
  rw [def39_dom, def39_dom] at hx
  rw [def39_apply ((def39_dom f c1).symm ▸ hx), def39_apply hx, def39_apply hx]
  have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
  exact th16 h1 h2 hc1 hc2

/-- VALUED_2:54 (Th54) — Cancellation for f [#] c. -/
theorem th54 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hnonempty : ∀ y, y ∈ RELAT_1.rng f → y ≠ (∅ : TarskiSet.{u}))
    (hval_ne : ∀ x, x ∈ RELAT_1.dom f → ∀ z, z ∈ RELAT_1.rng (FUNCT_1.apply f x) → z ≠ (∅ : TarskiSet.{u}))
    (heq : fsmul2 f c1 = fsmul2 f c2) : c1 = c2 := by
  obtain ⟨x, hx, hfxne⟩ := exists_nonzero_of_nonempty hf hne hnonempty
  have h := congrArg (fun g => FUNCT_1.apply g x) heq
  rw [def39_apply hx, def39_apply hx] at h
  have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
  exact th9 h1 h2 hc1 hc2 hfxne (hval_ne x hx) h

/-- VALUED_2:def 40 — f [/] c = f [#] c". -/
noncomputable def fsdiv2 (f c : TarskiSet.{u}) : TarskiSet.{u} :=
  fsmul2 f (XCMPLX_0.inv c)

/-- VALUED_2:55 (Th55) — dom (f [/] c) = dom f. -/
theorem th55 (f c : TarskiSet.{u}) : RELAT_1.dom (fsdiv2 f c) = RELAT_1.dom f :=
  def39_dom f _

/-- VALUED_2:56 (Th56) — x ∈ dom (f [/] c) → (f [/] c).x = c" (#) f.x. -/
theorem th56 {f c x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (fsdiv2 f c)) :
    FUNCT_1.apply (fsdiv2 f c) x = fdivc (FUNCT_1.apply f x) c :=
  def39_apply (th55 f c ▸ hx)

/-- VALUED_2:57 (Th57) — (f [/] c1) [/] c2 = f [/] (c1 * c2). -/
theorem th57 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2) :
    fsdiv2 (fsdiv2 f c1) c2 = fsdiv2 f (c1 *ᶜ c2) := by
  unfold fsdiv2
  rw [th53 hf hfc (XCMPLX_0.inv_isComplex hc1) (XCMPLX_0.inv_isComplex hc2), XCMPLX_1.th204 hc1 hc2]

/-- VALUED_2:58 (Th58) — Cancellation for f [/] c. -/
theorem th58 {f c1 c2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hfc : isComplexFunctionsValued f)
    (hc1 : XCMPLX_0.isComplex c1) (hc2 : XCMPLX_0.isComplex c2)
    (hne : f ≠ (∅ : TarskiSet.{u})) (hnonempty : ∀ y, y ∈ RELAT_1.rng f → y ≠ (∅ : TarskiSet.{u}))
    (hval_ne : ∀ x, x ∈ RELAT_1.dom f → ∀ z, z ∈ RELAT_1.rng (FUNCT_1.apply f x) → z ≠ (∅ : TarskiSet.{u}))
    (heq : fsdiv2 f c1 = fsdiv2 f c2) : c1 = c2 := by
  have hinv := th54 hf hfc (XCMPLX_0.inv_isComplex hc1) (XCMPLX_0.inv_isComplex hc2) hne hnonempty hval_ne heq
  have := congrArg XCMPLX_0.inv hinv
  rwa [XCMPLX_0.inv_involutive hc1, XCMPLX_0.inv_involutive hc2] at this

/-- VALUED_2:def 41 — f <+> g : pointwise shift of f.x by g.x. -/
noncomputable def ffadd2 (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => VALUED_1.sadd (FUNCT_1.apply g x) (FUNCT_1.apply f x))

theorem ffadd2_isFunction (f g : TarskiSet.{u}) : FUNCT_1.isFunction (ffadd2 f g) :=
  VALUED_1.mkFun_isFunction _ _

theorem def41_dom (f g : TarskiSet.{u}) :
    RELAT_1.dom (ffadd2 f g) = RELAT_1.dom f ∩ RELAT_1.dom g :=
  VALUED_1.mkFun_dom _ _

theorem def41_apply {f g x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (ffadd2 f g)) :
    FUNCT_1.apply (ffadd2 f g) x = VALUED_1.sadd (FUNCT_1.apply g x) (FUNCT_1.apply f x) :=
  VALUED_1.mkFun_apply (def41_dom f g ▸ hx)

/-- VALUED_2:59 (Th59) — (f <+> g) <+> h = f <+> (g + h). -/
theorem th59 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hh : FUNCT_1.isFunction h) (hfc : isComplexFunctionsValued f)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    ffadd2 (ffadd2 f g) h = ffadd2 f (VALUED_1.fadd g h) := by
  refine FUNCT_1.th2 (ffadd2_isFunction _ _) (ffadd2_isFunction _ _)
    (by rw [def41_dom, def41_dom, def41_dom, VALUED_1.def1_dom, XBOOLE_1.th16]) fun x hx => ?_
  have hx1 : x ∈ RELAT_1.dom f ∩ RELAT_1.dom g ∩ RELAT_1.dom h := by
    rwa [def41_dom, def41_dom] at hx
  have ⟨hxfg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx1
  have ⟨hxf, hxg⟩ := (XBOOLE_0.def4 _ _ _).mp hxfg
  have hxgh : x ∈ RELAT_1.dom (VALUED_1.fadd g h) := by
    rw [VALUED_1.def1_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxg, hxh⟩
  rw [def41_apply hx, def41_apply ((def41_dom f g).symm ▸ hxfg),
      def41_apply (by rw [def41_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hxgh⟩),
      VALUED_1.def1_apply hxgh]
  have ⟨hf1, hf2⟩ := (def26 hf).mp hfc x hxf
  exact th12 hf1 hf2 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh)

/-- VALUED_2:60 (Th60) — <->(f <+> g) = (<->f) <+> (-g). -/
theorem th60 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfc : isComplexFunctionsValued f) (hgc : VALUED_0.isComplexValued g) :
    fneg2 (ffadd2 f g) = ffadd2 (fneg2 f) (VALUED_1.fneg g) := by
  refine FUNCT_1.th2 (fneg2_isFunction _) (ffadd2_isFunction _ _)
    (by rw [def33_dom, def41_dom, def41_dom, def33_dom, fneg_dom]) fun x hx => ?_
  rw [def33_dom, def41_dom] at hx
  have ⟨hxf, hxg⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [def33_apply ((def41_dom f g).symm ▸ hx), def41_apply ((def41_dom f g).symm ▸ hx),
      def41_apply (by rw [def41_dom, def33_dom, fneg_dom]; exact hx),
      def33_apply hxf, fneg_apply hg hgc hxg]
  have ⟨hf1, hf2⟩ := (def26 hf).mp hfc x hxf
  exact th10 hf1 hf2 (apply_isComplex hg hgc hxg)

/-- VALUED_2:def 42 — f <-> g = f <+> (-g). -/
noncomputable def ffsub2 (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  ffadd2 f (VALUED_1.fneg g)

/-- VALUED_2:61 (Th61) — dom (f <-> g) = dom f ∩ dom g. -/
theorem th61 (f g : TarskiSet.{u}) :
    RELAT_1.dom (ffsub2 f g) = RELAT_1.dom f ∩ RELAT_1.dom g := by
  unfold ffsub2; rw [def41_dom, fneg_dom]

/-- VALUED_2:62 (Th62) — x ∈ dom (f <-> g) → (f <-> g).x = f.x - g.x. -/
theorem th62 {f g x : TarskiSet.{u}} (hg : FUNCT_1.isFunction g)
    (hgc : VALUED_0.isComplexValued g) (hx : x ∈ RELAT_1.dom (ffsub2 f g)) :
    FUNCT_1.apply (ffsub2 f g) x = VALUED_1.fsubr (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  have hxg : x ∈ RELAT_1.dom g := ((XBOOLE_0.def4 _ _ _).mp (th61 f g ▸ hx)).2
  unfold ffsub2
  rw [def41_apply hx, fneg_apply hg hgc hxg]; rfl

/-- VALUED_2:63 (Th63) — f <-> (-g) = f <+> g. -/
theorem th63 {f g : TarskiSet.{u}} (hg : FUNCT_1.isFunction g) (hgc : VALUED_0.isComplexValued g) :
    ffsub2 f (VALUED_1.fneg g) = ffadd2 f g := by
  unfold ffsub2
  have hnn : VALUED_1.fneg (VALUED_1.fneg g) = g := by
    refine FUNCT_1.th2 (VALUED_1.fneg_isFunction _) hg (by rw [fneg_dom, fneg_dom]) fun x hx => ?_
    rw [fneg_dom, fneg_dom] at hx
    rw [fneg_apply (VALUED_1.fneg_isFunction g) (VALUED_1.fneg_isComplexValued hg hgc) ((fneg_dom g).symm ▸ hx),
        fneg_apply hg hgc hx, XCMPLX_0.neg_involutive (apply_isComplex hg hgc hx)]
  rw [hnn]

/-- VALUED_2:64 (Th64) — <->(f <-> g) = (<->f) <+> g. -/
theorem th64 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfc : isComplexFunctionsValued f) (hgc : VALUED_0.isComplexValued g) :
    fneg2 (ffsub2 f g) = ffadd2 (fneg2 f) g := by
  unfold ffsub2
  rw [th60 hf (VALUED_1.fneg_isFunction g) hfc (VALUED_1.fneg_isComplexValued hg hgc)]
  exact th63 hg hgc

/-- VALUED_2:65 (Th65) — (f <+> g) <-> h = f <+> (g - h). -/
theorem th65 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hh : FUNCT_1.isFunction h) (hfc : isComplexFunctionsValued f)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    ffsub2 (ffadd2 f g) h = ffadd2 f (VALUED_1.fsub g h) :=
  th59 hf hg (VALUED_1.fneg_isFunction h) hfc hgc (VALUED_1.fneg_isComplexValued hh hhc)

/-- VALUED_2:66 (Th66) — (f <-> g) <+> h = f <-> (g - h). -/
theorem th66 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hh : FUNCT_1.isFunction h) (hfc : isComplexFunctionsValued f)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    ffadd2 (ffsub2 f g) h = ffsub2 f (VALUED_1.fsub g h) := by
  unfold ffsub2
  rw [th59 hf (VALUED_1.fneg_isFunction g) hh hfc (VALUED_1.fneg_isComplexValued hg hgc) hhc]
  have heq : VALUED_1.fadd (VALUED_1.fneg g) h = VALUED_1.fneg (VALUED_1.fsub g h) := by
    rw [← th18 hh hg hhc hgc]
    refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fsub_isFunction _ _)
      (by rw [VALUED_1.def1_dom, fneg_dom, fsub_dom, XBOOLE_0.inter_comm]) fun x hx => ?_
    rw [VALUED_1.def1_dom, fneg_dom] at hx
    have ⟨hxg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    rw [VALUED_1.def1_apply (by rw [VALUED_1.def1_dom, fneg_dom]; exact hx),
        fneg_apply hg hgc hxg,
        fsub_apply hh hg hhc hgc (by rw [fsub_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxh, hxg⟩),
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (apply_isComplex hg hgc hxg)) (apply_isComplex hh hhc hxh)]
    rfl
  rw [heq]

/-- VALUED_2:67 (Th67) — (f <-> g) <-> h = f <-> (g + h). -/
theorem th67 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hh : FUNCT_1.isFunction h) (hfc : isComplexFunctionsValued f)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    ffsub2 (ffsub2 f g) h = ffsub2 f (VALUED_1.fadd g h) := by
  unfold ffsub2
  rw [th59 hf (VALUED_1.fneg_isFunction g) (VALUED_1.fneg_isFunction h) hfc
        (VALUED_1.fneg_isComplexValued hg hgc) (VALUED_1.fneg_isComplexValued hh hhc),
      th17 hg hh hgc hhc]
  rfl

/-- VALUED_2:def 43 — f <#> g : pointwise scaling of f.x by g.x. -/
noncomputable def ffmul2 (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => VALUED_1.smul (FUNCT_1.apply g x) (FUNCT_1.apply f x))

theorem ffmul2_isFunction (f g : TarskiSet.{u}) : FUNCT_1.isFunction (ffmul2 f g) :=
  VALUED_1.mkFun_isFunction _ _

theorem def43_dom (f g : TarskiSet.{u}) :
    RELAT_1.dom (ffmul2 f g) = RELAT_1.dom f ∩ RELAT_1.dom g :=
  VALUED_1.mkFun_dom _ _

theorem def43_apply {f g x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (ffmul2 f g)) :
    FUNCT_1.apply (ffmul2 f g) x = VALUED_1.smul (FUNCT_1.apply g x) (FUNCT_1.apply f x) :=
  VALUED_1.mkFun_apply (def43_dom f g ▸ hx)

/-- VALUED_2:68 (Th68) — f <#> (-g) = (<->f) <#> g. -/
theorem th68 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfc : isComplexFunctionsValued f) (hgc : VALUED_0.isComplexValued g) :
    ffmul2 f (VALUED_1.fneg g) = ffmul2 (fneg2 f) g := by
  refine FUNCT_1.th2 (ffmul2_isFunction _ _) (ffmul2_isFunction _ _)
    (by rw [def43_dom, fneg_dom, def43_dom, def33_dom]) fun x hx => ?_
  rw [def43_dom, fneg_dom] at hx
  have ⟨hxf, hxg⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [def43_apply (by rw [def43_dom, fneg_dom]; exact hx), fneg_apply hg hgc hxg,
      def43_apply (by rw [def43_dom, def33_dom]; exact hx), def33_apply hxf]
  have ⟨hf1, hf2⟩ := (def26 hf).mp hfc x hxf
  exact (th22 hf1 hf2 (apply_isComplex hg hgc hxg)).symm

/-- VALUED_2:69 (Th69) — f <#> (-g) = <->(f <#> g). -/
theorem th69 {f g : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hfc : isComplexFunctionsValued f) (hgc : VALUED_0.isComplexValued g) :
    ffmul2 f (VALUED_1.fneg g) = fneg2 (ffmul2 f g) := by
  refine FUNCT_1.th2 (ffmul2_isFunction _ _) (fneg2_isFunction _)
    (by rw [def43_dom, fneg_dom, def33_dom, def43_dom]) fun x hx => ?_
  rw [def43_dom, fneg_dom] at hx
  have ⟨hxf, hxg⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [def43_apply (by rw [def43_dom, fneg_dom]; exact hx), fneg_apply hg hgc hxg,
      def33_apply ((def43_dom f g).symm ▸ hx), def43_apply ((def43_dom f g).symm ▸ hx)]
  have ⟨hf1, hf2⟩ := (def26 hf).mp hfc x hxf
  exact th24 hf1 hf2 (apply_isComplex hg hgc hxg)

/-- VALUED_2:70 (Th70) — (f <#> g) <#> h = f <#> (g (#) h). -/
theorem th70 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hh : FUNCT_1.isFunction h) (hfc : isComplexFunctionsValued f)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    ffmul2 (ffmul2 f g) h = ffmul2 f (VALUED_1.fmul g h) := by
  refine FUNCT_1.th2 (ffmul2_isFunction _ _) (ffmul2_isFunction _ _)
    (by rw [def43_dom, def43_dom, def43_dom, VALUED_1.def4_dom, XBOOLE_1.th16]) fun x hx => ?_
  have hx1 : x ∈ RELAT_1.dom f ∩ RELAT_1.dom g ∩ RELAT_1.dom h := by
    rwa [def43_dom, def43_dom] at hx
  have ⟨hxfg, hxh⟩ := (XBOOLE_0.def4 _ _ _).mp hx1
  have ⟨hxf, hxg⟩ := (XBOOLE_0.def4 _ _ _).mp hxfg
  have hxgh : x ∈ RELAT_1.dom (VALUED_1.fmul g h) := by
    rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxg, hxh⟩
  rw [def43_apply hx, def43_apply ((def43_dom f g).symm ▸ hxfg),
      def43_apply (by rw [def43_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hxgh⟩),
      VALUED_1.def4_apply hxgh]
  have ⟨hf1, hf2⟩ := (def26 hf).mp hfc x hxf
  exact th16 hf1 hf2 (apply_isComplex hg hgc hxg) (apply_isComplex hh hhc hxh)

/-- VALUED_2:def 44 — f </> g = f <#> (g"). -/
noncomputable def ffdiv2 (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  ffmul2 f (VALUED_1.finv g)

/-- VALUED_2:71 (Th71) — dom (f </> g) = dom f ∩ dom g. -/
theorem th71 (f g : TarskiSet.{u}) :
    RELAT_1.dom (ffdiv2 f g) = RELAT_1.dom f ∩ RELAT_1.dom g := by
  unfold ffdiv2; rw [def43_dom, VALUED_1.def7_dom]

/-- VALUED_2:72 (Th72) — x ∈ dom (f </> g) → (f </> g).x = f.x (/) g.x. -/
theorem th72 {f g x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (ffdiv2 f g)) :
    FUNCT_1.apply (ffdiv2 f g) x = fdivc (FUNCT_1.apply f x) (FUNCT_1.apply g x) := by
  have hxg : x ∈ RELAT_1.dom g := ((XBOOLE_0.def4 _ _ _).mp (th71 f g ▸ hx)).2
  unfold ffdiv2
  rw [def43_apply hx, VALUED_1.def7_apply ((VALUED_1.def7_dom g).symm ▸ hxg)]; rfl

/-- VALUED_2:73 (Th73) — (f <#> g) </> h = f <#> (g /" h). -/
theorem th73 {f g h : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hh : FUNCT_1.isFunction h) (hfc : isComplexFunctionsValued f)
    (hgc : VALUED_0.isComplexValued g) (hhc : VALUED_0.isComplexValued h) :
    ffdiv2 (ffmul2 f g) h = ffmul2 f (VALUED_1.fdiv g h) :=
  th70 hf hg (VALUED_1.finv_isFunction h) hfc hgc (VALUED_1.finv_isComplexValued hh hhc)

/-- VALUED_2:def 45 — f <++> g : pointwise function addition of two complex-functions-valued functions. -/
noncomputable def f2add (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => VALUED_1.fadd (FUNCT_1.apply f x) (FUNCT_1.apply g x))

theorem f2add_isFunction (f g : TarskiSet.{u}) : FUNCT_1.isFunction (f2add f g) :=
  VALUED_1.mkFun_isFunction _ _

theorem def45_dom (f g : TarskiSet.{u}) :
    RELAT_1.dom (f2add f g) = RELAT_1.dom f ∩ RELAT_1.dom g :=
  VALUED_1.mkFun_dom _ _

theorem def45_apply {f g x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (f2add f g)) :
    FUNCT_1.apply (f2add f g) x = VALUED_1.fadd (FUNCT_1.apply f x) (FUNCT_1.apply g x) :=
  VALUED_1.mkFun_apply (def45_dom f g ▸ hx)

private theorem fadd_comm {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_1.fadd f1 f2 = VALUED_1.fadd f2 f1 := by
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fadd_isFunction _ _)
    (by rw [VALUED_1.def1_dom, VALUED_1.def1_dom, XBOOLE_0.inter_comm]) fun x hx => ?_
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def1_dom f1 f2 ▸ hx)
  rw [VALUED_1.def1_apply hx,
      VALUED_1.def1_apply (by rw [VALUED_1.def1_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hx1⟩),
      XCMPLX_0.add_comm (apply_isComplex h1 hc1 hx1) (apply_isComplex h2 hc2 hx2)]

private theorem fadd_assoc {f1 f2 f3 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (h3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fadd (VALUED_1.fadd f1 f2) f3 = VALUED_1.fadd f1 (VALUED_1.fadd f2 f3) := by
  refine FUNCT_1.th2 (VALUED_1.fadd_isFunction _ _) (VALUED_1.fadd_isFunction _ _)
    (by rw [VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, XBOOLE_1.th16]) fun x hx => ?_
  rw [VALUED_1.def1_dom, VALUED_1.def1_dom] at hx
  have ⟨hx12, hx3⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx12
  have hx23 : x ∈ RELAT_1.dom (VALUED_1.fadd f2 f3) := by rw [VALUED_1.def1_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hx3⟩
  rw [VALUED_1.def1_apply (by rw [VALUED_1.def1_dom, VALUED_1.def1_dom]; exact hx),
      VALUED_1.def1_apply ((VALUED_1.def1_dom f1 f2).symm ▸ hx12),
      VALUED_1.def1_apply (by rw [VALUED_1.def1_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx23⟩),
      VALUED_1.def1_apply hx23]
  exact (XCMPLX_1.th1 (apply_isComplex h1 hc1 hx1) (apply_isComplex h2 hc2 hx2) (apply_isComplex h3 hc3 hx3)).symm

/-- VALUED_2:74 (Th74) — f1 <++> f2 = f2 <++> f1. -/
theorem th74 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2add f1 f2 = f2add f2 f1 := by
  refine FUNCT_1.th2 (f2add_isFunction _ _) (f2add_isFunction _ _)
    (by rw [def45_dom, def45_dom, XBOOLE_0.inter_comm]) fun x hx => ?_
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp (def45_dom f1 f2 ▸ hx)
  rw [def45_apply hx, def45_apply (by rw [def45_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hx1⟩)]
  have ⟨hf1, hfc1⟩ := (def26 h1).mp hc1 x hx1
  have ⟨hf2, hfc2⟩ := (def26 h2).mp hc2 x hx2
  exact fadd_comm hf1 hf2 hfc1 hfc2

/-- VALUED_2:75 (Th75) — (f <++> f1) <++> f2 = f <++> (f1 <++> f2). -/
theorem th75 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2add (f2add f f1) f2 = f2add f (f2add f1 f2) := by
  refine FUNCT_1.th2 (f2add_isFunction _ _) (f2add_isFunction _ _)
    (by rw [def45_dom, def45_dom, def45_dom, def45_dom, XBOOLE_1.th16]) fun x hx => ?_
  have hx' : x ∈ RELAT_1.dom f ∩ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by rwa [def45_dom, def45_dom] at hx
  have ⟨hxf1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx'
  have ⟨hxf, hx1⟩ := (XBOOLE_0.def4 _ _ _).mp hxf1
  have hx12 : x ∈ RELAT_1.dom (f2add f1 f2) := by rw [def45_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx2⟩
  rw [def45_apply hx, def45_apply ((def45_dom f f1).symm ▸ hxf1),
      def45_apply (by rw [def45_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hx12⟩),
      def45_apply hx12]
  have ⟨a1, a2⟩ := (def26 hf).mp hfc x hxf
  have ⟨b1, b2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨c1, c2⟩ := (def26 h2).mp hc2 x hx2
  exact fadd_assoc a1 b1 c1 a2 b2 c2

/-- VALUED_2:76 (Th76) — <->(f1 <++> f2) = (<->f1) <++> (<->f2). -/
theorem th76 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    fneg2 (f2add f1 f2) = f2add (fneg2 f1) (fneg2 f2) := by
  refine FUNCT_1.th2 (fneg2_isFunction _) (f2add_isFunction _ _)
    (by rw [def33_dom, def45_dom, def45_dom, def33_dom, def33_dom]) fun x hx => ?_
  rw [def33_dom, def45_dom] at hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [def33_apply ((def45_dom f1 f2).symm ▸ hx), def45_apply ((def45_dom f1 f2).symm ▸ hx),
      def45_apply (by rw [def45_dom, def33_dom, def33_dom]; exact hx),
      def33_apply hx1, def33_apply hx2]
  have ⟨a1, a2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨b1, b2⟩ := (def26 h2).mp hc2 x hx2
  exact th17 a1 b1 a2 b2

/-- VALUED_2:def 46 — f <--> g : pointwise function subtraction of two complex-functions-valued functions. -/
noncomputable def f2sub (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => VALUED_1.fsub (FUNCT_1.apply f x) (FUNCT_1.apply g x))

theorem f2sub_isFunction (f g : TarskiSet.{u}) : FUNCT_1.isFunction (f2sub f g) :=
  VALUED_1.mkFun_isFunction _ _

theorem def46_dom (f g : TarskiSet.{u}) :
    RELAT_1.dom (f2sub f g) = RELAT_1.dom f ∩ RELAT_1.dom g :=
  VALUED_1.mkFun_dom _ _

theorem def46_apply {f g x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (f2sub f g)) :
    FUNCT_1.apply (f2sub f g) x = VALUED_1.fsub (FUNCT_1.apply f x) (FUNCT_1.apply g x) :=
  VALUED_1.mkFun_apply (def46_dom f g ▸ hx)

private theorem f2sub_eq_f2add_fneg2 (f g : TarskiSet.{u}) :
    f2sub f g = f2add f (fneg2 g) := by
  refine FUNCT_1.th2 (f2sub_isFunction _ _) (f2add_isFunction _ _)
    (by rw [def46_dom, def45_dom, def33_dom]) fun x hx => ?_
  have hx' : x ∈ RELAT_1.dom f ∩ RELAT_1.dom g := def46_dom f g ▸ hx
  have ⟨_, hxg⟩ := (XBOOLE_0.def4 _ _ _).mp hx'
  rw [def46_apply hx, def45_apply (by rw [def45_dom, def33_dom]; exact hx'), def33_apply hxg]; rfl

/-- VALUED_2:77 (Th77) — f1 <--> f2 = <->(f2 <--> f1). -/
theorem th77 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2sub f1 f2 = fneg2 (f2sub f2 f1) := by
  rw [f2sub_eq_f2add_fneg2 f1 f2, f2sub_eq_f2add_fneg2 f2 f1,
      th76 h2 (fneg2_isFunction f1) hc2 (fneg2_isComplexFunctionsValued h1 hc1),
      th41 h1 hc1, th74 h1 (fneg2_isFunction f2) hc1 (fneg2_isComplexFunctionsValued h2 hc2)]

/-- VALUED_2:78 (Th78) — <->(f1 <--> f2) = (<->f1) <++> f2. -/
theorem th78 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    fneg2 (f2sub f1 f2) = f2add (fneg2 f1) f2 := by
  rw [f2sub_eq_f2add_fneg2 f1 f2,
      th76 h1 (fneg2_isFunction f2) hc1 (fneg2_isComplexFunctionsValued h2 hc2),
      th41 h2 hc2]

/-- VALUED_2:79 (Th79) — (f <++> f1) <--> f2 = f <++> (f1 <--> f2). -/
theorem th79 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2sub (f2add f f1) f2 = f2add f (f2sub f1 f2) := by
  rw [f2sub_eq_f2add_fneg2, f2sub_eq_f2add_fneg2]
  exact th75 hf h1 (fneg2_isFunction f2) hfc hc1 (fneg2_isComplexFunctionsValued h2 hc2)

/-- VALUED_2:80 (Th80) — (f <--> f1) <++> f2 = f <--> (f1 <--> f2). -/
theorem th80 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2add (f2sub f f1) f2 = f2sub f (f2sub f1 f2) := by
  rw [f2sub_eq_f2add_fneg2 f f1,
      th75 hf (fneg2_isFunction f1) h2 hfc (fneg2_isComplexFunctionsValued h1 hc1) hc2,
      ← th78 h1 h2 hc1 hc2, ← f2sub_eq_f2add_fneg2]

/-- VALUED_2:81 (Th81) — (f <--> f1) <--> f2 = f <--> (f1 <++> f2). -/
theorem th81 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2sub (f2sub f f1) f2 = f2sub f (f2add f1 f2) := by
  rw [f2sub_eq_f2add_fneg2, f2sub_eq_f2add_fneg2, f2sub_eq_f2add_fneg2,
      th75 hf (fneg2_isFunction f1) (fneg2_isFunction f2) hfc
        (fneg2_isComplexFunctionsValued h1 hc1) (fneg2_isComplexFunctionsValued h2 hc2),
      ← th76 h1 h2 hc1 hc2]

/-- VALUED_2:82 (Th82) — (f <--> f1) <--> f2 = (f <--> f2) <--> f1. -/
theorem th82 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2sub (f2sub f f1) f2 = f2sub (f2sub f f2) f1 := by
  rw [th81 hf h1 h2 hfc hc1 hc2, th74 h1 h2 hc1 hc2, ← th81 hf h2 h1 hfc hc2 hc1]

/-- VALUED_2:def 47 — f <##> g : pointwise function multiplication of two complex-functions-valued functions. -/
noncomputable def f2mul (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => VALUED_1.fmul (FUNCT_1.apply f x) (FUNCT_1.apply g x))

theorem f2mul_isFunction (f g : TarskiSet.{u}) : FUNCT_1.isFunction (f2mul f g) :=
  VALUED_1.mkFun_isFunction _ _

theorem def47_dom (f g : TarskiSet.{u}) :
    RELAT_1.dom (f2mul f g) = RELAT_1.dom f ∩ RELAT_1.dom g :=
  VALUED_1.mkFun_dom _ _

theorem def47_apply {f g x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (f2mul f g)) :
    FUNCT_1.apply (f2mul f g) x = VALUED_1.fmul (FUNCT_1.apply f x) (FUNCT_1.apply g x) :=
  VALUED_1.mkFun_apply (def47_dom f g ▸ hx)

private theorem fmul_comm {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_1.fmul f1 f2 = VALUED_1.fmul f2 f1 := by
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _)
    (by rw [VALUED_1.def4_dom, VALUED_1.def4_dom, XBOOLE_0.inter_comm]) fun x hx => ?_
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp (VALUED_1.def4_dom f1 f2 ▸ hx)
  rw [VALUED_1.def4_apply hx,
      VALUED_1.def4_apply (by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hx1⟩),
      XCMPLX_0.mul_comm (apply_isComplex h1 hc1 hx1) (apply_isComplex h2 hc2 hx2)]

private theorem fmul_assoc {f1 f2 f3 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (h3 : FUNCT_1.isFunction f3)
    (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) (hc3 : VALUED_0.isComplexValued f3) :
    VALUED_1.fmul (VALUED_1.fmul f1 f2) f3 = VALUED_1.fmul f1 (VALUED_1.fmul f2 f3) := by
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fmul_isFunction _ _)
    (by rw [VALUED_1.def4_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, VALUED_1.def4_dom, XBOOLE_1.th16]) fun x hx => ?_
  rw [VALUED_1.def4_dom, VALUED_1.def4_dom] at hx
  have ⟨hx12, hx3⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx12
  have hx23 : x ∈ RELAT_1.dom (VALUED_1.fmul f2 f3) := by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hx3⟩
  rw [VALUED_1.def4_apply (by rw [VALUED_1.def4_dom, VALUED_1.def4_dom]; exact hx),
      VALUED_1.def4_apply ((VALUED_1.def4_dom f1 f2).symm ▸ hx12),
      VALUED_1.def4_apply (by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx23⟩),
      VALUED_1.def4_apply hx23]
  exact (XCMPLX_1.th4 (apply_isComplex h1 hc1 hx1) (apply_isComplex h2 hc2 hx2) (apply_isComplex h3 hc3 hx3)).symm

private theorem fmul_fadd_distrib {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hfc : VALUED_0.isComplexValued f) (hc1 : VALUED_0.isComplexValued f1) (hc2 : VALUED_0.isComplexValued f2) :
    VALUED_1.fmul f (VALUED_1.fadd f1 f2) = VALUED_1.fadd (VALUED_1.fmul f f1) (VALUED_1.fmul f f2) := by
  refine FUNCT_1.th2 (VALUED_1.fmul_isFunction _ _) (VALUED_1.fadd_isFunction _ _)
    (by
      rw [VALUED_1.def4_dom, VALUED_1.def1_dom, VALUED_1.def1_dom, VALUED_1.def4_dom, VALUED_1.def4_dom]
      apply eq_of_mem; intro x; simp only [XBOOLE_0.def4]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h1, h3⟩, fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩⟩) fun x hx => ?_
  rw [VALUED_1.def4_dom, VALUED_1.def1_dom] at hx
  have ⟨hxf, hx12⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx12
  have hxf1 : x ∈ RELAT_1.dom (VALUED_1.fmul f f1) := by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hx1⟩
  have hxf2 : x ∈ RELAT_1.dom (VALUED_1.fmul f f2) := by rw [VALUED_1.def4_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hx2⟩
  rw [VALUED_1.def4_apply (by rw [VALUED_1.def4_dom, VALUED_1.def1_dom]; exact hx),
      VALUED_1.def1_apply ((VALUED_1.def1_dom f1 f2).symm ▸ hx12),
      VALUED_1.def1_apply (by rw [VALUED_1.def1_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf1, hxf2⟩),
      VALUED_1.def4_apply hxf1, VALUED_1.def4_apply hxf2]
  exact XCMPLX_1.th8 (apply_isComplex hf hfc hxf) (apply_isComplex h1 hc1 hx1) (apply_isComplex h2 hc2 hx2)

/-- VALUED_2:83 (Th83) — f1 <##> f2 = f2 <##> f1. -/
theorem th83 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul f1 f2 = f2mul f2 f1 := by
  refine FUNCT_1.th2 (f2mul_isFunction _ _) (f2mul_isFunction _ _)
    (by rw [def47_dom, def47_dom, XBOOLE_0.inter_comm]) fun x hx => ?_
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp (def47_dom f1 f2 ▸ hx)
  rw [def47_apply hx, def47_apply (by rw [def47_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx2, hx1⟩)]
  have ⟨a1, a2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨b1, b2⟩ := (def26 h2).mp hc2 x hx2
  exact fmul_comm a1 b1 a2 b2

/-- VALUED_2:84 (Th84) — (f <##> f1) <##> f2 = f <##> (f1 <##> f2). -/
theorem th84 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul (f2mul f f1) f2 = f2mul f (f2mul f1 f2) := by
  refine FUNCT_1.th2 (f2mul_isFunction _ _) (f2mul_isFunction _ _)
    (by rw [def47_dom, def47_dom, def47_dom, def47_dom, XBOOLE_1.th16]) fun x hx => ?_
  have hx' : x ∈ RELAT_1.dom f ∩ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by rwa [def47_dom, def47_dom] at hx
  have ⟨hxf1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx'
  have ⟨hxf, hx1⟩ := (XBOOLE_0.def4 _ _ _).mp hxf1
  have hx12 : x ∈ RELAT_1.dom (f2mul f1 f2) := by rw [def47_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx2⟩
  rw [def47_apply hx, def47_apply ((def47_dom f f1).symm ▸ hxf1),
      def47_apply (by rw [def47_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hx12⟩),
      def47_apply hx12]
  have ⟨a1, a2⟩ := (def26 hf).mp hfc x hxf
  have ⟨b1, b2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨c1, c2⟩ := (def26 h2).mp hc2 x hx2
  exact fmul_assoc a1 b1 c1 a2 b2 c2

/-- VALUED_2:85 (Th85) — (<->f1) <##> f2 = <->(f1 <##> f2). -/
theorem th85 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul (fneg2 f1) f2 = fneg2 (f2mul f1 f2) := by
  refine FUNCT_1.th2 (f2mul_isFunction _ _) (fneg2_isFunction _)
    (by rw [def47_dom, def33_dom, def33_dom, def47_dom]) fun x hx => ?_
  rw [def47_dom, def33_dom] at hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [def47_apply (by rw [def47_dom, def33_dom]; exact hx), def33_apply hx1,
      def33_apply ((def47_dom f1 f2).symm ▸ hx), def47_apply ((def47_dom f1 f2).symm ▸ hx)]
  have ⟨a1, a2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨b1, b2⟩ := (def26 h2).mp hc2 x hx2
  exact (th25 a1 b1 a2 b2).symm

/-- VALUED_2:86 (Th86) — f1 <##> (<->f2) = <->(f1 <##> f2). -/
theorem th86 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul f1 (fneg2 f2) = fneg2 (f2mul f1 f2) := by
  rw [th83 h1 (fneg2_isFunction f2) hc1 (fneg2_isComplexFunctionsValued h2 hc2),
      th85 h2 h1 hc2 hc1, th83 h2 h1 hc2 hc1]

/-- VALUED_2:87 (Th87) — f <##> (f1 <++> f2) = (f <##> f1) <++> (f <##> f2). -/
theorem th87 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul f (f2add f1 f2) = f2add (f2mul f f1) (f2mul f f2) := by
  refine FUNCT_1.th2 (f2mul_isFunction _ _) (f2add_isFunction _ _)
    (by
      rw [def47_dom, def45_dom, def45_dom, def47_dom, def47_dom]
      apply eq_of_mem; intro x; simp only [XBOOLE_0.def4]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h1, h3⟩, fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩⟩) fun x hx => ?_
  rw [def47_dom, def45_dom] at hx
  have ⟨hxf, hx12⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx12
  have hxf1 : x ∈ RELAT_1.dom (f2mul f f1) := by rw [def47_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hx1⟩
  have hxf2 : x ∈ RELAT_1.dom (f2mul f f2) := by rw [def47_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hx2⟩
  rw [def47_apply (by rw [def47_dom, def45_dom]; exact hx),
      def45_apply ((def45_dom f1 f2).symm ▸ hx12),
      def45_apply (by rw [def45_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf1, hxf2⟩),
      def47_apply hxf1, def47_apply hxf2]
  have ⟨a1, a2⟩ := (def26 hf).mp hfc x hxf
  have ⟨b1, b2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨c1, c2⟩ := (def26 h2).mp hc2 x hx2
  exact fmul_fadd_distrib a1 b1 c1 a2 b2 c2

/-- VALUED_2:88 (Th88) — (f1 <++> f2) <##> f = (f1 <##> f) <++> (f2 <##> f). -/
theorem th88 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul (f2add f1 f2) f = f2add (f2mul f1 f) (f2mul f2 f) := by
  have h12c : isComplexFunctionsValued (f2add f1 f2) :=
    (def26 (f2add_isFunction f1 f2)).mpr fun x hx => by
      have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp (def45_dom f1 f2 ▸ hx)
      rw [def45_apply hx]
      have ⟨a1, a2⟩ := (def26 h1).mp hc1 x hx1
      have ⟨b1, b2⟩ := (def26 h2).mp hc2 x hx2
      exact ⟨VALUED_1.fadd_isFunction _ _, VALUED_1.fadd_isComplexValued a1 a2 b1 b2⟩
  rw [th83 (f2add_isFunction f1 f2) hf h12c hfc, th87 hf h1 h2 hfc hc1 hc2,
      th83 hf h1 hfc hc1, th83 hf h2 hfc hc2]

/-- VALUED_2:89 (Th89) — f <##> (f1 <--> f2) = (f <##> f1) <--> (f <##> f2). -/
theorem th89 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul f (f2sub f1 f2) = f2sub (f2mul f f1) (f2mul f f2) := by
  rw [f2sub_eq_f2add_fneg2 f1 f2, f2sub_eq_f2add_fneg2,
      th87 hf h1 (fneg2_isFunction f2) hfc hc1 (fneg2_isComplexFunctionsValued h2 hc2),
      th86 hf h2 hfc hc2]

/-- VALUED_2:90 (Th90) — (f1 <--> f2) <##> f = (f1 <##> f) <--> (f2 <##> f). -/
theorem th90 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul (f2sub f1 f2) f = f2sub (f2mul f1 f) (f2mul f2 f) := by
  rw [f2sub_eq_f2add_fneg2 f1 f2, f2sub_eq_f2add_fneg2,
      th88 hf h1 (fneg2_isFunction f2) hfc hc1 (fneg2_isComplexFunctionsValued h2 hc2),
      th85 h2 hf hc2 hfc]

/-- VALUED_2:def 48 — f <//> g : pointwise function division of two complex-functions-valued functions. -/
noncomputable def f2div (f g : TarskiSet.{u}) : TarskiSet.{u} :=
  VALUED_1.mkFun (RELAT_1.dom f ∩ RELAT_1.dom g)
    (fun x => VALUED_1.fdiv (FUNCT_1.apply f x) (FUNCT_1.apply g x))

theorem f2div_isFunction (f g : TarskiSet.{u}) : FUNCT_1.isFunction (f2div f g) :=
  VALUED_1.mkFun_isFunction _ _

theorem def48_dom (f g : TarskiSet.{u}) :
    RELAT_1.dom (f2div f g) = RELAT_1.dom f ∩ RELAT_1.dom g :=
  VALUED_1.mkFun_dom _ _

theorem def48_apply {f g x : TarskiSet.{u}} (hx : x ∈ RELAT_1.dom (f2div f g)) :
    FUNCT_1.apply (f2div f g) x = VALUED_1.fdiv (FUNCT_1.apply f x) (FUNCT_1.apply g x) :=
  VALUED_1.mkFun_apply (def48_dom f g ▸ hx)

private theorem f2div_eq_f2mul_finv2 (f g : TarskiSet.{u}) :
    f2div f g = f2mul f (finv2 g) := by
  refine FUNCT_1.th2 (f2div_isFunction _ _) (f2mul_isFunction _ _)
    (by rw [def48_dom, def47_dom, def35_dom]) fun x hx => ?_
  have hx' : x ∈ RELAT_1.dom f ∩ RELAT_1.dom g := def48_dom f g ▸ hx
  have ⟨_, hxg⟩ := (XBOOLE_0.def4 _ _ _).mp hx'
  rw [def48_apply hx, def47_apply (by rw [def47_dom, def35_dom]; exact hx'), def35_apply hxg]; rfl

private theorem finv2_isComplexFunctionsValued {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hfc : isComplexFunctionsValued f) : isComplexFunctionsValued (finv2 f) :=
  (def26 (finv2_isFunction f)).mpr fun x hx => by
    rw [def35_dom] at hx; rw [def35_apply hx]
    have ⟨h1, h2⟩ := (def26 hf).mp hfc x hx
    exact ⟨VALUED_1.finv_isFunction _, VALUED_1.finv_isComplexValued h1 h2⟩

/-- VALUED_2:91 (Th91) — (<->f1) <//> f2 = <->(f1 <//> f2). -/
theorem th91 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2div (fneg2 f1) f2 = fneg2 (f2div f1 f2) := by
  rw [f2div_eq_f2mul_finv2, f2div_eq_f2mul_finv2]
  exact th85 h1 (finv2_isFunction f2) hc1 (finv2_isComplexFunctionsValued h2 hc2)

/-- VALUED_2:92 (Th92) — f1 <//> (<->f2) = <->(f1 <//> f2). -/
theorem th92 {f1 f2 : TarskiSet.{u}} (h1 : FUNCT_1.isFunction f1) (h2 : FUNCT_1.isFunction f2)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2div f1 (fneg2 f2) = fneg2 (f2div f1 f2) := by
  refine FUNCT_1.th2 (f2div_isFunction _ _) (fneg2_isFunction _)
    (by rw [def48_dom, def33_dom, def33_dom, def48_dom]) fun x hx => ?_
  rw [def48_dom, def33_dom] at hx
  have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  rw [def48_apply (by rw [def48_dom, def33_dom]; exact hx), def33_apply hx2,
      def33_apply ((def48_dom f1 f2).symm ▸ hx), def48_apply ((def48_dom f1 f2).symm ▸ hx)]
  have ⟨a1, a2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨b1, b2⟩ := (def26 h2).mp hc2 x hx2
  exact (th27 a1 b1 a2 b2).symm

/-- VALUED_2:93 (Th93) — (f <##> f1) <//> f2 = f <##> (f1 <//> f2). -/
theorem th93 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2div (f2mul f f1) f2 = f2mul f (f2div f1 f2) := by
  rw [f2div_eq_f2mul_finv2, f2div_eq_f2mul_finv2]
  exact th84 hf h1 (finv2_isFunction f2) hfc hc1 (finv2_isComplexFunctionsValued h2 hc2)

/-- VALUED_2:94 (Th94) — (f <//> f1) <##> f2 = (f <##> f2) <//> f1. -/
theorem th94 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2mul (f2div f f1) f2 = f2div (f2mul f f2) f1 := by
  rw [f2div_eq_f2mul_finv2, f2div_eq_f2mul_finv2,
      th84 hf (finv2_isFunction f1) h2 hfc (finv2_isComplexFunctionsValued h1 hc1) hc2,
      th83 (finv2_isFunction f1) h2 (finv2_isComplexFunctionsValued h1 hc1) hc2,
      ← th84 hf h2 (finv2_isFunction f1) hfc hc2 (finv2_isComplexFunctionsValued h1 hc1)]

/-- VALUED_2:95 (Th95) — (f <//> f1) <//> f2 = f <//> (f1 <##> f2). -/
theorem th95 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2div (f2div f f1) f2 = f2div f (f2mul f1 f2) := by
  refine FUNCT_1.th2 (f2div_isFunction _ _) (f2div_isFunction _ _)
    (by rw [def48_dom, def48_dom, def48_dom, def47_dom, XBOOLE_1.th16]) fun x hx => ?_
  have hx' : x ∈ RELAT_1.dom f ∩ RELAT_1.dom f1 ∩ RELAT_1.dom f2 := by rwa [def48_dom, def48_dom] at hx
  have ⟨hxf1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx'
  have ⟨hxf, hx1⟩ := (XBOOLE_0.def4 _ _ _).mp hxf1
  have hx12 : x ∈ RELAT_1.dom (f2mul f1 f2) := by rw [def47_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx2⟩
  rw [def48_apply hx, def48_apply ((def48_dom f f1).symm ▸ hxf1),
      def48_apply (by rw [def48_dom]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hxf, hx12⟩),
      def47_apply hx12]
  have ⟨a1, a2⟩ := (def26 hf).mp hfc x hxf
  have ⟨b1, b2⟩ := (def26 h1).mp hc1 x hx1
  have ⟨c1, c2⟩ := (def26 h2).mp hc2 x hx2
  exact th21 a1 b1 c1 a2 b2 c2

/-- VALUED_2:96 (Th96) — (f1 <++> f2) <//> f = (f1 <//> f) <++> (f2 <//> f). -/
theorem th96 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2div (f2add f1 f2) f = f2add (f2div f1 f) (f2div f2 f) := by
  rw [f2div_eq_f2mul_finv2, f2div_eq_f2mul_finv2, f2div_eq_f2mul_finv2]
  exact th88 (finv2_isFunction f) h1 h2 (finv2_isComplexFunctionsValued hf hfc) hc1 hc2

/-- VALUED_2:97 (Th97) — (f1 <--> f2) <//> f = (f1 <//> f) <--> (f2 <//> f). -/
theorem th97 {f f1 f2 : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (h1 : FUNCT_1.isFunction f1)
    (h2 : FUNCT_1.isFunction f2) (hfc : isComplexFunctionsValued f)
    (hc1 : isComplexFunctionsValued f1) (hc2 : isComplexFunctionsValued f2) :
    f2div (f2sub f1 f2) f = f2sub (f2div f1 f) (f2div f2 f) := by
  rw [f2div_eq_f2mul_finv2, f2div_eq_f2mul_finv2, f2div_eq_f2mul_finv2]
  exact th90 (finv2_isFunction f) h1 h2 (finv2_isComplexFunctionsValued hf hfc) hc1 hc2

end VALUED_2
