module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDINAL2
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD2
public import MizarCCL.CLASSES1
public import MizarCCL.CLASSES2
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.ZF_LANG
public import MizarCCL.ZF_MODEL
public import MizarCCL.ZF_LANG1
public import MizarCCL.ZF_REFLE

@[expose] public section

namespace ZF_FUND1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infix:50 " ≤ᵉ " => XXREAL_0.le

-- ============================================================
-- Universe elements and relation composition x (#) y
-- ============================================================

/-- In a universe `V`, `0-element_of(V) = ∅` and `1-element_of(V) = {∅} = FUNCT_3.one`. -/
noncomputable abbrev zeroV : TarskiSet.{u} := ∅
noncomputable abbrev oneV : TarskiSet.{u} := FUNCT_3.one

/-- `ZF_FUND1` registration: every universe `V` has a relation-like element (`∅ ∈ V`). -/
theorem exists_rel_elem_of_universe {V : TarskiSet.{u}} (hV : CLASSES2.isUniverse V) :
    ∃ x, x ∈ V ∧ RELAT_1.isRelation x :=
  ⟨∅, CLASSES2.th56 hV, RELAT_1.empty_isRelation⟩

/-- `ZF_FUND1` redefinition: `x (#) y = RELAT_1.comp x y` is a relation-like element of `V`. -/
theorem comp_mem_universe {V x y : TarskiSet.{u}} (hV : CLASSES2.isUniverse V)
    (hx : x ∈ V) (hy : y ∈ V) :
    RELAT_1.comp x y ∈ V := by
  have hsub : RELAT_1.comp x y ⊆ ZFMISC_1.product (RELAT_1.dom x) (RELAT_1.rng y) := by
    intro p hp
    obtain ⟨u, v, rfl⟩ := RELAT_1.comp_isRelation x y p hp
    obtain ⟨w, h1, h2⟩ := (RELAT_1.def8 x y u v).mp hp
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, RELAT_1.pair_mem_dom h1, RELAT_1.pair_mem_rng h2, rfl⟩
  have hdom : RELAT_1.dom x ∈ V := by
    have h1 : RELAT_1.dom x ⊆ TARSKI.union (TARSKI.union x) := by
      intro u hu
      obtain ⟨v, huv⟩ := (RELAT_1.dom_iff x u).mp hu
      exact (TARSKI.def4 _ _).mpr ⟨TARSKI.singleton u,
        (TARSKI.def1 u u).mpr rfl,
        (TARSKI.def4 _ _).mpr ⟨TARSKI.pair u v, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), huv⟩⟩
    exact hV.1.2.1 _ _ (CLASSES2.th59 hV (CLASSES2.th59 hV hx).2.1).2.1 h1
  have hrng : RELAT_1.rng y ∈ V := by
    have h1 : RELAT_1.rng y ⊆ TARSKI.union (TARSKI.union y) := by
      intro v hv
      obtain ⟨u, huv⟩ := (RELAT_1.rng_iff y v).mp hv
      exact (TARSKI.def4 _ _).mpr ⟨TARSKI.upair u v,
        (TARSKI.def2 u v v).mpr (Or.inr rfl),
        (TARSKI.def4 _ _).mpr ⟨TARSKI.pair u v, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), huv⟩⟩
    exact hV.1.2.1 _ _ (CLASSES2.th59 hV (CLASSES2.th59 hV hy).2.1).2.1 h1
  exact hV.1.2.1 _ _ (CLASSES2.th61 hV hdom hrng).1 hsub

-- ============================================================
-- decode, x".v, code A, Diagram(H, E) (Def2 - Def5)
-- ============================================================

private theorem varX_inj {n m : TarskiSet.{u}}
    (hn : ORDINAL1.isNatural n) (hm : ORDINAL1.isNatural m)
    (heq : ZF_LANG.varX n = ZF_LANG.varX m) : n = m := by
  unfold ZF_LANG.varX at heq
  have h5 : XCMPLX_0.isComplex (ZF_LANG.num5 : TarskiSet.{u}) :=
    XREAL_0.real_isComplex ((XREAL_0.def1 _).mpr (NUMBERS.th19 _ ((ORDINAL1.def12 _).mp ZF_LANG.num5_isNat)))
  have hnc : XCMPLX_0.isComplex n :=
    XREAL_0.real_isComplex ((XREAL_0.def1 _).mpr (NUMBERS.th19 _ ((ORDINAL1.def12 _).mp hn)))
  have hmc : XCMPLX_0.isComplex m :=
    XREAL_0.real_isComplex ((XREAL_0.def1 _).mpr (NUMBERS.th19 _ ((ORDINAL1.def12 _).mp hm)))
  exact XCMPLX_1.th2 hnc hmc h5 (by rw [XCMPLX_0.add_comm hnc h5, XCMPLX_0.add_comm hmc h5]; exact heq)

private theorem var_exists_nat {v : TarskiSet.{u}} (hv : ZF_LANG.isVariable v) :
    ∃ n, ORDINAL1.isNatural n ∧ ZF_LANG.varX n = v := by
  have ⟨hv_nat, h5v⟩ := ZF_LANG.mem_VAR.mp hv
  obtain ⟨k, hk, heq⟩ := NAT_1.th10 ZF_LANG.num5_isNat hv_nat h5v
  exact ⟨k, hk, heq.symm⟩

/-- `ZF_FUND1:def 2` — `decode : omega → VAR`, `decode.p = x.(card p) = varX p`. -/
noncomputable def decode : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda ORDINAL1.omega ZF_LANG.varX)

theorem decode_isFunction : FUNCT_1.isFunction (decode : TarskiSet.{u}) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda ORDINAL1.omega ZF_LANG.varX)).1

theorem decode_dom : RELAT_1.dom (decode : TarskiSet.{u}) = ORDINAL1.omega :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda ORDINAL1.omega ZF_LANG.varX)).2.1

theorem def2 {p : TarskiSet.{u}} (hp : p ∈ ORDINAL1.omega) :
    FUNCT_1.apply decode p = ZF_LANG.varX p :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda ORDINAL1.omega ZF_LANG.varX)).2.2 p hp

theorem decode_rng : RELAT_1.rng (decode : TarskiSet.{u}) = ZF_LANG.VAR := by
  apply TARSKI.th1; intro y
  rw [FUNCT_1.def3 decode_isFunction.2, decode_dom]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [def2 hn]
    exact ZF_LANG.varX_isVariable ((ORDINAL1.def12 _).mpr hn)
  · intro hy
    obtain ⟨n, hn, heq⟩ := var_exists_nat hy
    exact ⟨n, (ORDINAL1.def12 _).mp hn, ((def2 ((ORDINAL1.def12 _).mp hn)).trans heq).symm⟩

theorem decode_isOneToOne : FUNCT_1.isOneToOne (decode : TarskiSet.{u}) := by
  intro x1 x2 hx1 hx2 heq
  rw [decode_dom] at hx1 hx2
  rw [def2 hx1, def2 hx2] at heq
  exact varX_inj ((ORDINAL1.def12 _).mpr hx1) ((ORDINAL1.def12 _).mpr hx2) heq

theorem decode_isFunctionOf : FUNCT_2.isFunctionOf (decode : TarskiSet.{u}) ORDINAL1.omega ZF_LANG.VAR := by
  refine ⟨⟨decode_isFunction, fun p hp => ?_⟩,
    ⟨fun _ => decode_dom, fun h0 => False.elim ((XBOOLE_0.empty_iff (ZF_LANG.varX ∅)).mp (h0 ▸ ZF_LANG.varX_isVariable (n := ∅) ORDINAL1.empty_isNatural))⟩⟩
  obtain ⟨u, v, rfl⟩ := decode_isFunction.1 p hp
  exact (ZFMISC_1.def2 _ _ _).mpr
    ⟨u, v, decode_dom ▸ RELAT_1.pair_mem_dom hp, decode_rng ▸ RELAT_1.pair_mem_rng hp, rfl⟩


private theorem inv_decode_isFunction : FUNCT_1.isFunction (FUNCT_1.inv (decode : TarskiSet.{u})) :=
  FUNCT_1.inv_isFunction decode_isFunction decode_isOneToOne

private theorem inv_decode_isOneToOne : FUNCT_1.isOneToOne (FUNCT_1.inv (decode : TarskiSet.{u})) :=
  FUNCT_1.th40 decode_isFunction decode_isOneToOne

private theorem inv_decode_dom : RELAT_1.dom (FUNCT_1.inv (decode : TarskiSet.{u})) = ZF_LANG.VAR :=
  (FUNCT_1.th33 decode_isOneToOne).1.symm.trans decode_rng

private theorem inv_decode_rng : RELAT_1.rng (FUNCT_1.inv (decode : TarskiSet.{u})) = ORDINAL1.omega :=
  (FUNCT_1.th33 decode_isOneToOne).2.symm.trans decode_dom

/-- `ZF_FUND1:def 3` — `x".v1`: the unique `n ∈ omega` with `x.n = v1`. -/
noncomputable def varCode (v1 : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_1.inv decode) v1

theorem varCode_mem_omega {v1 : TarskiSet.{u}} (hv : ZF_LANG.isVariable v1) :
    varCode v1 ∈ ORDINAL1.omega := by
  have hdom : v1 ∈ RELAT_1.dom (FUNCT_1.inv decode) := inv_decode_dom.symm ▸ hv
  have hrng : varCode v1 ∈ RELAT_1.rng (FUNCT_1.inv decode) := FUNCT_1.th3 inv_decode_isFunction.2 hdom
  rwa [inv_decode_rng] at hrng

theorem varCode_isNat {v1 : TarskiSet.{u}} (hv : ZF_LANG.isVariable v1) :
    ORDINAL1.isNatural (varCode v1) :=
  (ORDINAL1.def12 _).mpr (varCode_mem_omega hv)

theorem def3 {v1 : TarskiSet.{u}} (hv : ZF_LANG.isVariable v1) :
    ZF_LANG.varX (varCode v1) = v1 := by
  rw [← def2 (varCode_mem_omega hv), varCode]
  exact (FUNCT_1.th35 decode_isFunction decode_isOneToOne (decode_rng.symm ▸ hv)).1

theorem varCode_varX {n : TarskiSet.{u}} (hn : n ∈ ORDINAL1.omega) :
    varCode (ZF_LANG.varX n) = n := by
  rw [← def2 hn, varCode]
  exact (FUNCT_1.th34 decode_isFunction decode_isOneToOne (decode_dom.symm ▸ hn)).1

/-- `ZF_FUND1:def 4` — `code A = (decode").:A`. -/
noncomputable def code (A : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.image (FUNCT_1.inv decode) A

theorem code_subset_omega (A : TarskiSet.{u}) : code A ⊆ ORDINAL1.omega := by
  intro y hy
  have h1 : y ∈ RELAT_1.rng (FUNCT_1.inv decode) := RELAT_1.th111 _ hy
  rwa [inv_decode_rng] at h1

theorem code_isFinite {A : TarskiSet.{u}} (hA : FINSET_1.isFinite A) :
    FINSET_1.isFinite (code A) := by
  exact FINSET_1.image_isFinite inv_decode_isFunction hA

/-- `ZF_FUND1:def 5` — `Diagram(H, E)`: set of coded finite assignments satisfying `H` in `E`. -/
noncomputable def Diagram (H E : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FUNCT_2.Funcs (code (ZF_MODEL.Free H)) E)
    (fun p => ∃ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E ∧
      p = RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H)) ∧
      f ∈ ZF_MODEL.St H E)

private theorem restrict_comp_decode_mem_Funcs {E f fs : TarskiSet.{u}}
    (hE : E ≠ ∅) (hfs : fs ⊆ ORDINAL1.omega)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    RELAT_1.dom (RELAT_1.restrict (RELAT_1.comp decode f) fs) = fs ∧
    RELAT_1.rng (RELAT_1.restrict (RELAT_1.comp decode f) fs) ⊆ E ∧
    RELAT_1.restrict (RELAT_1.comp decode f) fs ∈ FUNCT_2.Funcs fs E ∧
    RELAT_1.dom (RELAT_1.comp decode f) = ORDINAL1.omega := by
  have hcfun : FUNCT_1.isFunction (RELAT_1.comp decode f) := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
  have hcdom : RELAT_1.dom (RELAT_1.comp decode f) = ORDINAL1.omega := by
    apply TARSKI.th1; intro n
    rw [FUNCT_1.th11 decode_isFunction.2, decode_dom, hf.2.1 hE]
    exact ⟨And.left, fun hn => ⟨hn, def2 hn ▸ ZF_LANG.varX_isVariable ((ORDINAL1.def12 _).mpr hn)⟩⟩
  have hrdom : RELAT_1.dom (RELAT_1.restrict (RELAT_1.comp decode f) fs) = fs := by
    apply TARSKI.th1; intro n
    rw [RELAT_1.th57, hcdom]
    exact ⟨And.left, fun hn => ⟨hn, hfs n hn⟩⟩
  have hrfun : FUNCT_1.isFunction (RELAT_1.restrict (RELAT_1.comp decode f) fs) :=
    ⟨RELAT_1.restrict_isRelation _ _,
     fun u v1 v2 h1 h2 => hcfun.2 u v1 v2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
  have hrrng : RELAT_1.rng (RELAT_1.restrict (RELAT_1.comp decode f) fs) ⊆ E := by
    intro y hy
    obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ y).mp hy
    have hcu := RELAT_1.th59 _ hu
    obtain ⟨w, _, hwf⟩ := (RELAT_1.def8 decode f u y).mp hcu
    obtain ⟨_, _, _, hyE, heq⟩ := (ZFMISC_1.def2 _ _ _).mp (hf.1.2 _ hwf)
    exact (TARSKI.pair_inj.mp heq).2 ▸ hyE
  exact ⟨hrdom, hrrng, (FUNCT_2.def2 fs E _).mpr ⟨_, hrfun, rfl, hrdom, hrrng⟩, hcdom⟩

theorem def5 {H E p : TarskiSet.{u}} (hE : E ≠ ∅) :
    p ∈ Diagram H E ↔
      ∃ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E ∧
        p = RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H)) ∧
        f ∈ ZF_MODEL.St H E := by
  rw [Diagram, AXIOMS.sep_iff]
  constructor
  · exact And.right
  · rintro ⟨f, hf, rfl, hSt⟩
    exact ⟨(restrict_comp_decode_mem_Funcs hE (code_subset_omega (ZF_MODEL.Free H)) hf).2.2.1, f, hf, rfl, hSt⟩

-- ============================================================
-- Mostowski's Fundamental Operations A1 - A7 (Def6 - Def13)
-- ============================================================

/-- `A1(a) = {{[0, x], [1, y]} : x ∈ y ∧ x ∈ a ∧ y ∈ a}`. -/
noncomputable def opA1 (a : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.upair zeroV oneV) a))
    (fun z => ∃ x y, x ∈ y ∧ x ∈ a ∧ y ∈ a ∧
      z = TARSKI.upair (TARSKI.pair zeroV x) (TARSKI.pair oneV y))

theorem mem_opA1 {a z : TarskiSet.{u}} :
    z ∈ opA1 a ↔ ∃ x y, x ∈ y ∧ x ∈ a ∧ y ∈ a ∧
      z = TARSKI.upair (TARSKI.pair zeroV x) (TARSKI.pair oneV y) := by
  rw [opA1, AXIOMS.sep_iff]
  constructor
  · exact And.right
  · rintro ⟨x, y, hxy, hxa, hya, rfl⟩
    refine ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, x, y, hxy, hxa, hya, rfl⟩
    rcases (TARSKI.def2 _ _ _).mp hp with rfl | rfl
    · exact (ZFMISC_1.def2 _ _ _).mpr ⟨zeroV, x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), hxa, rfl⟩
    · exact (ZFMISC_1.def2 _ _ _).mpr ⟨oneV, y, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), hya, rfl⟩

/-- `A4(a, b) = {{[x, y]} : x ∈ a ∧ y ∈ b}`. -/
noncomputable def opA4 (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product a b))
    (fun z => ∃ x y, x ∈ a ∧ y ∈ b ∧ z = TARSKI.singleton (TARSKI.pair x y))

theorem mem_opA4 {a b z : TarskiSet.{u}} :
    z ∈ opA4 a b ↔ ∃ x y, x ∈ a ∧ y ∈ b ∧ z = TARSKI.singleton (TARSKI.pair x y) := by
  rw [opA4, AXIOMS.sep_iff]
  constructor
  · exact And.right
  · rintro ⟨x, y, hxa, hyb, rfl⟩
    refine ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, x, y, hxa, hyb, rfl⟩
    rw [(TARSKI.def1 _ _).mp hp]
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨x, y, hxa, hyb, rfl⟩

/-- `A5(a, b) = {x ∪ y : x ∈ a ∧ y ∈ b}`. -/
noncomputable def opA5 (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (TARSKI.union a ∪ TARSKI.union b))
    (fun z => ∃ x y, x ∈ a ∧ y ∈ b ∧ z = x ∪ y)

theorem mem_opA5 {a b z : TarskiSet.{u}} :
    z ∈ opA5 a b ↔ ∃ x y, x ∈ a ∧ y ∈ b ∧ z = x ∪ y := by
  rw [opA5, AXIOMS.sep_iff]
  constructor
  · exact And.right
  · rintro ⟨x, y, hxa, hyb, rfl⟩
    refine ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, x, y, hxa, hyb, rfl⟩
    rcases (XBOOLE_0.def3 _ _ _).mp hp with hpx | hpy
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def4 _ _).mpr ⟨x, hpx, hxa⟩))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def4 _ _).mpr ⟨y, hpy, hyb⟩))

/-- `A6(a, b) = {x \ y : x ∈ a ∧ y ∈ b}`. -/
noncomputable def opA6 (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (TARSKI.union a))
    (fun z => ∃ x y, x ∈ a ∧ y ∈ b ∧ z = x \ y)

theorem mem_opA6 {a b z : TarskiSet.{u}} :
    z ∈ opA6 a b ↔ ∃ x y, x ∈ a ∧ y ∈ b ∧ z = x \ y := by
  rw [opA6, AXIOMS.sep_iff]
  constructor
  · exact And.right
  · rintro ⟨x, y, hxa, hyb, rfl⟩
    refine ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, x, y, hxa, hyb, rfl⟩
    exact (TARSKI.def4 _ _).mpr ⟨x, ((XBOOLE_0.def5 _ _ _).mp hp).1, hxa⟩

/-- `A7(a, b) = {x (#) y : x ∈ a ∧ y ∈ b}`. -/
noncomputable def opA7 (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union (TARSKI.union (TARSKI.union a)))
    (TARSKI.union (TARSKI.union (TARSKI.union b)))))
    (fun z => ∃ x y, x ∈ a ∧ y ∈ b ∧ z = RELAT_1.comp x y)

theorem mem_opA7 {a b z : TarskiSet.{u}} :
    z ∈ opA7 a b ↔ ∃ x y, x ∈ a ∧ y ∈ b ∧ z = RELAT_1.comp x y := by
  rw [opA7, AXIOMS.sep_iff]
  constructor
  · exact And.right
  · rintro ⟨x, y, hxa, hyb, rfl⟩
    refine ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, x, y, hxa, hyb, rfl⟩
    obtain ⟨u, v, rfl⟩ := RELAT_1.comp_isRelation x y p hp
    obtain ⟨w, h1, h2⟩ := (RELAT_1.def8 x y u v).mp hp
    have hu : u ∈ TARSKI.union (TARSKI.union (TARSKI.union a)) :=
      (TARSKI.def4 _ _).mpr ⟨TARSKI.singleton u, (TARSKI.def1 _ _).mpr rfl,
        (TARSKI.def4 _ _).mpr ⟨TARSKI.pair u w, (TARSKI.def2 _ _ _).mpr (Or.inr rfl),
          (TARSKI.def4 _ _).mpr ⟨x, h1, hxa⟩⟩⟩
    have hv : v ∈ TARSKI.union (TARSKI.union (TARSKI.union b)) :=
      (TARSKI.def4 _ _).mpr ⟨TARSKI.upair w v, (TARSKI.def2 _ _ _).mpr (Or.inr rfl),
        (TARSKI.def4 _ _).mpr ⟨TARSKI.pair w v, (TARSKI.def2 _ _ _).mpr (Or.inl rfl),
          (TARSKI.def4 _ _).mpr ⟨y, h2, hyb⟩⟩⟩
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, hu, hv, rfl⟩

/-- `ZF_FUND1:def 6` — `X is closed_wrt_A1`. -/
def closedWrtA1 (X : TarskiSet.{u}) : Prop := ∀ a, a ∈ X → opA1 a ∈ X
/-- `ZF_FUND1:def 7` — `X is closed_wrt_A2`. -/
def closedWrtA2 (X : TarskiSet.{u}) : Prop := ∀ a b, a ∈ X → b ∈ X → TARSKI.upair a b ∈ X
/-- `ZF_FUND1:def 8` — `X is closed_wrt_A3`. -/
def closedWrtA3 (X : TarskiSet.{u}) : Prop := ∀ a, a ∈ X → TARSKI.union a ∈ X
/-- `ZF_FUND1:def 9` — `X is closed_wrt_A4`. -/
def closedWrtA4 (X : TarskiSet.{u}) : Prop := ∀ a b, a ∈ X → b ∈ X → opA4 a b ∈ X
/-- `ZF_FUND1:def 10` — `X is closed_wrt_A5`. -/
def closedWrtA5 (X : TarskiSet.{u}) : Prop := ∀ a b, a ∈ X → b ∈ X → opA5 a b ∈ X
/-- `ZF_FUND1:def 11` — `X is closed_wrt_A6`. -/
def closedWrtA6 (X : TarskiSet.{u}) : Prop := ∀ a b, a ∈ X → b ∈ X → opA6 a b ∈ X
/-- `ZF_FUND1:def 12` — `X is closed_wrt_A7`. -/
def closedWrtA7 (X : TarskiSet.{u}) : Prop := ∀ a b, a ∈ X → b ∈ X → opA7 a b ∈ X

/-- `ZF_FUND1:def 13` — `X is closed_wrt_A1-A7`. -/
def closedWrtA1A7 (X : TarskiSet.{u}) : Prop :=
  closedWrtA1 X ∧ closedWrtA2 X ∧ closedWrtA3 X ∧ closedWrtA4 X ∧
  closedWrtA5 X ∧ closedWrtA6 X ∧ closedWrtA7 X

-- ============================================================
-- Closure theorems (Th1 - Th17) and addendum (Th23 - Th37)
-- ============================================================

/-- `ZF_FUND1:1` (`Th1`) -/
theorem th1 {V X o A : TarskiSet.{u}} (hV : CLASSES2.isUniverse V) (hXV : X ⊆ V) :
    X ⊆ V ∧ (o ∈ X → o ∈ V) ∧ (o ∈ A → A ∈ X → o ∈ V) :=
  ⟨hXV, fun ho => hXV o ho, fun hoA hAX => hV.1.1 A (hXV A hAX) o hoA⟩

/-- `ZF_FUND1:2` (`Th2`) -/
theorem th2 {X o A : TarskiSet.{u}} (hX : closedWrtA1A7 X) :
    (o ∈ X ↔ TARSKI.singleton o ∈ X) ∧ (A ∈ X → TARSKI.union A ∈ X) := by
  refine ⟨⟨fun ho => ?_, fun hso => ?_⟩, hX.2.2.1 A⟩
  · have : TARSKI.singleton o = TARSKI.upair o o :=
      TARSKI.th1 fun z => by rw [TARSKI.def1, TARSKI.def2]; exact ⟨Or.inl, fun h => h.elim id id⟩
    rw [this]; exact hX.2.1 o o ho ho
  · have : TARSKI.union (TARSKI.singleton o) = o :=
      TARSKI.th1 fun z => by
        rw [TARSKI.def4]; constructor
        · rintro ⟨B, hzB, hB⟩; rwa [(TARSKI.def1 o B).mp hB] at hzB
        · intro hz; exact ⟨o, hz, (TARSKI.def1 o o).mpr rfl⟩
    rw [← this]; exact hX.2.2.1 _ hso

/-- `ZF_FUND1:3` (`Th3`) — `X is closed_wrt_A1-A7 → ∅ ∈ X` (for nonempty `X`). -/
theorem th3 {X : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X) :
    (∅ : TarskiSet.{u}) ∈ X := by
  obtain ⟨p, hp⟩ := XBOOLE_0.th7 hne
  have hsp : TARSKI.singleton p ∈ X := (th2 (A := ∅) hX).1.mp hp
  have hemp : opA1 (TARSKI.singleton p) = ∅ := by
    apply TARSKI.th1; intro z; constructor
    · intro hz
      obtain ⟨x, y, hxy, hxp, hyp, _⟩ := mem_opA1.mp hz
      rw [(TARSKI.def1 p x).mp hxp, (TARSKI.def1 p y).mp hyp] at hxy
      exact False.elim (ORDINAL1.not_mem_self p hxy)
    · intro hz; exact False.elim ((XBOOLE_0.empty_iff z).mp hz)
  rw [← hemp]; exact hX.1 _ hsp

/-- `ZF_FUND1:4` (`Th4`) — `A ∪ B ∈ X ∧ A \ B ∈ X ∧ A (#) B ∈ X`. -/
theorem th4 {X A B : TarskiSet.{u}} (hX : closedWrtA1A7 X)
    (hA : A ∈ X) (hB : B ∈ X) :
    A ∪ B ∈ X ∧ A \ B ∈ X ∧ RELAT_1.comp A B ∈ X := by
  have hsA := (th2 (A := ∅) hX).1.mp hA
  have hsB := (th2 (A := ∅) hX).1.mp hB
  have hU : opA5 (TARSKI.singleton A) (TARSKI.singleton B) = TARSKI.singleton (A ∪ B) := by
    apply TARSKI.th1; intro z; rw [mem_opA5, TARSKI.def1]; constructor
    · rintro ⟨x, y, hx, hy, rfl⟩; rw [(TARSKI.def1 A x).mp hx, (TARSKI.def1 B y).mp hy]
    · rintro rfl; exact ⟨A, B, (TARSKI.def1 A A).mpr rfl, (TARSKI.def1 B B).mpr rfl, rfl⟩
  have hD : opA6 (TARSKI.singleton A) (TARSKI.singleton B) = TARSKI.singleton (A \ B) := by
    apply TARSKI.th1; intro z; rw [mem_opA6, TARSKI.def1]; constructor
    · rintro ⟨x, y, hx, hy, rfl⟩; rw [(TARSKI.def1 A x).mp hx, (TARSKI.def1 B y).mp hy]
    · rintro rfl; exact ⟨A, B, (TARSKI.def1 A A).mpr rfl, (TARSKI.def1 B B).mpr rfl, rfl⟩
  have hC : opA7 (TARSKI.singleton A) (TARSKI.singleton B) = TARSKI.singleton (RELAT_1.comp A B) := by
    apply TARSKI.th1; intro z; rw [mem_opA7, TARSKI.def1]; constructor
    · rintro ⟨x, y, hx, hy, rfl⟩; rw [(TARSKI.def1 A x).mp hx, (TARSKI.def1 B y).mp hy]
    · rintro rfl; exact ⟨A, B, (TARSKI.def1 A A).mpr rfl, (TARSKI.def1 B B).mpr rfl, rfl⟩
  exact ⟨(th2 (A := ∅) hX).1.mpr (hU ▸ hX.2.2.2.2.1 _ _ hsA hsB),
    (th2 (A := ∅) hX).1.mpr (hD ▸ hX.2.2.2.2.2.1 _ _ hsA hsB),
    (th2 (A := ∅) hX).1.mpr (hC ▸ hX.2.2.2.2.2.2 _ _ hsA hsB)⟩

/-- `ZF_FUND1:5` (`Th5`) — `A ∩ B ∈ X`. -/
theorem th5 {X A B : TarskiSet.{u}} (hX : closedWrtA1A7 X)
    (hA : A ∈ X) (hB : B ∈ X) :
    A ∩ B ∈ X := by
  have heq : A ∩ B = A \ (A \ B) := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.def5]
    exact ⟨fun ⟨ha, hb⟩ => ⟨ha, fun h => h.2 hb⟩, fun ⟨ha, h⟩ => ⟨ha, Classical.byContradiction fun hb => h ⟨ha, hb⟩⟩⟩
  rw [heq]; exact (th4 hX hA (th4 hX hA hB).2.1).2.1

/-- `ZF_FUND1:6` (`Th6`) — `{o, p} ∈ X ∧ [o, p] ∈ X`. -/
theorem th6 {X o p : TarskiSet.{u}} (hX : closedWrtA1A7 X)
    (ho : o ∈ X) (hp : p ∈ X) :
    TARSKI.upair o p ∈ X ∧ TARSKI.pair o p ∈ X :=
  ⟨hX.2.1 o p ho hp, hX.2.1 _ _ (hX.2.1 o p ho hp) ((th2 (A := ∅) hX).1.mp ho)⟩

/-- `ZF_FUND1:7` (`Th7`) — `omega ⊆ X`. -/
theorem th7 {X : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X) :
    ORDINAL1.omega ⊆ X := by
  intro n hn
  refine NAT_1.sch_Ind (fun k => k ∈ X) (th3 hne hX) ?_ n hn
  intro k hk hkx
  have hsucc : k +ᶜ FUNCT_3.one = k ∪ TARSKI.singleton k := by
    rw [← NAT_1.th38 hk]; rfl
  rw [hsucc]
  exact (th4 hX hkx ((th2 (A := ∅) hX).1.mp hkx)).1

/-- `ZF_FUND1:23` (`Th23`) — `n ∈ X ∧ 0_V ∈ X ∧ 1_V ∈ X`. -/
theorem th23 {X n : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hn : n ∈ ORDINAL1.omega) :
    n ∈ X ∧ zeroV ∈ X ∧ oneV ∈ X :=
  ⟨th7 hne hX n hn, th3 hne hX, th7 hne hX oneV ((ORDINAL1.def12 _).mp ARYTM_3.lm2)⟩

/-- `ZF_FUND1:13` (`Th13`) — Finite subset of `X` belongs to `X`. -/
theorem th13 {X B : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hB : FINSET_1.isFinite B) (hBX : ∀ o, o ∈ B → o ∈ X) :
    B ∈ X := by
  refine FINSET_1.sch_Finite (fun C => C ∈ X) hB (th3 hne hX) ?_
  intro x C hx _ hC
  exact (th4 hX hC ((th2 (A := ∅) hX).1.mp (hBX x hx))).1

/-- `ZF_FUND1:14` (`Th14`) — `A ⊆ X ∧ y ∈ Funcs(fs, A) → y ∈ X`. -/
theorem th14 {X A fs y : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hfs_fin : FINSET_1.isFinite fs) (hfs_om : fs ⊆ ORDINAL1.omega)
    (hAX : A ⊆ X) (hy : y ∈ FUNCT_2.Funcs fs A) :
    y ∈ X := by
  obtain ⟨f, hfun, hfeq, hdom, hrng⟩ := (FUNCT_2.def2 fs A y).mp hy
  rw [hfeq]
  have hfin : FINSET_1.isFinite f := by
    have hdom_fin : FINSET_1.isFinite (RELAT_1.dom f) := hdom.symm ▸ hfs_fin
    have hmap : ∃ g, FUNCT_1.isFunction g ∧ RELAT_1.dom g = RELAT_1.dom f ∧
        ∀ u, u ∈ RELAT_1.dom f → FUNCT_1.apply g u = TARSKI.pair u (FUNCT_1.apply f u) :=
      FUNCT_1.sch_Lambda (RELAT_1.dom f) (fun u => TARSKI.pair u (FUNCT_1.apply f u))
    obtain ⟨g, hgfun, hgdom, hgapp⟩ := hmap
    have hrng_eq : RELAT_1.rng g = f := by
      apply TARSKI.th1; intro p; rw [FUNCT_1.def3 hgfun.2, hgdom]; constructor
      · rintro ⟨u, hu, rfl⟩; rw [hgapp u hu]; exact (FUNCT_1.def2 (f := f) (x := u)).1 hu
      · intro hp
        obtain ⟨u, v, rfl⟩ := hfun.1 p hp
        have hu := RELAT_1.pair_mem_dom hp
        have hv : v = FUNCT_1.apply f u := hfun.2 u v _ hp ((FUNCT_1.def2 (f := f) (x := u)).1 hu)
        exact ⟨u, hu, by rw [hgapp u hu, hv]⟩
    rw [← hrng_eq]
    exact FINSET_1.th8 hgfun (hgdom.symm ▸ hdom_fin)
  refine th13 hne hX hfin fun p hp => ?_
  obtain ⟨u, v, rfl⟩ := hfun.1 p hp
  have hu : u ∈ X := th7 hne hX u (hfs_om u (hdom ▸ RELAT_1.pair_mem_dom hp))
  have hv : v ∈ X := hAX v (hrng v (RELAT_1.pair_mem_rng hp))
  exact (th6 hX hu hv).2

/-- `ZF_FUND1:8` (`Th8`) — `Funcs(fs, omega) ⊆ X`. -/
theorem th8 {X fs : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hfs_fin : FINSET_1.isFinite fs) (hfs_om : fs ⊆ ORDINAL1.omega) :
    FUNCT_2.Funcs fs ORDINAL1.omega ⊆ X :=
  fun _y hy => th14 hne hX hfs_fin hfs_om (th7 hne hX) hy

/-- `ZF_FUND1:12` (`Th12`) — `{{[n, x]} ∪ y : x ∈ a ∧ y ∈ b} ∈ X`. -/
theorem th12 {X n a b : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hn : n ∈ ORDINAL1.omega) (ha : a ∈ X) (hb : b ∈ X) :
    opA5 (opA4 (TARSKI.singleton n) a) b ∈ X :=
  hX.2.2.2.2.1 _ _ (hX.2.2.2.1 _ _ ((th2 (A := ∅) hX).1.mp (th7 hne hX n hn)) ha) hb

/-- Helper: characterization of `opA5 (opA4 {n} a) b`. -/
theorem mem_extSet {n a b z : TarskiSet.{u}} :
    z ∈ opA5 (opA4 (TARSKI.singleton n) a) b ↔
      ∃ x y, x ∈ a ∧ y ∈ b ∧ z = TARSKI.singleton (TARSKI.pair n x) ∪ y := by
  rw [mem_opA5]; constructor
  · rintro ⟨s, y, hs, hy, rfl⟩
    obtain ⟨m, x, hm, hx, rfl⟩ := mem_opA4.mp hs
    rw [(TARSKI.def1 n m).mp hm]
    exact ⟨x, y, hx, hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨TARSKI.singleton (TARSKI.pair n x), y,
      mem_opA4.mpr ⟨n, x, (TARSKI.def1 n n).mpr rfl, hx, rfl⟩, hy, rfl⟩

/-- `ZF_FUND1:9` (`Th9`) — `a ∈ X → Funcs(fs, a) ∈ X`. -/
theorem th9 {X fs a : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hfs_fin : FINSET_1.isFinite fs) (hfs_om : fs ⊆ ORDINAL1.omega)
    (ha : a ∈ X) :
    FUNCT_2.Funcs fs a ∈ X := by
  refine FINSET_1.sch_Finite (fun C => FUNCT_2.Funcs C a ∈ X) hfs_fin ?_ ?_
  · have h0 : FUNCT_2.Funcs (∅ : TarskiSet.{u}) a = TARSKI.singleton ∅ := by
      apply TARSKI.th1; intro z
      rw [FUNCT_2.def2, TARSKI.def1]; constructor
      · rintro ⟨f, hfun, rfl, hdom, _⟩; exact RELAT_1.th41 hfun.1 (Or.inl hdom)
      · rintro rfl
        exact ⟨∅, FUNCT_1.empty_isFunction, rfl, RELAT_1.th38.1, fun _ hy => False.elim ((XBOOLE_0.empty_iff _).mp (RELAT_1.th38.2 ▸ hy))⟩
    rw [h0]; exact (th2 (A := ∅) hX).1.mp (th3 hne hX)
  · intro n C hnC _ hC
    by_cases hnin : n ∈ C
    · have heq : C ∪ TARSKI.singleton n = C :=
        TARSKI.th1 fun z => by rw [XBOOLE_0.def3, TARSKI.def1]; exact ⟨fun h => h.elim id (fun hzn => hzn ▸ hnin), Or.inl⟩
      rw [heq]; exact hC
    · have heq : FUNCT_2.Funcs (C ∪ TARSKI.singleton n) a = opA5 (opA4 (TARSKI.singleton n) a) (FUNCT_2.Funcs C a) := by
        apply TARSKI.th1; intro z
        rw [FUNCT_2.def2, mem_extSet]; constructor
        · rintro ⟨f, hfun, hfeq, hdom, hrng⟩
          rw [hfeq]
          have hnd : n ∈ RELAT_1.dom f := hdom.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 n n).mpr rfl))
          let x := FUNCT_1.apply f n
          have hxa : x ∈ a := hrng x (FUNCT_1.th3 hfun.2 hnd)
          let y := RELAT_1.restrict f C
          have hyfun : FUNCT_1.isFunction y :=
            ⟨RELAT_1.restrict_isRelation f C, fun u v1 v2 h1 h2 => hfun.2 u v1 v2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
          have hydom : RELAT_1.dom y = C := TARSKI.th1 fun u => by
            rw [RELAT_1.th57, hdom]; exact ⟨And.left, fun hu => ⟨hu, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hu)⟩⟩
          have hyrng : RELAT_1.rng y ⊆ a := fun v hv => by
            obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ v).mp hv
            exact hrng v (RELAT_1.pair_mem_rng (RELAT_1.th59 _ hu))
          have hyF : y ∈ FUNCT_2.Funcs C a := (FUNCT_2.def2 C a y).mpr ⟨y, hyfun, rfl, hydom, hyrng⟩
          refine ⟨x, y, hxa, hyF, TARSKI.th1 fun p => ?_⟩
          rw [XBOOLE_0.def3, TARSKI.def1]; constructor
          · intro hp
            obtain ⟨u, v, rfl⟩ := hfun.1 p hp
            have hud := hdom ▸ RELAT_1.pair_mem_dom hp
            rcases (XBOOLE_0.def3 _ _ _).mp hud with huC | hun
            · exact Or.inr ((RELAT_1.def11 f C u v).mpr ⟨huC, hp⟩)
            · rw [(TARSKI.def1 n u).mp hun] at hp ⊢
              exact Or.inl (congrArg (TARSKI.pair n) (hfun.2 n v x hp ((FUNCT_1.def2 (f := f) (x := n)).1 hnd)))
          · rintro (rfl | hp)
            · exact (FUNCT_1.def2 (f := f) (x := n)).1 hnd
            · exact RELAT_1.th59 _ hp
        · rintro ⟨x, y, hxa, hyF, rfl⟩
          obtain ⟨g, hgfun, heq_g, hgdom, hgrng⟩ := (FUNCT_2.def2 C a y).mp hyF
          rw [heq_g]
          let f := TARSKI.singleton (TARSKI.pair n x) ∪ g
          have hffun : FUNCT_1.isFunction f := by
            refine ⟨fun p hp => ?_, fun u v1 v2 h1 h2 => ?_⟩
            · rcases (XBOOLE_0.def3 _ _ _).mp hp with hp1 | hp2
              · exact ⟨n, x, (TARSKI.def1 _ _).mp hp1⟩
              · exact hgfun.1 p hp2
            · rcases (XBOOLE_0.def3 _ _ _).mp h1 with h1a | h1b <;>
              rcases (XBOOLE_0.def3 _ _ _).mp h2 with h2a | h2b
              · have e1 := TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1a)
                have e2 := TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h2a)
                exact e1.2.trans e2.2.symm
              · have e1 := TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1a)
                exact False.elim (hnin (e1.1 ▸ hgdom ▸ RELAT_1.pair_mem_dom h2b))
              · have e2 := TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h2a)
                exact False.elim (hnin (e2.1 ▸ hgdom ▸ RELAT_1.pair_mem_dom h1b))
              · exact hgfun.2 u v1 v2 h1b h2b
          have hfdom : RELAT_1.dom f = C ∪ TARSKI.singleton n := by
            apply TARSKI.th1; intro u
            rw [RELAT_1.dom_iff, XBOOLE_0.def3, TARSKI.def1]; constructor
            · rintro ⟨v, hv⟩
              rcases (XBOOLE_0.def3 _ _ _).mp hv with h1 | h2
              · exact Or.inr (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1)).1
              · exact Or.inl (hgdom ▸ RELAT_1.pair_mem_dom h2)
            · rintro (huC | rfl)
              · obtain ⟨v, hv⟩ := (RELAT_1.dom_iff g u).mp (hgdom.symm ▸ huC)
                exact ⟨v, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)⟩
              · exact ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))⟩
          have hfrng : RELAT_1.rng f ⊆ a := by
            intro v hv
            obtain ⟨u, hu⟩ := (RELAT_1.rng_iff f v).mp hv
            rcases (XBOOLE_0.def3 _ _ _).mp hu with h1 | h2
            · exact (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1)).2 ▸ hxa
            · exact hgrng v (RELAT_1.pair_mem_rng h2)
          exact ⟨f, hffun, rfl, hfdom, hfrng⟩
      rw [heq]
      exact th12 hne hX (hfs_om n hnC) ha hC

/-- `ZF_FUND1:10` (`Th10`) — `a ∈ Funcs(fs, omega) ∧ b ∈ X → {a (#) x : x ∈ b} ∈ X`. -/
theorem th10 {X fs a b : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hfs_fin : FINSET_1.isFinite fs) (hfs_om : fs ⊆ ORDINAL1.omega)
    (ha : a ∈ FUNCT_2.Funcs fs ORDINAL1.omega) (hb : b ∈ X) :
    opA7 (TARSKI.singleton a) b ∈ X :=
  hX.2.2.2.2.2.2 _ _ ((th2 (A := ∅) hX).1.mp (th8 hne hX hfs_fin hfs_om a ha)) hb

/-- `ZF_FUND1:11` (`Th11`) — Projection of a relation subset of `Funcs(fs, a)` onto `fs \ {n}`. -/
theorem th11 {X fs n a b : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (_hfs_fin : FINSET_1.isFinite fs) (hfs_om : fs ⊆ ORDINAL1.omega)
    (hn : n ∈ fs) (ha : a ∈ X) (hb : b ∈ X) (hbsub : b ⊆ FUNCT_2.Funcs fs a) :
    AXIOMS.sep (FUNCT_2.Funcs (fs \ TARSKI.singleton n) a)
      (fun x => ∃ u, TARSKI.singleton (TARSKI.pair n u) ∪ x ∈ b) ∈ X := by
  have hF : FUNCT_2.Funcs (TARSKI.singleton n) a ∈ X :=
    th9 hne hX (FINSET_1.singleton_isFinite n)
      (fun z hz => (TARSKI.def1 n z).mp hz ▸ hfs_om n hn) ha
  let T := TARSKI.union (FUNCT_2.Funcs (TARSKI.singleton n) a)
  have hT_mem : ∀ p, p ∈ T ↔ ∃ u, u ∈ a ∧ p = TARSKI.pair n u := by
    intro p; rw [TARSKI.def4]; constructor
    · rintro ⟨g, hpg, hgF⟩
      obtain ⟨f, hfun, rfl, hdom, hrng⟩ := (FUNCT_2.def2 _ _ g).mp hgF
      obtain ⟨m, u, rfl⟩ := hfun.1 p hpg
      have hm : m = n := (TARSKI.def1 n m).mp (hdom ▸ RELAT_1.pair_mem_dom hpg)
      exact ⟨u, hrng u (RELAT_1.pair_mem_rng hpg), by rw [hm]⟩
    · rintro ⟨u, hua, rfl⟩
      let g := TARSKI.singleton (TARSKI.pair n u)
      have hgfun : FUNCT_1.isFunction g :=
        ⟨fun q hq => ⟨n, u, (TARSKI.def1 _ _).mp hq⟩, fun m v1 v2 h1 h2 =>
          (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1)).2.trans (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h2)).2.symm⟩
      have hgdom : RELAT_1.dom g = TARSKI.singleton n := TARSKI.th1 fun m => by
        rw [RELAT_1.dom_iff, TARSKI.def1]; constructor
        · rintro ⟨v, hv⟩; exact (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp hv)).1
        · rintro rfl; exact ⟨u, (TARSKI.def1 _ _).mpr rfl⟩
      have hgrng : RELAT_1.rng g ⊆ a := fun v hv => by
        obtain ⟨m, hm⟩ := (RELAT_1.rng_iff _ v).mp hv
        exact (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp hm)).2 ▸ hua
      exact ⟨g, (TARSKI.def1 _ _).mpr rfl, (FUNCT_2.def2 _ _ g).mpr ⟨g, hgfun, rfl, hgdom, hgrng⟩⟩
  have hT_in_X : T ∈ X := (th2 (o := ∅) hX).2 hF
  have hsT_in_X : TARSKI.singleton T ∈ X := (th2 (A := ∅) hX).1.mp hT_in_X
  have hZ_in_X : opA6 b (TARSKI.singleton T) ∈ X := hX.2.2.2.2.2.1 b _ hb hsT_in_X
  have heq : opA6 b (TARSKI.singleton T) =
      AXIOMS.sep (FUNCT_2.Funcs (fs \ TARSKI.singleton n) a)
        (fun x => ∃ u, TARSKI.singleton (TARSKI.pair n u) ∪ x ∈ b) := by
    apply TARSKI.th1; intro q
    rw [mem_opA6, AXIOMS.sep_iff]; constructor
    · rintro ⟨y, t, hyb, ht, rfl⟩
      rw [(TARSKI.def1 T t).mp ht]
      obtain ⟨f, hfun, hfeq, hdom, hrng⟩ := (FUNCT_2.def2 fs a y).mp (hbsub y hyb)
      rw [hfeq] at hyb ⊢
      have hnd : n ∈ RELAT_1.dom f := hdom.symm ▸ hn
      have hfn_a : FUNCT_1.apply f n ∈ a := hrng _ (FUNCT_1.th3 hfun.2 hnd)
      have hqfun : FUNCT_1.isFunction (f \ T) :=
        ⟨fun p hp => hfun.1 p ((XBOOLE_0.def5 _ _ _).mp hp).1,
         fun u v1 v2 h1 h2 => hfun.2 u v1 v2 ((XBOOLE_0.def5 _ _ _).mp h1).1 ((XBOOLE_0.def5 _ _ _).mp h2).1⟩
      have hqdom : RELAT_1.dom (f \ T) = fs \ TARSKI.singleton n := by
        apply TARSKI.th1; intro m
        rw [RELAT_1.dom_iff, XBOOLE_0.def5, TARSKI.def1]; constructor
        · rintro ⟨v, hv⟩
          have ⟨h1, h2⟩ := (XBOOLE_0.def5 _ _ _).mp hv
          refine ⟨hdom ▸ RELAT_1.pair_mem_dom h1, fun hmn => h2 ((hT_mem _).mpr ⟨v, hrng v (RELAT_1.pair_mem_rng h1), by rw [hmn]⟩)⟩
        · rintro ⟨hmfs, hmn⟩
          obtain ⟨v, hv⟩ := (RELAT_1.dom_iff f m).mp (hdom.symm ▸ hmfs)
          refine ⟨v, (XBOOLE_0.def5 _ _ _).mpr ⟨hv, fun hT_m => ?_⟩⟩
          obtain ⟨u, _, heq⟩ := (hT_mem _).mp hT_m
          exact hmn (TARSKI.pair_inj.mp heq).1
      have hqrng : RELAT_1.rng (f \ T) ⊆ a := fun v hv => by
        obtain ⟨m, hm⟩ := (RELAT_1.rng_iff _ v).mp hv
        exact hrng v (RELAT_1.pair_mem_rng ((XBOOLE_0.def5 _ _ _).mp hm).1)
      have hqF : f \ T ∈ FUNCT_2.Funcs (fs \ TARSKI.singleton n) a :=
        (FUNCT_2.def2 _ _ _).mpr ⟨f \ T, hqfun, rfl, hqdom, hqrng⟩
      have hunion : TARSKI.singleton (TARSKI.pair n (FUNCT_1.apply f n)) ∪ (f \ T) = f := by
        apply TARSKI.th1; intro p; rw [XBOOLE_0.def3, TARSKI.def1, XBOOLE_0.def5]; constructor
        · rintro (rfl | ⟨hp, _⟩)
          · exact (FUNCT_1.def2 (f := f) (x := n)).1 hnd
          · exact hp
        · intro hp
          obtain ⟨m, v, rfl⟩ := hfun.1 p hp
          by_cases hmn : m = n
          · subst hmn
            exact Or.inl (congrArg (TARSKI.pair m) (hfun.2 m v _ hp ((FUNCT_1.def2 (f := f) (x := m)).1 hnd)))
          · refine Or.inr ⟨hp, fun hTm => ?_⟩
            obtain ⟨u, _, heq⟩ := (hT_mem _).mp hTm
            exact hmn (TARSKI.pair_inj.mp heq).1
      exact ⟨hqF, FUNCT_1.apply f n, hunion.symm ▸ hyb⟩
    · rintro ⟨hqF, u, hub⟩
      obtain ⟨g, hgfun, hgeq, hgdom, _⟩ := (FUNCT_2.def2 _ _ q).mp hqF
      rw [hgeq] at hub ⊢
      have hsub_eq : (TARSKI.singleton (TARSKI.pair n u) ∪ g) \ T = g := by
        obtain ⟨f, hfun, hfeq, _, hfrng⟩ := (FUNCT_2.def2 fs a _).mp (hbsub _ hub)
        have hua : u ∈ a := hfrng u (RELAT_1.pair_mem_rng (hfeq ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))))
        apply TARSKI.th1; intro p; rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]; constructor
        · rintro ⟨rfl | hpg, hpT⟩
          · exact False.elim (hpT ((hT_mem _).mpr ⟨u, hua, rfl⟩))
          · exact hpg
        · intro hpg
          refine ⟨Or.inr hpg, fun hpT => ?_⟩
          obtain ⟨w, _, rfl⟩ := (hT_mem p).mp hpT
          exact ((XBOOLE_0.def5 _ _ _).mp (hgdom ▸ RELAT_1.pair_mem_dom hpg)).2 ((TARSKI.def1 n n).mpr rfl)
      exact ⟨TARSKI.singleton (TARSKI.pair n u) ∪ g, T, hub, (TARSKI.def1 T T).mpr rfl, hsub_eq.symm⟩
  rw [← heq]; exact hZ_in_X

/-- `ZF_FUND1:15` (`Th15`) — `{{[n, x]} ∪ y : x ∈ a} ∈ X`. -/
theorem th15 {X fs n a y : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hfs_fin : FINSET_1.isFinite fs) (hfs_om : fs ⊆ ORDINAL1.omega)
    (hn : n ∈ ORDINAL1.omega) (ha : a ∈ X) (haX : a ⊆ X)
    (hy : y ∈ FUNCT_2.Funcs fs a) :
    opA5 (opA4 (TARSKI.singleton n) a) (TARSKI.singleton y) ∈ X :=
  th12 hne hX hn ha ((th2 (A := ∅) hX).1.mp (th14 hne hX hfs_fin hfs_om haX hy))

/-- `ZF_FUND1:16` (`Th16`) — Slice `{x ∈ a : {[n, x]} ∪ y ∈ b} ∈ X`. -/
theorem th16 {X fs n a y b : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hfs_fin : FINSET_1.isFinite fs) (hfs_om : fs ⊆ ORDINAL1.omega)
    (hn : n ∈ ORDINAL1.omega) (hnfs : n ∉ fs) (ha : a ∈ X) (haX : a ⊆ X)
    (hy : y ∈ FUNCT_2.Funcs fs a)
    (hbsub : b ⊆ FUNCT_2.Funcs (fs ∪ TARSKI.singleton n) a) (hb : b ∈ X) :
    AXIOMS.sep a (fun x => TARSKI.singleton (TARSKI.pair n x) ∪ y ∈ b) ∈ X := by
  let Z := AXIOMS.sep a (fun x => TARSKI.singleton (TARSKI.pair n x) ∪ y ∈ b)
  have hyX : y ∈ X := th14 hne hX hfs_fin hfs_om haX hy
  have hsyX : TARSKI.singleton y ∈ X := (th2 (A := ∅) hX).1.mp hyX
  let T := opA5 (opA4 (TARSKI.singleton n) a) (TARSKI.singleton y)
  have hT : T ∈ X := th15 hne hX hfs_fin hfs_om hn ha haX hy
  let T' := T ∩ b
  have hT' : T' ∈ X := th5 hX hT hb
  let S := opA6 T' (TARSKI.singleton y)
  have hS : S ∈ X := hX.2.2.2.2.2.1 T' _ hT' hsyX
  have hS_iff : ∀ p, p ∈ S ↔ ∃ x, x ∈ Z ∧ p = TARSKI.singleton (TARSKI.pair n x) := by
    obtain ⟨g, hgfun, hgeq, hgdom, _⟩ := (FUNCT_2.def2 fs a y).mp hy
    have hydom : RELAT_1.dom y = fs := hgeq ▸ hgdom
    intro p; rw [mem_opA6]; constructor
    · rintro ⟨w, z, hwT', hz, rfl⟩
      rw [(TARSKI.def1 y z).mp hz]
      have ⟨hwT, hwb⟩ := (XBOOLE_0.def4 _ _ _).mp hwT'
      obtain ⟨x, g', hxa, hg', rfl⟩ := mem_extSet.mp hwT
      rw [(TARSKI.def1 y g').mp hg'] at hwb ⊢
      have hdisj : TARSKI.pair n x ∉ y := fun h => hnfs (hydom ▸ RELAT_1.pair_mem_dom h)
      have hdiff : (TARSKI.singleton (TARSKI.pair n x) ∪ y) \ y = TARSKI.singleton (TARSKI.pair n x) := by
        apply TARSKI.th1; intro q; rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]; constructor
        · rintro ⟨rfl | hqg, hnqg⟩
          · rfl
          · exact False.elim (hnqg hqg)
        · rintro rfl; exact ⟨Or.inl rfl, hdisj⟩
      exact ⟨x, (AXIOMS.sep_iff _ _ _).mpr ⟨hxa, hwb⟩, hdiff⟩
    · rintro ⟨x, hxZ, rfl⟩
      have ⟨hxa, hxb⟩ := (AXIOMS.sep_iff _ _ _).mp hxZ
      have hdisj : TARSKI.pair n x ∉ y := fun h => hnfs (hydom ▸ RELAT_1.pair_mem_dom h)
      have hdiff : (TARSKI.singleton (TARSKI.pair n x) ∪ y) \ y = TARSKI.singleton (TARSKI.pair n x) := by
        apply TARSKI.th1; intro q; rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]; constructor
        · rintro ⟨rfl | hqg, hnqg⟩
          · rfl
          · exact False.elim (hnqg hqg)
        · rintro rfl; exact ⟨Or.inl rfl, hdisj⟩
      refine ⟨TARSKI.singleton (TARSKI.pair n x) ∪ y, y,
        (XBOOLE_0.def4 _ _ _).mpr ⟨mem_extSet.mpr ⟨x, y, hxa, (TARSKI.def1 y y).mpr rfl, rfl⟩, hxb⟩,
        (TARSKI.def1 y y).mpr rfl, hdiff.symm⟩
  let U := TARSKI.union (TARSKI.union (TARSKI.union S))
  have hU : U ∈ X := (th2 (o := ∅) hX).2 ((th2 (o := ∅) hX).2 ((th2 (o := ∅) hX).2 hS))
  have hU_sub : U ⊆ Z ∪ TARSKI.singleton n := by
    intro z hz
    obtain ⟨B1, hzB1, hB1⟩ := (TARSKI.def4 _ _).mp hz
    obtain ⟨B2, hB1B2, hB2⟩ := (TARSKI.def4 _ _).mp hB1
    obtain ⟨B3, hB2B3, hB3⟩ := (TARSKI.def4 _ _).mp hB2
    obtain ⟨x, hxZ, rfl⟩ := (hS_iff B3).mp hB3
    rw [(TARSKI.def1 _ _).mp hB2B3] at hB1B2
    rcases (TARSKI.def2 _ _ _).mp hB1B2 with rfl | rfl
    · rcases (TARSKI.def2 _ _ _).mp hzB1 with rfl | rfl
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hxZ)
    · rw [(TARSKI.def1 _ _).mp hzB1]
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  have hZ_sub : Z ⊆ U := by
    intro x hxZ
    exact (TARSKI.def4 _ _).mpr ⟨TARSKI.upair n x, (TARSKI.def2 _ _ _).mpr (Or.inr rfl),
      (TARSKI.def4 _ _).mpr ⟨TARSKI.pair n x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl),
        (TARSKI.def4 _ _).mpr ⟨TARSKI.singleton (TARSKI.pair n x), (TARSKI.def1 _ _).mpr rfl,
          (hS_iff _).mpr ⟨x, hxZ, rfl⟩⟩⟩⟩
  by_cases hnZ : n ∈ Z
  · have heq : U = Z := TARSKI.th1 fun z => ⟨fun hz => by
      rcases (XBOOLE_0.def3 _ _ _).mp (hU_sub z hz) with h | h
      · exact h
      · exact (TARSKI.def1 n z).mp h ▸ hnZ, hZ_sub z⟩
    change Z ∈ X; rw [← heq]; exact hU
  · have heq : U \ TARSKI.singleton n = Z := TARSKI.th1 fun z => by
      rw [XBOOLE_0.def5, TARSKI.def1]; constructor
      · rintro ⟨hzU, hzn⟩
        rcases (XBOOLE_0.def3 _ _ _).mp (hU_sub z hzU) with h | h
        · exact h
        · exact False.elim (hzn ((TARSKI.def1 n z).mp h))
      · intro hzZ; exact ⟨hZ_sub z hzZ, fun h => hnZ (h ▸ hzZ)⟩
    change Z ∈ X; rw [← heq]
    exact (th4 hX hU ((th2 (A := ∅) hX).1.mp (th7 hne hX n hn))).2.1

/-- `ZF_FUND1:24` (`Th24`) — `{[o, p], [p, p]} (#) {[p, q]} = {[o, q], [p, q]}`. -/
theorem th24 (o p q : TarskiSet.{u}) :
    RELAT_1.comp (TARSKI.upair (TARSKI.pair o p) (TARSKI.pair p p))
      (TARSKI.singleton (TARSKI.pair p q)) =
    TARSKI.upair (TARSKI.pair o q) (TARSKI.pair p q) := by
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨s, u, rfl⟩ := RELAT_1.comp_isRelation _ _ z hz
    obtain ⟨t, h1, h2⟩ := (RELAT_1.def8 _ _ s u).mp hz
    have ⟨htp, huq⟩ := TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h2)
    rcases (TARSKI.def2 _ _ _).mp h1 with h1a | h1b
    · have ⟨hso, _⟩ := TARSKI.pair_inj.mp h1a
      rw [hso, huq]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    · have ⟨hsp, _⟩ := TARSKI.pair_inj.mp h1b
      rw [hsp, huq]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  · intro hz
    rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
    · exact (RELAT_1.def8 _ _ o q).mpr ⟨p, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), (TARSKI.def1 _ _).mpr rfl⟩
    · exact (RELAT_1.def8 _ _ p q).mpr ⟨p, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), (TARSKI.def1 _ _).mpr rfl⟩

/-- `ZF_FUND1:25` (`Th25`) — `p ≠ r → {[o, p], [q, r]} (#) {[p, s], [r, t]} = {[o, s], [q, t]}`. -/
theorem th25 {o p q r s t : TarskiSet.{u}} (hpr : p ≠ r) :
    RELAT_1.comp (TARSKI.upair (TARSKI.pair o p) (TARSKI.pair q r))
      (TARSKI.upair (TARSKI.pair p s) (TARSKI.pair r t)) =
    TARSKI.upair (TARSKI.pair o s) (TARSKI.pair q t) := by
  apply TARSKI.th1; intro z; constructor
  · intro hz
    obtain ⟨u, v, rfl⟩ := RELAT_1.comp_isRelation _ _ z hz
    obtain ⟨w, h1, h2⟩ := (RELAT_1.def8 _ _ u v).mp hz
    rcases (TARSKI.def2 _ _ _).mp h1 with h1a | h1b <;>
    rcases (TARSKI.def2 _ _ _).mp h2 with h2a | h2b
    · have ⟨huo, _⟩ := TARSKI.pair_inj.mp h1a
      have ⟨_, hvs⟩ := TARSKI.pair_inj.mp h2a
      rw [huo, hvs]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
    · have ⟨_, hwp⟩ := TARSKI.pair_inj.mp h1a
      have ⟨hwr, _⟩ := TARSKI.pair_inj.mp h2b
      exact False.elim (hpr (hwp.symm.trans hwr))
    · have ⟨_, hwr⟩ := TARSKI.pair_inj.mp h1b
      have ⟨hwp, _⟩ := TARSKI.pair_inj.mp h2a
      exact False.elim (hpr (hwp.symm.trans hwr))
    · have ⟨huq, _⟩ := TARSKI.pair_inj.mp h1b
      have ⟨_, hvt⟩ := TARSKI.pair_inj.mp h2b
      rw [huq, hvt]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  · intro hz
    rcases (TARSKI.def2 _ _ _).mp hz with rfl | rfl
    · exact (RELAT_1.def8 _ _ o s).mpr ⟨p, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
    · exact (RELAT_1.def8 _ _ q t).mpr ⟨r, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩

/-- `ZF_FUND1:17` (`Th17`) — `{{[0, x], [1, x]} : x ∈ a} ∈ X`. -/
theorem th17 {X a : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X) (ha : a ∈ X) :
    AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.upair zeroV oneV) a))
      (fun z => ∃ x, x ∈ a ∧ z = TARSKI.upair (TARSKI.pair zeroV x) (TARSKI.pair oneV x)) ∈ X := by
  have h0X : zeroV ∈ X := th3 hne hX
  have h1X : oneV ∈ X := (th23 hne hX ((ORDINAL1.def12 _).mp ORDINAL1.empty_isNatural)).2.2
  let f := TARSKI.upair (TARSKI.pair zeroV oneV) (TARSKI.pair oneV oneV)
  have hfX : f ∈ X := (th6 hX (th6 hX h0X h1X).2 (th6 hX h1X h1X).2).1
  let F := opA4 (TARSKI.singleton oneV) a
  have hFX : F ∈ X := hX.2.2.2.1 _ _ ((th2 (A := ∅) hX).1.mp h1X) ha
  have hZ : opA7 (TARSKI.singleton f) F ∈ X := hX.2.2.2.2.2.2 _ _ ((th2 (A := ∅) hX).1.mp hfX) hFX
  have heq : opA7 (TARSKI.singleton f) F =
      AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.upair zeroV oneV) a))
        (fun z => ∃ x, x ∈ a ∧ z = TARSKI.upair (TARSKI.pair zeroV x) (TARSKI.pair oneV x)) := by
    apply TARSKI.th1; intro z
    rw [mem_opA7, AXIOMS.sep_iff]; constructor
    · rintro ⟨g, h, hg, hh, rfl⟩
      rw [(TARSKI.def1 f g).mp hg]
      obtain ⟨u, x, hu, hxa, rfl⟩ := mem_opA4.mp hh
      rw [(TARSKI.def1 oneV u).mp hu, th24 zeroV oneV x]
      refine ⟨(ZFMISC_1.def1 _ _).mpr fun p hp => ?_, x, hxa, rfl⟩
      rcases (TARSKI.def2 _ _ _).mp hp with rfl | rfl
      · exact (ZFMISC_1.def2 _ _ _).mpr ⟨zeroV, x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), hxa, rfl⟩
      · exact (ZFMISC_1.def2 _ _ _).mpr ⟨oneV, x, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), hxa, rfl⟩
    · rintro ⟨_, x, hxa, rfl⟩
      exact ⟨f, TARSKI.singleton (TARSKI.pair oneV x), (TARSKI.def1 f f).mpr rfl,
        mem_opA4.mpr ⟨oneV, x, (TARSKI.def1 oneV oneV).mpr rfl, hxa, rfl⟩, (th24 zeroV oneV x).symm⟩
  rw [← heq]; exact hZ

-- ============================================================
-- Coding and Diagram lemmas (Th26 - Th37)
-- ============================================================

/-- `ZF_FUND1:28` (`Th28`) — Bijection properties of `decode` and `decode"`. -/
theorem th28 :
    RELAT_1.dom (decode : TarskiSet.{u}) = ORDINAL1.omega ∧
    RELAT_1.rng (decode : TarskiSet.{u}) = ZF_LANG.VAR ∧
    FUNCT_1.isOneToOne (decode : TarskiSet.{u}) ∧
    FUNCT_1.isOneToOne (FUNCT_1.inv (decode : TarskiSet.{u})) ∧
    RELAT_1.dom (FUNCT_1.inv (decode : TarskiSet.{u})) = ZF_LANG.VAR ∧
    RELAT_1.rng (FUNCT_1.inv (decode : TarskiSet.{u})) = ORDINAL1.omega := by
  exact ⟨decode_dom, decode_rng, decode_isOneToOne, inv_decode_isOneToOne,
    inv_decode_dom, inv_decode_rng⟩

/-- `ZF_FUND1:30` (`Th30`) — `A ∈ omega → A = x".(x.A)`. -/
theorem th30 {A : TarskiSet.{u}} (hA : A ∈ ORDINAL1.omega) :
    A = varCode (ZF_LANG.varX A) := (varCode_varX hA).symm

/-- `ZF_FUND1:31` (`Th31`) -/
theorem th31 {E f fs : TarskiSet.{u}} (hE : E ≠ ∅) (hfs : fs ⊆ ORDINAL1.omega)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) :
    RELAT_1.dom (RELAT_1.restrict (RELAT_1.comp decode f) fs) = fs ∧
    RELAT_1.rng (RELAT_1.restrict (RELAT_1.comp decode f) fs) ⊆ E ∧
    RELAT_1.restrict (RELAT_1.comp decode f) fs ∈ FUNCT_2.Funcs fs E ∧
    RELAT_1.dom (RELAT_1.comp decode f) = ORDINAL1.omega :=
  restrict_comp_decode_mem_Funcs hE hfs hf

/-- `ZF_FUND1:32` (`Th32`) -/
theorem th32 {E f v1 : TarskiSet.{u}} (hE : E ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E) (hv : ZF_LANG.isVariable v1) :
    FUNCT_1.apply decode (varCode v1) = v1 ∧
    FUNCT_1.apply (FUNCT_1.inv decode) v1 = varCode v1 ∧
    FUNCT_1.apply (RELAT_1.comp decode f) (varCode v1) = FUNCT_1.apply f v1 := by
  have h1 : FUNCT_1.apply decode (varCode v1) = v1 := (def2 (varCode_mem_omega hv)).trans (def3 hv)
  have hdom : varCode v1 ∈ RELAT_1.dom (RELAT_1.comp decode f) := by
    rw [(restrict_comp_decode_mem_Funcs hE (fun _ h => h) hf).2.2.2]
    exact varCode_mem_omega hv
  exact ⟨h1, rfl, by rw [FUNCT_1.th12 decode_isFunction.2 hf.1.1.2 hdom, h1]⟩

/-- `ZF_FUND1:33` (`Th33`) — `p ∈ code A ↔ ∃ v1 ∈ A, p = x".v1`. -/
theorem th33 {A p : TarskiSet.{u}} (hA : A ⊆ ZF_LANG.VAR) :
    p ∈ code A ↔ ∃ v1, v1 ∈ A ∧ p = varCode v1 := by
  rw [code, FUNCT_1.def6 inv_decode_isFunction.2]
  constructor
  · rintro ⟨v1, _, hv1A, rfl⟩; exact ⟨v1, hv1A, rfl⟩
  · rintro ⟨v1, hv1A, rfl⟩
    exact ⟨v1, inv_decode_dom.symm ▸ hA v1 hv1A, hv1A, rfl⟩

/-- `ZF_FUND1:26` (`Th26`) — `code {v1} = {x".v1} ∧ code {v1, v2} = {x".v1, x".v2}`. -/
theorem th26 {v1 v2 : TarskiSet.{u}}
    (hv1 : ZF_LANG.isVariable v1) (hv2 : ZF_LANG.isVariable v2) :
    code (TARSKI.singleton v1) = TARSKI.singleton (varCode v1) ∧
    code (TARSKI.upair v1 v2) = TARSKI.upair (varCode v1) (varCode v2) := by
  constructor
  · apply TARSKI.th1; intro p
    rw [th33 (fun z hz => (TARSKI.def1 v1 z).mp hz ▸ hv1), TARSKI.def1]; constructor
    · rintro ⟨w, hw, rfl⟩; rw [(TARSKI.def1 v1 w).mp hw]
    · rintro rfl; exact ⟨v1, (TARSKI.def1 v1 v1).mpr rfl, rfl⟩
  · apply TARSKI.th1; intro p
    rw [th33 (fun z hz => ((TARSKI.def2 v1 v2 z).mp hz).elim (· ▸ hv1) (· ▸ hv2)), TARSKI.def2]; constructor
    · rintro ⟨w, hw, rfl⟩
      rcases (TARSKI.def2 v1 v2 w).mp hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨v1, (TARSKI.def2 v1 v2 v1).mpr (Or.inl rfl), rfl⟩
      · exact ⟨v2, (TARSKI.def2 v1 v2 v2).mpr (Or.inr rfl), rfl⟩

/-- `ZF_FUND1:27` (`Th27`) — `dom f = {o, q} ↔ f = {[o, f.o], [q, f.q]}`. -/
theorem th27 {f o q : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    RELAT_1.dom f = TARSKI.upair o q ↔
      f = TARSKI.upair (TARSKI.pair o (FUNCT_1.apply f o)) (TARSKI.pair q (FUNCT_1.apply f q)) := by
  constructor
  · intro hdom
    apply TARSKI.th1; intro p; rw [TARSKI.def2]; constructor
    · intro hp
      obtain ⟨u, v, rfl⟩ := hf.1 p hp
      have hu := RELAT_1.pair_mem_dom hp
      have hv : v = FUNCT_1.apply f u := hf.2 u v _ hp ((FUNCT_1.def2 (f := f) (x := u)).1 hu)
      rcases (TARSKI.def2 o q u).mp (hdom ▸ hu) with rfl | rfl
      · exact Or.inl (by rw [hv])
      · exact Or.inr (by rw [hv])
    · rintro (rfl | rfl)
      · exact (FUNCT_1.def2 (f := f) (x := o)).1 (hdom.symm ▸ (TARSKI.def2 o q o).mpr (Or.inl rfl))
      · exact (FUNCT_1.def2 (f := f) (x := q)).1 (hdom.symm ▸ (TARSKI.def2 o q q).mpr (Or.inr rfl))
  · intro hfeq
    apply TARSKI.th1; intro u; rw [RELAT_1.dom_iff, TARSKI.def2]; constructor
    · rintro ⟨v, hv⟩
      rw [hfeq] at hv
      rcases (TARSKI.def2 _ _ _).mp hv with h1 | h2
      · exact Or.inl (TARSKI.pair_inj.mp h1).1
      · exact Or.inr (TARSKI.pair_inj.mp h2).1
    · rintro (huo | huq)
      · rw [huo]; exact ⟨FUNCT_1.apply f o, by have h := (TARSKI.def2 (TARSKI.pair o (FUNCT_1.apply f o)) (TARSKI.pair q (FUNCT_1.apply f q)) (TARSKI.pair o (FUNCT_1.apply f o))).mpr (Or.inl rfl); rwa [← hfeq] at h⟩
      · rw [huq]; exact ⟨FUNCT_1.apply f q, by have h := (TARSKI.def2 (TARSKI.pair o (FUNCT_1.apply f o)) (TARSKI.pair q (FUNCT_1.apply f q)) (TARSKI.pair q (FUNCT_1.apply f q))).mpr (Or.inr rfl); rwa [← hfeq] at h⟩

/-- `ZF_FUND1:29` (`Th29`) — `A` and `code A` are equipotent. -/
theorem th29 {A : TarskiSet.{u}} (hA : A ⊆ ZF_LANG.VAR) :
    TARSKI.are_equipotent A (code A) := by
  let g := RELAT_1.restrict (FUNCT_1.inv decode) A
  have hgfun : FUNCT_1.isFunction g :=
    ⟨RELAT_1.restrict_isRelation _ _,
     fun u v1 v2 h1 h2 => inv_decode_isFunction.2 u v1 v2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
  have hgdom : RELAT_1.dom g = A := TARSKI.th1 fun u => by
    rw [RELAT_1.th57, inv_decode_dom]; exact ⟨And.left, fun hu => ⟨hu, hA u hu⟩⟩
  have hgrng : RELAT_1.rng g = code A := by
    apply TARSKI.th1; intro y
    rw [RELAT_1.rng_iff, code, RELAT_1.def13]; constructor
    · rintro ⟨u, hu⟩
      have ⟨huA, huinv⟩ := (RELAT_1.def11 _ _ u y).mp hu
      exact ⟨u, huinv, huA⟩
    · rintro ⟨u, huinv, huA⟩
      exact ⟨u, (RELAT_1.def11 _ _ u y).mpr ⟨huA, huinv⟩⟩
  have hg11 : FUNCT_1.isOneToOne g := by
    intro u1 u2 hu1 hu2 heq
    have hu1' : u1 ∈ RELAT_1.dom (FUNCT_1.inv decode) := inv_decode_dom.symm ▸ hA u1 (hgdom ▸ hu1)
    have hu2' : u2 ∈ RELAT_1.dom (FUNCT_1.inv decode) := inv_decode_dom.symm ▸ hA u2 (hgdom ▸ hu2)
    have h1 := FUNCT_1.th49 (f := FUNCT_1.inv decode) (X := A) inv_decode_isFunction.2 (hgdom ▸ hu1)
    have h2 := FUNCT_1.th49 (f := FUNCT_1.inv decode) (X := A) inv_decode_isFunction.2 (hgdom ▸ hu2)
    exact inv_decode_isOneToOne u1 u2 hu1' hu2' (h1.symm.trans (heq.trans h2))
  exact (WELLORD2.are_equipotent_fun A (code A)).mpr ⟨g, hgfun, hg11, hgdom, hgrng⟩

/-- `ZF_FUND1:34` (`Th34`) — `code(A ∪ B) = code A ∪ code B ∧ code(A \ B) = code A \ code B`. -/
theorem th34 {A B : TarskiSet.{u}} (hA : A ⊆ ZF_LANG.VAR) (hB : B ⊆ ZF_LANG.VAR) :
    code (A ∪ B) = code A ∪ code B ∧ code (A \ B) = code A \ code B := by
  constructor
  · apply TARSKI.th1; intro p
    rw [th33 (XBOOLE_1.th8 hA hB), XBOOLE_0.def3, th33 hA, th33 hB]; constructor
    · rintro ⟨v, hv, rfl⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hv with h | h
      · exact Or.inl ⟨v, h, rfl⟩
      · exact Or.inr ⟨v, h, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hv), rfl⟩
      · exact ⟨v, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv), rfl⟩
  · apply TARSKI.th1; intro p
    rw [th33 (fun z hz => hA z ((XBOOLE_0.def5 _ _ _).mp hz).1), XBOOLE_0.def5, th33 hA, th33 hB]; constructor
    · rintro ⟨v, hv, rfl⟩
      have ⟨hvA, hnvB⟩ := (XBOOLE_0.def5 _ _ _).mp hv
      refine ⟨⟨v, hvA, rfl⟩, fun ⟨w, hwB, heq⟩ => hnvB ?_⟩
      have hvw : v = w := inv_decode_isOneToOne v w (inv_decode_dom.symm ▸ hA v hvA)
        (inv_decode_dom.symm ▸ hB w hwB) heq
      exact hvw ▸ hwB
    · rintro ⟨⟨v, hvA, rfl⟩, hnot⟩
      exact ⟨v, (XBOOLE_0.def5 _ _ _).mpr ⟨hvA, fun hvB => hnot ⟨v, hvB, rfl⟩⟩, rfl⟩

/-- `ZF_FUND1:35` (`Th35`) — `v1 ∈ Free H → ((f * decode)|code Free H).(x".v1) = f.v1`. -/
theorem th35 {E f H v1 : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H) (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E)
    (hv : v1 ∈ ZF_MODEL.Free H) :
    FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H))) (varCode v1) =
      FUNCT_1.apply f v1 := by
  have hFreeSub : ZF_MODEL.Free H ⊆ ZF_LANG.VAR := ZF_MODEL.Free_subset_VAR hH
  have hmem : varCode v1 ∈ code (ZF_MODEL.Free H) := (th33 hFreeSub).mpr ⟨v1, hv, rfl⟩
  have hcfun := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
  rw [FUNCT_1.th49 hcfun.2 hmem]
  exact (th32 hE hf (hFreeSub v1 hv)).2.2

/-- `ZF_FUND1:36` (`Th36`) — Coincidence of `St(H, E)` on `code (Free H)`. -/
theorem th36 {E H f g : TarskiSet.{u}} (hE : E ≠ ∅)
    (hH : ZF_LANG.isZFFormula H)
    (hf : FUNCT_2.isFunctionOf f ZF_LANG.VAR E)
    (hg : FUNCT_2.isFunctionOf g ZF_LANG.VAR E)
    (heq : RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H)) =
           RELAT_1.restrict (RELAT_1.comp decode g) (code (ZF_MODEL.Free H)))
    (hSt : f ∈ ZF_MODEL.St H E) :
    g ∈ ZF_MODEL.St H E := by
  have hagree : ∀ x, ZF_LANG.isVariable x → x ∈ ZF_MODEL.Free H → FUNCT_1.apply g x = FUNCT_1.apply f x := by
    intro x _ hx
    rw [← th35 hE hH hf hx, ← th35 hE hH hg hx, heq]
  exact ZF_LANG1.th75 hE hH hf hg hagree hSt

/-- `ZF_FUND1:37` (`Th37`) — Every `p ∈ Funcs(fs, E)` extends to `p = (f * decode)|fs`. -/
theorem th37 {E fs p : TarskiSet.{u}} (hE : E ≠ ∅)
    (hfs : fs ⊆ ORDINAL1.omega) (hp : p ∈ FUNCT_2.Funcs fs E) :
    ∃ f, FUNCT_2.isFunctionOf f ZF_LANG.VAR E ∧
      p = RELAT_1.restrict (RELAT_1.comp decode f) fs := by
  obtain ⟨e0, he0⟩ := XBOOLE_0.th7 hE
  obtain ⟨q, hqfun, heq_q, hqdom, hqrng⟩ := (FUNCT_2.def2 fs E p).mp hp
  rw [heq_q]
  have hconst := FUNCOP_1.mapsTo_isFunction ZF_LANG.VAR E
  let f0 := FUNCOP_1.mapsTo ZF_LANG.VAR e0
  let f1 := RELAT_1.comp (FUNCT_1.inv decode) q
  let f := FUNCT_4.override f0 f1
  have hf1fun : FUNCT_1.isFunction f1 := FUNCT_1.comp_isFunction inv_decode_isFunction hqfun
  have hf0fun := FUNCOP_1.mapsTo_isFunction ZF_LANG.VAR e0
  have hf0dom := FUNCOP_1.mapsTo_dom ZF_LANG.VAR e0
  have hf1dom : RELAT_1.dom f1 ⊆ ZF_LANG.VAR := by
    intro v hv
    have h1 := (FUNCT_1.th11 inv_decode_isFunction.2).mp hv
    exact inv_decode_dom ▸ h1.1
  have hffun : FUNCT_1.isFunction f := FUNCT_4.override_isFunction f0 f1
  have hfdom : RELAT_1.dom f = ZF_LANG.VAR := by
    rw [FUNCT_4.override_dom f0 f1, hf0dom]
    exact TARSKI.th1 fun v => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id (hf1dom v), Or.inl⟩
  have hfrng : RELAT_1.rng f ⊆ E := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := (FUNCT_1.def3 hffun.2).mp hy
    by_cases hv1 : v ∈ RELAT_1.dom f1
    · rw [FUNCT_4.th13 hv1, FUNCT_1.th12 inv_decode_isFunction.2 hqfun.2 hv1]
      exact hqrng _ (FUNCT_1.th3 hqfun.2 ((FUNCT_1.th11 inv_decode_isFunction.2).mp hv1).2)
    · rw [FUNCT_4.th11 hv1, FUNCOP_1.th7 (hfdom ▸ hv)]
      exact he0
  have hfof : FUNCT_2.isFunctionOf f ZF_LANG.VAR E := by
    refine ⟨⟨hffun, fun z hz => ?_⟩, ⟨fun _ => hfdom, fun h0 => False.elim (hE h0)⟩⟩
    obtain ⟨u, v, rfl⟩ := hffun.1 z hz
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨u, v, hfdom ▸ RELAT_1.pair_mem_dom hz, hfrng _ (RELAT_1.pair_mem_rng hz), rfl⟩
  have hcfun := FUNCT_1.comp_isFunction decode_isFunction hffun
  have hr := restrict_comp_decode_mem_Funcs hE hfs hfof
  have hrfun : FUNCT_1.isFunction (RELAT_1.restrict (RELAT_1.comp decode f) fs) :=
    ⟨RELAT_1.restrict_isRelation _ _,
     fun u v1 v2 h1 h2 => hcfun.2 u v1 v2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
  refine ⟨f, hfof, FUNCT_1.th2 hqfun hrfun (hqdom.trans hr.1.symm) fun n hn => ?_⟩
  have hnfs : n ∈ fs := hqdom ▸ hn
  have hnom : n ∈ ORDINAL1.omega := hfs n hnfs
  rw [FUNCT_1.th49 hcfun.2 hnfs, FUNCT_1.th12 decode_isFunction.2 hffun.2 (hr.2.2.2.symm ▸ hnom)]
  have hv_dom : FUNCT_1.apply decode n ∈ RELAT_1.dom f1 := by
    rw [FUNCT_1.th11 inv_decode_isFunction.2]
    refine ⟨by rw [inv_decode_dom, def2 hnom]; exact ZF_LANG.varX_isVariable ((ORDINAL1.def12 _).mpr hnom), ?_⟩
    rw [(FUNCT_1.th34 decode_isFunction decode_isOneToOne (decode_dom.symm ▸ hnom)).1]
    exact hn
  rw [FUNCT_4.th13 hv_dom, FUNCT_1.th12 inv_decode_isFunction.2 hqfun.2 hv_dom,
    (FUNCT_1.th34 decode_isFunction decode_isOneToOne (decode_dom.symm ▸ hnom)).1]

-- ============================================================
-- Diagram closure theorems (Th18 - Th22)
-- ============================================================

/-- `ZF_FUND1:18` (`Th18`) — `Diagram(v1 '=' v2, E) ∈ X ∧ Diagram(v1 'in' v2, E) ∈ X`. -/
theorem th18 {X E v1 v2 : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hE : E ≠ ∅) (hEX : E ∈ X)
    (hv1 : ZF_LANG.isVariable v1) (hv2 : ZF_LANG.isVariable v2) :
    Diagram (ZF_LANG.eqForm v1 v2) E ∈ X ∧ Diagram (ZF_LANG.inForm v1 v2) E ∈ X := by
  have h01 : (zeroV : TarskiSet.{u}) ≠ oneV := fun h => by
    have h1 : (∅ : TarskiSet.{u}) ∈ oneV := (TARSKI.def1 ∅ ∅).mpr rfl
    rw [← h] at h1
    exact (XBOOLE_0.empty_iff ∅).mp h1
  have h0_om : (zeroV : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp ORDINAL1.empty_isNatural
  have h1_om : (oneV : TarskiSet.{u}) ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp ARYTM_3.lm2
  have hn1 := varCode_mem_omega hv1
  have hn2 := varCode_mem_omega hv2
  constructor
  · -- Diagram (v1 '=' v2, E) ∈ X
    by_cases heq_v : v1 = v2
    · subst heq_v
      have hFr : ZF_MODEL.Free (ZF_LANG.eqForm v1 v1) = TARSKI.singleton v1 := by
        rw [ZF_LANG1.th58 hv1 hv1]
        exact TARSKI.th1 fun z => by rw [TARSKI.def2, TARSKI.def1]; exact ⟨fun h => h.elim id id, Or.inl⟩
      have hcode : code (ZF_MODEL.Free (ZF_LANG.eqForm v1 v1)) = TARSKI.singleton (varCode v1) := by
        rw [hFr, (th26 hv1 hv1).1]
      have hDiag : Diagram (ZF_LANG.eqForm v1 v1) E = FUNCT_2.Funcs (TARSKI.singleton (varCode v1)) E := by
        apply TARSKI.th1; intro p
        rw [def5 hE, hcode]; constructor
        · rintro ⟨f, hf, rfl, _⟩
          exact (th31 hE (fun z hz => (TARSKI.def1 _ z).mp hz ▸ hn1) hf).2.2.1
        · intro hp
          obtain ⟨f, hf, rfl⟩ := th37 hE (fun z hz => (TARSKI.def1 _ z).mp hz ▸ hn1) hp
          exact ⟨f, hf, rfl, (ZF_MODEL.th2 hE hv1 hv1 hf).mp rfl⟩
      rw [hDiag]
      exact th9 hne hX (FINSET_1.singleton_isFinite _) (fun z hz => (TARSKI.def1 _ z).mp hz ▸ hn1) hEX
    · have hne_n : varCode v1 ≠ varCode v2 := fun h => heq_v (by rw [← def3 hv1, ← def3 hv2, h])
      have hcode : code (ZF_MODEL.Free (ZF_LANG.eqForm v1 v2)) = TARSKI.upair (varCode v1) (varCode v2) := by
        rw [ZF_LANG1.th58 hv1 hv2, (th26 hv1 hv2).2]
      let a := TARSKI.upair (TARSKI.pair (varCode v1) zeroV) (TARSKI.pair (varCode v2) oneV)
      have haF : a ∈ FUNCT_2.Funcs (TARSKI.upair (varCode v1) (varCode v2)) ORDINAL1.omega := by
        have hafun : FUNCT_1.isFunction a := by
          refine ⟨fun p hp => ((TARSKI.def2 _ _ _).mp hp).elim (fun rfl => ⟨_, _, rfl⟩) (fun rfl => ⟨_, _, rfl⟩),
            fun u x1 x2 h1 h2 => ?_⟩
          rcases (TARSKI.def2 _ _ _).mp h1 with h1a | h1b <;>
          rcases (TARSKI.def2 _ _ _).mp h2 with h2a | h2b
          · exact (TARSKI.pair_inj.mp h1a).2.trans (TARSKI.pair_inj.mp h2a).2.symm
          · exact False.elim (hne_n ((TARSKI.pair_inj.mp h1a).1.symm.trans (TARSKI.pair_inj.mp h2b).1))
          · exact False.elim (hne_n ((TARSKI.pair_inj.mp h2a).1.symm.trans (TARSKI.pair_inj.mp h1b).1))
          · exact (TARSKI.pair_inj.mp h1b).2.trans (TARSKI.pair_inj.mp h2b).2.symm
        have hadom : RELAT_1.dom a = TARSKI.upair (varCode v1) (varCode v2) := TARSKI.th1 fun u => by
          rw [RELAT_1.dom_iff, TARSKI.def2]; constructor
          · rintro ⟨w, hw⟩; rcases (TARSKI.def2 _ _ _).mp hw with h | h
            · exact Or.inl (TARSKI.pair_inj.mp h).1
            · exact Or.inr (TARSKI.pair_inj.mp h).1
          · rintro (rfl | rfl)
            · exact ⟨zeroV, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
            · exact ⟨oneV, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
        have harng : RELAT_1.rng a ⊆ ORDINAL1.omega := fun w hw => by
          obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ w).mp hw
          rcases (TARSKI.def2 _ _ _).mp hu with h | h
          · exact (TARSKI.pair_inj.mp h).2 ▸ h0_om
          · exact (TARSKI.pair_inj.mp h).2 ▸ h1_om
        exact (FUNCT_2.def2 _ _ a).mpr ⟨a, hafun, rfl, hadom, harng⟩
      let B := AXIOMS.sep (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.upair zeroV oneV) E))
        (fun z => ∃ x, x ∈ E ∧ z = TARSKI.upair (TARSKI.pair zeroV x) (TARSKI.pair oneV x))
      have hBX : B ∈ X := th17 hne hX hEX
      have hfs_fin : FINSET_1.isFinite (TARSKI.upair (varCode v1) (varCode v2)) :=
        FINSET_1.upair_isFinite _ _
      have hfs_om : TARSKI.upair (varCode v1) (varCode v2) ⊆ ORDINAL1.omega :=
        fun z hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hn1) (· ▸ hn2)
      have hres : opA7 (TARSKI.singleton a) B ∈ X := th10 hne hX hfs_fin hfs_om haF hBX
      have hDiag : Diagram (ZF_LANG.eqForm v1 v2) E = opA7 (TARSKI.singleton a) B := by
        apply TARSKI.th1; intro p
        rw [def5 hE, mem_opA7, hcode]; constructor
        · rintro ⟨f, hf, rfl, hSt⟩
          have hfeq : FUNCT_1.apply f v1 = FUNCT_1.apply f v2 := (ZF_MODEL.th2 hE hv1 hv2 hf).mpr hSt
          let x := FUNCT_1.apply f v1
          have hxE : x ∈ E := FUNCT_2.th5 hf hE hv1
          have hcfun := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
          have hrfun : FUNCT_1.isFunction (RELAT_1.restrict (RELAT_1.comp decode f) (TARSKI.upair (varCode v1) (varCode v2))) :=
            ⟨RELAT_1.restrict_isRelation _ _,
             fun u w1 w2 h1 h2 => hcfun.2 u w1 w2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
          have hrdom := (th31 hE hfs_om hf).1
          have hpeq := (th27 hrfun).mp hrdom
          have hv1_app : FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp decode f) (TARSKI.upair (varCode v1) (varCode v2))) (varCode v1) = x := by
            rw [FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))]
            exact (th32 hE hf hv1).2.2
          have hv2_app : FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp decode f) (TARSKI.upair (varCode v1) (varCode v2))) (varCode v2) = x := by
            rw [FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))]
            exact (th32 hE hf hv2).2.2.trans hfeq.symm
          rw [hv1_app, hv2_app] at hpeq
          refine ⟨a, TARSKI.upair (TARSKI.pair zeroV x) (TARSKI.pair oneV x),
            (TARSKI.def1 a a).mpr rfl, (AXIOMS.sep_iff _ _ _).mpr ⟨?_, x, hxE, rfl⟩,
            hpeq.trans (th25 h01).symm⟩
          exact (ZFMISC_1.def1 _ _).mpr fun q hq => ((TARSKI.def2 _ _ q).mp hq).elim
            (fun h => h ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨zeroV, x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl), hxE, rfl⟩)
            (fun h => h ▸ (ZFMISC_1.def2 _ _ _).mpr ⟨oneV, x, (TARSKI.def2 _ _ _).mpr (Or.inr rfl), hxE, rfl⟩)
        · rintro ⟨a', b', ha', hb', rfl⟩
          rw [(TARSKI.def1 a a').mp ha']
          obtain ⟨_, x, hxE, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hb'
          rw [th25 h01]
          let p0 := TARSKI.upair (TARSKI.pair (varCode v1) x) (TARSKI.pair (varCode v2) x)
          have hp0fun : FUNCT_1.isFunction p0 := by
            refine ⟨fun q hq => ((TARSKI.def2 _ _ _).mp hq).elim (fun rfl => ⟨_, _, rfl⟩) (fun rfl => ⟨_, _, rfl⟩),
              fun u w1 w2 h1 h2 => ?_⟩
            rcases (TARSKI.def2 _ _ _).mp h1 with h1a | h1b <;>
            rcases (TARSKI.def2 _ _ _).mp h2 with h2a | h2b <;>
            exact (TARSKI.pair_inj.mp ‹_›).2.trans (TARSKI.pair_inj.mp ‹_›).2.symm
          have hp0dom : RELAT_1.dom p0 = TARSKI.upair (varCode v1) (varCode v2) := TARSKI.th1 fun u => by
            rw [RELAT_1.dom_iff, TARSKI.def2]; constructor
            · rintro ⟨w, hw⟩; exact ((TARSKI.def2 _ _ _).mp hw).elim (fun h => Or.inl (TARSKI.pair_inj.mp h).1) (fun h => Or.inr (TARSKI.pair_inj.mp h).1)
            · rintro (rfl | rfl)
              · exact ⟨x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
              · exact ⟨x, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
          have hp0rng : RELAT_1.rng p0 ⊆ E := fun w hw => by
            obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ w).mp hw
            exact ((TARSKI.def2 _ _ _).mp hu).elim (fun h => (TARSKI.pair_inj.mp h).2 ▸ hxE) (fun h => (TARSKI.pair_inj.mp h).2 ▸ hxE)
          obtain ⟨f, hf, hfeq⟩ := th37 hE hfs_om ((FUNCT_2.def2 _ _ p0).mpr ⟨p0, hp0fun, rfl, hp0dom, hp0rng⟩)
          have hcfun := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
          have hfv1 : FUNCT_1.apply f v1 = x := by
            rw [← (th32 hE hf hv1).2.2, ← FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)), ← hfeq]
            have hmem : TARSKI.pair (varCode v1) x ∈ p0 := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
            exact hp0fun.2 _ _ _ ((FUNCT_1.def2 (f := p0) (x := varCode v1)).1 (RELAT_1.pair_mem_dom hmem)) hmem
          have hfv2 : FUNCT_1.apply f v2 = x := by
            rw [← (th32 hE hf hv2).2.2, ← FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)), ← hfeq]
            have hmem : TARSKI.pair (varCode v2) x ∈ p0 := (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
            exact hp0fun.2 _ _ _ ((FUNCT_1.def2 (f := p0) (x := varCode v2)).1 (RELAT_1.pair_mem_dom hmem)) hmem
          exact ⟨f, hf, hfeq, (ZF_MODEL.th2 hE hv1 hv2 hf).mp (hfv1.trans hfv2.symm)⟩
      rw [hDiag]; exact hres
  · -- Diagram (v1 'in' v2, E) ∈ X
    by_cases heq_v : v1 = v2
    · subst heq_v
      have hDiag : Diagram (ZF_LANG.inForm v1 v1) E = ∅ := by
        apply TARSKI.th1; intro p; constructor
        · intro hp
          obtain ⟨f, hf, _, hSt⟩ := (def5 hE).mp hp
          exact False.elim (ORDINAL1.not_mem_self _ ((ZF_MODEL.th3 hE hv1 hv1 hf).mpr hSt))
        · intro hp; exact False.elim ((XBOOLE_0.empty_iff p).mp hp)
      rw [hDiag]; exact th3 hne hX
    · have hne_n : varCode v1 ≠ varCode v2 := fun h => heq_v (by rw [← def3 hv1, ← def3 hv2, h])
      have hcode : code (ZF_MODEL.Free (ZF_LANG.inForm v1 v2)) = TARSKI.upair (varCode v1) (varCode v2) := by
        rw [ZF_LANG1.th59 hv1 hv2, (th26 hv1 hv2).2]
      let a := TARSKI.upair (TARSKI.pair (varCode v1) zeroV) (TARSKI.pair (varCode v2) oneV)
      have haF : a ∈ FUNCT_2.Funcs (TARSKI.upair (varCode v1) (varCode v2)) ORDINAL1.omega := by
        have hafun : FUNCT_1.isFunction a := by
          refine ⟨fun p hp => ((TARSKI.def2 _ _ _).mp hp).elim (fun rfl => ⟨_, _, rfl⟩) (fun rfl => ⟨_, _, rfl⟩),
            fun u x1 x2 h1 h2 => ?_⟩
          rcases (TARSKI.def2 _ _ _).mp h1 with h1a | h1b <;>
          rcases (TARSKI.def2 _ _ _).mp h2 with h2a | h2b
          · exact (TARSKI.pair_inj.mp h1a).2.trans (TARSKI.pair_inj.mp h2a).2.symm
          · exact False.elim (hne_n ((TARSKI.pair_inj.mp h1a).1.symm.trans (TARSKI.pair_inj.mp h2b).1))
          · exact False.elim (hne_n ((TARSKI.pair_inj.mp h2a).1.symm.trans (TARSKI.pair_inj.mp h1b).1))
          · exact (TARSKI.pair_inj.mp h1b).2.trans (TARSKI.pair_inj.mp h2b).2.symm
        have hadom : RELAT_1.dom a = TARSKI.upair (varCode v1) (varCode v2) := TARSKI.th1 fun u => by
          rw [RELAT_1.dom_iff, TARSKI.def2]; constructor
          · rintro ⟨w, hw⟩; exact ((TARSKI.def2 _ _ _).mp hw).elim (fun h => Or.inl (TARSKI.pair_inj.mp h).1) (fun h => Or.inr (TARSKI.pair_inj.mp h).1)
          · rintro (rfl | rfl)
            · exact ⟨zeroV, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
            · exact ⟨oneV, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
        have harng : RELAT_1.rng a ⊆ ORDINAL1.omega := fun w hw => by
          obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ w).mp hw
          exact ((TARSKI.def2 _ _ _).mp hu).elim (fun h => (TARSKI.pair_inj.mp h).2 ▸ h0_om) (fun h => (TARSKI.pair_inj.mp h).2 ▸ h1_om)
        exact (FUNCT_2.def2 _ _ a).mpr ⟨a, hafun, rfl, hadom, harng⟩
      have hA1 : opA1 E ∈ X := hX.1 E hEX
      have hfs_fin : FINSET_1.isFinite (TARSKI.upair (varCode v1) (varCode v2)) := FINSET_1.upair_isFinite _ _
      have hfs_om : TARSKI.upair (varCode v1) (varCode v2) ⊆ ORDINAL1.omega :=
        fun z hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hn1) (· ▸ hn2)
      have hres : opA7 (TARSKI.singleton a) (opA1 E) ∈ X := th10 hne hX hfs_fin hfs_om haF hA1
      have hDiag : Diagram (ZF_LANG.inForm v1 v2) E = opA7 (TARSKI.singleton a) (opA1 E) := by
        apply TARSKI.th1; intro p
        rw [def5 hE, mem_opA7, hcode]; constructor
        · rintro ⟨f, hf, rfl, hSt⟩
          have hfin : FUNCT_1.apply f v1 ∈ FUNCT_1.apply f v2 := (ZF_MODEL.th3 hE hv1 hv2 hf).mpr hSt
          let x := FUNCT_1.apply f v1
          let y := FUNCT_1.apply f v2
          have hxE : x ∈ E := FUNCT_2.th5 hf hE hv1
          have hyE : y ∈ E := FUNCT_2.th5 hf hE hv2
          have hcfun := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
          have hrfun : FUNCT_1.isFunction (RELAT_1.restrict (RELAT_1.comp decode f) (TARSKI.upair (varCode v1) (varCode v2))) :=
            ⟨RELAT_1.restrict_isRelation _ _,
             fun u w1 w2 h1 h2 => hcfun.2 u w1 w2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
          have hpeq := (th27 hrfun).mp (th31 hE hfs_om hf).1
          have hv1_app : FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp decode f) (TARSKI.upair (varCode v1) (varCode v2))) (varCode v1) = x := by
            rw [FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl))]; exact (th32 hE hf hv1).2.2
          have hv2_app : FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp decode f) (TARSKI.upair (varCode v1) (varCode v2))) (varCode v2) = y := by
            rw [FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl))]; exact (th32 hE hf hv2).2.2
          rw [hv1_app, hv2_app] at hpeq
          exact ⟨a, TARSKI.upair (TARSKI.pair zeroV x) (TARSKI.pair oneV y),
            (TARSKI.def1 a a).mpr rfl, mem_opA1.mpr ⟨x, y, hfin, hxE, hyE, rfl⟩,
            hpeq.trans (th25 h01).symm⟩
        · rintro ⟨a', b', ha', hb', rfl⟩
          rw [(TARSKI.def1 a a').mp ha']
          obtain ⟨x, y, hxy, hxE, hyE, rfl⟩ := mem_opA1.mp hb'
          rw [th25 h01]
          let p0 := TARSKI.upair (TARSKI.pair (varCode v1) x) (TARSKI.pair (varCode v2) y)
          have hp0fun : FUNCT_1.isFunction p0 := by
            refine ⟨fun q hq => ((TARSKI.def2 _ _ _).mp hq).elim (fun rfl => ⟨_, _, rfl⟩) (fun rfl => ⟨_, _, rfl⟩),
              fun u w1 w2 h1 h2 => ?_⟩
            rcases (TARSKI.def2 _ _ _).mp h1 with h1a | h1b <;>
            rcases (TARSKI.def2 _ _ _).mp h2 with h2a | h2b
            · exact (TARSKI.pair_inj.mp h1a).2.trans (TARSKI.pair_inj.mp h2a).2.symm
            · exact False.elim (hne_n ((TARSKI.pair_inj.mp h1a).1.symm.trans (TARSKI.pair_inj.mp h2b).1))
            · exact False.elim (hne_n ((TARSKI.pair_inj.mp h2a).1.symm.trans (TARSKI.pair_inj.mp h1b).1))
            · exact (TARSKI.pair_inj.mp h1b).2.trans (TARSKI.pair_inj.mp h2b).2.symm
          have hp0dom : RELAT_1.dom p0 = TARSKI.upair (varCode v1) (varCode v2) := TARSKI.th1 fun u => by
            rw [RELAT_1.dom_iff, TARSKI.def2]; constructor
            · rintro ⟨w, hw⟩; exact ((TARSKI.def2 _ _ _).mp hw).elim (fun h => Or.inl (TARSKI.pair_inj.mp h).1) (fun h => Or.inr (TARSKI.pair_inj.mp h).1)
            · rintro (rfl | rfl)
              · exact ⟨x, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
              · exact ⟨y, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
          have hp0rng : RELAT_1.rng p0 ⊆ E := fun w hw => by
            obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ w).mp hw
            exact ((TARSKI.def2 _ _ _).mp hu).elim (fun h => (TARSKI.pair_inj.mp h).2 ▸ hxE) (fun h => (TARSKI.pair_inj.mp h).2 ▸ hyE)
          obtain ⟨f, hf, hfeq⟩ := th37 hE hfs_om ((FUNCT_2.def2 _ _ p0).mpr ⟨p0, hp0fun, rfl, hp0dom, hp0rng⟩)
          have hcfun := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
          have hfv1 : FUNCT_1.apply f v1 = x := by
            rw [← (th32 hE hf hv1).2.2, ← FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)), ← hfeq]
            have hmem : TARSKI.pair (varCode v1) x ∈ p0 := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
            exact hp0fun.2 _ _ _ ((FUNCT_1.def2 (f := p0) (x := varCode v1)).1 (RELAT_1.pair_mem_dom hmem)) hmem
          have hfv2 : FUNCT_1.apply f v2 = y := by
            rw [← (th32 hE hf hv2).2.2, ← FUNCT_1.th49 hcfun.2 ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)), ← hfeq]
            have hmem : TARSKI.pair (varCode v2) y ∈ p0 := (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
            exact hp0fun.2 _ _ _ ((FUNCT_1.def2 (f := p0) (x := varCode v2)).1 (RELAT_1.pair_mem_dom hmem)) hmem
          exact ⟨f, hf, hfeq, (ZF_MODEL.th3 hE hv1 hv2 hf).mp (by rw [hfv1, hfv2]; exact hxy)⟩
      rw [hDiag]; exact hres

/-- `ZF_FUND1:19` (`Th19`) — `Diagram(H, E) ∈ X → Diagram('not' H, E) ∈ X`. -/
theorem th19 {X E H : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hE : E ≠ ∅) (hEX : E ∈ X) (hH : ZF_LANG.isZFFormula H)
    (hDH : Diagram H E ∈ X) :
    Diagram (ZF_LANG.negForm H) E ∈ X := by
  have hF : FUNCT_2.Funcs (code (ZF_MODEL.Free H)) E ∈ X :=
    th9 hne hX (code_isFinite (ZF_LANG1.Free_isFinite hH)) (code_subset_omega _) hEX
  have heq : Diagram (ZF_LANG.negForm H) E =
      FUNCT_2.Funcs (code (ZF_MODEL.Free H)) E \ Diagram H E := by
    apply TARSKI.th1; intro p
    rw [def5 hE, XBOOLE_0.def5, def5 hE, ZF_LANG1.th60 hH]; constructor
    · rintro ⟨f, hf, rfl, hSt⟩
      refine ⟨(th31 hE (code_subset_omega (ZF_MODEL.Free H)) hf).2.2.1, fun ⟨g, hg, hge, hgSt⟩ => ?_⟩
      exact ((ZF_MODEL.th4 hE hH hf).mpr hSt) (th36 hE hH hg hf hge.symm hgSt)
    · rintro ⟨hpF, hnot⟩
      obtain ⟨f, hf, rfl⟩ := th37 hE (code_subset_omega _) hpF
      exact ⟨f, hf, rfl, (ZF_MODEL.th4 hE hH hf).mp (fun hSt => hnot ⟨f, hf, rfl, hSt⟩)⟩
  rw [heq]; exact (th4 hX hF hDH).2.1

-- Helper for Th20: extending a subset of `Funcs(A, E)` to `Funcs(A ∪ B, E)` preserves membership in `X`.
private theorem extend_diagram_mem {X E A B D : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hEX : E ∈ X)
    (_hA_om : A ⊆ ORDINAL1.omega)
    (hB_fin : FINSET_1.isFinite B) (hB_om : B ⊆ ORDINAL1.omega)
    (hD : D ∈ X) (hDsub : D ⊆ FUNCT_2.Funcs A E) :
    AXIOMS.sep (FUNCT_2.Funcs (A ∪ B) E) (fun p => RELAT_1.restrict p A ∈ D) ∈ X := by
  refine FINSET_1.sch_Finite
    (fun C => AXIOMS.sep (FUNCT_2.Funcs (A ∪ C) E) (fun p => RELAT_1.restrict p A ∈ D) ∈ X)
    hB_fin ?_ ?_
  · have h0 : AXIOMS.sep (FUNCT_2.Funcs (A ∪ ∅) E) (fun p => RELAT_1.restrict p A ∈ D) = D := by
      have hAe : A ∪ ∅ = A := TARSKI.th1 fun z => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id (fun h0 => False.elim ((XBOOLE_0.empty_iff z).mp h0)), Or.inl⟩
      rw [hAe]
      apply TARSKI.th1; intro p; rw [AXIOMS.sep_iff]; constructor
      · rintro ⟨hpF, hres⟩
        obtain ⟨f, hfun, hfeq, hdom, _⟩ := (FUNCT_2.def2 A E p).mp hpF
        rw [hfeq] at hres ⊢
        have hreq : RELAT_1.restrict f A = f := by
          apply TARSKI.th1; intro q; constructor
          · exact RELAT_1.th59 _
          · intro hq
            obtain ⟨u, v, rfl⟩ := hfun.1 q hq
            exact (RELAT_1.def11 f A u v).mpr ⟨hdom ▸ RELAT_1.pair_mem_dom hq, hq⟩
        rwa [hreq] at hres
      · intro hpD
        have hpF := hDsub p hpD
        obtain ⟨f, hfun, hfeq, hdom, _⟩ := (FUNCT_2.def2 A E p).mp hpF
        have hreq : RELAT_1.restrict f A = f := by
          apply TARSKI.th1; intro q; constructor
          · exact RELAT_1.th59 _
          · intro hq
            obtain ⟨u, v, rfl⟩ := hfun.1 q hq
            exact (RELAT_1.def11 f A u v).mpr ⟨hdom ▸ RELAT_1.pair_mem_dom hq, hq⟩
        exact ⟨hpF, by rw [hfeq, hreq, ← hfeq]; exact hpD⟩
    rw [h0]; exact hD
  · intro n C hnB hCB ih
    by_cases hnAC : n ∈ A ∪ C
    · have heq : A ∪ (C ∪ TARSKI.singleton n) = A ∪ C := TARSKI.th1 fun z => by
        rw [XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def3, TARSKI.def1]
        constructor
        · rintro (hA | hC | rfl); exact Or.inl hA; exact Or.inr hC; exact (XBOOLE_0.def3 _ _ _).mp hnAC
        · rintro (hA | hC); exact Or.inl hA; exact Or.inr (Or.inl hC)
      rw [heq]; exact ih
    · let Prev := AXIOMS.sep (FUNCT_2.Funcs (A ∪ C) E) (fun p => RELAT_1.restrict p A ∈ D)
      have hnext : opA5 (opA4 (TARSKI.singleton n) E) Prev ∈ X := th12 hne hX (hB_om n hnB) hEX ih
      have heq : AXIOMS.sep (FUNCT_2.Funcs (A ∪ (C ∪ TARSKI.singleton n)) E)
          (fun p => RELAT_1.restrict p A ∈ D) = opA5 (opA4 (TARSKI.singleton n) E) Prev := by
        have hdom_eq : A ∪ (C ∪ TARSKI.singleton n) = (A ∪ C) ∪ TARSKI.singleton n := by
          apply TARSKI.th1; intro z
          simp only [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr), fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) (fun h3 => Or.inr (Or.inr h3))⟩
        rw [hdom_eq]
        apply TARSKI.th1; intro p
        rw [AXIOMS.sep_iff, mem_extSet]; constructor
        · rintro ⟨hpF, hresD⟩
          obtain ⟨f, hfun, hfeq, hdom, hrng⟩ := (FUNCT_2.def2 _ _ p).mp hpF
          rw [hfeq] at hresD ⊢
          have hnd : n ∈ RELAT_1.dom f := hdom.symm ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 n n).mpr rfl))
          let x := FUNCT_1.apply f n
          have hxE : x ∈ E := hrng x (FUNCT_1.th3 hfun.2 hnd)
          let y := RELAT_1.restrict f (A ∪ C)
          have hyfun : FUNCT_1.isFunction y :=
            ⟨RELAT_1.restrict_isRelation _ _, fun u v1 v2 h1 h2 => hfun.2 u v1 v2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩
          have hydom : RELAT_1.dom y = A ∪ C := TARSKI.th1 fun u => by
            rw [RELAT_1.th57, hdom]; exact ⟨And.left, fun hu => ⟨hu, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hu)⟩⟩
          have hyrng : RELAT_1.rng y ⊆ E := fun v hv => by
            obtain ⟨u, hu⟩ := (RELAT_1.rng_iff _ v).mp hv
            exact hrng v (RELAT_1.pair_mem_rng (RELAT_1.th59 _ hu))
          have hyA : RELAT_1.restrict y A = RELAT_1.restrict f A := by
            apply TARSKI.th1; intro q; constructor
            · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation y A q hq
              have ⟨huA, hqy⟩ := (RELAT_1.def11 y A u v).mp hq
              exact (RELAT_1.def11 f A u v).mpr ⟨huA, RELAT_1.th59 _ hqy⟩
            · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation f A q hq
              have ⟨huA, hqf⟩ := (RELAT_1.def11 f A u v).mp hq
              exact (RELAT_1.def11 y A u v).mpr ⟨huA, (RELAT_1.def11 f (A ∪ C) u v).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl huA), hqf⟩⟩
          have hyPrev : y ∈ Prev := (AXIOMS.sep_iff _ _ _).mpr
            ⟨(FUNCT_2.def2 _ _ y).mpr ⟨y, hyfun, rfl, hydom, hyrng⟩, hyA.symm ▸ hresD⟩
          refine ⟨x, y, hxE, hyPrev, TARSKI.th1 fun q => ?_⟩
          rw [XBOOLE_0.def3, TARSKI.def1]; constructor
          · intro hq
            obtain ⟨u, v, rfl⟩ := hfun.1 q hq
            rcases (XBOOLE_0.def3 _ _ _).mp (hdom ▸ RELAT_1.pair_mem_dom hq) with huAC | hun
            · exact Or.inr ((RELAT_1.def11 f (A ∪ C) u v).mpr ⟨huAC, hq⟩)
            · rw [(TARSKI.def1 n u).mp hun] at hq ⊢
              exact Or.inl (congrArg (TARSKI.pair n) (hfun.2 n v x hq ((FUNCT_1.def2 (f := f) (x := n)).1 hnd)))
          · rintro (rfl | hq)
            · exact (FUNCT_1.def2 (f := f) (x := n)).1 hnd
            · exact RELAT_1.th59 _ hq
        · rintro ⟨x, y, hxE, hyPrev, rfl⟩
          have ⟨hyF, hyD⟩ := (AXIOMS.sep_iff _ _ _).mp hyPrev
          obtain ⟨g, hgfun, heq_g, hgdom, hgrng⟩ := (FUNCT_2.def2 _ _ y).mp hyF
          rw [heq_g] at hyD ⊢
          let f := TARSKI.singleton (TARSKI.pair n x) ∪ g
          have hffun : FUNCT_1.isFunction f := by
            refine ⟨fun q hq => ((XBOOLE_0.def3 _ _ _).mp hq).elim (fun h => ⟨n, x, (TARSKI.def1 _ _).mp h⟩) (hgfun.1 q),
              fun u v1 v2 h1 h2 => ?_⟩
            rcases (XBOOLE_0.def3 _ _ _).mp h1 with h1a | h1b <;>
            rcases (XBOOLE_0.def3 _ _ _).mp h2 with h2a | h2b
            · exact (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1a)).2.trans (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h2a)).2.symm
            · exact False.elim (hnAC ((TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1a)).1 ▸ hgdom ▸ RELAT_1.pair_mem_dom h2b))
            · exact False.elim (hnAC ((TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h2a)).1 ▸ hgdom ▸ RELAT_1.pair_mem_dom h1b))
            · exact hgfun.2 u v1 v2 h1b h2b
          have hfdom : RELAT_1.dom f = (A ∪ C) ∪ TARSKI.singleton n := TARSKI.th1 fun u => by
            rw [RELAT_1.dom_iff, XBOOLE_0.def3, TARSKI.def1]; constructor
            · rintro ⟨v, hv⟩
              rcases (XBOOLE_0.def3 _ _ _).mp hv with h1 | h2
              · exact Or.inr (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1)).1
              · exact Or.inl (hgdom ▸ RELAT_1.pair_mem_dom h2)
            · rintro (hu | rfl)
              · obtain ⟨v, hv⟩ := (RELAT_1.dom_iff g u).mp (hgdom.symm ▸ hu)
                exact ⟨v, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hv)⟩
              · exact ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))⟩
          have hfrng : RELAT_1.rng f ⊆ E := fun v hv => by
            obtain ⟨u, hu⟩ := (RELAT_1.rng_iff f v).mp hv
            exact ((XBOOLE_0.def3 _ _ _).mp hu).elim
              (fun h => (TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h)).2 ▸ hxE)
              (fun h => hgrng v (RELAT_1.pair_mem_rng h))
          have hfA : RELAT_1.restrict f A = RELAT_1.restrict g A := by
            apply TARSKI.th1; intro q; constructor
            · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation f A q hq
              have ⟨huA, hqf⟩ := (RELAT_1.def11 f A u v).mp hq
              rcases (XBOOLE_0.def3 _ _ _).mp hqf with h1 | h2
              · exact False.elim (hnAC ((TARSKI.pair_inj.mp ((TARSKI.def1 _ _).mp h1)).1 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inl huA)))
              · exact (RELAT_1.def11 g A u v).mpr ⟨huA, h2⟩
            · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation g A q hq
              have ⟨huA, hqg⟩ := (RELAT_1.def11 g A u v).mp hq
              exact (RELAT_1.def11 f A u v).mpr ⟨huA, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hqg)⟩
          exact ⟨(FUNCT_2.def2 _ _ f).mpr ⟨f, hffun, rfl, hfdom, hfrng⟩, hfA.symm ▸ hyD⟩
      rw [heq]; exact hnext

/-- `ZF_FUND1:20` (`Th20`) — `Diagram(H, E) ∈ X ∧ Diagram(H', E) ∈ X → Diagram(H '&' H', E) ∈ X`. -/
theorem th20 {X E H H' : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hE : E ≠ ∅) (hEX : E ∈ X)
    (hH : ZF_LANG.isZFFormula H) (hH' : ZF_LANG.isZFFormula H')
    (hDH : Diagram H E ∈ X) (hDH' : Diagram H' E ∈ X) :
    Diagram (ZF_LANG.conjForm H H') E ∈ X := by
  let A := code (ZF_MODEL.Free H)
  let B := code (ZF_MODEL.Free H')
  have hcode : code (ZF_MODEL.Free (ZF_LANG.conjForm H H')) = A ∪ B := by
    rw [ZF_LANG1.th61 hH hH']; exact (th34 (ZF_MODEL.Free_subset_VAR hH) (ZF_MODEL.Free_subset_VAR hH')).1
  have hE1 : AXIOMS.sep (FUNCT_2.Funcs (A ∪ B) E) (fun p => RELAT_1.restrict p A ∈ Diagram H E) ∈ X :=
    extend_diagram_mem hne hX hEX (code_subset_omega _) (code_isFinite (ZF_LANG1.Free_isFinite hH'))
      (code_subset_omega _) hDH (fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1)
  have hE2 : AXIOMS.sep (FUNCT_2.Funcs (B ∪ A) E) (fun p => RELAT_1.restrict p B ∈ Diagram H' E) ∈ X :=
    extend_diagram_mem hne hX hEX (code_subset_omega _) (code_isFinite (ZF_LANG1.Free_isFinite hH))
      (code_subset_omega _) hDH' (fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1)
  have hcomm : B ∪ A = A ∪ B := TARSKI.th1 fun z => by rw [XBOOLE_0.def3, XBOOLE_0.def3]; exact Or.comm
  rw [hcomm] at hE2
  have heq : Diagram (ZF_LANG.conjForm H H') E =
      AXIOMS.sep (FUNCT_2.Funcs (A ∪ B) E) (fun p => RELAT_1.restrict p A ∈ Diagram H E) ∩
      AXIOMS.sep (FUNCT_2.Funcs (A ∪ B) E) (fun p => RELAT_1.restrict p B ∈ Diagram H' E) := by
    apply TARSKI.th1; intro p
    rw [def5 hE, XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff, hcode]; constructor
    · rintro ⟨f, hf, rfl, hSt⟩
      have ⟨hSt1, hSt2⟩ := (ZF_MODEL.th5 hH hH').mpr hSt
      have hpF : RELAT_1.restrict (RELAT_1.comp decode f) (A ∪ B) ∈ FUNCT_2.Funcs (A ∪ B) E := (th31 hE (XBOOLE_1.th8 (code_subset_omega (ZF_MODEL.Free H)) (code_subset_omega (ZF_MODEL.Free H'))) hf).2.2.1
      have hrA : RELAT_1.restrict (RELAT_1.restrict (RELAT_1.comp decode f) (A ∪ B)) A =
          RELAT_1.restrict (RELAT_1.comp decode f) A := by
        apply TARSKI.th1; intro q; constructor
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ A u v).mp hq
          exact (RELAT_1.def11 _ A u v).mpr ⟨hu, RELAT_1.th59 _ hq1⟩
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ A u v).mp hq
          exact (RELAT_1.def11 _ A u v).mpr ⟨hu, (RELAT_1.def11 _ (A ∪ B) u v).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl hu), hq1⟩⟩
      have hrB : RELAT_1.restrict (RELAT_1.restrict (RELAT_1.comp decode f) (A ∪ B)) B =
          RELAT_1.restrict (RELAT_1.comp decode f) B := by
        apply TARSKI.th1; intro q; constructor
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ B u v).mp hq
          exact (RELAT_1.def11 _ B u v).mpr ⟨hu, RELAT_1.th59 _ hq1⟩
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ B u v).mp hq
          exact (RELAT_1.def11 _ B u v).mpr ⟨hu, (RELAT_1.def11 _ (A ∪ B) u v).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr hu), hq1⟩⟩
      exact ⟨⟨hpF, hrA.symm ▸ (def5 hE).mpr ⟨f, hf, rfl, hSt1⟩⟩,
        ⟨hpF, hrB.symm ▸ (def5 hE).mpr ⟨f, hf, rfl, hSt2⟩⟩⟩
    · rintro ⟨⟨hpF, hA_mem⟩, ⟨_, hB_mem⟩⟩
      obtain ⟨f, hf, rfl⟩ := th37 hE (XBOOLE_1.th8 (code_subset_omega _) (code_subset_omega _)) hpF
      obtain ⟨g1, hg1, hge1, hg1St⟩ := (def5 hE).mp hA_mem
      obtain ⟨g2, hg2, hge2, hg2St⟩ := (def5 hE).mp hB_mem
      have hrA : RELAT_1.restrict (RELAT_1.restrict (RELAT_1.comp decode f) (A ∪ B)) A =
          RELAT_1.restrict (RELAT_1.comp decode f) A := by
        apply TARSKI.th1; intro q; constructor
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ A u v).mp hq
          exact (RELAT_1.def11 _ A u v).mpr ⟨hu, RELAT_1.th59 _ hq1⟩
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ A u v).mp hq
          exact (RELAT_1.def11 _ A u v).mpr ⟨hu, (RELAT_1.def11 _ (A ∪ B) u v).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inl hu), hq1⟩⟩
      have hrB : RELAT_1.restrict (RELAT_1.restrict (RELAT_1.comp decode f) (A ∪ B)) B =
          RELAT_1.restrict (RELAT_1.comp decode f) B := by
        apply TARSKI.th1; intro q; constructor
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ B u v).mp hq
          exact (RELAT_1.def11 _ B u v).mpr ⟨hu, RELAT_1.th59 _ hq1⟩
        · intro hq; obtain ⟨u, v, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
          have ⟨hu, hq1⟩ := (RELAT_1.def11 _ B u v).mp hq
          exact (RELAT_1.def11 _ B u v).mpr ⟨hu, (RELAT_1.def11 _ (A ∪ B) u v).mpr ⟨(XBOOLE_0.def3 _ _ _).mpr (Or.inr hu), hq1⟩⟩
      have hfSt1 : f ∈ ZF_MODEL.St H E := th36 hE hH hg1 hf (hge1.symm.trans hrA) hg1St
      have hfSt2 : f ∈ ZF_MODEL.St H' E := th36 hE hH' hg2 hf (hge2.symm.trans hrB) hg2St
      exact ⟨f, hf, rfl, (ZF_MODEL.th5 hH hH').mp ⟨hfSt1, hfSt2⟩⟩
  rw [heq]; exact th5 hX hE1 hE2

/-- `ZF_FUND1:21` (`Th21`) — `Diagram(H, E) ∈ X → Diagram(All(v1, H), E) ∈ X`. -/
theorem th21 {X E H v1 : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hE : E ≠ ∅) (hEX : E ∈ X) (hH : ZF_LANG.isZFFormula H) (hv1 : ZF_LANG.isVariable v1)
    (hDH : Diagram H E ∈ X) :
    Diagram (ZF_LANG.allForm v1 H) E ∈ X := by
  have hFreeSub := ZF_MODEL.Free_subset_VAR hH
  have hcode : code (ZF_MODEL.Free (ZF_LANG.allForm v1 H)) = code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1) := by
    rw [ZF_LANG1.th62 hv1 hH]
    change code (ZF_MODEL.Free H \ TARSKI.singleton v1) = _
    rw [(th34 hFreeSub (fun z hz => (TARSKI.def1 v1 z).mp hz ▸ hv1)).2, (th26 hv1 hv1).1]
  by_cases hv_in : v1 ∈ ZF_MODEL.Free H
  · have hn_in : varCode v1 ∈ code (ZF_MODEL.Free H) := (th33 hFreeSub).mpr ⟨v1, hv_in, rfl⟩
    have hDnot : Diagram (ZF_LANG.negForm H) E ∈ X := th19 hne hX hE hEX hH hDH
    have hDnot_sub : Diagram (ZF_LANG.negForm H) E ⊆ FUNCT_2.Funcs (code (ZF_MODEL.Free H)) E := by
      rw [← ZF_LANG1.th60 hH]; exact fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
    let Proj := AXIOMS.sep (FUNCT_2.Funcs (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) E)
      (fun x => ∃ u, TARSKI.singleton (TARSKI.pair (varCode v1) u) ∪ x ∈ Diagram (ZF_LANG.negForm H) E)
    have hProj : Proj ∈ X :=
      th11 hne hX (code_isFinite (ZF_LANG1.Free_isFinite hH)) (code_subset_omega _) hn_in hEX hDnot hDnot_sub
    have hAllF : FUNCT_2.Funcs (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) E ∈ X :=
      th9 hne hX (FINSET_1.th4 (code_isFinite (ZF_LANG1.Free_isFinite hH)))
        (fun z hz => code_subset_omega _ z ((XBOOLE_0.def5 _ _ _).mp hz).1) hEX
    have heq : Diagram (ZF_LANG.allForm v1 H) E =
        FUNCT_2.Funcs (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) E \ Proj := by
      apply TARSKI.th1; intro p
      rw [def5 hE, XBOOLE_0.def5, AXIOMS.sep_iff, hcode]; constructor
      · rintro ⟨f, hf, rfl, hSt⟩
        have hpF : RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) ∈ FUNCT_2.Funcs (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) E := (th31 hE (fun z hz => code_subset_omega (ZF_MODEL.Free H) z ((XBOOLE_0.def5 _ _ _).mp hz).1) hf).2.2.1
        refine ⟨hpF, fun ⟨_, u, huD⟩ => ?_⟩
        obtain ⟨g, hg, hgeq, hgSt⟩ := (def5 hE).mp huD
        rw [ZF_LANG1.th60 hH] at hgeq
        let g' := FUNCT_4.override f (FUNCOP_1.dotArrow v1 (FUNCT_1.apply g v1))
        have hgv1E : FUNCT_1.apply g v1 ∈ E := FUNCT_2.th5 hg hE hv1
        have hdot_dom : RELAT_1.dom (FUNCOP_1.dotArrow v1 (FUNCT_1.apply g v1)) = TARSKI.singleton v1 := by
          rw [FUNCOP_1.dotArrow_eq, FUNCOP_1.mapsTo_dom]
        have hg'fun : FUNCT_1.isFunction g' := FUNCT_4.override_isFunction f _
        have hg'dom : RELAT_1.dom g' = ZF_LANG.VAR := by
          rw [FUNCT_4.override_dom, hf.2.1 hE, hdot_dom]
          exact TARSKI.th1 fun z => by rw [XBOOLE_0.def3, TARSKI.def1]; exact ⟨fun h => h.elim id (· ▸ hv1), Or.inl⟩
        have hg'rng : RELAT_1.rng g' ⊆ E := fun z hz => by
          obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg'fun.2).mp hz
          by_cases hyv : y = v1
          · rw [hyv, FUNCT_4.th13 (hdot_dom.symm ▸ (TARSKI.def1 v1 v1).mpr rfl),
              FUNCOP_1.dotArrow_eq, FUNCOP_1.th7 ((TARSKI.def1 v1 v1).mpr rfl)]
            exact hgv1E
          · rw [FUNCT_4.th11 (by rw [hdot_dom, TARSKI.def1]; exact hyv)]
            exact FUNCT_2.th5 hf hE (hg'dom ▸ hy)
        have hg'of : FUNCT_2.isFunctionOf g' ZF_LANG.VAR E := by
          refine ⟨⟨hg'fun, fun q hq => ?_⟩, ⟨fun _ => hg'dom, fun h0 => False.elim (hE h0)⟩⟩
          obtain ⟨y, z, rfl⟩ := hg'fun.1 q hq
          exact (ZFMISC_1.def2 _ _ _).mpr ⟨y, z, hg'dom ▸ RELAT_1.pair_mem_dom hq, hg'rng _ (RELAT_1.pair_mem_rng hq), rfl⟩
        have hg'_agree_f : ∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g' y ≠ FUNCT_1.apply f y → v1 = y := by
          intro y _ hne_gf
          exact Classical.byContradiction fun h => hne_gf (FUNCT_4.th11 (by rw [hdot_dom, TARSKI.def1]; exact fun h0 => h h0.symm))
        have hg'_St : g' ∈ ZF_MODEL.St H E := (((ZF_MODEL.th6 hE hv1 hH hf).mpr hSt).2 g' hg'of hg'_agree_f)
        have hg_agree_g' : ∀ y, ZF_LANG.isVariable y → y ∈ ZF_MODEL.Free H → FUNCT_1.apply g' y = FUNCT_1.apply g y := by
          intro y hy hyf
          by_cases hyv : y = v1
          · rw [hyv, FUNCT_4.th13 (hdot_dom.symm ▸ (TARSKI.def1 v1 v1).mpr rfl),
              FUNCOP_1.dotArrow_eq, FUNCOP_1.th7 ((TARSKI.def1 v1 v1).mpr rfl)]
          · rw [FUNCT_4.th11 (by rw [hdot_dom, TARSKI.def1]; exact hyv)]
            have hcy : varCode y ∈ code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1) :=
              (XBOOLE_0.def5 _ _ _).mpr ⟨(th33 hFreeSub).mpr ⟨y, hyf, rfl⟩, fun h => hyv (by rw [← def3 hy, ← def3 hv1, (TARSKI.def1 _ _).mp h])⟩
            have hcf := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
            have hg_app : FUNCT_1.apply g y = FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp decode g) (code (ZF_MODEL.Free H))) (varCode y) :=
              (th35 hE hH hg hyf).symm
            have hf_app : FUNCT_1.apply f y = FUNCT_1.apply (RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1))) (varCode y) := by
              rw [FUNCT_1.th49 hcf.2 hcy]; exact (th32 hE hf hy).2.2.symm
            rw [hg_app, hf_app]
            have hrf : RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) ∈ FUNCT_2.Funcs (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) E :=
              (th31 hE (fun z hz => code_subset_omega (ZF_MODEL.Free H) z ((XBOOLE_0.def5 _ _ _).mp hz).1) hf).2.2.1
            obtain ⟨pf, _, hpf_eq, hpfdom, _⟩ := (FUNCT_2.def2 _ _ _).mp hrf
            have hrg : RELAT_1.restrict (RELAT_1.comp decode g) (code (ZF_MODEL.Free H)) ∈ FUNCT_2.Funcs (code (ZF_MODEL.Free H)) E :=
              (th31 hE (code_subset_omega (ZF_MODEL.Free H)) hg).2.2.1
            obtain ⟨pg, hpgfun, hpg_eq, _, _⟩ := (FUNCT_2.def2 _ _ _).mp hrg
            have hpair_f : TARSKI.pair (varCode y) (FUNCT_1.apply pf (varCode y)) ∈ pf :=
              (FUNCT_1.def2 (f := pf) (x := varCode y)).1 (hpfdom.symm ▸ hcy)
            have hpair_g : TARSKI.pair (varCode y) (FUNCT_1.apply pf (varCode y)) ∈ pg := by
              rw [← hpg_eq, ← hgeq]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (hpf_eq.symm ▸ hpair_f))
            rw [hpg_eq, hpf_eq]
            exact (hpgfun.2 _ _ _ ((FUNCT_1.def2 (f := pg) (x := varCode y)).1 (RELAT_1.pair_mem_dom hpair_g)) hpair_g).symm
        exact ((ZF_MODEL.th4 hE hH hg).mpr hgSt) (ZF_LANG1.th75 hE hH hg'of hg (fun y hy hyF => (hg_agree_g' y hy hyF).symm) hg'_St)
      · rintro ⟨hpF, hnotP⟩
        obtain ⟨f, hf, rfl⟩ := th37 hE (fun z hz => code_subset_omega _ z ((XBOOLE_0.def5 _ _ _).mp hz).1) hpF
        have hall : ∀ g, FUNCT_2.isFunctionOf g ZF_LANG.VAR E →
            (∀ y, ZF_LANG.isVariable y → FUNCT_1.apply g y ≠ FUNCT_1.apply f y → v1 = y) →
            g ∈ ZF_MODEL.St H E := by
          intro g hg hagree
          apply Classical.byContradiction; intro hgNot
          apply hnotP; refine ⟨hpF, FUNCT_1.apply g v1, ?_⟩
          have hmem_not : g ∈ ZF_MODEL.St (ZF_LANG.negForm H) E := (ZF_MODEL.th4 hE hH hg).mp hgNot
          have hgeq : TARSKI.singleton (TARSKI.pair (varCode v1) (FUNCT_1.apply g v1)) ∪
              RELAT_1.restrict (RELAT_1.comp decode f) (code (ZF_MODEL.Free H) \ TARSKI.singleton (varCode v1)) =
              RELAT_1.restrict (RELAT_1.comp decode g) (code (ZF_MODEL.Free H)) := by
            have hcf := FUNCT_1.comp_isFunction decode_isFunction hf.1.1
            have hcg := FUNCT_1.comp_isFunction decode_isFunction hg.1.1
            apply TARSKI.th1; intro q; constructor
            · intro hq
              rcases (XBOOLE_0.def3 _ _ _).mp hq with h1 | h2
              · rw [(TARSKI.def1 _ _).mp h1]
                have hd : varCode v1 ∈ RELAT_1.dom (RELAT_1.comp decode g) :=
                  (th31 hE (code_subset_omega (ZF_MODEL.Free H)) hg).2.2.2.symm ▸ varCode_mem_omega hv1
                have hp := (FUNCT_1.def2 (f := RELAT_1.comp decode g) (x := varCode v1)).1 hd
                rw [(th32 hE hg hv1).2.2] at hp
                exact (RELAT_1.def11 _ _ _ _).mpr ⟨hn_in, hp⟩
              · obtain ⟨m, w, rfl⟩ := RELAT_1.restrict_isRelation _ _ q h2
                have ⟨hm, hqcf⟩ := (RELAT_1.def11 _ _ m w).mp h2
                have ⟨hmC, hmn1⟩ := (XBOOLE_0.def5 _ _ _).mp hm
                obtain ⟨y, hyF, rfl⟩ := (th33 hFreeSub).mp hmC
                have hy := hFreeSub y hyF
                have hyv1 : v1 ≠ y := fun h => hmn1 ((TARSKI.def1 _ _).mpr (congrArg varCode h.symm))
                have hgf : FUNCT_1.apply g y = FUNCT_1.apply f y :=
                  Classical.byContradiction fun hne => hyv1 (hagree y hy hne)
                have hw : w = FUNCT_1.apply f y := by
                  have h1 := hcf.2 (varCode y) w _ hqcf ((FUNCT_1.def2 (f := RELAT_1.comp decode f) (x := varCode y)).1 (RELAT_1.pair_mem_dom hqcf))
                  exact h1.trans (th32 hE hf hy).2.2
                have hdg : varCode y ∈ RELAT_1.dom (RELAT_1.comp decode g) :=
                  (th31 hE (code_subset_omega (ZF_MODEL.Free H)) hg).2.2.2.symm ▸ varCode_mem_omega hy
                have hpg := (FUNCT_1.def2 (f := RELAT_1.comp decode g) (x := varCode y)).1 hdg
                rw [(th32 hE hg hy).2.2, hgf, ← hw] at hpg
                exact (RELAT_1.def11 _ _ _ _).mpr ⟨hmC, hpg⟩
            · intro hq
              obtain ⟨m, w, rfl⟩ := RELAT_1.restrict_isRelation _ _ q hq
              have ⟨hmC, hqcg⟩ := (RELAT_1.def11 _ _ m w).mp hq
              obtain ⟨y, hyF, rfl⟩ := (th33 hFreeSub).mp hmC
              have hy := hFreeSub y hyF
              have hw : w = FUNCT_1.apply g y := by
                have h1 := hcg.2 (varCode y) w _ hqcg ((FUNCT_1.def2 (f := RELAT_1.comp decode g) (x := varCode y)).1 (RELAT_1.pair_mem_dom hqcg))
                exact h1.trans (th32 hE hg hy).2.2
              by_cases hyv : y = v1
              · subst hyv; rw [hw]; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))
              · have hgf : FUNCT_1.apply g y = FUNCT_1.apply f y :=
                  Classical.byContradiction fun hne => hyv (hagree y hy hne).symm
                have hdf : varCode y ∈ RELAT_1.dom (RELAT_1.comp decode f) :=
                  (th31 hE (code_subset_omega (ZF_MODEL.Free H)) hf).2.2.2.symm ▸ varCode_mem_omega hy
                have hpf := (FUNCT_1.def2 (f := RELAT_1.comp decode f) (x := varCode y)).1 hdf
                rw [(th32 hE hf hy).2.2, ← hgf, ← hw] at hpf
                have hmn1 : varCode y ∉ TARSKI.singleton (varCode v1) := fun h =>
                  hyv (by rw [← def3 hy, ← def3 hv1, (TARSKI.def1 _ _).mp h])
                exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((RELAT_1.def11 _ _ _ _).mpr ⟨(XBOOLE_0.def5 _ _ _).mpr ⟨hmC, hmn1⟩, hpf⟩))
          rw [hgeq]
          exact (def5 hE).mpr ⟨g, hg, by rw [ZF_LANG1.th60 hH], hmem_not⟩
        exact ⟨f, hf, rfl, (ZF_MODEL.th6 hE hv1 hH hf).mp ⟨hall f hf (fun _ _ h => False.elim (h rfl)), hall⟩⟩
    rw [heq]; exact (th4 hX hAllF hProj).2.1
  · -- v1 ∉ Free H: Diagram (All(v1, H), E) = Diagram (H, E)
    have hFr : ZF_MODEL.Free (ZF_LANG.allForm v1 H) = ZF_MODEL.Free H := by
      rw [ZF_LANG1.th62 hv1 hH]
      apply TARSKI.th1; intro z
      change z ∈ ZF_MODEL.Free H \ TARSKI.singleton v1 ↔ z ∈ ZF_MODEL.Free H
      rw [XBOOLE_0.def5, TARSKI.def1]
      exact ⟨And.left, fun hz => ⟨hz, fun h => hv_in (h ▸ hz)⟩⟩
    have hDiag : Diagram (ZF_LANG.allForm v1 H) E = Diagram H E := by
      apply TARSKI.th1; intro p; rw [def5 hE, def5 hE, hFr]; constructor
      · rintro ⟨f, hf, rfl, hSt⟩; exact ⟨f, hf, rfl, ((ZF_MODEL.th6 hE hv1 hH hf).mpr hSt).1⟩
      · rintro ⟨f, hf, rfl, hSt⟩
        refine ⟨f, hf, rfl, (ZF_MODEL.th6 hE hv1 hH hf).mp ⟨hSt, fun g hg hagree => ?_⟩⟩
        exact ZF_LANG1.th75 hE hH hf hg (fun y hy hyF =>
          Classical.byContradiction fun hne => hv_in (hagree y hy hne ▸ hyF)) hSt
    rw [hDiag]; exact hDH

/-- `ZF_FUND1:22` (`Th22`) — Main theorem: `X is closed_wrt_A1-A7 ∧ E ∈ X → Diagram(H, E) ∈ X` for all ZF-formulas `H`. -/
theorem th22 {X E H : TarskiSet.{u}} (hne : X ≠ ∅) (hX : closedWrtA1A7 X)
    (hE : E ≠ ∅) (hEX : E ∈ X) (hH : ZF_LANG.isZFFormula H) :
    Diagram H E ∈ X :=
  ZF_LANG1.sch_ZFInduction (fun F => Diagram F E ∈ X)
    (fun _ _ hv1 hv2 => th18 hne hX hE hEX hv1 hv2)
    (fun _ hF ih => th19 hne hX hE hEX hF ih)
    (fun _ _ hF1 hF2 ih1 ih2 => th20 hne hX hE hEX hF1 hF2 ih1 ih2)
    (fun _ _ hF hv1 ih => th21 hne hX hE hEX hF hv1 ih)
    H hH

end ZF_FUND1
