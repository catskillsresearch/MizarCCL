module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCT_4
public import MizarCCL.CARD_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_1
public import MizarCCL.RFUNCT_3
public import MizarCCL.NAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.HEINE
public import MizarCCL.BORSUK_1
public import MizarCCL.TOPMETR
public import MizarCCL.TOPMETR2
public import MizarCCL.RLVECT_1
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3

/-!
# TOPREAL2 — The Topological Space E^2_T. Simple Closed Curves

Faithful Lean 4 translation of Mizar MML article `TOPREAL2`
(Agata Darmochwal and Yatsuka Nakamura, 1991).

Covers:
- `Th1`: splitting `R^2-unit_square` into two arcs between any two distinct points;
- `Th2`: compactness of `R^2-unit_square`;
- `Th3`: homeomorphisms preserve `is_an_arc_of`;
- `Def1`: `being_simple_closed_curve` and mode `Simple_closed_curve`;
- cluster registrations (`R^2-unit_square` is a simple closed curve, existence,
  non-empty and compact);
- `Th4`–`Th6`: characterizations of simple closed curves via two-arc decompositions.
-/

@[expose] public section

namespace TOPREAL2

attribute [local instance] Classical.propDecidable

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Basic Real Arithmetic and `TOP-REAL 2` Helpers -/

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) := RFUNCT_3.zero_isReal
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := RFUNCT_3.one_isReal
private theorem nat_isReal {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) : XREAL_0.isReal k :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp hk)

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply TARSKI.extensionality; intro x
  simp only [FUNCT_3.one, CARD_1.num1, CARD_1.num0, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
  exact ⟨fun h => Or.inr h, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]; exact ORDINAL1.succ_isNatural EUCLID.zero_isNatural

private theorem three_isNat : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural EUCLID.two_isNatural

private theorem two_isReal : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
  nat_isReal EUCLID.two_isNatural
private theorem three_isReal : XREAL_0.isReal (CARD_1.num3 : TarskiSet.{u}) :=
  nat_isReal three_isNat
private noncomputable def num4 : TarskiSet.{u} := CARD_1.num3 +ᶜ FUNCT_3.one
private theorem four_isReal : XREAL_0.isReal (num4 : TarskiSet.{u}) :=
  XREAL_0.add_isReal three_isReal one_isReal

private theorem realC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XCMPLX_0.real_isComplex ha
private theorem realE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  XXREAL_0.real_isExtReal ha

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) := realC zero_isReal
private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) := realC one_isReal
private theorem two_isComplex : XCMPLX_0.isComplex (CARD_1.num2 : TarskiSet.{u}) := realC two_isReal
private theorem three_isComplex : XCMPLX_0.isComplex (CARD_1.num3 : TarskiSet.{u}) := realC three_isReal
private theorem four_isComplex : XCMPLX_0.isComplex (num4 : TarskiSet.{u}) := realC four_isReal

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  rw [← NAT_1.th38 one_isNat, one_eq_num1]; rfl

private theorem two_add_one : (CARD_1.num2 : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num3 := by
  rw [← NAT_1.th38 EUCLID.two_isNatural]; rfl

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  rw [XCMPLX_0.add_real ha zero_isReal]; exact ARYTM_0.th11 ha zero_isReal rfl

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex (realC ha), add_zero_c ha]

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a -ᶜ (∅ : TarskiSet.{u}) = a := by
  have h := XCMPLX_1.th27 (realC ha) zero_isComplex
  rw [add_zero_c (XREAL_0.sub_isReal ha zero_isReal)] at h; exact h.symm

private theorem sub_self_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a -ᶜ a = (∅ : TarskiSet.{u}) := XCMPLX_1.th14 (realC ha)

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  rw [h] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨XREAL_0.lm8, fun h => one_ne_zero h.symm⟩

private theorem one_lt_two : (FUNCT_3.one : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
  rw [← one_add_one]
  exact XREAL_1.th29 one_isReal one_isReal zero_lt_one

private theorem two_lt_three : (CARD_1.num2 : TarskiSet.{u}) <ᵉ CARD_1.num3 := by
  rw [← two_add_one]
  exact XREAL_1.th29 one_isReal two_isReal zero_lt_one

private theorem three_lt_four : (CARD_1.num3 : TarskiSet.{u}) <ᵉ num4 :=
  XREAL_1.th29 one_isReal three_isReal zero_lt_one

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (realE ha) (realE hb) (realE hc) hab hbc

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab hbc.1,
   fun hac => hbc.2 (XXREAL_0.th1 (realE hb) (realE hc) hbc.1 (hac ▸ hab))⟩

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b ≤ᵉ c) : a <ᵉ c :=
  ⟨le_trans_r ha hb hc hab.1 hbc,
   fun hac => hab.2 (XXREAL_0.th1 (realE ha) (realE hb) hab.1 (hac ▸ hbc))⟩

private theorem lt_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  lt_of_le_of_lt_r ha hb hc hab.1 hbc

private theorem le_total_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (realE ha) (realE hb)

private theorem not_le_iff_lt_r {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) : ¬ (a ≤ᵉ b) ↔ b <ᵉ a := by
  constructor
  · intro h
    rcases le_total_r ha hb with hab | hba
    · exact absurd hab h
    · exact ⟨hba, fun heq => h (heq.symm ▸ XXREAL_0.le_refl (realE ha))⟩
  · intro hlt hle
    exact hlt.2 (XXREAL_0.th1 (realE hb) (realE ha) hlt.1 hle)

private theorem sub_le_sub_left_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) : c -ᶜ b ≤ᵉ c -ᶜ a :=
  (XREAL_1.th10 ha hb hc).mp hab

private theorem sub_le_sub_right_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) : a -ᶜ c ≤ᵉ b -ᶜ c :=
  (XREAL_1.th9 ha hb hc).mp hab

private theorem ne_empty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)

private theorem mem_elem {X : TarskiSet.{u}} {x : TarskiSet.{u}} (hx : x ∈ X) :
    SUBSET_1.isElement x X :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp; rw [(EUCLID.th52 x y).2]; exact hy

private theorem LSeg2_symm {p q : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) (hq : q ∈ TOPREAL1.TOP_REAL_2.{u}.carrier) :
    TOPREAL1.LSeg2 p q = TOPREAL1.LSeg2 q p := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
  have hsub : ∀ a b, a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier → b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier →
      TOPREAL1.LSeg2 a b ⊆ TOPREAL1.LSeg2 b a := by
    intro a b ha hb x hx
    obtain ⟨r, hr, hr0, hr1, rfl⟩ := (RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty EUCLID.two_isNatural) ha hb).mp hx
    have h1r := XREAL_0.sub_isReal one_isReal hr
    have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hr one_isReal hr1
    have h1r1 : FUNCT_3.one -ᶜ r ≤ᵉ FUNCT_3.one := XREAL_1.th43 hr one_isReal hr0
    have h11r : FUNCT_3.one -ᶜ (FUNCT_3.one -ᶜ r) = r := XCMPLX_1.th18 one_isComplex (realC hr)
    refine (RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty EUCLID.two_isNatural) hb ha).mpr ⟨FUNCT_3.one -ᶜ r, h1r, h1r0, h1r1, ?_⟩
    rw [h11r]
    have hs1 : RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) a ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
      rw [EUCLID.th65 EUCLID.two_isNatural h1r ha, EUCLID.th22 EUCLID.two_isNatural]
      exact EUCLID.smul_mem_REALn EUCLID.two_isNatural h1r (EUCLID.th22 EUCLID.two_isNatural ▸ ha)
    have hs2 : RLVECT_1.smul TOPREAL1.TOP_REAL_2.{u}.toRLSStruct r b ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
      rw [EUCLID.th65 EUCLID.two_isNatural hr hb, EUCLID.th22 EUCLID.two_isNatural]
      exact EUCLID.smul_mem_REALn EUCLID.two_isNatural hr (EUCLID.th22 EUCLID.two_isNatural ▸ hb)
    exact hV.2.1 _ _ (mem_elem hs1) (mem_elem hs2)
  exact TARSKI.extensionality fun x => ⟨fun hx => hsub p q hp hq x hx, fun hx => hsub q p hq hp x hx⟩

/-! ## Symmetry of `is_an_arc_of` and Perimeter Parameterization of `R^2-unit_square` -/

private theorem flip_I01_homeo :
    ∃ g : TarskiSet.{u},
      FUNCT_2.isFunctionOf g BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier ∧
      TOPS_2.isHomeomorphism BORSUK_1.I01.{u} BORSUK_1.I01.{u} g ∧
      FUNCT_1.apply g (∅ : TarskiSet.{u}) = FUNCT_3.one ∧
      FUNCT_1.apply g FUNCT_3.one = (∅ : TarskiSet.{u}) := by
  have h01 : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := fun h => one_ne_zero h.symm
  have hp0 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  have hp1 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  have hne : EUCLID.point2 (∅ : TarskiSet.{u}) ∅ ≠ EUCLID.point2 FUNCT_3.one ∅ := by
    intro h; exact h01 (by have := congrArg EUCLID.coord1 h; rwa [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1] at this)
  obtain ⟨f1, hf1_fn, hf1_hom, hf1_0, hf1_1⟩ := TOPREAL1.th9 EUCLID.two_isNatural hp0 hp1 hne
  obtain ⟨f2, hf2_fn, hf2_hom, hf2_0, hf2_1⟩ := TOPREAL1.th9 EUCLID.two_isNatural hp1 hp0 hne.symm
  have hseg : TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 FUNCT_3.one ∅) =
      TOPREAL1.LSegN CARD_1.num2 EUCLID.two_isNatural (EUCLID.point2 FUNCT_3.one ∅) (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) :=
    LSeg2_symm hp0 hp1
  rw [← hseg] at hf2_fn hf2_hom
  have hf2_inv := TOPS_2.th56 hf2_hom
  have hI01_ne : BORSUK_1.I01.{u}.carrier ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem BORSUK_1.zero01_mem_I01
  have hseg_ne : (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct
      (TOPREAL1.LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 FUNCT_3.one ∅))).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [PRE_TOPC.restrictTop_carrier]
    exact ne_empty_of_mem (RLTOPSP1.th68 (EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural) hp0 hp1)
  have hcomp_hom := TOPS_2.th57 hI01_ne hseg_ne hf1_hom hf2_inv
  have hf1_fun := FUNCT_2.functionOf_isFunction hf1_fn
  have hf2_fun := FUNCT_2.functionOf_isFunction hf2_fn
  have hf2_inv_fun := FUNCT_1.inv_isFunction hf2_fun hf2_hom.2.2.2.1
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f1 := hf1_hom.2.1.symm ▸ BORSUK_1.zero01_mem_I01
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f1 := hf1_hom.2.1.symm ▸ BORSUK_1.one01_mem_I01
  have h0dom2 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f2 := hf2_hom.2.1.symm ▸ BORSUK_1.zero01_mem_I01
  have h1dom2 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f2 := hf2_hom.2.1.symm ▸ BORSUK_1.one01_mem_I01
  refine ⟨RELAT_1.comp f1 (FUNCT_1.inv f2), hcomp_hom.1, hcomp_hom, ?_, ?_⟩
  · rw [FUNCT_1.th13 hf1_fun.2 hf2_inv_fun.2 h0dom, hf1_0, ← hf2_1]
    exact (FUNCT_1.th34 hf2_fun hf2_hom.2.2.2.1 h1dom2).1
  · rw [FUNCT_1.th13 hf1_fun.2 hf2_inv_fun.2 h1dom, hf1_1, ← hf2_0]
    exact (FUNCT_1.th34 hf2_fun hf2_hom.2.2.2.1 h0dom2).1

private theorem isAnArcOf_symm {T : PRE_TOPC.TopStruct.{u}} {P p1 p2 : TarskiSet.{u}}
    (h : TOPREAL1.isAnArcOf T P p1 p2) : TOPREAL1.isAnArcOf T P p2 p1 := by
  obtain ⟨f, hffn, hfhom, hf0, hf1⟩ := h
  obtain ⟨g, hgfn, hghom, hg0, hg1⟩ := flip_I01_homeo
  have hI01_ne : BORSUK_1.I01.{u}.carrier ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem BORSUK_1.zero01_mem_I01
  have hcomp := TOPS_2.th57 hI01_ne hI01_ne hghom hfhom
  have hgfun := FUNCT_2.functionOf_isFunction hgfn
  have hffun := FUNCT_2.functionOf_isFunction hffn
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom g := hghom.2.1.symm ▸ BORSUK_1.zero01_mem_I01
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom g := hghom.2.1.symm ▸ BORSUK_1.one01_mem_I01
  refine ⟨RELAT_1.comp g f, hcomp.1, hcomp, ?_, ?_⟩
  · rw [FUNCT_1.th13 hgfun.2 hffun.2 h0dom, hg0, hf1]
  · rw [FUNCT_1.th13 hgfun.2 hffun.2 h1dom, hg1, hf0]

/-- Piecewise-linear perimeter parameterization of `R^2-unit_square` on `[0, 4]`. -/
private noncomputable def sqPt (t : TarskiSet.{u}) : TarskiSet.{u} :=
  if t ≤ᵉ FUNCT_3.one then EUCLID.point2 ∅ t
  else if t ≤ᵉ CARD_1.num2 then EUCLID.point2 (t -ᶜ FUNCT_3.one) FUNCT_3.one
  else if t ≤ᵉ CARD_1.num3 then EUCLID.point2 FUNCT_3.one (CARD_1.num3 -ᶜ t)
  else EUCLID.point2 (num4 -ᶜ t) ∅

private theorem sqPt_of_0_1 {t : TarskiSet.{u}} (h1 : t ≤ᵉ FUNCT_3.one) :
    sqPt t = EUCLID.point2 ∅ t := ite_eq_left h1

private theorem sqPt_of_1_2 {t : TarskiSet.{u}} (ht : XREAL_0.isReal t)
    (h1 : FUNCT_3.one ≤ᵉ t) (h2 : t ≤ᵉ CARD_1.num2) :
    sqPt t = EUCLID.point2 (t -ᶜ FUNCT_3.one) FUNCT_3.one := by
  unfold sqPt
  by_cases hle1 : t ≤ᵉ FUNCT_3.one
  · have ht1 : t = FUNCT_3.one := XXREAL_0.th1 (realE ht) (realE one_isReal) hle1 h1
    rw [ite_eq_left hle1, ht1, sub_self_c one_isReal]
  · rw [ite_eq_right hle1, ite_eq_left h2]

private theorem sqPt_of_2_3 {t : TarskiSet.{u}} (ht : XREAL_0.isReal t)
    (h2 : CARD_1.num2 ≤ᵉ t) (h3 : t ≤ᵉ CARD_1.num3) :
    sqPt t = EUCLID.point2 FUNCT_3.one (CARD_1.num3 -ᶜ t) := by
  unfold sqPt
  have hnot1 : ¬ (t ≤ᵉ FUNCT_3.one) := (not_le_iff_lt_r ht one_isReal).mpr
    (lt_of_lt_of_le_r one_isReal two_isReal ht one_lt_two h2)
  rw [ite_eq_right hnot1]
  by_cases hle2 : t ≤ᵉ CARD_1.num2
  · have ht2 : t = CARD_1.num2 := XXREAL_0.th1 (realE ht) (realE two_isReal) hle2 h2
    have h21 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
      rw [← one_add_one, ← XCMPLX_1.th26 one_isComplex one_isComplex]
    have h32 : CARD_1.num3 -ᶜ CARD_1.num2 = FUNCT_3.one := by
      rw [← two_add_one, XCMPLX_0.add_comm two_isComplex one_isComplex,
          ← XCMPLX_1.th26 one_isComplex two_isComplex]
    rw [ite_eq_left hle2, ht2, h21, h32]
  · rw [ite_eq_right hle2, ite_eq_left h3]

private theorem sqPt_of_3_4 {t : TarskiSet.{u}} (ht : XREAL_0.isReal t)
    (h3 : CARD_1.num3 ≤ᵉ t) :
    sqPt t = EUCLID.point2 (num4 -ᶜ t) ∅ := by
  unfold sqPt
  have hnot1 : ¬ (t ≤ᵉ FUNCT_3.one) := (not_le_iff_lt_r ht one_isReal).mpr
    (lt_of_lt_of_le_r one_isReal three_isReal ht (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three) h3)
  have hnot2 : ¬ (t ≤ᵉ CARD_1.num2) := (not_le_iff_lt_r ht two_isReal).mpr
    (lt_of_lt_of_le_r two_isReal three_isReal ht two_lt_three h3)
  rw [ite_eq_right hnot1, ite_eq_right hnot2]
  by_cases hle3 : t ≤ᵉ CARD_1.num3
  · have ht3 : t = CARD_1.num3 := XXREAL_0.th1 (realE ht) (realE three_isReal) hle3 h3
    have h43 : num4 -ᶜ CARD_1.num3 = FUNCT_3.one := by
      unfold num4
      rw [XCMPLX_0.add_comm three_isComplex one_isComplex, ← XCMPLX_1.th26 one_isComplex three_isComplex]
    rw [ite_eq_left hle3, ht3, sub_self_c three_isReal, h43]
  · rw [ite_eq_right hle3]

private theorem sqPt_0 : sqPt (∅ : TarskiSet.{u}) = EUCLID.point2 ∅ ∅ :=
  sqPt_of_0_1 XREAL_0.lm8

private theorem sqPt_1 : sqPt (FUNCT_3.one : TarskiSet.{u}) = EUCLID.point2 ∅ FUNCT_3.one :=
  sqPt_of_0_1 (XXREAL_0.le_refl (realE one_isReal))

private theorem sqPt_2 : sqPt (CARD_1.num2 : TarskiSet.{u}) = EUCLID.point2 FUNCT_3.one FUNCT_3.one := by
  rw [sqPt_of_1_2 two_isReal one_lt_two.1 (XXREAL_0.le_refl (realE two_isReal))]
  have h21 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
    rw [← one_add_one, ← XCMPLX_1.th26 one_isComplex one_isComplex]
  rw [h21]

private theorem sqPt_3 : sqPt (CARD_1.num3 : TarskiSet.{u}) = EUCLID.point2 FUNCT_3.one ∅ := by
  rw [sqPt_of_2_3 three_isReal two_lt_three.1 (XXREAL_0.le_refl (realE three_isReal)), sub_self_c three_isReal]

private theorem sqPt_4 : sqPt (num4 : TarskiSet.{u}) = EUCLID.point2 ∅ ∅ := by
  rw [sqPt_of_3_4 four_isReal three_lt_four.1, sub_self_c four_isReal]

private theorem sqPt_mem_TOP_REAL_2 {t : TarskiSet.{u}} (ht : XREAL_0.isReal t) :
    sqPt t ∈ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  unfold sqPt
  split
  · exact EUCLID.point2_mem_TOP_REAL_2 zero_isReal ht
  · split
    · exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.sub_isReal ht one_isReal) one_isReal
    · split
      · exact EUCLID.point2_mem_TOP_REAL_2 one_isReal (XREAL_0.sub_isReal three_isReal ht)
      · exact EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.sub_isReal four_isReal ht) zero_isReal

/-- Injectivity of `sqPt` on `[0, 4)`, plus the wrap-around `sqPt 4 = sqPt 0`. -/
private theorem sqPt_inj_halfopen {s t : TarskiSet.{u}}
    (hs : XREAL_0.isReal s) (ht : XREAL_0.isReal t)
    (hs0 : (∅ : TarskiSet.{u}) ≤ᵉ s) (hs4 : s <ᵉ num4)
    (ht0 : (∅ : TarskiSet.{u}) ≤ᵉ t) (ht4 : t <ᵉ num4)
    (heq : sqPt s = sqPt t) : s = t := by
  have hx := congrArg EUCLID.coord1 heq
  have hy := congrArg EUCLID.coord2 heq
  -- Classify s into [0,1), [1,2), [2,3), [3,4)
  have hcase : ∀ a, XREAL_0.isReal a → (∅ : TarskiSet.{u}) ≤ᵉ a → a <ᵉ num4 →
      (a <ᵉ FUNCT_3.one ∧ EUCLID.coord1 (sqPt a) = ∅ ∧ EUCLID.coord2 (sqPt a) = a ∧ EUCLID.coord2 (sqPt a) <ᵉ FUNCT_3.one) ∨
      (FUNCT_3.one ≤ᵉ a ∧ a <ᵉ CARD_1.num2 ∧ EUCLID.coord1 (sqPt a) = a -ᶜ FUNCT_3.one ∧ EUCLID.coord1 (sqPt a) <ᵉ FUNCT_3.one ∧ EUCLID.coord2 (sqPt a) = FUNCT_3.one) ∨
      (CARD_1.num2 ≤ᵉ a ∧ a <ᵉ CARD_1.num3 ∧ EUCLID.coord1 (sqPt a) = FUNCT_3.one ∧ EUCLID.coord2 (sqPt a) = CARD_1.num3 -ᶜ a ∧ (∅ : TarskiSet.{u}) <ᵉ EUCLID.coord2 (sqPt a)) ∨
      (CARD_1.num3 ≤ᵉ a ∧ a <ᵉ num4 ∧ EUCLID.coord1 (sqPt a) = num4 -ᶜ a ∧ (∅ : TarskiSet.{u}) <ᵉ EUCLID.coord1 (sqPt a) ∧ EUCLID.coord2 (sqPt a) = ∅) := by
    intro a ha ha0 ha4
    rcases le_total_r one_isReal ha with h1a | ha1
    · rcases le_total_r two_isReal ha with h2a | ha2
      · rcases le_total_r three_isReal ha with h3a | ha3
        · right; right; right
          rw [sqPt_of_3_4 ha h3a, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
          exact ⟨h3a, ha4, rfl, XREAL_1.th50 ha four_isReal ha4, rfl⟩
        · by_cases ha3eq : a = CARD_1.num3
          · right; right; right
            rw [ha3eq, sqPt_3, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
            have h43 : num4 -ᶜ CARD_1.num3 = FUNCT_3.one := by
              unfold num4; rw [XCMPLX_0.add_comm three_isComplex one_isComplex, ← XCMPLX_1.th26 one_isComplex three_isComplex]
            exact ⟨XXREAL_0.le_refl (realE three_isReal), three_lt_four, h43.symm, zero_lt_one, rfl⟩
          · right; right; left
            have halt3 : a <ᵉ CARD_1.num3 := ⟨ha3, ha3eq⟩
            rw [sqPt_of_2_3 ha h2a ha3, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
            exact ⟨h2a, halt3, rfl, rfl, XREAL_1.th50 ha three_isReal halt3⟩
      · by_cases ha2eq : a = CARD_1.num2
        · right; right; left
          rw [ha2eq, sqPt_2, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
          have h32 : CARD_1.num3 -ᶜ CARD_1.num2 = FUNCT_3.one := by
            rw [← two_add_one, XCMPLX_0.add_comm two_isComplex one_isComplex, ← XCMPLX_1.th26 one_isComplex two_isComplex]
          exact ⟨XXREAL_0.le_refl (realE two_isReal), two_lt_three, rfl, h32.symm, zero_lt_one⟩
        · right; left
          have halt2 : a <ᵉ CARD_1.num2 := ⟨ha2, ha2eq⟩
          rw [sqPt_of_1_2 ha h1a ha2, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
          have hlt1 : a -ᶜ FUNCT_3.one <ᵉ FUNCT_3.one := by
            have := (XREAL_1.th9 ha two_isReal one_isReal).mp halt2.1
            have h21 : CARD_1.num2 -ᶜ FUNCT_3.one = FUNCT_3.one := by
              rw [← one_add_one, ← XCMPLX_1.th26 one_isComplex one_isComplex]
            rw [h21] at this
            refine ⟨this, fun heq1 => halt2.2 ?_⟩
            have h := congrArg (fun z => z +ᶜ FUNCT_3.one) heq1
            rw [← XCMPLX_1.th27 (realC ha) one_isComplex, one_add_one] at h; exact h
          exact ⟨h1a, halt2, rfl, hlt1, rfl⟩
    · by_cases ha1eq : a = FUNCT_3.one
      · right; left
        rw [ha1eq, sqPt_1, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
        exact ⟨XXREAL_0.le_refl (realE one_isReal), one_lt_two, (sub_self_c one_isReal).symm, zero_lt_one, rfl⟩
      · left
        have halt1 : a <ᵉ FUNCT_3.one := ⟨ha1, ha1eq⟩
        rw [sqPt_of_0_1 ha1, (EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
        exact ⟨halt1, rfl, rfl, halt1⟩
  rcases hcase s hs hs0 hs4 with ⟨_, hsx, hsy, hsylt⟩ | ⟨_, _, hsx, hsxlt, hsy⟩ | ⟨_, _, hsx, hsy, hsypos⟩ | ⟨_, _, hsx, hsxpos, hsy⟩ <;>
  rcases hcase t ht ht0 ht4 with ⟨_, htx, hty, htylt⟩ | ⟨_, _, htx, htxlt, hty⟩ | ⟨_, _, htx, hty, htypos⟩ | ⟨_, _, htx, htxpos, hty⟩
  · rw [hsy, hty] at hy; exact hy
  · exact absurd (hy.trans hty) hsylt.2
  · rw [hsx, htx] at hx; exact absurd hx.symm one_ne_zero
  · exact absurd (hsx.symm.trans hx) htxpos.2
  · exact absurd (hy.symm.trans hsy) htylt.2
  · rw [hsx, htx] at hx
    have h := congrArg (fun z => z +ᶜ FUNCT_3.one) hx
    rwa [← XCMPLX_1.th27 (realC hs) one_isComplex, ← XCMPLX_1.th27 (realC ht) one_isComplex] at h
  · exact absurd (hx.trans htx) hsxlt.2
  · rw [hsy, hty] at hy; exact absurd hy one_ne_zero
  · rw [hsx, htx] at hx; exact absurd hx one_ne_zero
  · exact absurd (hx.symm.trans hsx) htxlt.2
  · rw [hsy, hty] at hy
    have h := congrArg (fun z => CARD_1.num3 -ᶜ z) hy
    rwa [XCMPLX_1.th18 three_isComplex (realC hs), XCMPLX_1.th18 three_isComplex (realC ht)] at h
  · exact absurd (hty.symm.trans hy.symm) hsypos.2
  · exact absurd (htx.symm.trans hx.symm) hsxpos.2
  · rw [hsy, hty] at hy; exact absurd hy.symm one_ne_zero
  · exact absurd (hsy.symm.trans hy) htypos.2
  · rw [hsx, htx] at hx
    have h := congrArg (fun z => num4 -ᶜ z) hx
    rwa [XCMPLX_1.th18 four_isComplex (realC hs), XCMPLX_1.th18 four_isComplex (realC ht)] at h

private theorem sqPt_eq_zero_of_eq {s t : TarskiSet.{u}}
    (hs : XREAL_0.isReal s) (ht : XREAL_0.isReal t)
    (hs0 : (∅ : TarskiSet.{u}) ≤ᵉ s) (hs4 : s ≤ᵉ num4)
    (ht0 : (∅ : TarskiSet.{u}) ≤ᵉ t) (ht4 : t ≤ᵉ num4)
    (heq : sqPt s = sqPt t) :
    s = t ∨ (s = ∅ ∧ t = num4) ∨ (s = num4 ∧ t = ∅) := by
  by_cases hs_eq : s = num4
  · by_cases ht_eq : t = num4
    · exact Or.inl (hs_eq.trans ht_eq.symm)
    · right; right
      have h0 : sqPt (∅ : TarskiSet.{u}) = sqPt t := by rw [sqPt_0, ← sqPt_4, ← hs_eq, heq]
      exact ⟨hs_eq, (sqPt_inj_halfopen zero_isReal ht (XXREAL_0.le_refl (realE zero_isReal))
        (lt_trans_r zero_isReal three_isReal four_isReal
          (lt_trans_r zero_isReal one_isReal three_isReal zero_lt_one (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three))
          three_lt_four)
        ht0 ⟨ht4, ht_eq⟩ h0).symm⟩
  · by_cases ht_eq : t = num4
    · right; left
      have h0 : sqPt s = sqPt (∅ : TarskiSet.{u}) := by rw [sqPt_0, ← sqPt_4, ← ht_eq, heq]
      exact ⟨sqPt_inj_halfopen hs zero_isReal hs0 ⟨hs4, hs_eq⟩ (XXREAL_0.le_refl (realE zero_isReal))
        (lt_trans_r zero_isReal three_isReal four_isReal
          (lt_trans_r zero_isReal one_isReal three_isReal zero_lt_one (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three))
          three_lt_four) h0, ht_eq⟩
    · exact Or.inl (sqPt_inj_halfopen hs ht hs0 ⟨hs4, hs_eq⟩ ht0 ⟨ht4, ht_eq⟩ heq)

private noncomputable def sqImg (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep TOPREAL1.TOP_REAL_2.{u}.carrier
    (fun p => ∃ t, XREAL_0.isReal t ∧ a ≤ᵉ t ∧ t ≤ᵉ b ∧ p = sqPt t)

private theorem sqImg_sub_carrier (a b : TarskiSet.{u}) :
    sqImg a b ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

private theorem mem_sqImg {a b p : TarskiSet.{u}} :
    p ∈ sqImg a b ↔ ∃ t, XREAL_0.isReal t ∧ a ≤ᵉ t ∧ t ≤ᵉ b ∧ p = sqPt t := by
  constructor
  · intro h; exact ((AXIOMS.sep_iff _ _ _).mp h).2
  · rintro ⟨t, ht, hat, htb, rfl⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨sqPt_mem_TOP_REAL_2 ht, t, ht, hat, htb, rfl⟩

private theorem sqImg_eq_LSeg_0_1 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hb1 : b ≤ᵉ FUNCT_3.one) :
    sqImg a b = TOPREAL1.LSeg2 (sqPt a) (sqPt b) := by
  have ha1 : a ≤ᵉ FUNCT_3.one := le_trans_r ha hb one_isReal hab hb1
  rw [sqPt_of_0_1 ha1, sqPt_of_0_1 hb1, ← TOPREAL3.th9 zero_isReal ha hb hab]
  apply TARSKI.extensionality; intro p; rw [mem_sqImg, AXIOMS.sep_iff]
  constructor
  · rintro ⟨t, ht, hat, htb, rfl⟩
    have ht1 : t ≤ᵉ FUNCT_3.one := le_trans_r ht hb one_isReal htb hb1
    rw [sqPt_of_0_1 ht1]
    exact ⟨EUCLID.point2_mem_TOP_REAL_2 zero_isReal ht, (EUCLID.th52 _ _).1,
      by rw [(EUCLID.th52 _ _).2]; exact hat, by rw [(EUCLID.th52 _ _).2]; exact htb⟩
  · rintro ⟨hp, hp1, hpa, hpb⟩
    refine ⟨EUCLID.coord2 p, coord2_isReal hp, hpa, hpb, ?_⟩
    have ht1 : EUCLID.coord2 p ≤ᵉ FUNCT_3.one := le_trans_r (coord2_isReal hp) hb one_isReal hpb hb1
    rw [sqPt_of_0_1 ht1, ← hp1, ← EUCLID.th53 hp]

private theorem sqImg_eq_LSeg_1_2 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h1a : FUNCT_3.one ≤ᵉ a) (hab : a ≤ᵉ b) (hb2 : b ≤ᵉ CARD_1.num2) :
    sqImg a b = TOPREAL1.LSeg2 (sqPt a) (sqPt b) := by
  have ha2 : a ≤ᵉ CARD_1.num2 := le_trans_r ha hb two_isReal hab hb2
  have h1b : FUNCT_3.one ≤ᵉ b := le_trans_r one_isReal ha hb h1a hab
  rw [sqPt_of_1_2 ha h1a ha2, sqPt_of_1_2 hb h1b hb2,
      ← TOPREAL3.th10 one_isReal (XREAL_0.sub_isReal ha one_isReal) (XREAL_0.sub_isReal hb one_isReal)
        (sub_le_sub_right_r ha hb one_isReal hab)]
  apply TARSKI.extensionality; intro p; rw [mem_sqImg, AXIOMS.sep_iff]
  constructor
  · rintro ⟨t, ht, hat, htb, rfl⟩
    have h1t := le_trans_r one_isReal ha ht h1a hat
    have ht2 := le_trans_r ht hb two_isReal htb hb2
    rw [sqPt_of_1_2 ht h1t ht2]
    exact ⟨EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.sub_isReal ht one_isReal) one_isReal,
      (EUCLID.th52 _ _).2,
      by rw [(EUCLID.th52 _ _).1]; exact sub_le_sub_right_r ha ht one_isReal hat,
      by rw [(EUCLID.th52 _ _).1]; exact sub_le_sub_right_r ht hb one_isReal htb⟩
  · rintro ⟨hp, hp2, hpa, hpb⟩
    let t := EUCLID.coord1 p +ᶜ FUNCT_3.one
    have htR : XREAL_0.isReal t := XREAL_0.add_isReal (coord1_isReal hp) one_isReal
    have hat : a ≤ᵉ t := by
      have := (XREAL_1.th6 (XREAL_0.sub_isReal ha one_isReal) (coord1_isReal hp) one_isReal).mp hpa
      rwa [← XCMPLX_1.th27 (realC ha) one_isComplex] at this
    have htb : t ≤ᵉ b := by
      have := (XREAL_1.th6 (coord1_isReal hp) (XREAL_0.sub_isReal hb one_isReal) one_isReal).mp hpb
      rwa [← XCMPLX_1.th27 (realC hb) one_isComplex] at this
    refine ⟨t, htR, hat, htb, ?_⟩
    rw [sqPt_of_1_2 htR (le_trans_r one_isReal ha htR h1a hat) (le_trans_r htR hb two_isReal htb hb2)]
    have hsub : t -ᶜ FUNCT_3.one = EUCLID.coord1 p :=
      (XCMPLX_1.th26 (realC (coord1_isReal hp)) one_isComplex).symm
    rw [hsub, ← hp2, ← EUCLID.th53 hp]

private theorem sqImg_eq_LSeg_2_3 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h2a : CARD_1.num2 ≤ᵉ a) (hab : a ≤ᵉ b) (hb3 : b ≤ᵉ CARD_1.num3) :
    sqImg a b = TOPREAL1.LSeg2 (sqPt a) (sqPt b) := by
  have ha3 : a ≤ᵉ CARD_1.num3 := le_trans_r ha hb three_isReal hab hb3
  have h2b : CARD_1.num2 ≤ᵉ b := le_trans_r two_isReal ha hb h2a hab
  rw [LSeg2_symm (sqPt_mem_TOP_REAL_2 ha) (sqPt_mem_TOP_REAL_2 hb),
      sqPt_of_2_3 ha h2a ha3, sqPt_of_2_3 hb h2b hb3,
      ← TOPREAL3.th9 one_isReal (XREAL_0.sub_isReal three_isReal hb) (XREAL_0.sub_isReal three_isReal ha)
        (sub_le_sub_left_r ha hb three_isReal hab)]
  apply TARSKI.extensionality; intro p; rw [mem_sqImg, AXIOMS.sep_iff]
  constructor
  · rintro ⟨t, ht, hat, htb, rfl⟩
    rw [sqPt_of_2_3 ht (le_trans_r two_isReal ha ht h2a hat) (le_trans_r ht hb three_isReal htb hb3)]
    exact ⟨EUCLID.point2_mem_TOP_REAL_2 one_isReal (XREAL_0.sub_isReal three_isReal ht),
      (EUCLID.th52 _ _).1,
      by rw [(EUCLID.th52 _ _).2]; exact sub_le_sub_left_r ht hb three_isReal htb,
      by rw [(EUCLID.th52 _ _).2]; exact sub_le_sub_left_r ha ht three_isReal hat⟩
  · rintro ⟨hp, hp1, hpb, hpa⟩
    let t := CARD_1.num3 -ᶜ EUCLID.coord2 p
    have htR : XREAL_0.isReal t := XREAL_0.sub_isReal three_isReal (coord2_isReal hp)
    have hat : a ≤ᵉ t := by
      have := sub_le_sub_left_r (coord2_isReal hp) (XREAL_0.sub_isReal three_isReal ha) three_isReal hpa
      rwa [XCMPLX_1.th18 three_isComplex (realC ha)] at this
    have htb : t ≤ᵉ b := by
      have := sub_le_sub_left_r (XREAL_0.sub_isReal three_isReal hb) (coord2_isReal hp) three_isReal hpb
      rwa [XCMPLX_1.th18 three_isComplex (realC hb)] at this
    refine ⟨t, htR, hat, htb, ?_⟩
    rw [sqPt_of_2_3 htR (le_trans_r two_isReal ha htR h2a hat) (le_trans_r htR hb three_isReal htb hb3),
        XCMPLX_1.th18 three_isComplex (realC (coord2_isReal hp)), ← hp1, ← EUCLID.th53 hp]

private theorem sqImg_eq_LSeg_3_4 {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (h3a : CARD_1.num3 ≤ᵉ a) (hab : a ≤ᵉ b) :
    sqImg a b = TOPREAL1.LSeg2 (sqPt a) (sqPt b) := by
  have h3b : CARD_1.num3 ≤ᵉ b := le_trans_r three_isReal ha hb h3a hab
  rw [LSeg2_symm (sqPt_mem_TOP_REAL_2 ha) (sqPt_mem_TOP_REAL_2 hb),
      sqPt_of_3_4 ha h3a, sqPt_of_3_4 hb h3b,
      ← TOPREAL3.th10 zero_isReal (XREAL_0.sub_isReal four_isReal hb) (XREAL_0.sub_isReal four_isReal ha)
        (sub_le_sub_left_r ha hb four_isReal hab)]
  apply TARSKI.extensionality; intro p; rw [mem_sqImg, AXIOMS.sep_iff]
  constructor
  · rintro ⟨t, ht, hat, htb, rfl⟩
    rw [sqPt_of_3_4 ht (le_trans_r three_isReal ha ht h3a hat)]
    exact ⟨EUCLID.point2_mem_TOP_REAL_2 (XREAL_0.sub_isReal four_isReal ht) zero_isReal,
      (EUCLID.th52 _ _).2,
      by rw [(EUCLID.th52 _ _).1]; exact sub_le_sub_left_r ht hb four_isReal htb,
      by rw [(EUCLID.th52 _ _).1]; exact sub_le_sub_left_r ha ht four_isReal hat⟩
  · rintro ⟨hp, hp2, hpb, hpa⟩
    let t := num4 -ᶜ EUCLID.coord1 p
    have htR : XREAL_0.isReal t := XREAL_0.sub_isReal four_isReal (coord1_isReal hp)
    have hat : a ≤ᵉ t := by
      have := sub_le_sub_left_r (coord1_isReal hp) (XREAL_0.sub_isReal four_isReal ha) four_isReal hpa
      rwa [XCMPLX_1.th18 four_isComplex (realC ha)] at this
    have htb : t ≤ᵉ b := by
      have := sub_le_sub_left_r (XREAL_0.sub_isReal four_isReal hb) (coord1_isReal hp) four_isReal hpb
      rwa [XCMPLX_1.th18 four_isComplex (realC hb)] at this
    refine ⟨t, htR, hat, htb, ?_⟩
    rw [sqPt_of_3_4 htR (le_trans_r three_isReal ha htR h3a hat),
        XCMPLX_1.th18 four_isComplex (realC (coord1_isReal hp)), ← hp2, ← EUCLID.th53 hp]

private theorem sqImg_union {a m b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hm : XREAL_0.isReal m) (hb : XREAL_0.isReal b)
    (ham : a ≤ᵉ m) (hmb : m ≤ᵉ b) :
    sqImg a m ∪ sqImg m b = sqImg a b := by
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def3, mem_sqImg, mem_sqImg, mem_sqImg]
  constructor
  · rintro (⟨t, ht, hat, htm, rfl⟩ | ⟨t, ht, hmt, htb, rfl⟩)
    · exact ⟨t, ht, hat, le_trans_r ht hm hb htm hmb, rfl⟩
    · exact ⟨t, ht, le_trans_r ha hm ht ham hmt, htb, rfl⟩
  · rintro ⟨t, ht, hat, htb, rfl⟩
    rcases le_total_r ht hm with htm | hmt
    · exact Or.inl ⟨t, ht, hat, htm, rfl⟩
    · exact Or.inr ⟨t, ht, hmt, htb, rfl⟩

private theorem sqImg_inter {a m b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hm : XREAL_0.isReal m) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (ham : a ≤ᵉ m) (hmb : m ≤ᵉ b) (hb4 : b ≤ᵉ num4)
    (hnotloop : (∅ : TarskiSet.{u}) <ᵉ a ∨ b <ᵉ num4) :
    sqImg a m ∩ sqImg m b = TARSKI.singleton (sqPt m) := by
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def4, mem_sqImg, mem_sqImg, TARSKI.def1]
  constructor
  · rintro ⟨⟨s, hs, has, hsm, rfl⟩, ⟨t, ht, hmt, htb, heq⟩⟩
    have hs0 := le_trans_r zero_isReal ha hs ha0 has
    have hs4 := le_trans_r hs hm four_isReal hsm (le_trans_r hm hb four_isReal hmb hb4)
    have ht0 := le_trans_r zero_isReal ha ht ha0 (le_trans_r ha hm ht ham hmt)
    have ht4 := le_trans_r ht hb four_isReal htb hb4
    rcases sqPt_eq_zero_of_eq hs ht hs0 hs4 ht0 ht4 heq with rfl | ⟨hs_z, ht_4⟩ | ⟨hs_4, ht_z⟩
    · have hsm_eq : s = m := XXREAL_0.th1 (realE hs) (realE hm) hsm hmt
      rw [hsm_eq]
    · exfalso
      rcases hnotloop with ha_pos | hb_lt4
      · have h0s := lt_of_lt_of_le_r zero_isReal ha hs ha_pos has
        exact h0s.2 hs_z.symm
      · have ht_lt4 := lt_of_le_of_lt_r ht hb four_isReal htb hb_lt4
        exact ht_lt4.2 ht_4
    · exfalso
      have hm4 : m = num4 := XXREAL_0.th1 (realE hm) (realE four_isReal)
        (le_trans_r hm hb four_isReal hmb hb4) (hs_4 ▸ hsm)
      have h4le0 : num4 ≤ᵉ (∅ : TarskiSet.{u}) := by rw [← hm4, ← ht_z]; exact hmt
      have h0lt4 : (∅ : TarskiSet.{u}) <ᵉ num4 :=
        lt_trans_r zero_isReal three_isReal four_isReal
          (lt_trans_r zero_isReal one_isReal three_isReal zero_lt_one
            (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three)) three_lt_four
      exact h0lt4.2 (XXREAL_0.th1 (realE zero_isReal) (realE four_isReal) h0lt4.1 h4le0)
  · intro rfl
    exact ⟨⟨m, hm, ham, XXREAL_0.le_refl (realE hm), rfl⟩,
           ⟨m, hm, XXREAL_0.le_refl (realE hm), hmb, rfl⟩⟩

private theorem sqImg_0_4_eq : sqImg (∅ : TarskiSet.{u}) num4 = TOPREAL1.R2_unit_square := by
  have h01 := sqImg_eq_LSeg_0_1 zero_isReal one_isReal zero_lt_one.1 (XXREAL_0.le_refl (realE one_isReal))
  have h12 := sqImg_eq_LSeg_1_2 one_isReal two_isReal (XXREAL_0.le_refl (realE one_isReal)) one_lt_two.1 (XXREAL_0.le_refl (realE two_isReal))
  have h23 := sqImg_eq_LSeg_2_3 two_isReal three_isReal (XXREAL_0.le_refl (realE two_isReal)) two_lt_three.1 (XXREAL_0.le_refl (realE three_isReal))
  have h34 := sqImg_eq_LSeg_3_4 three_isReal four_isReal (XXREAL_0.le_refl (realE three_isReal)) three_lt_four.1
  rw [sqPt_0, sqPt_1] at h01
  rw [sqPt_1, sqPt_2] at h12
  rw [sqPt_2, sqPt_3] at h23
  rw [sqPt_3, sqPt_4] at h34
  have h02 := sqImg_union zero_isReal one_isReal two_isReal zero_lt_one.1 one_lt_two.1
  have h24 := sqImg_union two_isReal three_isReal four_isReal two_lt_three.1 three_lt_four.1
  have h04 := sqImg_union zero_isReal two_isReal four_isReal
    (le_trans_r zero_isReal one_isReal two_isReal zero_lt_one.1 one_lt_two.1)
    (le_trans_r two_isReal three_isReal four_isReal two_lt_three.1 three_lt_four.1)
  rw [← h04, ← h02, ← h24, h01, h12, h23, h34]
  have hp00 := EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal
  have hp10 := EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal
  unfold TOPREAL1.R2_unit_square
  rw [LSeg2_symm hp10 hp00]

private theorem sqPt_ne_of_lt {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a <ᵉ b) (hb4 : b ≤ᵉ num4)
    (hnotloop : (∅ : TarskiSet.{u}) <ᵉ a ∨ b <ᵉ num4) :
    sqPt a ≠ sqPt b := by
  intro heq
  have ha4 := le_trans_r ha hb four_isReal hab.1 hb4
  have hb0 := le_trans_r zero_isReal ha hb ha0 hab.1
  rcases sqPt_eq_zero_of_eq ha hb ha0 ha4 hb0 hb4 heq with heqab | ⟨ha_z, hb_4⟩ | ⟨ha_4, _⟩
  · exact hab.2 heqab
  · rcases hnotloop with ha_pos | hb_lt4
    · exact ha_pos.2 ha_z.symm
    · exact hb_lt4.2 hb_4
  · have hlt := lt_of_le_of_lt_r four_isReal hb four_isReal (ha_4 ▸ hab.1)
      ⟨hb4, fun h => hab.2 (ha_4.trans h.symm)⟩
    exact hlt.2 rfl

private theorem sqImg_glue_arc {a m b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hm : XREAL_0.isReal m) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (ham : a ≤ᵉ m) (hmb : m ≤ᵉ b) (hb4 : b ≤ᵉ num4)
    (hnotloop : (∅ : TarskiSet.{u}) <ᵉ a ∨ b <ᵉ num4)
    (h1 : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct (sqImg a m) (sqPt a) (sqPt m))
    (h2 : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct (sqImg m b) (sqPt m) (sqPt b)) :
    TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct (sqImg a b) (sqPt a) (sqPt b) := by
  rw [← sqImg_union ha hm hb ham hmb]
  exact TOPREAL1.th2 (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural)
    (TOPREAL1.TOP_REAL_isT2 EUCLID.two_isNatural)
    (sqImg_sub_carrier a m) (sqImg_sub_carrier m b) h1 h2
    (sqImg_inter ha hm hb ha0 ham hmb hb4 hnotloop)

private theorem sqImg_isAnArcOf {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (ha0 : (∅ : TarskiSet.{u}) ≤ᵉ a) (hab : a <ᵉ b) (hb4 : b ≤ᵉ num4)
    (hnotloop : (∅ : TarskiSet.{u}) <ᵉ a ∨ b <ᵉ num4) :
    TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct (sqImg a b) (sqPt a) (sqPt b) := by
  have h14 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ num4 :=
    lt_trans_r one_isReal three_isReal four_isReal (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three) three_lt_four
  have h24 : (CARD_1.num2 : TarskiSet.{u}) <ᵉ num4 := lt_trans_r two_isReal three_isReal four_isReal two_lt_three three_lt_four
  have hle1 : ∀ {x y}, XREAL_0.isReal x → XREAL_0.isReal y → (∅ : TarskiSet.{u}) ≤ᵉ x → x <ᵉ y → y ≤ᵉ FUNCT_3.one →
      TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct (sqImg x y) (sqPt x) (sqPt y) := by
    intro x y hx hy hx0 hxy hy1
    rw [sqImg_eq_LSeg_0_1 hx hy hxy.1 hy1]
    exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 hx) (sqPt_mem_TOP_REAL_2 hy)
      (sqPt_ne_of_lt hx hy hx0 hxy (le_trans_r hy one_isReal four_isReal hy1 h14.1)
        (Or.inr (lt_of_le_of_lt_r hy one_isReal four_isReal hy1 h14)))
  have hle2 : ∀ {x y}, XREAL_0.isReal x → XREAL_0.isReal y → (∅ : TarskiSet.{u}) ≤ᵉ x → x <ᵉ y → y ≤ᵉ CARD_1.num2 →
      TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct (sqImg x y) (sqPt x) (sqPt y) := by
    intro x y hx hy hx0 hxy hy2
    rcases le_total_r hy one_isReal with hy1 | h1y
    · exact hle1 hx hy hx0 hxy hy1
    · rcases le_total_r one_isReal hx with h1x | hx1
      · rw [sqImg_eq_LSeg_1_2 hx hy h1x hxy.1 hy2]
        exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 hx) (sqPt_mem_TOP_REAL_2 hy)
          (sqPt_ne_of_lt hx hy hx0 hxy (le_trans_r hy two_isReal four_isReal hy2 h24.1)
            (Or.inr (lt_of_le_of_lt_r hy two_isReal four_isReal hy2 h24)))
      · by_cases hx_eq : x = FUNCT_3.one
        · rw [sqImg_eq_LSeg_1_2 hx hy (by rw [hx_eq]; exact XXREAL_0.le_refl (realE one_isReal)) hxy.1 hy2]
          exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 hx) (sqPt_mem_TOP_REAL_2 hy)
            (sqPt_ne_of_lt hx hy hx0 hxy (le_trans_r hy two_isReal four_isReal hy2 h24.1)
              (Or.inr (lt_of_le_of_lt_r hy two_isReal four_isReal hy2 h24)))
        · by_cases hy_eq : y = FUNCT_3.one
          · exact hle1 hx hy hx0 hxy (by rw [hy_eq]; exact XXREAL_0.le_refl (realE one_isReal))
          · refine sqImg_glue_arc hx one_isReal hy hx0 hx1 h1y
              (le_trans_r hy two_isReal four_isReal hy2 h24.1)
              (Or.inr (lt_of_le_of_lt_r hy two_isReal four_isReal hy2 h24))
              (hle1 hx one_isReal hx0 ⟨hx1, hx_eq⟩ (XXREAL_0.le_refl (realE one_isReal))) ?_
            rw [sqImg_eq_LSeg_1_2 one_isReal hy (XXREAL_0.le_refl (realE one_isReal)) h1y hy2]
            exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 one_isReal) (sqPt_mem_TOP_REAL_2 hy)
              (sqPt_ne_of_lt one_isReal hy zero_lt_one.1 ⟨h1y, fun h => hy_eq h.symm⟩
                (le_trans_r hy two_isReal four_isReal hy2 h24.1) (Or.inl zero_lt_one))
  have hle3 : ∀ {x y}, XREAL_0.isReal x → XREAL_0.isReal y → (∅ : TarskiSet.{u}) ≤ᵉ x → x <ᵉ y → y ≤ᵉ CARD_1.num3 →
      TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct (sqImg x y) (sqPt x) (sqPt y) := by
    intro x y hx hy hx0 hxy hy3
    rcases le_total_r hy two_isReal with hy2 | h2y
    · exact hle2 hx hy hx0 hxy hy2
    · rcases le_total_r two_isReal hx with h2x | hx2
      · rw [sqImg_eq_LSeg_2_3 hx hy h2x hxy.1 hy3]
        exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 hx) (sqPt_mem_TOP_REAL_2 hy)
          (sqPt_ne_of_lt hx hy hx0 hxy (le_trans_r hy three_isReal four_isReal hy3 three_lt_four.1)
            (Or.inr (lt_of_le_of_lt_r hy three_isReal four_isReal hy3 three_lt_four)))
      · by_cases hx_eq : x = CARD_1.num2
        · rw [sqImg_eq_LSeg_2_3 hx hy (by rw [hx_eq]; exact XXREAL_0.le_refl (realE two_isReal)) hxy.1 hy3]
          exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 hx) (sqPt_mem_TOP_REAL_2 hy)
            (sqPt_ne_of_lt hx hy hx0 hxy (le_trans_r hy three_isReal four_isReal hy3 three_lt_four.1)
              (Or.inr (lt_of_le_of_lt_r hy three_isReal four_isReal hy3 three_lt_four)))
        · by_cases hy_eq : y = CARD_1.num2
          · exact hle2 hx hy hx0 hxy (by rw [hy_eq]; exact XXREAL_0.le_refl (realE two_isReal))
          · refine sqImg_glue_arc hx two_isReal hy hx0 hx2 h2y
              (le_trans_r hy three_isReal four_isReal hy3 three_lt_four.1)
              (Or.inr (lt_of_le_of_lt_r hy three_isReal four_isReal hy3 three_lt_four))
              (hle2 hx two_isReal hx0 ⟨hx2, hx_eq⟩ (XXREAL_0.le_refl (realE two_isReal))) ?_
            rw [sqImg_eq_LSeg_2_3 two_isReal hy (XXREAL_0.le_refl (realE two_isReal)) h2y hy3]
            exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 two_isReal) (sqPt_mem_TOP_REAL_2 hy)
              (sqPt_ne_of_lt two_isReal hy (le_trans_r zero_isReal one_isReal two_isReal zero_lt_one.1 one_lt_two.1)
                ⟨h2y, fun h => hy_eq h.symm⟩ (le_trans_r hy three_isReal four_isReal hy3 three_lt_four.1)
                (Or.inl (lt_trans_r zero_isReal one_isReal two_isReal zero_lt_one one_lt_two)))
  rcases le_total_r hb three_isReal with hb3 | h3b
  · exact hle3 ha hb ha0 hab hb3
  · rcases le_total_r three_isReal ha with h3a | ha3
    · rw [sqImg_eq_LSeg_3_4 ha hb h3a hab.1]
      exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 ha) (sqPt_mem_TOP_REAL_2 hb)
        (sqPt_ne_of_lt ha hb ha0 hab hb4 hnotloop)
    · by_cases ha_eq : a = CARD_1.num3
      · rw [sqImg_eq_LSeg_3_4 ha hb (by rw [ha_eq]; exact XXREAL_0.le_refl (realE three_isReal)) hab.1]
        exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 ha) (sqPt_mem_TOP_REAL_2 hb)
          (sqPt_ne_of_lt ha hb ha0 hab hb4 hnotloop)
      · by_cases hb_eq : b = CARD_1.num3
        · exact hle3 ha hb ha0 hab (by rw [hb_eq]; exact XXREAL_0.le_refl (realE three_isReal))
        · refine sqImg_glue_arc ha three_isReal hb ha0 ha3 h3b hb4 hnotloop
            (hle3 ha three_isReal ha0 ⟨ha3, ha_eq⟩ (XXREAL_0.le_refl (realE three_isReal))) ?_
          rw [sqImg_eq_LSeg_3_4 three_isReal hb (XXREAL_0.le_refl (realE three_isReal)) h3b]
          exact TOPREAL1.th9 EUCLID.two_isNatural (sqPt_mem_TOP_REAL_2 three_isReal) (sqPt_mem_TOP_REAL_2 hb)
            (sqPt_ne_of_lt three_isReal hb
              (le_trans_r zero_isReal two_isReal three_isReal
                (le_trans_r zero_isReal one_isReal two_isReal zero_lt_one.1 one_lt_two.1) two_lt_three.1)
              ⟨h3b, fun h => hb_eq h.symm⟩ hb4
              (Or.inl (lt_trans_r zero_isReal two_isReal three_isReal
                (lt_trans_r zero_isReal one_isReal two_isReal zero_lt_one one_lt_two) two_lt_three)))

private theorem mem_unit_square_exists_param {p : TarskiSet.{u}}
    (hp : p ∈ TOPREAL1.R2_unit_square.{u}) :
    ∃ t, XREAL_0.isReal t ∧ (∅ : TarskiSet.{u}) ≤ᵉ t ∧ t <ᵉ num4 ∧ p = sqPt t := by
  rw [← sqImg_0_4_eq, mem_sqImg] at hp
  obtain ⟨t, ht, ht0, ht4, rfl⟩ := hp
  by_cases ht_eq : t = num4
  · refine ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal),
      lt_trans_r zero_isReal three_isReal four_isReal
        (lt_trans_r zero_isReal one_isReal three_isReal zero_lt_one
          (lt_trans_r one_isReal two_isReal three_isReal one_lt_two two_lt_three)) three_lt_four, ?_⟩
    rw [ht_eq, sqPt_4, sqPt_0]
  · exact ⟨t, ht, ht0, ⟨ht4, ht_eq⟩, rfl⟩

/-! ## `Th1`: Two-Arc Decomposition of `R^2-unit_square` -/

private theorem th1_ordered {t1 t2 : TarskiSet.{u}}
    (ht1 : XREAL_0.isReal t1) (ht2 : XREAL_0.isReal t2)
    (ht1_0 : (∅ : TarskiSet.{u}) ≤ᵉ t1) (ht12 : t1 <ᵉ t2) (ht2_4 : t2 <ᵉ num4) :
    ∃ P1 P2 : TarskiSet.{u},
      P1 ≠ (∅ : TarskiSet.{u}) ∧ P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      P2 ≠ (∅ : TarskiSet.{u}) ∧ P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P1 (sqPt t1) (sqPt t2) ∧
      TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 (sqPt t1) (sqPt t2) ∧
      TOPREAL1.R2_unit_square.{u} = P1 ∪ P2 ∧
      P1 ∩ P2 = TARSKI.upair (sqPt t1) (sqPt t2) := by
  have ht2_0 := le_trans_r zero_isReal ht1 ht2 ht1_0 ht12.1
  have ht2_pos : (∅ : TarskiSet.{u}) <ᵉ t2 := lt_of_le_of_lt_r zero_isReal ht1 ht2 ht1_0 ht12
  let P1 := sqImg t1 t2
  have hP1_arc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P1 (sqPt t1) (sqPt t2) :=
    sqImg_isAnArcOf ht1 ht2 ht1_0 ht12 ht2_4.1 (Or.inr ht2_4)
  have hP1_ne : P1 ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (TOPREAL1.th1 hP1_arc).1
  by_cases ht1_z : t1 = (∅ : TarskiSet.{u})
  · let P2 := sqImg t2 num4
    have hP2_arc' : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 (sqPt t2) (sqPt num4) :=
      sqImg_isAnArcOf ht2 four_isReal ht2_0 ht2_4 (XXREAL_0.le_refl (realE four_isReal)) (Or.inl ht2_pos)
    have hP2_arc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 (sqPt t1) (sqPt t2) := by
      rw [ht1_z, sqPt_0, ← sqPt_4]; exact isAnArcOf_symm hP2_arc'
    have hP2_ne : P2 ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (TOPREAL1.th1 hP2_arc).1
    refine ⟨P1, P2, hP1_ne, sqImg_sub_carrier _ _, hP2_ne, sqImg_sub_carrier _ _, hP1_arc, hP2_arc, ?_, ?_⟩
    · rw [← sqImg_0_4_eq, ← ht1_z]
      exact (sqImg_union ht1 ht2 four_isReal ht12.1 ht2_4.1).symm
    · apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, mem_sqImg, mem_sqImg, TARSKI.def2]
      constructor
      · rintro ⟨⟨s, hs, ht1s, hst2, rfl⟩, ⟨t, ht, ht2t, ht4, heq⟩⟩
        have hs0 := le_trans_r zero_isReal ht1 hs ht1_0 ht1s
        have hs4 := le_trans_r hs ht2 four_isReal hst2 ht2_4.1
        have ht0 := le_trans_r zero_isReal ht2 ht ht2_0 ht2t
        rcases sqPt_eq_zero_of_eq hs ht hs0 hs4 ht0 ht4 heq with rfl | ⟨hs_z, _⟩ | ⟨hs_4, _⟩
        · right; rw [XXREAL_0.th1 (realE hs) (realE ht2) hst2 ht2t]
        · left; rw [hs_z, ht1_z]
        · exfalso; exact (lt_of_le_of_lt_r hs ht2 four_isReal hst2 ht2_4).2 hs_4
      · rintro (rfl | rfl)
        · exact ⟨⟨t1, ht1, XXREAL_0.le_refl (realE ht1), ht12.1, rfl⟩,
                 ⟨num4, four_isReal, ht2_4.1, XXREAL_0.le_refl (realE four_isReal), by rw [ht1_z, sqPt_0, sqPt_4]⟩⟩
        · exact ⟨⟨t2, ht2, ht12.1, XXREAL_0.le_refl (realE ht2), rfl⟩,
                 ⟨t2, ht2, XXREAL_0.le_refl (realE ht2), ht2_4.1, rfl⟩⟩
  · have ht1_pos : (∅ : TarskiSet.{u}) <ᵉ t1 := ⟨ht1_0, fun h => ht1_z h.symm⟩
    let P2a := sqImg t2 num4
    let P2b := sqImg (∅ : TarskiSet.{u}) t1
    let P2 := P2a ∪ P2b
    have hP2a_arc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2a (sqPt t2) (sqPt num4) :=
      sqImg_isAnArcOf ht2 four_isReal ht2_0 ht2_4 (XXREAL_0.le_refl (realE four_isReal)) (Or.inl ht2_pos)
    have hP2b_arc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2b (sqPt (∅ : TarskiSet.{u})) (sqPt t1) :=
      sqImg_isAnArcOf zero_isReal ht1 (XXREAL_0.le_refl (realE zero_isReal)) ht1_pos
        (le_trans_r ht1 ht2 four_isReal ht12.1 ht2_4.1) (Or.inr (lt_trans_r ht1 ht2 four_isReal ht12 ht2_4))
    have hP2ab_inter : P2a ∩ P2b = TARSKI.singleton (sqPt (∅ : TarskiSet.{u})) := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, mem_sqImg, mem_sqImg, TARSKI.def1]
      constructor
      · rintro ⟨⟨s, hs, ht2s, hs4, rfl⟩, ⟨t, ht, ht0, htt1, heq⟩⟩
        have hs0 := le_trans_r zero_isReal ht2 hs ht2_0 ht2s
        have ht4 := le_trans_r ht ht1 four_isReal htt1 (le_trans_r ht1 ht2 four_isReal ht12.1 ht2_4.1)
        rcases sqPt_eq_zero_of_eq hs ht hs0 hs4 ht0 ht4 heq with rfl | ⟨hs_z, ht_4⟩ | ⟨hs_4, _⟩
        · exfalso
          have hlt := lt_of_le_of_lt_r hs ht1 hs htt1 (lt_of_lt_of_le_r ht1 ht2 hs ht12 ht2s)
          exact hlt.2 rfl
        · exfalso
          have hlt := lt_of_le_of_lt_r ht ht1 four_isReal htt1 (lt_trans_r ht1 ht2 four_isReal ht12 ht2_4)
          exact hlt.2 ht_4
        · rw [hs_4, sqPt_4, sqPt_0]
      · intro rfl
        exact ⟨⟨num4, four_isReal, ht2_4.1, XXREAL_0.le_refl (realE four_isReal), by rw [sqPt_0, sqPt_4]⟩,
               ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal), ht1_0, rfl⟩⟩
    have hP2_arc' : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 (sqPt t2) (sqPt t1) := by
      rw [sqPt_4, ← sqPt_0] at hP2a_arc
      exact TOPREAL1.th2 (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural)
        (TOPREAL1.TOP_REAL_isT2 EUCLID.two_isNatural)
        (sqImg_sub_carrier _ _) (sqImg_sub_carrier _ _) hP2a_arc hP2b_arc hP2ab_inter
    have hP2_arc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 (sqPt t1) (sqPt t2) :=
      isAnArcOf_symm hP2_arc'
    have hP2_sub : P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier := fun x hx => by
      rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
      · exact sqImg_sub_carrier _ _ x h
      · exact sqImg_sub_carrier _ _ x h
    have hP2_ne : P2 ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem (TOPREAL1.th1 hP2_arc).1
    refine ⟨P1, P2, hP1_ne, sqImg_sub_carrier _ _, hP2_ne, hP2_sub, hP1_arc, hP2_arc, ?_, ?_⟩
    · rw [← sqImg_0_4_eq]
      have h02 := sqImg_union zero_isReal ht1 ht2 ht1_0 ht12.1
      have h04 := sqImg_union zero_isReal ht2 four_isReal ht2_0 ht2_4.1
      rw [← h04, ← h02]
      apply TARSKI.extensionality; intro x
      dsimp only [P1, P2, P2a, P2b]
      simp only [XBOOLE_0.def3]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | (h | h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
    · apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def3, mem_sqImg, mem_sqImg, mem_sqImg, TARSKI.def2]
      constructor
      · rintro ⟨⟨s, hs, ht1s, hst2, rfl⟩, ⟨t, ht, ht2t, ht4, heq⟩ | ⟨t, ht, ht0, htt1, heq⟩⟩
        · have hs0 := le_trans_r zero_isReal ht1 hs ht1_0 ht1s
          have hs4 := le_trans_r hs ht2 four_isReal hst2 ht2_4.1
          have ht0 := le_trans_r zero_isReal ht2 ht ht2_0 ht2t
          rcases sqPt_eq_zero_of_eq hs ht hs0 hs4 ht0 ht4 heq with rfl | ⟨hs_z, _⟩ | ⟨hs_4, _⟩
          · right; rw [XXREAL_0.th1 (realE hs) (realE ht2) hst2 ht2t]
          · exfalso; exact (lt_of_lt_of_le_r zero_isReal ht1 hs ht1_pos ht1s).2 hs_z.symm
          · exfalso; exact (lt_of_le_of_lt_r hs ht2 four_isReal hst2 ht2_4).2 hs_4
        · have hs0 := le_trans_r zero_isReal ht1 hs ht1_0 ht1s
          have hs4 := le_trans_r hs ht2 four_isReal hst2 ht2_4.1
          have ht4 := le_trans_r ht ht1 four_isReal htt1 (le_trans_r ht1 ht2 four_isReal ht12.1 ht2_4.1)
          rcases sqPt_eq_zero_of_eq hs ht hs0 hs4 ht0 ht4 heq with rfl | ⟨hs_z, _⟩ | ⟨hs_4, _⟩
          · left; rw [XXREAL_0.th1 (realE hs) (realE ht1) htt1 ht1s]
          · exfalso; exact (lt_of_lt_of_le_r zero_isReal ht1 hs ht1_pos ht1s).2 hs_z.symm
          · exfalso; exact (lt_of_le_of_lt_r hs ht2 four_isReal hst2 ht2_4).2 hs_4
      · rintro (rfl | rfl)
        · exact ⟨⟨t1, ht1, XXREAL_0.le_refl (realE ht1), ht12.1, rfl⟩,
                 Or.inr ⟨t1, ht1, ht1_0, XXREAL_0.le_refl (realE ht1), rfl⟩⟩
        · exact ⟨⟨t2, ht2, ht12.1, XXREAL_0.le_refl (realE ht2), rfl⟩,
                 Or.inl ⟨t2, ht2, XXREAL_0.le_refl (realE ht2), ht2_4.1, rfl⟩⟩

/-- `TOPREAL2:1` (`Th1`): any two distinct points `p1 ≠ p2` on `R^2-unit_square` split it
    into two non-empty arcs `P1, P2` from `p1` to `p2` with `R^2-unit_square = P1 ∪ P2`
    and `P1 ∩ P2 = {p1, p2}`. -/
theorem th1 {p1 p2 : TarskiSet.{u}}
    (hne : p1 ≠ p2)
    (hp1 : p1 ∈ TOPREAL1.R2_unit_square.{u})
    (hp2 : p2 ∈ TOPREAL1.R2_unit_square.{u}) :
    ∃ P1 P2 : TarskiSet.{u},
      P1 ≠ (∅ : TarskiSet.{u}) ∧ P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      P2 ≠ (∅ : TarskiSet.{u}) ∧ P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
      TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P1 p1 p2 ∧
      TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 p1 p2 ∧
      TOPREAL1.R2_unit_square.{u} = P1 ∪ P2 ∧
      P1 ∩ P2 = TARSKI.upair p1 p2 := by
  obtain ⟨t1, ht1, ht1_0, ht1_4, rfl⟩ := mem_unit_square_exists_param hp1
  obtain ⟨t2, ht2, ht2_0, ht2_4, rfl⟩ := mem_unit_square_exists_param hp2
  have htne : t1 ≠ t2 := fun h => hne (congrArg sqPt h)
  rcases le_total_r ht1 ht2 with hle | hge
  · exact th1_ordered ht1 ht2 ht1_0 ⟨hle, htne⟩ ht2_4
  · obtain ⟨P1, P2, h1ne, h1sub, h2ne, h2sub, h1arc, h2arc, hun, hint⟩ :=
      th1_ordered ht2 ht1 ht2_0 ⟨hge, fun h => htne h.symm⟩ ht1_4
    refine ⟨P1, P2, h1ne, h1sub, h2ne, h2sub, isAnArcOf_symm h1arc, isAnArcOf_symm h2arc, hun, ?_⟩
    rw [hint]; exact TARSKI.extensionality fun x => by simp only [TARSKI.def2]; exact Or.comm


/-! ## `Th2`–`Th3`, `Def1` (`being_simple_closed_curve`), Clusters, and `Th4`–`Th6` -/

private theorem I01_isCompact : COMPTS_1.isCompact BORSUK_1.I01.{u} := by
  rw [← TOPMETR.th20]
  exact HEINE.th4 zero_isReal one_isReal XREAL_0.lm8

private theorem arc_isCompactSubset {T : PRE_TOPC.TopStruct.{u}} {P p1 p2 : TarskiSet.{u}}
    (hP : P ⊆ T.carrier) (harc : TOPREAL1.isAnArcOf T P p1 p2) :
    COMPTS_1.isCompactSubset T P := by
  obtain ⟨f, hfn, hhom, _, _⟩ := harc
  rw [COMPTS_1.th3 hP]
  exact COMPTS_1.th14 hfn hhom.2.1 hhom.2.2.1 I01_isCompact hhom.2.2.2.2.1

/-- `TOPREAL2:2` (`Th2`): `R^2-unit_square` is a compact subset of `TOP-REAL 2`. -/
theorem th2 :
    COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct TOPREAL1.R2_unit_square.{u} := by
  have hp00 : EUCLID.point2 (∅ : TarskiSet.{u}) ∅ ∈ TOPREAL1.R2_unit_square.{u} := by
    rw [← sqImg_0_4_eq, mem_sqImg]
    exact ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal),
      le_trans_r zero_isReal three_isReal four_isReal
        (le_trans_r zero_isReal one_isReal three_isReal zero_lt_one.1
          (le_trans_r one_isReal two_isReal three_isReal one_lt_two.1 two_lt_three.1)) three_lt_four.1,
      sqPt_0.symm⟩
  have hp11 : EUCLID.point2 (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one ∈ TOPREAL1.R2_unit_square.{u} := by
    rw [← sqImg_0_4_eq, mem_sqImg]
    exact ⟨CARD_1.num2, two_isReal,
      le_trans_r zero_isReal one_isReal two_isReal zero_lt_one.1 one_lt_two.1,
      le_trans_r two_isReal three_isReal four_isReal two_lt_three.1 three_lt_four.1,
      sqPt_2.symm⟩
  have hne : EUCLID.point2 (∅ : TarskiSet.{u}) ∅ ≠ EUCLID.point2 FUNCT_3.one FUNCT_3.one := by
    intro h
    have hc := congrArg EUCLID.coord1 h
    rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1] at hc
    exact one_ne_zero hc.symm
  obtain ⟨P1, P2, _, hP1sub, _, hP2sub, hP1arc, hP2arc, hun, _⟩ := th1 hne hp00 hp11
  rw [hun]
  exact COMPTS_1.th10 (arc_isCompactSubset hP1sub hP1arc) (arc_isCompactSubset hP2sub hP2arc)

/-- `TOPREAL2:3` (`Th3`): a homeomorphism `f : (TOP-REAL 2)|Q → (TOP-REAL 2)|P` maps an arc
    `Q` from `q1` to `q2` to an arc `P` from `f.q1` to `f.q2`. -/
theorem th3 {Q P f q1 q2 p1 p2 : TarskiSet.{u}}
    (hQne : Q ≠ (∅ : TarskiSet.{u})) (_hPne : P ≠ (∅ : TarskiSet.{u}))
    (hfn : FUNCT_2.isFunctionOf f
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct Q).carrier
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct P).carrier)
    (hhom : TOPS_2.isHomeomorphism
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct Q)
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct P) f)
    (harc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct Q q1 q2)
    (hp1 : p1 = FUNCT_1.apply f q1) (hp2 : p2 = FUNCT_1.apply f q2) :
    TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P p1 p2 := by
  obtain ⟨g, hgfn, hghom, hg0, hg1⟩ := harc
  have hI01_ne : BORSUK_1.I01.{u}.carrier ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem BORSUK_1.zero01_mem_I01
  have hQcar_ne : (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct Q).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [PRE_TOPC.restrictTop_carrier]; exact hQne
  have hcomp := TOPS_2.th57 hI01_ne hQcar_ne hghom hhom
  have hgfun := FUNCT_2.functionOf_isFunction hgfn
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom g := hghom.2.1.symm ▸ BORSUK_1.zero01_mem_I01
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom g := hghom.2.1.symm ▸ BORSUK_1.one01_mem_I01
  refine ⟨RELAT_1.comp g f, hcomp.1, hcomp, ?_, ?_⟩
  · rw [FUNCT_1.th13 hgfun.2 hffun.2 h0dom, hg0, hp1]
  · rw [FUNCT_1.th13 hgfun.2 hffun.2 h1dom, hg1, hp2]

/-- `TOPREAL2:def 1` (`Def1`): a subset `P` of `TOP-REAL 2` is `being_simple_closed_curve`
    if `(TOP-REAL 2)|R^2-unit_square` is homeomorphic to `(TOP-REAL 2)|P`. -/
def isBeingSimpleClosedCurve (P : TarskiSet.{u}) : Prop :=
  P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
  ∃ f : TarskiSet.{u},
    FUNCT_2.isFunctionOf f
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct TOPREAL1.R2_unit_square.{u}).carrier
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct P).carrier ∧
    TOPS_2.isHomeomorphism
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct TOPREAL1.R2_unit_square.{u})
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct P) f

/-- Mizar mode `Simple_closed_curve` — a `being_simple_closed_curve` subset of `TOP-REAL 2`. -/
abbrev Simple_closed_curve (P : TarskiSet.{u}) : Prop := isBeingSimpleClosedCurve P

private theorem R2_unit_square_sub_carrier :
    TOPREAL1.R2_unit_square.{u} ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier := by
  rw [← sqImg_0_4_eq]; exact sqImg_sub_carrier _ _

private theorem R2_unit_square_ne_empty :
    TOPREAL1.R2_unit_square.{u} ≠ (∅ : TarskiSet.{u}) := by
  apply ne_empty_of_mem (x := EUCLID.point2 (∅ : TarskiSet.{u}) ∅)
  rw [← sqImg_0_4_eq, mem_sqImg]
  exact ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal),
    le_trans_r zero_isReal three_isReal four_isReal
      (le_trans_r zero_isReal one_isReal three_isReal zero_lt_one.1
        (le_trans_r one_isReal two_isReal three_isReal one_lt_two.1 two_lt_three.1)) three_lt_four.1,
    sqPt_0.symm⟩

private theorem id_isHomeomorphism (T : PRE_TOPC.TopStruct.{u}) :
    TOPS_2.isHomeomorphism T T (RELAT_1.id T.carrier) := by
  have hid_fun : FUNCT_1.isFunction (RELAT_1.id T.carrier) := FUNCT_1.id_isFunction T.carrier
  have hdom : RELAT_1.dom (RELAT_1.id T.carrier) = T.carrier := RELAT_1.th45.1
  have hrng : RELAT_1.rng (RELAT_1.id T.carrier) = T.carrier := RELAT_1.th45.2
  have hfn : FUNCT_2.isFunctionOf (RELAT_1.id T.carrier) T.carrier T.carrier :=
    FUNCT_2.functionOf_of hid_fun hdom (by rw [hrng])
  have hinj : FUNCT_1.isOneToOne (RELAT_1.id T.carrier) := by
    intro x1 x2 hx1 hx2 heq
    rw [hdom] at hx1 hx2
    rwa [FUNCT_1.th18 hx1, FUNCT_1.th18 hx2] at heq
  rw [TOPS_2.th58 hfn]
  refine ⟨hdom, hrng, hinj, fun P hP => ?_⟩
  have him : RELAT_1.image (RELAT_1.id T.carrier) P = P := by
    apply TARSKI.extensionality; intro y
    rw [RELAT_1.th110]
    constructor
    · rintro ⟨x, _, hxy, hxP⟩
      have ⟨_, hxeq⟩ := (RELAT_1.def10 T.carrier x y).mp hxy
      rwa [← hxeq]
    · intro hyP
      exact ⟨y, hdom.symm ▸ hP y hyP, (RELAT_1.def10 T.carrier y y).mpr ⟨hP y hyP, rfl⟩, hyP⟩
  rw [him]

/-- Cluster registration: `R^2-unit_square` is `being_simple_closed_curve`. -/
theorem R2_unit_square_isBeingSimpleClosedCurve :
    isBeingSimpleClosedCurve TOPREAL1.R2_unit_square.{u} := by
  let S := PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct TOPREAL1.R2_unit_square.{u}
  have hhom := id_isHomeomorphism S
  exact ⟨R2_unit_square_sub_carrier, RELAT_1.id S.carrier, hhom.1, hhom⟩

/-- Cluster registration: existence of a non-empty `being_simple_closed_curve` subset of `TOP-REAL 2`. -/
theorem being_simple_closed_curve_exists :
    ∃ P : TarskiSet.{u}, isBeingSimpleClosedCurve P ∧ P ≠ (∅ : TarskiSet.{u}) :=
  ⟨TOPREAL1.R2_unit_square.{u}, R2_unit_square_isBeingSimpleClosedCurve, R2_unit_square_ne_empty⟩

/-- Cluster registration: every `being_simple_closed_curve` subset of `TOP-REAL 2` is non-empty and compact. -/
theorem being_simple_closed_curve_nonempty_compact {P : TarskiSet.{u}}
    (hP : isBeingSimpleClosedCurve P) :
    P ≠ (∅ : TarskiSet.{u}) ∧ COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct P := by
  obtain ⟨hPsub, f, hfn, hhom⟩ := hP
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hne : P ≠ (∅ : TarskiSet.{u}) := by
    have hp0 : EUCLID.point2 (∅ : TarskiSet.{u}) ∅ ∈ RELAT_1.dom f := by
      rw [hhom.2.1, PRE_TOPC.restrictTop_carrier, ← sqImg_0_4_eq, mem_sqImg]
      exact ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal),
        le_trans_r zero_isReal three_isReal four_isReal
          (le_trans_r zero_isReal one_isReal three_isReal zero_lt_one.1
            (le_trans_r one_isReal two_isReal three_isReal one_lt_two.1 two_lt_three.1)) three_lt_four.1,
        sqPt_0.symm⟩
    have hmem : FUNCT_1.apply f (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) ∈ P := by
      have : FUNCT_1.apply f (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) ∈
          (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct P).carrier := by
        rw [← hhom.2.2.1]
        exact (FUNCT_1.def3 hffun.2).mpr ⟨_, hp0, rfl⟩
      rwa [PRE_TOPC.restrictTop_carrier] at this
    exact ne_empty_of_mem hmem
  have hsq_comp : COMPTS_1.isCompact
      (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct TOPREAL1.R2_unit_square.{u}) :=
    (COMPTS_1.th3 R2_unit_square_sub_carrier).mp th2
  have hP_comp : COMPTS_1.isCompactSubset TOPREAL1.TOP_REAL_2.{u}.toTopStruct P := by
    rw [COMPTS_1.th3 hPsub]
    exact COMPTS_1.th14 hfn hhom.2.1 hhom.2.2.1 hsq_comp hhom.2.2.2.2.1
  exact ⟨hne, hP_comp⟩

/-- `TOPREAL2:4` (`Th4`): every simple closed curve in `TOP-REAL 2` has at least two distinct points. -/
theorem th4 {P : TarskiSet.{u}} (_hPne : P ≠ (∅ : TarskiSet.{u}))
    (hP : isBeingSimpleClosedCurve P) :
    ∃ p1 p2 : TarskiSet.{u}, p1 ≠ p2 ∧ p1 ∈ P ∧ p2 ∈ P := by
  obtain ⟨_, f, hfn, hhom⟩ := hP
  have hffun := FUNCT_2.functionOf_isFunction hfn
  let q1 := EUCLID.point2 (∅ : TarskiSet.{u}) ∅
  let q2 := EUCLID.point2 (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one
  have hq1_dom : q1 ∈ RELAT_1.dom f := by
    rw [hhom.2.1, PRE_TOPC.restrictTop_carrier, ← sqImg_0_4_eq, mem_sqImg]
    exact ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal),
      le_trans_r zero_isReal three_isReal four_isReal
        (le_trans_r zero_isReal one_isReal three_isReal zero_lt_one.1
          (le_trans_r one_isReal two_isReal three_isReal one_lt_two.1 two_lt_three.1)) three_lt_four.1,
      sqPt_0.symm⟩
  have hq2_dom : q2 ∈ RELAT_1.dom f := by
    rw [hhom.2.1, PRE_TOPC.restrictTop_carrier, ← sqImg_0_4_eq, mem_sqImg]
    exact ⟨CARD_1.num2, two_isReal,
      le_trans_r zero_isReal one_isReal two_isReal zero_lt_one.1 one_lt_two.1,
      le_trans_r two_isReal three_isReal four_isReal two_lt_three.1 three_lt_four.1,
      sqPt_2.symm⟩
  have hqne : q1 ≠ q2 := by
    intro h
    have hc := congrArg EUCLID.coord1 h
    rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1] at hc
    exact one_ne_zero hc.symm
  refine ⟨FUNCT_1.apply f q1, FUNCT_1.apply f q2, ?_, ?_, ?_⟩
  · intro heq; exact hqne (hhom.2.2.2.1 q1 q2 hq1_dom hq2_dom heq)
  · have h : FUNCT_1.apply f q1 ∈ (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct P).carrier := by
      rw [← hhom.2.2.1]; exact (FUNCT_1.def3 hffun.2).mpr ⟨q1, hq1_dom, rfl⟩
    rwa [PRE_TOPC.restrictTop_carrier] at h
  · have h : FUNCT_1.apply f q2 ∈ (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct P).carrier := by
      rw [← hhom.2.2.1]; exact (FUNCT_1.def3 hffun.2).mpr ⟨q2, hq2_dom, rfl⟩
    rwa [PRE_TOPC.restrictTop_carrier] at h

/-! ## Subspace Homeomorphism Restriction & Two-Arc Pasting for `Th5`–`Th6` -/

private theorem restrictTop_isT2 {T : PRE_TOPC.TopStruct.{u}} (hT2 : PRE_TOPC.isT2 T)
    {P : TarskiSet.{u}} (hP : P ⊆ T.carrier) :
    PRE_TOPC.isT2 (PRE_TOPC.restrictTop T P) := by
  intro p q hp hq hpq
  have hcar : (PRE_TOPC.restrictTop T P).carrier = P := PRE_TOPC.restrictTop_carrier T P
  have hp' : p ∈ P := by
    rcases hp with ⟨h0, hp0⟩ | ⟨_, hm⟩
    · rcases hq with ⟨_, hq0⟩ | ⟨_, hm'⟩
      · exact False.elim (hpq (TARSKI.extensionality fun x =>
          ⟨fun h => False.elim (hp0 ⟨x, h⟩), fun h => False.elim (hq0 ⟨x, h⟩)⟩))
      · exact False.elim (h0 ⟨q, hm'⟩)
    · exact hcar ▸ hm
  have hq' : q ∈ P := by
    rcases hq with ⟨h0, _⟩ | ⟨_, hm⟩
    · exact False.elim (h0 ⟨p, hcar.symm ▸ hp'⟩)
    · exact hcar ▸ hm
  have hsub := PRE_TOPC.restrictTop_isSubSpace hP
  obtain ⟨G1, G2, hG1sub, hG2sub, hG1op, hG2op, hpG1, hqG2, hdisj⟩ :=
    hT2 p q (mem_elem (hP p hp')) (mem_elem (hP q hq')) hpq
  have h1sub : G1 ∩ P ⊆ (PRE_TOPC.restrictTop T P).carrier := fun x hx => by
    rw [PRE_TOPC.restrictTop_carrier]; exact ((XBOOLE_0.def4 _ _ x).mp hx).2
  have h2sub : G2 ∩ P ⊆ (PRE_TOPC.restrictTop T P).carrier := fun x hx => by
    rw [PRE_TOPC.restrictTop_carrier]; exact ((XBOOLE_0.def4 _ _ x).mp hx).2
  refine ⟨G1 ∩ P, G2 ∩ P, h1sub, h2sub,
    (hsub.2 (G1 ∩ P) h1sub).mpr ⟨G1, hG1sub, hG1op, by rw [PRE_TOPC.restrictTop_carrier]⟩,
    (hsub.2 (G2 ∩ P) h2sub).mpr ⟨G2, hG2sub, hG2op, by rw [PRE_TOPC.restrictTop_carrier]⟩,
    (XBOOLE_0.def4 _ _ p).mpr ⟨hpG1, hp'⟩, (XBOOLE_0.def4 _ _ q).mpr ⟨hqG2, hq'⟩, ?_⟩
  apply TARSKI.extensionality; intro x
  simp only [XBOOLE_0.def4]
  constructor
  · rintro ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
    have : x ∈ G1 ∩ G2 := (XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx2⟩
    rwa [hdisj] at this
  · intro hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)

private theorem restrictTop_closed_iff {T : PRE_TOPC.TopStruct.{u}} {A C : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hC : C ⊆ A) :
    PRE_TOPC.isClosed (PRE_TOPC.restrictTop T A) C ↔
      ∃ F : TarskiSet.{u}, F ⊆ T.carrier ∧ PRE_TOPC.isClosed T F ∧ C = F ∩ A := by
  have hsub := PRE_TOPC.restrictTop_isSubSpace hA
  have hcar : (PRE_TOPC.restrictTop T A).carrier = A := PRE_TOPC.restrictTop_carrier T A
  have h := PRE_TOPC.th13 hsub (show C ⊆ (PRE_TOPC.restrictTop T A).carrier from hcar.symm ▸ hC)
  rw [hcar] at h
  rw [h]
  exact ⟨fun ⟨F, hF1, hF2, hFeq⟩ => ⟨F, hF1, hF2, hFeq.symm⟩,
         fun ⟨F, hF1, hF2, hFeq⟩ => ⟨F, hF1, hF2, hFeq.symm⟩⟩

private theorem isClosed_inter_T {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : PRE_TOPC.isClosed T A) (hB : PRE_TOPC.isClosed T B) :
    PRE_TOPC.isClosed T (A ∩ B) := by
  have hcompl : PRE_TOPC.compl T.toOneSorted (A ∩ B) =
      TARSKI.union (TARSKI.upair (PRE_TOPC.compl T.toOneSorted A) (PRE_TOPC.compl T.toOneSorted B)) := by
    apply TARSKI.extensionality; intro x
    rw [PRE_TOPC.compl, XBOOLE_0.sdiffSet_iff, XBOOLE_0.def4, TARSKI.def4]
    constructor
    · rintro ⟨hxT, hnot⟩
      by_cases hxA : x ∈ A
      · refine ⟨PRE_TOPC.compl T.toOneSorted B,
          (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxT, fun hxB => hnot ⟨hxA, hxB⟩⟩,
          (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
      · refine ⟨PRE_TOPC.compl T.toOneSorted A,
          (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxT, hxA⟩,
          (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
    · rintro ⟨Y, hxY, hY⟩
      rcases (TARSKI.def2 _ _ Y).mp hY with rfl | rfl
      · have ⟨hxT, hxnotA⟩ := (XBOOLE_0.sdiffSet_iff _ _ x).mp hxY
        exact ⟨hxT, fun ⟨hxA, _⟩ => hxnotA hxA⟩
      · have ⟨hxT, hxnotB⟩ := (XBOOLE_0.sdiffSet_iff _ _ x).mp hxY
        exact ⟨hxT, fun ⟨_, hxB⟩ => hxnotB hxB⟩
  show PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (A ∩ B))
  rw [hcompl]
  refine hT.2.1 _ (fun Y hY => ?_) (fun Y hY => ?_)
  · rcases (TARSKI.def2 _ _ Y).mp hY with rfl | rfl
    · exact (ZFMISC_1.def1 T.carrier _).mpr (fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1)
    · exact (ZFMISC_1.def1 T.carrier _).mpr (fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1)
  · rcases (TARSKI.def2 _ _ Y).mp hY with rfl | rfl
    · exact hA
    · exact hB

private theorem isClosed_union_T {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A B : TarskiSet.{u}} (hA : PRE_TOPC.isClosed T A) (hB : PRE_TOPC.isClosed T B) :
    PRE_TOPC.isClosed T (A ∪ B) := by
  have hcompl : PRE_TOPC.compl T.toOneSorted (A ∪ B) =
      PRE_TOPC.compl T.toOneSorted A ∩ PRE_TOPC.compl T.toOneSorted B := by
    apply TARSKI.extensionality; intro x
    rw [PRE_TOPC.compl, PRE_TOPC.compl, PRE_TOPC.compl, XBOOLE_0.def4,
        XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff, XBOOLE_0.sdiffSet_iff, XBOOLE_0.def3]
    exact ⟨fun ⟨hxT, hnot⟩ => ⟨⟨hxT, fun h => hnot (Or.inl h)⟩, ⟨hxT, fun h => hnot (Or.inr h)⟩⟩,
           fun ⟨⟨hxT, hna⟩, ⟨_, hnb⟩⟩ => ⟨hxT, fun h => h.elim hna hnb⟩⟩
  show PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (A ∪ B))
  rw [hcompl]
  exact hT.2.2 _ _
    (fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1)
    (fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1) hA hB

private theorem image_apply_iff {f A y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    y ∈ RELAT_1.image f A ↔ ∃ x, x ∈ RELAT_1.dom f ∧ x ∈ A ∧ y = FUNCT_1.apply f x := by
  rw [RELAT_1.th110]
  constructor
  · rintro ⟨x, _, hxy, hxA⟩
    have ⟨hxd, hy⟩ := (FUNCT_1.th1 hf.2).mp hxy
    exact ⟨x, hxd, hxA, hy⟩
  · rintro ⟨x, hxd, hxA, rfl⟩
    exact ⟨x, hxd, (FUNCT_1.th1 hf.2).mpr ⟨hxd, rfl⟩, hxA⟩

private theorem invimage_apply_iff {f Y x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    x ∈ RELAT_1.invimage f Y ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ Y := by
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨y, hxy, hyY⟩
    have ⟨hxd, hy⟩ := (FUNCT_1.th1 hf.2).mp hxy
    exact ⟨hxd, hy ▸ hyY⟩
  · rintro ⟨hxd, hfxY⟩
    exact ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.2).mpr ⟨hxd, rfl⟩, hfxY⟩

private theorem image_inter_inj {f A B : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hinj : FUNCT_1.isOneToOne f) :
    RELAT_1.image f (A ∩ B) = RELAT_1.image f A ∩ RELAT_1.image f B := by
  apply TARSKI.extensionality; intro y
  rw [XBOOLE_0.def4, image_apply_iff hf, image_apply_iff hf, image_apply_iff hf]
  constructor
  · rintro ⟨x, hxd, hxAB, rfl⟩
    have ⟨hxA, hxB⟩ := (XBOOLE_0.def4 _ _ x).mp hxAB
    exact ⟨⟨x, hxd, hxA, rfl⟩, ⟨x, hxd, hxB, rfl⟩⟩
  · rintro ⟨⟨x1, hx1d, hx1A, rfl⟩, ⟨x2, hx2d, hx2B, heq⟩⟩
    have hx12 := hinj x1 x2 hx1d hx2d heq
    rw [← hx12] at hx2B
    exact ⟨x1, hx1d, (XBOOLE_0.def4 _ _ x1).mpr ⟨hx1A, hx2B⟩, rfl⟩

private theorem homeo_restrict_sub {T : PRE_TOPC.TopStruct.{u}} {A B Q h : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) (hQ : Q ⊆ A)
    (hfn : FUNCT_2.isFunctionOf h (PRE_TOPC.restrictTop T A).carrier (PRE_TOPC.restrictTop T B).carrier)
    (hhom : TOPS_2.isHomeomorphism (PRE_TOPC.restrictTop T A) (PRE_TOPC.restrictTop T B) h) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict h Q)
      (PRE_TOPC.restrictTop T Q).carrier (PRE_TOPC.restrictTop T (RELAT_1.image h Q)).carrier ∧
    TOPS_2.isHomeomorphism (PRE_TOPC.restrictTop T Q) (PRE_TOPC.restrictTop T (RELAT_1.image h Q))
      (RELAT_1.restrict h Q) := by
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hdom_h : RELAT_1.dom h = A := by rw [hhom.2.1, PRE_TOPC.restrictTop_carrier]
  have hrng_h : RELAT_1.rng h = B := by rw [hhom.2.2.1, PRE_TOPC.restrictTop_carrier]
  have hinj_h : FUNCT_1.isOneToOne h := hhom.2.2.2.1
  have hr_fun : FUNCT_1.isFunction (RELAT_1.restrict h Q) := FUNCT_1.restrict_isFunction hfun
  have hr_dom : RELAT_1.dom (RELAT_1.restrict h Q) = Q := by
    rw [RELAT_1.th61, hdom_h, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hQ
  have hr_rng : RELAT_1.rng (RELAT_1.restrict h Q) = RELAT_1.image h Q := RELAT_1.th115
  have hImSubB : RELAT_1.image h Q ⊆ B := by
    intro y hy
    obtain ⟨x, hxd, _, rfl⟩ := (image_apply_iff hfun).mp hy
    rw [← hrng_h]; exact (FUNCT_1.def3 hfun.2).mpr ⟨x, hxd, rfl⟩
  have hImSubT : RELAT_1.image h Q ⊆ T.carrier := fun y hy => hB y (hImSubB y hy)
  have hQSubT : Q ⊆ T.carrier := fun x hx => hA x (hQ x hx)
  have hr_fn : FUNCT_2.isFunctionOf (RELAT_1.restrict h Q)
      (PRE_TOPC.restrictTop T Q).carrier (PRE_TOPC.restrictTop T (RELAT_1.image h Q)).carrier := by
    rw [PRE_TOPC.restrictTop_carrier, PRE_TOPC.restrictTop_carrier]
    exact FUNCT_2.functionOf_of hr_fun hr_dom (by rw [hr_rng])
  have hr_inj : FUNCT_1.isOneToOne (RELAT_1.restrict h Q) := by
    intro x1 x2 hx1 hx2 heq
    rw [FUNCT_1.th47 hfun.2 hx1, FUNCT_1.th47 hfun.2 hx2] at heq
    exact hinj_h x1 x2 (RELAT_1.th60 x1 hx1) (RELAT_1.th60 x2 hx2) heq
  have h58 := (TOPS_2.th58 hfn).mp hhom
  refine ⟨hr_fn, (TOPS_2.th58 hr_fn).mpr ⟨?_, ?_, hr_inj, ?_⟩⟩
  · rw [PRE_TOPC.restrictTop_carrier]; exact hr_dom
  · rw [PRE_TOPC.restrictTop_carrier]; exact hr_rng
  · intro C hC
    rw [PRE_TOPC.restrictTop_carrier] at hC
    have himC : RELAT_1.image (RELAT_1.restrict h Q) C = RELAT_1.image h C := by
      apply TARSKI.extensionality; intro y
      rw [image_apply_iff hr_fun, image_apply_iff hfun]
      constructor
      · rintro ⟨x, hxd, hxC, rfl⟩
        exact ⟨x, RELAT_1.th60 x hxd, hxC, FUNCT_1.th47 hfun.2 hxd⟩
      · rintro ⟨x, _, hxC, rfl⟩
        have hxd' : x ∈ RELAT_1.dom (RELAT_1.restrict h Q) := hr_dom.symm ▸ hC x hxC
        exact ⟨x, hxd', hxC, (FUNCT_1.th47 hfun.2 hxd').symm⟩
    rw [himC]
    have himC_sub : RELAT_1.image h C ⊆ RELAT_1.image h Q := RELAT_1.th123 hC
    rw [restrictTop_closed_iff hQSubT hC, restrictTop_closed_iff hImSubT himC_sub]
    constructor
    · rintro ⟨F, hFsub, hFcl, hCeq⟩
      have hFA_sub : F ∩ A ⊆ A := fun _ hx => ((XBOOLE_0.def4 _ _ _).mp hx).2
      have hFA_cl : PRE_TOPC.isClosed (PRE_TOPC.restrictTop T A) (F ∩ A) :=
        (restrictTop_closed_iff hA hFA_sub).mpr ⟨F, hFsub, hFcl, rfl⟩
      have hImFA_cl : PRE_TOPC.isClosed (PRE_TOPC.restrictTop T B) (RELAT_1.image h (F ∩ A)) :=
        (h58.2.2.2 (F ∩ A) (by rw [PRE_TOPC.restrictTop_carrier]; exact hFA_sub)).mp hFA_cl
      have hImFA_subB : RELAT_1.image h (F ∩ A) ⊆ B := fun y hy => by
        obtain ⟨x, hxd, _, rfl⟩ := (image_apply_iff hfun).mp hy
        rw [← hrng_h]; exact (FUNCT_1.def3 hfun.2).mpr ⟨x, hxd, rfl⟩
      obtain ⟨G, hGsub, hGcl, hGeq⟩ := (restrictTop_closed_iff hB hImFA_subB).mp hImFA_cl
      refine ⟨G, hGsub, hGcl, ?_⟩
      have hC_eq2 : C = (F ∩ A) ∩ Q := by
        rw [hCeq]; apply TARSKI.extensionality; intro x; simp only [XBOOLE_0.def4]
        exact ⟨fun ⟨hxF, hxQ⟩ => ⟨⟨hxF, hQ x hxQ⟩, hxQ⟩, fun ⟨⟨hxF, _⟩, hxQ⟩ => ⟨hxF, hxQ⟩⟩
      rw [hC_eq2, image_inter_inj hfun hinj_h, hGeq]
      apply TARSKI.extensionality; intro y; simp only [XBOOLE_0.def4]
      exact ⟨fun ⟨⟨hyG, _⟩, hyIm⟩ => ⟨hyG, hyIm⟩, fun ⟨hyG, hyIm⟩ => ⟨⟨hyG, hImSubB y hyIm⟩, hyIm⟩⟩
    · rintro ⟨G, hGsub, hGcl, hImCeq⟩
      have hGB_sub : G ∩ B ⊆ B := fun _ hy => ((XBOOLE_0.def4 _ _ _).mp hy).2
      have hGB_cl : PRE_TOPC.isClosed (PRE_TOPC.restrictTop T B) (G ∩ B) :=
        (restrictTop_closed_iff hB hGB_sub).mpr ⟨G, hGsub, hGcl, rfl⟩
      have hpre_sub : RELAT_1.invimage h (G ∩ B) ⊆ A := by
        intro x hx; exact hdom_h ▸ ((invimage_apply_iff hfun).mp hx).1
      have him_pre : RELAT_1.image h (RELAT_1.invimage h (G ∩ B)) = G ∩ B := by
        apply TARSKI.extensionality; intro y
        rw [image_apply_iff hfun]
        constructor
        · rintro ⟨x, _, hxpre, rfl⟩; exact ((invimage_apply_iff hfun).mp hxpre).2
        · intro hyGB
          have hyB : y ∈ RELAT_1.rng h := hrng_h.symm ▸ hGB_sub y hyGB
          obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hyB
          exact ⟨x, hxd, (invimage_apply_iff hfun).mpr ⟨hxd, hyGB⟩, rfl⟩
      have hpre_cl : PRE_TOPC.isClosed (PRE_TOPC.restrictTop T A) (RELAT_1.invimage h (G ∩ B)) :=
        (h58.2.2.2 _ (by rw [PRE_TOPC.restrictTop_carrier]; exact hpre_sub)).mpr (him_pre.symm ▸ hGB_cl)
      obtain ⟨F, hFsub, hFcl, hFeq⟩ := (restrictTop_closed_iff hA hpre_sub).mp hpre_cl
      refine ⟨F, hFsub, hFcl, ?_⟩
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4]
      constructor
      · intro hxC
        have hxQ : x ∈ Q := hC x hxC
        have hxd : x ∈ RELAT_1.dom h := hdom_h.symm ▸ hQ x hxQ
        have hfx : FUNCT_1.apply h x ∈ RELAT_1.image h C :=
          (image_apply_iff hfun).mpr ⟨x, hxd, hxC, rfl⟩
        rw [hImCeq] at hfx
        have hfxG : FUNCT_1.apply h x ∈ G := ((XBOOLE_0.def4 _ _ _).mp hfx).1
        have hfxB : FUNCT_1.apply h x ∈ B := hImSubB _ ((XBOOLE_0.def4 _ _ _).mp hfx).2
        have hxpre : x ∈ RELAT_1.invimage h (G ∩ B) :=
          (invimage_apply_iff hfun).mpr ⟨hxd, (XBOOLE_0.def4 _ _ _).mpr ⟨hfxG, hfxB⟩⟩
        rw [hFeq] at hxpre
        exact ⟨((XBOOLE_0.def4 _ _ x).mp hxpre).1, hxQ⟩
      · rintro ⟨hxF, hxQ⟩
        have hxFA : x ∈ F ∩ A := (XBOOLE_0.def4 _ _ x).mpr ⟨hxF, hQ x hxQ⟩
        rw [← hFeq] at hxFA
        have ⟨hxd, hfxGB⟩ := (invimage_apply_iff hfun).mp hxFA
        have hfxIm : FUNCT_1.apply h x ∈ RELAT_1.image h C := by
          rw [hImCeq]
          exact (XBOOLE_0.def4 _ _ _).mpr
            ⟨((XBOOLE_0.def4 _ _ _).mp hfxGB).1,
             (image_apply_iff hfun).mpr ⟨x, hxd, hxQ, rfl⟩⟩
        obtain ⟨x', hx'd, hx'C, heq⟩ := (image_apply_iff hfun).mp hfxIm
        rwa [hinj_h x x' hxd hx'd heq]

private theorem glue_two_arcs_homeo {T : PRE_TOPC.TopStruct.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    {Q Q1 Q2 P P1 P2 q1 q2 p1 p2 f1 f2 : TarskiSet.{u}}
    (hQsub : Q ⊆ T.carrier) (hPsub : P ⊆ T.carrier) (hPne : P ≠ (∅ : TarskiSet.{u}))
    (hQeq : Q = Q1 ∪ Q2) (hPeq : P = P1 ∪ P2)
    (hQint : Q1 ∩ Q2 = TARSKI.upair q1 q2) (hPint : P1 ∩ P2 = TARSKI.upair p1 p2)
    (hQ1comp : COMPTS_1.isCompactSubset T Q1) (hQ2comp : COMPTS_1.isCompactSubset T Q2)
    (hf1fn : FUNCT_2.isFunctionOf f1 (PRE_TOPC.restrictTop T Q1).carrier (PRE_TOPC.restrictTop T P1).carrier)
    (hf2fn : FUNCT_2.isFunctionOf f2 (PRE_TOPC.restrictTop T Q2).carrier (PRE_TOPC.restrictTop T P2).carrier)
    (hf1hom : TOPS_2.isHomeomorphism (PRE_TOPC.restrictTop T Q1) (PRE_TOPC.restrictTop T P1) f1)
    (hf2hom : TOPS_2.isHomeomorphism (PRE_TOPC.restrictTop T Q2) (PRE_TOPC.restrictTop T P2) f2)
    (h1q1 : FUNCT_1.apply f1 q1 = p1) (h1q2 : FUNCT_1.apply f1 q2 = p2)
    (h2q1 : FUNCT_1.apply f2 q1 = p1) (h2q2 : FUNCT_1.apply f2 q2 = p2) :
    FUNCT_2.isFunctionOf (FUNCT_4.override f1 f2)
      (PRE_TOPC.restrictTop T Q).carrier (PRE_TOPC.restrictTop T P).carrier ∧
    TOPS_2.isHomeomorphism (PRE_TOPC.restrictTop T Q) (PRE_TOPC.restrictTop T P)
      (FUNCT_4.override f1 f2) := by
  have hQ1sub : Q1 ⊆ T.carrier := fun x hx => hQsub x (hQeq ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
  have hQ2sub : Q2 ⊆ T.carrier := fun x hx => hQsub x (hQeq ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
  have hP1sub : P1 ⊆ T.carrier := fun x hx => hPsub x (hPeq ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
  have hP2sub : P2 ⊆ T.carrier := fun x hx => hPsub x (hPeq ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx))
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := by
    have : ∃ x, x ∈ P := Classical.byContradiction fun h => hPne (TARSKI.extensionality fun x =>
      ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩)
    obtain ⟨x, hx⟩ := this; exact ne_empty_of_mem (hPsub x hx)
  have hf1fun := FUNCT_2.functionOf_isFunction hf1fn
  have hf2fun := FUNCT_2.functionOf_isFunction hf2fn
  have hdom1 : RELAT_1.dom f1 = Q1 := by rw [hf1hom.2.1, PRE_TOPC.restrictTop_carrier]
  have hdom2 : RELAT_1.dom f2 = Q2 := by rw [hf2hom.2.1, PRE_TOPC.restrictTop_carrier]
  have hrng1 : RELAT_1.rng f1 = P1 := by rw [hf1hom.2.2.1, PRE_TOPC.restrictTop_carrier]
  have hrng2 : RELAT_1.rng f2 = P2 := by rw [hf2hom.2.2.1, PRE_TOPC.restrictTop_carrier]
  let f := FUNCT_4.override f1 f2
  have hffun : FUNCT_1.isFunction f := FUNCT_4.override_isFunction f1 f2
  have hfdom : RELAT_1.dom f = Q := by rw [(FUNCT_4.def1 f1 f2).2.1, hdom1, hdom2, hQeq]
  have hagree : ∀ x, x ∈ Q1 → x ∈ Q2 → FUNCT_1.apply f1 x = FUNCT_1.apply f2 x := by
    intro x hx1 hx2
    have hxin : x ∈ TARSKI.upair q1 q2 := hQint ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx1, hx2⟩
    rcases (TARSKI.def2 q1 q2 x).mp hxin with rfl | rfl
    · rw [h1q1, h2q1]
    · rw [h1q2, h2q2]
  have hf_on_1 : ∀ x, x ∈ Q1 → FUNCT_1.apply f x = FUNCT_1.apply f1 x := by
    intro x hx1
    by_cases hx2 : x ∈ Q2
    · rw [FUNCT_4.th13 (hdom2.symm ▸ hx2), hagree x hx1 hx2]
    · rw [FUNCT_4.th11 (by rw [hdom2]; exact hx2)]
  have hf_on_2 : ∀ x, x ∈ Q2 → FUNCT_1.apply f x = FUNCT_1.apply f2 x :=
    fun x hx2 => FUNCT_4.th13 (hdom2.symm ▸ hx2)
  have hfrng : RELAT_1.rng f = P := by
    apply TARSKI.extensionality; intro y
    rw [FUNCT_1.def3 hffun.2, hfdom, hQeq, hPeq, XBOOLE_0.def3]
    constructor
    · rintro ⟨x, hxQ, rfl⟩
      rcases (XBOOLE_0.def3 _ _ x).mp hxQ with hx1 | hx2
      · left; rw [hf_on_1 x hx1, ← hrng1]
        exact (FUNCT_1.def3 hf1fun.2).mpr ⟨x, hdom1.symm ▸ hx1, rfl⟩
      · right; rw [hf_on_2 x hx2, ← hrng2]
        exact (FUNCT_1.def3 hf2fun.2).mpr ⟨x, hdom2.symm ▸ hx2, rfl⟩
    · rintro (hy1 | hy2)
      · obtain ⟨x, hx1d, rfl⟩ := (FUNCT_1.def3 hf1fun.2).mp (hrng1.symm ▸ hy1)
        have hx1 : x ∈ Q1 := hdom1 ▸ hx1d
        exact ⟨x, (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx1), (hf_on_1 x hx1).symm⟩
      · obtain ⟨x, hx2d, rfl⟩ := (FUNCT_1.def3 hf2fun.2).mp (hrng2.symm ▸ hy2)
        have hx2 : x ∈ Q2 := hdom2 ▸ hx2d
        exact ⟨x, (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx2), (hf_on_2 x hx2).symm⟩
  have hffn : FUNCT_2.isFunctionOf f (PRE_TOPC.restrictTop T Q).carrier (PRE_TOPC.restrictTop T P).carrier := by
    rw [PRE_TOPC.restrictTop_carrier, PRE_TOPC.restrictTop_carrier]
    exact FUNCT_2.functionOf_of hffun hfdom (by rw [hfrng])
  have hfinj : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    rw [hfdom, hQeq] at hx1 hx2
    rcases (XBOOLE_0.def3 _ _ x1).mp hx1 with h1a | h1b <;>
    rcases (XBOOLE_0.def3 _ _ x2).mp hx2 with h2a | h2b
    · rw [hf_on_1 x1 h1a, hf_on_1 x2 h2a] at heq
      exact hf1hom.2.2.2.1 x1 x2 (hdom1.symm ▸ h1a) (hdom1.symm ▸ h2a) heq
    · rw [hf_on_1 x1 h1a, hf_on_2 x2 h2b] at heq
      have hy1 : FUNCT_1.apply f1 x1 ∈ P1 := hrng1 ▸ (FUNCT_1.def3 hf1fun.2).mpr ⟨x1, hdom1.symm ▸ h1a, rfl⟩
      have hy2 : FUNCT_1.apply f1 x1 ∈ P2 := by
        rw [heq, ← hrng2]; exact (FUNCT_1.def3 hf2fun.2).mpr ⟨x2, hdom2.symm ▸ h2b, rfl⟩
      have hypair : FUNCT_1.apply f1 x1 ∈ TARSKI.upair p1 p2 := hPint ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hy1, hy2⟩
      have hq1_in : q1 ∈ Q1 ∩ Q2 := hQint.symm ▸ (TARSKI.def2 q1 q2 q1).mpr (Or.inl rfl)
      have hq2_in : q2 ∈ Q1 ∩ Q2 := hQint.symm ▸ (TARSKI.def2 q1 q2 q2).mpr (Or.inr rfl)
      rcases (TARSKI.def2 p1 p2 _).mp hypair with hp | hp
      · have hx1eq : x1 = q1 := hf1hom.2.2.2.1 x1 q1 (hdom1.symm ▸ h1a)
          (hdom1.symm ▸ ((XBOOLE_0.def4 _ _ q1).mp hq1_in).1) (hp.trans h1q1.symm)
        have hx2eq : x2 = q1 := hf2hom.2.2.2.1 x2 q1 (hdom2.symm ▸ h2b)
          (hdom2.symm ▸ ((XBOOLE_0.def4 _ _ q1).mp hq1_in).2) (heq.symm.trans (hp.trans h2q1.symm))
        exact hx1eq.trans hx2eq.symm
      · have hx1eq : x1 = q2 := hf1hom.2.2.2.1 x1 q2 (hdom1.symm ▸ h1a)
          (hdom1.symm ▸ ((XBOOLE_0.def4 _ _ q2).mp hq2_in).1) (hp.trans h1q2.symm)
        have hx2eq : x2 = q2 := hf2hom.2.2.2.1 x2 q2 (hdom2.symm ▸ h2b)
          (hdom2.symm ▸ ((XBOOLE_0.def4 _ _ q2).mp hq2_in).2) (heq.symm.trans (hp.trans h2q2.symm))
        exact hx1eq.trans hx2eq.symm
    · rw [hf_on_2 x1 h1b, hf_on_1 x2 h2a] at heq
      have hy1 : FUNCT_1.apply f1 x2 ∈ P1 := hrng1 ▸ (FUNCT_1.def3 hf1fun.2).mpr ⟨x2, hdom1.symm ▸ h2a, rfl⟩
      have hy2 : FUNCT_1.apply f1 x2 ∈ P2 := by
        rw [← heq, ← hrng2]; exact (FUNCT_1.def3 hf2fun.2).mpr ⟨x1, hdom2.symm ▸ h1b, rfl⟩
      have hypair : FUNCT_1.apply f1 x2 ∈ TARSKI.upair p1 p2 := hPint ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hy1, hy2⟩
      have hq1_in : q1 ∈ Q1 ∩ Q2 := hQint.symm ▸ (TARSKI.def2 q1 q2 q1).mpr (Or.inl rfl)
      have hq2_in : q2 ∈ Q1 ∩ Q2 := hQint.symm ▸ (TARSKI.def2 q1 q2 q2).mpr (Or.inr rfl)
      rcases (TARSKI.def2 p1 p2 _).mp hypair with hp | hp
      · have hx2eq : x2 = q1 := hf1hom.2.2.2.1 x2 q1 (hdom1.symm ▸ h2a)
          (hdom1.symm ▸ ((XBOOLE_0.def4 _ _ q1).mp hq1_in).1) (hp.trans h1q1.symm)
        have hx1eq : x1 = q1 := hf2hom.2.2.2.1 x1 q1 (hdom2.symm ▸ h1b)
          (hdom2.symm ▸ ((XBOOLE_0.def4 _ _ q1).mp hq1_in).2) (heq.trans (hp.trans h2q1.symm))
        exact hx1eq.trans hx2eq.symm
      · have hx2eq : x2 = q2 := hf1hom.2.2.2.1 x2 q2 (hdom1.symm ▸ h2a)
          (hdom1.symm ▸ ((XBOOLE_0.def4 _ _ q2).mp hq2_in).1) (hp.trans h1q2.symm)
        have hx1eq : x1 = q2 := hf2hom.2.2.2.1 x1 q2 (hdom2.symm ▸ h1b)
          (hdom2.symm ▸ ((XBOOLE_0.def4 _ _ q2).mp hq2_in).2) (heq.trans (hp.trans h2q2.symm))
        exact hx1eq.trans hx2eq.symm
    · rw [hf_on_2 x1 h1b, hf_on_2 x2 h2b] at heq
      exact hf2hom.2.2.2.1 x1 x2 (hdom2.symm ▸ h1b) (hdom2.symm ▸ h2b) heq
  -- Continuity of f via closed-set pasting
  have hQ1cl_T : PRE_TOPC.isClosed T Q1 := COMPTS_1.th7 hTne hT hT2 hQ1sub hQ1comp
  have hQ2cl_T : PRE_TOPC.isClosed T Q2 := COMPTS_1.th7 hTne hT hT2 hQ2sub hQ2comp
  have hfcont : PRE_TOPC.isContinuous (PRE_TOPC.restrictTop T Q) (PRE_TOPC.restrictTop T P) f := by
    intro F hFsub hFcl
    rw [PRE_TOPC.restrictTop_carrier] at hFsub
    obtain ⟨G, hGsub, hGcl, hFeq⟩ := (restrictTop_closed_iff hPsub hFsub).mp hFcl
    have hFP1_sub : F ∩ P1 ⊆ P1 := fun _ hy => ((XBOOLE_0.def4 _ _ _).mp hy).2
    have hFP2_sub : F ∩ P2 ⊆ P2 := fun _ hy => ((XBOOLE_0.def4 _ _ _).mp hy).2
    have hFP1_cl : PRE_TOPC.isClosed (PRE_TOPC.restrictTop T P1) (F ∩ P1) :=
      (restrictTop_closed_iff hP1sub hFP1_sub).mpr ⟨G, hGsub, hGcl, by
        rw [hFeq]; apply TARSKI.extensionality; intro y; simp only [XBOOLE_0.def4]
        exact ⟨fun ⟨⟨hyG, _⟩, hy1⟩ => ⟨hyG, hy1⟩, fun ⟨hyG, hy1⟩ => ⟨⟨hyG, hPeq ▸ (XBOOLE_0.def3 _ _ y).mpr (Or.inl hy1)⟩, hy1⟩⟩⟩
    have hFP2_cl : PRE_TOPC.isClosed (PRE_TOPC.restrictTop T P2) (F ∩ P2) :=
      (restrictTop_closed_iff hP2sub hFP2_sub).mpr ⟨G, hGsub, hGcl, by
        rw [hFeq]; apply TARSKI.extensionality; intro y; simp only [XBOOLE_0.def4]
        exact ⟨fun ⟨⟨hyG, _⟩, hy2⟩ => ⟨hyG, hy2⟩, fun ⟨hyG, hy2⟩ => ⟨⟨hyG, hPeq ▸ (XBOOLE_0.def3 _ _ y).mpr (Or.inr hy2)⟩, hy2⟩⟩⟩
    have hpre1_cl := hf1hom.2.2.2.2.1 (F ∩ P1) (by rw [PRE_TOPC.restrictTop_carrier]; exact hFP1_sub) hFP1_cl
    have hpre2_cl := hf2hom.2.2.2.2.1 (F ∩ P2) (by rw [PRE_TOPC.restrictTop_carrier]; exact hFP2_sub) hFP2_cl
    have hpre1_sub : RELAT_1.invimage f1 (F ∩ P1) ⊆ Q1 := fun x hx =>
      hdom1 ▸ ((invimage_apply_iff hf1fun).mp hx).1
    have hpre2_sub : RELAT_1.invimage f2 (F ∩ P2) ⊆ Q2 := fun x hx =>
      hdom2 ▸ ((invimage_apply_iff hf2fun).mp hx).1
    obtain ⟨K1, hK1sub, hK1cl, hK1eq⟩ := (restrictTop_closed_iff hQ1sub hpre1_sub).mp hpre1_cl
    obtain ⟨K2, hK2sub, hK2cl, hK2eq⟩ := (restrictTop_closed_iff hQ2sub hpre2_sub).mp hpre2_cl
    have hC1_clT : PRE_TOPC.isClosed T (K1 ∩ Q1) := isClosed_inter_T hT hK1cl hQ1cl_T
    have hC2_clT : PRE_TOPC.isClosed T (K2 ∩ Q2) := isClosed_inter_T hT hK2cl hQ2cl_T
    have hC12_clT : PRE_TOPC.isClosed T ((K1 ∩ Q1) ∪ (K2 ∩ Q2)) :=
      isClosed_union_T hT hC1_clT hC2_clT
    have hpre_eq : RELAT_1.invimage f F = ((K1 ∩ Q1) ∪ (K2 ∩ Q2)) ∩ Q := by
      rw [← hK1eq, ← hK2eq]
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, XBOOLE_0.def3, invimage_apply_iff hffun, invimage_apply_iff hf1fun, invimage_apply_iff hf2fun]
      constructor
      · rintro ⟨hxd, hfxF⟩
        have hxQ : x ∈ Q := hfdom ▸ hxd
        refine ⟨?_, hxQ⟩
        rcases (XBOOLE_0.def3 _ _ x).mp (hQeq ▸ hxQ) with hx1 | hx2
        · left
          exact ⟨hdom1.symm ▸ hx1, (XBOOLE_0.def4 _ _ _).mpr ⟨by rw [← hf_on_1 x hx1]; exact hfxF,
            hrng1 ▸ (FUNCT_1.def3 hf1fun.2).mpr ⟨x, hdom1.symm ▸ hx1, rfl⟩⟩⟩
        · right
          exact ⟨hdom2.symm ▸ hx2, (XBOOLE_0.def4 _ _ _).mpr ⟨by rw [← hf_on_2 x hx2]; exact hfxF,
            hrng2 ▸ (FUNCT_1.def3 hf2fun.2).mpr ⟨x, hdom2.symm ▸ hx2, rfl⟩⟩⟩
      · rintro ⟨⟨hx1d, hfxFP⟩ | ⟨hx2d, hfxFP⟩, hxQ⟩
        · have hx1 : x ∈ Q1 := hdom1 ▸ hx1d
          exact ⟨hfdom.symm ▸ hxQ, by rw [hf_on_1 x hx1]; exact ((XBOOLE_0.def4 _ _ _).mp hfxFP).1⟩
        · have hx2 : x ∈ Q2 := hdom2 ▸ hx2d
          exact ⟨hfdom.symm ▸ hxQ, by rw [hf_on_2 x hx2]; exact ((XBOOLE_0.def4 _ _ _).mp hfxFP).1⟩
    have hpre_sub : RELAT_1.invimage f F ⊆ Q := fun x hx => hfdom ▸ ((invimage_apply_iff hffun).mp hx).1
    exact (restrictTop_closed_iff hQsub hpre_sub).mpr
      ⟨(K1 ∩ Q1) ∪ (K2 ∩ Q2), fun x hx => by
        rcases (XBOOLE_0.def3 _ _ x).mp hx with h | h
        · exact hQ1sub x ((XBOOLE_0.def4 _ _ x).mp h).2
        · exact hQ2sub x ((XBOOLE_0.def4 _ _ x).mp h).2, hC12_clT, hpre_eq⟩
  have hQcomp : COMPTS_1.isCompact (PRE_TOPC.restrictTop T Q) :=
    (COMPTS_1.th3 hQsub).mp (hQeq ▸ COMPTS_1.th10 hQ1comp hQ2comp)
  have hPcar_ne : (PRE_TOPC.restrictTop T P).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [PRE_TOPC.restrictTop_carrier]; exact hPne
  exact ⟨hffn, COMPTS_1.th17 hPcar_ne (PRE_TOPC.restrictTop_isTopSpace hT hPsub)
    (restrictTop_isT2 hT2 hPsub) hQcomp hffn
    (by rw [PRE_TOPC.restrictTop_carrier]; exact hfdom)
    (by rw [PRE_TOPC.restrictTop_carrier]; exact hfrng)
    hfinj hfcont⟩

private theorem scc_of_two_arcs {P p1 p2 P1 P2 : TarskiSet.{u}}
    (hPsub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier) (hPne : P ≠ (∅ : TarskiSet.{u}))
    (_hP1ne : P1 ≠ (∅ : TarskiSet.{u})) (_hP2ne : P2 ≠ (∅ : TarskiSet.{u}))
    (hP1arc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P1 p1 p2)
    (hP2arc : TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 p1 p2)
    (hPeq : P = P1 ∪ P2) (hPint : P1 ∩ P2 = TARSKI.upair p1 p2) :
    isBeingSimpleClosedCurve P := by
  let q1 := EUCLID.point2 (∅ : TarskiSet.{u}) ∅
  let q2 := EUCLID.point2 (FUNCT_3.one : TarskiSet.{u}) FUNCT_3.one
  have hq1_in : q1 ∈ TOPREAL1.R2_unit_square.{u} := by
    rw [← sqImg_0_4_eq, mem_sqImg]
    exact ⟨∅, zero_isReal, XXREAL_0.le_refl (realE zero_isReal),
      le_trans_r zero_isReal three_isReal four_isReal
        (le_trans_r zero_isReal one_isReal three_isReal zero_lt_one.1
          (le_trans_r one_isReal two_isReal three_isReal one_lt_two.1 two_lt_three.1)) three_lt_four.1,
      sqPt_0.symm⟩
  have hq2_in : q2 ∈ TOPREAL1.R2_unit_square.{u} := by
    rw [← sqImg_0_4_eq, mem_sqImg]
    exact ⟨CARD_1.num2, two_isReal,
      le_trans_r zero_isReal one_isReal two_isReal zero_lt_one.1 one_lt_two.1,
      le_trans_r two_isReal three_isReal four_isReal two_lt_three.1 three_lt_four.1,
      sqPt_2.symm⟩
  have hqne : q1 ≠ q2 := by
    intro h
    have hc := congrArg EUCLID.coord1 h
    rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).1] at hc
    exact one_ne_zero hc.symm
  obtain ⟨Q1, Q2, hQ1ne, hQ1sub, hQ2ne, hQ2sub, hQ1arc, hQ2arc, hQeq, hQint⟩ := th1 hqne hq1_in hq2_in
  obtain ⟨g1, hg1fn, hg1hom, hg10, hg11⟩ := hQ1arc
  obtain ⟨g2, hg2fn, hg2hom, hg20, hg21⟩ := hQ2arc
  obtain ⟨h1, hh1fn, hh1hom, hh10, hh11⟩ := hP1arc
  obtain ⟨h2, hh2fn, hh2hom, hh20, hh21⟩ := hP2arc
  have hI01_ne : BORSUK_1.I01.{u}.carrier ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem BORSUK_1.zero01_mem_I01
  have hQ1car_ne : (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct Q1).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [PRE_TOPC.restrictTop_carrier]; exact hQ1ne
  have hQ2car_ne : (PRE_TOPC.restrictTop TOPREAL1.TOP_REAL_2.{u}.toTopStruct Q2).carrier ≠ (∅ : TarskiSet.{u}) := by
    rw [PRE_TOPC.restrictTop_carrier]; exact hQ2ne
  have hf1hom := TOPS_2.th57 hQ1car_ne hI01_ne (TOPS_2.th56 hg1hom) hh1hom
  have hf2hom := TOPS_2.th57 hQ2car_ne hI01_ne (TOPS_2.th56 hg2hom) hh2hom
  have hg1fun := FUNCT_2.functionOf_isFunction hg1fn
  have hg2fun := FUNCT_2.functionOf_isFunction hg2fn
  have hh1fun := FUNCT_2.functionOf_isFunction hh1fn
  have hh2fun := FUNCT_2.functionOf_isFunction hh2fn
  have hg1inv_fun := FUNCT_1.inv_isFunction hg1fun hg1hom.2.2.2.1
  have hg2inv_fun := FUNCT_1.inv_isFunction hg2fun hg2hom.2.2.2.1
  have h0dom1 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom g1 := hg1hom.2.1.symm ▸ BORSUK_1.zero01_mem_I01
  have h1dom1 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom g1 := hg1hom.2.1.symm ▸ BORSUK_1.one01_mem_I01
  have h0dom2 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom g2 := hg2hom.2.1.symm ▸ BORSUK_1.zero01_mem_I01
  have h1dom2 : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom g2 := hg2hom.2.1.symm ▸ BORSUK_1.one01_mem_I01
  have hq1_dom1 : q1 ∈ RELAT_1.dom (FUNCT_1.inv g1) := by
    rw [← (FUNCT_1.th33 hg1hom.2.2.2.1).1, ← hg10]; exact (FUNCT_1.def3 hg1fun.2).mpr ⟨∅, h0dom1, rfl⟩
  have hq2_dom1 : q2 ∈ RELAT_1.dom (FUNCT_1.inv g1) := by
    rw [← (FUNCT_1.th33 hg1hom.2.2.2.1).1, ← hg11]; exact (FUNCT_1.def3 hg1fun.2).mpr ⟨FUNCT_3.one, h1dom1, rfl⟩
  have hq1_dom2 : q1 ∈ RELAT_1.dom (FUNCT_1.inv g2) := by
    rw [← (FUNCT_1.th33 hg2hom.2.2.2.1).1, ← hg20]; exact (FUNCT_1.def3 hg2fun.2).mpr ⟨∅, h0dom2, rfl⟩
  have hq2_dom2 : q2 ∈ RELAT_1.dom (FUNCT_1.inv g2) := by
    rw [← (FUNCT_1.th33 hg2hom.2.2.2.1).1, ← hg21]; exact (FUNCT_1.def3 hg2fun.2).mpr ⟨FUNCT_3.one, h1dom2, rfl⟩
  have h1q1 : FUNCT_1.apply (RELAT_1.comp (FUNCT_1.inv g1) h1) q1 = p1 := by
    rw [FUNCT_1.th13 hg1inv_fun.2 hh1fun.2 hq1_dom1, ← hg10, (FUNCT_1.th34 hg1fun hg1hom.2.2.2.1 h0dom1).1, hh10]
  have h1q2 : FUNCT_1.apply (RELAT_1.comp (FUNCT_1.inv g1) h1) q2 = p2 := by
    rw [FUNCT_1.th13 hg1inv_fun.2 hh1fun.2 hq2_dom1, ← hg11, (FUNCT_1.th34 hg1fun hg1hom.2.2.2.1 h1dom1).1, hh11]
  have h2q1 : FUNCT_1.apply (RELAT_1.comp (FUNCT_1.inv g2) h2) q1 = p1 := by
    rw [FUNCT_1.th13 hg2inv_fun.2 hh2fun.2 hq1_dom2, ← hg20, (FUNCT_1.th34 hg2fun hg2hom.2.2.2.1 h0dom2).1, hh20]
  have h2q2 : FUNCT_1.apply (RELAT_1.comp (FUNCT_1.inv g2) h2) q2 = p2 := by
    rw [FUNCT_1.th13 hg2inv_fun.2 hh2fun.2 hq2_dom2, ← hg21, (FUNCT_1.th34 hg2fun hg2hom.2.2.2.1 h1dom2).1, hh21]
  have ⟨hfn, hhom⟩ := glue_two_arcs_homeo
    (EUCLID.TOP_REAL_isTopSpace EUCLID.two_isNatural) (TOPREAL1.TOP_REAL_isT2 EUCLID.two_isNatural)
    R2_unit_square_sub_carrier hPsub hPne hQeq hPeq hQint hPint
    (arc_isCompactSubset hQ1sub ⟨g1, hg1fn, hg1hom, hg10, hg11⟩) (arc_isCompactSubset hQ2sub ⟨g2, hg2fn, hg2hom, hg20, hg21⟩)
    hf1hom.1 hf2hom.1 hf1hom hf2hom h1q1 h1q2 h2q1 h2q2
  exact ⟨hPsub, _, hfn, hhom⟩

/-- `TOPREAL2:5` (`Th5`): a non-empty subset `P` of `TOP-REAL 2` is `being_simple_closed_curve`
    iff it has at least two distinct points and every pair of distinct points `p1 ≠ p2` in `P`
    splits `P` into two non-empty arcs meeting only at `{p1, p2}`. -/
theorem th5 {P : TarskiSet.{u}}
    (hPsub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier) (hPne : P ≠ (∅ : TarskiSet.{u})) :
    isBeingSimpleClosedCurve P ↔
      (∃ p1 p2 : TarskiSet.{u}, p1 ≠ p2 ∧ p1 ∈ P ∧ p2 ∈ P) ∧
      (∀ p1 p2 : TarskiSet.{u}, p1 ≠ p2 → p1 ∈ P → p2 ∈ P →
        ∃ P1 P2 : TarskiSet.{u},
          P1 ≠ (∅ : TarskiSet.{u}) ∧ P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
          P2 ≠ (∅ : TarskiSet.{u}) ∧ P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
          TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P1 p1 p2 ∧
          TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 p1 p2 ∧
          P = P1 ∪ P2 ∧ P1 ∩ P2 = TARSKI.upair p1 p2) := by
  constructor
  · intro hPscc
    refine ⟨th4 hPne hPscc, fun p1 p2 hpne hp1 hp2 => ?_⟩
    obtain ⟨_, h, hhfn, hhhom⟩ := hPscc
    have hhfun := FUNCT_2.functionOf_isFunction hhfn
    have hdom_h : RELAT_1.dom h = TOPREAL1.R2_unit_square.{u} := by
      rw [hhhom.2.1, PRE_TOPC.restrictTop_carrier]
    have hrng_h : RELAT_1.rng h = P := by
      rw [hhhom.2.2.1, PRE_TOPC.restrictTop_carrier]
    obtain ⟨q1, hq1d, hq1eq⟩ := (FUNCT_1.def3 hhfun.2).mp (hrng_h.symm ▸ hp1)
    obtain ⟨q2, hq2d, hq2eq⟩ := (FUNCT_1.def3 hhfun.2).mp (hrng_h.symm ▸ hp2)
    have hqne : q1 ≠ q2 := fun heq => hpne (hq1eq.trans ((congrArg (FUNCT_1.apply h) heq).trans hq2eq.symm))
    obtain ⟨Q1, Q2, hQ1ne, _, hQ2ne, _, hQ1arc, hQ2arc, hQeq, hQint⟩ :=
      th1 hqne (hdom_h ▸ hq1d) (hdom_h ▸ hq2d)
    have hQ1subS : Q1 ⊆ TOPREAL1.R2_unit_square.{u} := fun x hx => hQeq.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inl hx)
    have hQ2subS : Q2 ⊆ TOPREAL1.R2_unit_square.{u} := fun x hx => hQeq.symm ▸ (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx)
    let P1 := RELAT_1.image h Q1
    let P2 := RELAT_1.image h Q2
    have hP1subP : P1 ⊆ P := fun y hy => by
      obtain ⟨x, hxd, _, rfl⟩ := (image_apply_iff hhfun).mp hy
      rw [← hrng_h]; exact (FUNCT_1.def3 hhfun.2).mpr ⟨x, hxd, rfl⟩
    have hP2subP : P2 ⊆ P := fun y hy => by
      obtain ⟨x, hxd, _, rfl⟩ := (image_apply_iff hhfun).mp hy
      rw [← hrng_h]; exact (FUNCT_1.def3 hhfun.2).mpr ⟨x, hxd, rfl⟩
    have ⟨hf1fn, hf1hom⟩ := homeo_restrict_sub R2_unit_square_sub_carrier hPsub hQ1subS hhfn hhhom
    have ⟨hf2fn, hf2hom⟩ := homeo_restrict_sub R2_unit_square_sub_carrier hPsub hQ2subS hhfn hhhom
    have hq1_Q1 : q1 ∈ Q1 := (TOPREAL1.th1 hQ1arc).1
    have hq2_Q1 : q2 ∈ Q1 := (TOPREAL1.th1 hQ1arc).2
    have hq1_Q2 : q1 ∈ Q2 := (TOPREAL1.th1 hQ2arc).1
    have hq2_Q2 : q2 ∈ Q2 := (TOPREAL1.th1 hQ2arc).2
    have hP1ne : P1 ≠ (∅ : TarskiSet.{u}) :=
      ne_empty_of_mem ((image_apply_iff hhfun).mpr ⟨q1, hq1d, hq1_Q1, rfl⟩)
    have hP2ne : P2 ≠ (∅ : TarskiSet.{u}) :=
      ne_empty_of_mem ((image_apply_iff hhfun).mpr ⟨q1, hq1d, hq1_Q2, rfl⟩)
    have hr1_dom : RELAT_1.dom (RELAT_1.restrict h Q1) = Q1 := by
      rw [RELAT_1.th61, hdom_h, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hQ1subS
    have hr2_dom : RELAT_1.dom (RELAT_1.restrict h Q2) = Q2 := by
      rw [RELAT_1.th61, hdom_h, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hQ2subS
    have hP1arc := th3 hQ1ne hP1ne hf1fn hf1hom hQ1arc
      (by rw [FUNCT_1.th47 hhfun.2 (hr1_dom.symm ▸ hq1_Q1), ← hq1eq])
      (by rw [FUNCT_1.th47 hhfun.2 (hr1_dom.symm ▸ hq2_Q1), ← hq2eq])
    have hP2arc := th3 hQ2ne hP2ne hf2fn hf2hom hQ2arc
      (by rw [FUNCT_1.th47 hhfun.2 (hr2_dom.symm ▸ hq1_Q2), ← hq1eq])
      (by rw [FUNCT_1.th47 hhfun.2 (hr2_dom.symm ▸ hq2_Q2), ← hq2eq])
    refine ⟨P1, P2, hP1ne, fun y hy => hPsub y (hP1subP y hy), hP2ne, fun y hy => hPsub y (hP2subP y hy),
      hP1arc, hP2arc, ?_, ?_⟩
    · apply TARSKI.extensionality; intro y
      rw [XBOOLE_0.def3, image_apply_iff hhfun, image_apply_iff hhfun]
      constructor
      · intro hyP
        obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hhfun.2).mp (hrng_h.symm ▸ hyP)
        rcases (XBOOLE_0.def3 _ _ x).mp (hQeq ▸ (hdom_h ▸ hxd)) with hx1 | hx2
        · exact Or.inl ⟨x, hxd, hx1, rfl⟩
        · exact Or.inr ⟨x, hxd, hx2, rfl⟩
      · rintro (⟨x, hxd, _, rfl⟩ | ⟨x, hxd, _, rfl⟩)
        · rw [← hrng_h]; exact (FUNCT_1.def3 hhfun.2).mpr ⟨x, hxd, rfl⟩
        · rw [← hrng_h]; exact (FUNCT_1.def3 hhfun.2).mpr ⟨x, hxd, rfl⟩
    · rw [← image_inter_inj hhfun hhhom.2.2.2.1, hQint]
      apply TARSKI.extensionality; intro y
      rw [image_apply_iff hhfun, TARSKI.def2]
      constructor
      · rintro ⟨x, _, hxp, rfl⟩
        rcases (TARSKI.def2 q1 q2 x).mp hxp with rfl | rfl
        · exact Or.inl hq1eq.symm
        · exact Or.inr hq2eq.symm
      · rintro (rfl | rfl)
        · exact ⟨q1, hq1d, (TARSKI.def2 q1 q2 q1).mpr (Or.inl rfl), hq1eq⟩
        · exact ⟨q2, hq2d, (TARSKI.def2 q1 q2 q2).mpr (Or.inr rfl), hq2eq⟩
  · rintro ⟨⟨p1, p2, hpne, hp1, hp2⟩, hall⟩
    obtain ⟨P1, P2, hP1ne, _, hP2ne, _, hP1arc, hP2arc, hPeq, hPint⟩ := hall p1 p2 hpne hp1 hp2
    exact scc_of_two_arcs hPsub hPne hP1ne hP2ne hP1arc hP2arc hPeq hPint

/-- `TOPREAL2:6` (`Th6`): a non-empty subset `P` of `TOP-REAL 2` is `being_simple_closed_curve`
    iff there exist distinct points `p1 ≠ p2` in `P` and two non-empty arcs `P1, P2` from `p1`
    to `p2` with `P = P1 ∪ P2` and `P1 ∩ P2 = {p1, p2}`. -/
theorem th6 {P : TarskiSet.{u}}
    (hPsub : P ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier) (hPne : P ≠ (∅ : TarskiSet.{u})) :
    isBeingSimpleClosedCurve P ↔
      ∃ p1 p2 P1 P2 : TarskiSet.{u},
        p1 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧ p2 ∈ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
        P1 ≠ (∅ : TarskiSet.{u}) ∧ P1 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
        P2 ≠ (∅ : TarskiSet.{u}) ∧ P2 ⊆ TOPREAL1.TOP_REAL_2.{u}.carrier ∧
        p1 ≠ p2 ∧ p1 ∈ P ∧ p2 ∈ P ∧
        TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P1 p1 p2 ∧
        TOPREAL1.isAnArcOf TOPREAL1.TOP_REAL_2.{u}.toTopStruct P2 p1 p2 ∧
        P = P1 ∪ P2 ∧ P1 ∩ P2 = TARSKI.upair p1 p2 := by
  constructor
  · intro hPscc
    have ⟨⟨p1, p2, hpne, hp1, hp2⟩, hall⟩ := (th5 hPsub hPne).mp hPscc
    obtain ⟨P1, P2, hP1ne, hP1sub, hP2ne, hP2sub, hP1arc, hP2arc, hPeq, hPint⟩ :=
      hall p1 p2 hpne hp1 hp2
    exact ⟨p1, p2, P1, P2, hPsub p1 hp1, hPsub p2 hp2, hP1ne, hP1sub, hP2ne, hP2sub,
      hpne, hp1, hp2, hP1arc, hP2arc, hPeq, hPint⟩
  · rintro ⟨_, _, _, _, _, _, hP1ne, _, hP2ne, _, _, _, _, hP1arc, hP2arc, hPeq, hPint⟩
    exact scc_of_two_arcs hPsub hPne hP1ne hP2ne hP1arc hP2arc hPeq hPint

end TOPREAL2
