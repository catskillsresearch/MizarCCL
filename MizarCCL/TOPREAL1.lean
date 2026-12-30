module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.CARD_1
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.PARTFUN1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_3
public import MizarCCL.FINSEQ_4
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.METRIC_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.RCOMP_1
public import MizarCCL.BORSUK_1
public import MizarCCL.TOPMETR
public import MizarCCL.HEINE
public import MizarCCL.TOPMETR2
public import MizarCCL.RLTOPSP1
public import MizarCCL.EUCLID

/-!
# TOPREAL1 — The Topological Space E^2_T. Simple Curves

Translation of Mizar MML article `TOPREAL1` (by Agata Darmochwał and Yatsuka Nakamura, 1991).
Covers all definitions (`Def1`–`Def13`), theorems (`Th1`–`Th38`), lemmas (`Lm1`–`Lm2`),
schemes (`FraenkelAlt`, `TRSubsetEx`, `TRSubsetUniq`), and cluster registrations.
-/

@[expose] public section

universe u

namespace TOPREAL1

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg

/-! ## Local Arithmetic and Vector Space Helpers -/

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  RFUNCT_3.zero_isReal

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  RFUNCT_3.one_isReal

private theorem zero_isComplex : XCMPLX_0.isComplex (∅ : TarskiSet.{u}) :=
  XCMPLX_0.real_isComplex zero_isReal

private theorem one_isComplex : XCMPLX_0.isComplex (FUNCT_3.one : TarskiSet.{u}) :=
  XCMPLX_0.real_isComplex one_isReal

private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem le_total_r {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a ≤ᵉ b ∨ b ≤ᵉ a :=
  XXREAL_0.le_connected (realE ha) (realE hb)

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th11 hr zero_isReal rfl, ARYTM_0.th11 hs zero_isReal rfl]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm zero_isComplex (realC ha), add_zero_c ha]

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs one_isReal zero_isReal,
      ARYTM_0.th19 hr one_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl,
      ARYTM_0.th12 hr zero_isReal rfl, ARYTM_0.th19 hs one_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 hr zero_isReal rfl,
      ARYTM_0.add_comm zero_isReal hs, ARYTM_0.th11 hs zero_isReal rfl]

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm one_isComplex (realC ha), mul_one_c ha]

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ ∅ = a := by
  have h := XCMPLX_1.th27 (realC ha) zero_isComplex
  rw [add_zero_c (XREAL_0.sub_isReal ha zero_isReal)] at h
  exact h.symm

private theorem sub_self_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a -ᶜ a = ∅ :=
  XCMPLX_1.th14 (realC ha)

private theorem sub_mul_c {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    (a -ᶜ b) *ᶜ c = (a *ᶜ c) -ᶜ (b *ᶜ c) := by
  rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex (realC ha) (realC hb)) (realC hc),
      XCMPLX_1.th40 (realC hc) (realC ha) (realC hb),
      XCMPLX_0.mul_comm (realC hc) (realC ha),
      XCMPLX_0.mul_comm (realC hc) (realC hb)]

private theorem convex_comb_eq_add {r a b : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (FUNCT_3.one -ᶜ r) *ᶜ a +ᶜ r *ᶜ b = a +ᶜ r *ᶜ (b -ᶜ a) := by
  rw [sub_mul_c one_isReal hr ha, one_mul_c ha,
      XCMPLX_1.th40 (realC hr) (realC hb) (realC ha),
      ← XCMPLX_1.th29 (realC ha) (XCMPLX_0.mul_isComplex (realC hr) (realC hb))
        (XCMPLX_0.mul_isComplex (realC hr) (realC ha)),
      XCMPLX_0.def8 (a +ᶜ r *ᶜ b) (r *ᶜ a),
      XCMPLX_0.def8 (r *ᶜ b) (r *ᶜ a),
      XCMPLX_1.th1 (realC ha) (XCMPLX_0.mul_isComplex (realC hr) (realC hb))
        (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex (realC hr) (realC ha)))]

private theorem convex_comb_eq_sub {r a b : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (FUNCT_3.one -ᶜ r) *ᶜ a +ᶜ r *ᶜ b = b -ᶜ (FUNCT_3.one -ᶜ r) *ᶜ (b -ᶜ a) := by
  have hdiff := XREAL_0.sub_isReal hb ha
  rw [convex_comb_eq_add hr ha hb,
      sub_mul_c one_isReal hr hdiff, one_mul_c hdiff,
      XCMPLX_1.th37 (realC hb) (realC hdiff) (realC (XREAL_0.mul_isReal hr hdiff)),
      XCMPLX_1.th18 (realC hb) (realC ha)]

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem tr_add_mem {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma p1 p2 ∈ (EUCLID.TOP_REAL n hn).carrier := by
  rw [EUCLID.th64 hn hp1 hp2, EUCLID.th22 hn]
  exact EUCLID.fadd_mem_REALn hn (EUCLID.th22 hn ▸ hp1) (EUCLID.th22 hn ▸ hp2)

private theorem tr_smul_mem {n r p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hr : XREAL_0.isReal r) (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier) :
    RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p ∈ (EUCLID.TOP_REAL n hn).carrier := by
  rw [EUCLID.th65 hn hr hp, EUCLID.th22 hn]
  exact EUCLID.smul_mem_REALn hn hr (EUCLID.th22 hn ▸ hp)

private theorem tr_neg_mem {n p : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier) :
    ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr p ∈ (EUCLID.TOP_REAL n hn).carrier := by
  rw [EUCLID.th68 hn hp, EUCLID.th22 hn]
  exact EUCLID.fneg_mem_REALn hn (EUCLID.th22 hn ▸ hp)

/-- Abbreviation for `TOP-REAL 2`. -/
noncomputable abbrev TOP_REAL_2 : RLTOPSP1.RLTopStruct.{u} :=
  EUCLID.TOP_REAL (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural

/-- Abbreviation for `LSeg(p1, p2)` in `TOP-REAL n`. -/
noncomputable abbrev LSegN (n : TarskiSet.{u}) (hn : ORDINAL1.isNatural n)
    (p1 p2 : TarskiSet.{u}) : TarskiSet.{u} :=
  RLTOPSP1.LSeg (EUCLID.TOP_REAL n hn).toRLSStruct p1 p2

/-- Abbreviation for `LSeg(p1, p2)` in `TOP-REAL 2`. -/
noncomputable abbrev LSeg2 (p1 p2 : TarskiSet.{u}) : TarskiSet.{u} :=
  LSegN (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural p1 p2

private theorem coord1_isReal {p : TarskiSet.{u}} (hp : p ∈ TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord1 p) := by
  obtain ⟨x, y, hx, _, rfl⟩ := EUCLID.th51 hp
  rw [(EUCLID.th52 x y).1]; exact hx

private theorem coord2_isReal {p : TarskiSet.{u}} (hp : p ∈ TOP_REAL_2.{u}.carrier) :
    XREAL_0.isReal (EUCLID.coord2 p) := by
  obtain ⟨x, y, _, hy, rfl⟩ := EUCLID.th51 hp
  rw [(EUCLID.th52 x y).2]; exact hy

private theorem LSegN_mem {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    {p1 p2 z : TarskiSet.{u}}
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    z ∈ LSegN n hn p1 p2 ↔
      ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one ∧
        z = ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2) :=
  RLTOPSP1.LSeg_mem (EUCLID.TOP_REAL_nonempty hn) hp1 hp2

private theorem LSegN_symm {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) :
    LSegN n hn p1 p2 = LSegN n hn p2 p1 := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  have hsub : ∀ u v, u ∈ (EUCLID.TOP_REAL n hn).carrier → v ∈ (EUCLID.TOP_REAL n hn).carrier →
      LSegN n hn u v ⊆ LSegN n hn v u := by
    intro u v hu hv x hx
    obtain ⟨r, hrR, hr0, hr1, rfl⟩ := (LSegN_mem hn hu hv).mp hx
    have h1rR := XREAL_0.sub_isReal one_isReal hrR
    have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hrR one_isReal hr1
    have h1r1 : FUNCT_3.one -ᶜ r ≤ᵉ FUNCT_3.one := XREAL_1.th43 hrR one_isReal hr0
    refine (LSegN_mem hn hv hu).mpr ⟨FUNCT_3.one -ᶜ r, h1rR, h1r0, h1r1, ?_⟩
    rw [XCMPLX_1.th18 one_isComplex (realC hrR)]
    exact hV.2.1 _ _ (mem_elem (tr_smul_mem hn h1rR hu)) (mem_elem (tr_smul_mem hn hrR hv))
  exact TARSKI.extensionality (fun x => ⟨fun h => hsub p1 p2 hp1 hp2 x h, fun h => hsub p2 p1 hp2 hp1 x h⟩)

/-! ## Scheme `FraenkelAlt` -/

/-- `TOPREAL1:sch 1` (`FraenkelAlt`): separation by a disjunction splits as a union. -/
theorem sch_FraenkelAlt {A : TarskiSet.{u}} (P Q : TarskiSet.{u} → Prop) :
    AXIOMS.sep A (fun v => P v ∨ Q v) = AXIOMS.sep A P ∪ AXIOMS.sep A Q := by
  apply TARSKI.extensionality; intro x
  rw [AXIOMS.sep_iff, XBOOLE_0.def3, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hxA, hP | hQ⟩
    · exact Or.inl ⟨hxA, hP⟩
    · exact Or.inr ⟨hxA, hQ⟩
  · rintro (⟨hxA, hP⟩ | ⟨hxA, hQ⟩)
    · exact ⟨hxA, Or.inl hP⟩
    · exact ⟨hxA, Or.inr hQ⟩

/-! ## Section 1: Arcs and `R^2-unit_square` (`Def1`, `Th1`–`Th2`, `Def2`) -/

/-- `TOPREAL1:def 1` (`Def1`): `P is_an_arc_of p1, p2` iff there is a homeomorphism
    `f : I[01] → T|P` with `f.0 = p1` and `f.1 = p2`. -/
def isAnArcOf (T : PRE_TOPC.TopStruct.{u}) (P p1 p2 : TarskiSet.{u}) : Prop :=
  ∃ f, FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier (PRE_TOPC.restrictTop T P).carrier ∧
    TOPS_2.isHomeomorphism BORSUK_1.I01.{u} (PRE_TOPC.restrictTop T P) f ∧
    FUNCT_1.apply f (∅ : TarskiSet.{u}) = p1 ∧
    FUNCT_1.apply f FUNCT_3.one = p2

/-- `TOPREAL1:1` (`Th1`): if `P is_an_arc_of p1, p2`, then `p1 ∈ P ∧ p2 ∈ P`. -/
theorem th1 {T : PRE_TOPC.TopStruct.{u}} {P p1 p2 : TarskiSet.{u}}
    (h : isAnArcOf T P p1 p2) : p1 ∈ P ∧ p2 ∈ P := by
  obtain ⟨f, hfn, hhom, hf0, hf1⟩ := h
  have hffun := FUNCT_2.functionOf_isFunction hfn
  have hdom : RELAT_1.dom f = BORSUK_1.I01.{u}.carrier := hhom.2.1
  have hrng : RELAT_1.rng f = (PRE_TOPC.restrictTop T P).carrier := hhom.2.2.1
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom f := hdom.symm ▸ BORSUK_1.zero01_mem_I01
  have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := hdom.symm ▸ BORSUK_1.one01_mem_I01
  have hp1 : p1 ∈ (PRE_TOPC.restrictTop T P).carrier := by
    rw [← hrng, ← hf0]; exact (FUNCT_1.def3 hffun.2).mpr ⟨∅, h0dom, rfl⟩
  have hp2 : p2 ∈ (PRE_TOPC.restrictTop T P).carrier := by
    rw [← hrng, ← hf1]; exact (FUNCT_1.def3 hffun.2).mpr ⟨FUNCT_3.one, h1dom, rfl⟩
  exact ⟨hp1, hp2⟩

/-- `TOPREAL1:2` (`Th2`): gluing two arcs `P` (from `p1` to `p2`) and `Q` (from `p2` to `q1`)
    in a `T_2` `TopSpace` meeting only at `{p2}` yields an arc from `p1` to `q1`. -/
theorem th2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    {P Q p1 p2 q1 : TarskiSet.{u}}
    (hP : P ⊆ T.carrier) (hQ : Q ⊆ T.carrier)
    (harcP : isAnArcOf T P p1 p2) (harcQ : isAnArcOf T Q p2 q1)
    (hPQ : P ∩ Q = TARSKI.singleton p2) :
    isAnArcOf T (P ∪ Q) p1 q1 := by
  obtain ⟨f, hffn, hfhom, hf0, hf1⟩ := harcP
  obtain ⟨g, hgfn, hghom, hg0, hg1⟩ := harcQ
  obtain ⟨h, hhfn, hhhom, hh0, hh1⟩ :=
    TOPMETR2.th3 hT hT2 hP hQ hPQ hffn hgfn hfhom hghom hf1 hg0
  exact ⟨h, hhfn, hhhom, hh0.trans hf0, hh1.trans hg1⟩

/-- `TOPREAL1:def 2` (`Def2`): `R^2-unit_square` is the boundary of `[0, 1]^2` in `TOP-REAL 2`. -/
noncomputable def R2_unit_square : TarskiSet.{u} :=
  (LSeg2 (EUCLID.point2 ∅ ∅) (EUCLID.point2 ∅ FUNCT_3.one) ∪
    LSeg2 (EUCLID.point2 ∅ FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)) ∪
  (LSeg2 (EUCLID.point2 FUNCT_3.one FUNCT_3.one) (EUCLID.point2 FUNCT_3.one ∅) ∪
    LSeg2 (EUCLID.point2 FUNCT_3.one ∅) (EUCLID.point2 ∅ ∅))

theorem R2_unit_square_subset : R2_unit_square.{u} ⊆ TOP_REAL_2.{u}.carrier := by
  intro x hx
  rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
  · rcases (XBOOLE_0.def3 _ _ x).mp h1 with h | h
    · exact RLTOPSP1.LSeg_sub _ _ _ x h
    · exact RLTOPSP1.LSeg_sub _ _ _ x h
  · rcases (XBOOLE_0.def3 _ _ x).mp h2 with h | h
    · exact RLTOPSP1.LSeg_sub _ _ _ x h
    · exact RLTOPSP1.LSeg_sub _ _ _ x h

/-! ## Section 2: Line Segment Properties (`Lm1`, `Th3`–`Th8`) -/

/-- `TOPREAL1:Lm1`: if `p ∈ LSeg(p1, p2)`, then `LSeg(p1, p) ⊆ LSeg(p1, p2)`. -/
theorem lm1 {n p p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hpin : p ∈ LSegN n hn p1 p2) :
    LSegN n hn p1 p ⊆ LSegN n hn p1 p2 := by
  intro x hx
  obtain ⟨r0, hr0R, hr0_0, hr0_1, hp_eq⟩ := (LSegN_mem hn hp1 hp2).mp hpin
  obtain ⟨s, hsR, hs_0, hs_1, hx_eq⟩ := (LSegN_mem hn hp1 hp).mp hx
  have h1r0R := XREAL_0.sub_isReal one_isReal hr0R
  have h1sR := XREAL_0.sub_isReal one_isReal hsR
  have hsr0R := XREAL_0.mul_isReal hsR hr0R
  have hsr0_0 : (∅ : TarskiSet.{u}) ≤ᵉ s *ᶜ r0 := XREAL_1.th127 hsR hr0R hs_0 hr0_0
  have hsr0_1 : s *ᶜ r0 ≤ᵉ FUNCT_3.one := by
    have h1 := XREAL_1.th64 hsR one_isReal hr0R hs_1 hr0_0
    rw [one_mul_c hr0R] at h1
    exact XXREAL_0.th2 (realE hsr0R) (realE hr0R) (realE one_isReal) h1 hr0_1
  refine (LSegN_mem hn hp1 hp2).mpr ⟨s *ᶜ r0, hsr0R, hsr0_0, hsr0_1, ?_⟩
  rw [hx_eq, hp_eq,
      EUCLID.th32 hn hsR (tr_smul_mem hn h1r0R hp1) (tr_smul_mem hn hr0R hp2),
      ← EUCLID.th30 hn hsR h1r0R hp1,
      ← EUCLID.th30 hn hsR hr0R hp2,
      ← EUCLID.th26 hn (tr_smul_mem hn h1sR hp1)
        (tr_smul_mem hn (XREAL_0.mul_isReal hsR h1r0R) hp1)
        (tr_smul_mem hn hsr0R hp2),
      ← EUCLID.th33 hn h1sR (XREAL_0.mul_isReal hsR h1r0R) hp1]
  have hcoeff : (FUNCT_3.one -ᶜ s) +ᶜ s *ᶜ (FUNCT_3.one -ᶜ r0) = FUNCT_3.one -ᶜ s *ᶜ r0 := by
    rw [XCMPLX_1.th40 (realC hsR) one_isComplex (realC hr0R), mul_one_c hsR]
    exact (XCMPLX_1.th39 one_isComplex (realC hsR) (realC hsr0R)).symm
  rw [hcoeff]

/-- `TOPREAL1:3` (`Th3`): `p1`1 ≤ p2`1 ∧ p ∈ LSeg(p1, p2) → p1`1 ≤ p`1 ∧ p`1 ≤ p2`1`. -/
theorem th3 {p p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOP_REAL_2.{u}.carrier)
    (hle : EUCLID.coord1 p1 ≤ᵉ EUCLID.coord1 p2)
    (hpin : p ∈ LSeg2 p1 p2) :
    EUCLID.coord1 p1 ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord1 p ≤ᵉ EUCLID.coord1 p2 := by
  obtain ⟨r, hr, hr0, hr1, rfl⟩ := (LSegN_mem EUCLID.two_isNatural hp1 hp2).mp hpin
  have h1r : XREAL_0.isReal (FUNCT_3.one -ᶜ r) := XREAL_0.sub_isReal one_isReal hr
  have ha := coord1_isReal hp1
  have hb := coord1_isReal hp2
  have hsm1 := tr_smul_mem EUCLID.two_isNatural h1r hp1
  have hsm2 := tr_smul_mem EUCLID.two_isNatural hr hp2
  have hc : EUCLID.coord1 (ALGSTR_0.add TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) p1)
      (RLVECT_1.smul TOP_REAL_2.{u}.toRLSStruct r p2)) =
      (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord1 p1 +ᶜ r *ᶜ EUCLID.coord1 p2 := by
    rw [EUCLID.th55 hsm1 hsm2, (EUCLID.th52 _ _).1,
        EUCLID.th57 h1r hp1, (EUCLID.th52 _ _).1,
        EUCLID.th57 hr hp2, (EUCLID.th52 _ _).1]
  rw [hc]
  have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hr one_isReal hr1
  have hba0 : (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord1 p2 -ᶜ EUCLID.coord1 p1 := XREAL_1.th48 ha hb hle
  constructor
  · rw [convex_comb_eq_add hr ha hb]
    have hprodR := XREAL_0.mul_isReal hr (XREAL_0.sub_isReal hb ha)
    have hprod : (∅ : TarskiSet.{u}) ≤ᵉ r *ᶜ (EUCLID.coord1 p2 -ᶜ EUCLID.coord1 p1) :=
      XREAL_1.th127 hr (XREAL_0.sub_isReal hb ha) hr0 hba0
    have := (XREAL_1.th6 zero_isReal hprodR ha).mp hprod
    rwa [zero_add_c ha, XCMPLX_0.add_comm (realC hprodR) (realC ha)] at this
  · rw [convex_comb_eq_sub hr ha hb]
    have hprodR := XREAL_0.mul_isReal h1r (XREAL_0.sub_isReal hb ha)
    have hprod : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ r) *ᶜ (EUCLID.coord1 p2 -ᶜ EUCLID.coord1 p1) :=
      XREAL_1.th127 h1r (XREAL_0.sub_isReal hb ha) h1r0 hba0
    exact XREAL_1.th43 hprodR hb hprod

/-- `TOPREAL1:4` (`Th4`): `p1`2 ≤ p2`2 ∧ p ∈ LSeg(p1, p2) → p1`2 ≤ p`2 ∧ p`2 ≤ p2`2`. -/
theorem th4 {p p1 p2 : TarskiSet.{u}}
    (hp1 : p1 ∈ TOP_REAL_2.{u}.carrier) (hp2 : p2 ∈ TOP_REAL_2.{u}.carrier)
    (hle : EUCLID.coord2 p1 ≤ᵉ EUCLID.coord2 p2)
    (hpin : p ∈ LSeg2 p1 p2) :
    EUCLID.coord2 p1 ≤ᵉ EUCLID.coord2 p ∧ EUCLID.coord2 p ≤ᵉ EUCLID.coord2 p2 := by
  obtain ⟨r, hr, hr0, hr1, rfl⟩ := (LSegN_mem EUCLID.two_isNatural hp1 hp2).mp hpin
  have h1r : XREAL_0.isReal (FUNCT_3.one -ᶜ r) := XREAL_0.sub_isReal one_isReal hr
  have ha := coord2_isReal hp1
  have hb := coord2_isReal hp2
  have hsm1 := tr_smul_mem EUCLID.two_isNatural h1r hp1
  have hsm2 := tr_smul_mem EUCLID.two_isNatural hr hp2
  have hc : EUCLID.coord2 (ALGSTR_0.add TOP_REAL_2.{u}.toAddMagma
      (RLVECT_1.smul TOP_REAL_2.{u}.toRLSStruct (FUNCT_3.one -ᶜ r) p1)
      (RLVECT_1.smul TOP_REAL_2.{u}.toRLSStruct r p2)) =
      (FUNCT_3.one -ᶜ r) *ᶜ EUCLID.coord2 p1 +ᶜ r *ᶜ EUCLID.coord2 p2 := by
    rw [EUCLID.th55 hsm1 hsm2, (EUCLID.th52 _ _).2,
        EUCLID.th57 h1r hp1, (EUCLID.th52 _ _).2,
        EUCLID.th57 hr hp2, (EUCLID.th52 _ _).2]
  rw [hc]
  have h1r0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r := XREAL_1.th48 hr one_isReal hr1
  have hba0 : (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord2 p2 -ᶜ EUCLID.coord2 p1 := XREAL_1.th48 ha hb hle
  constructor
  · rw [convex_comb_eq_add hr ha hb]
    have hprodR := XREAL_0.mul_isReal hr (XREAL_0.sub_isReal hb ha)
    have hprod : (∅ : TarskiSet.{u}) ≤ᵉ r *ᶜ (EUCLID.coord2 p2 -ᶜ EUCLID.coord2 p1) :=
      XREAL_1.th127 hr (XREAL_0.sub_isReal hb ha) hr0 hba0
    have := (XREAL_1.th6 zero_isReal hprodR ha).mp hprod
    rwa [zero_add_c ha, XCMPLX_0.add_comm (realC hprodR) (realC ha)] at this
  · rw [convex_comb_eq_sub hr ha hb]
    have hprodR := XREAL_0.mul_isReal h1r (XREAL_0.sub_isReal hb ha)
    have hprod : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one -ᶜ r) *ᶜ (EUCLID.coord2 p2 -ᶜ EUCLID.coord2 p1) :=
      XREAL_1.th127 h1r (XREAL_0.sub_isReal hb ha) h1r0 hba0
    exact XREAL_1.th43 hprodR hb hprod

/-- `TOPREAL1:5` (`Th5`): if `p ∈ LSeg(p1, p2)`, then `LSeg(p1, p2) = LSeg(p1, p) ∪ LSeg(p, p2)`. -/
theorem th5 {n p p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hpin : p ∈ LSegN n hn p1 p2) :
    LSegN n hn p1 p2 = LSegN n hn p1 p ∪ LSegN n hn p p2 := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def3]
  constructor
  · intro hx
    obtain ⟨r0, hr0R, hr0_0, hr0_1, hp_eq⟩ := (LSegN_mem hn hp1 hp2).mp hpin
    obtain ⟨r, hrR, hr_0, hr_1, hx_eq⟩ := (LSegN_mem hn hp1 hp2).mp hx
    rcases le_total_r hrR hr0R with hle | hge
    · left
      by_cases hr0z : r0 = (∅ : TarskiSet.{u})
      · have hrz : r = (∅ : TarskiSet.{u}) :=
          XXREAL_0.th1 (realE hrR) (realE zero_isReal) (hr0z ▸ hle) hr_0
        have hx1 : x = p1 := by
          rw [hx_eq, hrz, sub_zero_c one_isReal, (EUCLID.th29 hn hp1).1, (EUCLID.th29 hn hp2).2,
              (EUCLID.th27 hn hp1).2]
        rw [hx1]; exact RLTOPSP1.th68 hV hp1 hp
      · have hmuR : XREAL_0.isReal (r /ᶜ r0) := XREAL_0.div_isReal hrR hr0R
        have hmu0 : (∅ : TarskiSet.{u}) ≤ᵉ r /ᶜ r0 := XREAL_1.th136 hrR hr0R hr_0 hr0_0
        have hmu1 : r /ᶜ r0 ≤ᵉ FUNCT_3.one := XREAL_1.th183 hrR hr0R hr_0 hle
        refine (LSegN_mem hn hp1 hp).mpr ⟨r /ᶜ r0, hmuR, hmu0, hmu1, ?_⟩
        rw [hx_eq, hp_eq,
            EUCLID.th32 hn hmuR
              (tr_smul_mem hn (XREAL_0.sub_isReal one_isReal hr0R) hp1)
              (tr_smul_mem hn hr0R hp2),
            ← EUCLID.th30 hn hmuR (XREAL_0.sub_isReal one_isReal hr0R) hp1,
            ← EUCLID.th30 hn hmuR hr0R hp2,
            ← EUCLID.th26 hn
              (tr_smul_mem hn (XREAL_0.sub_isReal one_isReal hmuR) hp1)
              (tr_smul_mem hn (XREAL_0.mul_isReal hmuR (XREAL_0.sub_isReal one_isReal hr0R)) hp1)
              (tr_smul_mem hn (XREAL_0.mul_isReal hmuR hr0R) hp2),
            ← EUCLID.th33 hn (XREAL_0.sub_isReal one_isReal hmuR)
              (XREAL_0.mul_isReal hmuR (XREAL_0.sub_isReal one_isReal hr0R)) hp1]
        have hm1 : (r /ᶜ r0) *ᶜ r0 = r := XCMPLX_1.th87 (realC hrR) (realC hr0R) hr0z
        have hm2 : (FUNCT_3.one -ᶜ r /ᶜ r0) +ᶜ (r /ᶜ r0) *ᶜ (FUNCT_3.one -ᶜ r0) = FUNCT_3.one -ᶜ r := by
          rw [XCMPLX_1.th40 (realC hmuR) one_isComplex (realC hr0R), mul_one_c hmuR, hm1]
          exact (XCMPLX_1.th39 one_isComplex (realC hmuR) (realC hrR)).symm
        rw [hm1, hm2]
    · right
      by_cases hr01 : r0 = FUNCT_3.one
      · have hr1eq : r = FUNCT_3.one :=
          XXREAL_0.th1 (realE hrR) (realE one_isReal) hr_1 (hr01 ▸ hge)
        have hx2 : x = p2 := by
          rw [hx_eq, hr1eq, sub_self_c one_isReal, (EUCLID.th29 hn hp1).2, (EUCLID.th29 hn hp2).1,
              (EUCLID.th27 hn hp2).1]
        rw [hx2]; exact (LSegN_symm hn hp hp2 ▸ RLTOPSP1.th68 hV hp2 hp)
      · have h1r0R : XREAL_0.isReal (FUNCT_3.one -ᶜ r0) := XREAL_0.sub_isReal one_isReal hr0R
        have h1r0_ne : FUNCT_3.one -ᶜ r0 ≠ (∅ : TarskiSet.{u}) := fun h =>
          hr01 (XCMPLX_1.th15 one_isComplex (realC hr0R) h).symm
        have h1r0_0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r0 := XREAL_1.th48 hr0R one_isReal hr0_1
        have hnumR : XREAL_0.isReal (r -ᶜ r0) := XREAL_0.sub_isReal hrR hr0R
        have hnum0 : (∅ : TarskiSet.{u}) ≤ᵉ r -ᶜ r0 := XREAL_1.th48 hr0R hrR hge
        have hnum_le : r -ᶜ r0 ≤ᵉ FUNCT_3.one -ᶜ r0 := (XREAL_1.th9 hrR one_isReal hr0R).mp hr_1
        have hmuR : XREAL_0.isReal ((r -ᶜ r0) /ᶜ (FUNCT_3.one -ᶜ r0)) := XREAL_0.div_isReal hnumR h1r0R
        have hmu0 : (∅ : TarskiSet.{u}) ≤ᵉ (r -ᶜ r0) /ᶜ (FUNCT_3.one -ᶜ r0) := XREAL_1.th136 hnumR h1r0R hnum0 h1r0_0
        have hmu1 : (r -ᶜ r0) /ᶜ (FUNCT_3.one -ᶜ r0) ≤ᵉ FUNCT_3.one := XREAL_1.th183 hnumR h1r0R hnum0 hnum_le
        refine (LSegN_mem hn hp hp2).mpr ⟨(r -ᶜ r0) /ᶜ (FUNCT_3.one -ᶜ r0), hmuR, hmu0, hmu1, ?_⟩
        let mu := (r -ᶜ r0) /ᶜ (FUNCT_3.one -ᶜ r0)
        have h1muR : XREAL_0.isReal (FUNCT_3.one -ᶜ mu) := XREAL_0.sub_isReal one_isReal hmuR
        have hmul : mu *ᶜ (FUNCT_3.one -ᶜ r0) = r -ᶜ r0 :=
          XCMPLX_1.th87 (realC hnumR) (realC h1r0R) h1r0_ne
        have h1mu_eq : (FUNCT_3.one -ᶜ mu) *ᶜ (FUNCT_3.one -ᶜ r0) = FUNCT_3.one -ᶜ r := by
          rw [sub_mul_c one_isReal hmuR h1r0R, one_mul_c h1r0R, hmul,
              XCMPLX_1.th37 (realC h1r0R) (realC hrR) (realC hr0R),
              ← XCMPLX_1.th29 (realC h1r0R) (realC hr0R) (realC hrR),
              ← XCMPLX_1.th27 one_isComplex (realC hr0R)]
        have h2mu_eq : (FUNCT_3.one -ᶜ mu) *ᶜ r0 +ᶜ mu = r := by
          have hmu1eq : (FUNCT_3.one -ᶜ mu) *ᶜ r0 +ᶜ mu = (FUNCT_3.one -ᶜ mu) *ᶜ r0 +ᶜ mu *ᶜ FUNCT_3.one := by
            rw [mul_one_c hmuR]
          rw [hmu1eq, convex_comb_eq_add hmuR hr0R one_isReal, hmul,
              XCMPLX_0.add_comm (realC hr0R) (realC hnumR),
              ← XCMPLX_1.th27 (realC hrR) (realC hr0R)]
        rw [hx_eq, hp_eq,
            EUCLID.th32 hn h1muR (tr_smul_mem hn h1r0R hp1) (tr_smul_mem hn hr0R hp2),
            ← EUCLID.th30 hn h1muR h1r0R hp1,
            ← EUCLID.th30 hn h1muR hr0R hp2,
            EUCLID.th26 hn
              (tr_smul_mem hn (XREAL_0.mul_isReal h1muR h1r0R) hp1)
              (tr_smul_mem hn (XREAL_0.mul_isReal h1muR hr0R) hp2)
              (tr_smul_mem hn hmuR hp2),
            ← EUCLID.th33 hn (XREAL_0.mul_isReal h1muR hr0R) hmuR hp2,
            h1mu_eq, h2mu_eq]
  · rintro (hx1 | hx2)
    · exact lm1 hn hp hp1 hp2 hpin x hx1
    · have hpin2 : p ∈ LSegN n hn p2 p1 := LSegN_symm hn hp2 hp1 ▸ hpin
      have hx2' : x ∈ LSegN n hn p2 p := LSegN_symm hn hp2 hp ▸ hx2
      rw [LSegN_symm hn hp1 hp2]
      exact lm1 hn hp hp2 hp1 hpin2 x hx2'

/-- `TOPREAL1:6` (`Th6`): if `q1, q2 ∈ LSeg(p1, p2)`, then `LSeg(q1, q2) ⊆ LSeg(p1, p2)`. -/
theorem th6 {n p1 p2 q1 q2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hq1 : q1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hq2 : q2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hq1in : q1 ∈ LSegN n hn p1 p2) (hq2in : q2 ∈ LSegN n hn p1 p2) :
    LSegN n hn q1 q2 ⊆ LSegN n hn p1 p2 := by
  have h5 := th5 hn hq1 hp1 hp2 hq1in
  rcases (XBOOLE_0.def3 _ _ q2).mp (h5 ▸ hq2in) with hq2_1 | hq2_2
  · have hq2_1' : q2 ∈ LSegN n hn q1 p1 := LSegN_symm hn hq1 hp1 ▸ hq2_1
    intro x hx
    have hx' : x ∈ LSegN n hn q1 p1 := lm1 hn hq2 hq1 hp1 hq2_1' x hx
    have hx'' : x ∈ LSegN n hn p1 q1 := LSegN_symm hn hp1 hq1 ▸ hx'
    exact lm1 hn hq1 hp1 hp2 hq1in x hx''
  · intro x hx
    have hx' : x ∈ LSegN n hn q1 p2 := lm1 hn hq2 hq1 hp2 hq2_2 x hx
    rw [h5]; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx')

/-- `TOPREAL1:7` (`Th7`): if `p, q ∈ LSeg(p1, p2)`, then
    `LSeg(p1, p2) = LSeg(p1, p) ∪ LSeg(p, q) ∪ LSeg(q, p2)`. -/
theorem th7 {n p q p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier) (hq : q ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hpin : p ∈ LSegN n hn p1 p2) (hqin : q ∈ LSegN n hn p1 p2) :
    LSegN n hn p1 p2 = (LSegN n hn p1 p ∪ LSegN n hn p q) ∪ LSegN n hn q p2 := by
  have h5p := th5 hn hp hp1 hp2 hpin
  have h5q := th5 hn hq hp1 hp2 hqin
  have hsub : (LSegN n hn p1 p ∪ LSegN n hn p q) ∪ LSegN n hn q p2 ⊆ LSegN n hn p1 p2 := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hx12 | hx3
    · rcases (XBOOLE_0.def3 _ _ x).mp hx12 with hx1 | hx2
      · exact lm1 hn hp hp1 hp2 hpin x hx1
      · exact th6 hn hp1 hp2 hp hq hpin hqin x hx2
    · rw [h5q]; exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx3)
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have hq_split : q ∈ LSegN n hn p1 p ∪ LSegN n hn p p2 := h5p ▸ hqin
    rcases (XBOOLE_0.def3 _ _ q).mp hq_split with hq1 | hq2
    · have hx_split : x ∈ LSegN n hn p1 q ∪ LSegN n hn q p2 := h5q ▸ hx
      rcases (XBOOLE_0.def3 _ _ x).mp hx_split with hx1 | hx2
      · have hx1' : x ∈ LSegN n hn p1 p := lm1 hn hq hp1 hp hq1 x hx1
        exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx1')))
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx2)
    · have hx_split : x ∈ LSegN n hn p1 p ∪ LSegN n hn p p2 := h5p ▸ hx
      rcases (XBOOLE_0.def3 _ _ x).mp hx_split with hx1 | hx2
      · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx1)))
      · have h5pq := th5 hn hq hp hp2 hq2
        rcases (XBOOLE_0.def3 _ _ x).mp (h5pq ▸ hx2) with hx2a | hx2b
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inr hx2a)))
        · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr hx2b)
  · exact hsub x

/-- Helper: in `TOP-REAL n`, if `p1 ≠ p2` and `(1 - r1)*p1 + r1*p2 = (1 - r2)*p1 + r2*p2`,
    then `r1 = r2`. -/
private theorem lseg_param_unique {n p1 p2 r1 r2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hne : p1 ≠ p2) (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (heq : ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r1) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r1 p2) =
      ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r2) p1)
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r2 p2)) :
    r1 = r2 := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  have hdiff : RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (r2 -ᶜ r1) p1 =
      RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (r2 -ᶜ r1) p2 := by
    have h1 : (FUNCT_3.one -ᶜ r1) -ᶜ (FUNCT_3.one -ᶜ r2) = r2 -ᶜ r1 := by
      rw [XCMPLX_1.th37 (realC (XREAL_0.sub_isReal one_isReal hr1)) one_isComplex (realC hr2),
          XCMPLX_1.th21 one_isComplex (realC hr1) one_isComplex,
          sub_self_c one_isReal,
          XCMPLX_0.def8 ∅ r1, zero_add_c (XREAL_0.neg_isReal hr1),
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (realC hr1)) (realC hr2),
          ← XCMPLX_0.def8 r2 r1]
    have ha1 := tr_smul_mem hn (XREAL_0.sub_isReal one_isReal hr1) hp1
    have ha2 := tr_smul_mem hn hr1 hp2
    have hb1 := tr_smul_mem hn (XREAL_0.sub_isReal one_isReal hr2) hp1
    have hb2 := tr_smul_mem hn hr2 hp2
    have hneg_a2 := tr_neg_mem hn ha2
    have hneg_b1 := tr_neg_mem hn hb1
    have hstep1 : ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r1) p1)
        (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r2) p1)) =
      ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
        (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r2 p2)
        (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r1 p2)) := by
      have h0 := congrArg (fun z => ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma z
        (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r2) p1))
          (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r1 p2)))) heq
      have hadd_neg : ∀ q, q ∈ (EUCLID.TOP_REAL n hn).carrier →
          ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma q (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr q) =
            (EUCLID.TOP_REAL n hn).ZeroF := fun q hq => by
        rw [← ALGSTR_0.sub, EUCLID.th42 hn hq]
      have hL : ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r1) p1)
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r1 p2))
          (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r2) p1))
            (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r1 p2))) =
        ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r1) p1)
          (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r2) p1)) := by
        rw [EUCLID.th26 hn ha1 ha2 (tr_add_mem hn hneg_b1 hneg_a2),
            hV.2.1 _ _ (mem_elem hneg_b1) (mem_elem hneg_a2),
            ← EUCLID.th26 hn ha2 hneg_a2 hneg_b1,
            hadd_neg _ ha2,
            (EUCLID.th27 hn hneg_b1).1]
      have hR : ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r2) p1)
            (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r2 p2))
          (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r2) p1))
            (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r1 p2))) =
        ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r2 p2)
          (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r1 p2)) := by
        rw [hV.2.1 _ _ (mem_elem hb1) (mem_elem hb2),
            EUCLID.th26 hn hb2 hb1 (tr_add_mem hn hneg_b1 hneg_a2),
            ← EUCLID.th26 hn hb1 hneg_b1 hneg_a2,
            hadd_neg _ hb1,
            (EUCLID.th27 hn hneg_a2).1]
      rw [hL, hR] at h0; exact h0
    change ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr _ _ =
      ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr _ _ at hstep1
    rw [← EUCLID.th50 hn (XREAL_0.sub_isReal one_isReal hr1) (XREAL_0.sub_isReal one_isReal hr2) hp1,
        ← EUCLID.th50 hn hr2 hr1 hp2, h1] at hstep1
    exact hstep1
  have hzero := EUCLID.th34 hn (XREAL_0.sub_isReal hr2 hr1) hp1 hp2 hdiff
  rcases hzero with h0 | heq12
  · exact (XCMPLX_1.th15 (realC hr2) (realC hr1) h0).symm
  · exact absurd heq12 hne

/-- `TOPREAL1:8` (`Th8`): if `p ∈ LSeg(p1, p2)`, then `LSeg(p1, p) ∩ LSeg(p, p2) = {p}`. -/
theorem th8 {n p p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp : p ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hpin : p ∈ LSegN n hn p1 p2) :
    LSegN n hn p1 p ∩ LSegN n hn p p2 = TARSKI.singleton p := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, TARSKI.def1]
  constructor
  · rintro ⟨hx1, hx2⟩
    by_cases h12 : p1 = p2
    · subst h12
      have hsing := RLTOPSP1.th70 hV hp1
      have hp_eq : p = p1 := (TARSKI.def1 p1 p).mp (hsing ▸ hpin)
      subst hp_eq
      exact (TARSKI.def1 p x).mp (hsing ▸ hx1)
    · obtain ⟨r0, hr0R, hr0_0, hr0_1, hp_eq⟩ := (LSegN_mem hn hp1 hp2).mp hpin
      obtain ⟨s, hsR, _, hs_1, hx1_eq⟩ := (LSegN_mem hn hp1 hp).mp hx1
      obtain ⟨t, htR, ht_0, _, hx2_eq⟩ := (LSegN_mem hn hp hp2).mp hx2
      have h1r0R := XREAL_0.sub_isReal one_isReal hr0R
      have h1sR := XREAL_0.sub_isReal one_isReal hsR
      have h1tR := XREAL_0.sub_isReal one_isReal htR
      have hx_s : x = ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ s *ᶜ r0) p1)
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (s *ᶜ r0) p2) := by
        rw [hx1_eq, hp_eq,
            EUCLID.th32 hn hsR (tr_smul_mem hn h1r0R hp1) (tr_smul_mem hn hr0R hp2),
            ← EUCLID.th30 hn hsR h1r0R hp1,
            ← EUCLID.th30 hn hsR hr0R hp2,
            ← EUCLID.th26 hn (tr_smul_mem hn h1sR hp1)
              (tr_smul_mem hn (XREAL_0.mul_isReal hsR h1r0R) hp1)
              (tr_smul_mem hn (XREAL_0.mul_isReal hsR hr0R) hp2),
            ← EUCLID.th33 hn h1sR (XREAL_0.mul_isReal hsR h1r0R) hp1]
        have hcoeff : (FUNCT_3.one -ᶜ s) +ᶜ s *ᶜ (FUNCT_3.one -ᶜ r0) = FUNCT_3.one -ᶜ s *ᶜ r0 := by
          rw [XCMPLX_1.th40 (realC hsR) one_isComplex (realC hr0R), mul_one_c hsR]
          exact (XCMPLX_1.th39 one_isComplex (realC hsR) (realC (XREAL_0.mul_isReal hsR hr0R))).symm
        rw [hcoeff]
      have hx_t : x = ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ ((FUNCT_3.one -ᶜ t) *ᶜ r0 +ᶜ t)) p1)
          (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct ((FUNCT_3.one -ᶜ t) *ᶜ r0 +ᶜ t) p2) := by
        rw [hx2_eq, hp_eq,
            EUCLID.th32 hn h1tR (tr_smul_mem hn h1r0R hp1) (tr_smul_mem hn hr0R hp2),
            ← EUCLID.th30 hn h1tR h1r0R hp1,
            ← EUCLID.th30 hn h1tR hr0R hp2,
            EUCLID.th26 hn
              (tr_smul_mem hn (XREAL_0.mul_isReal h1tR h1r0R) hp1)
              (tr_smul_mem hn (XREAL_0.mul_isReal h1tR hr0R) hp2)
              (tr_smul_mem hn htR hp2),
            ← EUCLID.th33 hn (XREAL_0.mul_isReal h1tR hr0R) htR hp2]
        have hcoeff : (FUNCT_3.one -ᶜ t) *ᶜ (FUNCT_3.one -ᶜ r0) =
            FUNCT_3.one -ᶜ ((FUNCT_3.one -ᶜ t) *ᶜ r0 +ᶜ t) := by
          rw [XCMPLX_1.th40 (realC h1tR) one_isComplex (realC hr0R), mul_one_c h1tR,
              XCMPLX_1.th36 one_isComplex (realC (XREAL_0.mul_isReal h1tR hr0R)) (realC htR),
              XCMPLX_1.th21 one_isComplex (realC (XREAL_0.mul_isReal h1tR hr0R)) (realC htR)]
        rw [hcoeff]
      have hsr0_eq : s *ᶜ r0 = (FUNCT_3.one -ᶜ t) *ᶜ r0 +ᶜ t :=
        lseg_param_unique hn hp1 hp2 h12 (XREAL_0.mul_isReal hsR hr0R)
          (XREAL_0.add_isReal (XREAL_0.mul_isReal h1tR hr0R) htR) (hx_s.symm.trans hx_t)
      have hsr0_le : s *ᶜ r0 ≤ᵉ r0 := by
        have := XREAL_1.th64 hsR one_isReal hr0R hs_1 hr0_0
        rwa [one_mul_c hr0R] at this
      have hr0_le : r0 ≤ᵉ (FUNCT_3.one -ᶜ t) *ᶜ r0 +ᶜ t := by
        have h1r0_0 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one -ᶜ r0 := XREAL_1.th48 hr0R one_isReal hr0_1
        have hprodR := XREAL_0.mul_isReal htR h1r0R
        have hprod : (∅ : TarskiSet.{u}) ≤ᵉ t *ᶜ (FUNCT_3.one -ᶜ r0) :=
          XREAL_1.th127 htR h1r0R ht_0 h1r0_0
        have ht1eq : (FUNCT_3.one -ᶜ t) *ᶜ r0 +ᶜ t = (FUNCT_3.one -ᶜ t) *ᶜ r0 +ᶜ t *ᶜ FUNCT_3.one := by
          rw [mul_one_c htR]
        rw [ht1eq, convex_comb_eq_add htR hr0R one_isReal]
        have := (XREAL_1.th6 zero_isReal hprodR hr0R).mp hprod
        rwa [zero_add_c hr0R, XCMPLX_0.add_comm (realC hprodR) (realC hr0R)] at this
      have hsr0_eq_r0 : s *ᶜ r0 = r0 :=
        XXREAL_0.th1 (realE (XREAL_0.mul_isReal hsR hr0R)) (realE hr0R) hsr0_le (hsr0_eq ▸ hr0_le)
      rw [hx_s, hsr0_eq_r0, hp_eq]
  · rintro rfl
    exact ⟨LSegN_symm hn hp1 hp ▸ RLTOPSP1.th68 hV hp hp1, RLTOPSP1.th68 hV hp hp2⟩

/-! ## Section 3: `TOP-REAL n` Registrations -/

/-- `TOPREAL1:Lm2`: `T is T_2 ↔ the TopStruct of T is T_2`. -/
theorem lm2 (T : PRE_TOPC.TopStruct.{u}) : PRE_TOPC.isT2 T ↔ PRE_TOPC.isT2 T := Iff.rfl

/-- Registration: `the carrier of TOP-REAL n` is functional (every element is a function). -/
theorem TOP_REAL_carrier_functional {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FUNCT_1.isFunctional (EUCLID.TOP_REAL n hn).carrier := by
  intro x hx
  exact (EUCLID.th24 hn hx).1.1

/-- Registration: `TOP-REAL n` is `T_2`. -/
theorem TOP_REAL_isT2 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    PRE_TOPC.isT2 (EUCLID.TOP_REAL n hn).toTopStruct := by
  rw [EUCLID.def8_top hn]
  exact PCOMPS_1.th34 (EUCLID.Euclid_nonempty hn) (EUCLID.Euclid_isMetrSpace hn)


/-! ## Section 4: Line Segments as Arcs and Unit Square Sides (`Th9`–`Th20`) -/

private theorem euclid_dist_eq {n x y : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hx : x ∈ (EUCLID.TOP_REAL n hn).carrier) (hy : y ∈ (EUCLID.TOP_REAL n hn).carrier) :
    METRIC_1.dist (EUCLID.Euclid n) x y = EUCLID.norm (VALUED_1.fsub x y) := by
  have hxR : x ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hx
  have hyR : y ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hy
  exact EUCLID.def6 hxR hyR

/-- `TOPREAL1:9` (`Th9`): if `p1 ≠ p2` in `TOP-REAL n`, then `LSeg(p1, p2) is_an_arc_of p1, p2`. -/
theorem th9 {n p1 p2 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier) (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hne : p1 ≠ p2) :
    isAnArcOf (EUCLID.TOP_REAL n hn).toTopStruct (LSegN n hn p1 p2) p1 p2 := by
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  let P := LSegN n hn p1 p2
  have hPsub : P ⊆ (EUCLID.TOP_REAL n hn).carrier := RLTOPSP1.LSeg_sub _ _ _
  have hPsubR : P ⊆ EUCLID.REALn n := EUCLID.th22 hn ▸ hPsub
  have hp1P : p1 ∈ P := RLTOPSP1.th68 hV hp1 hp2
  have hPne : P ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff p1).mp (h ▸ hp1P)
  let phi : TarskiSet.{u} → TarskiSet.{u} := fun r =>
    ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2)
  have hphi_mem : ∀ r, r ∈ BORSUK_1.I01.{u}.carrier → phi r ∈ P := by
    intro r hr
    have hrR : XREAL_0.isReal r := BORSUK_1.unitInterval_subset_REAL r hr
    have ⟨hr0, hr1⟩ := (BORSUK_1.th43 hrR).mpr hr
    exact (LSegN_mem hn hp1 hp2).mpr ⟨r, hrR, hr0, hr1, rfl⟩
  let f : TarskiSet.{u} :=
    AXIOMS.sep (ZFMISC_1.product BORSUK_1.I01.{u}.carrier P)
      (fun z => ∃ r, r ∈ BORSUK_1.I01.{u}.carrier ∧ z = TARSKI.pair r (phi r))
  have hf_rel : RELAT_1.isRelation f := fun z hz => by
    obtain ⟨r, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    exact ⟨r, phi r, rfl⟩
  have hf_pair : ∀ x y, TARSKI.pair x y ∈ f ↔ x ∈ BORSUK_1.I01.{u}.carrier ∧ y = phi x := by
    intro x y
    rw [AXIOMS.sep_iff, ZFMISC_1.th87]
    constructor
    · rintro ⟨_, r, hr, hpeq⟩
      obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hpeq
      exact ⟨hr, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨⟨hx, hphi_mem x hx⟩, x, hx, rfl⟩
  have hf_fn_prop : FUNCT_1.isFunctionLike f := fun x y1 y2 h1 h2 => by
    rw [((hf_pair x y1).mp h1).2, ((hf_pair x y2).mp h2).2]
  have hf_fun : FUNCT_1.isFunction f := ⟨hf_rel, hf_fn_prop⟩
  have hf_dom : RELAT_1.dom f = BORSUK_1.I01.{u}.carrier := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩; exact ((hf_pair x y).mp hy).1
    · intro hx; exact ⟨phi x, (hf_pair x (phi x)).mpr ⟨hx, rfl⟩⟩
  have hf_apply : ∀ r, r ∈ BORSUK_1.I01.{u}.carrier → FUNCT_1.apply f r = phi r := by
    intro r hr
    exact ((FUNCT_1.th1 hf_fun.2).mp ((hf_pair r (phi r)).mpr ⟨hr, rfl⟩)).2.symm
  have hf_rng : RELAT_1.rng f = P := by
    apply TARSKI.extensionality; intro y
    rw [FUNCT_1.def3 hf_fun.2]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ BORSUK_1.I01.{u}.carrier := hf_dom ▸ hr
      rw [hf_apply r hrI]; exact hphi_mem r hrI
    · intro hy
      obtain ⟨r, hrR, hr0, hr1, hy_eq⟩ := (LSegN_mem hn hp1 hp2).mp hy
      have hrI : r ∈ BORSUK_1.I01.{u}.carrier := (BORSUK_1.th43 hrR).mp ⟨hr0, hr1⟩
      exact ⟨r, hf_dom.symm ▸ hrI, hy_eq.trans (hf_apply r hrI).symm⟩
  have hf_fn : FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier
      (PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P).carrier := by
    refine ⟨⟨hf_fun, ?_⟩, fun _ => hf_dom, fun h => absurd h hPne⟩
    intro z hz; exact ((AXIOMS.sep_iff _ _ _).mp hz).1
  have hf_inj : FUNCT_1.isOneToOne f := by
    intro r1 r2 hr1 hr2 heq
    have hr1I : r1 ∈ BORSUK_1.I01.{u}.carrier := hf_dom ▸ hr1
    have hr2I : r2 ∈ BORSUK_1.I01.{u}.carrier := hf_dom ▸ hr2
    rw [hf_apply r1 hr1I, hf_apply r2 hr2I] at heq
    exact lseg_param_unique hn hp1 hp2 hne
      (BORSUK_1.unitInterval_subset_REAL r1 hr1I)
      (BORSUK_1.unitInterval_subset_REAL r2 hr2I) heq
  have hf0 : FUNCT_1.apply f (∅ : TarskiSet.{u}) = p1 := by
    rw [hf_apply ∅ BORSUK_1.zero01_mem_I01]
    change ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ ∅) p1)
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct ∅ p2) = p1
    rw [sub_zero_c one_isReal, (EUCLID.th29 hn hp1).1, (EUCLID.th29 hn hp2).2,
        (EUCLID.th27 hn hp1).2]
  have hf1 : FUNCT_1.apply f FUNCT_3.one = p2 := by
    rw [hf_apply FUNCT_3.one BORSUK_1.one01_mem_I01]
    change ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ FUNCT_3.one) p1)
      (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct FUNCT_3.one p2) = p2
    rw [sub_self_c one_isReal, (EUCLID.th29 hn hp1).2, (EUCLID.th29 hn hp2).1,
        (EUCLID.th27 hn hp2).1]
  -- Continuity of f via metric open balls
  have hf_cont : PRE_TOPC.isContinuous BORSUK_1.I01.{u}
      (PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P) f := by
    let M1 := TOPMETR.ClosedIntervalMSpace (∅ : TarskiSet.{u}) FUNCT_3.one zero_isReal one_isReal XREAL_0.lm8
    let M2 := TOPMETR.metrRestrict (EUCLID.Euclid n) P hPsubR
    have hI01_eq : BORSUK_1.I01.{u} = PCOMPS_1.TopSpaceMetr M1 := TOPMETR.th20.symm
    have hTP_eq : PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P =
        PCOMPS_1.TopSpaceMetr M2 := EUCLID.th63 hn hPsubR hPne rfl
    have hM1_sub : TOPMETR.isMetrSubSpace M1 METRIC_1.RealSpace.{u} :=
      TOPMETR.metrSub_isMetrSubSpace (RCOMP_1.closedInt_subset_REAL zero_isReal one_isReal)
    have hM2_sub : TOPMETR.isMetrSubSpace M2 (EUCLID.Euclid n) :=
      TOPMETR.metrSub_isMetrSubSpace hPsubR
    have hXY : (PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P).carrier = (∅ : TarskiSet.{u}) →
        BORSUK_1.I01.{u}.carrier = (∅ : TarskiSet.{u}) := fun h => absurd h hPne
    rw [TOPS_2.th43 hf_fn hXY]
    intro W hW hWopen
    rw [hTP_eq] at hWopen
    have hWopen' : W ∈ PCOMPS_1.Family_open_set M2 := hWopen
    have hWball := (PCOMPS_1.mem_Family_open_set_iff (PM := M2) hW).mp hWopen'
    have hInvSub : RELAT_1.invimage f W ⊆ M1.carrier := by
      intro x hx
      have hxd : x ∈ RELAT_1.dom f := ((FUNCT_1.def7 hf_fun.2).mp hx).1
      exact (hf_dom ▸ hxd : x ∈ BORSUK_1.I01.{u}.carrier)
    rw [hI01_eq]
    change RELAT_1.invimage f W ∈ PCOMPS_1.Family_open_set M1
    rw [PCOMPS_1.mem_Family_open_set_iff hInvSub]
    intro r0 hr0_inv
    have hr0_dom : r0 ∈ RELAT_1.dom f := ((FUNCT_1.def7 hf_fun.2).mp hr0_inv).1
    have hr0_I : r0 ∈ BORSUK_1.I01.{u}.carrier := hf_dom ▸ hr0_dom
    have hr0_R : XREAL_0.isReal r0 := BORSUK_1.unitInterval_subset_REAL r0 hr0_I
    have hfr0_W : FUNCT_1.apply f r0 ∈ W := ((FUNCT_1.def7 hf_fun.2).mp hr0_inv).2
    obtain ⟨eps, hepsR, hepsPos, hBeps⟩ := hWball (FUNCT_1.apply f r0) hfr0_W
    -- d = norm (p2 - p1) > 0
    have hp1R : p1 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp1
    have hp2R : p2 ∈ EUCLID.REALn n := EUCLID.th22 hn ▸ hp2
    let d := EUCLID.norm (VALUED_1.fsub p2 p1)
    have hdR : XREAL_0.isReal d := EUCLID.norm_isReal _
    have hd_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ d := EUCLID.th9 (EUCLID.th24 hn (EUCLID.th22 hn ▸ EUCLID.fsub_mem_REALn hn hp2R hp1R))
    have hd_ne0 : d ≠ (∅ : TarskiSet.{u}) := by
      intro hd0
      have := (EUCLID.th16 hn hp2R hp1R).mp hd0
      exact hne this.symm
    have hd_pos : (∅ : TarskiSet.{u}) <ᵉ d := ⟨hd_ge0, fun h => hd_ne0 h.symm⟩
    let delta := eps /ᶜ d
    have hdeltaR : XREAL_0.isReal delta := XREAL_0.div_isReal hepsR hdR
    have hdeltaPos : (∅ : TarskiSet.{u}) <ᵉ delta := XREAL_1.th139 hepsR hdR hepsPos hd_pos
    refine ⟨delta, hdeltaR, hdeltaPos, ?_⟩
    intro r hrB
    have hrM1 : r ∈ M1.carrier := METRIC_1.Ball_sub M1 r0 delta r hrB
    have hr_I : r ∈ BORSUK_1.I01.{u}.carrier := hrM1
    have hr_R : XREAL_0.isReal r := BORSUK_1.unitInterval_subset_REAL r hr_I
    have hd1_lt : METRIC_1.dist M1 r0 r <ᵉ delta :=
      ((METRIC_1.th11 (mem_elem hr0_I) (mem_elem hr_I)).mp hrB).2
    have hd1_eq : METRIC_1.dist M1 r0 r = COMPLEX1.cabs (r0 -ᶜ r) := by
      rw [hM1_sub.2 r0 r hr0_I hr_I,
          TOPMETR.th11 hr0_R hr_R rfl rfl]
    rw [hd1_eq] at hd1_lt
    -- Compute dist M2 (f r0) (f r) = |r0 - r| * d
    have hfr0_P : FUNCT_1.apply f r0 ∈ P := hW _ hfr0_W
    have hfr_P : FUNCT_1.apply f r ∈ P := by
      rw [hf_apply r hr_I]; exact hphi_mem r hr_I
    have hfr0_TR : FUNCT_1.apply f r0 ∈ (EUCLID.TOP_REAL n hn).carrier := hPsub _ hfr0_P
    have hfr_TR : FUNCT_1.apply f r ∈ (EUCLID.TOP_REAL n hn).carrier := hPsub _ hfr_P
    have hsub_eq : VALUED_1.fsub (FUNCT_1.apply f r0) (FUNCT_1.apply f r) =
        RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (r0 -ᶜ r)
          (ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr p2 p1) := by
      rw [← EUCLID.th69 hn hfr0_TR hfr_TR, hf_apply r0 hr0_I, hf_apply r hr_I]
      have h1r0R := XREAL_0.sub_isReal one_isReal hr0_R
      have h1rR := XREAL_0.sub_isReal one_isReal hr_R
      have ha1 := tr_smul_mem hn h1r0R hp1
      have ha2 := tr_smul_mem hn hr0_R hp2
      have hb1 := tr_smul_mem hn h1rR hp1
      have hb2 := tr_smul_mem hn hr_R hp2
      -- (phi r0) - (phi r) = ((1-r0) - (1-r))*p1 + (r0 - r)*p2 = (r0 - r)*(p2 - p1)
      have hneg_add : ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr
            (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
              (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1)
              (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2)) =
          ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1))
            (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2)) :=
        EUCLID.th38 hn hb1 hb2
      have hrearr : ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr (phi r0) (phi r) =
          ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
            (ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr
              (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r0) p1)
              (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct (FUNCT_3.one -ᶜ r) p1))
            (ALGSTR_0.sub (EUCLID.TOP_REAL n hn).toAddLoopStr
              (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r0 p2)
              (RLVECT_1.smul (EUCLID.TOP_REAL n hn).toRLSStruct r p2)) := by
        change ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma
          (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _)
          (ALGSTR_0.neg (EUCLID.TOP_REAL n hn).toAddLoopStr (ALGSTR_0.add (EUCLID.TOP_REAL n hn).toAddMagma _ _)) = _
        rw [hneg_add]
        have hnb1 := tr_neg_mem hn hb1
        have hnb2 := tr_neg_mem hn hb2
        rw [EUCLID.th26 hn ha1 ha2 (tr_add_mem hn hnb1 hnb2),
            ← EUCLID.th26 hn ha2 hnb1 hnb2,
            hV.2.1 _ _ (mem_elem ha2) (mem_elem hnb1),
            EUCLID.th26 hn hnb1 ha2 hnb2,
            ← EUCLID.th26 hn ha1 hnb1 (tr_add_mem hn ha2 hnb2)]
        rfl
      rw [hrearr,
          ← EUCLID.th50 hn h1r0R h1rR hp1,
          ← EUCLID.th50 hn hr0_R hr_R hp2]
      have h1diff : (FUNCT_3.one -ᶜ r0) -ᶜ (FUNCT_3.one -ᶜ r) = -ᶜ (r0 -ᶜ r) := by
        rw [XCMPLX_1.th37 (realC h1r0R) one_isComplex (realC hr_R),
            XCMPLX_1.th21 one_isComplex (realC hr0_R) one_isComplex,
            sub_self_c one_isReal,
            XCMPLX_0.def8 ∅ r0, zero_add_c (XREAL_0.neg_isReal hr0_R),
            XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (realC hr0_R)) (realC hr_R),
            ← XCMPLX_0.def8 r r0,
            ← XCMPLX_1.th142 (realC hr0_R) (realC hr_R)]
      rw [h1diff, (EUCLID.th40 hn (XREAL_0.sub_isReal hr0_R hr_R) hp1).1.symm,
          hV.2.1 _ _ (mem_elem (tr_neg_mem hn (tr_smul_mem hn (XREAL_0.sub_isReal hr0_R hr_R) hp1)))
            (mem_elem (tr_smul_mem hn (XREAL_0.sub_isReal hr0_R hr_R) hp2)),
          ← ALGSTR_0.sub,
          ← EUCLID.th49 hn (XREAL_0.sub_isReal hr0_R hr_R) hp2 hp1]
    have hd2_eq : METRIC_1.dist M2 (FUNCT_1.apply f r0) (FUNCT_1.apply f r) =
        COMPLEX1.cabs (r0 -ᶜ r) *ᶜ d := by
      rw [hM2_sub.2 _ _ hfr0_P hfr_P,
          euclid_dist_eq hn hfr0_TR hfr_TR, hsub_eq,
          EUCLID.th69 hn hp2 hp1,
          EUCLID.th65 hn (XREAL_0.sub_isReal hr0_R hr_R) (EUCLID.th22 hn ▸ EUCLID.fsub_mem_REALn hn hp2R hp1R),
          EUCLID.th11 (XREAL_0.sub_isReal hr0_R hr_R) (EUCLID.th24 hn (EUCLID.th22 hn ▸ EUCLID.fsub_mem_REALn hn hp2R hp1R))]
    have hd2_lt : METRIC_1.dist M2 (FUNCT_1.apply f r0) (FUNCT_1.apply f r) <ᵉ eps := by
      rw [hd2_eq]
      have hmul_lt := XREAL_1.th68 (COMPLEX1.cabs_isReal _) hdeltaR hdR hd_pos hd1_lt
      rwa [XCMPLX_1.th87 (realC hepsR) (realC hdR) hd_ne0] at hmul_lt
    have hfr_B : FUNCT_1.apply f r ∈ METRIC_1.Ball M2 (FUNCT_1.apply f r0) eps :=
      (METRIC_1.th11 (mem_elem hfr0_P) (mem_elem hfr_P)).mpr ⟨hPne, hd2_lt⟩
    exact (FUNCT_1.def7 hf_fun.2).mpr ⟨hf_dom.symm ▸ hr_I, hBeps _ hfr_B⟩
  -- Apply COMPTS_1.th17: continuous bijection from compact I[01] to Hausdorff (TOP-REAL n)|P
  have hI01_comp : COMPTS_1.isCompact BORSUK_1.I01.{u} := by
    rw [← TOPMETR.th20]
    exact HEINE.th4 zero_isReal one_isReal XREAL_0.lm8
  have hTP_sub : PRE_TOPC.isSubSpace (PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P)
      (EUCLID.TOP_REAL n hn).toTopStruct :=
    PRE_TOPC.restrictTop_isSubSpace hPsub
  have hTP_top : PRE_TOPC.isTopSpace (PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P) :=
    PRE_TOPC.subSpace_isTopSpace (EUCLID.TOP_REAL_isTopSpace hn) hTP_sub
  have hTP_T2 : PRE_TOPC.isT2 (PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P) :=
    TOPMETR.th2 hPne hTP_sub (TOP_REAL_isT2 hn)
  have hf_hom : TOPS_2.isHomeomorphism BORSUK_1.I01.{u}
      (PRE_TOPC.restrictTop (EUCLID.TOP_REAL n hn).toTopStruct P) f :=
    COMPTS_1.th17 hPne hTP_top hTP_T2 hI01_comp hf_fn hf_dom hf_rng hf_inj hf_cont
  exact ⟨f, hf_fn, hf_hom, hf0, hf1⟩

/-- `TOPREAL1:10` (`Th10`): gluing an arc `P` (from `p1` to `p2`) with `LSeg(p2, q1)`
    when `P ∩ LSeg(p2, q1) = {p2}` yields an arc from `p1` to `q1`. -/
theorem th10 {n P p1 p2 q1 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hP : P ⊆ (EUCLID.TOP_REAL n hn).carrier)
    (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) (hq1 : q1 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (harc : isAnArcOf (EUCLID.TOP_REAL n hn).toTopStruct P p1 p2)
    (hinter : P ∩ LSegN n hn p2 q1 = TARSKI.singleton p2) :
    isAnArcOf (EUCLID.TOP_REAL n hn).toTopStruct (P ∪ LSegN n hn p2 q1) p1 q1 := by
  by_cases h2q : p2 = q1
  · subst h2q
    have hsing : LSegN n hn p2 p2 = TARSKI.singleton p2 :=
      RLTOPSP1.th70 (EUCLID.TOP_REAL_isRealLinearSpace hn) hp2
    have hp2P : p2 ∈ P := (th1 harc).2
    have hunion : P ∪ LSegN n hn p2 p2 = P := by
      rw [hsing]
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨fun h => h.elim id (fun hx => hx ▸ hp2P), Or.inl⟩
    rw [hunion]; exact harc
  · exact th2 (EUCLID.TOP_REAL_isTopSpace hn) (TOP_REAL_isT2 hn)
      hP (RLTOPSP1.LSeg_sub _ _ _) harc (th9 hn hp2 hq1 h2q) hinter

/-- `TOPREAL1:11` (`Th11`): gluing `LSeg(q1, p2)` with an arc `P` (from `p2` to `p1`)
    when `LSeg(q1, p2) ∩ P = {p2}` yields an arc from `q1` to `p1`. -/
theorem th11 {n P p1 p2 q1 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hP : P ⊆ (EUCLID.TOP_REAL n hn).carrier)
    (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier) (hq1 : q1 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (harc : isAnArcOf (EUCLID.TOP_REAL n hn).toTopStruct P p2 p1)
    (hinter : LSegN n hn q1 p2 ∩ P = TARSKI.singleton p2) :
    isAnArcOf (EUCLID.TOP_REAL n hn).toTopStruct (LSegN n hn q1 p2 ∪ P) q1 p1 := by
  by_cases hq2 : q1 = p2
  · subst hq2
    have hsing : LSegN n hn q1 q1 = TARSKI.singleton q1 :=
      RLTOPSP1.th70 (EUCLID.TOP_REAL_isRealLinearSpace hn) hq1
    have hq1P : q1 ∈ P := (th1 harc).1
    have hunion : LSegN n hn q1 q1 ∪ P = P := by
      rw [hsing]
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨fun h => h.elim (fun hx => hx ▸ hq1P) id, Or.inr⟩
    rw [hunion]; exact harc
  · exact th2 (EUCLID.TOP_REAL_isTopSpace hn) (TOP_REAL_isT2 hn)
      (RLTOPSP1.LSeg_sub _ _ _) hP (th9 hn hq1 hp2 hq2) harc hinter

/-- `TOPREAL1:12` (`Th12`): if `(p1 ≠ p2 ∨ p2 ≠ q1)` and `LSeg(p1, p2) ∩ LSeg(p2, q1) = {p2}`,
    then `LSeg(p1, p2) ∪ LSeg(p2, q1) is_an_arc_of p1, q1`. -/
theorem th12 {n p1 p2 q1 : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hp1 : p1 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hp2 : p2 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hq1 : q1 ∈ (EUCLID.TOP_REAL n hn).carrier)
    (hne : p1 ≠ p2 ∨ p2 ≠ q1)
    (hinter : LSegN n hn p1 p2 ∩ LSegN n hn p2 q1 = TARSKI.singleton p2) :
    isAnArcOf (EUCLID.TOP_REAL n hn).toTopStruct (LSegN n hn p1 p2 ∪ LSegN n hn p2 q1) p1 q1 := by
  rcases hne with h12 | h2q
  · exact th10 hn (RLTOPSP1.LSeg_sub _ _ _) hp2 hq1 (th9 hn hp1 hp2 h12) hinter
  · exact th11 hn (RLTOPSP1.LSeg_sub _ _ _) hp2 hp1 (th9 hn hp2 hq1 h2q) hinter

private theorem pt00_mem : EUCLID.point2 (∅ : TarskiSet.{u}) ∅ ∈ TOP_REAL_2.{u}.carrier :=
  EUCLID.point2_mem_TOP_REAL_2 zero_isReal zero_isReal

private theorem pt01_mem : EUCLID.point2 (∅ : TarskiSet.{u}) FUNCT_3.one ∈ TOP_REAL_2.{u}.carrier :=
  EUCLID.point2_mem_TOP_REAL_2 zero_isReal one_isReal

private theorem pt10_mem : EUCLID.point2 FUNCT_3.one (∅ : TarskiSet.{u}) ∈ TOP_REAL_2.{u}.carrier :=
  EUCLID.point2_mem_TOP_REAL_2 one_isReal zero_isReal

private theorem pt11_mem : EUCLID.point2 FUNCT_3.one FUNCT_3.one ∈ TOP_REAL_2.{u}.carrier :=
  EUCLID.point2_mem_TOP_REAL_2 one_isReal one_isReal

private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 (realC ha)
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs zero_isReal zero_isReal,
      ARYTM_0.th12 hr zero_isReal rfl, ARYTM_0.th12 hs zero_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zero_isReal zero_isReal rfl]

/-- `TOPREAL1:13` (`Th13`): coordinate characterizations of the 4 sides of `R^2-unit_square`. -/
theorem th13 :
    LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 ∅ FUNCT_3.one) =
      AXIOMS.sep TOP_REAL_2.{u}.carrier (fun p => EUCLID.coord1 p = ∅ ∧ EUCLID.coord2 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord2 p) ∧
    LSeg2 (EUCLID.point2 ∅ FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) =
      AXIOMS.sep TOP_REAL_2.{u}.carrier (fun p => EUCLID.coord1 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 p = FUNCT_3.one) ∧
    LSeg2 (EUCLID.point2 ∅ ∅) (EUCLID.point2 FUNCT_3.one ∅) =
      AXIOMS.sep TOP_REAL_2.{u}.carrier (fun p => EUCLID.coord1 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 p = ∅) ∧
    LSeg2 (EUCLID.point2 FUNCT_3.one ∅) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) =
      AXIOMS.sep TOP_REAL_2.{u}.carrier (fun p => EUCLID.coord1 p = FUNCT_3.one ∧ EUCLID.coord2 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord2 p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Side 1: |[0,0]| to |[0,1]|
    apply TARSKI.extensionality; intro p
    rw [AXIOMS.sep_iff]
    constructor
    · intro hp
      have hpTR : p ∈ TOP_REAL_2.{u}.carrier := RLTOPSP1.LSeg_sub _ _ _ p hp
      obtain ⟨r, hrR, hr0, hr1, rfl⟩ := (LSegN_mem EUCLID.two_isNatural pt00_mem pt01_mem).mp hp
      have h1rR := XREAL_0.sub_isReal one_isReal hrR
      rw [EUCLID.th58 h1rR zero_isReal zero_isReal, EUCLID.th58 hrR zero_isReal one_isReal,
          mul_zero_c h1rR, mul_zero_c hrR, mul_one_c hrR,
          EUCLID.th56 zero_isReal zero_isReal zero_isReal hrR,
          add_zero_c zero_isReal, zero_add_c hrR]
      rw [(EUCLID.th52 ∅ r).1, (EUCLID.th52 ∅ r).2]
      exact ⟨EUCLID.point2_mem_TOP_REAL_2 zero_isReal hrR, rfl, hr1, hr0⟩
    · rintro ⟨hpTR, hc1, hc2le, hc2ge⟩
      have hc2R := coord2_isReal hpTR
      refine (LSegN_mem EUCLID.two_isNatural pt00_mem pt01_mem).mpr ⟨EUCLID.coord2 p, hc2R, hc2ge, hc2le, ?_⟩
      have h1rR := XREAL_0.sub_isReal one_isReal hc2R
      rw [EUCLID.th58 h1rR zero_isReal zero_isReal, EUCLID.th58 hc2R zero_isReal one_isReal,
          mul_zero_c h1rR, mul_zero_c hc2R, mul_one_c hc2R,
          EUCLID.th56 zero_isReal zero_isReal zero_isReal hc2R,
          add_zero_c zero_isReal, zero_add_c hc2R, ← hc1]
      exact EUCLID.th53 hpTR
  · -- Side 2: |[0,1]| to |[1,1]|
    apply TARSKI.extensionality; intro p
    rw [AXIOMS.sep_iff]
    constructor
    · intro hp
      obtain ⟨r, hrR, hr0, hr1, rfl⟩ := (LSegN_mem EUCLID.two_isNatural pt01_mem pt11_mem).mp hp
      have h1rR := XREAL_0.sub_isReal one_isReal hrR
      rw [EUCLID.th58 h1rR zero_isReal one_isReal, EUCLID.th58 hrR one_isReal one_isReal,
          mul_zero_c h1rR, mul_one_c h1rR, mul_one_c hrR,
          EUCLID.th56 zero_isReal h1rR hrR hrR,
          zero_add_c hrR, ← XCMPLX_1.th27 one_isComplex (realC hrR)]
      rw [(EUCLID.th52 r FUNCT_3.one).1, (EUCLID.th52 r FUNCT_3.one).2]
      exact ⟨EUCLID.point2_mem_TOP_REAL_2 hrR one_isReal, hr1, hr0, rfl⟩
    · rintro ⟨hpTR, hc1le, hc1ge, hc2⟩
      have hc1R := coord1_isReal hpTR
      refine (LSegN_mem EUCLID.two_isNatural pt01_mem pt11_mem).mpr ⟨EUCLID.coord1 p, hc1R, hc1ge, hc1le, ?_⟩
      have h1rR := XREAL_0.sub_isReal one_isReal hc1R
      rw [EUCLID.th58 h1rR zero_isReal one_isReal, EUCLID.th58 hc1R one_isReal one_isReal,
          mul_zero_c h1rR, mul_one_c h1rR, mul_one_c hc1R,
          EUCLID.th56 zero_isReal h1rR hc1R hc1R,
          zero_add_c hc1R, ← XCMPLX_1.th27 one_isComplex (realC hc1R), ← hc2]
      exact EUCLID.th53 hpTR
  · -- Side 3: |[0,0]| to |[1,0]|
    apply TARSKI.extensionality; intro p
    rw [AXIOMS.sep_iff]
    constructor
    · intro hp
      obtain ⟨r, hrR, hr0, hr1, rfl⟩ := (LSegN_mem EUCLID.two_isNatural pt00_mem pt10_mem).mp hp
      have h1rR := XREAL_0.sub_isReal one_isReal hrR
      rw [EUCLID.th58 h1rR zero_isReal zero_isReal, EUCLID.th58 hrR one_isReal zero_isReal,
          mul_zero_c h1rR, mul_one_c hrR, mul_zero_c hrR,
          EUCLID.th56 zero_isReal zero_isReal hrR zero_isReal,
          zero_add_c hrR, add_zero_c zero_isReal]
      rw [(EUCLID.th52 r ∅).1, (EUCLID.th52 r ∅).2]
      exact ⟨EUCLID.point2_mem_TOP_REAL_2 hrR zero_isReal, hr1, hr0, rfl⟩
    · rintro ⟨hpTR, hc1le, hc1ge, hc2⟩
      have hc1R := coord1_isReal hpTR
      refine (LSegN_mem EUCLID.two_isNatural pt00_mem pt10_mem).mpr ⟨EUCLID.coord1 p, hc1R, hc1ge, hc1le, ?_⟩
      have h1rR := XREAL_0.sub_isReal one_isReal hc1R
      rw [EUCLID.th58 h1rR zero_isReal zero_isReal, EUCLID.th58 hc1R one_isReal zero_isReal,
          mul_zero_c h1rR, mul_one_c hc1R, mul_zero_c hc1R,
          EUCLID.th56 zero_isReal zero_isReal hc1R zero_isReal,
          zero_add_c hc1R, add_zero_c zero_isReal, ← hc2]
      exact EUCLID.th53 hpTR
  · -- Side 4: |[1,0]| to |[1,1]|
    apply TARSKI.extensionality; intro p
    rw [AXIOMS.sep_iff]
    constructor
    · intro hp
      obtain ⟨r, hrR, hr0, hr1, rfl⟩ := (LSegN_mem EUCLID.two_isNatural pt10_mem pt11_mem).mp hp
      have h1rR := XREAL_0.sub_isReal one_isReal hrR
      rw [EUCLID.th58 h1rR one_isReal zero_isReal, EUCLID.th58 hrR one_isReal one_isReal,
          mul_one_c h1rR, mul_zero_c h1rR, mul_one_c hrR,
          EUCLID.th56 h1rR zero_isReal hrR hrR,
          ← XCMPLX_1.th27 one_isComplex (realC hrR), zero_add_c hrR]
      rw [(EUCLID.th52 FUNCT_3.one r).1, (EUCLID.th52 FUNCT_3.one r).2]
      exact ⟨EUCLID.point2_mem_TOP_REAL_2 one_isReal hrR, rfl, hr1, hr0⟩
    · rintro ⟨hpTR, hc1, hc2le, hc2ge⟩
      have hc2R := coord2_isReal hpTR
      refine (LSegN_mem EUCLID.two_isNatural pt10_mem pt11_mem).mpr ⟨EUCLID.coord2 p, hc2R, hc2ge, hc2le, ?_⟩
      have h1rR := XREAL_0.sub_isReal one_isReal hc2R
      rw [EUCLID.th58 h1rR one_isReal zero_isReal, EUCLID.th58 hc2R one_isReal one_isReal,
          mul_one_c h1rR, mul_zero_c h1rR, mul_one_c hc2R,
          EUCLID.th56 h1rR zero_isReal hc2R hc2R,
          ← XCMPLX_1.th27 one_isComplex (realC hc2R), zero_add_c hc2R, ← hc1]
      exact EUCLID.th53 hpTR

/-- `TOPREAL1:14` (`Th14`): explicit coordinate characterization of `R^2-unit_square`. -/
theorem th14 :
    R2_unit_square.{u} = AXIOMS.sep TOP_REAL_2.{u}.carrier (fun p =>
      (EUCLID.coord1 p = ∅ ∧ EUCLID.coord2 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord2 p) ∨
      (EUCLID.coord1 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 p = FUNCT_3.one) ∨
      (EUCLID.coord1 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 p = ∅) ∨
      (EUCLID.coord1 p = FUNCT_3.one ∧ EUCLID.coord2 p ≤ᵉ FUNCT_3.one ∧ (∅ : TarskiSet.{u}) ≤ᵉ EUCLID.coord2 p)) := by
  have ⟨hs1, hs2, hs3, hs4⟩ := th13.{u}
  dsimp only [R2_unit_square, LSeg2]
  rw [LSegN_symm EUCLID.two_isNatural pt11_mem pt10_mem,
      LSegN_symm EUCLID.two_isNatural pt10_mem pt00_mem]
  exact (by
    dsimp only [LSeg2] at hs1 hs2 hs3 hs4
    rw [hs1, hs2, hs3, hs4]
    apply TARSKI.extensionality; intro p
    rw [XBOOLE_0.def3, XBOOLE_0.def3, XBOOLE_0.def3, AXIOMS.sep_iff,
        AXIOMS.sep_iff, AXIOMS.sep_iff, AXIOMS.sep_iff, AXIOMS.sep_iff]
    constructor
    · rintro ((⟨h, h1⟩ | ⟨h, h2⟩) | (⟨h, h4⟩ | ⟨h, h3⟩))
      · exact ⟨h, Or.inl h1⟩
      · exact ⟨h, Or.inr (Or.inl h2)⟩
      · exact ⟨h, Or.inr (Or.inr (Or.inr h4))⟩
      · exact ⟨h, Or.inr (Or.inr (Or.inl h3))⟩
    · rintro ⟨h, h1 | h2 | h3 | h4⟩
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h, h3⟩)
      · exact Or.inr (Or.inl ⟨h, h4⟩))

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
  rw [← h] at hmem
  exact (XBOOLE_0.empty_iff ∅).mp hmem

/-- `TOPREAL1:15` (`Th15`): `LSeg(|[0,0]|, |[0,1]|) ∩ LSeg(|[0,1]|, |[1,1]|) = {|[0,1]|}`. -/
theorem th15 :
    LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 ∅ FUNCT_3.one) ∩
      LSeg2 (EUCLID.point2 ∅ FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) =
    TARSKI.singleton (EUCLID.point2 ∅ FUNCT_3.one) := by
  have ⟨hs1, hs2, _, _⟩ := th13.{u}
  rw [hs1, hs2]
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff, TARSKI.def1]
  constructor
  · rintro ⟨⟨hpTR, hc1, _, _⟩, ⟨_, _, _, hc2⟩⟩
    rw [EUCLID.th53 hpTR, hc1, hc2]
  · rintro rfl
    rw [(EUCLID.th52 ∅ FUNCT_3.one).1, (EUCLID.th52 ∅ FUNCT_3.one).2]
    exact ⟨⟨pt01_mem, rfl, XXREAL_0.le_refl (realE one_isReal), XREAL_0.lm8⟩,
           ⟨pt01_mem, XREAL_0.lm8, XXREAL_0.le_refl (realE zero_isReal), rfl⟩⟩

/-- `TOPREAL1:16` (`Th16`): `LSeg(|[0,0]|, |[1,0]|) ∩ LSeg(|[1,0]|, |[1,1]|) = {|[1,0]|}`. -/
theorem th16 :
    LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 FUNCT_3.one ∅) ∩
      LSeg2 (EUCLID.point2 FUNCT_3.one ∅) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) =
    TARSKI.singleton (EUCLID.point2 FUNCT_3.one ∅) := by
  have ⟨_, _, hs3, hs4⟩ := th13.{u}
  rw [hs3, hs4]
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff, TARSKI.def1]
  constructor
  · rintro ⟨⟨hpTR, _, _, hc2⟩, ⟨_, hc1, _, _⟩⟩
    rw [EUCLID.th53 hpTR, hc1, hc2]
  · rintro rfl
    rw [(EUCLID.th52 FUNCT_3.one ∅).1, (EUCLID.th52 FUNCT_3.one ∅).2]
    exact ⟨⟨pt10_mem, XXREAL_0.le_refl (realE one_isReal), XREAL_0.lm8, rfl⟩,
           ⟨pt10_mem, rfl, XREAL_0.lm8, XXREAL_0.le_refl (realE zero_isReal)⟩⟩

/-- `TOPREAL1:17` (`Th17`): `LSeg(|[0,0]|, |[0,1]|) ∩ LSeg(|[0,0]|, |[1,0]|) = {|[0,0]|}`. -/
theorem th17 :
    LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 ∅ FUNCT_3.one) ∩
      LSeg2 (EUCLID.point2 ∅ ∅) (EUCLID.point2 FUNCT_3.one ∅) =
    TARSKI.singleton (EUCLID.point2 ∅ ∅) := by
  have ⟨hs1, _, hs3, _⟩ := th13.{u}
  rw [hs1, hs3]
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff, TARSKI.def1]
  constructor
  · rintro ⟨⟨hpTR, hc1, _, _⟩, ⟨_, _, _, hc2⟩⟩
    rw [EUCLID.th53 hpTR, hc1, hc2]
  · rintro rfl
    rw [(EUCLID.th52 ∅ ∅).1, (EUCLID.th52 ∅ ∅).2]
    exact ⟨⟨pt00_mem, rfl, XREAL_0.lm8, XXREAL_0.le_refl (realE zero_isReal)⟩,
           ⟨pt00_mem, XREAL_0.lm8, XXREAL_0.le_refl (realE zero_isReal), rfl⟩⟩

/-- `TOPREAL1:18` (`Th18`): `LSeg(|[0,1]|, |[1,1]|) ∩ LSeg(|[1,0]|, |[1,1]|) = {|[1,1]|}`. -/
theorem th18 :
    LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) ∩
      LSeg2 (EUCLID.point2 FUNCT_3.one ∅) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) =
    TARSKI.singleton (EUCLID.point2 FUNCT_3.one FUNCT_3.one) := by
  have ⟨_, hs2, _, hs4⟩ := th13.{u}
  rw [hs2, hs4]
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff, TARSKI.def1]
  constructor
  · rintro ⟨⟨hpTR, _, _, hc2⟩, ⟨_, hc1, _, _⟩⟩
    rw [EUCLID.th53 hpTR, hc1, hc2]
  · rintro rfl
    rw [(EUCLID.th52 FUNCT_3.one FUNCT_3.one).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2]
    exact ⟨⟨pt11_mem, XXREAL_0.le_refl (realE one_isReal), XREAL_0.lm8, rfl⟩,
           ⟨pt11_mem, rfl, XXREAL_0.le_refl (realE one_isReal), XREAL_0.lm8⟩⟩

/-- `TOPREAL1:19` (`Th19`): `LSeg(|[0,0]|, |[1,0]|)` misses `LSeg(|[0,1]|, |[1,1]|)`. -/
theorem th19 :
    XBOOLE_0.misses
      (LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 FUNCT_3.one ∅))
      (LSeg2 (EUCLID.point2 ∅ FUNCT_3.one) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)) := by
  have ⟨_, hs2, hs3, _⟩ := th13.{u}
  rw [XBOOLE_0.def7, hs3, hs2]
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff]
  refine ⟨fun ⟨⟨_, _, _, hc20⟩, ⟨_, _, _, hc21⟩⟩ =>
    absurd (hc20.symm.trans hc21) zero_ne_one,
    fun h => absurd h (XBOOLE_0.empty_iff p).mp⟩

/-- `TOPREAL1:20` (`Th20`): `LSeg(|[0,0]|, |[0,1]|)` misses `LSeg(|[1,0]|, |[1,1]|)`. -/
theorem th20 :
    XBOOLE_0.misses
      (LSeg2 (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 ∅ FUNCT_3.one))
      (LSeg2 (EUCLID.point2 FUNCT_3.one ∅) (EUCLID.point2 FUNCT_3.one FUNCT_3.one)) := by
  have ⟨hs1, _, _, hs4⟩ := th13.{u}
  rw [XBOOLE_0.def7, hs1, hs4]
  apply TARSKI.extensionality; intro p
  rw [XBOOLE_0.def4, AXIOMS.sep_iff, AXIOMS.sep_iff]
  refine ⟨fun ⟨⟨_, hc10, _, _⟩, ⟨_, hc11, _, _⟩⟩ =>
    absurd (hc10.symm.trans hc11) zero_ne_one,
    fun h => absurd h (XBOOLE_0.empty_iff p).mp⟩


/-! ## Section 5: Polygonal Curves, `LSeg(f, i)`, `L~f`, and `being_S-Seq` (`Def3`–`Def9`, `Th21`–`Th29`) -/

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

private theorem nat_add_one_eq_succ {k : TarskiSet.{u}} (hk : ORDINAL1.isNatural k) :
    k +ᶜ FUNCT_3.one = ORDINAL1.succ k :=
  (NAT_1.th38 hk).symm

private theorem one_add_one : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num2 := by
  rw [nat_add_one_eq_succ one_isNat, one_eq_num1]; rfl

private theorem two_add_one : (CARD_1.num2 : TarskiSet.{u}) +ᶜ FUNCT_3.one = CARD_1.num3 := by
  rw [nat_add_one_eq_succ EUCLID.two_isNatural]; rfl

private theorem one_add_two : (FUNCT_3.one : TarskiSet.{u}) +ᶜ CARD_1.num2 = CARD_1.num3 := by
  rw [XCMPLX_0.add_comm one_isComplex (realC two_isReal), two_add_one]

private theorem finseq_apply_mem {D f i : TarskiSet.{u}}
    (hf : FINSEQ_1.isFinSequenceOf D f)
    (hi : ORDINAL1.isNatural i)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (h2 : i ≤ᵉ FINSEQ_1.len f) :
    PARTFUN1.apply_at f i ∈ D := by
  have hiSeg : i ∈ FINSEQ_1.Seg (FINSEQ_1.len f) :=
    (FINSEQ_1.th1 hi).mpr ⟨h1, h2⟩
  have hidom : i ∈ RELAT_1.dom f := by
    rw [← FINSEQ_1.def3 hf.1]; exact hiSeg
  have hval : FUNCT_1.apply f i ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.1.1.2).mpr ⟨i, hidom, rfl⟩
  exact hf.2 _ hval

/-- `TOPREAL1:def 3` (`Def3`): `LSeg(f, i)` is `LSeg(f/.i, f/.(i+1))` if `1 ≤ i ∧ i + 1 ≤ len f`,
    and `∅` otherwise. -/
noncomputable def LSegSeq (n : TarskiSet.{u}) (hn : ORDINAL1.isNatural n)
    (f i : TarskiSet.{u}) : TarskiSet.{u} :=
  by
    classical
    exact if (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
      then LSegN n hn (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))
      else (∅ : TarskiSet.{u})

theorem LSegSeq_subset {n f i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    LSegSeq n hn f i ⊆ (EUCLID.TOP_REAL n hn).carrier := by
  unfold LSegSeq
  by_cases h : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f
  · rw [ite_eq_left h]; exact RLTOPSP1.LSeg_sub _ _ _
  · rw [ite_eq_right h]; exact fun _ hx => absurd hx (XBOOLE_0.empty_iff _).mp

theorem LSegSeq_of_bounds {n f i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (h2 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    LSegSeq n hn f i = LSegN n hn (PARTFUN1.apply_at f i) (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) := by
  unfold LSegSeq; rw [ite_eq_left ⟨h1, h2⟩]

theorem LSegSeq_of_not_bounds {n f i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (h : ¬((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f)) :
    LSegSeq n hn f i = (∅ : TarskiSet.{u}) := by
  unfold LSegSeq; rw [ite_eq_right h]

/-- `TOPREAL1:21` (`Th21`): if `1 ≤ i ∧ i + 1 ≤ len f`, then
    `f/.i ∈ LSeg(f, i) ∧ f/.(i+1) ∈ LSeg(f, i)`. -/
theorem th21 {n f i : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hf : FINSEQ_1.isFinSequenceOf (EUCLID.TOP_REAL n hn).carrier f)
    (hi : ORDINAL1.isNatural i)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (h2 : i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f) :
    PARTFUN1.apply_at f i ∈ LSegSeq n hn f i ∧
      PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one) ∈ LSegSeq n hn f i := by
  have hiR := nat_isReal hi
  have hi1Nat : ORDINAL1.isNatural (i +ᶜ FUNCT_3.one) := by
    rw [nat_add_one_eq_succ hi]; exact ORDINAL1.succ_isNatural hi
  have hi1R := nat_isReal hi1Nat
  have hlenR := nat_isReal (FINSEQ_1.len_isNatural hf.1)
  have hi_le_i1 : i ≤ᵉ i +ᶜ FUNCT_3.one := by
    have := (XREAL_1.th6 zero_isReal one_isReal hiR).mp XREAL_0.lm8
    rwa [zero_add_c hiR, XCMPLX_0.add_comm one_isComplex (realC hiR)] at this
  have hi_le_len : i ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE hiR) (realE hi1R) (realE hlenR) hi_le_i1 h2
  have h1_le_i1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one :=
    XXREAL_0.th2 (realE one_isReal) (realE hiR) (realE hi1R) h1 hi_le_i1
  have hfi := finseq_apply_mem hf hi h1 hi_le_len
  have hfi1 := finseq_apply_mem hf hi1Nat h1_le_i1 h2
  have hV := EUCLID.TOP_REAL_isRealLinearSpace hn
  rw [LSegSeq_of_bounds hn h1 h2]
  exact ⟨RLTOPSP1.th68 hV hfi hfi1,
         LSegN_symm hn hfi hfi1 ▸ RLTOPSP1.th68 hV hfi1 hfi⟩

/-- `TOPREAL1:def 4` (`Def4`): `L~f = union { LSeg(f, i) | i ∈ NAT ∧ 1 ≤ i ∧ i + 1 ≤ len f }`. -/
noncomputable def L_tilde (n : TarskiSet.{u}) (hn : ORDINAL1.isNatural n)
    (f : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (EUCLID.TOP_REAL n hn).carrier (fun x =>
    ∃ i, ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
      i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧ x ∈ LSegSeq n hn f i)

theorem L_tilde_subset {n f : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    L_tilde n hn f ⊆ (EUCLID.TOP_REAL n hn).carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem mem_L_tilde_iff {n f x : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    x ∈ L_tilde n hn f ↔
      ∃ i, ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
        i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f ∧ x ∈ LSegSeq n hn f i := by
  unfold L_tilde; rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨i, hi, h1, h2, hx⟩ => ⟨LSegSeq_subset hn x hx, i, hi, h1, h2, hx⟩⟩

/-- `TOPREAL1:22` (`Th22`): `len f = 0 ∨ len f = 1 ↔ L~f = ∅`. -/
theorem th22 {n f : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hf : FINSEQ_1.isFinSequenceOf (EUCLID.TOP_REAL n hn).carrier f) :
    (FINSEQ_1.len f = (∅ : TarskiSet.{u}) ∨ FINSEQ_1.len f = FUNCT_3.one) ↔
      L_tilde n hn f = (∅ : TarskiSet.{u}) := by
  have hlenNat := FINSEQ_1.len_isNatural hf.1
  have hlenR := nat_isReal hlenNat
  constructor
  · intro hlen
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => absurd hx (XBOOLE_0.empty_iff x).mp⟩
    obtain ⟨i, hi, h1, h2, _⟩ := (mem_L_tilde_iff hn).mp hx
    have hiR := nat_isReal hi
    have h2_le_i1 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one := by
      have := (XREAL_1.th6 one_isReal hiR one_isReal).mp h1
      rwa [one_add_one] at this
    have h2_le_len : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
      XXREAL_0.th2 (realE two_isReal) (realE (XREAL_0.add_isReal hiR one_isReal)) (realE hlenR) h2_le_i1 h2
    rcases hlen with h0 | h1eq
    · rw [h0] at h2_le_len
      have h0_lt_2 : (∅ : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
        refine ⟨XXREAL_0.th2 (realE zero_isReal) (realE one_isReal) (realE two_isReal) XREAL_0.lm8 ?_, ?_⟩
        · have := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp XREAL_0.lm8
          rwa [zero_add_c one_isReal, one_add_one] at this
        · intro heq
          have hmem : (∅ : TarskiSet.{u}) ∈ CARD_1.num2 := by
            apply (XBOOLE_0.def3 CARD_1.num1 (TARSKI.singleton CARD_1.num1) ∅).mpr
            left; rw [← one_eq_num1]; exact (TARSKI.def1 ∅ ∅).mpr rfl
          rw [← heq] at hmem; exact (XBOOLE_0.empty_iff ∅).mp hmem
      exact absurd h2_le_len (fun h => h0_lt_2.2 (XXREAL_0.th1 (realE zero_isReal) (realE two_isReal) h0_lt_2.1 h))
    · rw [h1eq] at h2_le_len
      have h1_lt_2 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ CARD_1.num2 := by
        have h1le2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
          have := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp XREAL_0.lm8
          rwa [zero_add_c one_isReal, one_add_one] at this
        refine ⟨h1le2, fun heq => ?_⟩
        have h0eq : (FUNCT_3.one : TarskiSet.{u}) = ∅ := by
          have := congrArg (fun t => t -ᶜ FUNCT_3.one) heq
          change FUNCT_3.one -ᶜ FUNCT_3.one = CARD_1.num2 -ᶜ FUNCT_3.one at this
          rw [sub_self_c one_isReal, ← one_add_one,
              XCMPLX_1.th29 one_isComplex one_isComplex one_isComplex,
              sub_self_c one_isReal, zero_add_c one_isReal] at this
          exact this.symm
        exact zero_ne_one h0eq.symm
      exact absurd h2_le_len (fun h => h1_lt_2.2 (XXREAL_0.th1 (realE one_isReal) (realE two_isReal) h1_lt_2.1 h))
  · intro hempty
    by_cases h2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f
    · exfalso
      have h11 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
        rw [one_add_one]; exact h2
      have hmem : PARTFUN1.apply_at f FUNCT_3.one ∈ L_tilde n hn f :=
        (mem_L_tilde_iff hn).mpr ⟨FUNCT_3.one, one_isNat, XXREAL_0.le_refl (realE one_isReal),
          h11, (th21 hn hf one_isNat (XXREAL_0.le_refl (realE one_isReal)) h11).1⟩
      rw [hempty] at hmem
      exact (XBOOLE_0.empty_iff _).mp hmem
    · have hlt2 : FINSEQ_1.len f <ᵉ CARD_1.num2 := by
        rcases le_total_r hlenR two_isReal with hle | hge
        · exact ⟨hle, fun heq => h2 (heq ▸ XXREAL_0.le_refl (realE hlenR))⟩
        · exact absurd hge h2
      have hle1 : FINSEQ_1.len f ≤ᵉ FUNCT_3.one := by
        rw [← one_add_one] at hlt2
        exact (NAT_1.th13 hlenNat one_isNat).mp hlt2
      by_cases h0 : FINSEQ_1.len f = (∅ : TarskiSet.{u})
      · exact Or.inl h0
      · right
        have hge1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f := by
          rcases le_total_r one_isReal hlenR with hle | hge
          · exact hle
          · by_cases h1eq : FINSEQ_1.len f = FUNCT_3.one
            · exact h1eq.symm ▸ XXREAL_0.le_refl (realE one_isReal)
            · exact absurd (NAT_1.th14 hlenNat ⟨hge, h1eq⟩) h0
        exact XXREAL_0.th1 (realE hlenR) (realE one_isReal) hle1 hge1

/-- `TOPREAL1:23` (`Th23`): if `len f ≥ 2`, then `L~f ≠ ∅`. -/
theorem th23 {n f : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hf : FINSEQ_1.isFinSequenceOf (EUCLID.TOP_REAL n hn).carrier f)
    (h2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f) :
    L_tilde n hn f ≠ (∅ : TarskiSet.{u}) := by
  have h11 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f := by
    rw [one_add_one]; exact h2
  have hmem : PARTFUN1.apply_at f FUNCT_3.one ∈ L_tilde n hn f :=
    (mem_L_tilde_iff hn).mpr ⟨FUNCT_3.one, one_isNat, XXREAL_0.le_refl (realE one_isReal),
      h11, (th21 hn hf one_isNat (XXREAL_0.le_refl (realE one_isReal)) h11).1⟩
  exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hmem)

/-- `TOPREAL1:def 5` (`Def5`): `f is special` iff every consecutive pair of points in `f`
    shares either its first or its second coordinate. -/
def isSpecial (f : TarskiSet.{u}) : Prop :=
  ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i →
    i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len f →
    EUCLID.coord1 (PARTFUN1.apply_at f i) = EUCLID.coord1 (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one)) ∨
    EUCLID.coord2 (PARTFUN1.apply_at f i) = EUCLID.coord2 (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))

/-- `TOPREAL1:def 6` (`Def6`): `f is unfolded` iff consecutive segments intersect only at their
    shared vertex. -/
def isUnfolded (f : TarskiSet.{u}) : Prop :=
  ∀ i, ORDINAL1.isNatural i → (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i →
    i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len f →
    LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f i ∩
      LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f (i +ᶜ FUNCT_3.one) =
    TARSKI.singleton (PARTFUN1.apply_at f (i +ᶜ FUNCT_3.one))

/-- `TOPREAL1:def 7` (`Def7`): `f is s.n.c.` (strongly non-crossing) iff non-adjacent segments
    are disjoint. -/
def isSNC (f : TarskiSet.{u}) : Prop :=
  ∀ i j, ORDINAL1.isNatural i → ORDINAL1.isNatural j →
    i +ᶜ FUNCT_3.one <ᵉ j →
    XBOOLE_0.misses
      (LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f i)
      (LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f j)

/-- `TOPREAL1:def 8` (`Def8`): `f is being_S-Seq` iff `f` is one-to-one, `len f ≥ 2`,
    unfolded, s.n.c., and special. -/
def isBeingSSeq (f : TarskiSet.{u}) : Prop :=
  FUNCT_1.isOneToOne f ∧ (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f ∧
    isUnfolded f ∧ isSNC f ∧ isSpecial f

private theorem one_le_two : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num2 := by
  have := (XREAL_1.th6 zero_isReal one_isReal one_isReal).mp XREAL_0.lm8
  rwa [zero_add_c one_isReal, one_add_one] at this

private theorem two_le_three : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ CARD_1.num3 := by
  have := (XREAL_1.th6 zero_isReal one_isReal two_isReal).mp XREAL_0.lm8
  rwa [zero_add_c two_isReal, XCMPLX_0.add_comm one_isComplex (realC two_isReal), two_add_one] at this

private theorem one_le_three : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ CARD_1.num3 :=
  XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE three_isReal) one_le_two two_le_three

private theorem nat_cases_1_2 {i : TarskiSet.{u}} (hi : ORDINAL1.isNatural i)
    (h1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i)
    (h2 : i +ᶜ FUNCT_3.one ≤ᵉ CARD_1.num3) :
    i = FUNCT_3.one ∨ i = CARD_1.num2 := by
  have hiR := nat_isReal hi
  have hi_le_2 : i ≤ᵉ CARD_1.num2 := by
    rw [← two_add_one] at h2
    exact (XREAL_1.th6 hiR two_isReal one_isReal).mpr h2
  by_cases heq1 : i = FUNCT_3.one
  · exact Or.inl heq1
  · right
    have hgt1 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ i := ⟨h1, fun h => heq1 h.symm⟩
    have hge2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ i := by
      rcases le_total_r two_isReal hiR with hle | hge
      · exact hle
      · by_cases hi2eq : i = CARD_1.num2
        · exact hi2eq.symm ▸ XXREAL_0.le_refl (realE two_isReal)
        · have hlt2 : i <ᵉ FUNCT_3.one +ᶜ FUNCT_3.one := by rw [one_add_one]; exact ⟨hge, hi2eq⟩
          have hle1 := (NAT_1.th13 hi one_isNat).mp hlt2
          exact absurd (XXREAL_0.th1 (realE hiR) (realE one_isReal) hle1 h1) heq1
    exact XXREAL_0.th1 (realE hiR) (realE two_isReal) hi_le_2 hge2

private theorem seg3_cases {i : TarskiSet.{u}} (hi : i ∈ FINSEQ_1.Seg (CARD_1.num3 : TarskiSet.{u})) :
    i = FUNCT_3.one ∨ i = CARD_1.num2 ∨ i = CARD_1.num3 := by
  have hiNat : ORDINAL1.isNatural i :=
    (ORDINAL1.def12 i).mpr (((AXIOMS.sep_iff _ _ _).mp hi).1)
  have ⟨h1, h3⟩ := (FINSEQ_1.th1 hiNat).mp hi
  by_cases heq3 : i = CARD_1.num3
  · exact Or.inr (Or.inr heq3)
  · have hlt3 : i <ᵉ CARD_1.num3 := ⟨h3, heq3⟩
    have hle2 : i ≤ᵉ CARD_1.num2 := by
      rw [← two_add_one] at hlt3
      exact (NAT_1.th13 hiNat EUCLID.two_isNatural).mp hlt3
    have hi1_le_3 : i +ᶜ FUNCT_3.one ≤ᵉ CARD_1.num3 := by
      rw [← two_add_one]
      exact (XREAL_1.th6 (nat_isReal hiNat) two_isReal one_isReal).mp hle2
    rcases nat_cases_1_2 hiNat h1 hi1_le_3 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem tripleSeq_isFinSequenceOf {D x y z : TarskiSet.{u}}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
    FINSEQ_1.isFinSequenceOf D (FINSEQ_1.tripleSeq x y z) := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence x y z
  have ⟨hlen, h1, h2, h3⟩ := (FINSEQ_1.th45 hfs).mp rfl
  refine ⟨hfs, fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfs.1.2).mp hv
  have hiSeg : i ∈ FINSEQ_1.Seg (CARD_1.num3 : TarskiSet.{u}) := by
    rw [← hlen, FINSEQ_1.def3 hfs]; exact hi
  rcases seg3_cases hiSeg with rfl | rfl | rfl
  · rw [h1]; exact hx
  · rw [h2]; exact hy
  · rw [h3]; exact hz

private theorem tripleSeq_oneToOne {x y z : TarskiSet.{u}}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    FUNCT_1.isOneToOne (FINSEQ_1.tripleSeq x y z) := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence x y z
  have ⟨hlen, h1, h2, h3⟩ := (FINSEQ_1.th45 hfs).mp rfl
  intro i j hi hj heq
  have hiSeg : i ∈ FINSEQ_1.Seg (CARD_1.num3 : TarskiSet.{u}) := by
    rw [← hlen, FINSEQ_1.def3 hfs]; exact hi
  have hjSeg : j ∈ FINSEQ_1.Seg (CARD_1.num3 : TarskiSet.{u}) := by
    rw [← hlen, FINSEQ_1.def3 hfs]; exact hj
  rcases seg3_cases hiSeg with rfl | rfl | rfl <;>
  rcases seg3_cases hjSeg with rfl | rfl | rfl
  · rfl
  · rw [h1, h2] at heq; exact absurd heq hxy
  · rw [h1, h3] at heq; exact absurd heq hxz
  · rw [h2, h1] at heq; exact absurd heq.symm hxy
  · rfl
  · rw [h2, h3] at heq; exact absurd heq hyz
  · rw [h3, h1] at heq; exact absurd heq.symm hxz
  · rw [h3, h2] at heq; exact absurd heq.symm hyz
  · rfl

private theorem tripleSeq_isSNC {x y z : TarskiSet.{u}} :
    isSNC (FINSEQ_1.tripleSeq x y z) := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence x y z
  have hlen : FINSEQ_1.len (FINSEQ_1.tripleSeq x y z) = CARD_1.num3 :=
    ((FINSEQ_1.th45 hfs).mp rfl).1
  intro i j hi hj hij
  by_cases hi1 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i
  · -- Then i + 1 ≥ 2, so j ≥ 3, so j + 1 ≥ 4 > 3 = len f, so LSeg(f, j) = ∅
    have hj_not : ¬((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ j ∧ j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.tripleSeq x y z)) := by
      rintro ⟨_, hjlen⟩
      rw [hlen] at hjlen
      have hi1_ge2 : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ i +ᶜ FUNCT_3.one := by
        have := (XREAL_1.th6 one_isReal (nat_isReal hi) one_isReal).mp hi1
        rwa [one_add_one] at this
      have h2_le_j : (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ j :=
        XXREAL_0.th2 (realE two_isReal) (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal))
          (realE (nat_isReal hj)) hi1_ge2 hij.1
      have h2_ne_j : (CARD_1.num2 : TarskiSet.{u}) ≠ j := fun h => by
        subst h
        exact hij.2 (XXREAL_0.th1 (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal)) (realE two_isReal) hij.1 hi1_ge2)
      have hj_le_2 : j ≤ᵉ CARD_1.num2 := by
        rw [← two_add_one] at hjlen
        exact (XREAL_1.th6 (nat_isReal hj) two_isReal one_isReal).mpr hjlen
      exact h2_ne_j (XXREAL_0.th1 (realE two_isReal) (realE (nat_isReal hj)) h2_le_j hj_le_2)
    rw [LSegSeq_of_not_bounds EUCLID.two_isNatural hj_not, XBOOLE_0.def7]; exact TARSKI.extensionality (fun z => ⟨fun hz => ((XBOOLE_0.def4 _ _ z).mp hz).2, fun hz => absurd hz (XBOOLE_0.empty_iff z).mp⟩)
  · have hi_not : ¬((FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧ i +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (FINSEQ_1.tripleSeq x y z)) :=
      fun h => hi1 h.1
    rw [LSegSeq_of_not_bounds EUCLID.two_isNatural hi_not, XBOOLE_0.def7]; exact TARSKI.extensionality (fun z => ⟨fun hz => ((XBOOLE_0.def4 _ _ z).mp hz).1, fun hz => absurd hz (XBOOLE_0.empty_iff z).mp⟩)

private theorem tripleSeq_L_tilde {x y z : TarskiSet.{u}} :
    L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural (FINSEQ_1.tripleSeq x y z) =
      LSeg2 x y ∪ LSeg2 y z := by
  have hfs := FINSEQ_1.tripleSeq_isFinSequence x y z
  have ⟨hlen, h1, h2, h3⟩ := (FINSEQ_1.th45 hfs).mp rfl
  have hseg1 : LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural (FINSEQ_1.tripleSeq x y z) FUNCT_3.one = LSeg2 x y := by
    rw [LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal)) (by rw [hlen, one_add_one]; exact two_le_three)]
    change LSeg2 (FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) FUNCT_3.one)
      (FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) (FUNCT_3.one +ᶜ FUNCT_3.one)) = LSeg2 x y
    rw [one_add_one, h1, h2]
  have hseg2 : LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural (FINSEQ_1.tripleSeq x y z) CARD_1.num2 = LSeg2 y z := by
    rw [LSegSeq_of_bounds EUCLID.two_isNatural one_le_two (by rw [hlen, two_add_one]; exact XXREAL_0.le_refl (realE three_isReal))]
    change LSeg2 (FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) CARD_1.num2)
      (FUNCT_1.apply (FINSEQ_1.tripleSeq x y z) (CARD_1.num2 +ᶜ FUNCT_3.one)) = LSeg2 y z
    rw [two_add_one, h2, h3]
  apply TARSKI.extensionality; intro p
  rw [mem_L_tilde_iff EUCLID.two_isNatural, XBOOLE_0.def3]
  constructor
  · rintro ⟨i, hi, hi1, hi2, hp⟩
    rw [hlen] at hi2
    rcases nat_cases_1_2 hi hi1 hi2 with rfl | rfl
    · exact Or.inl (hseg1 ▸ hp)
    · exact Or.inr (hseg2 ▸ hp)
  · rintro (hp1 | hp2)
    · exact ⟨FUNCT_3.one, one_isNat, XXREAL_0.le_refl (realE one_isReal),
        by rw [hlen, one_add_one]; exact two_le_three, hseg1.symm ▸ hp1⟩
    · exact ⟨CARD_1.num2, EUCLID.two_isNatural, one_le_two,
        by rw [hlen, two_add_one]; exact XXREAL_0.le_refl (realE three_isReal), hseg2.symm ▸ hp2⟩

/-- `TOPREAL1:24` (`Th24`): `R^2-unit_square` decomposes as `L~f1 ∪ L~f2` for two `being_S-Seq`
    sequences `f1, f2` from `|[0,0]|` to `|[1,1]|` with `L~f1 ∩ L~f2 = {|[0,0]|, |[1,1]|}`. -/
theorem th24 :
    ∃ f1 f2,
      FINSEQ_1.isFinSequenceOf TOP_REAL_2.{u}.carrier f1 ∧
      FINSEQ_1.isFinSequenceOf TOP_REAL_2.{u}.carrier f2 ∧
      isBeingSSeq f1 ∧ isBeingSSeq f2 ∧
      R2_unit_square.{u} =
        L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f1 ∪
        L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f2 ∧
      L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f1 ∩
        L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f2 =
        TARSKI.upair (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) ∧
      PARTFUN1.apply_at f1 FUNCT_3.one = EUCLID.point2 ∅ ∅ ∧
      PARTFUN1.apply_at f1 (FINSEQ_1.len f1) = EUCLID.point2 FUNCT_3.one FUNCT_3.one ∧
      PARTFUN1.apply_at f2 FUNCT_3.one = EUCLID.point2 ∅ ∅ ∧
      PARTFUN1.apply_at f2 (FINSEQ_1.len f2) = EUCLID.point2 FUNCT_3.one FUNCT_3.one := by
  let p00 := EUCLID.point2 (∅ : TarskiSet.{u}) ∅
  let p01 := EUCLID.point2 (∅ : TarskiSet.{u}) FUNCT_3.one
  let p10 := EUCLID.point2 FUNCT_3.one (∅ : TarskiSet.{u})
  let p11 := EUCLID.point2 FUNCT_3.one FUNCT_3.one
  let f1 := FINSEQ_1.tripleSeq p00 p01 p11
  let f2 := FINSEQ_1.tripleSeq p00 p10 p11
  have hfs1 := FINSEQ_1.tripleSeq_isFinSequence p00 p01 p11
  have hfs2 := FINSEQ_1.tripleSeq_isFinSequence p00 p10 p11
  have ⟨hlen1, hf1_1, hf1_2, hf1_3⟩ := (FINSEQ_1.th45 hfs1).mp rfl
  have ⟨hlen2, hf2_1, hf2_2, hf2_3⟩ := (FINSEQ_1.th45 hfs2).mp rfl
  have h00_01 : p00 ≠ p01 := fun h => zero_ne_one (by
    have := congrArg EUCLID.coord2 h
    rwa [(EUCLID.th52 ∅ ∅).2, (EUCLID.th52 ∅ FUNCT_3.one).2] at this)
  have h00_11 : p00 ≠ p11 := fun h => zero_ne_one (by
    have := congrArg EUCLID.coord1 h
    rwa [(EUCLID.th52 ∅ ∅).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1] at this)
  have h01_11 : p01 ≠ p11 := fun h => zero_ne_one (by
    have := congrArg EUCLID.coord1 h
    rwa [(EUCLID.th52 ∅ FUNCT_3.one).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1] at this)
  have h00_10 : p00 ≠ p10 := fun h => zero_ne_one (by
    have := congrArg EUCLID.coord1 h
    rwa [(EUCLID.th52 ∅ ∅).1, (EUCLID.th52 FUNCT_3.one ∅).1] at this)
  have h10_11 : p10 ≠ p11 := fun h => zero_ne_one (by
    have := congrArg EUCLID.coord2 h
    rwa [(EUCLID.th52 FUNCT_3.one ∅).2, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2] at this)
  have hunf1 : isUnfolded f1 := by
    intro i hi hi1 hi2
    rw [hlen1] at hi2
    have hi_le_1 : i ≤ᵉ FUNCT_3.one := by
      rw [← one_add_two] at hi2
      exact (XREAL_1.th6 (nat_isReal hi) one_isReal two_isReal).mpr hi2
    have hieq : i = FUNCT_3.one := XXREAL_0.th1 (realE (nat_isReal hi)) (realE one_isReal) hi_le_1 hi1
    subst hieq
    rw [LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal))
          (by rw [hlen1, one_add_one]; exact two_le_three),
        LSegSeq_of_bounds EUCLID.two_isNatural (by rw [one_add_one]; exact one_le_two)
          (by rw [hlen1, one_add_one, two_add_one]; exact XXREAL_0.le_refl (realE three_isReal))]
    change LSeg2 (FUNCT_1.apply f1 FUNCT_3.one) (FUNCT_1.apply f1 (FUNCT_3.one +ᶜ FUNCT_3.one)) ∩
      LSeg2 (FUNCT_1.apply f1 (FUNCT_3.one +ᶜ FUNCT_3.one)) (FUNCT_1.apply f1 ((FUNCT_3.one +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) =
      TARSKI.singleton (FUNCT_1.apply f1 (FUNCT_3.one +ᶜ FUNCT_3.one))
    rw [one_add_one, two_add_one, hf1_1, hf1_2, hf1_3]
    exact th15
  have hunf2 : isUnfolded f2 := by
    intro i hi hi1 hi2
    rw [hlen2] at hi2
    have hi_le_1 : i ≤ᵉ FUNCT_3.one := by
      rw [← one_add_two] at hi2
      exact (XREAL_1.th6 (nat_isReal hi) one_isReal two_isReal).mpr hi2
    have hieq : i = FUNCT_3.one := XXREAL_0.th1 (realE (nat_isReal hi)) (realE one_isReal) hi_le_1 hi1
    subst hieq
    rw [LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal))
          (by rw [hlen2, one_add_one]; exact two_le_three),
        LSegSeq_of_bounds EUCLID.two_isNatural (by rw [one_add_one]; exact one_le_two)
          (by rw [hlen2, one_add_one, two_add_one]; exact XXREAL_0.le_refl (realE three_isReal))]
    change LSeg2 (FUNCT_1.apply f2 FUNCT_3.one) (FUNCT_1.apply f2 (FUNCT_3.one +ᶜ FUNCT_3.one)) ∩
      LSeg2 (FUNCT_1.apply f2 (FUNCT_3.one +ᶜ FUNCT_3.one)) (FUNCT_1.apply f2 ((FUNCT_3.one +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one)) =
      TARSKI.singleton (FUNCT_1.apply f2 (FUNCT_3.one +ᶜ FUNCT_3.one))
    rw [one_add_one, two_add_one, hf2_1, hf2_2, hf2_3]
    exact th16
  have hspec1 : isSpecial f1 := by
    intro i hi hi1 hi2
    rw [hlen1] at hi2
    rcases nat_cases_1_2 hi hi1 hi2 with rfl | rfl
    · left; change EUCLID.coord1 (FUNCT_1.apply f1 FUNCT_3.one) = EUCLID.coord1 (FUNCT_1.apply f1 (FUNCT_3.one +ᶜ FUNCT_3.one))
      rw [one_add_one, hf1_1, hf1_2, (EUCLID.th52 ∅ ∅).1, (EUCLID.th52 ∅ FUNCT_3.one).1]
    · right; change EUCLID.coord2 (FUNCT_1.apply f1 CARD_1.num2) = EUCLID.coord2 (FUNCT_1.apply f1 (CARD_1.num2 +ᶜ FUNCT_3.one))
      rw [two_add_one, hf1_2, hf1_3, (EUCLID.th52 ∅ FUNCT_3.one).2, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).2]
  have hspec2 : isSpecial f2 := by
    intro i hi hi1 hi2
    rw [hlen2] at hi2
    rcases nat_cases_1_2 hi hi1 hi2 with rfl | rfl
    · right; change EUCLID.coord2 (FUNCT_1.apply f2 FUNCT_3.one) = EUCLID.coord2 (FUNCT_1.apply f2 (FUNCT_3.one +ᶜ FUNCT_3.one))
      rw [one_add_one, hf2_1, hf2_2, (EUCLID.th52 ∅ ∅).2, (EUCLID.th52 FUNCT_3.one ∅).2]
    · left; change EUCLID.coord1 (FUNCT_1.apply f2 CARD_1.num2) = EUCLID.coord1 (FUNCT_1.apply f2 (CARD_1.num2 +ᶜ FUNCT_3.one))
      rw [two_add_one, hf2_2, hf2_3, (EUCLID.th52 FUNCT_3.one ∅).1, (EUCLID.th52 FUNCT_3.one FUNCT_3.one).1]
  refine ⟨f1, f2,
    tripleSeq_isFinSequenceOf pt00_mem pt01_mem pt11_mem,
    tripleSeq_isFinSequenceOf pt00_mem pt10_mem pt11_mem,
    ⟨tripleSeq_oneToOne h00_01 h00_11 h01_11, hlen1.symm ▸ two_le_three, hunf1, tripleSeq_isSNC, hspec1⟩,
    ⟨tripleSeq_oneToOne h00_10 h00_11 h10_11, hlen2.symm ▸ two_le_three, hunf2, tripleSeq_isSNC, hspec2⟩,
    ?_, ?_, hf1_1, by rw [hlen1]; exact hf1_3, hf2_1, by rw [hlen2]; exact hf2_3⟩
  · -- R2_unit_square = L~f1 ∪ L~f2
    rw [tripleSeq_L_tilde, tripleSeq_L_tilde]
    dsimp only [R2_unit_square, LSeg2]
    rw [LSegN_symm EUCLID.two_isNatural pt11_mem pt10_mem,
        LSegN_symm EUCLID.two_isNatural pt10_mem pt00_mem,
        XBOOLE_0.union_comm (LSegN _ _ p10 p11) (LSegN _ _ p00 p10)]
  · -- L~f1 ∩ L~f2 = {p00, p11}
    rw [tripleSeq_L_tilde, tripleSeq_L_tilde]
    apply TARSKI.extensionality; intro q
    rw [XBOOLE_0.def4, XBOOLE_0.def3, XBOOLE_0.def3, TARSKI.def2]
    constructor
    · rintro ⟨hq1 | hq2, hq3 | hq4⟩
      · left
        have : q ∈ LSeg2 p00 p01 ∩ LSeg2 p00 p10 := (XBOOLE_0.def4 _ _ q).mpr ⟨hq1, hq3⟩
        exact (TARSKI.def1 p00 q).mp (th17 ▸ this)
      · exfalso
        have : q ∈ LSeg2 p00 p01 ∩ LSeg2 p10 p11 := (XBOOLE_0.def4 _ _ q).mpr ⟨hq1, hq4⟩
        rw [(XBOOLE_0.def7 _ _).mp th20] at this
        exact (XBOOLE_0.empty_iff q).mp this
      · exfalso
        have : q ∈ LSeg2 p00 p10 ∩ LSeg2 p01 p11 := (XBOOLE_0.def4 _ _ q).mpr ⟨hq3, hq2⟩
        rw [(XBOOLE_0.def7 _ _).mp th19] at this
        exact (XBOOLE_0.empty_iff q).mp this
      · right
        have : q ∈ LSeg2 p01 p11 ∩ LSeg2 p10 p11 := (XBOOLE_0.def4 _ _ q).mpr ⟨hq2, hq4⟩
        exact (TARSKI.def1 p11 q).mp (th18 ▸ this)
    · have hV := EUCLID.TOP_REAL_isRealLinearSpace EUCLID.two_isNatural
      rintro (rfl | rfl)
      · exact ⟨Or.inl (RLTOPSP1.th68 hV pt00_mem pt01_mem),
               Or.inl (RLTOPSP1.th68 hV pt00_mem pt10_mem)⟩
      · exact ⟨Or.inr (by dsimp only [p01, p11, LSeg2]; rw [LSegN_symm EUCLID.two_isNatural pt01_mem pt11_mem]; exact RLTOPSP1.th68 hV pt11_mem pt01_mem),
               Or.inr (by dsimp only [p10, p11, LSeg2]; rw [LSegN_symm EUCLID.two_isNatural pt10_mem pt11_mem]; exact RLTOPSP1.th68 hV pt11_mem pt10_mem)⟩

/-- `TOPREAL1:25` (`Th25`): if `h` is `being_S-Seq`, then `L~h is_an_arc_of h/.1, h/.len h`. -/
theorem th25 {h : TarskiSet.{u}}
    (hh : FINSEQ_1.isFinSequenceOf TOP_REAL_2.{u}.carrier h)
    (hsseq : isBeingSSeq h) :
    isAnArcOf TOP_REAL_2.{u}.toTopStruct
      (L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h)
      (PARTFUN1.apply_at h FUNCT_3.one) (PARTFUN1.apply_at h (FINSEQ_1.len h)) := by
  obtain ⟨hinj, hlen2, hunf, hsnc, _⟩ := hsseq
  have hlenNat := FINSEQ_1.len_isNatural hh.1
  -- Partial union U(k) = { x ∈ TOP-REAL 2 | ∃ i ∈ NAT, 1 ≤ i ∧ i + 1 ≤ k ∧ x ∈ LSeg(h, i) }
  let U : TarskiSet.{u} → TarskiSet.{u} := fun k =>
    AXIOMS.sep TOP_REAL_2.{u}.carrier (fun x =>
      ∃ i, ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
        i +ᶜ FUNCT_3.one ≤ᵉ k ∧ x ∈ LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h i)
  have hU_sub : ∀ k, U k ⊆ TOP_REAL_2.{u}.carrier :=
    fun _ _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hmem_U : ∀ k x, x ∈ U k ↔
      ∃ i, ORDINAL1.isNatural i ∧ (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ i ∧
        i +ᶜ FUNCT_3.one ≤ᵉ k ∧ x ∈ LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h i := by
    intro k x; unfold U; rw [AXIOMS.sep_iff]
    exact ⟨fun hx => hx.2, fun ⟨i, hi, h1, h2, hx⟩ => ⟨LSegSeq_subset EUCLID.two_isNatural x hx, i, hi, h1, h2, hx⟩⟩
  let P : TarskiSet.{u} → Prop := fun k =>
    k ≤ᵉ FINSEQ_1.len h →
      isAnArcOf TOP_REAL_2.{u}.toTopStruct (U k)
        (PARTFUN1.apply_at h FUNCT_3.one) (PARTFUN1.apply_at h k)
  have hbase : P CARD_1.num2 := by
    intro _
    have hU2 : U CARD_1.num2 = LSeg2 (PARTFUN1.apply_at h FUNCT_3.one) (PARTFUN1.apply_at h CARD_1.num2) := by
      have h11 : (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len h := by
        rw [one_add_one]; exact hlen2
      have hseg1 : LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h FUNCT_3.one =
          LSeg2 (PARTFUN1.apply_at h FUNCT_3.one) (PARTFUN1.apply_at h CARD_1.num2) := by
        rw [LSegSeq_of_bounds EUCLID.two_isNatural (XXREAL_0.le_refl (realE one_isReal)) h11, one_add_one]
      apply TARSKI.extensionality; intro x
      rw [hmem_U CARD_1.num2 x]
      constructor
      · rintro ⟨i, hi, hi1, hi2, hx⟩
        have hi_le_1 : i ≤ᵉ FUNCT_3.one := by
          rw [← one_add_one] at hi2
          exact (XREAL_1.th6 (nat_isReal hi) one_isReal one_isReal).mpr hi2
        have hieq : i = FUNCT_3.one := XXREAL_0.th1 (realE (nat_isReal hi)) (realE one_isReal) hi_le_1 hi1
        subst hieq; exact hseg1 ▸ hx
      · intro hx
        exact ⟨FUNCT_3.one, one_isNat, XXREAL_0.le_refl (realE one_isReal),
          by rw [one_add_one]; exact XXREAL_0.le_refl (realE two_isReal), hseg1.symm ▸ hx⟩
    rw [hU2]
    have hp1 := finseq_apply_mem hh one_isNat (XXREAL_0.le_refl (realE one_isReal))
      (XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlenNat)) one_le_two hlen2)
    have hp2 := finseq_apply_mem hh EUCLID.two_isNatural one_le_two hlen2
    have hne : PARTFUN1.apply_at h FUNCT_3.one ≠ PARTFUN1.apply_at h CARD_1.num2 := by
      intro heq
      have h1dom : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom h := by
        rw [← FINSEQ_1.def3 hh.1]
        exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (realE one_isReal),
          XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlenNat)) one_le_two hlen2⟩
      have h2dom : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom h := by
        rw [← FINSEQ_1.def3 hh.1]
        exact (FINSEQ_1.th1 EUCLID.two_isNatural).mpr ⟨one_le_two, hlen2⟩
      have h12 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num2 := hinj FUNCT_3.one CARD_1.num2 h1dom h2dom heq
      have h0eq : (FUNCT_3.one : TarskiSet.{u}) = ∅ := by
        have := congrArg (fun t => t -ᶜ FUNCT_3.one) h12
        change FUNCT_3.one -ᶜ FUNCT_3.one = CARD_1.num2 -ᶜ FUNCT_3.one at this
        rw [sub_self_c one_isReal, ← one_add_one,
            XCMPLX_1.th29 one_isComplex one_isComplex one_isComplex,
            sub_self_c one_isReal, zero_add_c one_isReal] at this
        exact this.symm
      exact zero_ne_one h0eq.symm
    exact th9 EUCLID.two_isNatural hp1 hp2 hne
  have hstep : ∀ k, ORDINAL1.isNatural k → (CARD_1.num2 : TarskiSet.{u}) ≤ᵉ k → P k → P (k +ᶜ FUNCT_3.one) := by
    intro k hk hk2 hPk hk1_le
    have hkR := nat_isReal hk
    have hk1Nat : ORDINAL1.isNatural (k +ᶜ FUNCT_3.one) := by
      rw [nat_add_one_eq_succ hk]; exact ORDINAL1.succ_isNatural hk
    have hk1R := nat_isReal hk1Nat
    have h1_le_k : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ k :=
      XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE hkR) one_le_two hk2
    have hk_le_k1 : k ≤ᵉ k +ᶜ FUNCT_3.one := by
      have := (XREAL_1.th6 zero_isReal one_isReal hkR).mp XREAL_0.lm8
      rwa [zero_add_c hkR, XCMPLX_0.add_comm one_isComplex (realC hkR)] at this
    have hk_le_len : k ≤ᵉ FINSEQ_1.len h :=
      XXREAL_0.th2 (realE hkR) (realE hk1R) (realE (nat_isReal hlenNat)) hk_le_k1 hk1_le
    have harc_k := hPk hk_le_len
    -- U(k + 1) = U(k) ∪ LSeg(h/.k, h/.(k + 1))
    have hseg_k : LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h k =
        LSeg2 (PARTFUN1.apply_at h k) (PARTFUN1.apply_at h (k +ᶜ FUNCT_3.one)) :=
      LSegSeq_of_bounds EUCLID.two_isNatural h1_le_k hk1_le
    have hUk1 : U (k +ᶜ FUNCT_3.one) =
        U k ∪ LSeg2 (PARTFUN1.apply_at h k) (PARTFUN1.apply_at h (k +ᶜ FUNCT_3.one)) := by
      apply TARSKI.extensionality; intro x
      rw [hmem_U (k +ᶜ FUNCT_3.one) x, XBOOLE_0.def3, hmem_U k x, ← hseg_k]
      constructor
      · rintro ⟨i, hi, hi1, hi_le_k1, hx⟩
        by_cases hik : i = k
        · subst hik; exact Or.inr hx
        · left
          have hi_le_k : i ≤ᵉ k := (XREAL_1.th6 (nat_isReal hi) hkR one_isReal).mpr hi_le_k1
          have hi_lt_k : i <ᵉ k := ⟨hi_le_k, hik⟩
          have hi1_le_k : i +ᶜ FUNCT_3.one ≤ᵉ k := by
            rcases NAT_1.th6 hk with hk0 | ⟨m, hm, hmk⟩
            · rw [hk0] at hi_le_k
              have := XXREAL_0.th2 (realE one_isReal) (realE (nat_isReal hi)) (realE zero_isReal) hi1 hi_le_k
              exact absurd (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) XREAL_0.lm8 this) zero_ne_one
            · rw [hmk] at hi_lt_k ⊢
              have hi_le_m := (NAT_1.th13 hi hm).mp hi_lt_k
              exact (XREAL_1.th6 (nat_isReal hi) (nat_isReal hm) one_isReal).mp hi_le_m
          exact ⟨i, hi, hi1, hi1_le_k, hx⟩
      · rintro (⟨i, hi, hi1, hi1_le_k, hx⟩ | hx)
        · exact ⟨i, hi, hi1, XXREAL_0.th2 (realE (XREAL_0.add_isReal (nat_isReal hi) one_isReal))
            (realE hkR) (realE hk1R) hi1_le_k hk_le_k1, hx⟩
        · exact ⟨k, hk, h1_le_k, XXREAL_0.le_refl (realE hk1R), hx⟩
    -- U(k) ∩ LSeg(h/.k, h/.(k + 1)) = {h/.k}
    have hinter : U k ∩ LSeg2 (PARTFUN1.apply_at h k) (PARTFUN1.apply_at h (k +ᶜ FUNCT_3.one)) =
        TARSKI.singleton (PARTFUN1.apply_at h k) := by
      rw [← hseg_k]
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, hmem_U k x, TARSKI.def1]
      constructor
      · rintro ⟨⟨i, hi, hi1, hi1_le_k, hxi⟩, hxk⟩
        by_cases hi1_eq : i +ᶜ FUNCT_3.one = k
        · have hi2_le_len : i +ᶜ CARD_1.num2 ≤ᵉ FINSEQ_1.len h := by
            rw [← one_add_one, XCMPLX_1.th1 (realC (nat_isReal hi)) one_isComplex one_isComplex, hi1_eq]
            exact hk1_le
          have hunf_i := hunf i hi hi1 hi2_le_len
          rw [hi1_eq] at hunf_i
          have hxint : x ∈ LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h i ∩
              LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h k :=
            (XBOOLE_0.def4 _ _ x).mpr ⟨hxi, hxk⟩
          exact (TARSKI.def1 _ x).mp (hunf_i ▸ hxint)
        · exfalso
          have hi1_lt_k : i +ᶜ FUNCT_3.one <ᵉ k := ⟨hi1_le_k, hi1_eq⟩
          have hmiss := hsnc i k hi hk hi1_lt_k
          have hxint : x ∈ LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h i ∩
              LSegSeq (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural h k :=
            (XBOOLE_0.def4 _ _ x).mpr ⟨hxi, hxk⟩
          rw [(XBOOLE_0.def7 _ _).mp hmiss] at hxint
          exact (XBOOLE_0.empty_iff x).mp hxint
      · rintro rfl
        have hk_in_k := (th21 EUCLID.two_isNatural hh hk h1_le_k hk1_le).1
        -- Also h/.k ∈ U(k): witness i = k - 1 (since k ≥ 2, ∃ m ∈ NAT, k = m + 1)
        obtain ⟨m, hm, hmk⟩ := (NAT_1.th6 hk).resolve_left (fun hk0 => by
          rw [hk0] at hk2
          have h01 := XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE zero_isReal) one_le_two hk2
          exact zero_ne_one (XXREAL_0.th1 (realE zero_isReal) (realE one_isReal) XREAL_0.lm8 h01))
        have hm1_eq : m +ᶜ FUNCT_3.one = k := hmk.symm
        have h1_le_m : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ m := by
          rw [← one_add_one, ← hm1_eq] at hk2
          exact (XREAL_1.th6 one_isReal (nat_isReal hm) one_isReal).mpr hk2
        have hm1_le_len : m +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len h := hm1_eq.symm ▸ hk_le_len
        have hk_in_m := (th21 EUCLID.two_isNatural hh hm h1_le_m hm1_le_len).2
        rw [hm1_eq] at hk_in_m
        exact ⟨⟨m, hm, h1_le_m, by rw [hm1_eq]; exact XXREAL_0.le_refl (realE hkR), hk_in_m⟩, hk_in_k⟩
    have hpk := finseq_apply_mem hh hk h1_le_k hk_le_len
    have hpk1 := finseq_apply_mem hh hk1Nat
      (XXREAL_0.th2 (realE one_isReal) (realE hkR) (realE hk1R) h1_le_k hk_le_k1) hk1_le
    rw [hUk1]
    exact th10 EUCLID.two_isNatural (hU_sub k) hpk hpk1 harc_k hinter
  have hall := NAT_1.sch_Ind1 EUCLID.two_isNatural P hbase hstep (FINSEQ_1.len h) hlenNat hlen2
  exact hall (XXREAL_0.le_refl (realE (nat_isReal hlenNat)))

/-- `TOPREAL1:def 9` (`Def9`): `P is being_S-P_arc` iff `P = L~f` for some `being_S-Seq` `f`. -/
def isBeingSPArc (P : TarskiSet.{u}) : Prop :=
  ∃ f, FINSEQ_1.isFinSequenceOf TOP_REAL_2.{u}.carrier f ∧ isBeingSSeq f ∧
    P = L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f

/-- `TOPREAL1:26` (`Th26`): if `P1 is being_S-P_arc`, then `P1 ≠ ∅`. -/
theorem th26 {P1 : TarskiSet.{u}} (h : isBeingSPArc P1) : P1 ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨f, hf, hsseq, rfl⟩ := h
  exact th23 EUCLID.two_isNatural hf hsseq.2.1

/-- Registration: `being_S-P_arc -> non empty`. -/
theorem beingSPArc_nonempty {P : TarskiSet.{u}} (h : isBeingSPArc P) : P ≠ (∅ : TarskiSet.{u}) :=
  th26 h

/-- `TOPREAL1:27` (`Th27`): `R^2-unit_square` is the union of two `being_S-P_arc` sets
    intersecting in `{|[0,0]|, |[1,1]|}`. -/
theorem th27 :
    ∃ P1 P2, P1 ⊆ TOP_REAL_2.{u}.carrier ∧ P2 ⊆ TOP_REAL_2.{u}.carrier ∧
      P1 ≠ (∅ : TarskiSet.{u}) ∧ P2 ≠ (∅ : TarskiSet.{u}) ∧
      isBeingSPArc P1 ∧ isBeingSPArc P2 ∧
      R2_unit_square.{u} = P1 ∪ P2 ∧
      P1 ∩ P2 = TARSKI.upair (EUCLID.point2 (∅ : TarskiSet.{u}) ∅) (EUCLID.point2 FUNCT_3.one FUNCT_3.one) := by
  obtain ⟨f1, f2, hf1, hf2, hs1, hs2, hunion, hinter, _, _, _, _⟩ := th24.{u}
  have hsp1 : isBeingSPArc (L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f1) :=
    ⟨f1, hf1, hs1, rfl⟩
  have hsp2 : isBeingSPArc (L_tilde (CARD_1.num2 : TarskiSet.{u}) EUCLID.two_isNatural f2) :=
    ⟨f2, hf2, hs2, rfl⟩
  exact ⟨_, _, L_tilde_subset EUCLID.two_isNatural, L_tilde_subset EUCLID.two_isNatural,
    th26 hsp1, th26 hsp2, hsp1, hsp2, hunion, hinter⟩

/-- `TOPREAL1:28` (`Th28`): every `being_S-P_arc` is an arc between some two points of `TOP-REAL 2`. -/
theorem th28 {P : TarskiSet.{u}} (h : isBeingSPArc P) :
    ∃ p1 p2, p1 ∈ TOP_REAL_2.{u}.carrier ∧ p2 ∈ TOP_REAL_2.{u}.carrier ∧
      isAnArcOf TOP_REAL_2.{u}.toTopStruct P p1 p2 := by
  obtain ⟨f, hf, hsseq, rfl⟩ := h
  have hlenNat := FINSEQ_1.len_isNatural hf.1
  have hlen2 := hsseq.2.1
  have h1_le_len : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FINSEQ_1.len f :=
    XXREAL_0.th2 (realE one_isReal) (realE two_isReal) (realE (nat_isReal hlenNat)) one_le_two hlen2
  exact ⟨PARTFUN1.apply_at f FUNCT_3.one, PARTFUN1.apply_at f (FINSEQ_1.len f),
    finseq_apply_mem hf one_isNat (XXREAL_0.le_refl (realE one_isReal)) h1_le_len,
    finseq_apply_mem hf hlenNat h1_le_len (XXREAL_0.le_refl (realE (nat_isReal hlenNat))),
    th25 hf hsseq⟩

/-- `TOPREAL1:29` (`Th29`): every `being_S-P_arc` `P` admits a homeomorphism `I[01] → (TOP-REAL 2)|P`. -/
theorem th29 {P : TarskiSet.{u}} (h : isBeingSPArc P) :
    ∃ f, FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier (PRE_TOPC.restrictTop TOP_REAL_2.{u}.toTopStruct P).carrier ∧
      TOPS_2.isHomeomorphism BORSUK_1.I01.{u} (PRE_TOPC.restrictTop TOP_REAL_2.{u}.toTopStruct P) f := by
  obtain ⟨_, _, _, _, f, hfn, hhom, _, _⟩ := th28 h
  exact ⟨f, hfn, hhom⟩

/-! ## Section 6: Schemes `TRSubsetEx`, `TRSubsetUniq` and Half-lines (`Def10`–`Def13`, `Th30`–`Th38`) -/

/-- `TOPREAL1:sch 2` (`TRSubsetEx`): existence of a subset of `TOP-REAL n` defined by a predicate `P`. -/
theorem sch_TRSubsetEx {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (P : TarskiSet.{u} → Prop) :
    ∃ A, A ⊆ (EUCLID.TOP_REAL n hn).carrier ∧
      ∀ p, p ∈ (EUCLID.TOP_REAL n hn).carrier → (p ∈ A ↔ P p) :=
  ⟨AXIOMS.sep (EUCLID.TOP_REAL n hn).carrier P,
   fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1,
   fun p hp => by rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩⟩

/-- `TOPREAL1:sch 3` (`TRSubsetUniq`): uniqueness of a subset of `TOP-REAL n` defined by a predicate `P`. -/
theorem sch_TRSubsetUniq {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) (P : TarskiSet.{u} → Prop)
    {A B : TarskiSet.{u}}
    (hAsub : A ⊆ (EUCLID.TOP_REAL n hn).carrier) (hBsub : B ⊆ (EUCLID.TOP_REAL n hn).carrier)
    (hA : ∀ p, p ∈ (EUCLID.TOP_REAL n hn).carrier → (p ∈ A ↔ P p))
    (hB : ∀ p, p ∈ (EUCLID.TOP_REAL n hn).carrier → (p ∈ B ↔ P p)) :
    A = B := by
  apply TARSKI.extensionality; intro x
  exact ⟨fun hx => (hB x (hAsub x hx)).mpr ((hA x (hAsub x hx)).mp hx),
         fun hx => (hA x (hBsub x hx)).mpr ((hB x (hBsub x hx)).mp hx)⟩

/-- `TOPREAL1:def 10` (`Def10`): `north_halfline p = { x ∈ TOP-REAL 2 | x`1 = p`1 ∧ x`2 ≥ p`2 }`. -/
noncomputable def north_halfline (p : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep TOP_REAL_2.{u}.carrier (fun x => EUCLID.coord1 x = EUCLID.coord1 p ∧ EUCLID.coord2 p ≤ᵉ EUCLID.coord2 x)

/-- `TOPREAL1:def 11` (`Def11`): `east_halfline p = { x ∈ TOP-REAL 2 | x`1 ≥ p`1 ∧ x`2 = p`2 }`. -/
noncomputable def east_halfline (p : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep TOP_REAL_2.{u}.carrier (fun x => EUCLID.coord1 p ≤ᵉ EUCLID.coord1 x ∧ EUCLID.coord2 x = EUCLID.coord2 p)

/-- `TOPREAL1:def 12` (`Def12`): `south_halfline p = { x ∈ TOP-REAL 2 | x`1 = p`1 ∧ x`2 ≤ p`2 }`. -/
noncomputable def south_halfline (p : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep TOP_REAL_2.{u}.carrier (fun x => EUCLID.coord1 x = EUCLID.coord1 p ∧ EUCLID.coord2 x ≤ᵉ EUCLID.coord2 p)

/-- `TOPREAL1:def 13` (`Def13`): `west_halfline p = { x ∈ TOP-REAL 2 | x`1 ≤ p`1 ∧ x`2 = p`2 }`. -/
noncomputable def west_halfline (p : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep TOP_REAL_2.{u}.carrier (fun x => EUCLID.coord1 x ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 x = EUCLID.coord2 p)

theorem def10 {p x : TarskiSet.{u}} (hx : x ∈ TOP_REAL_2.{u}.carrier) :
    x ∈ north_halfline p ↔ EUCLID.coord1 x = EUCLID.coord1 p ∧ EUCLID.coord2 p ≤ᵉ EUCLID.coord2 x := by
  unfold north_halfline; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem def11 {p x : TarskiSet.{u}} (hx : x ∈ TOP_REAL_2.{u}.carrier) :
    x ∈ east_halfline p ↔ EUCLID.coord1 p ≤ᵉ EUCLID.coord1 x ∧ EUCLID.coord2 x = EUCLID.coord2 p := by
  unfold east_halfline; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem def12 {p x : TarskiSet.{u}} (hx : x ∈ TOP_REAL_2.{u}.carrier) :
    x ∈ south_halfline p ↔ EUCLID.coord1 x = EUCLID.coord1 p ∧ EUCLID.coord2 x ≤ᵉ EUCLID.coord2 p := by
  unfold south_halfline; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem def13 {p x : TarskiSet.{u}} (hx : x ∈ TOP_REAL_2.{u}.carrier) :
    x ∈ west_halfline p ↔ EUCLID.coord1 x ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 x = EUCLID.coord2 p := by
  unfold west_halfline; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- `TOPREAL1:30` (`Th30`): `north_halfline p = { q ∈ TOP-REAL 2 | q`1 = p`1 ∧ q`2 ≥ p`2 }`. -/
theorem th30 (p : TarskiSet.{u}) :
    north_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun q => EUCLID.coord1 q = EUCLID.coord1 p ∧ EUCLID.coord2 p ≤ᵉ EUCLID.coord2 q) := rfl

/-- `TOPREAL1:31` (`Th31`): `north_halfline p = { |[p`1, r]| | r ∈ REAL ∧ r ≥ p`2 }`. -/
theorem th31 {p : TarskiSet.{u}} (_hp : p ∈ TOP_REAL_2.{u}.carrier) :
    north_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun x => ∃ r, r ∈ NUMBERS.REAL ∧ EUCLID.coord2 p ≤ᵉ r ∧ x = EUCLID.point2 (EUCLID.coord1 p) r) := by
  apply TARSKI.extensionality; intro x
  rw [north_halfline, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hxTR, hc1, hc2⟩
    exact ⟨hxTR, EUCLID.coord2 x, coord2_isReal hxTR, hc2, by rw [← hc1]; exact EUCLID.th53 hxTR⟩
  · rintro ⟨hxTR, r, _, hr, rfl⟩
    rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
    exact ⟨hxTR, rfl, hr⟩

/-- `TOPREAL1:32` (`Th32`): `east_halfline p = { q ∈ TOP-REAL 2 | q`1 ≥ p`1 ∧ q`2 = p`2 }`. -/
theorem th32 (p : TarskiSet.{u}) :
    east_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun q => EUCLID.coord1 p ≤ᵉ EUCLID.coord1 q ∧ EUCLID.coord2 q = EUCLID.coord2 p) := rfl

/-- `TOPREAL1:33` (`Th33`): `east_halfline p = { |[r, p`2]| | r ∈ REAL ∧ r ≥ p`1 }`. -/
theorem th33 {p : TarskiSet.{u}} (_hp : p ∈ TOP_REAL_2.{u}.carrier) :
    east_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun x => ∃ r, r ∈ NUMBERS.REAL ∧ EUCLID.coord1 p ≤ᵉ r ∧ x = EUCLID.point2 r (EUCLID.coord2 p)) := by
  apply TARSKI.extensionality; intro x
  rw [east_halfline, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hxTR, hc1, hc2⟩
    exact ⟨hxTR, EUCLID.coord1 x, coord1_isReal hxTR, hc1, by rw [← hc2]; exact EUCLID.th53 hxTR⟩
  · rintro ⟨hxTR, r, _, hr, rfl⟩
    rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
    exact ⟨hxTR, hr, rfl⟩

/-- `TOPREAL1:34` (`Th34`): `south_halfline p = { q ∈ TOP-REAL 2 | q`1 = p`1 ∧ q`2 ≤ p`2 }`. -/
theorem th34 (p : TarskiSet.{u}) :
    south_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun q => EUCLID.coord1 q = EUCLID.coord1 p ∧ EUCLID.coord2 q ≤ᵉ EUCLID.coord2 p) := rfl

/-- `TOPREAL1:35` (`Th35`): `south_halfline p = { |[p`1, r]| | r ∈ REAL ∧ r ≤ p`2 }`. -/
theorem th35 {p : TarskiSet.{u}} (_hp : p ∈ TOP_REAL_2.{u}.carrier) :
    south_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun x => ∃ r, r ∈ NUMBERS.REAL ∧ r ≤ᵉ EUCLID.coord2 p ∧ x = EUCLID.point2 (EUCLID.coord1 p) r) := by
  apply TARSKI.extensionality; intro x
  rw [south_halfline, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hxTR, hc1, hc2⟩
    exact ⟨hxTR, EUCLID.coord2 x, coord2_isReal hxTR, hc2, by rw [← hc1]; exact EUCLID.th53 hxTR⟩
  · rintro ⟨hxTR, r, _, hr, rfl⟩
    rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
    exact ⟨hxTR, rfl, hr⟩

/-- `TOPREAL1:36` (`Th36`): `west_halfline p = { q ∈ TOP-REAL 2 | q`1 ≤ p`1 ∧ q`2 = p`2 }`. -/
theorem th36 (p : TarskiSet.{u}) :
    west_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun q => EUCLID.coord1 q ≤ᵉ EUCLID.coord1 p ∧ EUCLID.coord2 q = EUCLID.coord2 p) := rfl

/-- `TOPREAL1:37` (`Th37`): `west_halfline p = { |[r, p`2]| | r ∈ REAL ∧ r ≤ p`1 }`. -/
theorem th37 {p : TarskiSet.{u}} (_hp : p ∈ TOP_REAL_2.{u}.carrier) :
    west_halfline p = AXIOMS.sep TOP_REAL_2.{u}.carrier
      (fun x => ∃ r, r ∈ NUMBERS.REAL ∧ r ≤ᵉ EUCLID.coord1 p ∧ x = EUCLID.point2 r (EUCLID.coord2 p)) := by
  apply TARSKI.extensionality; intro x
  rw [west_halfline, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hxTR, hc1, hc2⟩
    exact ⟨hxTR, EUCLID.coord1 x, coord1_isReal hxTR, hc1, by rw [← hc2]; exact EUCLID.th53 hxTR⟩
  · rintro ⟨hxTR, r, _, hr, rfl⟩
    rw [(EUCLID.th52 _ _).1, (EUCLID.th52 _ _).2]
    exact ⟨hxTR, hr, rfl⟩

/-- `TOPREAL1:38` (`Th38`): `p` belongs to all four of its halflines. -/
theorem th38 {p : TarskiSet.{u}} (hp : p ∈ TOP_REAL_2.{u}.carrier) :
    p ∈ west_halfline p ∧ p ∈ east_halfline p ∧ p ∈ north_halfline p ∧ p ∈ south_halfline p := by
  have hc1 := realE (coord1_isReal hp)
  have hc2 := realE (coord2_isReal hp)
  exact ⟨(def13 hp).mpr ⟨XXREAL_0.le_refl hc1, rfl⟩,
         (def11 hp).mpr ⟨XXREAL_0.le_refl hc1, rfl⟩,
         (def10 hp).mpr ⟨rfl, XXREAL_0.le_refl hc2⟩,
         (def12 hp).mpr ⟨rfl, XXREAL_0.le_refl hc2⟩⟩

/-- Registrations: all four halflines of `p ∈ TOP-REAL 2` are non-empty. -/
theorem north_halfline_nonempty {p : TarskiSet.{u}} (hp : p ∈ TOP_REAL_2.{u}.carrier) :
    north_halfline p ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff p).mp (h ▸ (th38 hp).2.2.1)

theorem east_halfline_nonempty {p : TarskiSet.{u}} (hp : p ∈ TOP_REAL_2.{u}.carrier) :
    east_halfline p ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff p).mp (h ▸ (th38 hp).2.1)

theorem south_halfline_nonempty {p : TarskiSet.{u}} (hp : p ∈ TOP_REAL_2.{u}.carrier) :
    south_halfline p ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff p).mp (h ▸ (th38 hp).2.2.2)

theorem west_halfline_nonempty {p : TarskiSet.{u}} (hp : p ∈ TOP_REAL_2.{u}.carrier) :
    west_halfline p ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff p).mp (h ▸ (th38 hp).1)

end TOPREAL1
