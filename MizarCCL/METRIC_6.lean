module

public import MizarCCL.TARSKI
public import MizarCCL.AXIOMS
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.NAT_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.VALUED_0
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2
public import MizarCCL.SEQM_3
public import MizarCCL.METRIC_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.TBSP_1

@[expose] public section

/-
Copyright (c) 1991-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# METRIC_6 — Sequences in Metric Spaces

Translated from Mizar Mathematical Library article `METRIC_6`
by Stanisława Kanas and Adam Lecko (December 12, 1991).
-/

namespace METRIC_6

open TARSKI AXIOMS XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ" => XCMPLX_0.neg
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ one_isNatural

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  NUMBERS.th11 _ ha

private theorem rE {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XXREAL_0.isExtReal a :=
  NUMBERS.th31 _ ha

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal]
  exact ARYTM_0.th11 ha zero_isReal rfl

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : (∅ : TarskiSet.{u}) +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) (rC ha), add_zero_r ha]

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : a *ᶜ FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal]
  exact ARYTM_0.th19 ha one_isReal rfl

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one := by
  refine ⟨XREAL_0.lm8, fun h => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
  rw [← h] at hmem
  exact (XBOOLE_0.empty_iff ∅).mp hmem

theorem toEl {A x : TarskiSet.{u}} (hx : x ∈ A) :
    SUBSET_1.isElement x A :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem fromEl {A x : TarskiSet.{u}} (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x A) : x ∈ A := by
  rcases hx with ⟨h0, _⟩ | ⟨_, hmem⟩
  · exact absurd (TARSKI.extensionality fun y => ⟨fun hy => False.elim (h0 ⟨y, hy⟩), fun hy => False.elim ((XBOOLE_0.empty_iff y).mp hy)⟩) hAne
  · exact hmem

theorem toOneEl {M : METRIC_1.MetrStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ M.carrier) :
    STRUCT_0.isElement x M.toOneSorted :=
  toEl hx

theorem dist_isReal {M : METRIC_1.MetrStruct.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ M.carrier) (hb : b ∈ M.carrier) :
    XREAL_0.isReal (METRIC_1.dist M a b) :=
  METRIC_1.dist_isReal (toOneEl ha) (toOneEl hb)

private theorem NAT_ne_empty : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ ORDINAL1.empty_isNatural)

theorem REAL_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h ▸ zero_isReal)

private theorem le_trans_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (rE ha) (rE hb) (rE hc) h1 h2

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a ≤ᵉ b) (h2 : b <ᵉ c) : a <ᵉ c := by
  refine ⟨le_trans_r ha hb hc h1 h2.1, fun heq => ?_⟩
  subst heq
  exact h2.2 (XXREAL_0.th1 (rE ha) (rE hb) h1 h2.1).symm

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : a <ᵉ b) (h2 : b ≤ᵉ c) : a <ᵉ c := by
  refine ⟨le_trans_r ha hb hc h1.1 h2, fun heq => ?_⟩
  subst heq
  exact h1.2 (XXREAL_0.th1 (rE ha) (rE hb) h1.1 h2)

-- ============================================================================
-- Preliminaries (Th1..Th6, Def1)
-- ============================================================================

/-- Mizar `METRIC_6:1`: `|dist(x, z) - dist(y, z)| ≤ dist(x, y)`. -/
theorem th1 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    {x y z : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hz : z ∈ X.carrier) :
    COMPLEX1.cabs (METRIC_1.dist X x z -ᶜ METRIC_1.dist X y z) ≤ᵉ METRIC_1.dist X x y := by
  have hxz : XREAL_0.isReal (METRIC_1.dist X x z) := dist_isReal hx hz
  have hyz : XREAL_0.isReal (METRIC_1.dist X y z) := dist_isReal hy hz
  have hxy : XREAL_0.isReal (METRIC_1.dist X x y) := dist_isReal hx hy
  have htri1 : METRIC_1.dist X x z ≤ᵉ METRIC_1.dist X x y +ᶜ METRIC_1.dist X y z :=
    hX.2.2.2 x y z (toOneEl hx) (toOneEl hy) (toOneEl hz)
  have htri2 : METRIC_1.dist X y z ≤ᵉ METRIC_1.dist X x y +ᶜ METRIC_1.dist X x z := by
    have h := hX.2.2.2 y x z (toOneEl hy) (toOneEl hx) (toOneEl hz)
    have hsym : METRIC_1.dist X y x = METRIC_1.dist X x y :=
      hX.2.2.1 y x (toOneEl hy) (toOneEl hx)
    change METRIC_1.dist X y z ≤ᵉ METRIC_1.dist X y x +ᶜ METRIC_1.dist X x z at h
    rw [hsym] at h; exact h
  have hle1 : METRIC_1.dist X x z -ᶜ METRIC_1.dist X y z ≤ᵉ METRIC_1.dist X x y :=
    (XREAL_1.th20 hxz hyz hxy).mp (by rw [XCMPLX_0.add_comm (rC hyz) (rC hxy)]; exact htri1)
  have hle2 : METRIC_1.dist X y z -ᶜ METRIC_1.dist X x z ≤ᵉ METRIC_1.dist X x y :=
    (XREAL_1.th20 hyz hxz hxy).mp (by rw [XCMPLX_0.add_comm (rC hxz) (rC hxy)]; exact htri2)
  have hneg : -ᶜ (METRIC_1.dist X x y) ≤ᵉ METRIC_1.dist X x z -ᶜ METRIC_1.dist X y z := by
    have h := (XREAL_1.th24 (XREAL_0.sub_isReal hyz hxz) hxy).mp hle2
    rw [XCMPLX_1.th142 (rC hyz) (rC hxz)] at h
    exact h
  exact (ABSVALUE.th5 (XREAL_0.sub_isReal hxz hyz) hxy).mp ⟨hneg, hle1⟩

/-- Mizar `METRIC_6:2`: if `G is_metric_of A`, then `0 ≤ G.(a, b)`. -/
theorem th2 {A G a b : TarskiSet.{u}} (hG : PCOMPS_1.isMetricOf G A)
    (ha : a ∈ A) (hb : b ∈ A) :
    (∅ : TarskiSet.{u}) ≤ᵉ BINOP_1.apply2 G a b := by
  have hM := PCOMPS_1.SpaceMetr_isMetrSpace hG
  exact METRIC_1.th5 hM.2.2.1 hM.2.2.2 hM.1 (toEl ha) (toEl hb)

/-- Mizar `METRIC_6:3`: `G is_metric_of A ↔ G is Reflexive ∧ discerning ∧ symmetric ∧ triangle`. -/
theorem th3 {A G : TarskiSet.{u}}
    (hG : FUNCT_2.isFunctionOf G (ZFMISC_1.product A A) NUMBERS.REAL) :
    PCOMPS_1.isMetricOf G A ↔
      METRIC_1.isFnReflexive A G ∧ METRIC_1.isFnDiscerning A G ∧
      METRIC_1.isFnSymmetric A G ∧ METRIC_1.isFnTriangle A G :=
  PCOMPS_1.th35 hG

/-- Mizar `METRIC_6:4`: for a metric space `X`, `the distance of X` is Reflexive, discerning, symmetric, triangle. -/
theorem th4 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X) :
    METRIC_1.isFnReflexive X.carrier X.distance ∧
    METRIC_1.isFnDiscerning X.carrier X.distance ∧
    METRIC_1.isFnSymmetric X.carrier X.distance ∧
    METRIC_1.isFnTriangle X.carrier X.distance :=
  hX

/-- Mizar `METRIC_6:5`: `G is_metric_of A ↔ G is Reflexive ∧ discerning ∧ ∀ a b c, G.(b, c) ≤ G.(a, b) + G.(a, c)`. -/
theorem th5 {A G : TarskiSet.{u}} (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hG : FUNCT_2.isFunctionOf G (ZFMISC_1.product A A) NUMBERS.REAL) :
    PCOMPS_1.isMetricOf G A ↔
      METRIC_1.isFnReflexive A G ∧ METRIC_1.isFnDiscerning A G ∧
      ∀ a b c, a ∈ A → b ∈ A → c ∈ A →
        BINOP_1.apply2 G b c ≤ᵉ BINOP_1.apply2 G a b +ᶜ BINOP_1.apply2 G a c := by
  rw [th3 hG]
  constructor
  · rintro ⟨href, hdisc, hsym, htri⟩
    refine ⟨href, hdisc, fun a b c ha hb hc => ?_⟩
    rw [hsym a b (toEl ha) (toEl hb)]
    exact htri b a c (toEl hb) (toEl ha) (toEl hc)
  · rintro ⟨href, hdisc, h3⟩
    have hsym : METRIC_1.isFnSymmetric A G := by
      intro a b ha hb
      have ha' : a ∈ A := fromEl hAne ha
      have hb' : b ∈ A := fromEl hAne hb
      have hba_r : XREAL_0.isReal (BINOP_1.apply2 G b a) :=
        FUNCT_2.th5 hG REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨hb', ha'⟩)
      have hab_r : XREAL_0.isReal (BINOP_1.apply2 G a b) :=
        FUNCT_2.th5 hG REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha', hb'⟩)
      have h1 : BINOP_1.apply2 G b a ≤ᵉ BINOP_1.apply2 G a b := by
        have := h3 a b a ha' hb' ha'
        rw [href a ha, add_zero_r hab_r] at this
        exact this
      have h2 : BINOP_1.apply2 G a b ≤ᵉ BINOP_1.apply2 G b a := by
        have := h3 b a b hb' ha' hb'
        rw [href b hb, add_zero_r hba_r] at this
        exact this
      exact XXREAL_0.th1 (rE hab_r) (rE hba_r) h2 h1
    refine ⟨href, hdisc, hsym, fun a b c ha hb hc => ?_⟩
    have ha' : a ∈ A := fromEl hAne ha
    have hb' : b ∈ A := fromEl hAne hb
    have hc' : c ∈ A := fromEl hAne hc
    rw [hsym a b ha hb]
    exact h3 b a c hb' ha' hc'

/-- Mizar `METRIC_6:def 1`: `bounded_metric(A, G)`, the function `(a, b) ↦ G.(a, b) / (1 + G.(a, b))`. -/
noncomputable def bounded_metric (A G : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : A ≠ (∅ : TarskiSet.{u}) ∧
      FUNCT_2.isFunctionOf G (ZFMISC_1.product A A) NUMBERS.REAL then
    Classical.choose (BINOP_1.sch_Lambda2 A A NUMBERS.REAL
      (fun a b => BINOP_1.apply2 G a b /ᶜ (FUNCT_3.one +ᶜ BINOP_1.apply2 G a b))
      (fun a b ha hb => XREAL_0.div_isReal
        (FUNCT_2.th5 h.2 REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha, hb⟩))
        (XREAL_0.add_isReal one_isReal
          (FUNCT_2.th5 h.2 REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha, hb⟩)))))
  else (∅ : TarskiSet.{u})

theorem bounded_metric_spec {A G : TarskiSet.{u}} (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hG : FUNCT_2.isFunctionOf G (ZFMISC_1.product A A) NUMBERS.REAL) :
    FUNCT_2.isFunctionOf (bounded_metric A G) (ZFMISC_1.product A A) NUMBERS.REAL ∧
    ∀ a b, a ∈ A → b ∈ A →
      BINOP_1.apply2 (bounded_metric A G) a b =
        BINOP_1.apply2 G a b /ᶜ (FUNCT_3.one +ᶜ BINOP_1.apply2 G a b) := by
  classical
  unfold bounded_metric
  rw [dite_eq_left ⟨hAne, hG⟩]
  exact Classical.choose_spec (BINOP_1.sch_Lambda2 A A NUMBERS.REAL
    (fun a b => BINOP_1.apply2 G a b /ᶜ (FUNCT_3.one +ᶜ BINOP_1.apply2 G a b))
    (fun a b ha hb => XREAL_0.div_isReal
      (FUNCT_2.th5 hG REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha, hb⟩))
      (XREAL_0.add_isReal one_isReal
        (FUNCT_2.th5 hG REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha, hb⟩)))))

/-- Mizar `METRIC_6:6`: if `G is_metric_of A`, then `bounded_metric(A, G) is_metric_of A`. -/
theorem th6 {A G : TarskiSet.{u}} (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hG : PCOMPS_1.isMetricOf G A) :
    PCOMPS_1.isMetricOf (bounded_metric A G) A := by
  have ⟨hBfn, hBpt⟩ := bounded_metric_spec hAne hG.1
  have ⟨href, hdisc, hsym, htri⟩ := (th3 hG.1).mp hG
  refine (th3 hBfn).mpr ⟨?_, ?_, ?_, ?_⟩
  · -- Reflexive
    intro a ha
    have ha' : a ∈ A := fromEl hAne ha
    rw [hBpt a a ha' ha', href a ha, add_zero_r one_isReal]
    rw [XCMPLX_0.def9, XCMPLX_0.mul_comm (rC zero_isReal) (rC (XREAL_0.inv_isReal one_isReal)),
      XCMPLX_0.mul_real (XREAL_0.inv_isReal one_isReal) zero_isReal]
    exact ARYTM_0.th12 (XREAL_0.inv_isReal one_isReal) zero_isReal rfl
  · -- Discerning
    intro a b ha hb h0
    have ha' : a ∈ A := fromEl hAne ha
    have hb' : b ∈ A := fromEl hAne hb
    rw [hBpt a b ha' hb'] at h0
    have hab_r : XREAL_0.isReal (BINOP_1.apply2 G a b) :=
      FUNCT_2.th5 hG.1 REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha', hb'⟩)
    have hab_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ BINOP_1.apply2 G a b := th2 hG ha' hb'
    have hden_pos : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ BINOP_1.apply2 G a b := by
      have hle : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FUNCT_3.one +ᶜ BINOP_1.apply2 G a b := by
        have := (XREAL_1.th6 zero_isReal hab_r one_isReal).mp hab_ge0
        rw [zero_add_r one_isReal, XCMPLX_0.add_comm (rC hab_r) (rC one_isReal)] at this
        exact this
      exact lt_of_lt_of_le_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal hab_r) zero_lt_one hle
    have hden_ne0 : FUNCT_3.one +ᶜ BINOP_1.apply2 G a b ≠ (∅ : TarskiSet.{u}) :=
      fun heq => hden_pos.2 heq.symm
    have hab0 : BINOP_1.apply2 G a b = (∅ : TarskiSet.{u}) :=
      Classical.byContradiction fun hne =>
        XCMPLX_1.th50 (rC hab_r) (rC (XREAL_0.add_isReal one_isReal hab_r)) hne hden_ne0 h0
    exact hdisc a b ha hb hab0
  · -- Symmetric
    intro a b ha hb
    have ha' : a ∈ A := fromEl hAne ha
    have hb' : b ∈ A := fromEl hAne hb
    rw [hBpt a b ha' hb', hBpt b a hb' ha', hsym a b ha hb]
  · -- Triangle
    intro a b c ha hb hc
    have ha' : a ∈ A := fromEl hAne ha
    have hb' : b ∈ A := fromEl hAne hb
    have hc' : c ∈ A := fromEl hAne hc
    rw [hBpt a c ha' hc', hBpt a b ha' hb', hBpt b c hb' hc']
    let x := BINOP_1.apply2 G a c
    let u := BINOP_1.apply2 G a b
    let v := BINOP_1.apply2 G b c
    change x /ᶜ (FUNCT_3.one +ᶜ x) ≤ᵉ u /ᶜ (FUNCT_3.one +ᶜ u) +ᶜ v /ᶜ (FUNCT_3.one +ᶜ v)
    have hx : XREAL_0.isReal x :=
      FUNCT_2.th5 hG.1 REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha', hc'⟩)
    have hu : XREAL_0.isReal u :=
      FUNCT_2.th5 hG.1 REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨ha', hb'⟩)
    have hv : XREAL_0.isReal v :=
      FUNCT_2.th5 hG.1 REAL_ne_empty ((ZFMISC_1.th87).mpr ⟨hb', hc'⟩)
    have hx0 : (∅ : TarskiSet.{u}) ≤ᵉ x := th2 hG ha' hc'
    have hu0 : (∅ : TarskiSet.{u}) ≤ᵉ u := th2 hG ha' hb'
    have hv0 : (∅ : TarskiSet.{u}) ≤ᵉ v := th2 hG hb' hc'
    have htri' : x ≤ᵉ u +ᶜ v := htri a b c ha hb hc
    have huv : XREAL_0.isReal (u +ᶜ v) := XREAL_0.add_isReal hu hv
    have huv0 : (∅ : TarskiSet.{u}) ≤ᵉ u +ᶜ v := by
      have := XREAL_1.th7 zero_isReal hu zero_isReal hv hu0 hv0
      rw [add_zero_r zero_isReal] at this
      exact this
    have h1x : XREAL_0.isReal (FUNCT_3.one +ᶜ x) := XREAL_0.add_isReal one_isReal hx
    have h1u : XREAL_0.isReal (FUNCT_3.one +ᶜ u) := XREAL_0.add_isReal one_isReal hu
    have h1v : XREAL_0.isReal (FUNCT_3.one +ᶜ v) := XREAL_0.add_isReal one_isReal hv
    have h1uv : XREAL_0.isReal (FUNCT_3.one +ᶜ (u +ᶜ v)) := XREAL_0.add_isReal one_isReal huv
    have pos1 : ∀ t, XREAL_0.isReal t → (∅ : TarskiSet.{u}) ≤ᵉ t →
        (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one +ᶜ t := by
      intro t ht ht0
      have hle : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ FUNCT_3.one +ᶜ t := by
        have := (XREAL_1.th6 zero_isReal ht one_isReal).mp ht0
        rw [zero_add_r one_isReal, XCMPLX_0.add_comm (rC ht) (rC one_isReal)] at this
        exact this
      exact lt_of_lt_of_le_r zero_isReal one_isReal (XREAL_0.add_isReal one_isReal ht) zero_lt_one hle
    have h1x_pos := pos1 x hx hx0
    have h1u_pos := pos1 u hu hu0
    have h1v_pos := pos1 v hv hv0
    have h1uv_pos := pos1 (u +ᶜ v) huv huv0
    have hstep1 : x /ᶜ (FUNCT_3.one +ᶜ x) ≤ᵉ (u +ᶜ v) /ᶜ (FUNCT_3.one +ᶜ (u +ᶜ v)) := by
      have hmul : x *ᶜ (FUNCT_3.one +ᶜ (u +ᶜ v)) ≤ᵉ (u +ᶜ v) *ᶜ (FUNCT_3.one +ᶜ x) := by
        rw [XCMPLX_1.th8 (rC hx) (rC one_isReal) (rC huv),
          XCMPLX_1.th8 (rC huv) (rC one_isReal) (rC hx),
          mul_one_r hx, mul_one_r huv,
          XCMPLX_0.mul_comm (rC huv) (rC hx)]
        exact (XREAL_1.th6 hx huv (XREAL_0.mul_isReal hx huv)).mp htri'
      exact XREAL_1.th102 hx h1x huv h1uv h1x_pos h1uv_pos hmul
    have hstep2 : (u +ᶜ v) /ᶜ (FUNCT_3.one +ᶜ (u +ᶜ v)) ≤ᵉ
        u /ᶜ (FUNCT_3.one +ᶜ u) +ᶜ v /ᶜ (FUNCT_3.one +ᶜ v) := by
      rw [← XCMPLX_1.th62 (rC hu) (rC hv) (rC h1uv)]
      have h1u_le : FUNCT_3.one +ᶜ u ≤ᵉ FUNCT_3.one +ᶜ (u +ᶜ v) := by
        rw [XCMPLX_1.th1 (rC one_isReal) (rC hu) (rC hv)]
        have := (XREAL_1.th6 zero_isReal hv h1u).mp hv0
        rw [zero_add_r h1u, XCMPLX_0.add_comm (rC hv) (rC h1u)] at this
        exact this
      have h1v_le : FUNCT_3.one +ᶜ v ≤ᵉ FUNCT_3.one +ᶜ (u +ᶜ v) := by
        rw [XCMPLX_0.add_comm (rC hu) (rC hv),
          XCMPLX_1.th1 (rC one_isReal) (rC hv) (rC hu)]
        have := (XREAL_1.th6 zero_isReal hu h1v).mp hu0
        rw [zero_add_r h1v, XCMPLX_0.add_comm (rC hu) (rC h1v)] at this
        exact this
      have hdu : u /ᶜ (FUNCT_3.one +ᶜ (u +ᶜ v)) ≤ᵉ u /ᶜ (FUNCT_3.one +ᶜ u) :=
        XREAL_1.th118 h1u h1uv hu h1u_pos hu0 h1u_le
      have hdv : v /ᶜ (FUNCT_3.one +ᶜ (u +ᶜ v)) ≤ᵉ v /ᶜ (FUNCT_3.one +ᶜ v) :=
        XREAL_1.th118 h1v h1uv hv h1v_pos hv0 h1v_le
      exact XREAL_1.th7 (XREAL_0.div_isReal hu h1uv) (XREAL_0.div_isReal hu h1u)
        (XREAL_0.div_isReal hv h1uv) (XREAL_0.div_isReal hv h1v) hdu hdv
    exact le_trans_r (XREAL_0.div_isReal hx h1x) (XREAL_0.div_isReal huv h1uv)
      (XREAL_0.add_isReal (XREAL_0.div_isReal hu h1u) (XREAL_0.div_isReal hv h1v)) hstep1 hstep2

-- ============================================================================
-- Sequences (Th7..Th10, Def2..Def5)
-- ============================================================================

/-- Mizar `METRIC_6:7`: for any `x ∈ X.carrier`, there is a sequence `S` of `X` with `rng S = {x}`. -/
theorem th7 {X : METRIC_1.MetrStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    ∃ S, FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier ∧ RELAT_1.rng S = TARSKI.singleton x := by
  have hXne : X.carrier ≠ (∅ : TarskiSet.{u}) :=
    fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx)
  refine ⟨FUNCOP_1.mapsTo NUMBERS.NAT x,
    FUNCOP_1.mapsTo_isFunctionOf_element (A := NUMBERS.NAT) (B := X.carrier) hXne (toEl hx),
    FUNCOP_1.th8 NAT_ne_empty⟩

/-- Mizar `METRIC_6:def 2`: `S is_convergent_in_metrspace_to x`. -/
def isConvergentInMetrSpaceTo (X : METRIC_1.MetrStruct.{u}) (S x : TarskiSet.{u}) : Prop :=
  ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
    ∃ m, ORDINAL1.isNatural m ∧ ∀ n, ORDINAL1.isNatural n → m ≤ᵉ n →
      METRIC_1.dist X (FUNCT_1.apply S n) x <ᵉ r

/-- Mizar `METRIC_6:def 3`: redefined characterization of bounded subsets in a symmetric triangle non-empty MetrStruct. -/
theorem def3 {X : METRIC_1.MetrStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hsym : METRIC_1.isSymmetric X) (htri : METRIC_1.isTriangle X)
    {V : TarskiSet.{u}} (hV : V ⊆ X.carrier) :
    TBSP_1.isBoundedSubset X V ↔
      ∃ r x, XREAL_0.isReal r ∧ x ∈ X.carrier ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
        V ⊆ METRIC_1.Ball X x r := by
  constructor
  · rintro ⟨r, hr, hr0, hbd⟩
    by_cases hVe : V = (∅ : TarskiSet.{u})
    · subst hVe
      rcases XBOOLE_0.th7 hXne with ⟨x, hx⟩
      exact ⟨FUNCT_3.one, x, one_isReal, hx, zero_lt_one, fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    · rcases XBOOLE_0.th7 hVe with ⟨x, hxV⟩
      have hxX : x ∈ X.carrier := hV x hxV
      refine ⟨r +ᶜ FUNCT_3.one, x, XREAL_0.add_isReal hr one_isReal, hxX, ?_, ?_⟩
      · have h := XREAL_1.th8 zero_isReal hr zero_isReal one_isReal hr0 zero_lt_one.1
        rw [add_zero_r zero_isReal] at h
        exact h
      · intro y hyV
        have hyX : y ∈ X.carrier := hV y hyV
        refine (METRIC_1.th11 (M := X) (toOneEl hxX) (toOneEl hyX)).mpr ⟨hXne, ?_⟩
        have hlt : r <ᵉ r +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal hr zero_lt_one
        exact lt_of_le_of_lt_r (dist_isReal hxX hyX) hr (XREAL_0.add_isReal hr one_isReal)
          (hbd x y hxV hyV) hlt
  · rintro ⟨r, x, hr, hx, hr0, hsub⟩
    refine ⟨r +ᶜ r, XREAL_0.add_isReal hr hr, ?_, fun y z hy hz => ?_⟩
    · have h := XREAL_1.th8 zero_isReal hr zero_isReal hr hr0 hr0.1
      rw [add_zero_r zero_isReal] at h
      exact h
    · have hyX : y ∈ X.carrier := hV y hy
      have hzX : z ∈ X.carrier := hV z hz
      have hxy : METRIC_1.dist X x y <ᵉ r :=
        ((METRIC_1.th11 (M := X) (toOneEl hx) (toOneEl hyX)).mp (hsub y hy)).2
      have hxz : METRIC_1.dist X x z <ᵉ r :=
        ((METRIC_1.th11 (M := X) (toOneEl hx) (toOneEl hzX)).mp (hsub z hz)).2
      have hyx : METRIC_1.dist X y x <ᵉ r := by
        have hs : METRIC_1.dist X y x = METRIC_1.dist X x y := hsym y x (toOneEl hyX) (toOneEl hx)
        rw [hs]; exact hxy
      have htri' : METRIC_1.dist X y z ≤ᵉ METRIC_1.dist X y x +ᶜ METRIC_1.dist X x z :=
        htri y x z (toOneEl hyX) (toOneEl hx) (toOneEl hzX)
      have hsum := XREAL_1.th7 (dist_isReal hyX hx) hr (dist_isReal hx hzX) hr hyx.1 hxz.1
      exact le_trans_r (dist_isReal hyX hzX)
        (XREAL_0.add_isReal (dist_isReal hyX hx) (dist_isReal hx hzX))
        (XREAL_0.add_isReal hr hr) htri' hsum

/-- Mizar `METRIC_6:def 4`: `S is bounded` (for a sequence `S` of `X`). -/
def isBoundedSeq (X : METRIC_1.MetrStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  ∃ r x, XREAL_0.isReal r ∧ x ∈ X.carrier ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
    RELAT_1.rng S ⊆ METRIC_1.Ball X x r

/-- Mizar `METRIC_6:def 5`: `V contains_almost_all_sequence S`. -/
def containsAlmostAll (V S : TarskiSet.{u}) : Prop :=
  ∃ m, ORDINAL1.isNatural m ∧ ∀ n, ORDINAL1.isNatural n → m ≤ᵉ n → FUNCT_1.apply S n ∈ V

/-- Mizar `METRIC_6:8`: `S is bounded ↔ ∃ r > 0, x ∈ X, ∀ n, S.n ∈ Ball(x, r)`. -/
theorem th8 {X : METRIC_1.MetrStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier) :
    isBoundedSeq X S ↔
      ∃ r x, XREAL_0.isReal r ∧ x ∈ X.carrier ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
        ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply S n ∈ METRIC_1.Ball X x r := by
  have hSfn := FUNCT_2.functionOf_isFunction hS
  have hSdom : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS hXne
  constructor
  · rintro ⟨r, x, hr, hx, hr0, hsub⟩
    refine ⟨r, x, hr, hx, hr0, fun n hn => hsub _ ?_⟩
    exact (FUNCT_1.def3 hSfn.2).mpr ⟨n, hSdom.symm ▸ hn, rfl⟩
  · rintro ⟨r, x, hr, hx, hr0, hall⟩
    refine ⟨r, x, hr, hx, hr0, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 hSfn.2).mp hy with ⟨n, hndom, rfl⟩
    have hn : n ∈ NUMBERS.NAT := hSdom ▸ hndom
    exact hall n hn

/-- Mizar `METRIC_6:9`: `S is_convergent_in_metrspace_to x → S is convergent`. -/
theorem th9 {X : METRIC_1.MetrStruct.{u}} {S x : TarskiSet.{u}} (hx : x ∈ X.carrier)
    (h : isConvergentInMetrSpaceTo X S x) :
    TBSP_1.isConvergent X S :=
  ⟨x, hx, h⟩

/-- Mizar `METRIC_6:10`: `S is convergent → ∃ x ∈ X.carrier, S is_convergent_in_metrspace_to x`. -/
theorem th10 {X : METRIC_1.MetrStruct.{u}} {S : TarskiSet.{u}}
    (h : TBSP_1.isConvergent X S) :
    ∃ x, x ∈ X.carrier ∧ isConvergentInMetrSpaceTo X S x :=
  h


-- ============================================================================
-- Distance Sequences and Limit Characterizations (Def6..Def7, Th11..Th29)
-- ============================================================================

private theorem nat_max_exists {n1 n2 : TarskiSet.{u}}
    (hn1 : ORDINAL1.isNatural n1) (hn2 : ORDINAL1.isNatural n2) :
    ∃ m, ORDINAL1.isNatural m ∧ n1 ≤ᵉ m ∧ n2 ≤ᵉ m := by
  have hr1 : XREAL_0.isReal n1 := NUMBERS.th19 n1 hn1
  have hr2 : XREAL_0.isReal n2 := NUMBERS.th19 n2 hn2
  rcases XXREAL_0.le_connected (rE hr1) (rE hr2) with h | h
  · exact ⟨n2, hn2, h, XXREAL_0.le_refl (rE hr2)⟩
  · exact ⟨n1, hn1, XXREAL_0.le_refl (rE hr1), h⟩

private theorem half_pos {r : TarskiSet.{u}} (hr : XREAL_0.isReal r)
    (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) :
    let h := r /ᶜ XCMPLX_1.two
    XREAL_0.isReal h ∧ (∅ : TarskiSet.{u}) <ᵉ h ∧ h +ᶜ h = r := by
  have h2n : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) := by
    rw [XCMPLX_1.two]; exact ORDINAL1.succ_isNatural one_isNatural
  have h2r : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := NUMBERS.th19 _ h2n
  have h2pos : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
    refine ⟨NAT_1.th2 h2n, fun h0 => ?_⟩
    have h12 : (FUNCT_3.one : TarskiSet.{u}) ∈ XCMPLX_1.two := ORDINAL1.th6 FUNCT_3.one
    rw [← h0] at h12
    exact (XBOOLE_0.empty_iff _).mp h12
  refine ⟨XREAL_0.div_isReal hr h2r, XREAL_1.th139 hr h2r hr0 h2pos, ?_⟩
  exact XCMPLX_1.th65 (rC hr)

theorem mk_real_seq (f : TarskiSet.{u} → TarskiSet.{u})
    (hf : ∀ n, ORDINAL1.isNatural n → XREAL_0.isReal (f n)) :
    ∃ s, SEQ_1.isRealSequence s ∧ ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply s n = f n := by
  rcases FUNCT_2.sch_FuncEx1 NUMBERS.NAT NUMBERS.REAL (fun n y => y = f n)
    (fun n hn => ⟨f n, hf n hn, rfl⟩) with ⟨s, hs, hpt⟩
  exact ⟨s, hs, fun n hn => hpt n hn⟩

private theorem nat_lt_imp_add_one_le {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (h : a <ᵉ b) :
    a +ᶜ FUNCT_3.one ≤ᵉ b := by
  have ha1 : ORDINAL1.isNatural (a +ᶜ FUNCT_3.one) := NAT_1.add_isNatural ha one_isNatural
  rcases XXREAL_0.le_connected (rE (NUMBERS.th19 _ ha1)) (rE (NUMBERS.th19 b hb)) with hle | hge
  · exact hle
  · by_cases heq : b = a +ᶜ FUNCT_3.one
    · rw [heq]; exact XXREAL_0.le_refl (rE (NUMBERS.th19 _ ha1))
    · have hlt : b <ᵉ a +ᶜ FUNCT_3.one := ⟨hge, heq⟩
      have hba : b ≤ᵉ a := (NAT_1.th13 hb ha).mp hlt
      exact absurd (XXREAL_0.th1 (rE (NUMBERS.th19 a ha)) (rE (NUMBERS.th19 b hb)) h.1 hba) h.2

private theorem sub_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a -ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.def8, XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero, add_zero_r ha]

/-- Mizar `METRIC_6:def 6`: `dist_to_point(S, x)`, the real sequence `n ↦ dist(S.n, x)`. -/
noncomputable def distToPoint (X : METRIC_1.MetrStruct.{u}) (S x : TarskiSet.{u}) :
    TarskiSet.{u} := by
  classical
  exact if h : X.carrier ≠ (∅ : TarskiSet.{u}) ∧
      FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier ∧ x ∈ X.carrier then
    Classical.choose (mk_real_seq
      (fun n => METRIC_1.dist X (FUNCT_1.apply S n) x)
      (fun n hn => dist_isReal (FUNCT_2.th5 h.2.1 h.1 hn) h.2.2))
  else (∅ : TarskiSet.{u})

theorem distToPoint_spec {X : METRIC_1.MetrStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier) (hx : x ∈ X.carrier) :
    SEQ_1.isRealSequence (distToPoint X S x) ∧
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (distToPoint X S x) n = METRIC_1.dist X (FUNCT_1.apply S n) x := by
  classical
  unfold distToPoint
  rw [dite_eq_left ⟨hXne, hS, hx⟩]
  exact Classical.choose_spec (mk_real_seq
    (fun n => METRIC_1.dist X (FUNCT_1.apply S n) x)
    (fun n hn => dist_isReal (FUNCT_2.th5 hS hXne hn) hx))

theorem distToPoint_unique {X : METRIC_1.MetrStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x f : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier) (hx : x ∈ X.carrier)
    (hf : SEQ_1.isRealSequence f)
    (hpt : ∀ n, ORDINAL1.isNatural n → FUNCT_1.apply f n = METRIC_1.dist X (FUNCT_1.apply S n) x) :
    f = distToPoint X S x := by
  have ⟨hD, hDpt⟩ := distToPoint_spec hXne hS hx
  have hffn := FUNCT_2.functionOf_isFunction hf
  have hDfn := FUNCT_2.functionOf_isFunction hD
  have hfdom : RELAT_1.dom f = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hf REAL_ne_empty
  have hDdom : RELAT_1.dom (distToPoint X S x) = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hD REAL_ne_empty
  exact FUNCT_1.th2 hffn hDfn (hfdom.trans hDdom.symm)
    (fun n hn => by have hn' : n ∈ NUMBERS.NAT := hfdom ▸ hn; exact (hpt n hn').trans (hDpt n hn').symm)

/-- Mizar `METRIC_6:def 7`: `sequence_of_dist(S, T)`, the real sequence `n ↦ dist(S.n, T.n)`. -/
noncomputable def sequenceOfDist (X : METRIC_1.MetrStruct.{u}) (S T : TarskiSet.{u}) :
    TarskiSet.{u} := by
  classical
  exact if h : X.carrier ≠ (∅ : TarskiSet.{u}) ∧
      FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier ∧
      FUNCT_2.isFunctionOf T NUMBERS.NAT X.carrier then
    Classical.choose (mk_real_seq
      (fun n => METRIC_1.dist X (FUNCT_1.apply S n) (FUNCT_1.apply T n))
      (fun n hn => dist_isReal (FUNCT_2.th5 h.2.1 h.1 hn) (FUNCT_2.th5 h.2.2 h.1 hn)))
  else (∅ : TarskiSet.{u})

theorem sequenceOfDist_spec {X : METRIC_1.MetrStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S T : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hT : FUNCT_2.isFunctionOf T NUMBERS.NAT X.carrier) :
    SEQ_1.isRealSequence (sequenceOfDist X S T) ∧
    ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply (sequenceOfDist X S T) n =
        METRIC_1.dist X (FUNCT_1.apply S n) (FUNCT_1.apply T n) := by
  classical
  unfold sequenceOfDist
  rw [dite_eq_left ⟨hXne, hS, hT⟩]
  exact Classical.choose_spec (mk_real_seq
    (fun n => METRIC_1.dist X (FUNCT_1.apply S n) (FUNCT_1.apply T n))
    (fun n hn => dist_isReal (FUNCT_2.th5 hS hXne hn) (FUNCT_2.th5 hT hXne hn)))

theorem sequenceOfDist_unique {X : METRIC_1.MetrStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S T f : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hT : FUNCT_2.isFunctionOf T NUMBERS.NAT X.carrier) (hf : SEQ_1.isRealSequence f)
    (hpt : ∀ n, ORDINAL1.isNatural n →
      FUNCT_1.apply f n = METRIC_1.dist X (FUNCT_1.apply S n) (FUNCT_1.apply T n)) :
    f = sequenceOfDist X S T := by
  have ⟨hD, hDpt⟩ := sequenceOfDist_spec hXne hS hT
  have hffn := FUNCT_2.functionOf_isFunction hf
  have hDfn := FUNCT_2.functionOf_isFunction hD
  have hfdom : RELAT_1.dom f = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hf REAL_ne_empty
  have hDdom : RELAT_1.dom (sequenceOfDist X S T) = NUMBERS.NAT :=
    FUNCT_2.functionOf_dom_eq hD REAL_ne_empty
  exact FUNCT_1.th2 hffn hDfn (hfdom.trans hDdom.symm)
    (fun n hn => by have hn' : n ∈ NUMBERS.NAT := hfdom ▸ hn; exact (hpt n hn').trans (hDpt n hn').symm)

/-- Mizar `METRIC_6:11`: `S is_convergent_in_metrspace_to x → lim S = x`. -/
theorem th11 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) (h : isConvergentInMetrSpaceTo X S x) :
    TBSP_1.lim X S = x := by
  have hc : TBSP_1.isConvergent X S := th9 hx h
  have ⟨hlim_mem, hlim_spec⟩ := TBSP_1.lim_spec hc
  exact TBSP_1.lim_unique hX hS hlim_mem hx hlim_spec h

/-- Mizar `METRIC_6:12`: `S is_convergent_in_metrspace_to x ↔ S is convergent ∧ lim S = x`. -/
theorem th12 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) :
    isConvergentInMetrSpaceTo X S x ↔ TBSP_1.isConvergent X S ∧ TBSP_1.lim X S = x := by
  constructor
  · intro h; exact ⟨th9 hx h, th11 hX hS hx h⟩
  · rintro ⟨hc, rfl⟩; exact (TBSP_1.lim_spec hc).2

/-- Mizar `METRIC_6:13`: `S is convergent → ∃ x, S is_convergent_in_metrspace_to x ∧ lim S = x`. -/
theorem th13 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hc : TBSP_1.isConvergent X S) :
    ∃ x, x ∈ X.carrier ∧ isConvergentInMetrSpaceTo X S x ∧ TBSP_1.lim X S = x := by
  rcases th10 hc with ⟨x, hx, hconv⟩
  exact ⟨x, hx, hconv, th11 hX hS hx hconv⟩

/-- Mizar `METRIC_6:14`: `S is_convergent_in_metrspace_to x ↔ dist_to_point(S, x) is convergent ∧ lim dist_to_point(S, x) = 0`. -/
theorem th14 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) :
    isConvergentInMetrSpaceTo X S x ↔
      COMSEQ_2.isConvergent (distToPoint X S x) ∧ SEQ_2.lim (distToPoint X S x) = (∅ : TarskiSet.{u}) := by
  have ⟨hDseq, hDpt⟩ := distToPoint_spec hXne hS hx
  have habs_eq : ∀ n, ORDINAL1.isNatural n →
      COMPLEX1.cabs (FUNCT_1.apply (distToPoint X S x) n -ᶜ (∅ : TarskiSet.{u})) =
        METRIC_1.dist X (FUNCT_1.apply S n) x := by
    intro n hn
    have hSn : FUNCT_1.apply S n ∈ X.carrier := FUNCT_2.th5 hS hXne hn
    have hd_r : XREAL_0.isReal (METRIC_1.dist X (FUNCT_1.apply S n) x) := dist_isReal hSn hx
    have hd_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ METRIC_1.dist X (FUNCT_1.apply S n) x :=
      METRIC_1.th5 hX.2.2.1 hX.2.2.2 hX.1 (toOneEl hSn) (toOneEl hx)
    rw [hDpt n hn, sub_zero_r hd_r, ABSVALUE.def1 hd_r, ite_eq_left hd_ge0]
  constructor
  · intro hconv
    have hspec : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
        ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
          COMPLEX1.cabs (FUNCT_1.apply (distToPoint X S x) m -ᶜ (∅ : TarskiSet.{u})) <ᵉ p := by
      intro p hp hp0
      rcases hconv p hp hp0 with ⟨n, hn, hbd⟩
      exact ⟨n, hn, fun m hm hnm => by rw [habs_eq m hm]; exact hbd m hm hnm⟩
    have hc : COMSEQ_2.isConvergent (distToPoint X S x) :=
      (SEQ_2.def6 hDseq).mpr ⟨∅, zero_isReal, hspec⟩
    exact ⟨hc, ((SEQ_2.def7 hDseq hc zero_isReal).mpr hspec).symm⟩
  · rintro ⟨hc, hlim⟩ r hr hr0
    have hspec := (SEQ_2.def7 hDseq hc zero_isReal).mp hlim.symm r hr hr0
    rcases hspec with ⟨m, hm, hbd⟩
    exact ⟨m, hm, fun n hn hmn => by rw [← habs_eq n hn]; exact hbd n hn hmn⟩

/-- Mizar `METRIC_6:15`: `S is_convergent_in_metrspace_to x → ∀ r > 0, Ball(x, r) contains_almost_all_sequence S`. -/
theorem th15 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) (h : isConvergentInMetrSpaceTo X S x) :
    ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      containsAlmostAll (METRIC_1.Ball X x r) S := by
  intro r hr hr0
  rcases h r hr hr0 with ⟨m, hm, hbd⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  have hSn : FUNCT_1.apply S n ∈ X.carrier := FUNCT_2.th5 hS hXne hn
  refine (METRIC_1.th11 (M := X) (toOneEl hx) (toOneEl hSn)).mpr ⟨hXne, ?_⟩
  have hsym : METRIC_1.dist X x (FUNCT_1.apply S n) = METRIC_1.dist X (FUNCT_1.apply S n) x :=
    hX.2.2.1 x (FUNCT_1.apply S n) (toOneEl hx) (toOneEl hSn)
  rw [hsym]
  exact hbd n hn hmn

/-- Mizar `METRIC_6:16`: if every ball `Ball(x, r)` contains almost all of `S`, then every open set `V ∋ x` does. -/
theorem th16 {X : METRIC_1.MetrStruct.{u}} {S x : TarskiSet.{u}}
    (h : ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
      containsAlmostAll (METRIC_1.Ball X x r) S) :
    ∀ V, V ⊆ X.carrier → x ∈ V → V ∈ PCOMPS_1.Family_open_set X →
      containsAlmostAll V S := by
  intro V hV hxV hVopen
  rcases (PCOMPS_1.mem_Family_open_set_iff hV).mp hVopen x hxV with ⟨r, hr, hr0, hsub⟩
  rcases h r hr hr0 with ⟨m, hm, hbd⟩
  exact ⟨m, hm, fun n hn hmn => hsub _ (hbd n hn hmn)⟩

/-- Mizar `METRIC_6:17`: if every open set `V ∋ x` contains almost all of `S`, then `S` converges to `x`. -/
theorem th17 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier)
    (h : ∀ V, V ⊆ X.carrier → x ∈ V → V ∈ PCOMPS_1.Family_open_set X →
      containsAlmostAll V S) :
    isConvergentInMetrSpaceTo X S x := by
  intro r hr hr0
  have hBall_open : METRIC_1.Ball X x r ∈ PCOMPS_1.Family_open_set X :=
    (PCOMPS_1.mem_Family_open_set_iff (METRIC_1.Ball_sub X x r)).mpr
      (fun y hy => PCOMPS_1.th27 hX.2.2.2 (toOneEl hx) hr hy)
  have hxBall : x ∈ METRIC_1.Ball X x r := by
    refine (METRIC_1.th11 (M := X) (toOneEl hx) (toOneEl hx)).mpr ⟨hXne, ?_⟩
    have href : METRIC_1.dist X x x = (∅ : TarskiSet.{u}) := hX.1 x (toOneEl hx)
    rw [href]; exact hr0
  rcases h (METRIC_1.Ball X x r) (METRIC_1.Ball_sub X x r) hxBall hBall_open with ⟨m, hm, hbd⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  have hSn : FUNCT_1.apply S n ∈ X.carrier := FUNCT_2.th5 hS hXne hn
  have hlt : METRIC_1.dist X x (FUNCT_1.apply S n) <ᵉ r :=
    ((METRIC_1.th11 (M := X) (toOneEl hx) (toOneEl hSn)).mp (hbd n hn hmn)).2
  have hsym : METRIC_1.dist X (FUNCT_1.apply S n) x = METRIC_1.dist X x (FUNCT_1.apply S n) :=
    hX.2.2.1 (FUNCT_1.apply S n) x (toOneEl hSn) (toOneEl hx)
  rw [hsym]; exact hlt

/-- Mizar `METRIC_6:18`: `S is_convergent_in_metrspace_to x ↔ ∀ r > 0, Ball(x, r) contains_almost_all_sequence S`. -/
theorem th18 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) :
    isConvergentInMetrSpaceTo X S x ↔
      ∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
        containsAlmostAll (METRIC_1.Ball X x r) S :=
  ⟨th15 hX hXne hS hx, fun h => th17 hX hXne hS hx (th16 h)⟩

/-- Mizar `METRIC_6:19`: `S is_convergent_in_metrspace_to x ↔ ∀ V open ∋ x, V contains_almost_all_sequence S`. -/
theorem th19 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) :
    isConvergentInMetrSpaceTo X S x ↔
      ∀ V, V ⊆ X.carrier → x ∈ V → V ∈ PCOMPS_1.Family_open_set X →
        containsAlmostAll V S :=
  ⟨fun h => th16 (th15 hX hXne hS hx h), th17 hX hXne hS hx⟩

/-- Mizar `METRIC_6:20`: `(∀ r > 0, Ball(x, r) contains almost all S) ↔ (∀ V open ∋ x, V contains almost all S)`. -/
theorem th20 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S x : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) :
    (∀ r, XREAL_0.isReal r → (∅ : TarskiSet.{u}) <ᵉ r →
        containsAlmostAll (METRIC_1.Ball X x r) S) ↔
      (∀ V, V ⊆ X.carrier → x ∈ V → V ∈ PCOMPS_1.Family_open_set X →
        containsAlmostAll V S) :=
  ⟨th16, fun h => th15 hX hXne hS hx (th17 hX hXne hS hx h)⟩

/-- Mizar `METRIC_6:21`: if `S` and `T` are convergent, then `dist(lim S, lim T) = lim sequence_of_dist(S, T)`. -/
theorem th21 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S T : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hT : FUNCT_2.isFunctionOf T NUMBERS.NAT X.carrier)
    (hcS : TBSP_1.isConvergent X S) (hcT : TBSP_1.isConvergent X T) :
    METRIC_1.dist X (TBSP_1.lim X S) (TBSP_1.lim X T) =
      SEQ_2.lim (sequenceOfDist X S T) := by
  have ⟨hDseq, hDpt⟩ := sequenceOfDist_spec hXne hS hT
  have ⟨hx, hSx⟩ := TBSP_1.lim_spec hcS
  have ⟨hy, hTy⟩ := TBSP_1.lim_spec hcT
  let x := TBSP_1.lim X S
  let y := TBSP_1.lim X T
  have hdxy_r : XREAL_0.isReal (METRIC_1.dist X x y) := dist_isReal hx hy
  have hspec : ∀ p, XREAL_0.isReal p → (∅ : TarskiSet.{u}) <ᵉ p →
      ∃ n, n ∈ NUMBERS.NAT ∧ ∀ m, m ∈ NUMBERS.NAT → n ≤ᵉ m →
        COMPLEX1.cabs (FUNCT_1.apply (sequenceOfDist X S T) m -ᶜ METRIC_1.dist X x y) <ᵉ p := by
    intro p hp hp0
    have ⟨hp2_r, hp2_pos, hp2_sum⟩ := half_pos hp hp0
    rcases hSx _ hp2_r hp2_pos with ⟨n1, hn1, h1⟩
    rcases hTy _ hp2_r hp2_pos with ⟨n2, hn2, h2⟩
    rcases nat_max_exists hn1 hn2 with ⟨n, hn, hn1n, hn2n⟩
    refine ⟨n, hn, fun m hm hnm => ?_⟩
    have hSm : FUNCT_1.apply S m ∈ X.carrier := FUNCT_2.th5 hS hXne hm
    have hTm : FUNCT_1.apply T m ∈ X.carrier := FUNCT_2.th5 hT hXne hm
    have hlt1 := h1 m hm (XXREAL_0.th2 (rE (NUMBERS.th19 n1 hn1)) (rE (NUMBERS.th19 n hn)) (rE (NUMBERS.th19 m hm)) hn1n hnm)
    have hlt2 := h2 m hm (XXREAL_0.th2 (rE (NUMBERS.th19 n2 hn2)) (rE (NUMBERS.th19 n hn)) (rE (NUMBERS.th19 m hm)) hn2n hnm)
    rw [hDpt m hm]
    -- |d(Sm, Tm) - d(x, y)| = |(d(Sm, Tm) - d(x, Tm)) + (d(x, Tm) - d(x, y))|
    -- ≤ |d(Sm, Tm) - d(x, Tm)| + |d(x, Tm) - d(x, y)| ≤ d(Sm, x) + d(Tm, y) < p/2 + p/2 = p
    have hdST := dist_isReal hSm hTm
    have hdxT := dist_isReal hx hTm
    have hdSx := dist_isReal hSm hx
    have hdTy := dist_isReal hTm hy
    have hsplit : METRIC_1.dist X (FUNCT_1.apply S m) (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x y =
        (METRIC_1.dist X (FUNCT_1.apply S m) (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x (FUNCT_1.apply T m)) +ᶜ
        (METRIC_1.dist X x (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x y) := by
      rw [XCMPLX_0.def8, XCMPLX_0.def8, XCMPLX_0.def8,
        ← XCMPLX_1.th1 (rC hdST) (rC (XREAL_0.neg_isReal hdxT)) (rC (XREAL_0.add_isReal hdxT (XREAL_0.neg_isReal hdxy_r))),
        XCMPLX_1.th1 (rC (XREAL_0.neg_isReal hdxT)) (rC hdxT) (rC (XREAL_0.neg_isReal hdxy_r)),
        XCMPLX_0.add_comm (rC (XREAL_0.neg_isReal hdxT)) (rC hdxT),
        XCMPLX_0.def6 (rC hdxT), zero_add_r (XREAL_0.neg_isReal hdxy_r)]
    have htri_abs : COMPLEX1.cabs (METRIC_1.dist X (FUNCT_1.apply S m) (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x y) ≤ᵉ
        COMPLEX1.cabs (METRIC_1.dist X (FUNCT_1.apply S m) (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x (FUNCT_1.apply T m)) +ᶜ
        COMPLEX1.cabs (METRIC_1.dist X x (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x y) := by
      rw [hsplit]
      exact COMPLEX1.th56 (rC (XREAL_0.sub_isReal hdST hdxT)) (rC (XREAL_0.sub_isReal hdxT hdxy_r))
    have hbd1 : COMPLEX1.cabs (METRIC_1.dist X (FUNCT_1.apply S m) (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x (FUNCT_1.apply T m)) ≤ᵉ
        METRIC_1.dist X (FUNCT_1.apply S m) x := th1 hX hSm hx hTm
    have hbd2 : COMPLEX1.cabs (METRIC_1.dist X x (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x y) ≤ᵉ
        METRIC_1.dist X (FUNCT_1.apply T m) y := by
      have hsym1 : METRIC_1.dist X x (FUNCT_1.apply T m) = METRIC_1.dist X (FUNCT_1.apply T m) x :=
        hX.2.2.1 x (FUNCT_1.apply T m) (toOneEl hx) (toOneEl hTm)
      have hsym2 : METRIC_1.dist X x y = METRIC_1.dist X y x :=
        hX.2.2.1 x y (toOneEl hx) (toOneEl hy)
      rw [hsym1, hsym2]
      exact th1 hX hTm hy hx
    have hle_sum : COMPLEX1.cabs (METRIC_1.dist X (FUNCT_1.apply S m) (FUNCT_1.apply T m) -ᶜ METRIC_1.dist X x y) ≤ᵉ
        METRIC_1.dist X (FUNCT_1.apply S m) x +ᶜ METRIC_1.dist X (FUNCT_1.apply T m) y :=
      le_trans_r (COMPLEX1.cabs_isReal _)
        (XREAL_0.add_isReal (COMPLEX1.cabs_isReal _) (COMPLEX1.cabs_isReal _))
        (XREAL_0.add_isReal hdSx hdTy) htri_abs
        (XREAL_1.th7 (COMPLEX1.cabs_isReal _) hdSx (COMPLEX1.cabs_isReal _) hdTy hbd1 hbd2)
    have hlt_sum : METRIC_1.dist X (FUNCT_1.apply S m) x +ᶜ METRIC_1.dist X (FUNCT_1.apply T m) y <ᵉ p := by
      rw [← hp2_sum]
      exact XREAL_1.th8 hdSx hp2_r hdTy hp2_r hlt1 hlt2.1
    exact lt_of_le_of_lt_r (COMPLEX1.cabs_isReal _) (XREAL_0.add_isReal hdSx hdTy) hp hle_sum hlt_sum
  have hconv : COMSEQ_2.isConvergent (sequenceOfDist X S T) :=
    (SEQ_2.def6 hDseq).mpr ⟨METRIC_1.dist X x y, hdxy_r, hspec⟩
  exact (SEQ_2.def7 hDseq hconv hdxy_r).mpr hspec

/-- Mizar `METRIC_6:22`: uniqueness of limit `S is_convergent_in_metrspace_to x ∧ S is_convergent_in_metrspace_to y → x = y`. -/
theorem th22 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    {S x y : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (h1 : isConvergentInMetrSpaceTo X S x) (h2 : isConvergentInMetrSpaceTo X S y) :
    x = y :=
  TBSP_1.lim_unique hX hS hx hy h1 h2

/-- Mizar `METRIC_6:23`: every constant sequence is convergent. -/
theorem th23 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hconst : FUNCT_1.isConstant S) :
    TBSP_1.isConvergent X S := by
  have hSdom : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS hXne
  have hx : FUNCT_1.apply S (∅ : TarskiSet.{u}) ∈ X.carrier :=
    FUNCT_2.th5 hS hXne ORDINAL1.empty_isNatural
  refine ⟨FUNCT_1.apply S (∅ : TarskiSet.{u}), hx, fun r _ hr0 => ⟨∅, ORDINAL1.empty_isNatural, fun n hn _ => ?_⟩⟩
  have heq : FUNCT_1.apply S n = FUNCT_1.apply S (∅ : TarskiSet.{u}) :=
    hconst n ∅ (hSdom.symm ▸ hn) (hSdom.symm ▸ ORDINAL1.empty_isNatural)
  rw [heq]
  have href : METRIC_1.dist X (FUNCT_1.apply S ∅) (FUNCT_1.apply S ∅) = (∅ : TarskiSet.{u}) :=
    hX.1 _ (toOneEl hx)
  rw [href]; exact hr0

/-- Helper: for an increasing sequence `N : NAT → NAT`, `n ≤ N.n` for all `n ∈ NAT`. -/
private theorem increasing_nat_ge_id {N : TarskiSet.{u}}
    (hN : NAT_1.isSequence ORDINAL1.omega N) (hinc : VALUED_0.isIncreasing N) :
    ∀ n, ORDINAL1.isNatural n → n ≤ᵉ FUNCT_1.apply N n := by
  have hNdom : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hN NAT_ne_empty
  have hNfn := FUNCT_2.functionOf_isFunction hN
  refine fun n hn => NAT_1.sch_Ind (fun k => k ≤ᵉ FUNCT_1.apply N k) ?_ ?_ n hn
  · exact NAT_1.th2 (FUNCT_2.th5 hN NAT_ne_empty ORDINAL1.empty_isNatural)
  · intro k hk ih
    have hk1 : ORDINAL1.isNatural (k +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hk one_isNatural
    have hNk : ORDINAL1.isNatural (FUNCT_1.apply N k) := FUNCT_2.th5 hN NAT_ne_empty hk
    have hNk1 : ORDINAL1.isNatural (FUNCT_1.apply N (k +ᶜ FUNCT_3.one)) := FUNCT_2.th5 hN NAT_ne_empty hk1
    have hlt_k : k <ᵉ k +ᶜ FUNCT_3.one := XREAL_1.th29 one_isReal (NUMBERS.th19 k hk) zero_lt_one
    have hlt_N : FUNCT_1.apply N k <ᵉ FUNCT_1.apply N (k +ᶜ FUNCT_3.one) :=
      hinc k (k +ᶜ FUNCT_3.one) (rE (NUMBERS.th19 k hk)) (rE (NUMBERS.th19 _ hk1))
        (hNdom.symm ▸ hk) (hNdom.symm ▸ hk1) hlt_k
    have hle1 : k +ᶜ FUNCT_3.one ≤ᵉ FUNCT_1.apply N k +ᶜ FUNCT_3.one :=
      (XREAL_1.th6 (NUMBERS.th19 k hk) (NUMBERS.th19 _ hNk) one_isReal).mp ih
    have hle2 : FUNCT_1.apply N k +ᶜ FUNCT_3.one ≤ᵉ FUNCT_1.apply N (k +ᶜ FUNCT_3.one) :=
      nat_lt_imp_add_one_le hNk hNk1 hlt_N
    exact le_trans_r (NUMBERS.th19 _ hk1) (XREAL_0.add_isReal (NUMBERS.th19 _ hNk) one_isReal)
      (NUMBERS.th19 _ hNk1) hle1 hle2

/-- Mizar `METRIC_6:24`: any subsequence of a sequence converging to `x` also converges to `x`. -/
theorem th24 {X : METRIC_1.MetrStruct.{u}} {S S1 x : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hconv : isConvergentInMetrSpaceTo X S x) (hsub : VALUED_0.isSubsequence S S1) :
    isConvergentInMetrSpaceTo X S1 x := by
  rcases hsub.2 with ⟨N, hN, hinc, rfl⟩
  have hSfn := FUNCT_2.functionOf_isFunction hS
  have hNfn := FUNCT_2.functionOf_isFunction hN
  have hNdom : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hN NAT_ne_empty
  intro r hr hr0
  rcases hconv r hr hr0 with ⟨m, hm, hbd⟩
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  rw [FUNCT_1.th13 hNfn.2 hSfn.2 (hNdom.symm ▸ hn)]
  have hNn : ORDINAL1.isNatural (FUNCT_1.apply N n) := FUNCT_2.th5 hN NAT_ne_empty hn
  have hle : m ≤ᵉ FUNCT_1.apply N n :=
    le_trans_r (NUMBERS.th19 m hm) (NUMBERS.th19 n hn) (NUMBERS.th19 _ hNn)
      hmn (increasing_nat_ge_id hN hinc n hn)
  exact hbd (FUNCT_1.apply N n) hNn hle

/-- Mizar `METRIC_6:25`: any subsequence of a Cauchy sequence is Cauchy. -/
theorem th25 {X : METRIC_1.MetrStruct.{u}} {S S1 : TarskiSet.{u}}
    (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hC : TBSP_1.isCauchy X S) (hsub : VALUED_0.isSubsequence S S1) :
    TBSP_1.isCauchy X S1 := by
  rcases hsub.2 with ⟨N, hN, hinc, rfl⟩
  have hSfn := FUNCT_2.functionOf_isFunction hS
  have hNfn := FUNCT_2.functionOf_isFunction hN
  have hNdom : RELAT_1.dom N = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hN NAT_ne_empty
  intro r hr hr0
  rcases hC r hr hr0 with ⟨p, hp, hbd⟩
  refine ⟨p, hp, fun n m hn hm hpn hpm => ?_⟩
  rw [FUNCT_1.th13 hNfn.2 hSfn.2 (hNdom.symm ▸ hn),
    FUNCT_1.th13 hNfn.2 hSfn.2 (hNdom.symm ▸ hm)]
  have hNn : ORDINAL1.isNatural (FUNCT_1.apply N n) := FUNCT_2.th5 hN NAT_ne_empty hn
  have hNm : ORDINAL1.isNatural (FUNCT_1.apply N m) := FUNCT_2.th5 hN NAT_ne_empty hm
  have hle1 : p ≤ᵉ FUNCT_1.apply N n :=
    le_trans_r (NUMBERS.th19 p hp) (NUMBERS.th19 n hn) (NUMBERS.th19 _ hNn)
      hpn (increasing_nat_ge_id hN hinc n hn)
  have hle2 : p ≤ᵉ FUNCT_1.apply N m :=
    le_trans_r (NUMBERS.th19 p hp) (NUMBERS.th19 m hm) (NUMBERS.th19 _ hNm)
      hpm (increasing_nat_ge_id hN hinc m hm)
  exact hbd (FUNCT_1.apply N n) (FUNCT_1.apply N m) hNn hNm hle1 hle2

/-- Mizar `METRIC_6:26`: every constant sequence is Cauchy. -/
theorem th26 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hconst : FUNCT_1.isConstant S) :
    TBSP_1.isCauchy X S :=
  TBSP_1.th5 hX.2.2.1 hX.2.2.2 hS (th23 hX hXne hS hconst)

/-- Mizar `METRIC_6:28`: every Cauchy sequence is bounded. -/
theorem th28 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hC : TBSP_1.isCauchy X S) :
    isBoundedSeq X S := by
  rcases hC FUNCT_3.one one_isReal zero_lt_one with ⟨p, hp, hbd⟩
  have hSp : FUNCT_1.apply S p ∈ X.carrier := FUNCT_2.th5 hS hXne hp
  -- Show by induction on k that ∃ r > 0, ∀ n ≤ k, dist(S.p, S.n) < r
  have hfin : ∀ k, ORDINAL1.isNatural k →
      ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
        ∀ n, ORDINAL1.isNatural n → n ≤ᵉ k →
          METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S n) <ᵉ r := by
    intro k hk
    refine NAT_1.sch_Ind
      (fun m => ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
        ∀ n, ORDINAL1.isNatural n → n ≤ᵉ m →
          METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S n) <ᵉ r) ?_ ?_ k hk
    · have hS0 : FUNCT_1.apply S (∅ : TarskiSet.{u}) ∈ X.carrier :=
        FUNCT_2.th5 hS hXne ORDINAL1.empty_isNatural
      have hd0 : XREAL_0.isReal (METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S ∅)) :=
        dist_isReal hSp hS0
      have hd0_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S ∅) :=
        METRIC_1.th5 hX.2.2.1 hX.2.2.2 hX.1 (toOneEl hSp) (toOneEl hS0)
      refine ⟨METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S ∅) +ᶜ FUNCT_3.one,
        XREAL_0.add_isReal hd0 one_isReal, ?_, fun n hn hn0 => ?_⟩
      · have := XREAL_1.th8 zero_isReal one_isReal zero_isReal hd0 zero_lt_one hd0_ge0
        rw [add_zero_r zero_isReal, XCMPLX_0.add_comm (rC one_isReal) (rC hd0)] at this
        exact this
      · have hneq : n = (∅ : TarskiSet.{u}) :=
          XXREAL_0.th1 (rE (NUMBERS.th19 n hn)) (rE zero_isReal) hn0 (NAT_1.th2 hn)
        subst hneq
        exact XREAL_1.th29 one_isReal hd0 zero_lt_one
    · rintro m hm ⟨r, hr, hr0, hmbd⟩
      have hm1 : ORDINAL1.isNatural (m +ᶜ FUNCT_3.one) := NAT_1.add_isNatural hm one_isNatural
      have hSm1 : FUNCT_1.apply S (m +ᶜ FUNCT_3.one) ∈ X.carrier := FUNCT_2.th5 hS hXne hm1
      have hdm1 := dist_isReal hSp hSm1
      have hdm1_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S (m +ᶜ FUNCT_3.one)) :=
        METRIC_1.th5 hX.2.2.1 hX.2.2.2 hX.1 (toOneEl hSp) (toOneEl hSm1)
      let r' := r +ᶜ METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S (m +ᶜ FUNCT_3.one)) +ᶜ FUNCT_3.one
      have hr'_r : XREAL_0.isReal r' := XREAL_0.add_isReal (XREAL_0.add_isReal hr hdm1) one_isReal
      have hr_le : r ≤ᵉ r +ᶜ METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S (m +ᶜ FUNCT_3.one)) := by
        have := (XREAL_1.th6 zero_isReal hdm1 hr).mp hdm1_ge0
        rw [zero_add_r hr, XCMPLX_0.add_comm (rC hdm1) (rC hr)] at this
        exact this
      have hr_lt_r' : r <ᵉ r' :=
        lt_of_le_of_lt_r hr (XREAL_0.add_isReal hr hdm1) hr'_r hr_le
          (XREAL_1.th29 one_isReal (XREAL_0.add_isReal hr hdm1) zero_lt_one)
      refine ⟨r', hr'_r, lt_of_lt_of_le_r zero_isReal hr hr'_r hr0 hr_lt_r'.1, fun n hn hnm1 => ?_⟩
      rcases XXREAL_0.le_connected (rE (NUMBERS.th19 n hn)) (rE (NUMBERS.th19 m hm)) with hle | hge
      · exact lt_of_lt_of_le_r (dist_isReal hSp (FUNCT_2.th5 hS hXne hn)) hr hr'_r
          (hmbd n hn hle) hr_lt_r'.1
      · by_cases hnm : n = m
        · subst hnm
          exact lt_of_lt_of_le_r (dist_isReal hSp (FUNCT_2.th5 hS hXne hn)) hr hr'_r
            (hmbd n hn (XXREAL_0.le_refl (rE (NUMBERS.th19 n hn)))) hr_lt_r'.1
        · have hmltn : m <ᵉ n := ⟨hge, fun h => hnm h.symm⟩
          have hm1len : m +ᶜ FUNCT_3.one ≤ᵉ n := nat_lt_imp_add_one_le hm hn hmltn
          have hneq : n = m +ᶜ FUNCT_3.one :=
            XXREAL_0.th1 (rE (NUMBERS.th19 n hn)) (rE (NUMBERS.th19 _ hm1)) hnm1 hm1len
          subst hneq
          have hd_le : METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S (m +ᶜ FUNCT_3.one)) ≤ᵉ
              r +ᶜ METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S (m +ᶜ FUNCT_3.one)) := by
            have := (XREAL_1.th6 zero_isReal hr hdm1).mp hr0.1
            rw [zero_add_r hdm1] at this
            exact this
          exact lt_of_le_of_lt_r hdm1 (XREAL_0.add_isReal hr hdm1) hr'_r hd_le
            (XREAL_1.th29 one_isReal (XREAL_0.add_isReal hr hdm1) zero_lt_one)
  rcases hfin p hp with ⟨r0, hr0_r, hr0_pos, hr0_bd⟩
  let R := r0 +ᶜ FUNCT_3.one
  have hR_r : XREAL_0.isReal R := XREAL_0.add_isReal hr0_r one_isReal
  have hR_pos : (∅ : TarskiSet.{u}) <ᵉ R :=
    lt_of_lt_of_le_r zero_isReal hr0_r hR_r hr0_pos (XREAL_1.th29 one_isReal hr0_r zero_lt_one).1
  refine (th8 hXne hS).mpr ⟨R, FUNCT_1.apply S p, hR_r, hSp, hR_pos, fun n hn => ?_⟩
  have hSn : FUNCT_1.apply S n ∈ X.carrier := FUNCT_2.th5 hS hXne hn
  refine (METRIC_1.th11 (M := X) (toOneEl hSp) (toOneEl hSn)).mpr ⟨hXne, ?_⟩
  rcases XXREAL_0.le_connected (rE (NUMBERS.th19 n hn)) (rE (NUMBERS.th19 p hp)) with hnp | hpn
  · exact lt_of_lt_of_le_r (dist_isReal hSp hSn) hr0_r hR_r
      (hr0_bd n hn hnp) (XREAL_1.th29 one_isReal hr0_r zero_lt_one).1
  · have hlt1 : METRIC_1.dist X (FUNCT_1.apply S p) (FUNCT_1.apply S n) <ᵉ FUNCT_3.one :=
      hbd p n hp hn (XXREAL_0.le_refl (rE (NUMBERS.th19 p hp))) hpn
    have h1_le_R : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ R := by
      have := (XREAL_1.th6 zero_isReal hr0_r one_isReal).mp hr0_pos.1
      rw [zero_add_r one_isReal] at this
      exact this
    exact lt_of_lt_of_le_r (dist_isReal hSp hSn) one_isReal hR_r hlt1 h1_le_R

/-- Mizar `METRIC_6:27`: every convergent sequence is bounded. -/
theorem th27 {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hc : TBSP_1.isConvergent X S) :
    isBoundedSeq X S :=
  th28 hX hXne hS (TBSP_1.th5 hX.2.2.1 hX.2.2.2 hS hc)

-- ============================================================================
-- Cluster Registrations and Th29
-- ============================================================================

/-- Mizar `METRIC_6` cluster registration: `constant → convergent` for sequences in a metric space. -/
theorem constant_isConvergent {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hconst : FUNCT_1.isConstant S) :
    TBSP_1.isConvergent X S :=
  th23 hX hXne hS hconst

/-- Mizar `METRIC_6` cluster registration: `Cauchy → bounded` for sequences in a metric space. -/
theorem cauchy_isBounded {X : METRIC_1.MetrStruct.{u}} (hX : METRIC_1.isMetrSpace X)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {S : TarskiSet.{u}} (hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier)
    (hC : TBSP_1.isCauchy X S) :
    isBoundedSeq X S :=
  th28 hX hXne hS hC

/-- Mizar `METRIC_6` existence cluster registration: every nonempty metric space has a constant, convergent, Cauchy, bounded sequence. -/
theorem exists_constant_convergent_cauchy_bounded_seq {X : METRIC_1.MetrStruct.{u}}
    (hX : METRIC_1.isMetrSpace X) (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ S, FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier ∧
      FUNCT_1.isConstant S ∧ TBSP_1.isConvergent X S ∧
      TBSP_1.isCauchy X S ∧ isBoundedSeq X S := by
  rcases XBOOLE_0.th7 hXne with ⟨x, hx⟩
  let S := FUNCOP_1.mapsTo NUMBERS.NAT x
  have hS : FUNCT_2.isFunctionOf S NUMBERS.NAT X.carrier :=
    FUNCOP_1.mapsTo_isFunctionOf_element (A := NUMBERS.NAT) (B := X.carrier) hXne (toEl hx)
  have hconst : FUNCT_1.isConstant S := by
    intro a b ha hb
    have hSdom : RELAT_1.dom S = NUMBERS.NAT := FUNCT_2.functionOf_dom_eq hS hXne
    rw [FUNCOP_1.th7 (hSdom ▸ ha), FUNCOP_1.th7 (hSdom ▸ hb)]
  have hconv := th23 hX hXne hS hconst
  have hC := th26 hX hXne hS hconst
  exact ⟨S, hS, hconst, hconv, hC, th28 hX hXne hS hC⟩

/-- Mizar `METRIC_6:29`: for any bounded subset `V` and any point `x` in a symmetric triangle reflexive MetrStruct, `∃ r > 0, V ⊆ Ball(x, r)`. -/
theorem th29 {X : METRIC_1.MetrStruct.{u}} (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (href : METRIC_1.isReflexive X) (hsym : METRIC_1.isSymmetric X) (htri : METRIC_1.isTriangle X)
    {V x : TarskiSet.{u}} (hV : V ⊆ X.carrier) (hx : x ∈ X.carrier)
    (hbd : TBSP_1.isBoundedSubset X V) :
    ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧ V ⊆ METRIC_1.Ball X x r := by
  rcases (def3 hXne hsym htri hV).mp hbd with ⟨r0, y, hr0, hy, hr0_pos, hsub⟩
  have hdxy := dist_isReal hx hy
  have hdxy_ge0 : (∅ : TarskiSet.{u}) ≤ᵉ METRIC_1.dist X x y :=
    METRIC_1.th5 hsym htri href (toOneEl hx) (toOneEl hy)
  refine ⟨r0 +ᶜ METRIC_1.dist X x y, XREAL_0.add_isReal hr0 hdxy, ?_, fun z hz => ?_⟩
  · have := XREAL_1.th8 zero_isReal hr0 zero_isReal hdxy hr0_pos hdxy_ge0
    rw [add_zero_r zero_isReal] at this
    exact this
  · have hzX : z ∈ X.carrier := hV z hz
    have hyz : METRIC_1.dist X y z <ᵉ r0 :=
      ((METRIC_1.th11 (M := X) (toOneEl hy) (toOneEl hzX)).mp (hsub z hz)).2
    have htri' : METRIC_1.dist X x z ≤ᵉ METRIC_1.dist X x y +ᶜ METRIC_1.dist X y z :=
      htri x y z (toOneEl hx) (toOneEl hy) (toOneEl hzX)
    have hlt : METRIC_1.dist X x y +ᶜ METRIC_1.dist X y z <ᵉ r0 +ᶜ METRIC_1.dist X x y := by
      rw [XCMPLX_0.add_comm (rC hdxy) (rC (dist_isReal hy hzX))]
      exact XREAL_1.th8 (dist_isReal hy hzX) hr0 hdxy hdxy hyz (XXREAL_0.le_refl (rE hdxy))
    refine (METRIC_1.th11 (M := X) (toOneEl hx) (toOneEl hzX)).mpr ⟨hXne, ?_⟩
    exact lt_of_le_of_lt_r (dist_isReal hx hzX) (XREAL_0.add_isReal hdxy (dist_isReal hy hzX))
      (XREAL_0.add_isReal hr0 hdxy) htri' hlt

end METRIC_6
