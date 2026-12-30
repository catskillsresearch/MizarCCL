module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_5
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.ARYTM_0
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.STRUCT_0

/-!
# METRIC_1 — Metric Spaces

Faithful translation of Mizar MML `METRIC_1` (Stanisława Kanas, Adam Lecko, Mariusz Startek,
May 3, 1990). Defines `MetrStruct`, `dist`, `Empty2ToZero`, metric axioms
(`Reflexive`, `discerning`, `symmetric`, `triangle`, `Discerning`, `ultra`),
`MetrSpace`, `DiscreteSpace`, `RealSpace`, `Ball`, `cl_Ball`, `Sphere`,
`PseudoMetricSpace`, `SemiMetricSpace`, `NonSymmetricMetricSpace`, `UltraMetricSpace`,
`Set_to_zero`, `ZeroSpace`, `isBetween`, `open_dist_Segment`, `close_dist_Segment`,
and all 34 theorems (`th1`–`th34`).
-/

@[expose] public section

namespace METRIC_1

open XBOOLE_0 XXREAL_0 XCMPLX_0

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp zero_isReal

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
    apply TARSKI.extensionality; intro x
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => Or.inr ((TARSKI.def1 _ _).mp h),
      fun h => h.elim (fun h0 => absurd h0 ((XBOOLE_0.empty_iff _).mp))
        (fun h0 => (TARSKI.def1 _ _).mpr h0)⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNat

private theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp one_isReal

private theorem REAL_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ zero_mem_REAL)

private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XXREAL_0.isExtReal x :=
  XREAL_0.real_isExtReal hx

private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    XCMPLX_0.isComplex x :=
  XREAL_0.real_isComplex hx

private theorem add_zero_real {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    x +ᶜ (∅ : TarskiSet.{u}) = x := by
  rw [XCMPLX_0.add_real hx zero_isReal]
  exact ARYTM_0.th11 hx zero_isReal rfl

private theorem zero_add_real {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    (∅ : TarskiSet.{u}) +ᶜ x = x :=
  (XCMPLX_0.add_comm (real_isComplex zero_isReal) (real_isComplex hx)).trans (add_zero_real hx)

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) := by
  have hne : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
    intro h
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hm
    exact (XBOOLE_0.empty_iff _).mp hm
  exact ⟨NAT_1.th2 one_isNat, hne⟩

private theorem zero_le_one : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  zero_lt_one.1

private theorem one_le_one_plus_one :
    (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) := by
  have h := XREAL_1.th7 one_isReal one_isReal zero_isReal one_isReal
    (XXREAL_0.le_refl (real_isExtReal one_isReal)) zero_le_one
  rwa [add_zero_real one_isReal] at h

private theorem le_refl_real {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : x ≤ᵉ x :=
  XXREAL_0.le_refl (real_isExtReal hx)

private theorem mem_of_isElem {A x : TarskiSet.{u}} (hA : A ≠ ∅)
    (hx : SUBSET_1.isElement x A) : x ∈ A :=
  SUBSET_1.isElement_mem (fun h => hA (XBOOLE_0.empty_eq h)) hx

private theorem elem_num1_eq_zero {x : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) : x = (∅ : TarskiSet.{u}) := by
  have hne : (CARD_1.num1 : TarskiSet.{u}) ≠ ∅ := by
    intro h
    have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ CARD_1.num1 := by
      rw [CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
    rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hm := mem_of_isElem hne hx
  rw [CARD_1.th49] at hm
  exact (TARSKI.def1 _ _).mp hm

private theorem num1_ne_empty : (CARD_1.num1 : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ CARD_1.num1 := by
    rw [CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

private theorem num2_ne_empty : (CARD_1.num2 : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hm : (CARD_1.num0 : TarskiSet.{u}) ∈ CARD_1.num2 := by
    rw [CARD_1.th50]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm

-- ============================================================================
-- Section 1: MetrStruct, dist, Empty^2-to-zero (Def1–Def9, Th1–Th7)
-- ============================================================================

/-- Mizar `METRIC_1:struct 1`: `MetrStruct` extending `1-sorted` with a distance function
    `[:the carrier, the carrier:] → REAL`. -/
structure MetrStruct where
  toOneSorted : STRUCT_0.OneSorted.{u}
  distance : TarskiSet.{u}
  distance_isFunctionOf :
    FUNCT_2.isFunctionOf distance
      (ZFMISC_1.product toOneSorted.carrier toOneSorted.carrier) NUMBERS.REAL

abbrev MetrStruct.carrier (M : MetrStruct.{u}) : TarskiSet.{u} :=
  M.toOneSorted.carrier

/-- Mizar `METRIC_1:def 1`: `dist(a, b) = (the distance of M).(a, b)`. -/
noncomputable def dist (M : MetrStruct.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 M.distance a b

/-- `dist(a, b)` is always a real number when `a, b` are elements of `M`. -/
theorem dist_isReal {M : MetrStruct.{u}} {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a M.toOneSorted) (hb : STRUCT_0.isElement b M.toOneSorted) :
    XREAL_0.isReal (dist M a b) := by
  by_cases hne : M.carrier = ∅
  · have hp : TARSKI.pair a b ∉ RELAT_1.dom M.distance := by
      intro hmem
      rcases (RELAT_1.dom_iff _ _).mp hmem with ⟨y, hy⟩
      have hp1 := (ZFMISC_1.th87.mp (M.distance_isFunctionOf.1.2 _ hy)).1
      rcases (ZFMISC_1.def2 M.carrier M.carrier _).mp hp1 with ⟨x, _, hx, _, _⟩
      rw [hne] at hx; exact (XBOOLE_0.empty_iff _).mp hx
    unfold dist BINOP_1.apply2
    rw [FUNCT_1.def2.2 hp]
    exact zero_isReal
  · have haM := mem_of_isElem hne ha
    have hbM := mem_of_isElem hne hb
    have hp : TARSKI.pair a b ∈ ZFMISC_1.product M.carrier M.carrier :=
      ZFMISC_1.th87.mpr ⟨haM, hbM⟩
    exact (XREAL_0.def1 _).mpr (FUNCT_2.th5 M.distance_isFunctionOf REAL_ne_empty hp)

/-- Mizar `METRIC_1` synonym: `Empty^2-to-zero` for `FUNCT_5.op2`. -/
noncomputable def Empty2ToZero : TarskiSet.{u} := FUNCT_5.op2

theorem Empty2ToZero_isFunctionOf :
    FUNCT_2.isFunctionOf (Empty2ToZero : TarskiSet.{u})
      (ZFMISC_1.product CARD_1.num1 CARD_1.num1) NUMBERS.REAL := by
  have hop := FUNCT_5.op2_isBinOp
  have hsub : (CARD_1.num1 : TarskiSet.{u}) ⊆ NUMBERS.REAL := by
    intro x hx
    rw [CARD_1.th49] at hx
    rw [(TARSKI.def1 _ _).mp hx]
    exact zero_mem_REAL
  exact FUNCT_2.th7 hop (fun h => absurd h num1_ne_empty) hsub

theorem lm1 : BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) ∅ ∅ = ∅ := by
  change FUNCT_1.apply (FUNCOP_1.mapsTo2 CARD_1.num0 CARD_1.num0 CARD_1.num0) (TARSKI.pair ∅ ∅) = ∅
  exact FUNCOP_1.th71 CARD_1.num0 CARD_1.num0 CARD_1.num0

theorem lm2 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) (hy : SUBSET_1.isElement y CARD_1.num1) :
    BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x y = ∅ ↔ x = y := by
  rw [elem_num1_eq_zero hx, elem_num1_eq_zero hy, lm1]

theorem lm3 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) (hy : SUBSET_1.isElement y CARD_1.num1) :
    BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x y =
      BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) y x := by
  rw [elem_num1_eq_zero hx, elem_num1_eq_zero hy]

theorem lm4 {x y z : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) (hy : SUBSET_1.isElement y CARD_1.num1)
    (hz : SUBSET_1.isElement z CARD_1.num1) :
    BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x z ≤ᵉ
      (BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x y +ᶜ
       BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) y z) := by
  rw [elem_num1_eq_zero hx, elem_num1_eq_zero hy, elem_num1_eq_zero hz, lm1, add_zero_real zero_isReal]
  exact le_refl_real zero_isReal

/-- Mizar `METRIC_1:def 2`: `f is Reflexive`. -/
def isFnReflexive (A f : TarskiSet.{u}) : Prop :=
  ∀ a, SUBSET_1.isElement a A → BINOP_1.apply2 f a a = ∅

/-- Mizar `METRIC_1:def 3`: `f is discerning`. -/
def isFnDiscerning (A f : TarskiSet.{u}) : Prop :=
  ∀ a b, SUBSET_1.isElement a A → SUBSET_1.isElement b A →
    BINOP_1.apply2 f a b = ∅ → a = b

/-- Mizar `METRIC_1:def 4`: `f is symmetric`. -/
def isFnSymmetric (A f : TarskiSet.{u}) : Prop :=
  ∀ a b, SUBSET_1.isElement a A → SUBSET_1.isElement b A →
    BINOP_1.apply2 f a b = BINOP_1.apply2 f b a

/-- Mizar `METRIC_1:def 5`: `f is triangle`. -/
def isFnTriangle (A f : TarskiSet.{u}) : Prop :=
  ∀ a b c, SUBSET_1.isElement a A → SUBSET_1.isElement b A → SUBSET_1.isElement c A →
    BINOP_1.apply2 f a c ≤ᵉ (BINOP_1.apply2 f a b +ᶜ BINOP_1.apply2 f b c)

/-- Mizar `METRIC_1:def 6`: `M is Reflexive`. -/
def isReflexive (M : MetrStruct.{u}) : Prop := isFnReflexive M.carrier M.distance

/-- Mizar `METRIC_1:def 7`: `M is discerning`. -/
def isDiscerning (M : MetrStruct.{u}) : Prop := isFnDiscerning M.carrier M.distance

/-- Mizar `METRIC_1:def 8`: `M is symmetric`. -/
def isSymmetric (M : MetrStruct.{u}) : Prop := isFnSymmetric M.carrier M.distance

/-- Mizar `METRIC_1:def 9`: `M is triangle`. -/
def isTriangle (M : MetrStruct.{u}) : Prop := isFnTriangle M.carrier M.distance

/-- Mizar mode `MetrSpace`: Reflexive, discerning, symmetric, triangle `MetrStruct`. -/
def isMetrSpace (M : MetrStruct.{u}) : Prop :=
  isReflexive M ∧ isDiscerning M ∧ isSymmetric M ∧ isTriangle M

/-- Trivial 1-point metric space `MetrStruct(# 1, Empty^2-to-zero #)`. -/
noncomputable def trivialMetrSpace : MetrStruct.{u} where
  toOneSorted := ⟨CARD_1.num1⟩
  distance := Empty2ToZero
  distance_isFunctionOf := Empty2ToZero_isFunctionOf

theorem trivialMetrSpace_isMetrSpace :
    trivialMetrSpace.carrier ≠ (∅ : TarskiSet.{u}) ∧ isMetrSpace trivialMetrSpace :=
  ⟨num1_ne_empty,
   fun _ ha => (lm2 ha ha).mpr rfl,
   fun _ _ ha hb h => (lm2 ha hb).mp h,
   fun _ _ ha hb => lm3 ha hb,
   fun _ _ _ ha hb hc => lm4 ha hb hc⟩

/-- Mizar `METRIC_1:1`: `(∀ a : M, dist(a,a) = 0) ↔ M is Reflexive`. -/
theorem th1 (M : MetrStruct.{u}) :
    (∀ a, STRUCT_0.isElement a M.toOneSorted → dist M a a = ∅) ↔ isReflexive M :=
  Iff.rfl

/-- Mizar `METRIC_1:2`: `(∀ a b : M, dist(a,b) = 0 → a = b) ↔ M is discerning`. -/
theorem th2 (M : MetrStruct.{u}) :
    (∀ a b, STRUCT_0.isElement a M.toOneSorted → STRUCT_0.isElement b M.toOneSorted →
      dist M a b = ∅ → a = b) ↔ isDiscerning M :=
  Iff.rfl

/-- Mizar `METRIC_1:3`: `(∀ a b : M, dist(a,b) = dist(b,a)) → M is symmetric`. -/
theorem th3 {M : MetrStruct.{u}}
    (h : ∀ a b, STRUCT_0.isElement a M.toOneSorted → STRUCT_0.isElement b M.toOneSorted →
      dist M a b = dist M b a) : isSymmetric M :=
  h

/-- Mizar `METRIC_1:4`: `(∀ a b c : M, dist(a,c) ≤ dist(a,b) + dist(b,c)) ↔ M is triangle`. -/
theorem th4 (M : MetrStruct.{u}) :
    (∀ a b c, STRUCT_0.isElement a M.toOneSorted → STRUCT_0.isElement b M.toOneSorted →
      STRUCT_0.isElement c M.toOneSorted →
      dist M a c ≤ᵉ (dist M a b +ᶜ dist M b c)) ↔ isTriangle M :=
  Iff.rfl

/-- Mizar `METRIC_1:5`: in a symmetric triangle Reflexive `MetrStruct`, `0 ≤ dist(a, b)`. -/
theorem th5 {M : MetrStruct.{u}}
    (hsym : isSymmetric M) (htri : isTriangle M) (href : isReflexive M)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a M.toOneSorted) (hb : STRUCT_0.isElement b M.toOneSorted) :
    (∅ : TarskiSet.{u}) ≤ᵉ dist M a b := by
  have hd : XREAL_0.isReal (dist M a b) := dist_isReal ha hb
  have h1 : (∅ : TarskiSet.{u}) ≤ᵉ (dist M a b +ᶜ dist M a b) := by
    have ht := htri a b a ha hb ha
    rw [href a ha, hsym b a hb ha] at ht
    exact ht
  exact Classical.byContradiction fun hnot => by
    have hlt : dist M a b <ᵉ (∅ : TarskiSet.{u}) :=
      ⟨(XXREAL_0.le_connected (real_isExtReal zero_isReal) (real_isExtReal hd)).resolve_left hnot,
       fun heq => hnot (by rw [heq]; exact le_refl_real zero_isReal)⟩
    have hsum : (dist M a b +ᶜ dist M a b) <ᵉ (∅ : TarskiSet.{u}) := by
      have hs := XREAL_1.th8 hd zero_isReal hd zero_isReal hlt hlt.1
      rwa [add_zero_real zero_isReal] at hs
    exact hsum.2 (XXREAL_0.th1 (real_isExtReal (XREAL_0.add_isReal hd hd))
      (real_isExtReal zero_isReal) hsum.1 h1)
/-- Mizar `METRIC_1:6`: standard metric axioms imply `M is MetrSpace`. -/
theorem th6 {M : MetrStruct.{u}}
    (h : ∀ a b c, STRUCT_0.isElement a M.toOneSorted →
      STRUCT_0.isElement b M.toOneSorted → STRUCT_0.isElement c M.toOneSorted →
      (dist M a b = ∅ ↔ a = b) ∧
      dist M a b = dist M b a ∧
      dist M a c ≤ᵉ (dist M a b +ᶜ dist M b c)) :
    isMetrSpace M :=
  ⟨fun a ha => (h a a a ha ha ha).1.mpr rfl,
   fun a b ha hb h0 => (h a b a ha hb ha).1.mp h0,
   fun a b ha hb => (h a b a ha hb ha).2.1,
   fun a b c ha hb hc => (h a b c ha hb hc).2.2⟩

/-- Mizar `METRIC_1:7`: in a `MetrSpace`, `x ≠ y → 0 < dist(x, y)`. -/
theorem th7 {M : MetrStruct.{u}} (hM : isMetrSpace M)
    {x y : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x M.toOneSorted) (hy : STRUCT_0.isElement y M.toOneSorted)
    (hne : x ≠ y) :
    (∅ : TarskiSet.{u}) <ᵉ dist M x y :=
  ⟨th5 hM.2.2.1 hM.2.2.2 hM.1 hx hy, fun h0 => hne (hM.2.1 x y hx hy h0.symm)⟩

-- ============================================================================
-- Section 2: DiscreteSpace (Def10–Def11)
-- ============================================================================

open Classical in
/-- Mizar `METRIC_1:def 10`: `discrete_dist A` — discrete metric on `A`. -/
noncomputable def discrete_dist (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product A A)
    (fun p => if XTUPLE_0.fst p = XTUPLE_0.snd p then (∅ : TarskiSet.{u}) else FUNCT_3.one))

open Classical in
theorem discrete_dist_isFunctionOf (A : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (discrete_dist A) (ZFMISC_1.product A A) NUMBERS.REAL := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product A A)
    (fun p => if XTUPLE_0.fst p = XTUPLE_0.snd p then (∅ : TarskiSet.{u}) else FUNCT_3.one))
  have hrel : RELSET_1.isRelationOf (discrete_dist A) (ZFMISC_1.product A A) NUMBERS.REAL := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product A A := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    have hy : y = FUNCT_1.apply (discrete_dist A) p :=
      hfn.2 p y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))
    have hyR : y ∈ NUMBERS.REAL := by
      rw [hy]; unfold discrete_dist; rw [happ p hp]
      split
      · exact zero_mem_REAL
      · exact one_mem_REAL
    exact ZFMISC_1.th87.mpr ⟨hp, hyR⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩

open Classical in
theorem def10 {A x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x A) (hy : SUBSET_1.isElement y A) :
    BINOP_1.apply2 (discrete_dist A) x x = ∅ ∧
    (x ≠ y → BINOP_1.apply2 (discrete_dist A) x y = FUNCT_3.one) := by
  have ⟨_, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda (ZFMISC_1.product A A)
    (fun p => if XTUPLE_0.fst p = XTUPLE_0.snd p then (∅ : TarskiSet.{u}) else FUNCT_3.one))
  by_cases hA : A = ∅
  · have hnd : ∀ u v, TARSKI.pair u v ∉ RELAT_1.dom (discrete_dist A) := by
      intro u v hm
      unfold discrete_dist at hm; rw [hdom] at hm
      rcases (ZFMISC_1.def2 A A _).mp hm with ⟨a, _, ha, _, _⟩
      rw [hA] at ha; exact (XBOOLE_0.empty_iff _).mp ha
    have hAe : XBOOLE_0.isEmpty A := fun ⟨z, hz⟩ => (XBOOLE_0.empty_iff z).mp (hA ▸ hz)
    have hx_eq : x = ∅ := XBOOLE_0.empty_eq (((SUBSET_1.def1 x A).mp hx).resolve_right (fun h => h.1 hAe)).2
    have hy_eq : y = ∅ := XBOOLE_0.empty_eq (((SUBSET_1.def1 y A).mp hy).resolve_right (fun h => h.1 hAe)).2
    refine ⟨?_, fun hne => absurd (hx_eq.trans hy_eq.symm) hne⟩
    unfold BINOP_1.apply2
    exact FUNCT_1.def2.2 (hnd x x)
  · have hxA := mem_of_isElem hA hx
    have hyA := mem_of_isElem hA hy
    constructor
    · change FUNCT_1.apply (discrete_dist A) (TARSKI.pair x x) = ∅
      unfold discrete_dist
      rw [happ _ (ZFMISC_1.th87.mpr ⟨hxA, hxA⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, ite_eq_left rfl]
    · intro hne
      change FUNCT_1.apply (discrete_dist A) (TARSKI.pair x y) = FUNCT_3.one
      unfold discrete_dist
      rw [happ _ (ZFMISC_1.th87.mpr ⟨hxA, hyA⟩), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, ite_eq_right hne]

/-- Mizar `METRIC_1:def 11`: `DiscreteSpace A = MetrStruct(# A, discrete_dist A #)`. -/
noncomputable def DiscreteSpace (A : TarskiSet.{u}) : MetrStruct.{u} where
  toOneSorted := ⟨A⟩
  distance := discrete_dist A
  distance_isFunctionOf := discrete_dist_isFunctionOf A

theorem DiscreteSpace_isMetrSpace (A : TarskiSet.{u}) : isMetrSpace (DiscreteSpace A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha; exact (def10 ha ha).1
  · intro a b ha hb h0
    exact Classical.byContradiction fun hne => by
      have h1 := (def10 (A := A) ha hb).2 hne
      change BINOP_1.apply2 (discrete_dist A) a b = ∅ at h0
      rw [h1] at h0
      exact zero_lt_one.2 h0.symm
  · intro a b ha hb
    by_cases hab : a = b
    · subst hab; rfl
    · exact ((def10 ha hb).2 hab).trans ((def10 hb ha).2 (Ne.symm hab)).symm
  · intro a b c ha hb hc
    change BINOP_1.apply2 (discrete_dist A) a c ≤ᵉ
      (BINOP_1.apply2 (discrete_dist A) a b +ᶜ BINOP_1.apply2 (discrete_dist A) b c)
    by_cases hab : a = b
    · subst hab
      rw [(def10 (A := A) ha ha).1]
      change dist (DiscreteSpace A) a c ≤ᵉ ∅ +ᶜ dist (DiscreteSpace A) a c
      rw [zero_add_real (dist_isReal (M := DiscreteSpace A) ha hc)]
      exact le_refl_real (dist_isReal (M := DiscreteSpace A) ha hc)
    · by_cases hbc : b = c
      · subst hbc
        rw [(def10 (A := A) hb hb).1]
        change dist (DiscreteSpace A) a b ≤ᵉ dist (DiscreteSpace A) a b +ᶜ ∅
        rw [add_zero_real (dist_isReal (M := DiscreteSpace A) ha hb)]
        exact le_refl_real (dist_isReal (M := DiscreteSpace A) ha hb)
      · by_cases hac : a = c
        · subst hac
          rw [(def10 (A := A) ha ha).1, (def10 (A := A) ha hb).2 hab, (def10 (A := A) hb ha).2 (Ne.symm hab)]
          exact XXREAL_0.th2 (real_isExtReal zero_isReal) (real_isExtReal one_isReal) (real_isExtReal (XREAL_0.add_isReal one_isReal one_isReal)) zero_le_one one_le_one_plus_one
        · rw [(def10 (A := A) ha hc).2 hac, (def10 (A := A) ha hb).2 hab, (def10 (A := A) hb hc).2 hbc]
          exact one_le_one_plus_one

-- ============================================================================
-- Section 3: real_dist and RealSpace (Def12–Def13, Th8–Th10)
-- ============================================================================

/-- Mizar `METRIC_1:def 12`: `real_dist.(x, y) = |x - y|`. -/
noncomputable def real_dist : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => COMPLEX1.cabs (XTUPLE_0.fst p -ᶜ XTUPLE_0.snd p)))

theorem real_dist_isFunctionOf :
    FUNCT_2.isFunctionOf (real_dist : TarskiSet.{u})
      (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) NUMBERS.REAL := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => COMPLEX1.cabs (XTUPLE_0.fst p -ᶜ XTUPLE_0.snd p)))
  have hrel : RELSET_1.isRelationOf real_dist
      (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL) NUMBERS.REAL := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, y, rfl⟩
    have hp : p ∈ ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL := by
      rw [← hdom]; exact (RELAT_1.dom_iff _ p).mpr ⟨y, hz⟩
    have hy : y = FUNCT_1.apply real_dist p :=
      hfn.2 p y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hp))
    have hyR : y ∈ NUMBERS.REAL := by
      rw [hy]; unfold real_dist; rw [happ p hp]; exact COMPLEX1.cabs_mem_REAL _
    exact ZFMISC_1.th87.mpr ⟨hp, hyR⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩

theorem def12 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x NUMBERS.REAL) (hy : SUBSET_1.isElement y NUMBERS.REAL) :
    BINOP_1.apply2 (real_dist : TarskiSet.{u}) x y = COMPLEX1.cabs (x -ᶜ y) := by
  have ⟨_, _, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda
    (ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL)
    (fun p => COMPLEX1.cabs (XTUPLE_0.fst p -ᶜ XTUPLE_0.snd p)))
  change FUNCT_1.apply real_dist (TARSKI.pair x y) = COMPLEX1.cabs (x -ᶜ y)
  unfold real_dist
  rw [happ _ (ZFMISC_1.th87.mpr ⟨mem_of_isElem REAL_ne_empty hx, mem_of_isElem REAL_ne_empty hy⟩),
      XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]

/-- Mizar `METRIC_1:8`: `real_dist.(x, y) = 0 ↔ x = y`. -/
theorem th8 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x NUMBERS.REAL) (hy : SUBSET_1.isElement y NUMBERS.REAL) :
    BINOP_1.apply2 (real_dist : TarskiSet.{u}) x y = ∅ ↔ x = y := by
  have hxC := real_isComplex ((XREAL_0.def1 x).mpr (mem_of_isElem REAL_ne_empty hx))
  have hyC := real_isComplex ((XREAL_0.def1 y).mpr (mem_of_isElem REAL_ne_empty hy))
  rw [def12 hx hy]
  constructor
  · intro h0
    have hsub := COMPLEX1.th45 (XCMPLX_0.sub_isComplex hxC hyC) h0
    have h1 := XCMPLX_1.th27 hxC hyC
    rw [hsub, zero_add_real ((XREAL_0.def1 y).mpr (mem_of_isElem REAL_ne_empty hy))] at h1
    exact h1
  · intro hxy; subst hxy
    rw [XCMPLX_1.th14 hxC]
    exact COMPLEX1.th44

/-- Mizar `METRIC_1:9`: `real_dist.(x, y) = real_dist.(y, x)`. -/
theorem th9 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x NUMBERS.REAL) (hy : SUBSET_1.isElement y NUMBERS.REAL) :
    BINOP_1.apply2 (real_dist : TarskiSet.{u}) x y =
      BINOP_1.apply2 (real_dist : TarskiSet.{u}) y x := by
  have hxC := real_isComplex ((XREAL_0.def1 x).mpr (mem_of_isElem REAL_ne_empty hx))
  have hyC := real_isComplex ((XREAL_0.def1 y).mpr (mem_of_isElem REAL_ne_empty hy))
  rw [def12 hx hy, def12 hy hx]
  exact COMPLEX1.th60 hxC hyC

/-- Mizar `METRIC_1:10`: `real_dist.(x, y) ≤ real_dist.(x, z) + real_dist.(z, y)`. -/
theorem th10 {x y z : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x NUMBERS.REAL) (hy : SUBSET_1.isElement y NUMBERS.REAL)
    (hz : SUBSET_1.isElement z NUMBERS.REAL) :
    BINOP_1.apply2 (real_dist : TarskiSet.{u}) x y ≤ᵉ
      (BINOP_1.apply2 (real_dist : TarskiSet.{u}) x z +ᶜ
       BINOP_1.apply2 (real_dist : TarskiSet.{u}) z y) := by
  have hxC := real_isComplex ((XREAL_0.def1 x).mpr (mem_of_isElem REAL_ne_empty hx))
  have hyC := real_isComplex ((XREAL_0.def1 y).mpr (mem_of_isElem REAL_ne_empty hy))
  have hzC := real_isComplex ((XREAL_0.def1 z).mpr (mem_of_isElem REAL_ne_empty hz))
  rw [def12 hx hy, def12 hx hz, def12 hz hy]
  have hsplit : (x -ᶜ z) +ᶜ (z -ᶜ y) = x -ᶜ y := by
    change (x -ᶜ z) +ᶜ (z +ᶜ XCMPLX_0.neg y) = x +ᶜ XCMPLX_0.neg y
    rw [XCMPLX_1.th1 (XCMPLX_0.sub_isComplex hxC hzC) hzC (XCMPLX_0.neg_isComplex hyC),
        ← XCMPLX_1.th27 hxC hzC]
  rw [← hsplit]
  exact COMPLEX1.th56 (XCMPLX_0.sub_isComplex hxC hzC) (XCMPLX_0.sub_isComplex hzC hyC)

/-- Mizar `METRIC_1:def 13`: `RealSpace = MetrStruct(# REAL, real_dist #)`. -/
noncomputable def RealSpace : MetrStruct.{u} where
  toOneSorted := ⟨NUMBERS.REAL⟩
  distance := real_dist
  distance_isFunctionOf := real_dist_isFunctionOf

theorem RealSpace_isMetrSpace :
    RealSpace.carrier ≠ (∅ : TarskiSet.{u}) ∧ isMetrSpace RealSpace :=
  ⟨REAL_ne_empty,
   fun _ ha => (th8 ha ha).mpr rfl,
   fun _ _ ha hb h => (th8 ha hb).mp h,
   fun _ _ ha hb => th9 ha hb,
   fun _ _ _ ha hb hc => th10 ha hc hb⟩

-- ============================================================================
-- Section 4: Ball, cl_Ball, Sphere (Def14–Def16, Th11–Th19)
-- ============================================================================

/-- Mizar `METRIC_1:def 14`: `Ball(p, r) = {q ∈ M | dist(p, q) < r}`. -/
noncomputable def Ball (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q <ᵉ r))

/-- Mizar `METRIC_1:def 15`: `cl_Ball(p, r) = {q ∈ M | dist(p, q) ≤ r}`. -/
noncomputable def cl_Ball (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q ≤ᵉ r))

/-- Mizar `METRIC_1:def 16`: `Sphere(p, r) = {q ∈ M | dist(p, q) = r}`. -/
noncomputable def Sphere (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q = r))

theorem Ball_sub (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : Ball M p r ⊆ M.carrier :=
  fun x hx => ((Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q <ᵉ r)) x).mp hx).1

theorem cl_Ball_sub (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : cl_Ball M p r ⊆ M.carrier :=
  fun x hx => ((Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q ≤ᵉ r)) x).mp hx).1

theorem Sphere_sub (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : Sphere M p r ⊆ M.carrier :=
  fun x hx => ((Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q = r)) x).mp hx).1

/-- Mizar `METRIC_1:11`: `x ∈ Ball(p, r) ↔ M ≠ ∅ ∧ dist(p, x) < r`. -/
theorem th11 {M : MetrStruct.{u}} {p x r : TarskiSet.{u}}
    (_hp : STRUCT_0.isElement p M.toOneSorted) (hx : STRUCT_0.isElement x M.toOneSorted) :
    x ∈ Ball M p r ↔ M.carrier ≠ ∅ ∧ dist M p x <ᵉ r := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q <ᵉ r)) x
  constructor
  · intro h
    have ⟨hxM, hlt⟩ := hsp.mp h
    exact ⟨fun he => (XBOOLE_0.empty_iff _).mp (he ▸ hxM), hlt⟩
  · intro ⟨hne, hlt⟩
    exact hsp.mpr ⟨mem_of_isElem hne hx, hlt⟩

/-- Mizar `METRIC_1:12`: `x ∈ cl_Ball(p, r) ↔ M ≠ ∅ ∧ dist(p, x) ≤ r`. -/
theorem th12 {M : MetrStruct.{u}} {p x r : TarskiSet.{u}}
    (_hp : STRUCT_0.isElement p M.toOneSorted) (hx : STRUCT_0.isElement x M.toOneSorted) :
    x ∈ cl_Ball M p r ↔ M.carrier ≠ ∅ ∧ dist M p x ≤ᵉ r := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q ≤ᵉ r)) x
  constructor
  · intro h
    have ⟨hxM, hle⟩ := hsp.mp h
    exact ⟨fun he => (XBOOLE_0.empty_iff _).mp (he ▸ hxM), hle⟩
  · intro ⟨hne, hle⟩
    exact hsp.mpr ⟨mem_of_isElem hne hx, hle⟩

/-- Mizar `METRIC_1:13`: `x ∈ Sphere(p, r) ↔ M ≠ ∅ ∧ dist(p, x) = r`. -/
theorem th13 {M : MetrStruct.{u}} {p x r : TarskiSet.{u}}
    (_hp : STRUCT_0.isElement p M.toOneSorted) (hx : STRUCT_0.isElement x M.toOneSorted) :
    x ∈ Sphere M p r ↔ M.carrier ≠ ∅ ∧ dist M p x = r := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q = r)) x
  constructor
  · intro h
    have ⟨hxM, heq⟩ := hsp.mp h
    exact ⟨fun he => (XBOOLE_0.empty_iff _).mp (he ▸ hxM), heq⟩
  · intro ⟨hne, heq⟩
    exact hsp.mpr ⟨mem_of_isElem hne hx, heq⟩

/-- Mizar `METRIC_1:14`: `Ball(p, r) ⊆ cl_Ball(p, r)`. -/
theorem th14 {M : MetrStruct.{u}} {p r : TarskiSet.{u}} :
    Ball M p r ⊆ cl_Ball M p r := by
  intro x hx
  have ⟨hxM, hlt⟩ := (Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q <ᵉ r)) x).mp hx
  exact (Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q ≤ᵉ r)) x).mpr ⟨hxM, hlt.1⟩

/-- Mizar `METRIC_1:15`: `Sphere(p, r) ⊆ cl_Ball(p, r)`. -/
theorem th15 {M : MetrStruct.{u}} {p r : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) :
    Sphere M p r ⊆ cl_Ball M p r := by
  intro x hx
  have ⟨hxM, heq⟩ := (Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q = r)) x).mp hx
  exact (Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => dist M p q ≤ᵉ r)) x).mpr ⟨hxM, by rw [heq]; exact le_refl_real hr⟩

/-- Mizar `METRIC_1:16`: `Sphere(p, r) ∪ Ball(p, r) = cl_Ball(p, r)`. -/
theorem th16 {M : MetrStruct.{u}} {p r : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) :
    (Sphere M p r ∪ Ball M p r) = cl_Ball M p r := by
  apply TARSKI.extensionality
  intro x
  rw [XBOOLE_0.def3]
  have hS := Classical.choose_spec (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q = r)) x
  have hB := Classical.choose_spec (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q <ᵉ r)) x
  have hC := Classical.choose_spec (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q ≤ᵉ r)) x
  constructor
  · rintro (hs | hb)
    · exact th15 hr x hs
    · exact th14 x hb
  · intro hc
    have ⟨hxM, hle⟩ := hC.mp hc
    by_cases heq : dist M p x = r
    · exact Or.inl (hS.mpr ⟨hxM, heq⟩)
    · exact Or.inr (hB.mpr ⟨hxM, ⟨hle, heq⟩⟩)

/-- Mizar `METRIC_1:17`: membership characterization of `Ball(p, r)` for non-empty `M`. -/
theorem th17 {M : MetrStruct.{u}} (hne : M.carrier ≠ ∅) {p r x : TarskiSet.{u}} :
    x ∈ Ball M p r ↔ x ∈ M.carrier ∧ dist M p x <ᵉ r := by
  have _ := hne
  exact Classical.choose_spec (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q <ᵉ r)) x

/-- Mizar `METRIC_1:18`: membership characterization of `cl_Ball(p, r)` for non-empty `M`. -/
theorem th18 {M : MetrStruct.{u}} (hne : M.carrier ≠ ∅) {p r x : TarskiSet.{u}} :
    x ∈ cl_Ball M p r ↔ x ∈ M.carrier ∧ dist M p x ≤ᵉ r := by
  have _ := hne
  exact Classical.choose_spec (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q ≤ᵉ r)) x

/-- Mizar `METRIC_1:19`: membership characterization of `Sphere(p, r)` for non-empty `M`. -/
theorem th19 {M : MetrStruct.{u}} (hne : M.carrier ≠ ∅) {p r x : TarskiSet.{u}} :
    x ∈ Sphere M p r ↔ x ∈ M.carrier ∧ dist M p x = r := by
  have _ := hne
  exact Classical.choose_spec (XBOOLE_0.sch_separation M.carrier (fun q => dist M p q = r)) x

-- ============================================================================
-- Section 5: SUB_METR — Empty2ToZero, Discerning, Ultra, ZeroSpace (Def17–Def21, Th20–Th29)
-- ============================================================================

/-- Mizar `METRIC_1:20`: `Empty^2-to-zero.(x, x) = 0`. -/
theorem th20 (x : TarskiSet.{u}) :
    BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x x = ∅ := by
  by_cases hx : x = ∅
  · subst hx; exact lm1
  · have hnd : TARSKI.pair x x ∉ RELAT_1.dom (Empty2ToZero : TarskiSet.{u}) := by
      intro hm
      rcases (RELAT_1.dom_iff _ _).mp hm with ⟨y, hy⟩
      have hp1 := (ZFMISC_1.th87.mp (Empty2ToZero_isFunctionOf.1.2 _ hy)).1
      rcases (ZFMISC_1.def2 _ _ _).mp hp1 with ⟨a, _, ha, _, hpair⟩
      have hxa : x = a := by
        have := XTUPLE_0.fst_pair x x
        rw [hpair, XTUPLE_0.fst_pair] at this; exact this.symm
      rw [CARD_1.th49] at ha
      exact hx (hxa.trans ((TARSKI.def1 _ _).mp ha))
    exact FUNCT_1.def2.2 hnd

/-- Mizar `METRIC_1:21`: `x, y : Element of 1 → x ≠ y → 0 < Empty^2-to-zero.(x, y)`. -/
theorem th21 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) (hy : SUBSET_1.isElement y CARD_1.num1)
    (hne : x ≠ y) :
    (∅ : TarskiSet.{u}) <ᵉ BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x y :=
  absurd ((elem_num1_eq_zero hx).trans (elem_num1_eq_zero hy).symm) hne

/-- Mizar `METRIC_1:22`: `Empty^2-to-zero.(x, y) = Empty^2-to-zero.(y, x)`. -/
theorem th22 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) (hy : SUBSET_1.isElement y CARD_1.num1) :
    BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x y =
      BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) y x :=
  lm3 hx hy

/-- Mizar `METRIC_1:23`: triangle inequality for `Empty^2-to-zero`. -/
theorem th23 {x y z : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) (hy : SUBSET_1.isElement y CARD_1.num1)
    (hz : SUBSET_1.isElement z CARD_1.num1) :
    BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x z ≤ᵉ
      (BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x y +ᶜ
       BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) y z) :=
  lm4 hx hy hz

/-- Mizar `METRIC_1:24`: ultrametric inequality for `Empty^2-to-zero`. -/
theorem th24 {x y z : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num1) (hy : SUBSET_1.isElement y CARD_1.num1)
    (hz : SUBSET_1.isElement z CARD_1.num1) :
    BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x z ≤ᵉ
      XXREAL_0.max (BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) x y)
                   (BINOP_1.apply2 (Empty2ToZero : TarskiSet.{u}) y z) := by
  rw [elem_num1_eq_zero hx, elem_num1_eq_zero hy, elem_num1_eq_zero hz, lm1, XXREAL_0.max_idem]
  exact le_refl_real zero_isReal

/-- Mizar `METRIC_1:def 17`: `f is Discerning` (strong form: `a ≠ b → 0 < f.(a, b)`). -/
def isFnStrongDiscerning (A f : TarskiSet.{u}) : Prop :=
  ∀ a b, SUBSET_1.isElement a A → SUBSET_1.isElement b A →
    a ≠ b → (∅ : TarskiSet.{u}) <ᵉ BINOP_1.apply2 f a b

/-- Mizar `METRIC_1:def 18`: `M is Discerning`. -/
def isStrongDiscerning (M : MetrStruct.{u}) : Prop :=
  isFnStrongDiscerning M.carrier M.distance

/-- Mizar `METRIC_1:25`: `(∀ a b : M, a ≠ b → 0 < dist(a,b)) ↔ M is Discerning`. -/
theorem th25 (M : MetrStruct.{u}) :
    (∀ a b, STRUCT_0.isElement a M.toOneSorted → STRUCT_0.isElement b M.toOneSorted →
      a ≠ b → (∅ : TarskiSet.{u}) <ᵉ dist M a b) ↔ isStrongDiscerning M :=
  Iff.rfl

/-- Mizar `METRIC_1:def 19`: `M is ultra` (ultrametric inequality). -/
def isUltra (M : MetrStruct.{u}) : Prop :=
  ∀ a b c, STRUCT_0.isElement a M.toOneSorted →
    STRUCT_0.isElement b M.toOneSorted → STRUCT_0.isElement c M.toOneSorted →
    dist M a c ≤ᵉ XXREAL_0.max (dist M a b) (dist M b c)

theorem trivialMetrSpace_isUltra : isUltra trivialMetrSpace :=
  fun _ _ _ ha hb hc => th24 ha hb hc

/-- Mizar `METRIC_1:26`: in a Reflexive Discerning `MetrStruct`, `0 ≤ dist(a, b)`. -/
theorem th26 {M : MetrStruct.{u}}
    (href : isReflexive M) (hdisc : isStrongDiscerning M)
    {a b : TarskiSet.{u}}
    (ha : STRUCT_0.isElement a M.toOneSorted) (hb : STRUCT_0.isElement b M.toOneSorted) :
    (∅ : TarskiSet.{u}) ≤ᵉ dist M a b := by
  by_cases hab : a = b
  · subst hab; unfold dist; rw [href a ha]; exact le_refl_real zero_isReal
  · exact (hdisc a b ha hb hab).1

/-- Mizar mode `PseudoMetricSpace`. -/
def isPseudoMetricSpace (M : MetrStruct.{u}) : Prop :=
  M.carrier ≠ ∅ ∧ isReflexive M ∧ isSymmetric M ∧ isTriangle M

/-- Mizar mode `SemiMetricSpace`. -/
def isSemiMetricSpace (M : MetrStruct.{u}) : Prop :=
  M.carrier ≠ ∅ ∧ isReflexive M ∧ isStrongDiscerning M ∧ isSymmetric M

/-- Mizar mode `NonSymmetricMetricSpace`. -/
def isNonSymmetricMetricSpace (M : MetrStruct.{u}) : Prop :=
  M.carrier ≠ ∅ ∧ isReflexive M ∧ isStrongDiscerning M ∧ isTriangle M

/-- Mizar mode `UltraMetricSpace`. -/
def isUltraMetricSpace (M : MetrStruct.{u}) : Prop :=
  M.carrier ≠ ∅ ∧ isUltra M ∧ isReflexive M ∧ isSymmetric M ∧ isStrongDiscerning M

/-- Registration: every `MetrSpace` is `Discerning`. -/
theorem metrSpace_isStrongDiscerning {M : MetrStruct.{u}} (hM : isMetrSpace M) :
    isStrongDiscerning M :=
  fun _ _ ha hb hne => th7 hM ha hb hne

/-- Registration: every `UltraMetricSpace` is a `MetrSpace` (triangle & discerning). -/
theorem ultraMetricSpace_isMetrSpace {M : MetrStruct.{u}} (hM : isUltraMetricSpace M) :
    isMetrSpace M := by
  rcases hM with ⟨_, hult, href, hsym, hdisc⟩
  refine ⟨href, ?_, hsym, ?_⟩
  · intro a b ha hb h0
    exact Classical.byContradiction fun hne => (hdisc a b ha hb hne).2 h0.symm
  · intro a b c ha hb hc
    have hab0 := th26 href hdisc ha hb
    have hbc0 := th26 href hdisc hb hc
    have habR := dist_isReal ha hb
    have hbcR := dist_isReal hb hc
    have hm := hult a b c ha hb hc
    rcases XXREAL_0.th16 (dist M a b) (dist M b c) with h1 | h2
    · rw [h1] at hm
      have hle : dist M a b ≤ᵉ (dist M a b +ᶜ dist M b c) := by
        have h := XREAL_1.th7 habR habR zero_isReal hbcR (le_refl_real habR) hbc0
        rwa [add_zero_real habR] at h
      exact XXREAL_0.th2 (real_isExtReal (dist_isReal ha hc)) (real_isExtReal habR)
        (real_isExtReal (XREAL_0.add_isReal habR hbcR)) hm hle
    · rw [h2] at hm
      have hle : dist M b c ≤ᵉ (dist M a b +ᶜ dist M b c) := by
        have h := XREAL_1.th7 zero_isReal habR hbcR hbcR hab0 (le_refl_real hbcR)
        rwa [zero_add_real hbcR] at h
      exact XXREAL_0.th2 (real_isExtReal (dist_isReal ha hc)) (real_isExtReal hbcR)
        (real_isExtReal (XREAL_0.add_isReal habR hbcR)) hm hle

/-- Mizar `METRIC_1:def 20`: `Set_to_zero = [:2, 2:] --> 0`. -/
noncomputable def Set_to_zero : TarskiSet.{u} :=
  FUNCOP_1.mapsTo (ZFMISC_1.product CARD_1.num2 CARD_1.num2) (∅ : TarskiSet.{u})

theorem Set_to_zero_isFunctionOf :
    FUNCT_2.isFunctionOf (Set_to_zero : TarskiSet.{u})
      (ZFMISC_1.product CARD_1.num2 CARD_1.num2) NUMBERS.REAL :=
  FUNCOP_1.th45 (ZFMISC_1.product CARD_1.num2 CARD_1.num2) NUMBERS.REAL (∅ : TarskiSet.{u}) zero_mem_REAL

/-- Mizar `METRIC_1:27`: `Set_to_zero.(x, y) = 0`. -/
theorem th27 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num2) (hy : SUBSET_1.isElement y CARD_1.num2) :
    BINOP_1.apply2 (Set_to_zero : TarskiSet.{u}) x y = ∅ :=
  FUNCOP_1.th7 (ZFMISC_1.th87.mpr ⟨mem_of_isElem num2_ne_empty hx, mem_of_isElem num2_ne_empty hy⟩)

/-- Mizar `METRIC_1:28`: `Set_to_zero.(x, y) = Set_to_zero.(y, x)`. -/
theorem th28 {x y : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num2) (hy : SUBSET_1.isElement y CARD_1.num2) :
    BINOP_1.apply2 (Set_to_zero : TarskiSet.{u}) x y =
      BINOP_1.apply2 (Set_to_zero : TarskiSet.{u}) y x := by
  rw [th27 hx hy, th27 hy hx]

/-- Mizar `METRIC_1:29`: triangle inequality for `Set_to_zero`. -/
theorem th29 {x y z : TarskiSet.{u}}
    (hx : SUBSET_1.isElement x CARD_1.num2) (hy : SUBSET_1.isElement y CARD_1.num2)
    (hz : SUBSET_1.isElement z CARD_1.num2) :
    BINOP_1.apply2 (Set_to_zero : TarskiSet.{u}) x z ≤ᵉ
      (BINOP_1.apply2 (Set_to_zero : TarskiSet.{u}) x y +ᶜ
       BINOP_1.apply2 (Set_to_zero : TarskiSet.{u}) y z) := by
  rw [th27 hx hz, th27 hx hy, th27 hy hz, add_zero_real zero_isReal]
  exact le_refl_real zero_isReal

/-- Mizar `METRIC_1:def 21`: `ZeroSpace = MetrStruct(# 2, Set_to_zero #)`. -/
noncomputable def ZeroSpace : MetrStruct.{u} where
  toOneSorted := ⟨CARD_1.num2⟩
  distance := Set_to_zero
  distance_isFunctionOf := Set_to_zero_isFunctionOf

theorem ZeroSpace_isPseudoMetricSpace : isPseudoMetricSpace ZeroSpace :=
  ⟨num2_ne_empty,
   fun _ ha => th27 ha ha,
   fun _ _ ha hb => th28 ha hb,
   fun _ _ _ ha hb hc => th29 ha hb hc⟩

-- ============================================================================
-- Section 6: Betweenness and Metric Segments (Def22–Def24, Th30–Th34)
-- ============================================================================

/-- Mizar `METRIC_1:def 22`: `q is_between p, r`. -/
def isBetween (M : MetrStruct.{u}) (q p r : TarskiSet.{u}) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ dist M p r = dist M p q +ᶜ dist M q r

/-- Mizar `METRIC_1:30`: `q is_between p, r → q is_between r, p`. -/
theorem th30 {M : MetrStruct.{u}} (hsym : isSymmetric M)
    {p q r : TarskiSet.{u}}
    (hp : STRUCT_0.isElement p M.toOneSorted) (hq : STRUCT_0.isElement q M.toOneSorted)
    (hr : STRUCT_0.isElement r M.toOneSorted)
    (h : isBetween M q p r) : isBetween M q r p := by
  rcases h with ⟨hpq, hpr, hqr, heq⟩
  refine ⟨hqr.symm, hpr.symm, hpq.symm, ?_⟩
  unfold dist
  rw [hsym r p hr hp, hsym r q hr hq, hsym q p hq hp]
  change dist M p r = dist M q r +ᶜ dist M p q
  rw [XCMPLX_0.add_comm (real_isComplex (dist_isReal hq hr)) (real_isComplex (dist_isReal hp hq))]
  exact heq

/-- Mizar `METRIC_1:31`: in a `MetrSpace`, `q is_between p, r → ¬ p is_between q, r ∧ ¬ r is_between p, q`. -/
theorem th31 {M : MetrStruct.{u}} (hM : isMetrSpace M)
    {p q r : TarskiSet.{u}}
    (hp : STRUCT_0.isElement p M.toOneSorted) (hq : STRUCT_0.isElement q M.toOneSorted)
    (hr : STRUCT_0.isElement r M.toOneSorted)
    (h : isBetween M q p r) :
    ¬ isBetween M p q r ∧ ¬ isBetween M r p q := by
  rcases h with ⟨hpq, _, hqr, heq⟩
  have hpqR := dist_isReal hp hq
  have hqrR := dist_isReal hq hr
  have hprR := dist_isReal hp hr
  constructor
  · intro hp_btw
    have h1 : dist M q r = dist M q p +ᶜ (dist M p q +ᶜ dist M q r) := by
      rw [← heq]; exact hp_btw.2.2.2
    change BINOP_1.apply2 M.distance q r = BINOP_1.apply2 M.distance q p +ᶜ (dist M p q +ᶜ dist M q r) at h1
    rw [hM.2.2.1 q p hq hp] at h1
    have h2 : (∅ : TarskiSet.{u}) +ᶜ dist M q r = (dist M p q +ᶜ dist M p q) +ᶜ dist M q r := by
      rw [zero_add_real hqrR,
          ← XCMPLX_1.th1 (real_isComplex hpqR) (real_isComplex hpqR) (real_isComplex hqrR)]
      exact h1
    have h3 : (∅ : TarskiSet.{u}) = dist M p q +ᶜ dist M p q :=
      XCMPLX_1.th2 (real_isComplex zero_isReal)
        (XCMPLX_0.add_isComplex (real_isComplex hpqR) (real_isComplex hpqR))
        (real_isComplex hqrR) h2
    have hpos := th7 hM hp hq hpq
    have hpos2 : (∅ : TarskiSet.{u}) <ᵉ (dist M p q +ᶜ dist M p q) := by
      have hs := XREAL_1.th8 zero_isReal hpqR zero_isReal hpqR hpos hpos.1
      rwa [add_zero_real zero_isReal] at hs
    exact hpos2.2 h3
  · intro hr_btw
    have h1 : dist M p q = (dist M p q +ᶜ dist M q r) +ᶜ dist M r q := by
      rw [← heq]; exact hr_btw.2.2.2
    change dist M p q = (dist M p q +ᶜ dist M q r) +ᶜ BINOP_1.apply2 M.distance r q at h1
    rw [hM.2.2.1 r q hr hq] at h1
    change dist M p q = (dist M p q +ᶜ dist M q r) +ᶜ dist M q r at h1
    rw [← XCMPLX_1.th1 (real_isComplex hpqR) (real_isComplex hqrR) (real_isComplex hqrR)] at h1
    have h2 : (∅ : TarskiSet.{u}) +ᶜ dist M p q = (dist M q r +ᶜ dist M q r) +ᶜ dist M p q := by
      rw [zero_add_real hpqR,
          XCMPLX_0.add_comm (XCMPLX_0.add_isComplex (real_isComplex hqrR) (real_isComplex hqrR))
            (real_isComplex hpqR)]
      exact h1
    have h3 : (∅ : TarskiSet.{u}) = dist M q r +ᶜ dist M q r :=
      XCMPLX_1.th2 (real_isComplex zero_isReal)
        (XCMPLX_0.add_isComplex (real_isComplex hqrR) (real_isComplex hqrR))
        (real_isComplex hpqR) h2
    have hpos := th7 hM hq hr hqr
    have hpos2 : (∅ : TarskiSet.{u}) <ᵉ (dist M q r +ᶜ dist M q r) := by
      have hs := XREAL_1.th8 zero_isReal hqrR zero_isReal hqrR hpos hpos.1
      rwa [add_zero_real zero_isReal] at hs
    exact hpos2.2 h3

/-- Mizar `METRIC_1:32`: transitivity of betweenness:
    `q is_between p, r ∧ r is_between p, s → q is_between p, s ∧ r is_between q, s`. -/
theorem th32 {M : MetrStruct.{u}} (hM : isMetrSpace M)
    {p q r s : TarskiSet.{u}}
    (hp : STRUCT_0.isElement p M.toOneSorted) (hq : STRUCT_0.isElement q M.toOneSorted)
    (hr : STRUCT_0.isElement r M.toOneSorted) (hs : STRUCT_0.isElement s M.toOneSorted)
    (h1 : isBetween M q p r) (h2 : isBetween M r p s) :
    isBetween M q p s ∧ isBetween M r q s := by
  rcases h1 with ⟨hpq, hpr, hqr, heq1⟩
  rcases h2 with ⟨_, hps, hrs, heq2⟩
  have hpqR := dist_isReal hp hq
  have hqrR := dist_isReal hq hr
  have hrsR := dist_isReal hr hs
  have hqsR := dist_isReal hq hs
  have hpsR := dist_isReal hp hs
  have hsum : dist M p s = dist M p q +ᶜ (dist M q r +ᶜ dist M r s) := by
    rw [heq2, heq1,
        ← XCMPLX_1.th1 (real_isComplex hpqR) (real_isComplex hqrR) (real_isComplex hrsR)]
  have ht1 : dist M p s ≤ᵉ (dist M p q +ᶜ dist M q s) := hM.2.2.2 p q s hp hq hs
  have ht2 : dist M q s ≤ᵉ (dist M q r +ᶜ dist M r s) := hM.2.2.2 q r s hq hr hs
  have ht3 : (dist M p q +ᶜ dist M q s) ≤ᵉ (dist M p q +ᶜ (dist M q r +ᶜ dist M r s)) :=
    XREAL_1.th7 hpqR hpqR hqsR (XREAL_0.add_isReal hqrR hrsR) (le_refl_real hpqR) ht2
  have heq_ps : dist M p s = dist M p q +ᶜ dist M q s :=
    XXREAL_0.th1 (real_isExtReal hpsR) (real_isExtReal (XREAL_0.add_isReal hpqR hqsR)) ht1 (hsum ▸ ht3)
  have heq_qs : dist M q s = dist M q r +ᶜ dist M r s := by
    have h := heq_ps.symm.trans hsum
    rw [XCMPLX_0.add_comm (real_isComplex hpqR) (real_isComplex hqsR),
        XCMPLX_0.add_comm (real_isComplex hpqR)
          (XCMPLX_0.add_isComplex (real_isComplex hqrR) (real_isComplex hrsR))] at h
    exact XCMPLX_1.th2 (real_isComplex hqsR)
      (XCMPLX_0.add_isComplex (real_isComplex hqrR) (real_isComplex hrsR))
      (real_isComplex hpqR) h
  have hqs : q ≠ s := by
    intro hqeq; subst hqeq
    have h0 : (∅ : TarskiSet.{u}) = dist M q r +ᶜ dist M r q := by
      rw [← hM.1 q hq]; exact heq_qs
    have hpos1 := th7 hM hq hr hqr
    have hpos2 := th7 hM hr hq hqr.symm
    have hpos := XREAL_1.th8 zero_isReal hqrR zero_isReal (dist_isReal hr hq) hpos1 hpos2.1
    rw [add_zero_real zero_isReal] at hpos
    exact hpos.2 h0
  exact ⟨⟨hpq, hps, hqs, heq_ps⟩, ⟨hqr, hqs, hrs, heq_qs⟩⟩

/-- Mizar `METRIC_1:def 23`: `open_dist_Segment(p, r) = {q ∈ M | q is_between p, r}`. -/
noncomputable def open_dist_Segment (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation M.carrier (fun q => isBetween M q p r))

theorem open_dist_Segment_sub (M : MetrStruct.{u}) (p r : TarskiSet.{u}) :
    open_dist_Segment M p r ⊆ M.carrier :=
  fun x hx => ((Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => isBetween M q p r)) x).mp hx).1

/-- Mizar `METRIC_1:33`: `x ∈ open_dist_Segment(p, r) ↔ x is_between p, r`. -/
theorem th33 {M : MetrStruct.{u}} (hne : M.carrier ≠ ∅)
    {p r x : TarskiSet.{u}}
    (_hp : STRUCT_0.isElement p M.toOneSorted) (_hr : STRUCT_0.isElement r M.toOneSorted)
    (hx : STRUCT_0.isElement x M.toOneSorted) :
    x ∈ open_dist_Segment M p r ↔ isBetween M x p r := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation M.carrier
    (fun q => isBetween M q p r)) x
  exact ⟨fun h => (hsp.mp h).2, fun h => hsp.mpr ⟨mem_of_isElem hne hx, h⟩⟩

/-- Mizar `METRIC_1:def 24`: `close_dist_Segment(p, r) = open_dist_Segment(p, r) ∪ {p, r}`. -/
noncomputable def close_dist_Segment (M : MetrStruct.{u}) (p r : TarskiSet.{u}) : TarskiSet.{u} :=
  open_dist_Segment M p r ∪ TARSKI.upair p r

theorem close_dist_Segment_sub {M : MetrStruct.{u}} (hne : M.carrier ≠ ∅)
    {p r : TarskiSet.{u}}
    (hp : STRUCT_0.isElement p M.toOneSorted) (hr : STRUCT_0.isElement r M.toOneSorted) :
    close_dist_Segment M p r ⊆ M.carrier := by
  intro x hx
  rcases (XBOOLE_0.def3 _ _ _).mp hx with ho | hp2
  · exact open_dist_Segment_sub M p r x ho
  · rcases (TARSKI.def2 _ _ _).mp hp2 with rfl | rfl
    · exact mem_of_isElem hne hp
    · exact mem_of_isElem hne hr

/-- Mizar `METRIC_1:34`: `x ∈ close_dist_Segment(p, r) ↔ x is_between p, r ∨ x = p ∨ x = r`. -/
theorem th34 {M : MetrStruct.{u}} (hne : M.carrier ≠ ∅)
    {p r x : TarskiSet.{u}}
    (hp : STRUCT_0.isElement p M.toOneSorted) (hr : STRUCT_0.isElement r M.toOneSorted)
    (hx : STRUCT_0.isElement x M.toOneSorted) :
    x ∈ close_dist_Segment M p r ↔ isBetween M x p r ∨ x = p ∨ x = r := by
  unfold close_dist_Segment
  rw [XBOOLE_0.def3, th33 hne hp hr hx, TARSKI.def2]

end METRIC_1
