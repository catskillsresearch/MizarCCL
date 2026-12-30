/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/xreal_0.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XTUPLE_0
public import MizarCCL.XREGULAR
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_4
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0

/-!
# Introduction to Arithmetic of Real Numbers

1–1 Lean rendering of Mizar article `XREAL_0`
(`vendor/mml/xreal_0.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 50 in `mizarccl_translation_order.yaml`).

Covers:
- Both definitions (`def1`: `isReal`; `def2`: truncated real difference
  `subPlus` `r -' s`);
- Lemmas `lm1`–`lm20` establishing ordered-field monotonicity on `REAL`;
- All cluster registrations (real closure of `+`, `-`, `*`, `"`, `/`,
  `min`, `max`, `-'`; non-realness of `±infty`; inclusions from `NAT`
  and into `COMPLEX`/`ExtREAL`; and all sign-preservation clusters);
- Zero theorems (the Mizar article contains only definitions, lemmas, and
  registrations; no canceled slots).
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace XREAL_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infix:50 " ≤ᵖ " => ARYTM_2.le

private theorem zero_mem_REALplus : (∅ : TarskiSet.{u}) ∈ ARYTM_2.REALplus :=
  ARYTM_2.th20.{u, u}.1

private theorem one_mem_REALplus : (FUNCT_3.one : TarskiSet.{u}) ∈ ARYTM_2.REALplus :=
  ARYTM_2.th20.{u, u}.2

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ zero_mem_REALplus

private theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ one_mem_REALplus

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem pair_not_mem_REALplus (a : TarskiSet.{u}) :
    TARSKI.pair ∅ a ∉ ARYTM_2.REALplus :=
  fun h => ARYTM_2.th3 ⟨a, h⟩

private theorem mem_REAL_cases {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    x ∈ ARYTM_2.REALplus ∨
      ∃ x' : TarskiSet.{u}, x' ∈ ARYTM_2.REALplus ∧ x' ≠ ∅ ∧ x = TARSKI.pair ∅ x' := by
  rw [NUMBERS.def1, XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1] at hx
  rcases hx.1 with hRp | hNeg
  · exact Or.inl hRp
  · obtain ⟨a, b, ha, hb, hEq⟩ := (ZFMISC_1.def2 _ _ _).mp hNeg
    have ha0 : a = ∅ := (TARSKI.def1 _ _).mp ha
    rw [ha0] at hEq
    refine Or.inr ⟨b, hb, ?_, hEq⟩
    intro hb0; exact hx.2 (by rw [hEq, hb0])

/-! ## `isReal` and basic registrations (`Def1`) -/

/-- `XREAL_0:def 1` — `r is real`. -/
def isReal (r : TarskiSet.{u}) : Prop :=
  r ∈ NUMBERS.REAL

theorem def1 (r : TarskiSet.{u}) : isReal r ↔ r ∈ NUMBERS.REAL := Iff.rfl

/-- Registration: every `Element of REAL` is real. -/
theorem real_mem_isReal {r : TarskiSet.{u}} (hr : r ∈ NUMBERS.REAL) : isReal r := hr

/-- Registration: `-infty` is non real. -/
theorem negInfty_not_real : ¬ isReal (XXREAL_0.negInfty : TarskiSet.{u}) :=
  XXREAL_0.th11

/-- Registration: `+infty` is non real. -/
theorem posInfty_not_real : ¬ isReal (XXREAL_0.posInfty : TarskiSet.{u}) :=
  XXREAL_0.th8

/-- Registration: every natural number is real. -/
theorem natural_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : isReal n :=
  NUMBERS.NAT_sub_REAL _ ((ORDINAL1.def12 n).mp hn)

/-- Registration: every real number is complex. -/
theorem real_isComplex {r : TarskiSet.{u}} (hr : isReal r) : XCMPLX_0.isComplex r :=
  XCMPLX_0.real_isComplex hr

/-- Registration: existence of a real number. -/
theorem exists_real : ∃ r : TarskiSet.{u}, isReal r :=
  ⟨∅, zero_mem_REAL⟩

/-- Registration: every real number is ext-real. -/
theorem real_isExtReal {r : TarskiSet.{u}} (hr : isReal r) : XXREAL_0.isExtReal r :=
  XXREAL_0.real_isExtReal hr

/-- `XREAL_0:Lm1` — if `x` is real and `x = [*x1, x2*]`, then `x2 = 0 ∧ x = x1`. -/
theorem lm1 {x x1 x2 : TarskiSet.{u}}
    (hx : isReal x) (hx1 : x1 ∈ NUMBERS.REAL) (hx2 : x2 ∈ NUMBERS.REAL)
    (h : x = ARYTM_0.mkComplex x1 x2) : x2 = ∅ ∧ x = x1 := by
  have hx20 : x2 = ∅ := ARYTM_0.th24 hx1 hx2 (h ▸ hx)
  exact ⟨hx20, by rw [h, (ARYTM_0.def5 x1 x2).1 hx20]⟩

/-! ## Real closure of arithmetic operations -/

/-- Registration: `-x` is real. -/
theorem neg_isReal {x : TarskiSet.{u}} (hx : isReal x) : isReal (-ᶜ x) := by
  rw [XCMPLX_0.neg_real hx]; exact ARYTM_0.opp_mem_REAL hx

/-- Registration: `x"` is real. -/
theorem inv_isReal {x : TarskiSet.{u}} (hx : isReal x) : isReal (XCMPLX_0.inv x) := by
  rw [XCMPLX_0.inv_real hx]; exact ARYTM_0.inv_mem_REAL hx

/-- Registration: `x + y` is real. -/
theorem add_isReal {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    isReal (x +ᶜ y) := by
  rw [XCMPLX_0.add_real hx hy]; exact ARYTM_0.add_mem_REAL hx hy

/-- Registration: `x * y` is real. -/
theorem mul_isReal {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    isReal (x *ᶜ y) := by
  rw [XCMPLX_0.mul_real hx hy]; exact ARYTM_0.mul_mem_REAL hx hy

/-- Registration: `x - y` is real. -/
theorem sub_isReal {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    isReal (x -ᶜ y) :=
  add_isReal hx (neg_isReal hy)

/-- Registration: `x / y` is real. -/
theorem div_isReal {x y : TarskiSet.{u}} (hx : isReal x) (hy : isReal y) :
    isReal (x /ᶜ y) :=
  mul_isReal hx (inv_isReal hy)

/-- Registration: `min(r, s)` is real. -/
theorem min_isReal {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) :
    isReal (XXREAL_0.min r s) :=
  (XXREAL_0.th15 r s).elim (fun h => by rw [h]; exact hr) (fun h => by rw [h]; exact hs)

/-- Registration: `max(r, s)` is real. -/
theorem max_isReal {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) :
    isReal (XXREAL_0.max r s) :=
  (XXREAL_0.th16 r s).elim (fun h => by rw [h]; exact hr) (fun h => by rw [h]; exact hs)

/-! ## Key algebraic characterization of order on `REAL` -/

/-- For `r ∈ REAL`, `0 ≤ r ↔ r ∈ REAL+`. -/
theorem nonneg_iff_mem_REALplus {r : TarskiSet.{u}} (hr : isReal r) :
    ((∅ : TarskiSet.{u}) ≤ᵉ r) ↔ r ∈ ARYTM_2.REALplus := by
  rcases mem_REAL_cases hr with hrP | ⟨r', hr', _, rfl⟩
  · rw [XXREAL_0.le_pos_pos zero_mem_REALplus hrP]
    exact ⟨fun _ => hrP, fun _ => ARYTM_1.th6 zero_mem_REALplus hrP rfl⟩
  · exact ⟨fun h => False.elim (XXREAL_0.not_le_pos_neg zero_mem_REALplus hr' h),
           fun h => False.elim (pair_not_mem_REALplus r' h)⟩

/-- For `r, s ∈ REAL`, `r ≤ s ↔ s - r ∈ REAL+`. -/
theorem le_iff_sub_mem_REALplus {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) :
    (r ≤ᵉ s) ↔ ARYTM_0.add s (ARYTM_0.opp r) ∈ ARYTM_2.REALplus := by
  rcases mem_REAL_cases hr with hrP | ⟨r', hr', _, rfl⟩
  · rcases mem_REAL_cases hs with hsP | ⟨s', hs', _, rfl⟩
    · rw [XXREAL_0.le_pos_pos hrP hsP]
      by_cases hr0 : r = ∅
      · rw [hr0, ARYTM_0.opp_zero, ARYTM_0.th11 hs zero_mem_REAL rfl]
        exact ⟨fun _ => hsP, fun _ => ARYTM_1.th6 zero_mem_REALplus hsP rfl⟩
      · rw [ARYTM_0.opp_pos hrP hr0, ARYTM_0.add_pos_neg hsP hrP, ARYTM_1.def2]
        by_cases hle : r ≤ᵖ s
        · rw [ite_eq_left hle]
          exact ⟨fun _ => ARYTM_1.subPlus_mem_REALplus s r, fun _ => hle⟩
        · rw [ite_eq_right hle]
          exact ⟨fun h => False.elim (hle h),
                 fun h => False.elim (pair_not_mem_REALplus _ h)⟩
    · constructor
      · intro h; exact False.elim (XXREAL_0.not_le_pos_neg hrP hs' h)
      · intro h
        by_cases hr0 : r = ∅
        · rw [hr0, ARYTM_0.opp_zero, ARYTM_0.th11 hs zero_mem_REAL rfl] at h
          exact False.elim (pair_not_mem_REALplus s' h)
        · rw [ARYTM_0.opp_pos hrP hr0, ARYTM_0.add_neg_neg hs' hrP] at h
          exact False.elim (pair_not_mem_REALplus _ h)
  · rcases mem_REAL_cases hs with hsP | ⟨s', hs', _, rfl⟩
    · rw [ARYTM_0.opp_neg, ARYTM_0.add_pos_pos hsP hr']
      exact ⟨fun _ => ARYTM_2.add_mem_REALplus hsP hr',
             fun _ => XXREAL_0.le_neg_pos hr' hsP⟩
    · rw [XXREAL_0.le_neg_neg hr' hs', ARYTM_0.opp_neg, ARYTM_0.add_neg_pos hs' hr', ARYTM_1.def2]
      by_cases hle : s' ≤ᵖ r'
      · rw [ite_eq_left hle]
        exact ⟨fun _ => ARYTM_1.subPlus_mem_REALplus r' s', fun _ => hle⟩
      · rw [ite_eq_right hle]
        exact ⟨fun h => False.elim (hle h),
               fun h => False.elim (pair_not_mem_REALplus _ h)⟩

/-! ## Lemmas `Lm2`–`Lm20` -/

/-- `XREAL_0:Lm2` — case-wise sufficient condition for `r ≤ s`. -/
theorem lm2 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h : (r ∈ ARYTM_2.REALplus ∧ s ∈ ARYTM_2.REALplus ∧ r ≤ᵖ s) ∨
         (r ∈ ARYTM_0.negSet ∧ s ∈ ARYTM_0.negSet ∧
           ∃ x' y', x' ∈ ARYTM_2.REALplus ∧ y' ∈ ARYTM_2.REALplus ∧
             r = TARSKI.pair ∅ x' ∧ s = TARSKI.pair ∅ y' ∧ y' ≤ᵖ x') ∨
         (s ∈ ARYTM_2.REALplus ∧ r ∈ ARYTM_0.negSet)) :
    r ≤ᵉ s := by
  rcases h with ⟨hrP, hsP, hle⟩ | ⟨_, _, x', y', hx', hy', rfl, rfl, hle⟩ | ⟨hsP, hrN⟩
  · exact (XXREAL_0.le_pos_pos hrP hsP).mpr hle
  · exact (XXREAL_0.le_neg_neg hx' hy').mpr hle
  · obtain ⟨a, x', ha, hx', rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hrN
    have ha0 : a = ∅ := (TARSKI.def1 _ _).mp ha
    subst ha0
    exact XXREAL_0.le_neg_pos hx' hsP

/-- `XREAL_0:Lm3` — `{} ∈ {{}}`. -/
theorem lm3 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  ARYTM_0.lm1

/-- `XREAL_0:Lm4` — antisymmetry on `REAL`: `r ≤ s ∧ s ≤ r → r = s`. -/
theorem lm4 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (hrs : r ≤ᵉ s) (hsr : s ≤ᵉ r) : r = s :=
  XXREAL_0.th1 (real_isExtReal hr) (real_isExtReal hs) hrs hsr

/-- `XREAL_0:Lm5` — order-preservation of addition: `r ≤ s → r + t ≤ s + t`. -/
theorem lm5 {r s t : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) (ht : isReal t)
    (hrs : r ≤ᵉ s) : (r +ᶜ t) ≤ᵉ (s +ᶜ t) := by
  rw [XCMPLX_0.add_real hr ht, XCMPLX_0.add_real hs ht,
      le_iff_sub_mem_REALplus (ARYTM_0.add_mem_REAL hr ht) (ARYTM_0.add_mem_REAL hs ht)]
  have hsub := (le_iff_sub_mem_REALplus hr hs).mp hrs
  have hEq : ARYTM_0.add (ARYTM_0.add s t) (ARYTM_0.opp (ARYTM_0.add r t)) =
      ARYTM_0.add s (ARYTM_0.opp r) := by
    have hor := ARYTM_0.opp_mem_REAL hr
    have hot := ARYTM_0.opp_mem_REAL ht
    rw [ARYTM_0.th25 hr ht, ARYTM_0.add_comm hor hot,
        ← ARYTM_0.th23 hs ht (ARYTM_0.add_mem_REAL hot hor),
        ARYTM_0.th23 ht hot hor, ARYTM_0.def3 ht,
        ARYTM_0.add_comm zero_mem_REAL hor, ARYTM_0.th11 hor zero_mem_REAL rfl]
  rw [hEq]; exact hsub

/-- `XREAL_0:Lm6` — transitivity on `REAL`: `r ≤ s ∧ s ≤ t → r ≤ t`. -/
theorem lm6 {r s t : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) (ht : isReal t)
    (hrs : r ≤ᵉ s) (hst : s ≤ᵉ t) : r ≤ᵉ t :=
  XXREAL_0.th2 (real_isExtReal hr) (real_isExtReal hs) (real_isExtReal ht) hrs hst

/-- `XREAL_0:Lm7` — `0 ∉ [:{0}, REAL+:]`. -/
theorem lm7 : (∅ : TarskiSet.{u}) ∉ ARYTM_0.negSet := fun h => by
  have hm : (∅ : TarskiSet.{u}) ∈ (ARYTM_2.REALplus : TarskiSet.{u}) ∩ ARYTM_0.negSet :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨zero_mem_REALplus, h⟩
  rw [show ((ARYTM_2.REALplus : TarskiSet.{u}) ∩ ARYTM_0.negSet) = ∅ from ARYTM_0.th5] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

/-- `XREAL_0:Lm8` — `0 ≤ 1`. -/
theorem lm8 : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one :=
  (nonneg_iff_mem_REALplus one_mem_REAL).mpr one_mem_REALplus

/-- `XREAL_0:Lm9`–`Lm13` — `-1 < 0`. -/
theorem lm13 : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) <ᵉ ∅ := by
  have hneg1 : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) = TARSKI.pair ∅ FUNCT_3.one := by
    rw [XCMPLX_0.neg_real one_mem_REAL, ARYTM_0.opp_pos one_mem_REALplus zero_ne_one.symm]
  rw [hneg1]
  refine ⟨XXREAL_0.le_neg_pos one_mem_REALplus zero_mem_REALplus, ?_⟩
  intro h0
  exact pair_not_mem_REALplus FUNCT_3.one (by rw [h0]; exact zero_mem_REALplus)

/-- `XREAL_0:Lm14` — `r ≥ 0 ∧ s > 0 → r + s > 0`. -/
theorem lm14 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r) (hs0 : (∅ : TarskiSet.{u}) <ᵉ s) :
    (∅ : TarskiSet.{u}) <ᵉ (r +ᶜ s) := by
  have h1 : (∅ : TarskiSet.{u}) +ᶜ s ≤ᵉ r +ᶜ s := lm5 zero_mem_REAL hr hs hr0
  have h0s : (∅ : TarskiSet.{u}) +ᶜ s = s := by
    rw [XCMPLX_0.add_real zero_mem_REAL hs, ARYTM_0.add_comm zero_mem_REAL hs,
        ARYTM_0.th11 hs zero_mem_REAL rfl]
  rw [h0s] at h1
  refine ⟨XXREAL_0.th2 (real_isExtReal zero_mem_REAL) (real_isExtReal hs)
            (real_isExtReal (add_isReal hr hs)) hs0.1 h1, ?_⟩
  intro hEq
  exact hs0.2 (XXREAL_0.th1 (real_isExtReal zero_mem_REAL) (real_isExtReal hs)
    hs0.1 (hEq ▸ h1))

/-- `XREAL_0:Lm15` — `r ≤ 0 ∧ s < 0 → r + s < 0`. -/
theorem lm15 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (hr0 : r ≤ᵉ ∅) (hs0 : s <ᵉ ∅) :
    (r +ᶜ s) <ᵉ ∅ := by
  have h1 : r +ᶜ s ≤ᵉ (∅ : TarskiSet.{u}) +ᶜ s := lm5 hr zero_mem_REAL hs hr0
  have h0s : (∅ : TarskiSet.{u}) +ᶜ s = s := by
    rw [XCMPLX_0.add_real zero_mem_REAL hs, ARYTM_0.add_comm zero_mem_REAL hs,
        ARYTM_0.th11 hs zero_mem_REAL rfl]
  rw [h0s] at h1
  refine ⟨XXREAL_0.th2 (real_isExtReal (add_isReal hr hs)) (real_isExtReal hs)
            (real_isExtReal zero_mem_REAL) h1 hs0.1, ?_⟩
  intro hEq
  exact hs0.2 (XXREAL_0.th1 (real_isExtReal hs) (real_isExtReal zero_mem_REAL)
    hs0.1 (hEq ▸ h1))

/-- `XREAL_0:Lm16` — `r ≤ s ∧ 0 ≤ t → r * t ≤ s * t`. -/
theorem lm16 {r s t : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) (ht : isReal t)
    (hrs : r ≤ᵉ s) (ht0 : (∅ : TarskiSet.{u}) ≤ᵉ t) :
    (r *ᶜ t) ≤ᵉ (s *ᶜ t) := by
  rw [XCMPLX_0.mul_real hr ht, XCMPLX_0.mul_real hs ht,
      le_iff_sub_mem_REALplus (ARYTM_0.mul_mem_REAL hr ht) (ARYTM_0.mul_mem_REAL hs ht)]
  have hsr : ARYTM_0.add s (ARYTM_0.opp r) ∈ ARYTM_2.REALplus :=
    (le_iff_sub_mem_REALplus hr hs).mp hrs
  have htP : t ∈ ARYTM_2.REALplus := (nonneg_iff_mem_REALplus ht).mp ht0
  have hEq : ARYTM_0.add (ARYTM_0.mul s t) (ARYTM_0.opp (ARYTM_0.mul r t)) =
      ARYTM_0.mul t (ARYTM_0.add s (ARYTM_0.opp r)) := by
    rw [ARYTM_0.th14 ht hs (ARYTM_0.opp_mem_REAL hr),
        ARYTM_0.mul_comm ht hs,
        ARYTM_0.mul_comm ht (ARYTM_0.opp_mem_REAL hr),
        ARYTM_0.th15 hr ht]
  rw [hEq, ARYTM_0.mul_pos_pos htP hsr]
  exact ARYTM_2.mul_mem_REALplus htP hsr

/-- `XREAL_0:Lm17` — `r > 0 ∧ s > 0 → r * s > 0`. -/
theorem lm17 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) (hs0 : (∅ : TarskiSet.{u}) <ᵉ s) :
    (∅ : TarskiSet.{u}) <ᵉ (r *ᶜ s) := by
  have hle : (∅ : TarskiSet.{u}) *ᶜ s ≤ᵉ r *ᶜ s := lm16 zero_mem_REAL hr hs hr0.1 hs0.1
  have h0s : (∅ : TarskiSet.{u}) *ᶜ s = ∅ := by
    rw [XCMPLX_0.mul_real zero_mem_REAL hs, ARYTM_0.mul_zero_left hs]
  rw [h0s] at hle
  refine ⟨hle, fun hEq => ?_⟩
  exact XCMPLX_0.mul_nonzero (real_isComplex hr) (real_isComplex hs)
    (fun h => hr0.2 h.symm) (fun h => hs0.2 h.symm) hEq.symm

/-- `XREAL_0:Lm18` — `r > 0 ∧ s < 0 → r * s < 0`. -/
theorem lm18 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (hr0 : (∅ : TarskiSet.{u}) <ᵉ r) (hs0 : s <ᵉ ∅) :
    (r *ᶜ s) <ᵉ ∅ := by
  have hle : s *ᶜ r ≤ᵉ (∅ : TarskiSet.{u}) *ᶜ r := lm16 hs zero_mem_REAL hr hs0.1 hr0.1
  have h0r : (∅ : TarskiSet.{u}) *ᶜ r = ∅ := by
    rw [XCMPLX_0.mul_real zero_mem_REAL hr, ARYTM_0.mul_zero_left hr]
  rw [h0r, XCMPLX_0.mul_comm (real_isComplex hs) (real_isComplex hr)] at hle
  refine ⟨hle, fun hEq => ?_⟩
  exact XCMPLX_0.mul_nonzero (real_isComplex hr) (real_isComplex hs)
    (fun h => hr0.2 h.symm) hs0.2 hEq

/-- `XREAL_0:Lm19` — `s ≤ t → -t ≤ -s`. -/
theorem lm19 {s t : TarskiSet.{u}} (hs : isReal s) (ht : isReal t)
    (hst : s ≤ᵉ t) : (-ᶜ t) ≤ᵉ (-ᶜ s) := by
  rw [XCMPLX_0.neg_real ht, XCMPLX_0.neg_real hs,
      le_iff_sub_mem_REALplus (ARYTM_0.opp_mem_REAL ht) (ARYTM_0.opp_mem_REAL hs),
      ARYTM_0.opp_involutive ht, ARYTM_0.add_comm (ARYTM_0.opp_mem_REAL hs) ht]
  exact (le_iff_sub_mem_REALplus hs ht).mp hst

/-- `XREAL_0:Lm20` — `r ≤ 0 ∧ s ≥ 0 → r * s ≤ 0`. -/
theorem lm20 {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (hr0 : r ≤ᵉ ∅) (hs0 : (∅ : TarskiSet.{u}) ≤ᵉ s) :
    (r *ᶜ s) ≤ᵉ ∅ := by
  have hle : r *ᶜ s ≤ᵉ (∅ : TarskiSet.{u}) *ᶜ s := lm16 hr zero_mem_REAL hs hr0 hs0
  have h0s : (∅ : TarskiSet.{u}) *ᶜ s = ∅ := by
    rw [XCMPLX_0.mul_real zero_mem_REAL hs, ARYTM_0.mul_zero_left hs]
  rwa [h0s] at hle

/-! ## Sign-preservation cluster registrations -/

theorem exists_positive_real : ∃ r : TarskiSet.{u}, isReal r ∧ XXREAL_0.isPositive r :=
  ⟨FUNCT_3.one, one_mem_REAL, ⟨lm8, zero_ne_one⟩⟩

theorem exists_negative_real : ∃ r : TarskiSet.{u}, isReal r ∧ XXREAL_0.isNegative r :=
  ⟨-ᶜ FUNCT_3.one, neg_isReal one_mem_REAL, lm13⟩

theorem exists_zero_real : ∃ r : TarskiSet.{u}, isReal r ∧ XXREAL_0.isZero r :=
  ⟨∅, zero_mem_REAL, rfl⟩

private theorem nonneg_iff_le {r : TarskiSet.{u}} (hr : isReal r) :
    (¬ XXREAL_0.isNegative r) ↔ ((∅ : TarskiSet.{u}) ≤ᵉ r) := by
  constructor
  · intro hnn
    by_cases h0 : r = ∅
    · rw [h0]; exact XXREAL_0.le_refl (real_isExtReal zero_mem_REAL)
    · exact (XXREAL_0.nonneg_nonzero_positive (real_isExtReal hr) hnn h0).1
  · intro hle hneg
    exact hneg.2 (XXREAL_0.th1 (real_isExtReal hr) (real_isExtReal zero_mem_REAL) hneg.1 hle)

private theorem nonpos_iff_le {r : TarskiSet.{u}} (hr : isReal r) :
    (¬ XXREAL_0.isPositive r) ↔ (r ≤ᵉ ∅) := by
  constructor
  · intro hnp
    by_cases h0 : r = ∅
    · rw [h0]; exact XXREAL_0.le_refl (real_isExtReal zero_mem_REAL)
    · exact (XXREAL_0.nonpos_nonzero_negative (real_isExtReal hr) hnp h0).1
  · intro hle hpos
    exact hpos.2 (XXREAL_0.th1 (real_isExtReal zero_mem_REAL) (real_isExtReal hr) hpos.1 hle)

private theorem neg_zero : (-ᶜ (∅ : TarskiSet.{u})) = ∅ := by
  rw [XCMPLX_0.neg_real zero_mem_REAL, ARYTM_0.opp_zero]

/-- Registration: non-negative + non-negative is non-negative. -/
theorem add_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isNegative s) :
    ¬ XXREAL_0.isNegative (r +ᶜ s) := by
  rw [nonneg_iff_le (add_isReal hr hs)]
  rw [nonneg_iff_le hr] at h1
  rw [nonneg_iff_le hs] at h2
  have h3 := lm5 zero_mem_REAL hr hs h1
  have h0s : (∅ : TarskiSet.{u}) +ᶜ s = s := by
    rw [XCMPLX_0.add_real zero_mem_REAL hs, ARYTM_0.add_comm zero_mem_REAL hs,
        ARYTM_0.th11 hs zero_mem_REAL rfl]
  rw [h0s] at h3
  exact lm6 zero_mem_REAL hs (add_isReal hr hs) h2 h3

/-- Registration: non-positive + non-positive is non-positive. -/
theorem add_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isPositive s) :
    ¬ XXREAL_0.isPositive (r +ᶜ s) := by
  rw [nonpos_iff_le (add_isReal hr hs)]
  rw [nonpos_iff_le hr] at h1
  rw [nonpos_iff_le hs] at h2
  have h3 := lm5 hr zero_mem_REAL hs h1
  have h0s : (∅ : TarskiSet.{u}) +ᶜ s = s := by
    rw [XCMPLX_0.add_real zero_mem_REAL hs, ARYTM_0.add_comm zero_mem_REAL hs,
        ARYTM_0.th11 hs zero_mem_REAL rfl]
  rw [h0s] at h3
  exact lm6 (add_isReal hr hs) hs zero_mem_REAL h3 h2

/-- Registration: positive + non-negative is positive. -/
theorem add_pos_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isNegative s) :
    XXREAL_0.isPositive (r +ᶜ s) := by
  rw [XCMPLX_0.add_comm (real_isComplex hr) (real_isComplex hs)]
  exact lm14 hs hr ((nonneg_iff_le hs).mp h2) h1

/-- Registration: non-negative + positive is positive. -/
theorem add_nonneg_pos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : XXREAL_0.isPositive s) :
    XXREAL_0.isPositive (r +ᶜ s) :=
  lm14 hr hs ((nonneg_iff_le hr).mp h1) h2

/-- Registration: negative + non-positive is negative. -/
theorem add_neg_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isPositive s) :
    XXREAL_0.isNegative (r +ᶜ s) := by
  rw [XCMPLX_0.add_comm (real_isComplex hr) (real_isComplex hs)]
  exact lm15 hs hr ((nonpos_iff_le hs).mp h2) h1

/-- Registration: non-positive + negative is negative. -/
theorem add_nonpos_neg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : XXREAL_0.isNegative s) :
    XXREAL_0.isNegative (r +ᶜ s) :=
  lm15 hr hs ((nonpos_iff_le hr).mp h1) h2

/-- Registration: `-r` is non-negative when `r` is non-positive. -/
theorem neg_nonneg_of_nonpos {r : TarskiSet.{u}} (hr : isReal r)
    (h : ¬ XXREAL_0.isPositive r) : ¬ XXREAL_0.isNegative (-ᶜ r) := by
  rw [nonneg_iff_le (neg_isReal hr)]
  have h1 := lm19 hr zero_mem_REAL ((nonpos_iff_le hr).mp h)
  rwa [neg_zero] at h1

/-- Registration: `-r` is non-positive when `r` is non-negative. -/
theorem neg_nonpos_of_nonneg {r : TarskiSet.{u}} (hr : isReal r)
    (h : ¬ XXREAL_0.isNegative r) : ¬ XXREAL_0.isPositive (-ᶜ r) := by
  rw [nonpos_iff_le (neg_isReal hr)]
  have h1 := lm19 zero_mem_REAL hr ((nonneg_iff_le hr).mp h)
  rwa [neg_zero] at h1

/-- Registration: non-negative - non-positive is non-negative. -/
theorem sub_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isPositive s) :
    ¬ XXREAL_0.isNegative (r -ᶜ s) :=
  add_nonneg hr (neg_isReal hs) h1 (neg_nonneg_of_nonpos hs h2)

/-- Registration: non-positive - non-negative is non-positive. -/
theorem sub_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isNegative s) :
    ¬ XXREAL_0.isPositive (r -ᶜ s) :=
  add_nonpos hr (neg_isReal hs) h1 (neg_nonpos_of_nonneg hs h2)

/-- Registration: positive - non-positive is positive. -/
theorem sub_pos_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isPositive s) :
    XXREAL_0.isPositive (r -ᶜ s) :=
  add_pos_nonneg hr (neg_isReal hs) h1 (neg_nonneg_of_nonpos hs h2)

/-- Registration: non-positive - positive is negative. -/
theorem sub_nonpos_pos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : XXREAL_0.isPositive s) :
    XXREAL_0.isNegative (r -ᶜ s) :=
  add_nonpos_neg hr (neg_isReal hs) h1
    (XXREAL_0.nonpos_nonzero_negative (real_isExtReal (neg_isReal hs))
      (neg_nonpos_of_nonneg hs (XXREAL_0.positive_not_negative (real_isExtReal hs) h2))
      (XCMPLX_0.neg_nonzero (real_isComplex hs) (XXREAL_0.positive_not_zero h2)))

/-- Registration: negative - non-negative is negative. -/
theorem sub_neg_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isNegative s) :
    XXREAL_0.isNegative (r -ᶜ s) :=
  add_neg_nonpos hr (neg_isReal hs) h1 (neg_nonpos_of_nonneg hs h2)

/-- Registration: non-negative - negative is positive. -/
theorem sub_nonneg_neg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : XXREAL_0.isNegative s) :
    XXREAL_0.isPositive (r -ᶜ s) :=
  add_nonneg_pos hr (neg_isReal hs) h1
    (XXREAL_0.nonneg_nonzero_positive (real_isExtReal (neg_isReal hs))
      (neg_nonneg_of_nonpos hs (XXREAL_0.negative_not_positive (real_isExtReal hs) h2))
      (XCMPLX_0.neg_nonzero (real_isComplex hs) (XXREAL_0.negative_not_zero h2)))

/-- Registration: non-positive * non-negative is non-positive. -/
theorem mul_nonpos_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isNegative s) :
    ¬ XXREAL_0.isPositive (r *ᶜ s) :=
  (nonpos_iff_le (mul_isReal hr hs)).mpr
    (lm20 hr hs ((nonpos_iff_le hr).mp h1) ((nonneg_iff_le hs).mp h2))

/-- Registration: non-negative * non-positive is non-positive. -/
theorem mul_nonneg_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isPositive s) :
    ¬ XXREAL_0.isPositive (r *ᶜ s) := by
  rw [XCMPLX_0.mul_comm (real_isComplex hr) (real_isComplex hs)]
  exact mul_nonpos_nonneg hs hr h2 h1

/-- Registration: non-negative * non-negative is non-negative. -/
theorem mul_nonneg_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isNegative s) :
    ¬ XXREAL_0.isNegative (r *ᶜ s) := by
  rw [nonneg_iff_le (mul_isReal hr hs), XCMPLX_0.mul_real hr hs]
  have hrP := (nonneg_iff_mem_REALplus hr).mp ((nonneg_iff_le hr).mp h1)
  have hsP := (nonneg_iff_mem_REALplus hs).mp ((nonneg_iff_le hs).mp h2)
  rw [ARYTM_0.mul_pos_pos hrP hsP]
  exact (nonneg_iff_mem_REALplus (ARYTM_0.th1 _ (ARYTM_2.mul_mem_REALplus hrP hsP))).mpr
    (ARYTM_2.mul_mem_REALplus hrP hsP)

/-- Registration: non-positive * non-positive is non-negative. -/
theorem mul_nonpos_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isPositive s) :
    ¬ XXREAL_0.isNegative (r *ᶜ s) := by
  have hEq : (-ᶜ r) *ᶜ (-ᶜ s) = r *ᶜ s := by
    rw [XCMPLX_0.neg_real hr, XCMPLX_0.neg_real hs,
        XCMPLX_0.mul_real (ARYTM_0.opp_mem_REAL hr) (ARYTM_0.opp_mem_REAL hs),
        XCMPLX_0.mul_real hr hs,
        ARYTM_0.th15 hr (ARYTM_0.opp_mem_REAL hs),
        ARYTM_0.mul_comm hr (ARYTM_0.opp_mem_REAL hs),
        ARYTM_0.th15 hs hr, ARYTM_0.opp_involutive (ARYTM_0.mul_mem_REAL hs hr),
        ARYTM_0.mul_comm hs hr]
  rw [← hEq]
  exact mul_nonneg_nonneg (neg_isReal hr) (neg_isReal hs)
    (neg_nonneg_of_nonpos hr h1) (neg_nonneg_of_nonpos hs h2)

/-- Registration: `r"` is positive when `r` is positive. -/
theorem inv_positive {r : TarskiSet.{u}} (hr : isReal r) (h : XXREAL_0.isPositive r) :
    XXREAL_0.isPositive (XCMPLX_0.inv r) := by
  have hiR := inv_isReal hr
  have hi0 : ¬ XCMPLX_0.isZero (XCMPLX_0.inv r) :=
    XCMPLX_0.inv_nonzero (real_isComplex hr) (XXREAL_0.positive_not_zero h)
  refine XXREAL_0.nonneg_nonzero_positive (real_isExtReal hiR) ?_ hi0
  intro hneg
  have h1 := lm18 hr hiR h hneg
  rw [(XCMPLX_0.def7 (real_isComplex hr)).1 (XXREAL_0.positive_not_zero h)] at h1
  exact zero_ne_one (XXREAL_0.th1 (real_isExtReal zero_mem_REAL) (real_isExtReal one_mem_REAL) lm8 h1.1)

/-- Registration: `r"` is negative when `r` is negative. -/
theorem inv_negative {r : TarskiSet.{u}} (hr : isReal r) (h : XXREAL_0.isNegative r) :
    XXREAL_0.isNegative (XCMPLX_0.inv r) := by
  have hiR := inv_isReal hr
  have hi0 : ¬ XCMPLX_0.isZero (XCMPLX_0.inv r) :=
    XCMPLX_0.inv_nonzero (real_isComplex hr) (XXREAL_0.negative_not_zero h)
  refine XXREAL_0.nonpos_nonzero_negative (real_isExtReal hiR) ?_ hi0
  intro hpos
  have h1 := lm18 hiR hr hpos h
  rw [XCMPLX_0.mul_comm (real_isComplex hiR) (real_isComplex hr),
      (XCMPLX_0.def7 (real_isComplex hr)).1 (XXREAL_0.negative_not_zero h)] at h1
  exact zero_ne_one (XXREAL_0.th1 (real_isExtReal zero_mem_REAL) (real_isExtReal one_mem_REAL) lm8 h1.1)

/-- Registration: `r"` is non-positive when `r` is non-positive. -/
theorem inv_nonpos {r : TarskiSet.{u}} (hr : isReal r) (h : ¬ XXREAL_0.isPositive r) :
    ¬ XXREAL_0.isPositive (XCMPLX_0.inv r) := by
  by_cases h0 : r = ∅
  · rw [h0, XCMPLX_0.inv_zero]; exact XXREAL_0.zero_not_positive rfl
  · exact XXREAL_0.negative_not_positive (real_isExtReal (inv_isReal hr))
      (inv_negative hr (XXREAL_0.nonpos_nonzero_negative (real_isExtReal hr) h h0))

/-- Registration: `r"` is non-negative when `r` is non-negative. -/
theorem inv_nonneg {r : TarskiSet.{u}} (hr : isReal r) (h : ¬ XXREAL_0.isNegative r) :
    ¬ XXREAL_0.isNegative (XCMPLX_0.inv r) := by
  by_cases h0 : r = ∅
  · rw [h0, XCMPLX_0.inv_zero]; exact XXREAL_0.zero_not_negative rfl
  · exact XXREAL_0.positive_not_negative (real_isExtReal (inv_isReal hr))
      (inv_positive hr (XXREAL_0.nonneg_nonzero_positive (real_isExtReal hr) h h0))

/-- Registration: non-positive / non-negative is non-positive. -/
theorem div_nonpos_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isNegative s) :
    ¬ XXREAL_0.isPositive (r /ᶜ s) :=
  mul_nonpos_nonneg hr (inv_isReal hs) h1 (inv_nonneg hs h2)

/-- Registration: non-negative / non-positive is non-positive. -/
theorem div_nonneg_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isPositive s) :
    ¬ XXREAL_0.isPositive (r /ᶜ s) :=
  mul_nonneg_nonpos hr (inv_isReal hs) h1 (inv_nonpos hs h2)

/-- Registration: non-negative / non-negative is non-negative. -/
theorem div_nonneg_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isNegative r) (h2 : ¬ XXREAL_0.isNegative s) :
    ¬ XXREAL_0.isNegative (r /ᶜ s) :=
  mul_nonneg_nonneg hr (inv_isReal hs) h1 (inv_nonneg hs h2)

/-- Registration: non-positive / non-positive is non-negative. -/
theorem div_nonpos_nonpos {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s)
    (h1 : ¬ XXREAL_0.isPositive r) (h2 : ¬ XXREAL_0.isPositive s) :
    ¬ XXREAL_0.isNegative (r /ᶜ s) :=
  mul_nonpos_nonpos hr (inv_isReal hs) h1 (inv_nonpos hs h2)

/-! ## Truncated real difference `r -' s` (`Def2`) -/

/-- `XREAL_0:def 2` — `r -' s = if 0 ≤ r - s then r - s else 0`. -/
noncomputable def subPlus (r s : TarskiSet.{u}) : TarskiSet.{u} :=
  if (∅ : TarskiSet.{u}) ≤ᵉ (r -ᶜ s) then r -ᶜ s else ∅

theorem def2 (r s : TarskiSet.{u}) :
    subPlus r s = if (∅ : TarskiSet.{u}) ≤ᵉ (r -ᶜ s) then r -ᶜ s else ∅ := rfl

/-- Registration: `r -' s` is real. -/
theorem subPlus_isReal {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) :
    isReal (subPlus r s) := by
  unfold subPlus; by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ (r -ᶜ s)
  · rw [ite_eq_left h]; exact sub_isReal hr hs
  · rw [ite_eq_right h]; exact zero_mem_REAL

/-- Registration: `r -' s` is non-negative. -/
theorem subPlus_nonneg {r s : TarskiSet.{u}} (hr : isReal r) (hs : isReal s) :
    ¬ XXREAL_0.isNegative (subPlus r s) := by
  unfold subPlus; by_cases h : (∅ : TarskiSet.{u}) ≤ᵉ (r -ᶜ s)
  · rw [ite_eq_left h]; exact (nonneg_iff_le (sub_isReal hr hs)).mpr h
  · rw [ite_eq_right h]; exact XXREAL_0.zero_not_negative rfl

end XREAL_0
