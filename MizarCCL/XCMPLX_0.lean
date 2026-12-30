/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/xcmplx_0.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_4
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0

/-!
# Complex Numbers - Basic Definitions

1–1 Lean rendering of Mizar article `XCMPLX_0`
(`vendor/mml/xcmplx_0.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 48 in `mizarccl_translation_order.yaml`).

Covers:
- All 9 definitions (`def1`–`def9`: imaginary unit `i`, `isComplex`,
  `isZero`, `add`, `mul`, `neg`, `inv`, `sub`, `div`),
  all 4 lemmas (`lm1`–`lm4`), and all cluster registrations (closure,
  sethood, non-zero preservation, and inclusions from `NAT` and `REAL`);
- Zero theorems (the Mizar article contains only definitions, lemmas, and
  registrations; no canceled slots).
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace XCMPLX_0

local infixl:65 " +ʳ " => ARYTM_0.add
local infixl:70 " *ʳ " => ARYTM_0.mul
local prefix:75 " -ʳ " => ARYTM_0.opp

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.1

private theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  ARYTM_0.th1 _ ARYTM_2.th20.{u, u}.2

private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have h1 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
    rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h1
  exact (XBOOLE_0.empty_iff _).mp h1

private theorem add_four_rearrange {a b c d : TarskiSet.{u}}
    (ha : a ∈ NUMBERS.REAL) (hb : b ∈ NUMBERS.REAL)
    (hc : c ∈ NUMBERS.REAL) (hd : d ∈ NUMBERS.REAL) :
    (a +ʳ b) +ʳ (c +ʳ d) = (a +ʳ d) +ʳ (b +ʳ c) := by
  rw [← ARYTM_0.th23 ha hb (ARYTM_0.add_mem_REAL hc hd),
      ← ARYTM_0.th23 ha hd (ARYTM_0.add_mem_REAL hb hc)]
  congr 1
  rw [ARYTM_0.add_comm hc hd, ARYTM_0.th23 hb hd hc, ARYTM_0.add_comm hb hd,
      ← ARYTM_0.th23 hd hb hc]

/-! ## Imaginary unit and complex attribute (`Def1`–`Def3`) -/

/-- `XCMPLX_0:def 1` — the imaginary unit `<i> = (0, 1) --> (0, 1)`. -/
noncomputable def i : TarskiSet.{u} :=
  FUNCT_4.pairMapsTo ∅ FUNCT_3.one ∅ FUNCT_3.one

theorem def1 : (i : TarskiSet.{u}) = FUNCT_4.pairMapsTo ∅ FUNCT_3.one ∅ FUNCT_3.one := rfl

/-- `XCMPLX_0:def 2` — `c is complex`. -/
def isComplex (c : TarskiSet.{u}) : Prop :=
  c ∈ NUMBERS.COMPLEX

theorem def2 (c : TarskiSet.{u}) : isComplex c ↔ c ∈ NUMBERS.COMPLEX := Iff.rfl

/-- Registration: `<i>` is complex. -/
theorem i_isComplex : isComplex (i : TarskiSet.{u}) := by
  have h : (i : TarskiSet.{u}) = ARYTM_0.mkComplex ∅ FUNCT_3.one :=
    ((ARYTM_0.def5 ∅ FUNCT_3.one).2 zero_ne_one.symm).symm
  rw [def2, h]
  exact ARYTM_0.mkComplex_mem_COMPLEX zero_mem_REAL one_mem_REAL

/-- Registration: existence of a complex number. -/
theorem exists_complex : ∃ c : TarskiSet.{u}, isComplex c :=
  ⟨i, i_isComplex⟩

/-- Registration: sethood of complex numbers. -/
theorem sethood_complex : ∃ X : TarskiSet.{u}, ∀ c : TarskiSet.{u}, isComplex c → c ∈ X :=
  ⟨NUMBERS.COMPLEX, fun _ hc => hc⟩

/-- `XCMPLX_0:def 3` — `x is zero` (synonym for `x is empty`, redefined as `x = 0`). -/
def isZero (x : TarskiSet.{u}) : Prop :=
  x = ∅

theorem def3 (x : TarskiSet.{u}) : isZero x ↔ x = ∅ := Iff.rfl

theorem isZero_iff_isEmpty (x : TarskiSet.{u}) : isZero x ↔ XBOOLE_0.isEmpty x :=
  ⟨fun h => by rw [h]; rintro ⟨a, ha⟩; exact (XBOOLE_0.empty_iff a).mp ha,
   fun h => TARSKI.th1 fun a =>
     ⟨fun ha => False.elim (h ⟨a, ha⟩), fun ha => False.elim ((XBOOLE_0.empty_iff a).mp ha)⟩⟩

/-! ## Real and imaginary coordinate projections -/

/-- Real part of a complex number `c`. -/
noncomputable def re (c : TarskiSet.{u}) : TarskiSet.{u} :=
  if c ∈ NUMBERS.REAL then c else FUNCT_1.apply c ∅

/-- Imaginary part of a complex number `c`. -/
noncomputable def im (c : TarskiSet.{u}) : TarskiSet.{u} :=
  if c ∈ NUMBERS.REAL then ∅ else FUNCT_1.apply c FUNCT_3.one

theorem re_mkComplex {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    re (ARYTM_0.mkComplex x y) = x := by
  unfold re
  by_cases hy0 : y = ∅
  · rw [(ARYTM_0.def5 x y).1 hy0, ite_eq_left hx]
  · rw [(ARYTM_0.def5 x y).2 hy0, ite_eq_right (ARYTM_0.th8 hx hy),
        (FUNCT_4.th63 ∅ FUNCT_3.one x y).1 zero_ne_one]

theorem im_mkComplex {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    im (ARYTM_0.mkComplex x y) = y := by
  unfold im
  by_cases hy0 : y = ∅
  · rw [(ARYTM_0.def5 x y).1 hy0, ite_eq_left hx, hy0]
  · rw [(ARYTM_0.def5 x y).2 hy0, ite_eq_right (ARYTM_0.th8 hx hy),
        (FUNCT_4.th63 ∅ FUNCT_3.one x y).2]

theorem re_mem_REAL {c : TarskiSet.{u}} (hc : isComplex c) : re c ∈ NUMBERS.REAL := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hc
  rw [re_mkComplex hr hs]; exact hr

theorem im_mem_REAL {c : TarskiSet.{u}} (hc : isComplex c) : im c ∈ NUMBERS.REAL := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hc
  rw [im_mkComplex hr hs]; exact hs

theorem mkComplex_re_im {c : TarskiSet.{u}} (hc : isComplex c) :
    ARYTM_0.mkComplex (re c) (im c) = c := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hc
  rw [re_mkComplex hr hs, im_mkComplex hr hs]

theorem re_of_real {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) : re x = x := by
  unfold re; rw [ite_eq_left hx]

theorem im_of_real {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) : im x = ∅ := by
  unfold im; rw [ite_eq_left hx]

/-! ## Lemmas `Lm1`–`Lm2` -/

/-- `XCMPLX_0:Lm1` — `0 = [*0, 0*]`. -/
theorem lm1 : (∅ : TarskiSet.{u}) = ARYTM_0.mkComplex ∅ ∅ :=
  ((ARYTM_0.def5 ∅ ∅).1 rfl).symm

/-- `XCMPLX_0:Lm2` — uniqueness of additive inverse on `REAL`. -/
theorem lm2 {x y z : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) (hz : z ∈ NUMBERS.REAL)
    (h1 : x +ʳ y = ∅) (h2 : x +ʳ z = ∅) : y = z :=
  (ARYTM_0.opp_uniq hx hy h1).trans (ARYTM_0.opp_uniq hx hz h2).symm

/-! ## Complex addition and multiplication (`Def4`–`Def5`) -/

/-- `XCMPLX_0:def 4` — complex addition `x + y`. -/
noncomputable def add (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  ARYTM_0.mkComplex (re x +ʳ re y) (im x +ʳ im y)

theorem add_mkComplex {x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ NUMBERS.REAL) (hx2 : x2 ∈ NUMBERS.REAL)
    (hy1 : y1 ∈ NUMBERS.REAL) (hy2 : y2 ∈ NUMBERS.REAL) :
    add (ARYTM_0.mkComplex x1 x2) (ARYTM_0.mkComplex y1 y2) =
      ARYTM_0.mkComplex (x1 +ʳ y1) (x2 +ʳ y2) := by
  unfold add
  rw [re_mkComplex hx1 hx2, im_mkComplex hx1 hx2,
      re_mkComplex hy1 hy2, im_mkComplex hy1 hy2]

/-- `XCMPLX_0:def 4` characterization. -/
theorem def4 {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    ∃ x1 x2 y1 y2 : TarskiSet.{u},
      x1 ∈ NUMBERS.REAL ∧ x2 ∈ NUMBERS.REAL ∧ y1 ∈ NUMBERS.REAL ∧ y2 ∈ NUMBERS.REAL ∧
      x = ARYTM_0.mkComplex x1 x2 ∧ y = ARYTM_0.mkComplex y1 y2 ∧
      add x y = ARYTM_0.mkComplex (x1 +ʳ y1) (x2 +ʳ y2) :=
  ⟨re x, im x, re y, im y, re_mem_REAL hx, im_mem_REAL hx, re_mem_REAL hy, im_mem_REAL hy,
    (mkComplex_re_im hx).symm, (mkComplex_re_im hy).symm, rfl⟩

/-- Registration: `x + y` is complex. -/
theorem add_isComplex {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    isComplex (add x y) :=
  ARYTM_0.mkComplex_mem_COMPLEX
    (ARYTM_0.add_mem_REAL (re_mem_REAL hx) (re_mem_REAL hy))
    (ARYTM_0.add_mem_REAL (im_mem_REAL hx) (im_mem_REAL hy))

/-- Commutativity of complex addition (`XCMPLX_0:def 4` commutativity). -/
theorem add_comm {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    add x y = add y x := by
  unfold add
  rw [ARYTM_0.add_comm (re_mem_REAL hx) (re_mem_REAL hy),
      ARYTM_0.add_comm (im_mem_REAL hx) (im_mem_REAL hy)]

/-- `XCMPLX_0:def 5` — complex multiplication `x * y`. -/
noncomputable def mul (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  ARYTM_0.mkComplex
    ((re x *ʳ re y) +ʳ (-ʳ (im x *ʳ im y)))
    ((re x *ʳ im y) +ʳ (im x *ʳ re y))

theorem mul_mkComplex {x1 x2 y1 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ NUMBERS.REAL) (hx2 : x2 ∈ NUMBERS.REAL)
    (hy1 : y1 ∈ NUMBERS.REAL) (hy2 : y2 ∈ NUMBERS.REAL) :
    mul (ARYTM_0.mkComplex x1 x2) (ARYTM_0.mkComplex y1 y2) =
      ARYTM_0.mkComplex
        ((x1 *ʳ y1) +ʳ (-ʳ (x2 *ʳ y2)))
        ((x1 *ʳ y2) +ʳ (x2 *ʳ y1)) := by
  unfold mul
  rw [re_mkComplex hx1 hx2, im_mkComplex hx1 hx2,
      re_mkComplex hy1 hy2, im_mkComplex hy1 hy2]

/-- `XCMPLX_0:def 5` characterization. -/
theorem def5 {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    ∃ x1 x2 y1 y2 : TarskiSet.{u},
      x1 ∈ NUMBERS.REAL ∧ x2 ∈ NUMBERS.REAL ∧ y1 ∈ NUMBERS.REAL ∧ y2 ∈ NUMBERS.REAL ∧
      x = ARYTM_0.mkComplex x1 x2 ∧ y = ARYTM_0.mkComplex y1 y2 ∧
      mul x y = ARYTM_0.mkComplex
        ((x1 *ʳ y1) +ʳ (-ʳ (x2 *ʳ y2)))
        ((x1 *ʳ y2) +ʳ (x2 *ʳ y1)) :=
  ⟨re x, im x, re y, im y, re_mem_REAL hx, im_mem_REAL hx, re_mem_REAL hy, im_mem_REAL hy,
    (mkComplex_re_im hx).symm, (mkComplex_re_im hy).symm, rfl⟩

/-- Registration: `x * y` is complex. -/
theorem mul_isComplex {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    isComplex (mul x y) :=
  ARYTM_0.mkComplex_mem_COMPLEX
    (ARYTM_0.add_mem_REAL
      (ARYTM_0.mul_mem_REAL (re_mem_REAL hx) (re_mem_REAL hy))
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL (im_mem_REAL hx) (im_mem_REAL hy))))
    (ARYTM_0.add_mem_REAL
      (ARYTM_0.mul_mem_REAL (re_mem_REAL hx) (im_mem_REAL hy))
      (ARYTM_0.mul_mem_REAL (im_mem_REAL hx) (re_mem_REAL hy)))

/-- Commutativity of complex multiplication (`XCMPLX_0:def 5` commutativity). -/
theorem mul_comm {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    mul x y = mul y x := by
  unfold mul
  rw [ARYTM_0.mul_comm (re_mem_REAL hx) (re_mem_REAL hy),
      ARYTM_0.mul_comm (im_mem_REAL hx) (im_mem_REAL hy),
      ARYTM_0.add_comm
        (ARYTM_0.mul_mem_REAL (re_mem_REAL hx) (im_mem_REAL hy))
        (ARYTM_0.mul_mem_REAL (im_mem_REAL hx) (re_mem_REAL hy)),
      ARYTM_0.mul_comm (im_mem_REAL hx) (re_mem_REAL hy),
      ARYTM_0.mul_comm (re_mem_REAL hx) (im_mem_REAL hy)]

/-! ## Complex negation and reciprocal (`Def6`–`Def7`) -/

/-- `XCMPLX_0:def 6` — complex negation `-z`. -/
noncomputable def neg (z : TarskiSet.{u}) : TarskiSet.{u} :=
  ARYTM_0.mkComplex (-ʳ re z) (-ʳ im z)

theorem neg_mkComplex {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    neg (ARYTM_0.mkComplex x y) = ARYTM_0.mkComplex (-ʳ x) (-ʳ y) := by
  unfold neg
  rw [re_mkComplex hx hy, im_mkComplex hx hy]

/-- Registration: `-z` is complex. -/
theorem neg_isComplex {z : TarskiSet.{u}} (hz : isComplex z) : isComplex (neg z) :=
  ARYTM_0.mkComplex_mem_COMPLEX
    (ARYTM_0.opp_mem_REAL (re_mem_REAL hz))
    (ARYTM_0.opp_mem_REAL (im_mem_REAL hz))

/-- `XCMPLX_0:def 6` — `z + (-z) = 0`. -/
theorem def6 {z : TarskiSet.{u}} (hz : isComplex z) :
    add z (neg z) = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hz
  rw [neg_mkComplex hr hs, add_mkComplex hr hs (ARYTM_0.opp_mem_REAL hr) (ARYTM_0.opp_mem_REAL hs),
      ARYTM_0.def3 hr, ARYTM_0.def3 hs, ← lm1]

/-- Uniqueness of complex negation (`XCMPLX_0:def 6` uniqueness). -/
theorem neg_uniq {z w : TarskiSet.{u}} (hz : isComplex z) (hw : isComplex w)
    (h : add z w = ∅) : w = neg z := by
  obtain ⟨z1, z2, hz1, hz2, rfl⟩ := ARYTM_0.th9 hz
  obtain ⟨w1, w2, hw1, hw2, rfl⟩ := ARYTM_0.th9 hw
  rw [add_mkComplex hz1 hz2 hw1 hw2, lm1] at h
  obtain ⟨h1, h2⟩ := ARYTM_0.th10
    (ARYTM_0.add_mem_REAL hz1 hw1) (ARYTM_0.add_mem_REAL hz2 hw2)
    zero_mem_REAL zero_mem_REAL h
  rw [neg_mkComplex hz1 hz2, ARYTM_0.opp_uniq hz1 hw1 h1, ARYTM_0.opp_uniq hz2 hw2 h2]

/-- Involutiveness of complex negation (`XCMPLX_0:def 6` involutiveness). -/
theorem neg_involutive {z : TarskiSet.{u}} (hz : isComplex z) :
    neg (neg z) = z := by
  have h := def6 hz
  rw [add_comm hz (neg_isComplex hz)] at h
  exact (neg_uniq (neg_isComplex hz) hz h).symm

/-- Squared modulus `(re z)^2 + (im z)^2`. -/
noncomputable def normSq (z : TarskiSet.{u}) : TarskiSet.{u} :=
  (re z *ʳ re z) +ʳ (im z *ʳ im z)

theorem normSq_mem_REAL {z : TarskiSet.{u}} (hz : isComplex z) :
    normSq z ∈ NUMBERS.REAL :=
  ARYTM_0.add_mem_REAL
    (ARYTM_0.mul_mem_REAL (re_mem_REAL hz) (re_mem_REAL hz))
    (ARYTM_0.mul_mem_REAL (im_mem_REAL hz) (im_mem_REAL hz))

theorem normSq_ne_zero {z : TarskiSet.{u}} (hz : isComplex z) (hz0 : z ≠ ∅) :
    normSq z ≠ ∅ := by
  intro h0
  have hre0 : re z = ∅ := ARYTM_0.th17 (re_mem_REAL hz) (im_mem_REAL hz) h0
  have him0 : im z = ∅ := by
    have h0' : (im z *ʳ im z) +ʳ (re z *ʳ re z) = ∅ := by
      rw [ARYTM_0.add_comm (ARYTM_0.mul_mem_REAL (im_mem_REAL hz) (im_mem_REAL hz))
            (ARYTM_0.mul_mem_REAL (re_mem_REAL hz) (re_mem_REAL hz))]
      exact h0
    exact ARYTM_0.th17 (im_mem_REAL hz) (re_mem_REAL hz) h0'
  have hz' : z = ∅ := by
    rw [← mkComplex_re_im hz, hre0, him0, ← lm1]
  exact hz0 hz'

/-- `XCMPLX_0:def 7` — complex reciprocal `z"`. -/
noncomputable def inv (z : TarskiSet.{u}) : TarskiSet.{u} :=
  if z = ∅ then ∅
  else
    let d := ARYTM_0.inv (normSq z)
    ARYTM_0.mkComplex (re z *ʳ d) (-ʳ (im z *ʳ d))

theorem inv_zero : inv (∅ : TarskiSet.{u}) = ∅ := by
  unfold inv; rw [ite_eq_left rfl]

/-- Registration: `z"` is complex. -/
theorem inv_isComplex {z : TarskiSet.{u}} (hz : isComplex z) : isComplex (inv z) := by
  unfold inv
  by_cases hz0 : z = ∅
  · rw [ite_eq_left hz0, def2]; exact (NUMBERS.def2 _).mpr (Or.inr zero_mem_REAL)
  · rw [ite_eq_right hz0]
    have hd : ARYTM_0.inv (normSq z) ∈ NUMBERS.REAL := ARYTM_0.inv_mem_REAL (normSq_mem_REAL hz)
    exact ARYTM_0.mkComplex_mem_COMPLEX
      (ARYTM_0.mul_mem_REAL (re_mem_REAL hz) hd)
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL (im_mem_REAL hz) hd))

/-- `XCMPLX_0:def 7` characterization. -/
theorem def7 {z : TarskiSet.{u}} (hz : isComplex z) :
    (z ≠ ∅ → mul z (inv z) = FUNCT_3.one) ∧ (z = ∅ → inv z = ∅) := by
  refine ⟨?_, fun h0 => h0 ▸ inv_zero⟩
  intro hz0
  have hx := re_mem_REAL hz
  have hy := im_mem_REAL hz
  have hns := normSq_mem_REAL hz
  have hns0 := normSq_ne_zero hz hz0
  have hd : ARYTM_0.inv (normSq z) ∈ NUMBERS.REAL := ARYTM_0.inv_mem_REAL hns
  have hinvEq : inv z =
      ARYTM_0.mkComplex (re z *ʳ ARYTM_0.inv (normSq z))
                        (-ʳ (im z *ʳ ARYTM_0.inv (normSq z))) := by
    unfold inv; rw [ite_eq_right hz0]
  rw [hinvEq]
  have hmul : mul z (ARYTM_0.mkComplex (re z *ʳ ARYTM_0.inv (normSq z))
        (-ʳ (im z *ʳ ARYTM_0.inv (normSq z)))) =
      mul (ARYTM_0.mkComplex (re z) (im z))
        (ARYTM_0.mkComplex (re z *ʳ ARYTM_0.inv (normSq z))
          (-ʳ (im z *ʳ ARYTM_0.inv (normSq z)))) := by
    rw [mkComplex_re_im hz]
  rw [hmul, mul_mkComplex hx hy
        (ARYTM_0.mul_mem_REAL hx hd)
        (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hy hd))]
  have hRe : (re z *ʳ (re z *ʳ ARYTM_0.inv (normSq z))) +ʳ
      (-ʳ (im z *ʳ (-ʳ (im z *ʳ ARYTM_0.inv (normSq z))))) = FUNCT_3.one := by
    have h1 : im z *ʳ (-ʳ (im z *ʳ ARYTM_0.inv (normSq z))) =
        -ʳ (im z *ʳ (im z *ʳ ARYTM_0.inv (normSq z))) := by
      rw [ARYTM_0.mul_comm hy (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hy hd)),
          ARYTM_0.th15 (ARYTM_0.mul_mem_REAL hy hd) hy,
          ARYTM_0.mul_comm (ARYTM_0.mul_mem_REAL hy hd) hy]
    rw [h1, ARYTM_0.opp_involutive (ARYTM_0.mul_mem_REAL hy (ARYTM_0.mul_mem_REAL hy hd)),
        ARYTM_0.th13 hx hx hd, ARYTM_0.th13 hy hy hd,
        ARYTM_0.mul_comm (ARYTM_0.mul_mem_REAL hx hx) hd,
        ARYTM_0.mul_comm (ARYTM_0.mul_mem_REAL hy hy) hd,
        ← ARYTM_0.th14 hd (ARYTM_0.mul_mem_REAL hx hx) (ARYTM_0.mul_mem_REAL hy hy)]
    change ARYTM_0.inv (normSq z) *ʳ normSq z = FUNCT_3.one
    rw [ARYTM_0.mul_comm hd hns]
    exact (ARYTM_0.def4 hns).1 hns0
  have hIm : (re z *ʳ (-ʳ (im z *ʳ ARYTM_0.inv (normSq z)))) +ʳ
      (im z *ʳ (re z *ʳ ARYTM_0.inv (normSq z))) = ∅ := by
    have h1 : re z *ʳ (-ʳ (im z *ʳ ARYTM_0.inv (normSq z))) =
        -ʳ (re z *ʳ (im z *ʳ ARYTM_0.inv (normSq z))) := by
      rw [ARYTM_0.mul_comm hx (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hy hd)),
          ARYTM_0.th15 (ARYTM_0.mul_mem_REAL hy hd) hx,
          ARYTM_0.mul_comm (ARYTM_0.mul_mem_REAL hy hd) hx]
    have h2 : im z *ʳ (re z *ʳ ARYTM_0.inv (normSq z)) =
        re z *ʳ (im z *ʳ ARYTM_0.inv (normSq z)) := by
      rw [ARYTM_0.th13 hy hx hd, ARYTM_0.mul_comm hy hx, ← ARYTM_0.th13 hx hy hd]
    rw [h1, h2,
        ARYTM_0.add_comm
          (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx (ARYTM_0.mul_mem_REAL hy hd)))
          (ARYTM_0.mul_mem_REAL hx (ARYTM_0.mul_mem_REAL hy hd))]
    exact ARYTM_0.def3 (ARYTM_0.mul_mem_REAL hx (ARYTM_0.mul_mem_REAL hy hd))
  rw [hRe, hIm, (ARYTM_0.def5 FUNCT_3.one ∅).1 rfl]

/-! ## Associativity (`Lm3`), subtraction, division (`Def8`–`Def9`), and registrations -/

/-- `XCMPLX_0:Lm3` — associativity of complex multiplication: `x * (y * z) = (x * y) * z`. -/
theorem lm3 {x y z : TarskiSet.{u}}
    (hx : isComplex x) (hy : isComplex y) (hz : isComplex z) :
    mul x (mul y z) = mul (mul x y) z := by
  obtain ⟨x1, x2, hx1, hx2, rfl⟩ := ARYTM_0.th9 hx
  obtain ⟨y1, y2, hy1, hy2, rfl⟩ := ARYTM_0.th9 hy
  obtain ⟨z1, z2, hz1, hz2, rfl⟩ := ARYTM_0.th9 hz
  have hyz1 := ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL hy1 hz1)
    (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hy2 hz2))
  have hyz2 := ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL hy1 hz2)
    (ARYTM_0.mul_mem_REAL hy2 hz1)
  have hxy1 := ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL hx1 hy1)
    (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx2 hy2))
  have hxy2 := ARYTM_0.add_mem_REAL (ARYTM_0.mul_mem_REAL hx1 hy2)
    (ARYTM_0.mul_mem_REAL hx2 hy1)
  rw [mul_mkComplex hy1 hy2 hz1 hz2, mul_mkComplex hx1 hx2 hyz1 hyz2,
      mul_mkComplex hx1 hx2 hy1 hy2, mul_mkComplex hxy1 hxy2 hz1 hz2]
  have mul_opp_r : ∀ a b, a ∈ NUMBERS.REAL → b ∈ NUMBERS.REAL → a *ʳ (-ʳ b) = -ʳ (a *ʳ b) := by
    intro a b ha hb
    rw [ARYTM_0.mul_comm ha (ARYTM_0.opp_mem_REAL hb), ARYTM_0.th15 hb ha, ARYTM_0.mul_comm hb ha]
  have add_mul_r : ∀ a b c, a ∈ NUMBERS.REAL → b ∈ NUMBERS.REAL → c ∈ NUMBERS.REAL →
      (a +ʳ b) *ʳ c = (a *ʳ c) +ʳ (b *ʳ c) := by
    intro a b c ha hb hc
    rw [ARYTM_0.mul_comm (ARYTM_0.add_mem_REAL ha hb) hc, ARYTM_0.th14 hc ha hb,
        ARYTM_0.mul_comm hc ha, ARYTM_0.mul_comm hc hb]
  have hRe :
      (x1 *ʳ ((y1 *ʳ z1) +ʳ (-ʳ (y2 *ʳ z2)))) +ʳ (-ʳ (x2 *ʳ ((y1 *ʳ z2) +ʳ (y2 *ʳ z1)))) =
      (((x1 *ʳ y1) +ʳ (-ʳ (x2 *ʳ y2))) *ʳ z1) +ʳ (-ʳ (((x1 *ʳ y2) +ʳ (x2 *ʳ y1)) *ʳ z2)) := by
    rw [ARYTM_0.th14 hx1 (ARYTM_0.mul_mem_REAL hy1 hz1)
          (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hy2 hz2)),
        mul_opp_r x1 (y2 *ʳ z2) hx1 (ARYTM_0.mul_mem_REAL hy2 hz2),
        ARYTM_0.th14 hx2 (ARYTM_0.mul_mem_REAL hy1 hz2) (ARYTM_0.mul_mem_REAL hy2 hz1),
        ARYTM_0.th25 (ARYTM_0.mul_mem_REAL hx2 (ARYTM_0.mul_mem_REAL hy1 hz2))
                     (ARYTM_0.mul_mem_REAL hx2 (ARYTM_0.mul_mem_REAL hy2 hz1)),
        add_mul_r (x1 *ʳ y1) (-ʳ (x2 *ʳ y2)) z1
          (ARYTM_0.mul_mem_REAL hx1 hy1) (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx2 hy2)) hz1,
        ARYTM_0.th15 (ARYTM_0.mul_mem_REAL hx2 hy2) hz1,
        add_mul_r (x1 *ʳ y2) (x2 *ʳ y1) z2
          (ARYTM_0.mul_mem_REAL hx1 hy2) (ARYTM_0.mul_mem_REAL hx2 hy1) hz2,
        ARYTM_0.th25 (ARYTM_0.mul_mem_REAL (ARYTM_0.mul_mem_REAL hx1 hy2) hz2)
                     (ARYTM_0.mul_mem_REAL (ARYTM_0.mul_mem_REAL hx2 hy1) hz2),
        ← ARYTM_0.th13 hx1 hy1 hz1, ← ARYTM_0.th13 hx2 hy2 hz1,
        ← ARYTM_0.th13 hx1 hy2 hz2, ← ARYTM_0.th13 hx2 hy1 hz2]
    exact add_four_rearrange
      (ARYTM_0.mul_mem_REAL hx1 (ARYTM_0.mul_mem_REAL hy1 hz1))
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx1 (ARYTM_0.mul_mem_REAL hy2 hz2)))
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx2 (ARYTM_0.mul_mem_REAL hy1 hz2)))
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx2 (ARYTM_0.mul_mem_REAL hy2 hz1)))
  have hIm :
      (x1 *ʳ ((y1 *ʳ z2) +ʳ (y2 *ʳ z1))) +ʳ (x2 *ʳ ((y1 *ʳ z1) +ʳ (-ʳ (y2 *ʳ z2)))) =
      (((x1 *ʳ y1) +ʳ (-ʳ (x2 *ʳ y2))) *ʳ z2) +ʳ (((x1 *ʳ y2) +ʳ (x2 *ʳ y1)) *ʳ z1) := by
    rw [ARYTM_0.th14 hx1 (ARYTM_0.mul_mem_REAL hy1 hz2) (ARYTM_0.mul_mem_REAL hy2 hz1),
        ARYTM_0.th14 hx2 (ARYTM_0.mul_mem_REAL hy1 hz1)
          (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hy2 hz2)),
        mul_opp_r x2 (y2 *ʳ z2) hx2 (ARYTM_0.mul_mem_REAL hy2 hz2),
        add_mul_r (x1 *ʳ y1) (-ʳ (x2 *ʳ y2)) z2
          (ARYTM_0.mul_mem_REAL hx1 hy1) (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx2 hy2)) hz2,
        ARYTM_0.th15 (ARYTM_0.mul_mem_REAL hx2 hy2) hz2,
        add_mul_r (x1 *ʳ y2) (x2 *ʳ y1) z1
          (ARYTM_0.mul_mem_REAL hx1 hy2) (ARYTM_0.mul_mem_REAL hx2 hy1) hz1,
        ← ARYTM_0.th13 hx1 hy1 hz2, ← ARYTM_0.th13 hx2 hy2 hz2,
        ← ARYTM_0.th13 hx1 hy2 hz1, ← ARYTM_0.th13 hx2 hy1 hz1]
    exact add_four_rearrange
      (ARYTM_0.mul_mem_REAL hx1 (ARYTM_0.mul_mem_REAL hy1 hz2))
      (ARYTM_0.mul_mem_REAL hx1 (ARYTM_0.mul_mem_REAL hy2 hz1))
      (ARYTM_0.mul_mem_REAL hx2 (ARYTM_0.mul_mem_REAL hy1 hz1))
      (ARYTM_0.opp_mem_REAL (ARYTM_0.mul_mem_REAL hx2 (ARYTM_0.mul_mem_REAL hy2 hz2)))
  rw [hRe, hIm]

private theorem mul_one_right {z : TarskiSet.{u}} (hz : isComplex z) :
    mul z FUNCT_3.one = z := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hz
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, mul_mkComplex hr hs one_mem_REAL zero_mem_REAL,
      ARYTM_0.th19 hr one_mem_REAL rfl,
      ARYTM_0.th12 hs zero_mem_REAL rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr zero_mem_REAL rfl,
      ARYTM_0.th12 hr zero_mem_REAL rfl,
      ARYTM_0.th19 hs one_mem_REAL rfl,
      ARYTM_0.add_comm zero_mem_REAL hs, ARYTM_0.th11 hs zero_mem_REAL rfl]

private theorem mul_zero_right {z : TarskiSet.{u}} (hz : isComplex z) :
    mul z ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 hz
  rw [lm1, mul_mkComplex hr hs zero_mem_REAL zero_mem_REAL,
      ARYTM_0.th12 hr zero_mem_REAL rfl, ARYTM_0.th12 hs zero_mem_REAL rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 zero_mem_REAL zero_mem_REAL rfl]

/-- Uniqueness of complex reciprocal (`XCMPLX_0:def 7` uniqueness). -/
theorem inv_uniq {z w : TarskiSet.{u}} (hz : isComplex z) (hw : isComplex w)
    (h1 : z ≠ ∅ → mul z w = FUNCT_3.one) (h0 : z = ∅ → w = ∅) :
    w = inv z := by
  by_cases hz0 : z = ∅
  · rw [h0 hz0, hz0, inv_zero]
  · have hzw := h1 hz0
    have hzi := (def7 hz).1 hz0
    calc w = mul w FUNCT_3.one := (mul_one_right hw).symm
      _ = mul w (mul z (inv z)) := by rw [hzi]
      _ = mul (mul w z) (inv z) := lm3 hw hz (inv_isComplex hz)
      _ = mul (mul z w) (inv z) := by rw [mul_comm hw hz]
      _ = mul FUNCT_3.one (inv z) := by rw [hzw]
      _ = mul (inv z) FUNCT_3.one := mul_comm ((NUMBERS.def2 _).mpr (Or.inr one_mem_REAL)) (inv_isComplex hz)
      _ = inv z := mul_one_right (inv_isComplex hz)

/-- Involutiveness of complex reciprocal (`XCMPLX_0:def 7` involutiveness). -/
theorem inv_involutive {z : TarskiSet.{u}} (hz : isComplex z) :
    inv (inv z) = z := by
  symm
  refine inv_uniq (inv_isComplex hz) hz ?_ ?_
  · intro hi0
    have hz0 : z ≠ ∅ := fun h0 => hi0 (h0 ▸ inv_zero)
    rw [mul_comm (inv_isComplex hz) hz]
    exact (def7 hz).1 hz0
  · intro hi0
    exact Classical.byContradiction fun hz0 => by
      have h1 := (def7 hz).1 hz0
      rw [hi0, mul_zero_right hz] at h1
      exact zero_ne_one h1

/-- `XCMPLX_0:def 8` — complex subtraction `x - y = x + (-y)`. -/
noncomputable def sub (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  add x (neg y)

theorem def8 (x y : TarskiSet.{u}) : sub x y = add x (neg y) := rfl

/-- `XCMPLX_0:def 9` — complex division `x / y = x * y"`. -/
noncomputable def div (x y : TarskiSet.{u}) : TarskiSet.{u} :=
  mul x (inv y)

theorem def9 (x y : TarskiSet.{u}) : div x y = mul x (inv y) := rfl

/-- Registration: `x - y` is complex. -/
theorem sub_isComplex {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    isComplex (sub x y) :=
  add_isComplex hx (neg_isComplex hy)

/-- Registration: `x / y` is complex. -/
theorem div_isComplex {x y : TarskiSet.{u}} (hx : isComplex x) (hy : isComplex y) :
    isComplex (div x y) :=
  mul_isComplex hx (inv_isComplex hy)

/-- `XCMPLX_0:Lm4` — `REAL ⊆ COMPLEX`. -/
theorem lm4 : (NUMBERS.REAL : TarskiSet.{u}) ⊆ NUMBERS.COMPLEX :=
  fun _ hx => (NUMBERS.def2 _).mpr (Or.inr hx)

/-- Registration: existence of a non-zero complex number. -/
theorem exists_nonzero_complex : ∃ c : TarskiSet.{u}, isComplex c ∧ ¬ isZero c :=
  ⟨FUNCT_3.one, lm4 _ one_mem_REAL, zero_ne_one.symm⟩

/-- Registration: `-x` is non-zero when `x` is non-zero. -/
theorem neg_nonzero {x : TarskiSet.{u}} (hx : isComplex x) (hx0 : ¬ isZero x) :
    ¬ isZero (neg x) := by
  intro h0
  have h1 := congrArg neg h0
  rw [neg_involutive hx] at h1
  have hneg0 : neg (∅ : TarskiSet.{u}) = ∅ := by
    rw [lm1, neg_mkComplex zero_mem_REAL zero_mem_REAL, ARYTM_0.opp_zero]
  exact hx0 (h1.trans hneg0)

/-- Registration: `x"` is non-zero when `x` is non-zero. -/
theorem inv_nonzero {x : TarskiSet.{u}} (hx : isComplex x) (hx0 : ¬ isZero x) :
    ¬ isZero (inv x) := by
  intro h0
  have h1 := (def7 hx).1 hx0
  rw [h0, mul_zero_right hx] at h1
  exact zero_ne_one h1

/-- Registration: `x * y` is non-zero when `x, y` are non-zero. -/
theorem mul_nonzero {x y : TarskiSet.{u}}
    (hx : isComplex x) (hy : isComplex y)
    (hx0 : ¬ isZero x) (hy0 : ¬ isZero y) :
    ¬ isZero (mul x y) := by
  intro h0
  have h1 : mul (mul x y) (inv y) = ∅ := by
    rw [h0, mul_comm (lm4 _ zero_mem_REAL) (inv_isComplex hy), mul_zero_right (inv_isComplex hy)]
  rw [← lm3 hx hy (inv_isComplex hy), (def7 hy).1 hy0, mul_one_right hx] at h1
  exact hx0 h1

/-- Registration: `x / y` is non-zero when `x, y` are non-zero. -/
theorem div_nonzero {x y : TarskiSet.{u}}
    (hx : isComplex x) (hy : isComplex y)
    (hx0 : ¬ isZero x) (hy0 : ¬ isZero y) :
    ¬ isZero (div x y) :=
  mul_nonzero hx (inv_isComplex hy) hx0 (inv_nonzero hy hy0)

/-- Registration: every `Element of REAL` is complex. -/
theorem real_isComplex {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) : isComplex x :=
  lm4 _ hx

/-- Registration: every natural number is complex. -/
theorem natural_isComplex {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : isComplex n :=
  lm4 _ (NUMBERS.NAT_sub_REAL _ (ORDINAL1.def12 n |>.mp hn))

/-- Registration: every `Element of COMPLEX` is complex. -/
theorem complex_mem_isComplex {c : TarskiSet.{u}} (hc : c ∈ NUMBERS.COMPLEX) : isComplex c :=
  hc

/-! ## Agreement with `ARYTM_0` operations on `REAL` -/

theorem add_real {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    add x y = x +ʳ y := by
  unfold add
  rw [re_of_real hx, re_of_real hy, im_of_real hx, im_of_real hy,
      ARYTM_0.th11 zero_mem_REAL zero_mem_REAL rfl, (ARYTM_0.def5 _ ∅).1 rfl]

theorem mul_real {x y : TarskiSet.{u}}
    (hx : x ∈ NUMBERS.REAL) (hy : y ∈ NUMBERS.REAL) :
    mul x y = x *ʳ y := by
  unfold mul
  rw [re_of_real hx, re_of_real hy, im_of_real hx, im_of_real hy,
      ARYTM_0.th12 zero_mem_REAL zero_mem_REAL rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 (ARYTM_0.mul_mem_REAL hx hy) zero_mem_REAL rfl,
      ARYTM_0.th12 hx zero_mem_REAL rfl,
      ARYTM_0.mul_comm zero_mem_REAL hy, ARYTM_0.th12 hy zero_mem_REAL rfl,
      ARYTM_0.th11 zero_mem_REAL zero_mem_REAL rfl, (ARYTM_0.def5 _ ∅).1 rfl]

theorem neg_real {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    neg x = -ʳ x := by
  unfold neg
  rw [re_of_real hx, im_of_real hx, ARYTM_0.opp_zero, (ARYTM_0.def5 _ ∅).1 rfl]

theorem inv_real {x : TarskiSet.{u}} (hx : x ∈ NUMBERS.REAL) :
    inv x = ARYTM_0.inv x := by
  symm
  refine inv_uniq (real_isComplex hx) (real_isComplex (ARYTM_0.inv_mem_REAL hx)) ?_ ?_
  · intro hx0
    rw [mul_real hx (ARYTM_0.inv_mem_REAL hx)]
    exact (ARYTM_0.def4 hx).1 hx0
  · intro hx0
    exact (ARYTM_0.def4 hx).2 hx0

end XCMPLX_0
