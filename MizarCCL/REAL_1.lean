/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/real_1.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.ORDINAL1
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0

/-!
# Basic Properties of Real Numbers

1–1 Lean rendering of Mizar article `REAL_1`
(`vendor/mml/real_1.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 54 in `mizarccl_translation_order.yaml`).

Covers:
- Mode definition `Real` (`isRealElement`, synonym of `Element of REAL`);
- Both cluster registrations (`Element of REAL -> real` and existence of
  a positive `Real`);
- All 10 functor redefinitions (`-`, `"`, `+`, `*`, `-`, `/` returning
  `Real` when given `Real` / `real number` arguments);
- Theorem `th1` (zero canceled slots): `REAL+ = { r ∈ REAL | 0 ≤ r }`.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

attribute [local instance] Classical.propDecidable

namespace REAL_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " /ᶜ " => XCMPLX_0.div
local infix:50 " ≤ᵉ " => XXREAL_0.le

/-- Separation helper `{ x ∈ A | P x }` via `XBOOLE_0.sch_separation`. -/
noncomputable def sep (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation A P)

theorem sep_iff (A : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) (x : TarskiSet.{u}) :
    x ∈ sep A P ↔ x ∈ A ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation A P) x

/-! ## Mode definition and cluster registrations -/

/-- `REAL_1` mode: `Real is Element of REAL`. -/
def isRealElement (r : TarskiSet.{u}) : Prop :=
  r ∈ NUMBERS.REAL

/-- `REAL_1` registration: `cluster -> real for Element of REAL`. -/
theorem realElement_isReal {r : TarskiSet.{u}} (hr : isRealElement r) : XREAL_0.isReal r :=
  hr

/-- `REAL_1` registration: `cluster positive for Real`. -/
theorem exists_positive_Real : ∃ r : TarskiSet.{u}, isRealElement r ∧ XXREAL_0.isPositive r :=
  XREAL_0.exists_positive_real

/-! ## Functor redefinitions returning `Real` -/

/-- `REAL_1` redefinition: `-x -> Real` for `x : Real`. -/
theorem neg_Real {x : TarskiSet.{u}} (hx : isRealElement x) : isRealElement (-ᶜ x) :=
  XREAL_0.neg_isReal hx

/-- `REAL_1` redefinition: `x" -> Real` for `x : Real`. -/
theorem inv_Real {x : TarskiSet.{u}} (hx : isRealElement x) : isRealElement (XCMPLX_0.inv x) :=
  XREAL_0.inv_isReal hx

/-- `REAL_1` redefinition: `x + y -> Real` for `x : real number, y : Real`. -/
theorem add_real_Real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : isRealElement y) :
    isRealElement (x +ᶜ y) :=
  XREAL_0.add_isReal hx hy

/-- `REAL_1` redefinition: `x * y -> Real` for `x : real number, y : Real`. -/
theorem mul_real_Real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : isRealElement y) :
    isRealElement (x *ᶜ y) :=
  XREAL_0.mul_isReal hx hy

/-- `REAL_1` redefinition: `x - y -> Real` for `x : real number, y : Real`. -/
theorem sub_real_Real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : isRealElement y) :
    isRealElement (x -ᶜ y) :=
  XREAL_0.sub_isReal hx hy

/-- `REAL_1` redefinition: `x / y -> Real` for `x : real number, y : Real`. -/
theorem div_real_Real {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : isRealElement y) :
    isRealElement (x /ᶜ y) :=
  XREAL_0.div_isReal hx hy

/-- `REAL_1` redefinition: `x + y -> Real` for `x : Real, y : real number`. -/
theorem add_Real_real {x y : TarskiSet.{u}} (hx : isRealElement x) (hy : XREAL_0.isReal y) :
    isRealElement (x +ᶜ y) :=
  XREAL_0.add_isReal hx hy

/-- `REAL_1` redefinition: `x * y -> Real` for `x : Real, y : real number`. -/
theorem mul_Real_real {x y : TarskiSet.{u}} (hx : isRealElement x) (hy : XREAL_0.isReal y) :
    isRealElement (x *ᶜ y) :=
  XREAL_0.mul_isReal hx hy

/-- `REAL_1` redefinition: `x - y -> Real` for `x : Real, y : real number`. -/
theorem sub_Real_real {x y : TarskiSet.{u}} (hx : isRealElement x) (hy : XREAL_0.isReal y) :
    isRealElement (x -ᶜ y) :=
  XREAL_0.sub_isReal hx hy

/-- `REAL_1` redefinition: `x / y -> Real` for `x : Real, y : real number`. -/
theorem div_Real_real {x y : TarskiSet.{u}} (hx : isRealElement x) (hy : XREAL_0.isReal y) :
    isRealElement (x /ᶜ y) :=
  XREAL_0.div_isReal hx hy

/-! ## Theorem `Th1` -/

/-- `REAL_1:1` — `REAL+ = { r ∈ REAL | 0 ≤ r }`. -/
theorem th1 :
    (ARYTM_2.REALplus : TarskiSet.{u}) = sep NUMBERS.REAL (fun r => (∅ : TarskiSet.{u}) ≤ᵉ r) := by
  apply TARSKI.th1
  intro e
  rw [sep_iff]
  constructor
  · intro heP
    have heR : e ∈ NUMBERS.REAL := ARYTM_0.th1 e heP
    exact ⟨heR, (XREAL_0.nonneg_iff_mem_REALplus heR).mpr heP⟩
  · rintro ⟨heR, h0e⟩
    exact (XREAL_0.nonneg_iff_mem_REALplus heR).mp h0e

end REAL_1
