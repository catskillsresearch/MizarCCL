/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/valued_0.miz`.
Authors: Library Committee (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.PARTFUN2
public import MizarCCL.PBOOLE
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.RAT_1
public import MizarCCL.MEMBERED

/-!
# Number-Valued Functions

1–1 Lean rendering of Mizar article `VALUED_0`
(`vendor/mml/valued_0.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 60 in `mizarccl_translation_order.yaml`).

Covers:
- All 32 theorems (`th1`–`th32`, 0 canceled);
- All definitions (`def1`–`def6`: `isComplexValued`, `isExtRealValued`, `isRealValued`,
  `isRatValued`, `isIntValued`, `isNaturalValued`; `def7`–`def12`: function redefinitions;
  `def13`–`def16`: `isIncreasing`, `isDecreasing`, `isNonDecreasing`, `isNonIncreasing`;
  `def17`: mode `isSubsequence`; `def18`: `isZeroed`);
- Local lemma `lm1`;
- All cluster registrations and redefinitions.
-/

@[expose] public section

universe u

open TarskiSet TARSKI

namespace VALUED_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Definitions `Def1`–`Def6`: `*-valued` attributes for relations -/

/-- `VALUED_0:def 1`: `f is complex-valued ↔ rng f ⊆ COMPLEX`. -/
def isComplexValued (f : TarskiSet.{u}) : Prop := RELAT_1.rng f ⊆ NUMBERS.COMPLEX
theorem def1 (f : TarskiSet.{u}) : isComplexValued f ↔ RELAT_1.rng f ⊆ NUMBERS.COMPLEX := Iff.rfl

/-- `VALUED_0:def 2`: `f is ext-real-valued ↔ rng f ⊆ ExtREAL`. -/
def isExtRealValued (f : TarskiSet.{u}) : Prop := RELAT_1.rng f ⊆ NUMBERS.ExtREAL
theorem def2 (f : TarskiSet.{u}) : isExtRealValued f ↔ RELAT_1.rng f ⊆ NUMBERS.ExtREAL := Iff.rfl

/-- `VALUED_0:def 3`: `f is real-valued ↔ rng f ⊆ REAL`. -/
def isRealValued (f : TarskiSet.{u}) : Prop := RELAT_1.rng f ⊆ NUMBERS.REAL
theorem def3 (f : TarskiSet.{u}) : isRealValued f ↔ RELAT_1.rng f ⊆ NUMBERS.REAL := Iff.rfl

/-- `VALUED_0:def 4` (`RAT-valued`): `rng f ⊆ RAT`. -/
def isRatValued (f : TarskiSet.{u}) : Prop := RELAT_1.rng f ⊆ NUMBERS.RAT
theorem def4 (f : TarskiSet.{u}) : isRatValued f ↔ RELAT_1.rng f ⊆ NUMBERS.RAT := Iff.rfl

/-- `VALUED_0:def 5` (`INT-valued`): `rng f ⊆ INT`. -/
def isIntValued (f : TarskiSet.{u}) : Prop := RELAT_1.rng f ⊆ NUMBERS.INT
theorem def5 (f : TarskiSet.{u}) : isIntValued f ↔ RELAT_1.rng f ⊆ NUMBERS.INT := Iff.rfl

/-- `VALUED_0:def 6`: `f is natural-valued ↔ rng f ⊆ NAT`. -/
def isNaturalValued (f : TarskiSet.{u}) : Prop := RELAT_1.rng f ⊆ NUMBERS.NAT
theorem def6 (f : TarskiSet.{u}) : isNaturalValued f ↔ RELAT_1.rng f ⊆ NUMBERS.NAT := Iff.rfl

/-! ## Hierarchy, range, and basic cluster registrations -/

theorem naturalValued_isIntValued {R : TarskiSet.{u}} (h : isNaturalValued R) : isIntValued R :=
  XBOOLE_1.th1 h NUMBERS.th17
theorem intValued_isRatValued {R : TarskiSet.{u}} (h : isIntValued R) : isRatValued R :=
  XBOOLE_1.th1 h NUMBERS.th14
theorem ratValued_isRealValued {R : TarskiSet.{u}} (h : isRatValued R) : isRealValued R :=
  XBOOLE_1.th1 h NUMBERS.th12
theorem realValued_isExtRealValued {R : TarskiSet.{u}} (h : isRealValued R) : isExtRealValued R :=
  XBOOLE_1.th1 h NUMBERS.th31
theorem realValued_isComplexValued {R : TarskiSet.{u}} (h : isRealValued R) : isComplexValued R :=
  XBOOLE_1.th1 h NUMBERS.th11

theorem empty_isNaturalValued {R : TarskiSet.{u}} (h : XBOOLE_0.isEmpty R) : isNaturalValued R := by
  intro y hy
  rcases (RELAT_1.rng_iff R y).mp hy with ⟨x, hxy⟩
  exact (h ⟨TARSKI.pair x y, hxy⟩).elim

theorem rng_isComplexMembered {R : TarskiSet.{u}} (h : isComplexValued R) :
    MEMBERED.isComplexMembered (RELAT_1.rng R) := fun y hy => h y hy
theorem rng_isExtRealMembered {R : TarskiSet.{u}} (h : isExtRealValued R) :
    MEMBERED.isExtRealMembered (RELAT_1.rng R) := fun y hy => h y hy
theorem rng_isRealMembered {R : TarskiSet.{u}} (h : isRealValued R) :
    MEMBERED.isRealMembered (RELAT_1.rng R) := fun y hy => h y hy
theorem rng_isRationalMembered {R : TarskiSet.{u}} (h : isRatValued R) :
    MEMBERED.isRationalMembered (RELAT_1.rng R) := fun y hy => h y hy
theorem rng_isIntegerMembered {R : TarskiSet.{u}} (h : isIntValued R) :
    MEMBERED.isIntegerMembered (RELAT_1.rng R) := fun y hy => h y hy
theorem rng_isNaturalMembered {R : TarskiSet.{u}} (h : isNaturalValued R) :
    MEMBERED.isNaturalMembered (RELAT_1.rng R) := fun y hy => h y hy

/-! ## Subrelation theorems (`Th1`–`Th6`) and set-operation registrations -/

/-- `VALUED_0:1`: Subrelations of complex-valued relations are complex-valued. -/
theorem th1 {R S : TarskiSet.{u}} (hS : isComplexValued S) (hsub : R ⊆ S) : isComplexValued R :=
  XBOOLE_1.th1 (RELAT_1.th11 hsub).2 hS

/-- `VALUED_0:2`: Subrelations of ext-real-valued relations are ext-real-valued. -/
theorem th2 {R S : TarskiSet.{u}} (hS : isExtRealValued S) (hsub : R ⊆ S) : isExtRealValued R :=
  XBOOLE_1.th1 (RELAT_1.th11 hsub).2 hS

/-- `VALUED_0:3`: Subrelations of real-valued relations are real-valued. -/
theorem th3 {R S : TarskiSet.{u}} (hS : isRealValued S) (hsub : R ⊆ S) : isRealValued R :=
  XBOOLE_1.th1 (RELAT_1.th11 hsub).2 hS

/-- `VALUED_0:4`: Subrelations of RAT-valued relations are RAT-valued. -/
theorem th4 {R S : TarskiSet.{u}} (hS : isRatValued S) (hsub : R ⊆ S) : isRatValued R :=
  XBOOLE_1.th1 (RELAT_1.th11 hsub).2 hS

/-- `VALUED_0:5`: Subrelations of INT-valued relations are INT-valued. -/
theorem th5 {R S : TarskiSet.{u}} (hS : isIntValued S) (hsub : R ⊆ S) : isIntValued R :=
  XBOOLE_1.th1 (RELAT_1.th11 hsub).2 hS

/-- `VALUED_0:6`: Subrelations of natural-valued relations are natural-valued. -/
theorem th6 {R S : TarskiSet.{u}} (hS : isNaturalValued S) (hsub : R ⊆ S) : isNaturalValued R :=
  XBOOLE_1.th1 (RELAT_1.th11 hsub).2 hS

theorem union2_isComplexValued {R S : TarskiSet.{u}}
    (hR : isComplexValued R) (hS : isComplexValued S) : isComplexValued (R ∪ S) := by
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp ((RELAT_1.th12 ▸ hy)) with hyR | hyS
  · exact hR y hyR
  · exact hS y hyS

theorem union2_isExtRealValued {R S : TarskiSet.{u}}
    (hR : isExtRealValued R) (hS : isExtRealValued S) : isExtRealValued (R ∪ S) := by
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp ((RELAT_1.th12 ▸ hy)) with hyR | hyS
  · exact hR y hyR
  · exact hS y hyS

theorem union2_isRealValued {R S : TarskiSet.{u}}
    (hR : isRealValued R) (hS : isRealValued S) : isRealValued (R ∪ S) := by
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp ((RELAT_1.th12 ▸ hy)) with hyR | hyS
  · exact hR y hyR
  · exact hS y hyS

theorem union2_isRatValued {R S : TarskiSet.{u}}
    (hR : isRatValued R) (hS : isRatValued S) : isRatValued (R ∪ S) := by
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp ((RELAT_1.th12 ▸ hy)) with hyR | hyS
  · exact hR y hyR
  · exact hS y hyS

theorem union2_isIntValued {R S : TarskiSet.{u}}
    (hR : isIntValued R) (hS : isIntValued S) : isIntValued (R ∪ S) := by
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp ((RELAT_1.th12 ▸ hy)) with hyR | hyS
  · exact hR y hyR
  · exact hS y hyS

theorem union2_isNaturalValued {R S : TarskiSet.{u}}
    (hR : isNaturalValued R) (hS : isNaturalValued S) : isNaturalValued (R ∪ S) := by
  intro y hy
  rcases (XBOOLE_0.def3 _ _ y).mp ((RELAT_1.th12 ▸ hy)) with hyR | hyS
  · exact hR y hyR
  · exact hS y hyS

theorem inter_isComplexValued {R S : TarskiSet.{u}} (hR : isComplexValued R) :
    isComplexValued (R ∩ S) := th1 hR XBOOLE_1.th17
theorem sdiff_isComplexValued {R S : TarskiSet.{u}} (hR : isComplexValued R) :
    isComplexValued (R \ S) := th1 hR XBOOLE_1.th36
theorem inter_isExtRealValued {R S : TarskiSet.{u}} (hR : isExtRealValued R) :
    isExtRealValued (R ∩ S) := th2 hR XBOOLE_1.th17
theorem sdiff_isExtRealValued {R S : TarskiSet.{u}} (hR : isExtRealValued R) :
    isExtRealValued (R \ S) := th2 hR XBOOLE_1.th36
theorem inter_isRealValued {R S : TarskiSet.{u}} (hR : isRealValued R) :
    isRealValued (R ∩ S) := th3 hR XBOOLE_1.th17
theorem sdiff_isRealValued {R S : TarskiSet.{u}} (hR : isRealValued R) :
    isRealValued (R \ S) := th3 hR XBOOLE_1.th36
theorem inter_isRatValued {R S : TarskiSet.{u}} (hR : isRatValued R) :
    isRatValued (R ∩ S) := th4 hR XBOOLE_1.th17
theorem sdiff_isRatValued {R S : TarskiSet.{u}} (hR : isRatValued R) :
    isRatValued (R \ S) := th4 hR XBOOLE_1.th36
theorem inter_isIntValued {R S : TarskiSet.{u}} (hR : isIntValued R) :
    isIntValued (R ∩ S) := th5 hR XBOOLE_1.th17
theorem sdiff_isIntValued {R S : TarskiSet.{u}} (hR : isIntValued R) :
    isIntValued (R \ S) := th5 hR XBOOLE_1.th36
theorem inter_isNaturalValued {R S : TarskiSet.{u}} (hR : isNaturalValued R) :
    isNaturalValued (R ∩ S) := th6 hR XBOOLE_1.th17
theorem sdiff_isNaturalValued {R S : TarskiSet.{u}} (hR : isNaturalValued R) :
    isNaturalValued (R \ S) := th6 hR XBOOLE_1.th36

theorem comp_isComplexValued {P R : TarskiSet.{u}} (hR : isComplexValued R) :
    isComplexValued (RELAT_1.comp P R) := XBOOLE_1.th1 RELAT_1.th26 hR
theorem comp_isExtRealValued {P R : TarskiSet.{u}} (hR : isExtRealValued R) :
    isExtRealValued (RELAT_1.comp P R) := XBOOLE_1.th1 RELAT_1.th26 hR
theorem comp_isRealValued {P R : TarskiSet.{u}} (hR : isRealValued R) :
    isRealValued (RELAT_1.comp P R) := XBOOLE_1.th1 RELAT_1.th26 hR
theorem comp_isRatValued {P R : TarskiSet.{u}} (hR : isRatValued R) :
    isRatValued (RELAT_1.comp P R) := XBOOLE_1.th1 RELAT_1.th26 hR
theorem comp_isIntValued {P R : TarskiSet.{u}} (hR : isIntValued R) :
    isIntValued (RELAT_1.comp P R) := XBOOLE_1.th1 RELAT_1.th26 hR
theorem comp_isNaturalValued {P R : TarskiSet.{u}} (hR : isNaturalValued R) :
    isNaturalValued (RELAT_1.comp P R) := XBOOLE_1.th1 RELAT_1.th26 hR

theorem id_isComplexValued {X : TarskiSet.{u}} (hX : MEMBERED.isComplexMembered X) :
    isComplexValued (RELAT_1.id X) := by
  rw [def1, (RELAT_1.th45 (X := X)).2]; exact MEMBERED.th1 hX
theorem id_isExtRealValued {X : TarskiSet.{u}} (hX : MEMBERED.isExtRealMembered X) :
    isExtRealValued (RELAT_1.id X) := by
  rw [def2, (RELAT_1.th45 (X := X)).2]; exact MEMBERED.th2 hX
theorem id_isRealValued {X : TarskiSet.{u}} (hX : MEMBERED.isRealMembered X) :
    isRealValued (RELAT_1.id X) := by
  rw [def3, (RELAT_1.th45 (X := X)).2]; exact MEMBERED.th3 hX
theorem id_isRatValued {X : TarskiSet.{u}} (hX : MEMBERED.isRationalMembered X) :
    isRatValued (RELAT_1.id X) := by
  rw [def4, (RELAT_1.th45 (X := X)).2]; exact MEMBERED.th4 hX
theorem id_isIntValued {X : TarskiSet.{u}} (hX : MEMBERED.isIntegerMembered X) :
    isIntValued (RELAT_1.id X) := by
  rw [def5, (RELAT_1.th45 (X := X)).2]; exact MEMBERED.th5 hX
theorem id_isNaturalValued {X : TarskiSet.{u}} (hX : MEMBERED.isNaturalMembered X) :
    isNaturalValued (RELAT_1.id X) := by
  rw [def6, (RELAT_1.th45 (X := X)).2]; exact MEMBERED.th6 hX

/-! ## Function redefinitions (`Def7`–`Def12`) and value theorems (`Th7`–`Th18`) -/

private theorem apply_mem_rng {f x : TarskiSet.{u}} (_hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
  (RELAT_1.rng_iff f _).mpr ⟨x, FUNCT_1.apply_spec hx⟩

private theorem rng_eq_image_apply {f y : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hy : y ∈ RELAT_1.rng f) : ∃ x : TarskiSet.{u}, x ∈ RELAT_1.dom f ∧ y = FUNCT_1.apply f x := by
  rcases (RELAT_1.rng_iff f y).mp hy with ⟨x, hxy⟩
  exact ⟨x, (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩, (FUNCT_1.apply_of_mem hf.2 hxy).symm⟩

/-- `VALUED_0:def 7`: For a function `f`, `f is complex-valued ↔ ∀ x ∈ dom f, f.x is complex`. -/
theorem def7 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isComplexValued f ↔ ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → XCMPLX_0.isComplex (FUNCT_1.apply f x) := by
  constructor
  · intro h x hx; exact h _ (apply_mem_rng hf hx)
  · intro h y hy; rcases rng_eq_image_apply hf hy with ⟨x, hx, rfl⟩; exact h x hx

/-- `VALUED_0:def 8`: For a function `f`, `f is ext-real-valued ↔ ∀ x ∈ dom f, f.x is ext-real`. -/
theorem def8 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isExtRealValued f ↔ ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → XXREAL_0.isExtReal (FUNCT_1.apply f x) := by
  constructor
  · intro h x hx; exact h _ (apply_mem_rng hf hx)
  · intro h y hy; rcases rng_eq_image_apply hf hy with ⟨x, hx, rfl⟩; exact h x hx

/-- `VALUED_0:def 9`: For a function `f`, `f is real-valued ↔ ∀ x ∈ dom f, f.x is real`. -/
theorem def9 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isRealValued f ↔ ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → XREAL_0.isReal (FUNCT_1.apply f x) := by
  constructor
  · intro h x hx; exact h _ (apply_mem_rng hf hx)
  · intro h y hy; rcases rng_eq_image_apply hf hy with ⟨x, hx, rfl⟩; exact h x hx

/-- `VALUED_0:def 10`: For a function `f`, `f is RAT-valued ↔ ∀ x ∈ dom f, f.x is rational`. -/
theorem def10 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isRatValued f ↔ ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → RAT_1.isRational (FUNCT_1.apply f x) := by
  constructor
  · intro h x hx; exact h _ (apply_mem_rng hf hx)
  · intro h y hy; rcases rng_eq_image_apply hf hy with ⟨x, hx, rfl⟩; exact h x hx

/-- `VALUED_0:def 11`: For a function `f`, `f is INT-valued ↔ ∀ x ∈ dom f, f.x is integer`. -/
theorem def11 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isIntValued f ↔ ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → INT_1.isInteger (FUNCT_1.apply f x) := by
  constructor
  · intro h x hx; exact h _ (apply_mem_rng hf hx)
  · intro h y hy; rcases rng_eq_image_apply hf hy with ⟨x, hx, rfl⟩; exact h x hx

/-- `VALUED_0:def 12`: For a function `f`, `f is natural-valued ↔ ∀ x ∈ dom f, f.x is natural`. -/
theorem def12 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isNaturalValued f ↔ ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → ORDINAL1.isNatural (FUNCT_1.apply f x) := by
  constructor
  · intro h x hx; exact h _ (apply_mem_rng hf hx)
  · intro h y hy; rcases rng_eq_image_apply hf hy with ⟨x, hx, rfl⟩; exact h x hx

/-- `VALUED_0:7`: For a function `f`, `f is complex-valued ↔ ∀ x, f.x is complex`. -/
theorem th7 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isComplexValued f ↔ ∀ x : TarskiSet.{u}, XCMPLX_0.isComplex (FUNCT_1.apply f x) := by
  rw [def7 hf]
  constructor
  · intro h x
    by_cases hx : x ∈ RELAT_1.dom f
    · exact h x hx
    · rw [FUNCT_1.apply_of_not_mem hx]; exact XREAL_0.real_isComplex (NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  · intro h x _; exact h x

/-- `VALUED_0:8`: For a function `f`, `f is ext-real-valued ↔ ∀ x, f.x is ext-real`. -/
theorem th8 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isExtRealValued f ↔ ∀ x : TarskiSet.{u}, XXREAL_0.isExtReal (FUNCT_1.apply f x) := by
  rw [def8 hf]
  constructor
  · intro h x
    by_cases hx : x ∈ RELAT_1.dom f
    · exact h x hx
    · rw [FUNCT_1.apply_of_not_mem hx]; exact XREAL_0.real_isExtReal (NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT)
  · intro h x _; exact h x

/-- `VALUED_0:9`: For a function `f`, `f is real-valued ↔ ∀ x, f.x is real`. -/
theorem th9 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isRealValued f ↔ ∀ x : TarskiSet.{u}, XREAL_0.isReal (FUNCT_1.apply f x) := by
  rw [def9 hf]
  constructor
  · intro h x
    by_cases hx : x ∈ RELAT_1.dom f
    · exact h x hx
    · rw [FUNCT_1.apply_of_not_mem hx]; exact NUMBERS.NAT_sub_REAL ∅ NUMBERS.zero_mem_NAT
  · intro h x _; exact h x

/-- `VALUED_0:10`: For a function `f`, `f is RAT-valued ↔ ∀ x, f.x is rational`. -/
theorem th10 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isRatValued f ↔ ∀ x : TarskiSet.{u}, RAT_1.isRational (FUNCT_1.apply f x) := by
  rw [def10 hf]
  constructor
  · intro h x
    by_cases hx : x ∈ RELAT_1.dom f
    · exact h x hx
    · rw [FUNCT_1.apply_of_not_mem hx]; exact RAT_1.zero_isRational
  · intro h x _; exact h x

/-- `VALUED_0:11`: For a function `f`, `f is INT-valued ↔ ∀ x, f.x is integer`. -/
theorem th11 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isIntValued f ↔ ∀ x : TarskiSet.{u}, INT_1.isInteger (FUNCT_1.apply f x) := by
  rw [def11 hf]
  constructor
  · intro h x
    by_cases hx : x ∈ RELAT_1.dom f
    · exact h x hx
    · rw [FUNCT_1.apply_of_not_mem hx]; exact INT_1.zero_isInteger
  · intro h x _; exact h x

/-- `VALUED_0:12`: For a function `f`, `f is natural-valued ↔ ∀ x, f.x is natural`. -/
theorem th12 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    isNaturalValued f ↔ ∀ x : TarskiSet.{u}, ORDINAL1.isNatural (FUNCT_1.apply f x) := by
  rw [def12 hf]
  constructor
  · intro h x
    by_cases hx : x ∈ RELAT_1.dom f
    · exact h x hx
    · rw [FUNCT_1.apply_of_not_mem hx]; exact ORDINAL1.empty_isNatural
  · intro h x _; exact h x

private theorem nonempty_func_has_dom {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hne : ¬ XBOOLE_0.isEmpty f) : ∃ x0 : TarskiSet.{u}, x0 ∈ RELAT_1.dom f := by
  rcases Classical.byContradiction (fun hno => hne hno) with ⟨p, hp⟩
  rcases hf.1 p hp with ⟨x, y, rfl⟩
  exact ⟨x, (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩⟩

/-- `VALUED_0:13`: A nonempty constant complex-valued function takes a constant complex value. -/
theorem th13 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : ¬ XBOOLE_0.isEmpty f)
    (hc : FUNCT_1.isConstant f) (hv : isComplexValued f) :
    ∃ r : TarskiSet.{u}, XCMPLX_0.isComplex r ∧
      ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = r := by
  rcases nonempty_func_has_dom hf hne with ⟨x0, hx0⟩
  exact ⟨FUNCT_1.apply f x0, (def7 hf).mp hv x0 hx0, fun x hx => hc x x0 hx hx0⟩

/-- `VALUED_0:14`: A nonempty constant ext-real-valued function takes a constant ext-real value. -/
theorem th14 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : ¬ XBOOLE_0.isEmpty f)
    (hc : FUNCT_1.isConstant f) (hv : isExtRealValued f) :
    ∃ r : TarskiSet.{u}, XXREAL_0.isExtReal r ∧
      ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = r := by
  rcases nonempty_func_has_dom hf hne with ⟨x0, hx0⟩
  exact ⟨FUNCT_1.apply f x0, (def8 hf).mp hv x0 hx0, fun x hx => hc x x0 hx hx0⟩

/-- `VALUED_0:15`: A nonempty constant real-valued function takes a constant real value. -/
theorem th15 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : ¬ XBOOLE_0.isEmpty f)
    (hc : FUNCT_1.isConstant f) (hv : isRealValued f) :
    ∃ r : TarskiSet.{u}, XREAL_0.isReal r ∧
      ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = r := by
  rcases nonempty_func_has_dom hf hne with ⟨x0, hx0⟩
  exact ⟨FUNCT_1.apply f x0, (def9 hf).mp hv x0 hx0, fun x hx => hc x x0 hx hx0⟩

/-- `VALUED_0:16`: A nonempty constant RAT-valued function takes a constant rational value. -/
theorem th16 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : ¬ XBOOLE_0.isEmpty f)
    (hc : FUNCT_1.isConstant f) (hv : isRatValued f) :
    ∃ r : TarskiSet.{u}, RAT_1.isRational r ∧
      ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = r := by
  rcases nonempty_func_has_dom hf hne with ⟨x0, hx0⟩
  exact ⟨FUNCT_1.apply f x0, (def10 hf).mp hv x0 hx0, fun x hx => hc x x0 hx hx0⟩

/-- `VALUED_0:17`: A nonempty constant INT-valued function takes a constant integer value. -/
theorem th17 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : ¬ XBOOLE_0.isEmpty f)
    (hc : FUNCT_1.isConstant f) (hv : isIntValued f) :
    ∃ r : TarskiSet.{u}, INT_1.isInteger r ∧
      ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = r := by
  rcases nonempty_func_has_dom hf hne with ⟨x0, hx0⟩
  exact ⟨FUNCT_1.apply f x0, (def11 hf).mp hv x0 hx0, fun x hx => hc x x0 hx hx0⟩

/-- `VALUED_0:18`: A nonempty constant natural-valued function takes a constant natural value. -/
theorem th18 {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) (hne : ¬ XBOOLE_0.isEmpty f)
    (hc : FUNCT_1.isConstant f) (hv : isNaturalValued f) :
    ∃ r : TarskiSet.{u}, ORDINAL1.isNatural r ∧
      ∀ x : TarskiSet.{u}, x ∈ RELAT_1.dom f → FUNCT_1.apply f x = r := by
  rcases nonempty_func_has_dom hf hne with ⟨x0, hx0⟩
  exact ⟨FUNCT_1.apply f x0, (def12 hf).mp hv x0 hx0, fun x hx => hc x x0 hx hx0⟩

/-! ## Monotonicity attributes (`Def13`–`Def16`) -/

/-- `VALUED_0:def 13`: `f is increasing`. -/
def isIncreasing (f : TarskiSet.{u}) : Prop :=
  ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
    e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 <ᵉ e2 →
      FUNCT_1.apply f e1 <ᵉ FUNCT_1.apply f e2

theorem def13 (f : TarskiSet.{u}) :
    isIncreasing f ↔ ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
      e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 <ᵉ e2 →
        FUNCT_1.apply f e1 <ᵉ FUNCT_1.apply f e2 := Iff.rfl

/-- `VALUED_0:def 14`: `f is decreasing`. -/
def isDecreasing (f : TarskiSet.{u}) : Prop :=
  ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
    e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 <ᵉ e2 →
      FUNCT_1.apply f e2 <ᵉ FUNCT_1.apply f e1

theorem def14 (f : TarskiSet.{u}) :
    isDecreasing f ↔ ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
      e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 <ᵉ e2 →
        FUNCT_1.apply f e2 <ᵉ FUNCT_1.apply f e1 := Iff.rfl

/-- `VALUED_0:def 15`: `f is non-decreasing`. -/
def isNonDecreasing (f : TarskiSet.{u}) : Prop :=
  ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
    e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 ≤ᵉ e2 →
      FUNCT_1.apply f e1 ≤ᵉ FUNCT_1.apply f e2

theorem def15 (f : TarskiSet.{u}) :
    isNonDecreasing f ↔ ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
      e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 ≤ᵉ e2 →
        FUNCT_1.apply f e1 ≤ᵉ FUNCT_1.apply f e2 := Iff.rfl

/-- `VALUED_0:def 16`: `f is non-increasing`. -/
def isNonIncreasing (f : TarskiSet.{u}) : Prop :=
  ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
    e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 ≤ᵉ e2 →
      FUNCT_1.apply f e2 ≤ᵉ FUNCT_1.apply f e1

theorem def16 (f : TarskiSet.{u}) :
    isNonIncreasing f ↔ ∀ e1 e2 : TarskiSet.{u}, XXREAL_0.isExtReal e1 → XXREAL_0.isExtReal e2 →
      e1 ∈ RELAT_1.dom f → e2 ∈ RELAT_1.dom f → e1 ≤ᵉ e2 →
        FUNCT_1.apply f e2 ≤ᵉ FUNCT_1.apply f e1 := Iff.rfl

theorem increasing_isNonDecreasing {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hv : isExtRealValued f) (hinc : isIncreasing f) : isNonDecreasing f := by
  intro e1 e2 he1 he2 h1 h2 hle
  by_cases heq : e1 = e2
  · rw [heq]; exact XXREAL_0.le_refl ((def8 hf).mp hv e2 h2)
  · exact (hinc e1 e2 he1 he2 h1 h2 ⟨hle, heq⟩).1

theorem decreasing_isNonIncreasing {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hv : isExtRealValued f) (hdec : isDecreasing f) : isNonIncreasing f := by
  intro e1 e2 he1 he2 h1 h2 hle
  by_cases heq : e1 = e2
  · rw [heq]; exact XXREAL_0.le_refl ((def8 hf).mp hv e2 h2)
  · exact (hdec e1 e2 he1 he2 h1 h2 ⟨hle, heq⟩).1

theorem constant_isNonDecreasing {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hv : isExtRealValued f) (hc : FUNCT_1.isConstant f) : isNonDecreasing f := by
  intro e1 e2 _ _ h1 h2 _
  rw [hc e1 e2 h1 h2]; exact XXREAL_0.le_refl ((def8 hf).mp hv e2 h2)

theorem constant_isNonIncreasing {f : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hv : isExtRealValued f) (hc : FUNCT_1.isConstant f) : isNonIncreasing f := by
  intro e1 e2 _ _ h1 h2 _
  rw [hc e1 e2 h1 h2]; exact XXREAL_0.le_refl ((def8 hf).mp hv e2 h2)

theorem id_isIncreasing {X : TarskiSet.{u}} : isIncreasing (RELAT_1.id X) := by
  intro e1 e2 _ _ h1 h2 hlt
  rw [(RELAT_1.th45 (X := X)).1] at h1 h2
  rw [FUNCT_1.th18 h1, FUNCT_1.th18 h2]
  exact hlt

theorem comp_increasing_increasing {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hg : FUNCT_1.isFunction g)
    (hvf : isExtRealValued f)
    (hincf : isIncreasing f) (hincg : isIncreasing g) :
    isIncreasing (RELAT_1.comp f g) := by
  intro e1 e2 he1 he2 h1 h2 hlt
  have h1' := (FUNCT_1.th11 hf.2).mp h1
  have h2' := (FUNCT_1.th11 hf.2).mp h2
  rw [FUNCT_1.th12 hf.2 hg.2 h1, FUNCT_1.th12 hf.2 hg.2 h2]
  exact hincg _ _ ((def8 hf).mp hvf e1 h1'.1) ((def8 hf).mp hvf e2 h2'.1)
    h1'.2 h2'.2 (hincf e1 e2 he1 he2 h1'.1 h2'.1 hlt)

/-! ## Subsequences (`Def17`, `Lm1`, `Th19`–`Th32`) -/

/-- `VALUED_0:def 17`: Mode `subsequence of s` for a `ManySortedSet of NAT`.
In Mizar `s * N` is Lean `RELAT_1.comp N s`. -/
def isSubsequence (s t : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet ORDINAL1.omega t ∧
    ∃ N : TarskiSet.{u}, NAT_1.isSequence ORDINAL1.omega N ∧ isIncreasing N ∧
      t = RELAT_1.comp N s

theorem def17 {s t : TarskiSet.{u}} :
    isSubsequence s t ↔ PBOOLE.isManySortedSet ORDINAL1.omega t ∧
      ∃ N : TarskiSet.{u}, NAT_1.isSequence ORDINAL1.omega N ∧ isIncreasing N ∧
        t = RELAT_1.comp N s := Iff.rfl

/-- `VALUED_0:Lm1`: Every subsequence `s` of `M` satisfies `rng s ⊆ rng M`. -/
theorem lm1 {M s : TarskiSet.{u}} (hs : isSubsequence M s) :
    RELAT_1.rng s ⊆ RELAT_1.rng M := by
  rcases hs.2 with ⟨N, _, _, rfl⟩
  exact RELAT_1.th26

/-- Redefinition: `s * N` (`RELAT_1.comp N s`) is a subsequence of `s` for increasing `N : sequence of NAT`. -/
theorem comp_isSubsequence {X s N : TarskiSet.{u}} (hX : X ≠ ∅)
    (hs : NAT_1.isSequence X s) (hN : NAT_1.isSequence ORDINAL1.omega N) (hinc : isIncreasing N) :
    isSubsequence s (RELAT_1.comp N s) := by
  have hfs := FUNCT_2.functionOf_isFunction hs
  have hfN := FUNCT_2.functionOf_isFunction hN
  have hdom_s : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
  have hdom_N : RELAT_1.dom N = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hN (fun h =>
    (XBOOLE_0.empty_iff ∅).mp (h ▸ NUMBERS.zero_mem_NAT))
  have hrng_N : RELAT_1.rng N ⊆ RELAT_1.dom s := by
    rw [hdom_s]; exact FUNCT_2.functionOf_rng_sub hN
  have hdom_comp : RELAT_1.dom (RELAT_1.comp N s) = ORDINAL1.omega := by
    rw [RELAT_1.th27 hrng_N, hdom_N]
  exact ⟨⟨FUNCT_1.comp_isFunction hfN hfs, hdom_comp⟩, N, hN, hinc, rfl⟩

/-- Redefinition: `s ^\ k` is a subsequence of `s`. -/
theorem shift_isSubsequence {X s k : TarskiSet.{u}} (hX : X ≠ ∅)
    (hs : NAT_1.isSequence X s) (hk : ORDINAL1.isNatural k) :
    isSubsequence s (NAT_1.shift s k) := by
  let N := PBOOLE.msLambda ORDINAL1.omega (fun n => n +ᶜ k)
  have hN_ms : PBOOLE.isManySortedSet ORDINAL1.omega N := PBOOLE.msLambda_isManySortedSet ORDINAL1.omega _
  have hN_seq : NAT_1.isSequence ORDINAL1.omega N := by
    refine FUNCT_2.functionOf_of hN_ms.1 hN_ms.2 ?_
    intro y hy
    rcases rng_eq_image_apply hN_ms.1 hy with ⟨n, hn, rfl⟩
    rw [hN_ms.2] at hn
    rw [PBOOLE.msLambda_apply _ hn]
    exact NAT_1.add_mem_NAT ((ORDINAL1.def12 n).mpr hn) hk
  have hN_inc : isIncreasing N := by
    intro e1 e2 _ _ h1 h2 hlt
    rw [hN_ms.2] at h1 h2
    rw [PBOOLE.msLambda_apply _ h1, PBOOLE.msLambda_apply _ h2]
    have hr1 : XREAL_0.isReal e1 := NUMBERS.NAT_sub_REAL e1 h1
    have hr2 : XREAL_0.isReal e2 := NUMBERS.NAT_sub_REAL e2 h2
    have hrk : XREAL_0.isReal k := NUMBERS.NAT_sub_REAL k ((ORDINAL1.def12 k).mp hk)
    exact ⟨(XREAL_1.th6 hr1 hr2 hrk).mp hlt.1,
      fun heq => hlt.2 (XCMPLX_1.th2 (XREAL_0.real_isComplex hr1)
        (XREAL_0.real_isComplex hr2) (XREAL_0.real_isComplex hrk) heq)⟩
  have hshift_eq : NAT_1.shift s k = RELAT_1.comp N s := by
    have hfs := FUNCT_2.functionOf_isFunction hs
    have hdom_s : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
    have hsh_ms := NAT_1.shift_isManySortedSet s k
    have hdom_comp : RELAT_1.dom (RELAT_1.comp N s) = ORDINAL1.omega := by
      rw [RELAT_1.th27 (by rw [hdom_s]; exact FUNCT_2.functionOf_rng_sub hN_seq), hN_ms.2]
    refine FUNCT_1.th2 hsh_ms.1 (FUNCT_1.comp_isFunction hN_ms.1 hfs) (hsh_ms.2.trans hdom_comp.symm) ?_
    intro n hn
    rw [hsh_ms.2] at hn
    rw [NAT_1.def3 s k ((ORDINAL1.def12 n).mpr hn),
      FUNCT_1.th12 hN_ms.1.2 hfs.2 (hdom_comp.symm ▸ hn),
      PBOOLE.msLambda_apply _ hn]
  exact ⟨NAT_1.shift_isManySortedSet s k, N, hN_seq, hN_inc, hshift_eq⟩

/-- `VALUED_0:19`: Every sequence `ss` is a subsequence of itself. -/
theorem th19 {X ss : TarskiSet.{u}} (hX : X ≠ ∅) (hss : NAT_1.isSequence X ss) :
    isSubsequence ss ss := by
  have hfs := FUNCT_2.functionOf_isFunction hss
  have hdom_ss : RELAT_1.dom ss = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hss hX
  have hid_f : FUNCT_1.isFunction (RELAT_1.id ORDINAL1.omega) := FUNCT_1.id_isFunction ORDINAL1.omega
  have hid_seq : NAT_1.isSequence ORDINAL1.omega (RELAT_1.id ORDINAL1.omega) :=
    FUNCT_2.functionOf_of hid_f (RELAT_1.th45 (X := ORDINAL1.omega)).1
      (by rw [(RELAT_1.th45 (X := ORDINAL1.omega)).2])
  have heq : ss = RELAT_1.comp (RELAT_1.id ORDINAL1.omega) ss := by
    have hdom_c : RELAT_1.dom (RELAT_1.comp (RELAT_1.id ORDINAL1.omega) ss) = ORDINAL1.omega := by
      rw [RELAT_1.th27 (by rw [(RELAT_1.th45 (X := ORDINAL1.omega)).2, hdom_ss]),
        (RELAT_1.th45 (X := ORDINAL1.omega)).1]
    refine FUNCT_1.th2 hfs (FUNCT_1.comp_isFunction hid_f hfs) (hdom_ss.trans hdom_c.symm) ?_
    intro n hn
    rw [hdom_ss] at hn
    rw [FUNCT_1.th12 hid_f.2 hfs.2 (hdom_c.symm ▸ hn), FUNCT_1.th18 hn]
  exact ⟨⟨hfs, hdom_ss⟩, RELAT_1.id ORDINAL1.omega, hid_seq, id_isIncreasing, heq⟩

/-- `VALUED_0:20`: Transitivity of `isSubsequence`. -/
theorem th20 {ss1 ss2 ss3 : TarskiSet.{u}}
    (h12 : isSubsequence ss2 ss1) (h23 : isSubsequence ss3 ss2) :
    isSubsequence ss3 ss1 := by
  rcases h12.2 with ⟨N1, hN1_seq, hN1_inc, rfl⟩
  rcases h23.2 with ⟨N2, hN2_seq, hN2_inc, rfl⟩
  have hfN1 := FUNCT_2.functionOf_isFunction hN1_seq
  have hfN2 := FUNCT_2.functionOf_isFunction hN2_seq
  have hne_omega : (ORDINAL1.omega : TarskiSet.{u}) ≠ ∅ := fun h =>
    (XBOOLE_0.empty_iff ∅).mp (h ▸ NUMBERS.zero_mem_NAT)
  have hdom1 : RELAT_1.dom N1 = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hN1_seq hne_omega
  have hdom2 : RELAT_1.dom N2 = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hN2_seq hne_omega
  have hrng1 : RELAT_1.rng N1 ⊆ ORDINAL1.omega := FUNCT_2.functionOf_rng_sub hN1_seq
  have hrng2 : RELAT_1.rng N2 ⊆ ORDINAL1.omega := FUNCT_2.functionOf_rng_sub hN2_seq
  have hcomp_seq : NAT_1.isSequence ORDINAL1.omega (RELAT_1.comp N1 N2) :=
    FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hfN1 hfN2)
      (by rw [RELAT_1.th27 (hdom2.symm ▸ hrng1), hdom1])
      (XBOOLE_1.th1 RELAT_1.th26 hrng2)
  have hcomp_inc : isIncreasing (RELAT_1.comp N1 N2) :=
    comp_increasing_increasing hfN1 hfN2
      (realValued_isExtRealValued (ratValued_isRealValued (intValued_isRatValued (naturalValued_isIntValued hrng1))))
      hN1_inc hN2_inc
  refine ⟨h12.1, RELAT_1.comp N1 N2, hcomp_seq, hcomp_inc, ?_⟩
  exact RELAT_1.th36.symm

/-- `VALUED_0:21`: `ss1 is subsequence of ss → rng ss1 ⊆ rng ss`. -/
theorem th21 {ss ss1 : TarskiSet.{u}} (h : isSubsequence ss ss1) :
    RELAT_1.rng ss1 ⊆ RELAT_1.rng ss := lm1 h

/-- Cluster registration: subsequence of a constant sequence is constant. -/
theorem subsequence_constant {s s1 : TarskiSet.{u}} (hs : FUNCT_1.isFunction s)
    (hc : FUNCT_1.isConstant s) (hsub : isSubsequence s s1) : FUNCT_1.isConstant s1 := by
  rcases hsub.2 with ⟨N, hN_seq, _, rfl⟩
  have hfN := FUNCT_2.functionOf_isFunction hN_seq
  intro x1 x2 hx1 hx2
  have h1 := (FUNCT_1.th11 hfN.2).mp hx1
  have h2 := (FUNCT_1.th11 hfN.2).mp hx2
  rw [FUNCT_1.th12 hfN.2 hs.2 hx1, FUNCT_1.th12 hfN.2 hs.2 hx2]
  exact hc _ _ h1.2 h2.2

/-- `VALUED_0:22`: If `rng s ⊆ dom h` and `s1` is a subsequence of `s`, then `h /* s1`
is a subsequence of `h /* s`. -/
theorem th22 {h s s1 : TarskiSet.{u}} (hh : FUNCT_1.isFunction h)
    (hrng : RELAT_1.rng s ⊆ RELAT_1.dom h) (hsub : isSubsequence s s1) :
    isSubsequence (FUNCT_2.composeAlong h s) (FUNCT_2.composeAlong h s1) := by
  rcases hsub.2 with ⟨N, hN_seq, hN_inc, hs1_eq⟩
  have hms1 := hsub.1
  have hrng1 : RELAT_1.rng s1 ⊆ RELAT_1.dom h := XBOOLE_1.th1 (th21 hsub) hrng
  have hdom_c : RELAT_1.dom (FUNCT_2.composeAlong h s1) = ORDINAL1.omega := by
    unfold FUNCT_2.composeAlong
    rw [RELAT_1.th27 hrng1, hms1.2]
  refine ⟨⟨FUNCT_1.comp_isFunction hms1.1 hh, hdom_c⟩, N, hN_seq, hN_inc, ?_⟩
  unfold FUNCT_2.composeAlong
  rw [hs1_eq]
  exact RELAT_1.th36

/-- Redefinition: For a `ManySortedSet of NAT` `s`, `s is constant ↔ ∃ x, ∀ n ∈ NAT, s.n = x`. -/
theorem constant_seq_iff {s : TarskiSet.{u}} (hs : PBOOLE.isManySortedSet ORDINAL1.omega s) :
    FUNCT_1.isConstant s ↔ ∃ x : TarskiSet.{u}, ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → FUNCT_1.apply s n = x := by
  constructor
  · intro hc
    refine ⟨FUNCT_1.apply s ∅, fun n hn => ?_⟩
    exact hc n ∅ (hs.2.symm ▸ (ORDINAL1.def12 n).mp hn) (hs.2.symm ▸ NUMBERS.zero_mem_NAT)
  · rintro ⟨x, hx⟩ n1 n2 h1 h2
    rw [hs.2] at h1 h2
    rw [hx n1 ((ORDINAL1.def12 n1).mpr h1), hx n2 ((ORDINAL1.def12 n2).mpr h2)]

/-- `VALUED_0:23`: For a constant sequence `s` and `i, j ∈ NAT`, `s.i = s.j`. -/
theorem th23 {X s i j : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hc : FUNCT_1.isConstant s) (hi : ORDINAL1.isNatural i) (hj : ORDINAL1.isNatural j) :
    FUNCT_1.apply s i = FUNCT_1.apply s j := by
  have hdom : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
  exact hc i j (hdom.symm ▸ (ORDINAL1.def12 i).mp hi) (hdom.symm ▸ (ORDINAL1.def12 j).mp hj)

/-- `VALUED_0:24`: If `∀ i j ∈ NAT, s.i = s.j`, then `s` is constant. -/
theorem th24 {X s : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hall : ∀ i j : TarskiSet.{u}, ORDINAL1.isNatural i → ORDINAL1.isNatural j →
      FUNCT_1.apply s i = FUNCT_1.apply s j) : FUNCT_1.isConstant s := by
  have hdom : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
  intro n1 n2 h1 h2
  rw [hdom] at h1 h2
  exact hall n1 n2 ((ORDINAL1.def12 n1).mpr h1) ((ORDINAL1.def12 n2).mpr h2)

/-- `VALUED_0:25`: If `∀ i ∈ NAT, s.i = s.(i + 1)`, then `s` is constant. -/
theorem th25 {X s : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hstep : ∀ i : TarskiSet.{u}, ORDINAL1.isNatural i →
      FUNCT_1.apply s i = FUNCT_1.apply s (i +ᶜ FUNCT_3.one)) : FUNCT_1.isConstant s := by
  have hall0 : ∀ n : TarskiSet.{u}, n ∈ ORDINAL1.omega → FUNCT_1.apply s n = FUNCT_1.apply s ∅ :=
    NAT_1.sch_Ind (fun n => FUNCT_1.apply s n = FUNCT_1.apply s ∅) rfl
      (fun k hk ih => (hstep k hk).symm.trans ih)
  refine th24 hX hs fun i j hi hj => ?_
  rw [hall0 i ((ORDINAL1.def12 i).mp hi), hall0 j ((ORDINAL1.def12 j).mp hj)]

/-- `VALUED_0:26`: If `s` is constant and `s1` is a subsequence of `s`, then `s = s1`. -/
theorem th26 {X s s1 : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hc : FUNCT_1.isConstant s) (hsub : isSubsequence s s1) : s = s1 := by
  rcases hsub.2 with ⟨N, hN_seq, _, rfl⟩
  have hfs := FUNCT_2.functionOf_isFunction hs
  have hfN := FUNCT_2.functionOf_isFunction hN_seq
  have hdom_s : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
  have hdom_c : RELAT_1.dom (RELAT_1.comp N s) = ORDINAL1.omega := hsub.1.2
  refine FUNCT_1.th2 hfs (FUNCT_1.comp_isFunction hfN hfs) (hdom_s.trans hdom_c.symm) ?_
  intro n hn
  rw [hdom_s] at hn
  have hnc : n ∈ RELAT_1.dom (RELAT_1.comp N s) := hdom_c.symm ▸ hn
  rw [FUNCT_1.th12 hfN.2 hfs.2 hnc]
  exact hc n (FUNCT_1.apply N n) (hdom_s.symm ▸ hn) ((FUNCT_1.th11 hfN.2).mp hnc).2

/-- `VALUED_0:27`: If `rng s ⊆ dom h`, then `(h /* s) ^\ n = h /* (s ^\ n)`. -/
theorem th27 {X h s n : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hh : FUNCT_1.isFunction h) (hrng : RELAT_1.rng s ⊆ RELAT_1.dom h) (hn : ORDINAL1.isNatural n) :
    NAT_1.shift (FUNCT_2.composeAlong h s) n = FUNCT_2.composeAlong h (NAT_1.shift s n) := by
  have hfs := FUNCT_2.functionOf_isFunction hs
  have hdom_s : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
  have hsh_ms := NAT_1.shift_isManySortedSet s n
  have hlhs_ms := NAT_1.shift_isManySortedSet (FUNCT_2.composeAlong h s) n
  have hrng_sh : RELAT_1.rng (NAT_1.shift s n) ⊆ RELAT_1.dom h :=
    XBOOLE_1.th1 (th21 (shift_isSubsequence hX hs hn)) hrng
  have hdom_rhs : RELAT_1.dom (FUNCT_2.composeAlong h (NAT_1.shift s n)) = ORDINAL1.omega := by
    unfold FUNCT_2.composeAlong; rw [RELAT_1.th27 hrng_sh, hsh_ms.2]
  have hdom_hs : RELAT_1.dom (FUNCT_2.composeAlong h s) = ORDINAL1.omega := by
    unfold FUNCT_2.composeAlong; rw [RELAT_1.th27 hrng, hdom_s]
  refine FUNCT_1.th2 hlhs_ms.1 (FUNCT_1.comp_isFunction hsh_ms.1 hh) (hlhs_ms.2.trans hdom_rhs.symm) ?_
  intro m hm
  rw [hlhs_ms.2] at hm
  have hmn_nat : ORDINAL1.isNatural m := (ORDINAL1.def12 m).mpr hm
  have hmpn_mem : m +ᶜ n ∈ ORDINAL1.omega := NAT_1.add_mem_NAT hmn_nat hn
  rw [NAT_1.def3 (FUNCT_2.composeAlong h s) n hmn_nat]
  unfold FUNCT_2.composeAlong
  rw [FUNCT_1.th12 hfs.2 hh.2 (hdom_hs.symm ▸ hmpn_mem),
    FUNCT_1.th12 hsh_ms.1.2 hh.2 (hdom_rhs.symm ▸ hm),
    NAT_1.def3 s n hmn_nat]

/-- `VALUED_0:28`: For a sequence `s` and `n ∈ NAT`, `s.n ∈ rng s`. -/
theorem th28 {X s n : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hn : ORDINAL1.isNatural n) : FUNCT_1.apply s n ∈ RELAT_1.rng s := by
  have hdom_s : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
  exact apply_mem_rng (FUNCT_2.functionOf_isFunction hs) (hdom_s.symm ▸ (ORDINAL1.def12 n).mp hn)

/-- `VALUED_0:29`: If `h` is a total function on `X`, then `h /* (s ^\ n) = (h /* s) ^\ n`. -/
theorem th29 {X h s n : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hh : FUNCT_1.isFunction h) (htot : RELAT_1.dom h = X) (hn : ORDINAL1.isNatural n) :
    FUNCT_2.composeAlong h (NAT_1.shift s n) = NAT_1.shift (FUNCT_2.composeAlong h s) n := by
  have hrng : RELAT_1.rng s ⊆ RELAT_1.dom h := by
    rw [htot]; exact FUNCT_2.functionOf_rng_sub hs
  exact (th27 hX hs hh hrng hn).symm

/-- `VALUED_0:30`: If `rng s ⊆ dom h`, then `h .: (rng s) = rng (h /* s)`. -/
theorem th30 {X h s : TarskiSet.{u}} (hX : X ≠ ∅) (hs : NAT_1.isSequence X s)
    (hh : FUNCT_1.isFunction h) (hrng : RELAT_1.rng s ⊆ RELAT_1.dom h) :
    RELAT_1.image h (RELAT_1.rng s) = RELAT_1.rng (FUNCT_2.composeAlong h s) := by
  have hfs := FUNCT_2.functionOf_isFunction hs
  have hdom_s : RELAT_1.dom s = ORDINAL1.omega := FUNCT_2.functionOf_dom_eq hs hX
  have hdom_hs : RELAT_1.dom (FUNCT_2.composeAlong h s) = ORDINAL1.omega := by
    unfold FUNCT_2.composeAlong; rw [RELAT_1.th27 hrng, hdom_s]
  refine TARSKI.extensionality fun r => ⟨?_, ?_⟩
  · intro hr
    rcases (RELAT_1.def13 h (RELAT_1.rng s) r).mp hr with ⟨p, hpr, hp_rng⟩
    rcases rng_eq_image_apply hfs hp_rng with ⟨n, hn, rfl⟩
    have hr_eq : r = FUNCT_1.apply h (FUNCT_1.apply s n) := (FUNCT_1.apply_of_mem hh.2 hpr).symm
    rw [hdom_s] at hn
    have hnc : n ∈ RELAT_1.dom (FUNCT_2.composeAlong h s) := hdom_hs.symm ▸ hn
    have hval : FUNCT_1.apply (FUNCT_2.composeAlong h s) n = r := by
      unfold FUNCT_2.composeAlong
      rw [FUNCT_1.th12 hfs.2 hh.2 hnc, ← hr_eq]
    rw [← hval]
    exact apply_mem_rng (FUNCT_1.comp_isFunction hfs hh) hnc
  · intro hr
    rcases rng_eq_image_apply (FUNCT_1.comp_isFunction hfs hh) hr with ⟨n, hn, rfl⟩
    have hn_omega : n ∈ ORDINAL1.omega := hdom_hs ▸ hn
    have hsn_rng : FUNCT_1.apply s n ∈ RELAT_1.rng s :=
      apply_mem_rng hfs (hdom_s.symm ▸ hn_omega)
    have hsn_dom : FUNCT_1.apply s n ∈ RELAT_1.dom h := hrng _ hsn_rng
    rw [FUNCT_1.th12 hfs.2 hh.2 hn]
    exact (RELAT_1.def13 h (RELAT_1.rng s) _).mpr ⟨FUNCT_1.apply s n, FUNCT_1.apply_spec hsn_dom, hsn_rng⟩

/-- `VALUED_0:31`: If `rng s ⊆ dom (h2 * h1)`, then `h2 /* (h1 /* s) = (h2 * h1) /* s`.
(In Lean: `h2 * h1 = RELAT_1.comp h1 h2`.) -/
theorem th31 {h1 h2 s : TarskiSet.{u}} :
    FUNCT_2.composeAlong h2 (FUNCT_2.composeAlong h1 s) =
      FUNCT_2.composeAlong (RELAT_1.comp h1 h2) s := by
  unfold FUNCT_2.composeAlong
  exact RELAT_1.th36

/-- `VALUED_0:def 18`: `f is zeroed ↔ f.{} = 0`. -/
def isZeroed (f : TarskiSet.{u}) : Prop := FUNCT_1.apply f ∅ = ∅

theorem def18 (f : TarskiSet.{u}) : isZeroed f ↔ FUNCT_1.apply f ∅ = ∅ := Iff.rfl

/-- Cluster registrations: `COMPLEX-valued -> complex-valued`, etc. -/
theorem Xvalued_COMPLEX_isComplexValued {R : TarskiSet.{u}} (h : RELAT_1.isXvalued R NUMBERS.COMPLEX) :
    isComplexValued R := h
theorem Xvalued_ExtREAL_isExtRealValued {R : TarskiSet.{u}} (h : RELAT_1.isXvalued R NUMBERS.ExtREAL) :
    isExtRealValued R := h
theorem Xvalued_REAL_isRealValued {R : TarskiSet.{u}} (h : RELAT_1.isXvalued R NUMBERS.REAL) :
    isRealValued R := h
theorem Xvalued_NAT_isNaturalValued {R : TarskiSet.{u}} (h : RELAT_1.isXvalued R NUMBERS.NAT) :
    isNaturalValued R := h

/-- `VALUED_0:32`: For any `ManySortedSet of NAT` `M` and subsequence `s` of `M`, `rng s ⊆ rng M`. -/
theorem th32 {M s : TarskiSet.{u}} (hs : isSubsequence M s) :
    RELAT_1.rng s ⊆ RELAT_1.rng M := lm1 hs

/-- Cluster registration: for every set `X`, there exists a natural-valued `ManySortedSet of X`. -/
theorem exists_naturalValued_manySortedSet (X : TarskiSet.{u}) :
    ∃ f : TarskiSet.{u}, PBOOLE.isManySortedSet X f ∧ isNaturalValued f := by
  refine ⟨PBOOLE.msLambda X (fun _ => ∅), PBOOLE.msLambda_isManySortedSet X _, ?_⟩
  have hms := PBOOLE.msLambda_isManySortedSet X (fun _ => (∅ : TarskiSet.{u}))
  refine (def12 hms.1).mpr fun x hx => ?_
  rw [hms.2] at hx
  rw [PBOOLE.msLambda_apply _ hx]
  exact ORDINAL1.empty_isNatural

end VALUED_0
