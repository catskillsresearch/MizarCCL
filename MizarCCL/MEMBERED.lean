/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/membered.miz`.
Authors: Andrzej Trybulec (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.AXIOMS
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.RAT_1

/-!
# On the Sets in Which All the Elements Are Numbers

1–1 Lean rendering of Mizar article `MEMBERED`
(`vendor/mml/membered.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 59 in `mizarccl_translation_order.yaml`).

Covers:
- All 37 theorems (`th1`–`th37`, 0 canceled);
- All 7 attribute definitions (`def1`–`def6`: `isComplexMembered`, `isExtRealMembered`,
  `isRealMembered`, `isRationalMembered`, `isIntegerMembered`, `isNaturalMembered`;
  and `isAddClosed` / `def13`);
- All 18 predicate redefinitions (`def7`–`def12` for `⊆`, plus `=` and `meets` for all 6 classes);
- All 6 separation schemes (`sch_CMSeparation`, `sch_EMSeparation`, `sch_RMSeparation`,
  `sch_WMSeparation`, `sch_IMSeparation`, `sch_NMSeparation`);
- All cluster registrations (hierarchy implications, standard number sets, element typing,
  empty/singleton/pair/triple sets, subsets, `∪`, `∩`, `\`, `∆`, `Element of NAT`, and `add-closed`).
-/

@[expose] public section

universe u

open TarskiSet TARSKI

namespace MEMBERED

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infix:50 " ≤ᵉ " => XXREAL_0.le

/-! ## Definitions `Def1`–`Def6`: `*-membered` attributes -/

/-- `MEMBERED:def 1`: Every element of `X` is complex. -/
def isComplexMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x : TarskiSet.{u}, x ∈ X → XCMPLX_0.isComplex x

theorem def1 (X : TarskiSet.{u}) :
    isComplexMembered X ↔ ∀ x : TarskiSet.{u}, x ∈ X → XCMPLX_0.isComplex x := Iff.rfl

/-- `MEMBERED:def 2`: Every element of `X` is ext-real. -/
def isExtRealMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x : TarskiSet.{u}, x ∈ X → XXREAL_0.isExtReal x

theorem def2 (X : TarskiSet.{u}) :
    isExtRealMembered X ↔ ∀ x : TarskiSet.{u}, x ∈ X → XXREAL_0.isExtReal x := Iff.rfl

/-- `MEMBERED:def 3`: Every element of `X` is real. -/
def isRealMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x : TarskiSet.{u}, x ∈ X → XREAL_0.isReal x

theorem def3 (X : TarskiSet.{u}) :
    isRealMembered X ↔ ∀ x : TarskiSet.{u}, x ∈ X → XREAL_0.isReal x := Iff.rfl

/-- `MEMBERED:def 4`: Every element of `X` is rational. -/
def isRationalMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x : TarskiSet.{u}, x ∈ X → RAT_1.isRational x

theorem def4 (X : TarskiSet.{u}) :
    isRationalMembered X ↔ ∀ x : TarskiSet.{u}, x ∈ X → RAT_1.isRational x := Iff.rfl

/-- `MEMBERED:def 5`: Every element of `X` is an integer. -/
def isIntegerMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x : TarskiSet.{u}, x ∈ X → INT_1.isInteger x

theorem def5 (X : TarskiSet.{u}) :
    isIntegerMembered X ↔ ∀ x : TarskiSet.{u}, x ∈ X → INT_1.isInteger x := Iff.rfl

/-- `MEMBERED:def 6`: Every element of `X` is a natural number. -/
def isNaturalMembered (X : TarskiSet.{u}) : Prop :=
  ∀ x : TarskiSet.{u}, x ∈ X → ORDINAL1.isNatural x

theorem def6 (X : TarskiSet.{u}) :
    isNaturalMembered X ↔ ∀ x : TarskiSet.{u}, x ∈ X → ORDINAL1.isNatural x := Iff.rfl

/-! ## Hierarchy and standard-set cluster registrations -/

theorem naturalMembered_isIntegerMembered {X : TarskiSet.{u}} (h : isNaturalMembered X) :
    isIntegerMembered X := fun x hx => INT_1.natural_isInteger (h x hx)

theorem integerMembered_isRationalMembered {X : TarskiSet.{u}} (h : isIntegerMembered X) :
    isRationalMembered X := fun x hx => RAT_1.integer_isRational (h x hx)

theorem rationalMembered_isRealMembered {X : TarskiSet.{u}} (h : isRationalMembered X) :
    isRealMembered X := fun x hx => RAT_1.rational_isReal (h x hx)

theorem realMembered_isExtRealMembered {X : TarskiSet.{u}} (h : isRealMembered X) :
    isExtRealMembered X := fun x hx => XREAL_0.real_isExtReal (h x hx)

theorem realMembered_isComplexMembered {X : TarskiSet.{u}} (h : isRealMembered X) :
    isComplexMembered X := fun x hx => XREAL_0.real_isComplex (h x hx)

theorem COMPLEX_isComplexMembered : isComplexMembered (NUMBERS.COMPLEX : TarskiSet.{u}) :=
  fun _ hx => hx
theorem ExtREAL_isExtRealMembered : isExtRealMembered (NUMBERS.ExtREAL : TarskiSet.{u}) :=
  fun _ hx => hx
theorem REAL_isRealMembered : isRealMembered (NUMBERS.REAL : TarskiSet.{u}) :=
  fun _ hx => hx
theorem RAT_isRationalMembered : isRationalMembered (NUMBERS.RAT : TarskiSet.{u}) :=
  fun _ hx => hx
theorem INT_isIntegerMembered : isIntegerMembered (NUMBERS.INT : TarskiSet.{u}) :=
  fun _ hx => hx
theorem NAT_isNaturalMembered : isNaturalMembered (NUMBERS.NAT : TarskiSet.{u}) :=
  fun _ hx => hx

theorem exists_nonempty_naturalMembered :
    ∃ X : TarskiSet.{u}, ¬ XBOOLE_0.isEmpty X ∧ isNaturalMembered X :=
  ⟨NUMBERS.NAT, fun h => h ⟨∅, NUMBERS.zero_mem_NAT⟩, NAT_isNaturalMembered⟩

/-! ## Theorems `Th1`–`Th24` -/

/-- `MEMBERED:1`: `X is complex-membered → X ⊆ COMPLEX`. -/
theorem th1 {X : TarskiSet.{u}} (h : isComplexMembered X) : X ⊆ NUMBERS.COMPLEX :=
  fun x hx => h x hx

/-- `MEMBERED:2`: `X is ext-real-membered → X ⊆ ExtREAL`. -/
theorem th2 {X : TarskiSet.{u}} (h : isExtRealMembered X) : X ⊆ NUMBERS.ExtREAL :=
  fun x hx => h x hx

/-- `MEMBERED:3`: `X is real-membered → X ⊆ REAL`. -/
theorem th3 {X : TarskiSet.{u}} (h : isRealMembered X) : X ⊆ NUMBERS.REAL :=
  fun x hx => h x hx

/-- `MEMBERED:4`: `X is rational-membered → X ⊆ RAT`. -/
theorem th4 {X : TarskiSet.{u}} (h : isRationalMembered X) : X ⊆ NUMBERS.RAT :=
  fun x hx => h x hx

/-- `MEMBERED:5`: `X is integer-membered → X ⊆ INT`. -/
theorem th5 {X : TarskiSet.{u}} (h : isIntegerMembered X) : X ⊆ NUMBERS.INT :=
  fun x hx => h x hx

/-- `MEMBERED:6`: `X is natural-membered → X ⊆ NAT`. -/
theorem th6 {X : TarskiSet.{u}} (h : isNaturalMembered X) : X ⊆ NUMBERS.NAT :=
  fun x hx => h x hx

/-- Cluster registration: `Element of X` is complex for complex-membered `X`. -/
theorem elem_complexMembered {X x : TarskiSet.{u}} (hX : isComplexMembered X) (hx : x ∈ X) :
    XCMPLX_0.isComplex x := hX x hx
/-- Cluster registration: `Element of X` is ext-real for ext-real-membered `X`. -/
theorem elem_extRealMembered {X x : TarskiSet.{u}} (hX : isExtRealMembered X) (hx : x ∈ X) :
    XXREAL_0.isExtReal x := hX x hx
/-- Cluster registration: `Element of X` is real for real-membered `X`. -/
theorem elem_realMembered {X x : TarskiSet.{u}} (hX : isRealMembered X) (hx : x ∈ X) :
    XREAL_0.isReal x := hX x hx
/-- Cluster registration: `Element of X` is rational for rational-membered `X`. -/
theorem elem_rationalMembered {X x : TarskiSet.{u}} (hX : isRationalMembered X) (hx : x ∈ X) :
    RAT_1.isRational x := hX x hx
/-- Cluster registration: `Element of X` is integer for integer-membered `X`. -/
theorem elem_integerMembered {X x : TarskiSet.{u}} (hX : isIntegerMembered X) (hx : x ∈ X) :
    INT_1.isInteger x := hX x hx
/-- Cluster registration: `Element of X` is natural for natural-membered `X`. -/
theorem elem_naturalMembered {X x : TarskiSet.{u}} (hX : isNaturalMembered X) (hx : x ∈ X) :
    ORDINAL1.isNatural x := hX x hx

/-- `MEMBERED:7`: Every nonempty complex-membered set contains a complex number. -/
theorem th7 {X : TarskiSet.{u}} (hne : ¬ XBOOLE_0.isEmpty X) (hX : isComplexMembered X) :
    ∃ c : TarskiSet.{u}, XCMPLX_0.isComplex c ∧ c ∈ X := by
  rcases Classical.byContradiction (fun hno => hne hno) with ⟨c, hc⟩
  exact ⟨c, hX c hc, hc⟩

/-- `MEMBERED:8`: Every nonempty ext-real-membered set contains an ext-real number. -/
theorem th8 {X : TarskiSet.{u}} (hne : ¬ XBOOLE_0.isEmpty X) (hX : isExtRealMembered X) :
    ∃ e : TarskiSet.{u}, XXREAL_0.isExtReal e ∧ e ∈ X := by
  rcases Classical.byContradiction (fun hno => hne hno) with ⟨e, he⟩
  exact ⟨e, hX e he, he⟩

/-- `MEMBERED:9`: Every nonempty real-membered set contains a real number. -/
theorem th9 {X : TarskiSet.{u}} (hne : ¬ XBOOLE_0.isEmpty X) (hX : isRealMembered X) :
    ∃ r : TarskiSet.{u}, XREAL_0.isReal r ∧ r ∈ X := by
  rcases Classical.byContradiction (fun hno => hne hno) with ⟨r, hr⟩
  exact ⟨r, hX r hr, hr⟩

/-- `MEMBERED:10`: Every nonempty rational-membered set contains a rational number. -/
theorem th10 {X : TarskiSet.{u}} (hne : ¬ XBOOLE_0.isEmpty X) (hX : isRationalMembered X) :
    ∃ w : TarskiSet.{u}, RAT_1.isRational w ∧ w ∈ X := by
  rcases Classical.byContradiction (fun hno => hne hno) with ⟨w, hw⟩
  exact ⟨w, hX w hw, hw⟩

/-- `MEMBERED:11`: Every nonempty integer-membered set contains an integer. -/
theorem th11 {X : TarskiSet.{u}} (hne : ¬ XBOOLE_0.isEmpty X) (hX : isIntegerMembered X) :
    ∃ i : TarskiSet.{u}, INT_1.isInteger i ∧ i ∈ X := by
  rcases Classical.byContradiction (fun hno => hne hno) with ⟨i, hi⟩
  exact ⟨i, hX i hi, hi⟩

/-- `MEMBERED:12`: Every nonempty natural-membered set contains a natural number. -/
theorem th12 {X : TarskiSet.{u}} (hne : ¬ XBOOLE_0.isEmpty X) (hX : isNaturalMembered X) :
    ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ n ∈ X := by
  rcases Classical.byContradiction (fun hno => hne hno) with ⟨n, hn⟩
  exact ⟨n, hX n hn, hn⟩

/-- `MEMBERED:13`: A complex-membered set containing every complex number equals `COMPLEX`. -/
theorem th13 {X : TarskiSet.{u}} (hX : isComplexMembered X)
    (hall : ∀ c : TarskiSet.{u}, XCMPLX_0.isComplex c → c ∈ X) : X = NUMBERS.COMPLEX :=
  TARSKI.extensionality fun x => ⟨fun hx => hX x hx, fun hx => hall x hx⟩

/-- `MEMBERED:14`: An ext-real-membered set containing every ext-real number equals `ExtREAL`. -/
theorem th14 {X : TarskiSet.{u}} (hX : isExtRealMembered X)
    (hall : ∀ e : TarskiSet.{u}, XXREAL_0.isExtReal e → e ∈ X) : X = NUMBERS.ExtREAL :=
  TARSKI.extensionality fun x => ⟨fun hx => hX x hx, fun hx => hall x hx⟩

/-- `MEMBERED:15`: A real-membered set containing every real number equals `REAL`. -/
theorem th15 {X : TarskiSet.{u}} (hX : isRealMembered X)
    (hall : ∀ r : TarskiSet.{u}, XREAL_0.isReal r → r ∈ X) : X = NUMBERS.REAL :=
  TARSKI.extensionality fun x => ⟨fun hx => hX x hx, fun hx => hall x hx⟩

/-- `MEMBERED:16`: A rational-membered set containing every rational number equals `RAT`. -/
theorem th16 {X : TarskiSet.{u}} (hX : isRationalMembered X)
    (hall : ∀ w : TarskiSet.{u}, RAT_1.isRational w → w ∈ X) : X = NUMBERS.RAT :=
  TARSKI.extensionality fun x => ⟨fun hx => hX x hx, fun hx => hall x hx⟩

/-- `MEMBERED:17`: An integer-membered set containing every integer equals `INT`. -/
theorem th17 {X : TarskiSet.{u}} (hX : isIntegerMembered X)
    (hall : ∀ i : TarskiSet.{u}, INT_1.isInteger i → i ∈ X) : X = NUMBERS.INT :=
  TARSKI.extensionality fun x => ⟨fun hx => hX x hx, fun hx => hall x hx⟩

/-- `MEMBERED:18`: A natural-membered set containing every natural number equals `NAT`. -/
theorem th18 {X : TarskiSet.{u}} (hX : isNaturalMembered X)
    (hall : ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → n ∈ X) : X = NUMBERS.NAT :=
  TARSKI.extensionality fun x => ⟨fun hx => hX x hx, fun hx => hall x hx⟩

/-- `MEMBERED:19`: Subsets of complex-membered sets are complex-membered. -/
theorem th19 {X Y : TarskiSet.{u}} (hY : isComplexMembered Y) (hsub : X ⊆ Y) :
    isComplexMembered X := fun x hx => hY x (hsub x hx)

/-- `MEMBERED:20`: Subsets of ext-real-membered sets are ext-real-membered. -/
theorem th20 {X Y : TarskiSet.{u}} (hY : isExtRealMembered Y) (hsub : X ⊆ Y) :
    isExtRealMembered X := fun x hx => hY x (hsub x hx)

/-- `MEMBERED:21`: Subsets of real-membered sets are real-membered. -/
theorem th21 {X Y : TarskiSet.{u}} (hY : isRealMembered Y) (hsub : X ⊆ Y) :
    isRealMembered X := fun x hx => hY x (hsub x hx)

/-- `MEMBERED:22`: Subsets of rational-membered sets are rational-membered. -/
theorem th22 {X Y : TarskiSet.{u}} (hY : isRationalMembered Y) (hsub : X ⊆ Y) :
    isRationalMembered X := fun x hx => hY x (hsub x hx)

/-- `MEMBERED:23`: Subsets of integer-membered sets are integer-membered. -/
theorem th23 {X Y : TarskiSet.{u}} (hY : isIntegerMembered Y) (hsub : X ⊆ Y) :
    isIntegerMembered X := fun x hx => hY x (hsub x hx)

/-- `MEMBERED:24`: Subsets of natural-membered sets are natural-membered. -/
theorem th24 {X Y : TarskiSet.{u}} (hY : isNaturalMembered Y) (hsub : X ⊆ Y) :
    isNaturalMembered X := fun x hx => hY x (hsub x hx)

/-! ## Set-operation cluster registrations (empty, singletons, pairs, triples, `∪`, `∩`, `\`, `∆`) -/

theorem empty_isNaturalMembered {X : TarskiSet.{u}} (h : XBOOLE_0.isEmpty X) :
    isNaturalMembered X := fun x hx => (h ⟨x, hx⟩).elim

theorem singleton_isComplexMembered {c : TarskiSet.{u}} (hc : XCMPLX_0.isComplex c) :
    isComplexMembered (TARSKI.singleton c) := fun x hx => ((TARSKI.def1 c x).mp hx) ▸ hc
theorem singleton_isExtRealMembered {e : TarskiSet.{u}} (he : XXREAL_0.isExtReal e) :
    isExtRealMembered (TARSKI.singleton e) := fun x hx => ((TARSKI.def1 e x).mp hx) ▸ he
theorem singleton_isRealMembered {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    isRealMembered (TARSKI.singleton r) := fun x hx => ((TARSKI.def1 r x).mp hx) ▸ hr
theorem singleton_isRationalMembered {w : TarskiSet.{u}} (hw : RAT_1.isRational w) :
    isRationalMembered (TARSKI.singleton w) := fun x hx => ((TARSKI.def1 w x).mp hx) ▸ hw
theorem singleton_isIntegerMembered {i : TarskiSet.{u}} (hi : INT_1.isInteger i) :
    isIntegerMembered (TARSKI.singleton i) := fun x hx => ((TARSKI.def1 i x).mp hx) ▸ hi
theorem singleton_isNaturalMembered {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    isNaturalMembered (TARSKI.singleton n) := fun x hx => ((TARSKI.def1 n x).mp hx) ▸ hn

theorem upair_isComplexMembered {c1 c2 : TarskiSet.{u}}
    (h1 : XCMPLX_0.isComplex c1) (h2 : XCMPLX_0.isComplex c2) :
    isComplexMembered (TARSKI.upair c1 c2) := fun x hx =>
  ((TARSKI.def2 c1 c2 x).mp hx).elim (fun h => h ▸ h1) (fun h => h ▸ h2)
theorem upair_isExtRealMembered {e1 e2 : TarskiSet.{u}}
    (h1 : XXREAL_0.isExtReal e1) (h2 : XXREAL_0.isExtReal e2) :
    isExtRealMembered (TARSKI.upair e1 e2) := fun x hx =>
  ((TARSKI.def2 e1 e2 x).mp hx).elim (fun h => h ▸ h1) (fun h => h ▸ h2)
theorem upair_isRealMembered {r1 r2 : TarskiSet.{u}}
    (h1 : XREAL_0.isReal r1) (h2 : XREAL_0.isReal r2) :
    isRealMembered (TARSKI.upair r1 r2) := fun x hx =>
  ((TARSKI.def2 r1 r2 x).mp hx).elim (fun h => h ▸ h1) (fun h => h ▸ h2)
theorem upair_isRationalMembered {w1 w2 : TarskiSet.{u}}
    (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) :
    isRationalMembered (TARSKI.upair w1 w2) := fun x hx =>
  ((TARSKI.def2 w1 w2 x).mp hx).elim (fun h => h ▸ h1) (fun h => h ▸ h2)
theorem upair_isIntegerMembered {i1 i2 : TarskiSet.{u}}
    (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) :
    isIntegerMembered (TARSKI.upair i1 i2) := fun x hx =>
  ((TARSKI.def2 i1 i2 x).mp hx).elim (fun h => h ▸ h1) (fun h => h ▸ h2)
theorem upair_isNaturalMembered {n1 n2 : TarskiSet.{u}}
    (h1 : ORDINAL1.isNatural n1) (h2 : ORDINAL1.isNatural n2) :
    isNaturalMembered (TARSKI.upair n1 n2) := fun x hx =>
  ((TARSKI.def2 n1 n2 x).mp hx).elim (fun h => h ▸ h1) (fun h => h ▸ h2)

theorem enum3_isComplexMembered {c1 c2 c3 : TarskiSet.{u}}
    (h1 : XCMPLX_0.isComplex c1) (h2 : XCMPLX_0.isComplex c2) (h3 : XCMPLX_0.isComplex c3) :
    isComplexMembered (ENUMSET1.enumset3 c1 c2 c3) := fun x hx => by
  rcases (ENUMSET1.def1 c1 c2 c3 x).mp hx with rfl | rfl | rfl <;> assumption
theorem enum3_isExtRealMembered {e1 e2 e3 : TarskiSet.{u}}
    (h1 : XXREAL_0.isExtReal e1) (h2 : XXREAL_0.isExtReal e2) (h3 : XXREAL_0.isExtReal e3) :
    isExtRealMembered (ENUMSET1.enumset3 e1 e2 e3) := fun x hx => by
  rcases (ENUMSET1.def1 e1 e2 e3 x).mp hx with rfl | rfl | rfl <;> assumption
theorem enum3_isRealMembered {r1 r2 r3 : TarskiSet.{u}}
    (h1 : XREAL_0.isReal r1) (h2 : XREAL_0.isReal r2) (h3 : XREAL_0.isReal r3) :
    isRealMembered (ENUMSET1.enumset3 r1 r2 r3) := fun x hx => by
  rcases (ENUMSET1.def1 r1 r2 r3 x).mp hx with rfl | rfl | rfl <;> assumption
theorem enum3_isRationalMembered {w1 w2 w3 : TarskiSet.{u}}
    (h1 : RAT_1.isRational w1) (h2 : RAT_1.isRational w2) (h3 : RAT_1.isRational w3) :
    isRationalMembered (ENUMSET1.enumset3 w1 w2 w3) := fun x hx => by
  rcases (ENUMSET1.def1 w1 w2 w3 x).mp hx with rfl | rfl | rfl <;> assumption
theorem enum3_isIntegerMembered {i1 i2 i3 : TarskiSet.{u}}
    (h1 : INT_1.isInteger i1) (h2 : INT_1.isInteger i2) (h3 : INT_1.isInteger i3) :
    isIntegerMembered (ENUMSET1.enumset3 i1 i2 i3) := fun x hx => by
  rcases (ENUMSET1.def1 i1 i2 i3 x).mp hx with rfl | rfl | rfl <;> assumption
theorem enum3_isNaturalMembered {n1 n2 n3 : TarskiSet.{u}}
    (h1 : ORDINAL1.isNatural n1) (h2 : ORDINAL1.isNatural n2) (h3 : ORDINAL1.isNatural n3) :
    isNaturalMembered (ENUMSET1.enumset3 n1 n2 n3) := fun x hx => by
  rcases (ENUMSET1.def1 n1 n2 n3 x).mp hx with rfl | rfl | rfl <;> assumption

theorem union2_isComplexMembered {X Y : TarskiSet.{u}}
    (hX : isComplexMembered X) (hY : isComplexMembered Y) : isComplexMembered (X ∪ Y) :=
  fun x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x)
theorem union2_isExtRealMembered {X Y : TarskiSet.{u}}
    (hX : isExtRealMembered X) (hY : isExtRealMembered Y) : isExtRealMembered (X ∪ Y) :=
  fun x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x)
theorem union2_isRealMembered {X Y : TarskiSet.{u}}
    (hX : isRealMembered X) (hY : isRealMembered Y) : isRealMembered (X ∪ Y) :=
  fun x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x)
theorem union2_isRationalMembered {X Y : TarskiSet.{u}}
    (hX : isRationalMembered X) (hY : isRationalMembered Y) : isRationalMembered (X ∪ Y) :=
  fun x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x)
theorem union2_isIntegerMembered {X Y : TarskiSet.{u}}
    (hX : isIntegerMembered X) (hY : isIntegerMembered Y) : isIntegerMembered (X ∪ Y) :=
  fun x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x)
theorem union2_isNaturalMembered {X Y : TarskiSet.{u}}
    (hX : isNaturalMembered X) (hY : isNaturalMembered Y) : isNaturalMembered (X ∪ Y) :=
  fun x hx => ((XBOOLE_0.def3 X Y x).mp hx).elim (hX x) (hY x)

theorem inter_isComplexMembered {X Y : TarskiSet.{u}} (hX : isComplexMembered X) :
    isComplexMembered (X ∩ Y) := th19 hX XBOOLE_1.th17
theorem inter_isExtRealMembered {X Y : TarskiSet.{u}} (hX : isExtRealMembered X) :
    isExtRealMembered (X ∩ Y) := th20 hX XBOOLE_1.th17
theorem inter_isRealMembered {X Y : TarskiSet.{u}} (hX : isRealMembered X) :
    isRealMembered (X ∩ Y) := th21 hX XBOOLE_1.th17
theorem inter_isRationalMembered {X Y : TarskiSet.{u}} (hX : isRationalMembered X) :
    isRationalMembered (X ∩ Y) := th22 hX XBOOLE_1.th17
theorem inter_isIntegerMembered {X Y : TarskiSet.{u}} (hX : isIntegerMembered X) :
    isIntegerMembered (X ∩ Y) := th23 hX XBOOLE_1.th17
theorem inter_isNaturalMembered {X Y : TarskiSet.{u}} (hX : isNaturalMembered X) :
    isNaturalMembered (X ∩ Y) := th24 hX XBOOLE_1.th17

theorem sdiff_isComplexMembered {X Y : TarskiSet.{u}} (hX : isComplexMembered X) :
    isComplexMembered (X \ Y) := th19 hX XBOOLE_1.th36
theorem sdiff_isExtRealMembered {X Y : TarskiSet.{u}} (hX : isExtRealMembered X) :
    isExtRealMembered (X \ Y) := th20 hX XBOOLE_1.th36
theorem sdiff_isRealMembered {X Y : TarskiSet.{u}} (hX : isRealMembered X) :
    isRealMembered (X \ Y) := th21 hX XBOOLE_1.th36
theorem sdiff_isRationalMembered {X Y : TarskiSet.{u}} (hX : isRationalMembered X) :
    isRationalMembered (X \ Y) := th22 hX XBOOLE_1.th36
theorem sdiff_isIntegerMembered {X Y : TarskiSet.{u}} (hX : isIntegerMembered X) :
    isIntegerMembered (X \ Y) := th23 hX XBOOLE_1.th36
theorem sdiff_isNaturalMembered {X Y : TarskiSet.{u}} (hX : isNaturalMembered X) :
    isNaturalMembered (X \ Y) := th24 hX XBOOLE_1.th36

theorem symDiff_isComplexMembered {X Y : TarskiSet.{u}}
    (hX : isComplexMembered X) (hY : isComplexMembered Y) : isComplexMembered (X ∆ Y) :=
  union2_isComplexMembered (sdiff_isComplexMembered hX) (sdiff_isComplexMembered hY)
theorem symDiff_isExtRealMembered {X Y : TarskiSet.{u}}
    (hX : isExtRealMembered X) (hY : isExtRealMembered Y) : isExtRealMembered (X ∆ Y) :=
  union2_isExtRealMembered (sdiff_isExtRealMembered hX) (sdiff_isExtRealMembered hY)
theorem symDiff_isRealMembered {X Y : TarskiSet.{u}}
    (hX : isRealMembered X) (hY : isRealMembered Y) : isRealMembered (X ∆ Y) :=
  union2_isRealMembered (sdiff_isRealMembered hX) (sdiff_isRealMembered hY)
theorem symDiff_isRationalMembered {X Y : TarskiSet.{u}}
    (hX : isRationalMembered X) (hY : isRationalMembered Y) : isRationalMembered (X ∆ Y) :=
  union2_isRationalMembered (sdiff_isRationalMembered hX) (sdiff_isRationalMembered hY)
theorem symDiff_isIntegerMembered {X Y : TarskiSet.{u}}
    (hX : isIntegerMembered X) (hY : isIntegerMembered Y) : isIntegerMembered (X ∆ Y) :=
  union2_isIntegerMembered (sdiff_isIntegerMembered hX) (sdiff_isIntegerMembered hY)
theorem symDiff_isNaturalMembered {X Y : TarskiSet.{u}}
    (hX : isNaturalMembered X) (hY : isNaturalMembered Y) : isNaturalMembered (X ∆ Y) :=
  union2_isNaturalMembered (sdiff_isNaturalMembered hX) (sdiff_isNaturalMembered hY)

/-! ## Predicate redefinitions (`Def7`–`Def12` for `⊆`, plus `=` and `meets`) -/

theorem def7 {X Y : TarskiSet.{u}} (hX : isComplexMembered X) :
    X ⊆ Y ↔ ∀ c : TarskiSet.{u}, XCMPLX_0.isComplex c → c ∈ X → c ∈ Y :=
  ⟨fun h c _ hc => h c hc, fun h x hx => h x (hX x hx) hx⟩
theorem def8 {X Y : TarskiSet.{u}} (hX : isExtRealMembered X) :
    X ⊆ Y ↔ ∀ e : TarskiSet.{u}, XXREAL_0.isExtReal e → e ∈ X → e ∈ Y :=
  ⟨fun h e _ he => h e he, fun h x hx => h x (hX x hx) hx⟩
theorem def9 {X Y : TarskiSet.{u}} (hX : isRealMembered X) :
    X ⊆ Y ↔ ∀ r : TarskiSet.{u}, XREAL_0.isReal r → r ∈ X → r ∈ Y :=
  ⟨fun h r _ hr => h r hr, fun h x hx => h x (hX x hx) hx⟩
theorem def10 {X Y : TarskiSet.{u}} (hX : isRationalMembered X) :
    X ⊆ Y ↔ ∀ w : TarskiSet.{u}, RAT_1.isRational w → w ∈ X → w ∈ Y :=
  ⟨fun h w _ hw => h w hw, fun h x hx => h x (hX x hx) hx⟩
theorem def11 {X Y : TarskiSet.{u}} (hX : isIntegerMembered X) :
    X ⊆ Y ↔ ∀ i : TarskiSet.{u}, INT_1.isInteger i → i ∈ X → i ∈ Y :=
  ⟨fun h i _ hi => h i hi, fun h x hx => h x (hX x hx) hx⟩
theorem def12 {X Y : TarskiSet.{u}} (hX : isNaturalMembered X) :
    X ⊆ Y ↔ ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → n ∈ X → n ∈ Y :=
  ⟨fun h n _ hn => h n hn, fun h x hx => h x (hX x hx) hx⟩

theorem eq_iff_complex {X Y : TarskiSet.{u}} (hX : isComplexMembered X) (hY : isComplexMembered Y) :
    X = Y ↔ ∀ c : TarskiSet.{u}, XCMPLX_0.isComplex c → (c ∈ X ↔ c ∈ Y) :=
  ⟨fun h _ _ => h ▸ Iff.rfl, fun h => TARSKI.extensionality fun x =>
    ⟨fun hx => (h x (hX x hx)).mp hx, fun hx => (h x (hY x hx)).mpr hx⟩⟩
theorem eq_iff_extReal {X Y : TarskiSet.{u}} (hX : isExtRealMembered X) (hY : isExtRealMembered Y) :
    X = Y ↔ ∀ e : TarskiSet.{u}, XXREAL_0.isExtReal e → (e ∈ X ↔ e ∈ Y) :=
  ⟨fun h _ _ => h ▸ Iff.rfl, fun h => TARSKI.extensionality fun x =>
    ⟨fun hx => (h x (hX x hx)).mp hx, fun hx => (h x (hY x hx)).mpr hx⟩⟩
theorem eq_iff_real {X Y : TarskiSet.{u}} (hX : isRealMembered X) (hY : isRealMembered Y) :
    X = Y ↔ ∀ r : TarskiSet.{u}, XREAL_0.isReal r → (r ∈ X ↔ r ∈ Y) :=
  ⟨fun h _ _ => h ▸ Iff.rfl, fun h => TARSKI.extensionality fun x =>
    ⟨fun hx => (h x (hX x hx)).mp hx, fun hx => (h x (hY x hx)).mpr hx⟩⟩
theorem eq_iff_rational {X Y : TarskiSet.{u}} (hX : isRationalMembered X) (hY : isRationalMembered Y) :
    X = Y ↔ ∀ w : TarskiSet.{u}, RAT_1.isRational w → (w ∈ X ↔ w ∈ Y) :=
  ⟨fun h _ _ => h ▸ Iff.rfl, fun h => TARSKI.extensionality fun x =>
    ⟨fun hx => (h x (hX x hx)).mp hx, fun hx => (h x (hY x hx)).mpr hx⟩⟩
theorem eq_iff_integer {X Y : TarskiSet.{u}} (hX : isIntegerMembered X) (hY : isIntegerMembered Y) :
    X = Y ↔ ∀ i : TarskiSet.{u}, INT_1.isInteger i → (i ∈ X ↔ i ∈ Y) :=
  ⟨fun h _ _ => h ▸ Iff.rfl, fun h => TARSKI.extensionality fun x =>
    ⟨fun hx => (h x (hX x hx)).mp hx, fun hx => (h x (hY x hx)).mpr hx⟩⟩
theorem eq_iff_natural {X Y : TarskiSet.{u}} (hX : isNaturalMembered X) (hY : isNaturalMembered Y) :
    X = Y ↔ ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → (n ∈ X ↔ n ∈ Y) :=
  ⟨fun h _ _ => h ▸ Iff.rfl, fun h => TARSKI.extensionality fun x =>
    ⟨fun hx => (h x (hX x hx)).mp hx, fun hx => (h x (hY x hx)).mpr hx⟩⟩

theorem meets_iff_complex {X Y : TarskiSet.{u}} (hX : isComplexMembered X) (_hY : isComplexMembered Y) :
    XBOOLE_0.meets X Y ↔ ∃ c : TarskiSet.{u}, XCMPLX_0.isComplex c ∧ c ∈ X ∧ c ∈ Y := by
  rw [XBOOLE_0.th3 X Y]
  exact ⟨fun ⟨c, hcX, hcY⟩ => ⟨c, hX c hcX, hcX, hcY⟩, fun ⟨c, _, hcX, hcY⟩ => ⟨c, hcX, hcY⟩⟩
theorem meets_iff_extReal {X Y : TarskiSet.{u}} (hX : isExtRealMembered X) (_hY : isExtRealMembered Y) :
    XBOOLE_0.meets X Y ↔ ∃ e : TarskiSet.{u}, XXREAL_0.isExtReal e ∧ e ∈ X ∧ e ∈ Y := by
  rw [XBOOLE_0.th3 X Y]
  exact ⟨fun ⟨e, heX, heY⟩ => ⟨e, hX e heX, heX, heY⟩, fun ⟨e, _, heX, heY⟩ => ⟨e, heX, heY⟩⟩
theorem meets_iff_real {X Y : TarskiSet.{u}} (hX : isRealMembered X) (_hY : isRealMembered Y) :
    XBOOLE_0.meets X Y ↔ ∃ r : TarskiSet.{u}, XREAL_0.isReal r ∧ r ∈ X ∧ r ∈ Y := by
  rw [XBOOLE_0.th3 X Y]
  exact ⟨fun ⟨r, hrX, hrY⟩ => ⟨r, hX r hrX, hrX, hrY⟩, fun ⟨r, _, hrX, hrY⟩ => ⟨r, hrX, hrY⟩⟩
theorem meets_iff_rational {X Y : TarskiSet.{u}} (hX : isRationalMembered X) (_hY : isRationalMembered Y) :
    XBOOLE_0.meets X Y ↔ ∃ w : TarskiSet.{u}, RAT_1.isRational w ∧ w ∈ X ∧ w ∈ Y := by
  rw [XBOOLE_0.th3 X Y]
  exact ⟨fun ⟨w, hwX, hwY⟩ => ⟨w, hX w hwX, hwX, hwY⟩, fun ⟨w, _, hwX, hwY⟩ => ⟨w, hwX, hwY⟩⟩
theorem meets_iff_integer {X Y : TarskiSet.{u}} (hX : isIntegerMembered X) (_hY : isIntegerMembered Y) :
    XBOOLE_0.meets X Y ↔ ∃ i : TarskiSet.{u}, INT_1.isInteger i ∧ i ∈ X ∧ i ∈ Y := by
  rw [XBOOLE_0.th3 X Y]
  exact ⟨fun ⟨i, hiX, hiY⟩ => ⟨i, hX i hiX, hiX, hiY⟩, fun ⟨i, _, hiX, hiY⟩ => ⟨i, hiX, hiY⟩⟩
theorem meets_iff_natural {X Y : TarskiSet.{u}} (hX : isNaturalMembered X) (_hY : isNaturalMembered Y) :
    XBOOLE_0.meets X Y ↔ ∃ n : TarskiSet.{u}, ORDINAL1.isNatural n ∧ n ∈ X ∧ n ∈ Y := by
  rw [XBOOLE_0.th3 X Y]
  exact ⟨fun ⟨n, hnX, hnY⟩ => ⟨n, hX n hnX, hnX, hnY⟩, fun ⟨n, _, hnX, hnY⟩ => ⟨n, hnX, hnY⟩⟩

/-! ## Union and meet theorems (`Th25`–`Th36`) -/

/-- `MEMBERED:25`: Union of a family of complex-membered sets is complex-membered. -/
theorem th25 {F : TarskiSet.{u}} (hF : ∀ X : TarskiSet.{u}, X ∈ F → isComplexMembered X) :
    isComplexMembered (TARSKI.union F) := fun x hx => by
  rcases (TARSKI.def4 F x).mp hx with ⟨X, hxX, hXF⟩
  exact hF X hXF x hxX

/-- `MEMBERED:26`: Union of a family of ext-real-membered sets is ext-real-membered. -/
theorem th26 {F : TarskiSet.{u}} (hF : ∀ X : TarskiSet.{u}, X ∈ F → isExtRealMembered X) :
    isExtRealMembered (TARSKI.union F) := fun x hx => by
  rcases (TARSKI.def4 F x).mp hx with ⟨X, hxX, hXF⟩
  exact hF X hXF x hxX

/-- `MEMBERED:27`: Union of a family of real-membered sets is real-membered. -/
theorem th27 {F : TarskiSet.{u}} (hF : ∀ X : TarskiSet.{u}, X ∈ F → isRealMembered X) :
    isRealMembered (TARSKI.union F) := fun x hx => by
  rcases (TARSKI.def4 F x).mp hx with ⟨X, hxX, hXF⟩
  exact hF X hXF x hxX

/-- `MEMBERED:28`: Union of a family of rational-membered sets is rational-membered. -/
theorem th28 {F : TarskiSet.{u}} (hF : ∀ X : TarskiSet.{u}, X ∈ F → isRationalMembered X) :
    isRationalMembered (TARSKI.union F) := fun x hx => by
  rcases (TARSKI.def4 F x).mp hx with ⟨X, hxX, hXF⟩
  exact hF X hXF x hxX

/-- `MEMBERED:29`: Union of a family of integer-membered sets is integer-membered. -/
theorem th29 {F : TarskiSet.{u}} (hF : ∀ X : TarskiSet.{u}, X ∈ F → isIntegerMembered X) :
    isIntegerMembered (TARSKI.union F) := fun x hx => by
  rcases (TARSKI.def4 F x).mp hx with ⟨X, hxX, hXF⟩
  exact hF X hXF x hxX

/-- `MEMBERED:30`: Union of a family of natural-membered sets is natural-membered. -/
theorem th30 {F : TarskiSet.{u}} (hF : ∀ X : TarskiSet.{u}, X ∈ F → isNaturalMembered X) :
    isNaturalMembered (TARSKI.union F) := fun x hx => by
  rcases (TARSKI.def4 F x).mp hx with ⟨X, hxX, hXF⟩
  exact hF X hXF x hxX

/-- `MEMBERED:31`: If `X ∈ F` is complex-membered, then `meet F` is complex-membered. -/
theorem th31 {F X : TarskiSet.{u}} (hXF : X ∈ F) (hX : isComplexMembered X) :
    isComplexMembered (SETFAM_1.meet F) := th19 hX (SETFAM_1.th3 hXF)

/-- `MEMBERED:32`: If `X ∈ F` is ext-real-membered, then `meet F` is ext-real-membered. -/
theorem th32 {F X : TarskiSet.{u}} (hXF : X ∈ F) (hX : isExtRealMembered X) :
    isExtRealMembered (SETFAM_1.meet F) := th20 hX (SETFAM_1.th3 hXF)

/-- `MEMBERED:33`: If `X ∈ F` is real-membered, then `meet F` is real-membered. -/
theorem th33 {F X : TarskiSet.{u}} (hXF : X ∈ F) (hX : isRealMembered X) :
    isRealMembered (SETFAM_1.meet F) := th21 hX (SETFAM_1.th3 hXF)

/-- `MEMBERED:34`: If `X ∈ F` is rational-membered, then `meet F` is rational-membered. -/
theorem th34 {F X : TarskiSet.{u}} (hXF : X ∈ F) (hX : isRationalMembered X) :
    isRationalMembered (SETFAM_1.meet F) := th22 hX (SETFAM_1.th3 hXF)

/-- `MEMBERED:35`: If `X ∈ F` is integer-membered, then `meet F` is integer-membered. -/
theorem th35 {F X : TarskiSet.{u}} (hXF : X ∈ F) (hX : isIntegerMembered X) :
    isIntegerMembered (SETFAM_1.meet F) := th23 hX (SETFAM_1.th3 hXF)

/-- `MEMBERED:36`: If `X ∈ F` is natural-membered, then `meet F` is natural-membered. -/
theorem th36 {F X : TarskiSet.{u}} (hXF : X ∈ F) (hX : isNaturalMembered X) :
    isNaturalMembered (SETFAM_1.meet F) := th24 hX (SETFAM_1.th3 hXF)

/-! ## Separation schemes (`CMSeparation`–`NMSeparation`) -/

/-- `MEMBERED:sch 1` (`CMSeparation`): Separation scheme for complex-membered sets. -/
theorem sch_CMSeparation (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, isComplexMembered X ∧
      ∀ c : TarskiSet.{u}, XCMPLX_0.isComplex c → (c ∈ X ↔ P c) :=
  ⟨AXIOMS.sep NUMBERS.COMPLEX P,
   fun x hx => ((AXIOMS.sep_iff NUMBERS.COMPLEX P x).mp hx).1,
   fun c hc => by rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩⟩

/-- `MEMBERED:sch 2` (`EMSeparation`): Separation scheme for ext-real-membered sets. -/
theorem sch_EMSeparation (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, isExtRealMembered X ∧
      ∀ e : TarskiSet.{u}, XXREAL_0.isExtReal e → (e ∈ X ↔ P e) :=
  ⟨AXIOMS.sep NUMBERS.ExtREAL P,
   fun x hx => ((AXIOMS.sep_iff NUMBERS.ExtREAL P x).mp hx).1,
   fun e he => by rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩⟩

/-- `MEMBERED:sch 3` (`RMSeparation`): Separation scheme for real-membered sets. -/
theorem sch_RMSeparation (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, isRealMembered X ∧
      ∀ r : TarskiSet.{u}, XREAL_0.isReal r → (r ∈ X ↔ P r) :=
  ⟨AXIOMS.sep NUMBERS.REAL P,
   fun x hx => ((AXIOMS.sep_iff NUMBERS.REAL P x).mp hx).1,
   fun r hr => by rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩⟩

/-- `MEMBERED:sch 4` (`WMSeparation`): Separation scheme for rational-membered sets. -/
theorem sch_WMSeparation (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, isRationalMembered X ∧
      ∀ w : TarskiSet.{u}, RAT_1.isRational w → (w ∈ X ↔ P w) :=
  ⟨AXIOMS.sep NUMBERS.RAT P,
   fun x hx => ((AXIOMS.sep_iff NUMBERS.RAT P x).mp hx).1,
   fun w hw => by rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩⟩

/-- `MEMBERED:sch 5` (`IMSeparation`): Separation scheme for integer-membered sets. -/
theorem sch_IMSeparation (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, isIntegerMembered X ∧
      ∀ i : TarskiSet.{u}, INT_1.isInteger i → (i ∈ X ↔ P i) :=
  ⟨AXIOMS.sep NUMBERS.INT P,
   fun x hx => ((AXIOMS.sep_iff NUMBERS.INT P x).mp hx).1,
   fun i hi => by rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩⟩

/-- `MEMBERED:sch 6` (`NMSeparation`): Separation scheme for natural-membered sets. -/
theorem sch_NMSeparation (P : TarskiSet.{u} → Prop) :
    ∃ X : TarskiSet.{u}, isNaturalMembered X ∧
      ∀ n : TarskiSet.{u}, ORDINAL1.isNatural n → (n ∈ X ↔ P n) :=
  ⟨AXIOMS.sep NUMBERS.NAT P,
   fun x hx => ((AXIOMS.sep_iff NUMBERS.NAT P x).mp hx).1,
   fun n hn => by rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩⟩

/-! ## Addenda: `Element of NAT`, Dedekind completeness (`Th37`), and `add-closed` -/

/-- Cluster registration: every `Element of NAT` is natural-membered (as a von Neumann ordinal). -/
theorem elem_NAT_isNaturalMembered {n : TarskiSet.{u}} (hn : n ∈ NUMBERS.NAT) :
    isNaturalMembered n := fun _x hx =>
  ORDINAL1.th10 (ORDINAL1.def11.1.1) hx hn

/-- `MEMBERED:37`: Dedekind completeness for nonempty real-membered sets `X, Y`. -/
theorem th37 {X Y : TarskiSet.{u}} (hX : isRealMembered X) (hY : isRealMembered Y)
    (hXne : X ≠ ∅) (hYne : Y ≠ ∅)
    (hXY : ∀ a b : TarskiSet.{u}, XREAL_0.isReal a → XREAL_0.isReal b → a ∈ X → b ∈ Y → a ≤ᵉ b) :
    ∃ d : TarskiSet.{u}, XREAL_0.isReal d ∧
      (∀ a : TarskiSet.{u}, XREAL_0.isReal a → a ∈ X → a ≤ᵉ d) ∧
      (∀ b : TarskiSet.{u}, XREAL_0.isReal b → b ∈ Y → d ≤ᵉ b) := by
  have hXY' : ∀ x y : TarskiSet.{u}, x ∈ X → y ∈ Y → x ≤ᵉ y :=
    fun x y hx hy => hXY x y (hX x hx) (hY y hy) hx hy
  rcases AXIOMS.th1 (th3 hX) (th3 hY) hXY' with ⟨d, hd, hsep⟩
  rcases XBOOLE_0.th7 hXne with ⟨x0, hx0⟩
  rcases XBOOLE_0.th7 hYne with ⟨y0, hy0⟩
  exact ⟨d, (XREAL_0.def1 d).mpr hd,
    fun a _ ha => (hsep a y0 ha hy0).1,
    fun b _ hb => (hsep x0 b hx0 hb).2⟩

/-- `MEMBERED` (addendum): `X is add-closed ↔ ∀ x y complex, x ∈ X → y ∈ X → x + y ∈ X`. -/
def isAddClosed (X : TarskiSet.{u}) : Prop :=
  ∀ x y : TarskiSet.{u}, XCMPLX_0.isComplex x → XCMPLX_0.isComplex y →
    x ∈ X → y ∈ X → (x +ᶜ y) ∈ X

theorem empty_isAddClosed {X : TarskiSet.{u}} (h : XBOOLE_0.isEmpty X) : isAddClosed X :=
  fun x _ _ _ hx _ => (h ⟨x, hx⟩).elim

theorem COMPLEX_isAddClosed : isAddClosed (NUMBERS.COMPLEX : TarskiSet.{u}) :=
  fun _ _ hx hy _ _ => XCMPLX_0.add_isComplex hx hy

theorem REAL_isAddClosed : isAddClosed (NUMBERS.REAL : TarskiSet.{u}) :=
  fun _ _ _ _ hx hy => XREAL_0.add_isReal hx hy

theorem RAT_isAddClosed : isAddClosed (NUMBERS.RAT : TarskiSet.{u}) :=
  fun _ _ _ _ hx hy => RAT_1.add_isRational hx hy

theorem INT_isAddClosed : isAddClosed (NUMBERS.INT : TarskiSet.{u}) :=
  fun _ _ _ _ hx hy => INT_1.add_isInteger hx hy

theorem NAT_isAddClosed : isAddClosed (NUMBERS.NAT : TarskiSet.{u}) :=
  fun _ _ _ _ hx hy => NAT_1.add_isNatural hx hy

theorem exists_nonempty_addClosed_naturalMembered :
    ∃ X : TarskiSet.{u}, ¬ XBOOLE_0.isEmpty X ∧ isAddClosed X ∧ isNaturalMembered X :=
  ⟨NUMBERS.NAT, fun h => h ⟨∅, NUMBERS.zero_mem_NAT⟩,
    NAT_isAddClosed, NAT_isNaturalMembered⟩

end MEMBERED
