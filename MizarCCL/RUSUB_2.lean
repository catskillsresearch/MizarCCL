module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.BINOP_1
public import MizarCCL.REALSET1
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.RLSUB_2
public import MizarCCL.LATTICES
public import MizarCCL.BHSP_1
public import MizarCCL.RUSUB_1

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# Mizar RUSUB_2 — Operations on Subspaces in Real Unitary Space

1–1 translation of Mizar article `RUSUB_2` (`vendor/mml/rusub_2.miz`,
"Operations on Subspaces in Real Unitary Space" by Wojciech A. Trybulec).
Lifts the subspace sum, intersection, direct sum, linear complement,
decomposition, and subspace lattice constructions from `RLSUB_2` to
`BHSP_1.UNITSTR` via inner-product restriction.
-/

@[expose] public section

namespace RUSUB_2

universe u

-- ============================================================================
-- Helper: Lifting an RLSStruct subspace to a UNITSTR subspace
-- ============================================================================

/-- Lift a real linear subspace `W'` of `V.toRLSStruct` to a unitary subspace of `V`
    by equipping it with `V.scalar` restricted to `W'.carrier`. -/
noncomputable def liftSubspace {V : BHSP_1.UNITSTR.{u}} (W' : RLVECT_1.RLSStruct.{u})
    (hsub : W'.carrier ⊆ V.carrier) : BHSP_1.UNITSTR.{u} :=
  { toRLSStruct := W'
    scalar := REALSET1.restrictBinOp V.scalar W'.carrier
    scalar_isFunctionOf := RUSUB_1.restrictScalar_isFunctionOf hsub }

theorem liftSubspace_toRLSStruct {V : BHSP_1.UNITSTR.{u}} (W' : RLVECT_1.RLSStruct.{u})
    (hsub : W'.carrier ⊆ V.carrier) :
    (liftSubspace (V := V) W' hsub).toRLSStruct = W' := rfl

theorem liftSubspace_isSubspace {V : BHSP_1.UNITSTR.{u}} {W' : RLVECT_1.RLSStruct.{u}}
    (h : RLSUB_1.isSubspace W' V.toRLSStruct) :
    RUSUB_1.isSubspace (liftSubspace (V := V) W' h.2.1) V :=
  ⟨h, rfl⟩

theorem liftSubspace_eq_of_isSubspace {V W : BHSP_1.UNITSTR.{u}}
    (h : RUSUB_1.isSubspace W V) :
    liftSubspace (V := V) W.toRLSStruct h.1.2.1 = W :=
  RUSUB_1.th24 (liftSubspace_isSubspace h.1) h rfl

private theorem eq_of_toRLSStruct_eq {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (heq : W1.toRLSStruct = W2.toRLSStruct) : W1 = W2 :=
  RUSUB_1.th24 h1 h2 (congrArg (fun S => S.carrier) heq)

private theorem isSubspace_of_toRLSStruct {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (h12 : RLSUB_1.isSubspace W1.toRLSStruct W2.toRLSStruct) :
    RUSUB_1.isSubspace W1 W2 :=
  RUSUB_1.th22 h1 h2 h12.2.1

-- ============================================================================
-- Section 1: Sum and Intersection of Subspaces (Def1 - Def2 & Th1 - Th32)
-- ============================================================================

/-- Mizar `RUSUB_2:def 1`: Sum `W1 + W2` of two subspaces of `V`. -/
noncomputable def subAdd {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    BHSP_1.UNITSTR.{u} :=
  liftSubspace (V := V) (RLSUB_2.subAdd hV.2 h1.1 h2.1) (RLSUB_2.subAdd_isSubspace hV.2 h1.1 h2.1).2.1

theorem subAdd_isSubspace {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    RUSUB_1.isSubspace (subAdd hV h1 h2) V :=
  liftSubspace_isSubspace (RLSUB_2.subAdd_isSubspace hV.2 h1.1 h2.1)

theorem subAdd_carrier {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    (subAdd hV h1 h2).carrier = RLSUB_2.sumCarrier V.toRLSStruct W1.toRLSStruct W2.toRLSStruct := rfl

/-- Mizar `RUSUB_2:def 2`: Intersection `W1 /\ W2` of two subspaces of `V`. -/
noncomputable def subMeet {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    BHSP_1.UNITSTR.{u} :=
  liftSubspace (V := V) (RLSUB_2.subMeet hV.2 h1.1 h2.1) (RLSUB_2.subMeet_isSubspace hV.2 h1.1 h2.1).2.1

theorem subMeet_isSubspace {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    RUSUB_1.isSubspace (subMeet hV h1 h2) V :=
  liftSubspace_isSubspace (RLSUB_2.subMeet_isSubspace hV.2 h1.1 h2.1)

theorem subMeet_carrier {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    (subMeet hV h1 h2).carrier = W1.carrier ∩ W2.carrier := rfl

/-- Mizar `RUSUB_2:1`: `x ∈ W1 + W2 ↔ ∃ v1 v2, v1 ∈ W1 ∧ v2 ∈ W2 ∧ x = v1 + v2`. -/
theorem th1 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    {x : TarskiSet.{u}} :
    x ∈ (subAdd hV h1 h2).carrier ↔
      ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2 :=
  RLSUB_2.th1 hV.2 h1.1 h2.1

/-- Mizar `RUSUB_2:2`: `v ∈ W1 ∨ v ∈ W2 → v ∈ W1 + W2`. -/
theorem th2 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    {v : TarskiSet.{u}} (hv : v ∈ W1.carrier ∨ v ∈ W2.carrier) :
    v ∈ (subAdd hV h1 h2).carrier :=
  RLSUB_2.th2 hV.2 h1.1 h2.1 hv

/-- Mizar `RUSUB_2:3`: `x ∈ W1 /\ W2 ↔ x ∈ W1 ∧ x ∈ W2`. -/
theorem th3 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    {x : TarskiSet.{u}} :
    x ∈ (subMeet hV h1 h2).carrier ↔ x ∈ W1.carrier ∧ x ∈ W2.carrier :=
  RLSUB_2.th3 hV.2 h1.1 h2.1

/-- Mizar `RUSUB_2:4`: `W + W = W`. -/
theorem th4 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) :
    subAdd hV hW hW = W :=
  eq_of_toRLSStruct_eq (subAdd_isSubspace hV hW hW) hW (RLSUB_2.th4 hV.2 hW.1)

/-- Mizar `RUSUB_2:5`: `W1 + W2 = W2 + W1`. -/
theorem th5 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    subAdd hV h1 h2 = subAdd hV h2 h1 :=
  eq_of_toRLSStruct_eq (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h1)
    (RLSUB_2.th5 hV.2 h1.1 h2.1)

/-- Mizar `RUSUB_2:6`: `W1 + (W2 + W3) = (W1 + W2) + W3`. -/
theorem th6 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V) :
    subAdd hV h1 (subAdd_isSubspace hV h2 h3) = subAdd hV (subAdd_isSubspace hV h1 h2) h3 :=
  eq_of_toRLSStruct_eq
    (subAdd_isSubspace hV h1 (subAdd_isSubspace hV h2 h3))
    (subAdd_isSubspace hV (subAdd_isSubspace hV h1 h2) h3)
    (RLSUB_2.th6 hV.2 h1.1 h2.1 h3.1)

/-- Mizar `RUSUB_2:7`: `W1 is Subspace of W1 + W2 ∧ W2 is Subspace of W1 + W2`. -/
theorem th7 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    RUSUB_1.isSubspace W1 (subAdd hV h1 h2) ∧ RUSUB_1.isSubspace W2 (subAdd hV h1 h2) :=
  let ⟨hL, hR⟩ := RLSUB_2.th7 hV.2 h1.1 h2.1
  ⟨isSubspace_of_toRLSStruct h1 (subAdd_isSubspace hV h1 h2) hL,
   isSubspace_of_toRLSStruct h2 (subAdd_isSubspace hV h1 h2) hR⟩

/-- Mizar `RUSUB_2:8`: `W1 is Subspace of W2 ↔ W1 + W2 = W2`. -/
theorem th8 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    RUSUB_1.isSubspace W1 W2 ↔ subAdd hV h1 h2 = W2 := by
  constructor
  · intro h12
    exact eq_of_toRLSStruct_eq (subAdd_isSubspace hV h1 h2) h2
      ((RLSUB_2.th8 hV.2 h1.1 h2.1).mp h12.1)
  · intro heq
    exact isSubspace_of_toRLSStruct h1 h2
      ((RLSUB_2.th8 hV.2 h1.1 h2.1).mpr (congrArg BHSP_1.UNITSTR.toRLSStruct heq))

/-- Mizar `RUSUB_2:9`: `(0).V + W = W ∧ W + (0).V = W`. -/
theorem th9 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) :
    subAdd hV (RUSUB_1.ZeroSubspace_isSubspace hV).1 hW = W ∧
    subAdd hV hW (RUSUB_1.ZeroSubspace_isSubspace hV).1 = W := by
  have ⟨hL, hR⟩ := RLSUB_2.th9 hV.2 hW.1
  exact ⟨eq_of_toRLSStruct_eq (subAdd_isSubspace hV _ hW) hW hL,
         eq_of_toRLSStruct_eq (subAdd_isSubspace hV hW _) hW hR⟩

/-- Mizar `RUSUB_2:10`: `(0).V + (Omega).V = V ∧ (Omega).V + (0).V = V`. -/
theorem th10 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    subAdd hV (RUSUB_1.ZeroSubspace_isSubspace hV).1 (RUSUB_1.th19 hV) = V ∧
    subAdd hV (RUSUB_1.th19 hV) (RUSUB_1.ZeroSubspace_isSubspace hV).1 = V :=
  th9 hV (RUSUB_1.th19 hV)

/-- Mizar `RUSUB_2:11`: `(Omega).V + W = V ∧ W + (Omega).V = V`. -/
theorem th11 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) :
    subAdd hV (RUSUB_1.th19 hV) hW = V ∧
    subAdd hV hW (RUSUB_1.th19 hV) = V := by
  have ⟨hL, hR⟩ := RLSUB_2.th11 hV.2 hW.1
  exact ⟨eq_of_toRLSStruct_eq (subAdd_isSubspace hV _ hW) (RUSUB_1.th19 hV) hL,
         eq_of_toRLSStruct_eq (subAdd_isSubspace hV hW _) (RUSUB_1.th19 hV) hR⟩

/-- Mizar `RUSUB_2:12`: `(Omega).V + (Omega).V = V`. -/
theorem th12 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    subAdd hV (RUSUB_1.th19 hV) (RUSUB_1.th19 hV) = V :=
  (th11 hV (RUSUB_1.th19 hV)).1

/-- Mizar `RUSUB_2:13`: `W /\ W = W`. -/
theorem th13 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) :
    subMeet hV hW hW = W :=
  eq_of_toRLSStruct_eq (subMeet_isSubspace hV hW hW) hW (RLSUB_2.th13 hV.2 hW.1)

/-- Mizar `RUSUB_2:14`: `W1 /\ W2 = W2 /\ W1`. -/
theorem th14 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    subMeet hV h1 h2 = subMeet hV h2 h1 :=
  eq_of_toRLSStruct_eq (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h1)
    (RLSUB_2.th14 hV.2 h1.1 h2.1)

/-- Mizar `RUSUB_2:15`: `W1 /\ (W2 /\ W3) = (W1 /\ W2) /\ W3`. -/
theorem th15 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V) :
    subMeet hV h1 (subMeet_isSubspace hV h2 h3) = subMeet hV (subMeet_isSubspace hV h1 h2) h3 :=
  eq_of_toRLSStruct_eq
    (subMeet_isSubspace hV h1 (subMeet_isSubspace hV h2 h3))
    (subMeet_isSubspace hV (subMeet_isSubspace hV h1 h2) h3)
    (RLSUB_2.th15 hV.2 h1.1 h2.1 h3.1)

/-- Mizar `RUSUB_2:16`: `W1 /\ W2 is Subspace of W1 ∧ W1 /\ W2 is Subspace of W2`. -/
theorem th16 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    RUSUB_1.isSubspace (subMeet hV h1 h2) W1 ∧ RUSUB_1.isSubspace (subMeet hV h1 h2) W2 :=
  let ⟨hL, hR⟩ := RLSUB_2.th16 hV.2 h1.1 h2.1
  ⟨isSubspace_of_toRLSStruct (subMeet_isSubspace hV h1 h2) h1 hL,
   isSubspace_of_toRLSStruct (subMeet_isSubspace hV h1 h2) h2 hR⟩

/-- Mizar `RUSUB_2:17`: `W1 is Subspace of W2 ↔ W1 /\ W2 = W1`. -/
theorem th17 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    RUSUB_1.isSubspace W1 W2 ↔ subMeet hV h1 h2 = W1 := by
  constructor
  · intro h12
    exact eq_of_toRLSStruct_eq (subMeet_isSubspace hV h1 h2) h1
      ((RLSUB_2.th17 hV.2 h1.1 h2.1).mp h12.1)
  · intro heq
    exact isSubspace_of_toRLSStruct h1 h2
      ((RLSUB_2.th17 hV.2 h1.1 h2.1).mpr (congrArg BHSP_1.UNITSTR.toRLSStruct heq))

/-- Mizar `RUSUB_2:18`: `(0).V /\ W = (0).V ∧ W /\ (0).V = (0).V`. -/
theorem th18 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) :
    subMeet hV (RUSUB_1.ZeroSubspace_isSubspace hV).1 hW = RUSUB_1.ZeroSubspace hV ∧
    subMeet hV hW (RUSUB_1.ZeroSubspace_isSubspace hV).1 = RUSUB_1.ZeroSubspace hV := by
  have ⟨hL, hR⟩ := RLSUB_2.th18 hV.2 hW.1
  exact ⟨eq_of_toRLSStruct_eq (subMeet_isSubspace hV _ hW) (RUSUB_1.ZeroSubspace_isSubspace hV).1 hL,
         eq_of_toRLSStruct_eq (subMeet_isSubspace hV hW _) (RUSUB_1.ZeroSubspace_isSubspace hV).1 hR⟩

/-- Mizar `RUSUB_2:19`: `(0).V /\ (Omega).V = (0).V ∧ (Omega).V /\ (0).V = (0).V`. -/
theorem th19 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    subMeet hV (RUSUB_1.ZeroSubspace_isSubspace hV).1 (RUSUB_1.th19 hV) =
      RUSUB_1.ZeroSubspace hV ∧
    subMeet hV (RUSUB_1.th19 hV) (RUSUB_1.ZeroSubspace_isSubspace hV).1 =
      RUSUB_1.ZeroSubspace hV :=
  th18 hV (RUSUB_1.th19 hV)

/-- Mizar `RUSUB_2:20`: `(Omega).V /\ W = W ∧ W /\ (Omega).V = W`. -/
theorem th20 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) :
    subMeet hV (RUSUB_1.th19 hV) hW = W ∧
    subMeet hV hW (RUSUB_1.th19 hV) = W := by
  have ⟨hL, hR⟩ := RLSUB_2.th20 hV.2 hW.1
  exact ⟨eq_of_toRLSStruct_eq (subMeet_isSubspace hV _ hW) hW hL,
         eq_of_toRLSStruct_eq (subMeet_isSubspace hV hW _) hW hR⟩

/-- Mizar `RUSUB_2:21`: `(Omega).V /\ (Omega).V = V`. -/
theorem th21 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    subMeet hV (RUSUB_1.th19 hV) (RUSUB_1.th19 hV) = V :=
  (th20 hV (RUSUB_1.th19 hV)).1

/-- Mizar `RUSUB_2:22`: `W1 /\ W2 is Subspace of W1 + W2`. -/
theorem th22 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    RUSUB_1.isSubspace (subMeet hV h1 h2) (subAdd hV h1 h2) :=
  isSubspace_of_toRLSStruct (subMeet_isSubspace hV h1 h2) (subAdd_isSubspace hV h1 h2)
    (RLSUB_2.th22 hV.2 h1.1 h2.1)

/-- Mizar `RUSUB_2:23`: `(W1 /\ W2) + W2 = W2`. -/
theorem th23 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    subAdd hV (subMeet_isSubspace hV h1 h2) h2 = W2 :=
  eq_of_toRLSStruct_eq (subAdd_isSubspace hV (subMeet_isSubspace hV h1 h2) h2) h2
    (RLSUB_2.th23 hV.2 h1.1 h2.1)

/-- Mizar `RUSUB_2:24`: `W2 /\ (W2 + W1) = W2`. -/
theorem th24 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    subMeet hV h2 (subAdd_isSubspace hV h2 h1) = W2 :=
  eq_of_toRLSStruct_eq (subMeet_isSubspace hV h2 (subAdd_isSubspace hV h2 h1)) h2
    (RLSUB_2.th24 hV.2 h2.1 h1.1)

/-- Mizar `RUSUB_2:25`: `(W1 /\ W2) + (W2 /\ W3) is Subspace of W2 /\ (W1 + W3)`. -/
theorem th25 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V) :
    RUSUB_1.isSubspace
      (subAdd hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3))
      (subMeet hV h2 (subAdd_isSubspace hV h1 h3)) :=
  isSubspace_of_toRLSStruct
    (subAdd_isSubspace hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3))
    (subMeet_isSubspace hV h2 (subAdd_isSubspace hV h1 h3))
    (RLSUB_2.th25 hV.2 h1.1 h2.1 h3.1)

/-- Mizar `RUSUB_2:26`: `W1 ⊆ W2 → W2 /\ (W1 + W3) = (W1 /\ W2) + (W2 /\ W3)`. -/
theorem th26 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h12 : RUSUB_1.isSubspace W1 W2) :
    subMeet hV h2 (subAdd_isSubspace hV h1 h3) =
      subAdd hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3) :=
  eq_of_toRLSStruct_eq
    (subMeet_isSubspace hV h2 (subAdd_isSubspace hV h1 h3))
    (subAdd_isSubspace hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3))
    (RLSUB_2.th26 hV.2 h1.1 h2.1 h3.1 h12.1)

/-- Mizar `RUSUB_2:27`: `W2 + (W1 /\ W3) is Subspace of (W1 + W2) /\ (W2 + W3)`. -/
theorem th27 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V) :
    RUSUB_1.isSubspace
      (subAdd hV h2 (subMeet_isSubspace hV h1 h3))
      (subMeet hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3)) :=
  isSubspace_of_toRLSStruct
    (subAdd_isSubspace hV h2 (subMeet_isSubspace hV h1 h3))
    (subMeet_isSubspace hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3))
    (RLSUB_2.th27 hV.2 h1.1 h2.1 h3.1)

/-- Mizar `RUSUB_2:28`: `W1 ⊆ W2 → W2 + (W1 /\ W3) = (W1 + W2) /\ (W2 + W3)`. -/
theorem th28 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h12 : RUSUB_1.isSubspace W1 W2) :
    subAdd hV h2 (subMeet_isSubspace hV h1 h3) =
      subMeet hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3) :=
  eq_of_toRLSStruct_eq
    (subAdd_isSubspace hV h2 (subMeet_isSubspace hV h1 h3))
    (subMeet_isSubspace hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3))
    (RLSUB_2.th28 hV.2 h1.1 h2.1 h3.1 h12.1)

/-- Mizar `RUSUB_2:29`: Modular law: `W1 ⊆ W3 → W1 + (W2 /\ W3) = (W1 + W2) /\ W3`. -/
theorem th29 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h13 : RUSUB_1.isSubspace W1 W3) :
    subAdd hV h1 (subMeet_isSubspace hV h2 h3) =
      subMeet hV (subAdd_isSubspace hV h1 h2) h3 :=
  eq_of_toRLSStruct_eq
    (subAdd_isSubspace hV h1 (subMeet_isSubspace hV h2 h3))
    (subMeet_isSubspace hV (subAdd_isSubspace hV h1 h2) h3)
    (RLSUB_2.th29 hV.2 h1.1 h2.1 h3.1 h13.1)

/-- Mizar `RUSUB_2:30`: `W1 + W2 = W2 ↔ W1 /\ W2 = W1`. -/
theorem th30 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    subAdd hV h1 h2 = W2 ↔ subMeet hV h1 h2 = W1 :=
  (th8 hV h1 h2).symm.trans (th17 hV h1 h2)

/-- Mizar `RUSUB_2:31`: `W1 ⊆ W2 → W1 + W3 is Subspace of W2 + W3`. -/
theorem th31 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h12 : RUSUB_1.isSubspace W1 W2) :
    RUSUB_1.isSubspace (subAdd hV h1 h3) (subAdd hV h2 h3) :=
  isSubspace_of_toRLSStruct (subAdd_isSubspace hV h1 h3) (subAdd_isSubspace hV h2 h3)
    (RLSUB_2.th31 hV.2 h1.1 h2.1 h3.1 h12.1)

/-- Mizar `RUSUB_2:32`: Union of two subspaces is a subspace iff one is contained in the other. -/
theorem th32 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    (∃ W, RUSUB_1.isSubspace W V ∧ W.carrier = W1.carrier ∪ W2.carrier) ↔
      RUSUB_1.isSubspace W1 W2 ∨ RUSUB_1.isSubspace W2 W1 := by
  constructor
  · rintro ⟨W, hW, hWcar⟩
    rcases (RLSUB_2.th32 hV.2 h1.1 h2.1).mp ⟨W.toRLSStruct, hW.1, hWcar⟩ with h12 | h21
    · exact Or.inl (isSubspace_of_toRLSStruct h1 h2 h12)
    · exact Or.inr (isSubspace_of_toRLSStruct h2 h1 h21)
  · rintro (h12 | h21)
    · rcases (RLSUB_2.th32 hV.2 h1.1 h2.1).mpr (Or.inl h12.1) with ⟨W', hW', hcar⟩
      exact ⟨liftSubspace (V := V) W' hW'.2.1, liftSubspace_isSubspace hW', hcar⟩
    · rcases (RLSUB_2.th32 hV.2 h1.1 h2.1).mpr (Or.inr h21.1) with ⟨W', hW', hcar⟩
      exact ⟨liftSubspace (V := V) W' hW'.2.1, liftSubspace_isSubspace hW', hcar⟩

-- ============================================================================
-- Section 2: Subspaces(V), Direct Sums, Linear Complements & Decomposition
--            (Def3 - Def6 & Th33 - Th53)
-- ============================================================================

/-- Mizar `RUSUB_2:def 3`: Set of all strict subspaces of `V`, represented by their carriers
    (in bijection with strict subspaces of `V` via `RUSUB_1.th24`). -/
noncomputable def Subspaces (V : BHSP_1.UNITSTR.{u}) : TarskiSet.{u} :=
  RLSUB_2.Subspaces V.toRLSStruct

theorem Subspaces_mem {V : BHSP_1.UNITSTR.{u}} {A : TarskiSet.{u}} :
    A ∈ Subspaces V ↔ ∃ W : BHSP_1.UNITSTR.{u}, RUSUB_1.isSubspace W V ∧ W.carrier = A := by
  rw [Subspaces, RLSUB_2.Subspaces_mem]
  constructor
  · rintro ⟨W', hW', rfl⟩
    exact ⟨liftSubspace (V := V) W' hW'.2.1, liftSubspace_isSubspace hW', rfl⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨W.toRLSStruct, hW.1, rfl⟩

/-- Mizar `RUSUB_2:33`: `V ∈ Subspaces(V)`. -/
theorem th33 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    V.carrier ∈ Subspaces V :=
  RLSUB_2.th33 hV.2

/-- Mizar `RUSUB_2:def 4`: `V is_the_direct_sum_of W1, W2` iff `V = W1 + W2 ∧ W1 /\ W2 = (0).V`. -/
def isTheDirectSumOf {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    Prop :=
  subAdd hV h1 h2 = V ∧ subMeet hV h1 h2 = RUSUB_1.ZeroSubspace hV

theorem isTheDirectSumOf_iff_rls {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    isTheDirectSumOf hV h1 h2 ↔ RLSUB_2.isTheDirectSumOf hV.2 h1.1 h2.1 := by
  constructor
  · rintro ⟨hAdd, hMeet⟩
    exact ⟨congrArg BHSP_1.UNITSTR.toRLSStruct hAdd, congrArg BHSP_1.UNITSTR.toRLSStruct hMeet⟩
  · rintro ⟨hAdd, hMeet⟩
    exact ⟨eq_of_toRLSStruct_eq (subAdd_isSubspace hV h1 h2) (RUSUB_1.th19 hV) hAdd,
           eq_of_toRLSStruct_eq (subMeet_isSubspace hV h1 h2) (RUSUB_1.ZeroSubspace_isSubspace hV).1 hMeet⟩

/-- Mizar `RUSUB_2:def 5`: `L` is a `Linear_Compl of W` in `V` iff `V is_the_direct_sum_of L, W`. -/
def isLinearCompl {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V) :
    Prop :=
  isTheDirectSumOf hV hL hW

theorem exists_linear_compl {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) :
    ∃ L, ∃ hL : RUSUB_1.isSubspace L V, isLinearCompl hV hW hL := by
  rcases RLSUB_2.exists_linear_compl hV.2 hW.1 with ⟨L', hL', hlc⟩
  refine ⟨liftSubspace (V := V) L' hL'.2.1, liftSubspace_isSubspace hL', ?_⟩
  exact (isTheDirectSumOf_iff_rls hV (liftSubspace_isSubspace hL') hW).mpr hlc

/-- Mizar `RUSUB_2:34`: `V is_the_direct_sum_of W1, W2 → W2 is Linear_Compl of W1`. -/
theorem th34 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) :
    isLinearCompl hV h1 h2 :=
  (isTheDirectSumOf_iff_rls hV h2 h1).mpr
    (RLSUB_2.th34 hV.2 h1.1 h2.1 ((isTheDirectSumOf_iff_rls hV h1 h2).mp hds))

/-- Mizar `RUSUB_2:35`: If `L` is a `Linear_Compl of W`, then `V` is the direct sum of `L, W` and `W, L`. -/
theorem th35 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) :
    isTheDirectSumOf hV hL hW ∧ isTheDirectSumOf hV hW hL :=
  ⟨hlc, th34 hV hL hW hlc⟩

/-- Mizar `RUSUB_2:36`: For a linear complement `L` of `W`, `W + L = V ∧ L + W = V`. -/
theorem th36 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) :
    subAdd hV hW hL = V ∧ subAdd hV hL hW = V :=
  ⟨(th35 hV hW hL hlc).2.1, hlc.1⟩

/-- Mizar `RUSUB_2:37`: For a linear complement `L` of `W`, `W /\ L = (0).V ∧ L /\ W = (0).V`. -/
theorem th37 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) :
    subMeet hV hW hL = RUSUB_1.ZeroSubspace hV ∧ subMeet hV hL hW = RUSUB_1.ZeroSubspace hV :=
  ⟨(th35 hV hW hL hlc).2.2, hlc.2⟩

/-- Mizar `RUSUB_2:38`: `V is_the_direct_sum_of W1, W2 → V is_the_direct_sum_of W2, W1`. -/
theorem th38 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) :
    isTheDirectSumOf hV h2 h1 :=
  th34 hV h1 h2 hds

/-- Mizar `RUSUB_2:39`: `V` is the direct sum of `(0).V, (Omega).V` and `(Omega).V, (0).V`. -/
theorem th39 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    isTheDirectSumOf hV (RUSUB_1.ZeroSubspace_isSubspace hV).1 (RUSUB_1.th19 hV) ∧
    isTheDirectSumOf hV (RUSUB_1.th19 hV) (RUSUB_1.ZeroSubspace_isSubspace hV).1 :=
  ⟨⟨(th10 hV).1, (th19 hV).1⟩, ⟨(th10 hV).2, (th19 hV).2⟩⟩

/-- Mizar `RUSUB_2:40`: `L` is a `Linear_Compl of W → W` is a `Linear_Compl of L`. -/
theorem th40 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) :
    isLinearCompl hV hL hW :=
  th34 hV hL hW hlc

/-- Mizar `RUSUB_2:41`: `(0).V` and `(Omega).V` are mutual linear complements. -/
theorem th41 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    isLinearCompl hV (RUSUB_1.th19 hV) (RUSUB_1.ZeroSubspace_isSubspace hV).1 ∧
    isLinearCompl hV (RUSUB_1.ZeroSubspace_isSubspace hV).1 (RUSUB_1.th19 hV) :=
  th39 hV

/-- Mizar `RUSUB_2:42`: Non-disjoint intersection of cosets of `W1` and `W2` is a coset of `W1 /\ W2`. -/
theorem th42 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    {C1 C2 : TarskiSet.{u}} (hC1 : RUSUB_1.isCoset V W1 C1) (hC2 : RUSUB_1.isCoset V W2 C2)
    (hmeets : C1 ∩ C2 ≠ (∅ : TarskiSet.{u})) :
    RUSUB_1.isCoset V (subMeet hV h1 h2) (C1 ∩ C2) :=
  RLSUB_2.th42 hV.2 h1.1 h2.1 hC1 hC2 hmeets

/-- Mizar `RUSUB_2:43`: `V is_the_direct_sum_of W1, W2` iff every coset of `W1` meets every coset of `W2` in a singleton. -/
theorem th43 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    isTheDirectSumOf hV h1 h2 ↔
      ∀ C1 C2, RUSUB_1.isCoset V W1 C1 → RUSUB_1.isCoset V W2 C2 →
        ∃ v, v ∈ V.carrier ∧ C1 ∩ C2 = TARSKI.singleton v :=
  (isTheDirectSumOf_iff_rls hV h1 h2).trans (RLSUB_2.th43 hV.2 h1.1 h2.1)

/-- Mizar `RUSUB_2:44`: `W1 + W2 = V ↔ ∀ v ∈ V, ∃ v1 ∈ W1, ∃ v2 ∈ W2, v = v1 + v2`. -/
theorem th44 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    subAdd hV h1 h2 = V ↔
      ∀ v, v ∈ V.carrier → ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧
        v = ALGSTR_0.add V.toAddMagma v1 v2 := by
  constructor
  · intro heq
    exact (RLSUB_2.th44 hV.2 h1.1 h2.1).mp (congrArg BHSP_1.UNITSTR.toRLSStruct heq)
  · intro hall
    exact eq_of_toRLSStruct_eq (subAdd_isSubspace hV h1 h2) (RUSUB_1.th19 hV)
      ((RLSUB_2.th44 hV.2 h1.1 h2.1).mpr hall)

/-- Mizar `RUSUB_2:45`: Uniqueness of direct-sum decomposition. -/
theorem th45 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2)
    {v v1 v2 u1 u2 : TarskiSet.{u}}
    (hv1 : v1 ∈ W1.carrier) (hu1 : u1 ∈ W1.carrier)
    (hv2 : v2 ∈ W2.carrier) (hu2 : u2 ∈ W2.carrier)
    (heq1 : v = ALGSTR_0.add V.toAddMagma v1 v2)
    (heq2 : v = ALGSTR_0.add V.toAddMagma u1 u2) :
    v1 = u1 ∧ v2 = u2 :=
  RLSUB_2.th45 hV.2 h1.1 h2.1 ((isTheDirectSumOf_iff_rls hV h1 h2).mp hds)
    hv1 hu1 hv2 hu2 heq1 heq2

/-- Mizar `RUSUB_2:46`: If `W1 + W2 = V` and some vector has unique decomposition, then `V` is the direct sum of `W1, W2`. -/
theorem th46 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hAdd : subAdd hV h1 h2 = V)
    (huniq : ∃ v, v ∈ V.carrier ∧ ∀ v1 v2 u1 u2,
      v1 ∈ W1.carrier → u1 ∈ W1.carrier → v2 ∈ W2.carrier → u2 ∈ W2.carrier →
      v = ALGSTR_0.add V.toAddMagma v1 v2 → v = ALGSTR_0.add V.toAddMagma u1 u2 →
      v1 = u1 ∧ v2 = u2) :
    isTheDirectSumOf hV h1 h2 :=
  (isTheDirectSumOf_iff_rls hV h1 h2).mpr
    (RLSUB_2.th46 hV.2 h1.1 h2.1 (congrArg BHSP_1.UNITSTR.toRLSStruct hAdd) huniq)

/-- Mizar `RUSUB_2:def 6`: Direct-sum decomposition `v |-- (W1, W2)`. -/
noncomputable def decomp {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) (v : TarskiSet.{u}) : TarskiSet.{u} :=
  RLSUB_2.decomp hV.2 h1.1 h2.1 ((isTheDirectSumOf_iff_rls hV h1 h2).mp hds) v

theorem decomp_spec {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    decomp hV h1 h2 hds v ∈ ZFMISC_1.product V.carrier V.carrier ∧
    v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst (decomp hV h1 h2 hds v)) (XTUPLE_0.snd (decomp hV h1 h2 hds v)) ∧
    XTUPLE_0.fst (decomp hV h1 h2 hds v) ∈ W1.carrier ∧
    XTUPLE_0.snd (decomp hV h1 h2 hds v) ∈ W2.carrier :=
  RLSUB_2.decomp_spec hV.2 h1.1 h2.1 ((isTheDirectSumOf_iff_rls hV h1 h2).mp hds) hv

theorem decomp_unique {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v t : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (ht : t ∈ ZFMISC_1.product V.carrier V.carrier)
    (hsum : v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t))
    (ht1 : XTUPLE_0.fst t ∈ W1.carrier) (ht2 : XTUPLE_0.snd t ∈ W2.carrier) :
    t = decomp hV h1 h2 hds v :=
  RLSUB_2.decomp_unique hV.2 h1.1 h2.1 ((isTheDirectSumOf_iff_rls hV h1 h2).mp hds) hv ht hsum ht1 ht2

/-- Mizar `RUSUB_2:47`: `(v |-- (W1, W2))`1 = (v |-- (W2, W1))`2`. -/
theorem th47 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hV h1 h2 hds v) = XTUPLE_0.snd (decomp hV h2 h1 (th38 hV h1 h2 hds) v) :=
  RLSUB_2.th47 hV.2 h1.1 h2.1 ((isTheDirectSumOf_iff_rls hV h1 h2).mp hds) hv

/-- Mizar `RUSUB_2:48`: `(v |-- (W1, W2))`2 = (v |-- (W2, W1))`1`. -/
theorem th48 {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.snd (decomp hV h1 h2 hds v) = XTUPLE_0.fst (decomp hV h2 h1 (th38 hV h1 h2 hds) v) :=
  RLSUB_2.th48 hV.2 h1.1 h2.1 ((isTheDirectSumOf_iff_rls hV h1 h2).mp hds) hv

/-- Mizar `RUSUB_2:49`: Uniqueness of `v |-- (W, L)` for a linear complement `L` of `W`. -/
theorem th49 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v t : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (ht : t ∈ ZFMISC_1.product V.carrier V.carrier)
    (hsum : ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t) = v)
    (ht1 : XTUPLE_0.fst t ∈ W.carrier) (ht2 : XTUPLE_0.snd t ∈ L.carrier) :
    t = decomp hV hW hL (th35 hV hW hL hlc).2 v :=
  RLSUB_2.th49 hV.2 hW.1 hL.1 ((isTheDirectSumOf_iff_rls hV hL hW).mp hlc) hv ht hsum ht1 ht2

/-- Mizar `RUSUB_2:50`: `(v |-- (W, L))`1 + (v |-- (W, L))`2 = v`. -/
theorem th50 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst (decomp hV hW hL (th35 hV hW hL hlc).2 v))
      (XTUPLE_0.snd (decomp hV hW hL (th35 hV hW hL hlc).2 v)) = v :=
  RLSUB_2.th50 hV.2 hW.1 hL.1 ((isTheDirectSumOf_iff_rls hV hL hW).mp hlc) hv

/-- Mizar `RUSUB_2:51`: `(v |-- (W, L))`1 ∈ W ∧ (v |-- (W, L))`2 ∈ L`. -/
theorem th51 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hV hW hL (th35 hV hW hL hlc).2 v) ∈ W.carrier ∧
    XTUPLE_0.snd (decomp hV hW hL (th35 hV hW hL hlc).2 v) ∈ L.carrier :=
  RLSUB_2.th51 hV.2 hW.1 hL.1 ((isTheDirectSumOf_iff_rls hV hL hW).mp hlc) hv

/-- Mizar `RUSUB_2:52`: `(v |-- (W, L))`1 = (v |-- (L, W))`2`. -/
theorem th52 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hV hW hL (th35 hV hW hL hlc).2 v) =
      XTUPLE_0.snd (decomp hV hL hW hlc v) :=
  RLSUB_2.th52 hV.2 hW.1 hL.1 ((isTheDirectSumOf_iff_rls hV hL hW).mp hlc) hv

/-- Mizar `RUSUB_2:53`: `(v |-- (W, L))`2 = (v |-- (L, W))`1`. -/
theorem th53 {V W L : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V) (hL : RUSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.snd (decomp hV hW hL (th35 hV hW hL hlc).2 v) =
      XTUPLE_0.fst (decomp hV hL hW hlc v) :=
  RLSUB_2.th53 hV.2 hW.1 hL.1 ((isTheDirectSumOf_iff_rls hV hL hW).mp hlc) hv

-- ============================================================================
-- Section 3: Lattice of Subspaces (Def7 - Def8 & Th54 - Th63)
-- ============================================================================

/-- Mizar `RUSUB_2:def 7`: Binary join operation `SubJoin(V)` on `Subspaces(V)`. -/
noncomputable def SubJoin {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    TarskiSet.{u} :=
  RLSUB_2.SubJoin hV.2

theorem SubJoin_isBinOp {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    BINOP_1.isBinOp (SubJoin hV) (Subspaces V) :=
  RLSUB_2.SubJoin_isBinOp hV.2

theorem SubJoin_apply {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    BINOP_1.apply2 (SubJoin hV) W1.carrier W2.carrier = (subAdd hV h1 h2).carrier :=
  RLSUB_2.SubJoin_apply hV.2 h1.1 h2.1

/-- Mizar `RUSUB_2:def 8`: Binary meet operation `SubMeet(V)` on `Subspaces(V)`. -/
noncomputable def SubMeet {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    TarskiSet.{u} :=
  RLSUB_2.SubMeet hV.2

theorem SubMeet_isBinOp {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    BINOP_1.isBinOp (SubMeet hV) (Subspaces V) :=
  RLSUB_2.SubMeet_isBinOp hV.2

theorem SubMeet_apply {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    BINOP_1.apply2 (SubMeet hV) W1.carrier W2.carrier = (subMeet hV h1 h2).carrier :=
  RLSUB_2.SubMeet_apply hV.2 h1.1 h2.1

/-- The subspace lattice `LattStr (# Subspaces(V), SubJoin(V), SubMeet(V) #)`. -/
noncomputable def SubspaceLattice {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    LATTICES.LattStr.{u} :=
  RLSUB_2.SubspaceLattice hV.2

/-- Mizar `RUSUB_2:54`: `LattStr (# Subspaces(V), SubJoin(V), SubMeet(V) #)` is a `Lattice`. -/
theorem th54 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    LATTICES.isLattice (SubspaceLattice hV) :=
  RLSUB_2.th54 hV.2

/-- Mizar `RUSUB_2:55`: `SubspaceLattice V` is `lower-bounded`. -/
theorem th55 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    LATTICES.isLowerBounded (SubspaceLattice hV).toMeetSemiLattStr :=
  RLSUB_2.th55 hV.2

/-- Mizar `RUSUB_2:56`: `SubspaceLattice V` is `upper-bounded`. -/
theorem th56 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    LATTICES.isUpperBounded (SubspaceLattice hV).toJoinSemiLattStr :=
  RLSUB_2.th56 hV.2

/-- Mizar `RUSUB_2:57`: `SubspaceLattice V` is a `01_Lattice`. -/
theorem th57 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    LATTICES.isLattice (SubspaceLattice hV) ∧ LATTICES.isBounded (SubspaceLattice hV) :=
  RLSUB_2.th57 hV.2

/-- Mizar `RUSUB_2:58`: `SubspaceLattice V` is `modular`. -/
theorem th58 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    LATTICES.isModular (SubspaceLattice hV) :=
  RLSUB_2.th58 hV.2

/-- Mizar `RUSUB_2:59`: `SubspaceLattice V` is `complemented`. -/
theorem th59 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    LATTICES.isComplemented (SubspaceLattice hV) :=
  RLSUB_2.th59 hV.2

/-- Mizar `RUSUB_2:60`: `W1 ⊆ W2 → W1 /\ W3 is Subspace of W2 /\ W3`. -/
theorem th60 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (h1 : RUSUB_1.isSubspace W1 V)
    (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h12 : RUSUB_1.isSubspace W1 W2) :
    RUSUB_1.isSubspace (subMeet hV h1 h3) (subMeet hV h2 h3) :=
  isSubspace_of_toRLSStruct (subMeet_isSubspace hV h1 h3) (subMeet_isSubspace hV h2 h3)
    (RLSUB_2.th60 hV.2 h1.1 h2.1 h3.1 h12.1)

/-- Mizar `RUSUB_2:61`: If every `v ∈ V` lies in `W`, then `W = V`. -/
theorem th61 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V)
    (hall : ∀ v, v ∈ V.carrier → v ∈ W.carrier) :
    W = V :=
  RUSUB_1.th24 hW (RUSUB_1.th19 hV) (TARSKI.extensionality (fun x => ⟨fun hx => hW.1.2.1 x hx, hall x⟩))

/-- Mizar `RUSUB_2:62`: For every `v ∈ V` and subspace `W`, there exists a coset `C` of `W` with `v ∈ C`. -/
theorem th62 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ∃ C, RUSUB_1.isCoset V W C ∧ v ∈ C :=
  ⟨RUSUB_1.coset V v W, ⟨v, SUBSET_1.isElement_of hv, rfl⟩,
   RUSUB_1.th37 hV hW (SUBSET_1.isElement_of hv)⟩

/-- Mizar `RUSUB_2:63`: `x ∈ v + W ↔ ∃ u ∈ W, x = v + u`. -/
theorem th63 {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V)
    {v x : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    x ∈ RUSUB_1.coset V v W ↔ ∃ u, u ∈ W.carrier ∧ x = ALGSTR_0.add V.toAddMagma v u :=
  RLSUB_1.th63 hV.2 hW.1 (SUBSET_1.isElement_of hv)

end RUSUB_2

