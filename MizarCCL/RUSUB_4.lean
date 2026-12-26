module

public import MizarCCL.RLVECT_5
public import MizarCCL.RUSUB_3

/-
Copyright (c) 2002-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# RUSUB_4 — Dimension of Real Unitary Space

1-1 Lean 4 translation of Mizar `RUSUB_4`
(Noboru Endou, Takashi Mitsuishi, Yasunari Shidama, October 9, 2002).

Translates all 9 definitions (`isFiniteDimensional`, `dim`, `nSubspacesOf`,
`isAffine`, `UpRLS`, `Up`, `isSubspaceLike`, `setAddVec`, `setAdd`),
the commutativity redefinition of `setAdd`, and all 36 theorems (`th1`–`th36`).
-/

@[expose] public section

namespace RUSUB_4

universe u

open XBOOLE_0

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt

/-! ## Local helpers -/

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) :
    SUBSET_1.isElement x X :=
  SUBSET_1.isElement_of hx

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h01 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro z
    change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
    rw [XBOOLE_0.def3]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (XBOOLE_0.empty_iff z).mp) id⟩
  rw [h01]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNatural

private theorem two_isReal : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.add_isReal one_isReal one_isReal

private theorem two_ne_zero : ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) ≠ (∅ : TarskiSet.{u}) := by
  intro h0
  have h1le2 : (FUNCT_3.one : TarskiSet.{u}) ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
    NAT_1.th11 one_isNatural one_isNatural
  rw [h0] at h1le2
  have h0le1 : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one : TarskiSet.{u}) := NAT_1.th2 one_isNatural
  have h10 : (FUNCT_3.one : TarskiSet.{u}) = ∅ :=
    XXREAL_0.th1 (XREAL_0.real_isExtReal one_isReal) (XREAL_0.real_isExtReal zero_isReal) h1le2 h0le1
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  exact (XBOOLE_0.empty_iff ∅).mp (h10 ▸ hmem)

private theorem real_sub_add_cancel {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    (a -ᶜ b) +ᶜ b = a :=
  (XCMPLX_1.th27 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)).symm

private theorem real_inv_mul_cancel {a : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hne : a ≠ (∅ : TarskiSet.{u})) :
    XCMPLX_0.inv a *ᶜ a = FUNCT_3.one := by
  have h1 := (XCMPLX_0.def7 (XREAL_0.real_isComplex ha)).1 hne
  exact (XCMPLX_0.mul_comm (XREAL_0.real_isComplex (XREAL_0.inv_isReal ha)) (XREAL_0.real_isComplex ha)).trans h1

private theorem real_mul_one {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a *ᶜ FUNCT_3.one = a := by
  have haR : a ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp ha
  have h1R : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp one_isReal
  have h0R : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp zero_isReal
  have haC : a = ARYTM_0.mkComplex a ∅ := ((ARYTM_0.def5 a ∅).1 rfl).symm
  have h1C : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  calc a *ᶜ FUNCT_3.one
      = ARYTM_0.mkComplex a ∅ *ᶜ ARYTM_0.mkComplex FUNCT_3.one ∅ := by rw [← haC, ← h1C]
    _ = ARYTM_0.mkComplex a ∅ := by
          rw [XCMPLX_0.mul_mkComplex haR h0R h1R h0R,
              ARYTM_0.th19 haR h1R rfl, ARYTM_0.th12 h0R h0R rfl, ARYTM_0.opp_zero,
              ARYTM_0.th11 haR h0R rfl, ARYTM_0.th12 haR h0R rfl,
              ARYTM_0.th19 h0R h1R rfl, ARYTM_0.th11 h0R h0R rfl]
    _ = a := haC.symm

private theorem real_one_sub_half :
    (FUNCT_3.one : TarskiSet.{u}) -ᶜ XCMPLX_0.inv ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) =
      XCMPLX_0.inv ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) := by
  let two : TarskiSet.{u} := (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one
  let half : TarskiSet.{u} := XCMPLX_0.inv two
  have h2r : XREAL_0.isReal two := two_isReal
  have hhr : XREAL_0.isReal half := XREAL_0.inv_isReal h2r
  have h1c := XREAL_0.real_isComplex one_isReal
  have hhc := XREAL_0.real_isComplex hhr
  have hsum : half +ᶜ half = FUNCT_3.one := by
    have hmul : half *ᶜ two = FUNCT_3.one := real_inv_mul_cancel h2r two_ne_zero
    rw [← hmul]
    have hdist : half *ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) =
        (half *ᶜ FUNCT_3.one) +ᶜ (half *ᶜ FUNCT_3.one) :=
      XCMPLX_1.th8 hhc h1c h1c
    rw [hdist, real_mul_one hhr]
  calc (FUNCT_3.one : TarskiSet.{u}) -ᶜ half
      = (half +ᶜ half) -ᶜ half := by rw [hsum]
    _ = half := (XCMPLX_1.th26 hhc hhc).symm

private theorem Lin_toRLSStruct {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (A : TarskiSet.{u}) :
    (RUSUB_3.Lin hV A).toRLSStruct = RLVECT_3.Lin hV.2 A :=
  RUSUB_2.liftSubspace_toRLSStruct (RLVECT_3.Lin hV.2 A) (RLVECT_3.Lin_isSubspace hV.2 A).2.1

private theorem ZeroSubspace_toRLSStruct {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    (RUSUB_1.ZeroSubspace hV).toRLSStruct = RLSUB_1.ZeroSubspace hV.2 :=
  RLSUB_1.th30 (RUSUB_1.ZeroSubspace_isSubspace hV).1.1 (RLSUB_1.ZeroSubspace_isSubspace hV.2) rfl

private theorem subAdd_toRLSStruct {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    (RUSUB_2.subAdd hV h1 h2).toRLSStruct = RLSUB_2.subAdd hV.2 h1.1 h2.1 :=
  RUSUB_2.liftSubspace_toRLSStruct _ (RLSUB_2.subAdd_isSubspace hV.2 h1.1 h2.1).2.1

private theorem subMeet_toRLSStruct {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    (RUSUB_2.subMeet hV h1 h2).toRLSStruct = RLSUB_2.subMeet hV.2 h1.1 h2.1 :=
  RUSUB_2.liftSubspace_toRLSStruct _ (RLSUB_2.subMeet_isSubspace hV.2 h1.1 h2.1).2.1

/-! ## Finite-dimensional real unitary spaces (`RUSUB_4:1`–`7`, `Def1`) -/

/-- Mizar `RUSUB_4:1`: Steinitz exchange lemma for a real unitary space. -/
theorem th1 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A B v : TarskiSet.{u}} (hAsub : A ⊆ V.carrier) (hBsub : B ⊆ V.carrier)
    (hvIn : v ∈ (RUSUB_3.Lin hV (A ∪ B)).carrier)
    (hvNot : v ∉ (RUSUB_3.Lin hV B).carrier) :
    ∃ w, w ∈ A ∧ w ∈ (RUSUB_3.Lin hV (((A ∪ B) \ TARSKI.singleton w) ∪ TARSKI.singleton v)).carrier :=
  RLVECT_5.th21 hV.2 hAsub hBsub hvIn hvNot

/-- Mizar `RUSUB_4:2`: Steinitz exchange theorem for finite spanning set `A` and finite linearly independent set `B`. -/
theorem th2 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A B : TarskiSet.{u}} (hAsub : A ⊆ V.carrier) (hBsub : B ⊆ V.carrier)
    (hAfin : FINSET_1.isFinite A) (hBfin : FINSET_1.isFinite B)
    (hSpan : RUSUB_3.Lin hV A = V)
    (hBind : RLVECT_3.isLinearlyIndependent V.toRLSStruct B) :
    CARD_1.card B ≤ᵉ CARD_1.card A ∧
    ∃ C, C ⊆ A ∧ FINSET_1.isFinite C ∧
      CARD_1.card C = CARD_1.card A -ᶜ CARD_1.card B ∧
      RUSUB_3.Lin hV (B ∪ C) = V := by
  have hSpanRLS : RLVECT_3.Lin hV.2 A = V.toRLSStruct := by
    rw [← Lin_toRLSStruct hV A, hSpan]
  rcases RLVECT_5.th22 hV.2 hAsub hBsub hAfin hBfin hSpanRLS hBind with ⟨hle, C, hCA, hCfin, hCcard, hCspan⟩
  refine ⟨hle, C, hCA, hCfin, hCcard, ?_⟩
  apply RUSUB_1.th24 (RUSUB_3.Lin_isSubspace hV (B ∪ C)) (RUSUB_1.th19 hV)
  change (RLVECT_3.Lin hV.2 (B ∪ C)).carrier = V.carrier
  rw [hCspan]

/-- Mizar `RUSUB_4:def 1`: `V` is finite-dimensional iff it has a finite basis. -/
def isFiniteDimensional {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) : Prop :=
  ∃ A, FINSET_1.isFinite A ∧ RUSUB_3.isBasis hV A

theorem isFiniteDimensional_iff_rls {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    isFiniteDimensional hV ↔ RLVECT_5.isFiniteDimensional hV.2 := by
  constructor
  · rintro ⟨A, hAfin, hAb⟩
    exact ⟨A, hAfin, (RUSUB_3.isBasis_iff_rls hV).mp hAb⟩
  · rintro ⟨A, hAfin, hAb⟩
    exact ⟨A, hAfin, (RUSUB_3.isBasis_iff_rls hV).mpr hAb⟩

/-- Mizar `RUSUB_4:3`: Every basis of a finite-dimensional real unitary space is finite. -/
theorem th3 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) {I : TarskiSet.{u}} (hI : RUSUB_3.isBasis hV I) :
    FINSET_1.isFinite I :=
  RLVECT_5.th23 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) ((RUSUB_3.isBasis_iff_rls hV).mp hI)

/-- Mizar `RUSUB_4:4`: Every linearly independent subset of a finite-dimensional real unitary space is finite. -/
theorem th4 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) {A : TarskiSet.{u}} (hAsub : A ⊆ V.carrier)
    (hAind : RLVECT_3.isLinearlyIndependent V.toRLSStruct A) :
    FINSET_1.isFinite A :=
  RLVECT_5.th24 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hAsub hAind

/-- Mizar `RUSUB_4:5`: Any two bases of a finite-dimensional real unitary space have the same cardinality. -/
theorem th5 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) {A B : TarskiSet.{u}}
    (hA : RUSUB_3.isBasis hV A) (hB : RUSUB_3.isBasis hV B) :
    CARD_1.card A = CARD_1.card B :=
  RLVECT_5.th25 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd)
    ((RUSUB_3.isBasis_iff_rls hV).mp hA) ((RUSUB_3.isBasis_iff_rls hV).mp hB)

/-- Mizar `RUSUB_4:6`: The zero subspace `(0).V` is finite-dimensional. -/
theorem th6 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    isFiniteDimensional (RUSUB_1.ZeroSubspace_isSubspace hV).2.1 := by
  have h0 := RUSUB_1.ZeroSubspace_isSubspace hV
  refine ⟨∅, FINSET_1.empty_isFinite, fun _ h => absurd h (XBOOLE_0.empty_iff _).mp, RLVECT_3.th7 _, ?_⟩
  rw [RUSUB_3.th3 h0.2.1]
  have h00 := RUSUB_1.ZeroSubspace_isSubspace h0.2.1
  exact RUSUB_1.th24 (RUSUB_1.th21 h00.1 h0.1) h0.1 (by rw [h00.2.2, h0.2.2, h0.1.1.2.2.1])

/-- Mizar `RUSUB_4:7`: Every subspace of a finite-dimensional real unitary space is finite-dimensional. -/
theorem th7 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) (hW : RUSUB_1.isSubspace W V) :
    isFiniteDimensional (RUSUB_1.isSubspace_isRealUnitarySpace hV hW) :=
  (isFiniteDimensional_iff_rls (RUSUB_1.isSubspace_isRealUnitarySpace hV hW)).mpr
    (RLVECT_5.th27 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hW.1)

/-! ## Dimension of a real unitary space (`Def2`, `RUSUB_4:8`–`21`, `Def3`) -/

/-- Mizar `RUSUB_4:def 2`: Dimension `dim V` of a finite-dimensional real unitary space. -/
noncomputable def dim {V : BHSP_1.UNITSTR.{u}} {hV : BHSP_1.isRealUnitarySpace V}
    (hfd : isFiniteDimensional hV) : TarskiSet.{u} :=
  RLVECT_5.dim ((isFiniteDimensional_iff_rls hV).mp hfd)

/-- Specification of `RUSUB_4:def 2`: `dim V = card I` for every basis `I` of `V`. -/
theorem dim_eq_card_basis {V : BHSP_1.UNITSTR.{u}} {hV : BHSP_1.isRealUnitarySpace V}
    (hfd : isFiniteDimensional hV) {I : TarskiSet.{u}} (hI : RUSUB_3.isBasis hV I) :
    dim hfd = CARD_1.card I :=
  RLVECT_5.dim_eq_card_basis ((isFiniteDimensional_iff_rls hV).mp hfd)
    ((RUSUB_3.isBasis_iff_rls hV).mp hI)

theorem dim_isNatural {V : BHSP_1.UNITSTR.{u}} {hV : BHSP_1.isRealUnitarySpace V}
    (hfd : isFiniteDimensional hV) : ORDINAL1.isNatural (dim hfd) :=
  RLVECT_5.dim_isNatural ((isFiniteDimensional_iff_rls hV).mp hfd)

/-- Mizar `RUSUB_4:8`: For any subspace `W` of `V`, `dim W ≤ dim V`. -/
theorem th8 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) (hW : RUSUB_1.isSubspace W V) :
    dim (th7 hV hfd hW) ≤ᵉ dim hfd :=
  RLVECT_5.th28 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hW.1

/-- Mizar `RUSUB_4:9`: For a linearly independent subset `A` of `V`, `card A = dim(Lin A)`. -/
theorem th9 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) {A : TarskiSet.{u}} (hAsub : A ⊆ V.carrier)
    (hAind : RLVECT_3.isLinearlyIndependent V.toRLSStruct A) :
    CARD_1.card A = dim (th7 hV hfd (RUSUB_3.Lin_isSubspace hV A)) := by
  have hLin := RUSUB_3.Lin_isSubspace hV A
  have hAsubW : A ⊆ (RUSUB_3.Lin hV A).carrier := fun x hx => RLVECT_3.th15 hV.2 hAsub hx
  have hB : RUSUB_3.isBasis (RUSUB_1.isSubspace_isRealUnitarySpace hV hLin) A :=
    ⟨hAsubW, RUSUB_3.th23 hV hLin hAsubW hAind, (RUSUB_3.th28 hV hLin hAsubW).symm⟩
  exact (dim_eq_card_basis (th7 hV hfd hLin) hB).symm

/-- Mizar `RUSUB_4:10`: `dim V = dim (Omega).V`. -/
theorem th10 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = dim (th7 hV hfd (RUSUB_1.th19 hV)) := rfl

/-- Mizar `RUSUB_4:11`: `dim V = dim W ↔ (Omega).V = (Omega).W`. -/
theorem th11 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) (hW : RUSUB_1.isSubspace W V) :
    dim hfd = dim (th7 hV hfd hW) ↔ RUSUB_1.OmegaSubspace V = RUSUB_1.OmegaSubspace W := by
  constructor
  · intro heq
    have hRLS : V.toRLSStruct = W.toRLSStruct :=
      (RLVECT_5.th31 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hW.1).mp heq
    exact RUSUB_1.th24 (RUSUB_1.th19 hV) hW (congrArg (fun X => X.carrier) hRLS)
  · intro heq
    have hRLS : V.toRLSStruct = W.toRLSStruct := congrArg BHSP_1.UNITSTR.toRLSStruct heq
    exact (RLVECT_5.th31 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hW.1).mpr hRLS

/-- Mizar `RUSUB_4:12`: `dim V = 0 ↔ (Omega).V = (0).V`. -/
theorem th12 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = (∅ : TarskiSet.{u}) ↔ RUSUB_1.OmegaSubspace V = RUSUB_1.ZeroSubspace hV := by
  constructor
  · intro h0
    have hRLS := (RLVECT_5.th32 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd)).mp h0
    exact RUSUB_1.th24 (RUSUB_1.th19 hV) (RUSUB_1.ZeroSubspace_isSubspace hV).1
      (congrArg (fun X => X.carrier) hRLS)
  · intro heq
    have hRLS : V.toRLSStruct = RLSUB_1.ZeroSubspace hV.2 := by
      rw [← ZeroSubspace_toRLSStruct hV]; exact congrArg BHSP_1.UNITSTR.toRLSStruct heq
    exact (RLVECT_5.th32 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd)).mpr hRLS

/-- Mizar `RUSUB_4:13`: `dim V = 1 ↔ ∃ v ∈ V, v ≠ 0.V ∧ (Omega).V = Lin{v}`. -/
theorem th13 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = CARD_1.num1 ↔
      ∃ v, v ∈ V.carrier ∧ v ≠ V.ZeroF ∧ RUSUB_1.OmegaSubspace V = RUSUB_3.Lin hV (TARSKI.singleton v) := by
  rw [show dim hfd = RLVECT_5.dim ((isFiniteDimensional_iff_rls hV).mp hfd) from rfl,
      RLVECT_5.th33 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd)]
  constructor
  · rintro ⟨v, hv, hne, hEq⟩
    refine ⟨v, hv, hne, RUSUB_1.th24 (RUSUB_1.th19 hV) (RUSUB_3.Lin_isSubspace hV _) ?_⟩
    change V.carrier = (RLVECT_3.Lin hV.2 (TARSKI.singleton v)).carrier
    rw [← hEq]
  · rintro ⟨v, hv, hne, hEq⟩
    refine ⟨v, hv, hne, ?_⟩
    rw [← Lin_toRLSStruct hV (TARSKI.singleton v)]
    exact congrArg BHSP_1.UNITSTR.toRLSStruct hEq

/-- Mizar `RUSUB_4:14`: `dim V = 2 ↔ ∃ u v ∈ V, u ≠ v ∧ {u, v} lin. ind. ∧ (Omega).V = Lin{u, v}`. -/
theorem th14 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = CARD_1.num2 ↔
      ∃ u v, u ∈ V.carrier ∧ v ∈ V.carrier ∧ u ≠ v ∧
        RLVECT_3.isLinearlyIndependent V.toRLSStruct (TARSKI.upair u v) ∧
        RUSUB_1.OmegaSubspace V = RUSUB_3.Lin hV (TARSKI.upair u v) := by
  rw [show dim hfd = RLVECT_5.dim ((isFiniteDimensional_iff_rls hV).mp hfd) from rfl,
      RLVECT_5.th34 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd)]
  constructor
  · rintro ⟨u, v, hu, hv, hne, hind, hEq⟩
    refine ⟨u, v, hu, hv, hne, hind, RUSUB_1.th24 (RUSUB_1.th19 hV) (RUSUB_3.Lin_isSubspace hV _) ?_⟩
    change V.carrier = (RLVECT_3.Lin hV.2 (TARSKI.upair u v)).carrier
    rw [← hEq]
  · rintro ⟨u, v, hu, hv, hne, hind, hEq⟩
    refine ⟨u, v, hu, hv, hne, hind, ?_⟩
    rw [← Lin_toRLSStruct hV (TARSKI.upair u v)]
    exact congrArg BHSP_1.UNITSTR.toRLSStruct hEq

/-- Mizar `RUSUB_4:15`: Grassmann's formula `dim(W1 + W2) + dim(W1 /\ W2) = dim W1 + dim W2`. -/
theorem th15 {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    dim (th7 hV hfd (RUSUB_2.subAdd_isSubspace hV h1 h2)) +ᶜ
      dim (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2)) =
    dim (th7 hV hfd h1) +ᶜ dim (th7 hV hfd h2) := by
  have hG := RLVECT_5.th35 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) h1.1 h2.1
  have hAddDim : dim (th7 hV hfd (RUSUB_2.subAdd_isSubspace hV h1 h2)) =
      RLVECT_5.dim (RLVECT_5.th27 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd)
        (RLSUB_2.subAdd_isSubspace hV.2 h1.1 h2.1)) := by
    have hEq := subAdd_toRLSStruct hV h1 h2
    rcases (isFiniteDimensional_iff_rls _).mp (th7 hV hfd (RUSUB_2.subAdd_isSubspace hV h1 h2)) with ⟨I, _, hIb⟩
    unfold dim
    rw [RLVECT_5.dim_eq_card_basis _ hIb]
    have hIb' : RLVECT_3.isBasis (RLSUB_2.subAdd_isSubspace hV.2 h1.1 h2.1).1 I := by
      cases hEq; exact hIb
    exact (RLVECT_5.dim_eq_card_basis _ hIb').symm
  have hMeetDim : dim (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2)) =
      RLVECT_5.dim (RLVECT_5.th27 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd)
        (RLSUB_2.subMeet_isSubspace hV.2 h1.1 h2.1)) := by
    have hEq := subMeet_toRLSStruct hV h1 h2
    rcases (isFiniteDimensional_iff_rls _).mp (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2)) with ⟨I, _, hIb⟩
    unfold dim
    rw [RLVECT_5.dim_eq_card_basis _ hIb]
    have hIb' : RLVECT_3.isBasis (RLSUB_2.subMeet_isSubspace hV.2 h1.1 h2.1).1 I := by
      cases hEq; exact hIb
    exact (RLVECT_5.dim_eq_card_basis _ hIb').symm
  rw [hAddDim, hMeetDim]
  exact hG

/-- Mizar `RUSUB_4:16`: `dim W1 + dim W2 - dim V ≤ dim(W1 /\ W2)`. -/
theorem th16 {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) :
    (dim (th7 hV hfd h1) +ᶜ dim (th7 hV hfd h2)) -ᶜ dim hfd ≤ᵉ
      dim (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2)) := by
  have hG := th15 hV hfd h1 h2
  have hLe := th8 hV hfd (RUSUB_2.subAdd_isSubspace hV h1 h2)
  have hA := XREAL_0.natural_isReal (dim_isNatural (th7 hV hfd (RUSUB_2.subAdd_isSubspace hV h1 h2)))
  have hM := XREAL_0.natural_isReal (dim_isNatural (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2)))
  have hVr := XREAL_0.natural_isReal (dim_isNatural hfd)
  rw [← hG]
  have hStep : (dim (th7 hV hfd (RUSUB_2.subAdd_isSubspace hV h1 h2)) +ᶜ
      dim (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2))) -ᶜ dim hfd ≤ᵉ
      (dim hfd +ᶜ dim (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2))) -ᶜ dim hfd :=
    (XREAL_1.th9 (XREAL_0.add_isReal hA hM) (XREAL_0.add_isReal hVr hM) hVr).mp
      ((XREAL_1.th6 hA hVr hM).mp hLe)
  have hSimp : (dim hfd +ᶜ dim (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2))) -ᶜ dim hfd =
      dim (th7 hV hfd (RUSUB_2.subMeet_isSubspace hV h1 h2)) := by
    rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hVr) (XREAL_0.real_isComplex hM)]
    exact (XCMPLX_1.th26 (XREAL_0.real_isComplex hM) (XREAL_0.real_isComplex hVr)).symm
  rw [hSimp] at hStep
  exact hStep

/-- Mizar `RUSUB_4:17`: If `V is_the_direct_sum_of W1, W2`, then `dim V = dim W1 + dim W2`. -/
theorem th17 {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (hds : RUSUB_2.isTheDirectSumOf hV h1 h2) :
    dim hfd = dim (th7 hV hfd h1) +ᶜ dim (th7 hV hfd h2) := by
  have hdsRLS : RLSUB_2.isTheDirectSumOf hV.2 h1.1 h2.1 := by
    refine ⟨?_, ?_⟩
    · rw [← subAdd_toRLSStruct hV h1 h2, hds.1]
    · rw [← subMeet_toRLSStruct hV h1 h2, ← ZeroSubspace_toRLSStruct hV, hds.2]
  exact RLVECT_5.th37 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) h1.1 h2.1 hdsRLS

/-- Mizar `RUSUB_4:18`: `n ≤ dim V ↔ ∃ W subspace of V, dim W = n`. -/
theorem th18 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ≤ᵉ dim hfd ↔ ∃ W, ∃ hW : RUSUB_1.isSubspace W V, dim (th7 hV hfd hW) = n := by
  constructor
  · intro hle
    rcases (RLVECT_5.th38 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hn).mp hle with ⟨W', hW', hdim'⟩
    let W := RUSUB_2.liftSubspace W' hW'.2.1
    have hW : RUSUB_1.isSubspace W V := RUSUB_2.liftSubspace_isSubspace hW'
    have hEq : W.toRLSStruct = W' := RUSUB_2.liftSubspace_toRLSStruct W' hW'.2.1
    refine ⟨W, hW, ?_⟩
    rcases (isFiniteDimensional_iff_rls _).mp (th7 hV hfd hW) with ⟨I, _, hIb⟩
    unfold dim
    rw [RLVECT_5.dim_eq_card_basis _ hIb]
    have hIb' : RLVECT_3.isBasis hW'.1 I := by cases hEq; exact hIb
    rw [← RLVECT_5.dim_eq_card_basis (RLVECT_5.th27 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hW') hIb']
    exact hdim'
  · rintro ⟨W, hW, rfl⟩
    exact th8 hV hfd hW

/-- Mizar `RUSUB_4:def 3`: `n Subspaces_of V` — the set of `n`-dimensional subspaces of `V`
    (represented by their carriers in `RUSUB_2.Subspaces V`). -/
noncomputable def nSubspacesOf {V : BHSP_1.UNITSTR.{u}} {hV : BHSP_1.isRealUnitarySpace V}
    (hfd : isFiniteDimensional hV) (n : TarskiSet.{u}) : TarskiSet.{u} :=
  RLVECT_5.nSubspacesOf ((isFiniteDimensional_iff_rls hV).mp hfd) n

/-- Specification of `RUSUB_4:def 3`. -/
theorem nSubspacesOf_mem {V : BHSP_1.UNITSTR.{u}} {hV : BHSP_1.isRealUnitarySpace V}
    (hfd : isFiniteDimensional hV) {n A : TarskiSet.{u}} :
    A ∈ nSubspacesOf hfd n ↔
      ∃ W, ∃ hW : RUSUB_1.isSubspace W V, W.carrier = A ∧ dim (th7 hV hfd hW) = n := by
  rw [nSubspacesOf, RLVECT_5.nSubspacesOf_mem]
  constructor
  · rintro ⟨W', hW', hcar, hdim'⟩
    let W := RUSUB_2.liftSubspace W' hW'.2.1
    have hW : RUSUB_1.isSubspace W V := RUSUB_2.liftSubspace_isSubspace hW'
    have hEq : W.toRLSStruct = W' := RUSUB_2.liftSubspace_toRLSStruct W' hW'.2.1
    refine ⟨W, hW, hcar, ?_⟩
    rcases (isFiniteDimensional_iff_rls _).mp (th7 hV hfd hW) with ⟨I, _, hIb⟩
    unfold dim
    rw [RLVECT_5.dim_eq_card_basis _ hIb]
    have hIb' : RLVECT_3.isBasis hW'.1 I := by cases hEq; exact hIb
    rw [← RLVECT_5.dim_eq_card_basis (RLVECT_5.th27 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hW') hIb']
    exact hdim'
  · rintro ⟨W, hW, hcar, hdim⟩
    exact ⟨W.toRLSStruct, hW.1, hcar, hdim⟩

/-- Mizar `RUSUB_4:19`: If `n ≤ dim V`, then `n Subspaces_of V` is non-empty. -/
theorem th19 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hle : n ≤ᵉ dim hfd) :
    nSubspacesOf hfd n ≠ (∅ : TarskiSet.{u}) :=
  RLVECT_5.th39 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hn hle

/-- Mizar `RUSUB_4:20`: If `dim V < n`, then `n Subspaces_of V = ∅`. -/
theorem th20 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hlt : dim hfd <ᵉ n) :
    nSubspacesOf hfd n = (∅ : TarskiSet.{u}) :=
  RLVECT_5.th40 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hn hlt

/-- Mizar `RUSUB_4:21`: For a subspace `W` of `V`, `n Subspaces_of W ⊆ n Subspaces_of V`. -/
theorem th21 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hfd : isFiniteDimensional hV) (hW : RUSUB_1.isSubspace W V) (n : TarskiSet.{u}) :
    nSubspacesOf (th7 hV hfd hW) n ⊆ nSubspacesOf hfd n :=
  RLVECT_5.th41 hV.2 ((isFiniteDimensional_iff_rls hV).mp hfd) hW.1 n

/-! ## Affine subsets, `Up(W)`, `Subspace-like`, and subset translation/addition (`Def4`–`Def9`, `RUSUB_4:22`–`36`) -/

/-- Mizar `RUSUB_4:def 4`: `S` is `Affine` in `V` iff `(1 - a) * x + a * y ∈ S`
    for all `x, y ∈ S` and `a ∈ ℝ`. -/
def isAffine (V : RLVECT_1.RLSStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ x y a, x ∈ V.carrier → y ∈ V.carrier → XREAL_0.isReal a →
    x ∈ S → y ∈ S →
    ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) x)
      (RLVECT_1.smul V a y) ∈ S

/-- Mizar `RUSUB_4:22`: Both `[#]V` and `{}V` are `Affine`. -/
theorem th22 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) :
    isAffine V V.carrier ∧ isAffine V (∅ : TarskiSet.{u}) := by
  refine ⟨fun x y a hx hy ha _ _ => ?_, fun _ _ _ _ _ _ hx _ => absurd hx (XBOOLE_0.empty_iff _).mp⟩
  have h1 : RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) x ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne
      (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp (XREAL_0.sub_isReal one_isReal ha), hx⟩)
  have h2 : RLVECT_1.smul V a y ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hy⟩)
  exact FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨h1, h2⟩)

/-- Mizar `RUSUB_4:23`: Every singleton `{v}` is `Affine`. -/
theorem th23 {V : RLVECT_1.RLSStruct.{u}}
    (hsd : RLVECT_1.isScalarDistributive V)
    (hsu : RLVECT_1.isScalarUnital V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    isAffine V (TARSKI.singleton v) := by
  intro x y a _ _ ha hx hy
  rw [(TARSKI.def1 v x).mp hx, (TARSKI.def1 v y).mp hy]
  rw [← hsd _ _ v (XREAL_0.sub_isReal one_isReal ha) ha (mem_elem hv),
      real_sub_add_cancel one_isReal ha, hsu v (mem_elem hv)]
  exact (TARSKI.def1 v v).mpr rfl

/-- Mizar `RUSUB_4:def 5`: `Up(W)` for a subspace `W` of a real linear space `V`. -/
def UpRLS (W : RLVECT_1.RLSStruct.{u}) : TarskiSet.{u} := W.carrier

/-- Mizar `RUSUB_4:def 6`: `Up(W)` for a subspace `W` of a real unitary space `V`. -/
def Up (W : BHSP_1.UNITSTR.{u}) : TarskiSet.{u} := W.carrier

/-- Mizar `RUSUB_4:24`: For a subspace `W` of `V`, `Up(W)` is `Affine` and `0.V ∈ W.carrier`. -/
theorem th24 {V W : RLVECT_1.RLSStruct.{u}}
    (hW : RLSUB_1.isSubspace W V) :
    isAffine V (UpRLS W) ∧ V.ZeroF ∈ W.carrier := by
  refine ⟨fun x y a _ _ ha hx hy => ?_, RLSUB_1.th17 hW⟩
  exact RLSUB_1.th20 hW
    (RLSUB_1.th21 hW (XREAL_0.sub_isReal one_isReal ha) hx)
    (RLSUB_1.th21 hW ha hy)

/-- Mizar `RUSUB_4:25`: If `A` is `Affine` and `0.V ∈ A`, then `a * x ∈ A` for all `x ∈ A` and `a ∈ ℝ`. -/
theorem th25 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hAff : isAffine V A) (h0 : V.ZeroF ∈ A)
    {x a : TarskiSet.{u}} (hxV : x ∈ V.carrier) (ha : XREAL_0.isReal a) (hxA : x ∈ A) :
    RLVECT_1.smul V a x ∈ A := by
  have h0V : V.ZeroF ∈ V.carrier := RLSUB_1.th17 (RLSUB_1.th25 hV)
  have hmem := hAff V.ZeroF x a h0V hxV ha h0 hxA
  have hsm0 : RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) V.ZeroF = V.ZeroF :=
    RLVECT_1.th10 hV (XREAL_0.sub_isReal one_isReal ha) (mem_elem h0V) (Or.inr rfl)
  have haxV : RLVECT_1.smul V a x ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hV.1 (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hxV⟩)
  rw [hsm0, hV.2.1 V.ZeroF _ (mem_elem h0V) (mem_elem haxV)] at hmem
  have hrz : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a x) V.ZeroF = RLVECT_1.smul V a x :=
    hV.2.2.2.1 _ (mem_elem haxV)
  rw [hrz] at hmem
  exact hmem

/-- Mizar `RUSUB_4:def 7`: `S` is `Subspace-like` iff `0.V ∈ S` and `S` is closed under `+` and scalar multiplication. -/
def isSubspaceLike (V : RLVECT_1.RLSStruct.{u}) (S : TarskiSet.{u}) : Prop :=
  V.ZeroF ∈ S ∧
  ∀ x y a, x ∈ V.carrier → y ∈ V.carrier → XREAL_0.isReal a →
    x ∈ S → y ∈ S →
    ALGSTR_0.add V.toAddMagma x y ∈ S ∧ RLVECT_1.smul V a x ∈ S

/-- Mizar `RUSUB_4:26`: A non-empty `Affine` subset `A` with `0.V ∈ A` is `Subspace-like`
    and satisfies `A = (Lin A).carrier`. -/
theorem th26 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hAsub : A ⊆ V.carrier) (hAff : isAffine V A) (h0 : V.ZeroF ∈ A) :
    isSubspaceLike V A ∧ A = (RLVECT_3.Lin hV A).carrier := by
  have hAdd : ∀ x y, x ∈ V.carrier → y ∈ V.carrier → x ∈ A → y ∈ A →
      ALGSTR_0.add V.toAddMagma x y ∈ A := by
    intro x y hxV hyV hxA hyA
    let two : TarskiSet.{u} := (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one
    let half : TarskiSet.{u} := XCMPLX_0.inv two
    have h2r : XREAL_0.isReal two := two_isReal
    have hhr : XREAL_0.isReal half := XREAL_0.inv_isReal h2r
    have h2xA : RLVECT_1.smul V two x ∈ A := th25 hV hAff h0 hxV h2r hxA
    have h2yA : RLVECT_1.smul V two y ∈ A := th25 hV hAff h0 hyV h2r hyA
    have h2xV : RLVECT_1.smul V two x ∈ V.carrier := hAsub _ h2xA
    have h2yV : RLVECT_1.smul V two y ∈ V.carrier := hAsub _ h2yA
    have hcomb := hAff _ _ half h2xV h2yV hhr h2xA h2yA
    rw [real_one_sub_half,
        ← hV.2.2.2.2.2.2.2.1 half two x hhr h2r (mem_elem hxV),
        ← hV.2.2.2.2.2.2.2.1 half two y hhr h2r (mem_elem hyV),
        real_inv_mul_cancel h2r two_ne_zero,
        hV.2.2.2.2.2.2.2.2 x (mem_elem hxV),
        hV.2.2.2.2.2.2.2.2 y (mem_elem hyV)] at hcomb
    exact hcomb
  have hSL : isSubspaceLike V A :=
    ⟨h0, fun x y a hxV hyV ha hxA hyA => ⟨hAdd x y hxV hyV hxA hyA, th25 hV hAff h0 hxV ha hxA⟩⟩
  refine ⟨hSL, ?_⟩
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz; exact RLVECT_3.th15 hV hAsub hz
  · intro hz
    rcases (RLVECT_3.th14 hV).mp hz with ⟨L, hL, rfl⟩
    have hne : A ≠ (∅ : TarskiSet.{u}) := fun hE => (XBOOLE_0.empty_iff V.ZeroF).mp (hE ▸ h0)
    have hlc : RLSUB_1.isLinearlyClosed V A :=
      ⟨fun v u hv hu => hAdd v u (hAsub v hv) (hAsub u hu) hv hu,
       fun a v ha hv => th25 hV hAff h0 (hAsub v hv) ha hv⟩
    exact ((RLVECT_2.th29 hV hAsub).mp ⟨hne, hlc⟩) L hL

/-- Mizar `RUSUB_4:27`: For a subspace `W` of a real linear space `V`, `Up(W)` is `Subspace-like`. -/
theorem th27 {V W : RLVECT_1.RLSStruct.{u}} (hW : RLSUB_1.isSubspace W V) :
    isSubspaceLike V (UpRLS W) :=
  ⟨RLSUB_1.th17 hW, fun _ _ _ _ _ ha hx hy => ⟨RLSUB_1.th20 hW hx hy, RLSUB_1.th21 hW ha hx⟩⟩

/-- Mizar `RUSUB_4:28`: For an `Affine` subset `A` of a real unitary space `V` with `0.V ∈ A`,
    `A = (Lin A).carrier`. -/
theorem th28 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hAsub : A ⊆ V.carrier)
    (hAff : isAffine V.toRLSStruct A) (h0 : V.ZeroF ∈ A) :
    A = (RUSUB_3.Lin hV A).carrier :=
  (th26 hV.2 hAsub hAff h0).2

/-- Mizar `RUSUB_4:29`: For a subspace `W` of a real unitary space `V`, `Up(W)` is `Subspace-like`. -/
theorem th29 {V W : BHSP_1.UNITSTR.{u}} (hW : RUSUB_1.isSubspace W V) :
    isSubspaceLike V.toRLSStruct (Up W) :=
  th27 hW.1

/-- Mizar `RUSUB_4:def 8`: Translate `v + M = {v + u | u ∈ M}` of a subset `M` by `v`. -/
noncomputable def setAddVec (V : ALGSTR_0.AddLoopStr.{u}) (v M : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep V.carrier (fun z => ∃ u, u ∈ V.carrier ∧ u ∈ M ∧ z = ALGSTR_0.add V.toAddMagma v u)

/-- Membership characterization of `v + M` (`RUSUB_4:def 8`). -/
theorem setAddVec_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {v M z : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    z ∈ setAddVec V v M ↔ ∃ u, u ∈ V.carrier ∧ u ∈ M ∧ z = ALGSTR_0.add V.toAddMagma v u := by
  rw [setAddVec, AXIOMS.sep_iff]
  refine ⟨fun ⟨_, h⟩ => h, fun ⟨u, huV, huM, hz⟩ => ⟨?_, u, huV, huM, hz⟩⟩
  rw [hz]
  exact FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hv, huV⟩)

/-- Mizar `RUSUB_4:30`: If `Up(W) = M`, then `v + W = v + M` in a real linear space. -/
theorem th30 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {M v : TarskiSet.{u}}
    (hv : v ∈ V.carrier) (hUp : UpRLS W = M) :
    RLSUB_1.coset V v W = setAddVec V.toAddLoopStr v M := by
  apply TARSKI.extensionality; intro z
  rw [RLSUB_1.th63 hV hW (mem_elem hv), setAddVec_mem hV.1 hv, ← hUp]
  constructor
  · rintro ⟨u, huW, hz⟩; exact ⟨u, hW.2.1 u huW, huW, hz⟩
  · rintro ⟨u, _, huW, hz⟩; exact ⟨u, huW, hz⟩

/-- Mizar `RUSUB_4:31`: If `M` is `Affine`, then `v + M` is `Affine`. -/
theorem th31 {V : RLVECT_1.RLSStruct.{u}}
    (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (hvd : RLVECT_1.isVectorDistributive V)
    (hsd : RLVECT_1.isScalarDistributive V)
    (hsu : RLVECT_1.isScalarUnital V)
    {M v : TarskiSet.{u}} (hv : v ∈ V.carrier) (hAff : isAffine V M) :
    isAffine V (setAddVec V.toAddLoopStr v M) := by
  intro x y a _ _ ha hx hy
  rcases (setAddVec_mem hne hv).mp hx with ⟨u1, hu1V, hu1M, rfl⟩
  rcases (setAddVec_mem hne hv).mp hy with ⟨u2, hu2V, hu2M, rfl⟩
  have h1a : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) := XREAL_0.sub_isReal one_isReal ha
  have hcombM : ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1)
      (RLVECT_1.smul V a u2) ∈ M := hAff u1 u2 a hu1V hu2V ha hu1M hu2M
  have hs1v : RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) v ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp h1a, hv⟩)
  have hs1u : RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1 ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp h1a, hu1V⟩)
  have hs2v : RLVECT_1.smul V a v ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hv⟩)
  have hs2u : RLVECT_1.smul V a u2 ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hu2V⟩)
  have hcombV : ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1)
      (RLVECT_1.smul V a u2) ∈ V.carrier :=
    FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hs1u, hs2u⟩)
  refine (setAddVec_mem hne hv).mpr ⟨_, hcombV, hcombM, ?_⟩
  rw [hvd _ v u1 h1a (mem_elem hv) (mem_elem hu1V),
      hvd _ v u2 ha (mem_elem hv) (mem_elem hu2V)]
  have hvv : ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) v) (RLVECT_1.smul V a v) = v := by
    rw [← hsd _ _ v h1a ha (mem_elem hv), real_sub_add_cancel one_isReal ha, hsu v (mem_elem hv)]
  have hadd12 : ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) v)
        (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1))
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) (RLVECT_1.smul V a u2)) =
    ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) v)
        (RLVECT_1.smul V a v))
      (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1)
        (RLVECT_1.smul V a u2)) := by
    have h2 : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) (RLVECT_1.smul V a u2) ∈ V.carrier :=
      FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hs2v, hs2u⟩)
    have hmid : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1)
        (RLVECT_1.smul V a v) =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v)
        (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1) :=
      hab _ _ (mem_elem hs1u) (mem_elem hs2v)
    rw [hass _ _ _ (mem_elem hs1v) (mem_elem hs1u) (mem_elem h2),
        ← hass _ _ _ (mem_elem hs1u) (mem_elem hs2v) (mem_elem hs2u),
        hmid,
        hass _ _ _ (mem_elem hs2v) (mem_elem hs1u) (mem_elem hs2u),
        ← hass _ _ _ (mem_elem hs1v) (mem_elem hs2v) (mem_elem hcombV)]
  rw [hadd12, hvv]

/-- Mizar `RUSUB_4:32`: If `Up(W) = M`, then `v + W = v + M` in a real unitary space. -/
theorem th32 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {M v : TarskiSet.{u}}
    (hv : v ∈ V.carrier) (hUp : Up W = M) :
    RUSUB_1.coset V v W = setAddVec V.toAddLoopStr v M :=
  th30 hV.2 hW.1 hv hUp

/-- Mizar `RUSUB_4:def 9`: Minkowski sum `M + N = {u + v | u ∈ M, v ∈ N}`. -/
noncomputable def setAdd (V : ALGSTR_0.AddLoopStr.{u}) (M N : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep V.carrier (fun z => ∃ u v, u ∈ V.carrier ∧ v ∈ V.carrier ∧
    u ∈ M ∧ v ∈ N ∧ z = ALGSTR_0.add V.toAddMagma u v)

/-- Membership characterization of `M + N` (`RUSUB_4:def 9`). -/
theorem setAdd_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N z : TarskiSet.{u}} :
    z ∈ setAdd V M N ↔ ∃ u v, u ∈ V.carrier ∧ v ∈ V.carrier ∧
      u ∈ M ∧ v ∈ N ∧ z = ALGSTR_0.add V.toAddMagma u v := by
  rw [setAdd, AXIOMS.sep_iff]
  refine ⟨fun ⟨_, h⟩ => h, fun ⟨u, v, huV, hvV, huM, hvN, hz⟩ => ⟨?_, u, v, huV, hvV, huM, hvN, hz⟩⟩
  rw [hz]
  exact FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨huV, hvV⟩)

/-- Commutativity redefinition of `M + N` for Abelian `V`. -/
theorem setAdd_comm {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (M N : TarskiSet.{u}) :
    setAdd V M N = setAdd V N M := by
  apply TARSKI.extensionality; intro z
  rw [setAdd_mem hne, setAdd_mem hne]
  constructor
  · rintro ⟨u, v, huV, hvV, huM, hvN, rfl⟩
    exact ⟨v, u, hvV, huV, hvN, huM, hab u v (mem_elem huV) (mem_elem hvV)⟩
  · rintro ⟨v, u, hvV, huV, hvN, huM, rfl⟩
    exact ⟨u, v, huV, hvV, huM, hvN, hab v u (mem_elem hvV) (mem_elem huV)⟩

/-- Mizar `RUSUB_4:33`: `{v} + M = v + M`. -/
theorem th33 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {v M : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    setAdd V (TARSKI.singleton v) M = setAddVec V v M := by
  apply TARSKI.extensionality; intro z
  rw [setAdd_mem hne, setAddVec_mem hne hv]
  constructor
  · rintro ⟨u, w, _, hwV, hu, hwM, hz⟩
    rw [(TARSKI.def1 v u).mp hu] at hz
    exact ⟨w, hwV, hwM, hz⟩
  · rintro ⟨w, hwV, hwM, hz⟩
    exact ⟨v, w, hv, hwV, (TARSKI.def1 v v).mpr rfl, hwM, hz⟩

/-- Mizar `RUSUB_4:34`: If `M` is `Affine`, then `{v} + M` is `Affine`. -/
theorem th34 {V : RLVECT_1.RLSStruct.{u}}
    (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (hvd : RLVECT_1.isVectorDistributive V)
    (hsd : RLVECT_1.isScalarDistributive V)
    (hsu : RLVECT_1.isScalarUnital V)
    {M v : TarskiSet.{u}} (hv : v ∈ V.carrier) (hAff : isAffine V M) :
    isAffine V (setAdd V.toAddLoopStr (TARSKI.singleton v) M) := by
  rw [th33 hne hv]
  exact th31 hne hab hass hvd hsd hsu hv hAff

/-- Mizar `RUSUB_4:35`: The intersection `M ∩ N` of two `Affine` subsets is `Affine`. -/
theorem th35 {V : RLVECT_1.RLSStruct.{u}} {M N : TarskiSet.{u}}
    (hM : isAffine V M) (hN : isAffine V N) :
    isAffine V (M ∩ N) := by
  intro x y a hxV hyV ha hx hy
  have hx' := (XBOOLE_0.def4 M N x).mp hx
  have hy' := (XBOOLE_0.def4 M N y).mp hy
  exact (XBOOLE_0.def4 M N _).mpr ⟨hM x y a hxV hyV ha hx'.1 hy'.1, hN x y a hxV hyV ha hx'.2 hy'.2⟩

/-- Mizar `RUSUB_4:36`: The Minkowski sum `M + N` of two `Affine` subsets is `Affine`. -/
theorem th36 {V : RLVECT_1.RLSStruct.{u}}
    (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (hvd : RLVECT_1.isVectorDistributive V)
    {M N : TarskiSet.{u}} (hM : isAffine V M) (hN : isAffine V N) :
    isAffine V (setAdd V.toAddLoopStr M N) := by
  intro x y a _ _ ha hx hy
  rcases (setAdd_mem hne).mp hx with ⟨u1, v1, hu1V, hv1V, hu1M, hv1N, rfl⟩
  rcases (setAdd_mem hne).mp hy with ⟨u2, v2, hu2V, hv2V, hu2M, hv2N, rfl⟩
  have h1a : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) := XREAL_0.sub_isReal one_isReal ha
  have huM : ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1)
      (RLVECT_1.smul V a u2) ∈ M := hM u1 u2 a hu1V hu2V ha hu1M hu2M
  have hvN : ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) v1)
      (RLVECT_1.smul V a v2) ∈ N := hN v1 v2 a hv1V hv2V ha hv1N hv2N
  have hs1u : RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1 ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp h1a, hu1V⟩)
  have hs1v : RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) v1 ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp h1a, hv1V⟩)
  have hs2u : RLVECT_1.smul V a u2 ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hu2V⟩)
  have hs2v : RLVECT_1.smul V a v2 ∈ V.carrier :=
    FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hv2V⟩)
  have huV : ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) u1) (RLVECT_1.smul V a u2) ∈ V.carrier :=
    FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hs1u, hs2u⟩)
  have hvV : ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V ((FUNCT_3.one : TarskiSet.{u}) -ᶜ a) v1) (RLVECT_1.smul V a v2) ∈ V.carrier :=
    FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hs1v, hs2v⟩)
  have h2 : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a u2) (RLVECT_1.smul V a v2) ∈ V.carrier :=
    FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hs2u, hs2v⟩)
  refine (setAdd_mem hne).mpr ⟨_, _, huV, hvV, huM, hvN, ?_⟩
  rw [hvd _ u1 v1 h1a (mem_elem hu1V) (mem_elem hv1V),
      hvd _ u2 v2 ha (mem_elem hu2V) (mem_elem hv2V),
      hass _ _ _ (mem_elem hs1u) (mem_elem hs1v) (mem_elem h2),
      ← hass _ _ _ (mem_elem hs1v) (mem_elem hs2u) (mem_elem hs2v),
      hab _ _ (mem_elem hs1v) (mem_elem hs2u),
      hass _ _ _ (mem_elem hs2u) (mem_elem hs1v) (mem_elem hs2v),
      ← hass _ _ _ (mem_elem hs1u) (mem_elem hs2u) (mem_elem hvV)]

end RUSUB_4

