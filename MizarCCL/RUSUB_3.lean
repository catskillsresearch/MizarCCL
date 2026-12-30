module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.ARYTM_0
public import MizarCCL.XREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.XXREAL_0
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.RLSUB_2
public import MizarCCL.RLVECT_2
public import MizarCCL.RLVECT_3
public import MizarCCL.RLVECT_4
public import MizarCCL.BHSP_1
public import MizarCCL.RUSUB_1
public import MizarCCL.RUSUB_2

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# Mizar RUSUB_3 — Basis of Real Unitary Space

1–1 translation of Mizar article `RUSUB_3` (`vendor/mml/rusub_3.miz`,
"Basis of Real Unitary Space" by Wojciech A. Trybulec).
Covers `Lin(A)` (`Def1`), `Basis of V` (`Def2`), and all 45 theorems (`th1`–`th45`).
-/

@[expose] public section

namespace RUSUB_3

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:50 " ≤ᵉ " => XXREAL_0.le
local infixl:50 " <ᵉ " => XXREAL_0.lt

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
      fun h => h.elim (fun h0 => absurd h0 (XBOOLE_0.empty_iff _).mp)
        (fun h0 => (TARSKI.def1 _ _).mpr h0)⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNat

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem REAL_ne_empty : (NUMBERS.REAL : TarskiSet.{u}) ≠ ∅ :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ zero_mem_REAL)

private theorem mem_elem {V : STRUCT_0.OneSorted.{u}} {v : TarskiSet.{u}}
    (hv : v ∈ V.carrier) : STRUCT_0.isElement v V :=
  SUBSET_1.isElement_of hv

private theorem eq_of_toRLSStruct_eq {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (heq : W1.toRLSStruct = W2.toRLSStruct) : W1 = W2 :=
  RUSUB_1.th24 h1 h2 (congrArg (fun S => S.carrier) heq)

private theorem isSubspace_of_toRLSStruct {V W1 W2 : BHSP_1.UNITSTR.{u}}
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (h12 : RLSUB_1.isSubspace W1.toRLSStruct W2.toRLSStruct) :
    RUSUB_1.isSubspace W1 W2 :=
  RUSUB_1.th22 h1 h2 h12.2.1

/-- For any subspace `W` of `V` and any `FinSequence G` of `W`, `Sum_V(G) = Sum_W(G)`
    and `Sum_V(G) ∈ W.carrier`. -/
private theorem Sum_subspace_eq {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hW : RUSUB_1.isSubspace W V)
    {G : TarskiSet.{u}} (hG : FINSEQ_1.isFinSequenceOf W.carrier G) :
    RLVECT_1.Sum V.toAddLoopStr G = RLVECT_1.Sum W.toAddLoopStr G ∧
    RLVECT_1.Sum V.toAddLoopStr G ∈ W.carrier := by
  have hWne : W.carrier ≠ ∅ := hW.1.1.1
  have hGV : FINSEQ_1.isFinSequenceOf V.carrier G :=
    ⟨hG.1, fun x hx => hW.1.2.1 x (hG.2 x hx)⟩
  rcases RLVECT_1.def12_exists hWne hG with ⟨f, hf, hSumW, hf0, hfs⟩
  have hSumV : RLVECT_1.Sum V.toAddLoopStr G = FUNCT_1.apply f (FINSEQ_1.len G) := by
    apply RLVECT_1.def12_eq hV.2.1 hGV
    · exact hf0.trans hW.1.2.2.1
    · intro j hj hlt
      have hjom : j ∈ ORDINAL1.omega := (ORDINAL1.def12 _).mp hj
      have hfjW : FUNCT_1.apply f j ∈ W.carrier := FUNCT_2.th5 hf hWne hjom
      have hidx : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom G := by
        rw [← FINSEQ_1.def3 hG.1]
        have hj1 := NAT_1.add_isNatural hj one_isNat
        have hleLen : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len G := by
          refine Classical.byContradiction fun hnot => ?_
          have hgt : FINSEQ_1.len G <ᵉ j +ᶜ FUNCT_3.one := by
            rcases XXREAL_0.le_connected
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hj1))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG.1))) with h1 | h2
            · exact absurd h1 hnot
            · exact ⟨h2, fun heq => hnot (by rw [← heq]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG.1))))⟩
          have hle : FINSEQ_1.len G ≤ᵉ j := (NAT_1.th13 (FINSEQ_1.len_isNatural hG.1) hj).mp hgt
          exact hlt.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hj))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hG.1))) hlt.1 hle)
        refine (FINSEQ_1.th1 hj1).mpr ⟨?_, hleLen⟩
        rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hj))
            (XREAL_0.real_isComplex one_isReal)]
        exact NAT_1.th11 one_isNat hj
      have hGjW : FUNCT_1.apply G (j +ᶜ FUNCT_3.one) ∈ W.carrier :=
        hG.2 _ ((RELAT_1.rng_iff G _).mpr ⟨_, (FUNCT_1.th1 hG.1.1.2).mpr ⟨hidx, rfl⟩⟩)
      rw [hfs j hj hlt, RLSUB_1.th13 hW.1 (mem_elem hfjW) (mem_elem hGjW)]
  have hmem : FUNCT_1.apply f (FINSEQ_1.len G) ∈ W.carrier :=
    FUNCT_2.th5 hf hWne ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hG.1))
  exact ⟨hSumV.trans hSumW.symm, hSumV ▸ hmem⟩

-- ============================================================================
-- Section 1: Linear Span `Lin(A)` (Def1 & Th1 - Th12)
-- ============================================================================

/-- Mizar `RUSUB_3:def 1`: Linear span `Lin(A)` of a subset `A` of a RealUnitarySpace `V`. -/
noncomputable def Lin {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (A : TarskiSet.{u}) : BHSP_1.UNITSTR.{u} :=
  RUSUB_2.liftSubspace (V := V) (RLVECT_3.Lin hV.2 A) (RLVECT_3.Lin_isSubspace hV.2 A).2.1

theorem Lin_isSubspace {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (A : TarskiSet.{u}) :
    RUSUB_1.isSubspace (Lin hV A) V :=
  RUSUB_2.liftSubspace_isSubspace (RLVECT_3.Lin_isSubspace hV.2 A)

/-- Mizar `RUSUB_3:1`: `x ∈ Lin(A) ↔ ∃ L, isLinearCombinationOf V A L ∧ x = Sum(L)`. -/
theorem th1 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A x : TarskiSet.{u}} :
    x ∈ (Lin hV A).carrier ↔
      ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr A L ∧ x = RLVECT_2.SumLC V.toRLSStruct L :=
  RLVECT_3.th14 hV.2

/-- Mizar `RUSUB_3:2`: `x ∈ A → x ∈ Lin(A)` (for `A ⊆ V.carrier`). -/
theorem th2 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A x : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hx : x ∈ A) :
    x ∈ (Lin hV A).carrier :=
  RLVECT_3.th15 hV.2 hA hx

/-- Mizar `RUSUB_3:3`: `Lin(∅) = (0).V`. -/
theorem th3 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    Lin hV (∅ : TarskiSet.{u}) = RUSUB_1.ZeroSubspace hV :=
  eq_of_toRLSStruct_eq (Lin_isSubspace hV ∅) (RUSUB_1.ZeroSubspace_isSubspace hV).1
    (RLVECT_3.th16 hV.2)

/-- Mizar `RUSUB_3:4`: `Lin(A) = (0).V → A = ∅ ∨ A = {0.V}`. -/
theorem th4 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (heq : Lin hV A = RUSUB_1.ZeroSubspace hV) :
    A = ∅ ∨ A = TARSKI.singleton (STRUCT_0.zero V.toZeroStr) :=
  RLVECT_3.th17 hV.2 hA (congrArg BHSP_1.UNITSTR.toRLSStruct heq)

/-- Mizar `RUSUB_3:5`: `A = the carrier of W → Lin(A) = W`. -/
theorem th5 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hA : A = W.carrier) :
    Lin hV A = W :=
  eq_of_toRLSStruct_eq (Lin_isSubspace hV A) hW (RLVECT_3.th18 hV.2 hW.1 hA)

/-- Mizar `RUSUB_3:6`: `A = the carrier of V → Lin(A) = V`. -/
theorem th6 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hA : A = V.carrier) :
    Lin hV A = V :=
  th5 hV (RUSUB_1.th19 hV) hA

/-- Mizar `RUSUB_3:7`: `A ⊆ B → Lin(A) is Subspace of Lin(B)`. -/
theorem th7 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    RUSUB_1.isSubspace (Lin hV A) (Lin hV B) :=
  isSubspace_of_toRLSStruct (Lin_isSubspace hV A) (Lin_isSubspace hV B) (RLVECT_3.th20 hV.2 hAB)

/-- Mizar `RUSUB_3:8`: `Lin(A) = V ∧ A ⊆ B → Lin(B) = V`. -/
theorem th8 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A B : TarskiSet.{u}} (heq : Lin hV A = V) (hAB : A ⊆ B) :
    Lin hV B = V :=
  eq_of_toRLSStruct_eq (Lin_isSubspace hV B) (RUSUB_1.th19 hV)
    (RLVECT_3.th21 hV.2 (congrArg BHSP_1.UNITSTR.toRLSStruct heq) hAB)

/-- Mizar `RUSUB_3:9`: `Lin(A ∪ B) = Lin(A) + Lin(B)`. -/
theorem th9 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A B : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hB : B ⊆ V.carrier) :
    Lin hV (A ∪ B) = RUSUB_2.subAdd hV (Lin_isSubspace hV A) (Lin_isSubspace hV B) :=
  eq_of_toRLSStruct_eq (Lin_isSubspace hV (A ∪ B))
    (RUSUB_2.subAdd_isSubspace hV (Lin_isSubspace hV A) (Lin_isSubspace hV B))
    (RLVECT_3.th22 hV.2 hA hB)

/-- Mizar `RUSUB_3:10`: `Lin(A ∩ B) is Subspace of Lin(A) /\ Lin(B)`. -/
theorem th10 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (A B : TarskiSet.{u}) :
    RUSUB_1.isSubspace (Lin hV (A ∩ B))
      (RUSUB_2.subMeet hV (Lin_isSubspace hV A) (Lin_isSubspace hV B)) :=
  isSubspace_of_toRLSStruct (Lin_isSubspace hV (A ∩ B))
    (RUSUB_2.subMeet_isSubspace hV (Lin_isSubspace hV A) (Lin_isSubspace hV B))
    (RLVECT_3.th23 hV.2 A B)

/-- Mizar `RUSUB_3:11`: Every linearly independent subset `A ⊆ V` extends to a basis `B` of `V`. -/
theorem th11 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V.toRLSStruct A) :
    ∃ B, B ⊆ V.carrier ∧ A ⊆ B ∧ RLVECT_3.isLinearlyIndependent V.toRLSStruct B ∧
      Lin hV B = V := by
  rcases RLVECT_3.th24 hV.2 hA hind with ⟨B, hBV, hAB, hBind, hBLin⟩
  exact ⟨B, hBV, hAB, hBind,
    eq_of_toRLSStruct_eq (Lin_isSubspace hV B) (RUSUB_1.th19 hV) hBLin⟩

/-- Mizar `RUSUB_3:12`: Every spanning set `A ⊆ V` (`Lin(A) = V`) contains a basis `B` of `V`. -/
theorem th12 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hspan : Lin hV A = V) :
    ∃ B, B ⊆ A ∧ RLVECT_3.isLinearlyIndependent V.toRLSStruct B ∧ Lin hV B = V := by
  rcases RLVECT_3.th25 hV.2 hA (congrArg BHSP_1.UNITSTR.toRLSStruct hspan) with ⟨B, _, hBA, hBind, hBLin⟩
  exact ⟨B, hBA, hBind,
    eq_of_toRLSStruct_eq (Lin_isSubspace hV B) (RUSUB_1.th19 hV) hBLin⟩

-- ============================================================================
-- Section 2: Basis of a Real Unitary Space (Def2 & Th13 - Th28)
-- ============================================================================

/-- Mizar `RUSUB_3:def 2`: `I` is a `Basis of V` iff `I ⊆ V.carrier`, `I` is linearly independent,
    and `Lin(I) = V`. -/
def isBasis {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) (I : TarskiSet.{u}) : Prop :=
  I ⊆ V.carrier ∧ RLVECT_3.isLinearlyIndependent V.toRLSStruct I ∧ Lin hV I = V

theorem isBasis_iff_rls {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {I : TarskiSet.{u}} :
    isBasis hV I ↔ RLVECT_3.isBasis hV.2 I := by
  constructor
  · rintro ⟨hsub, hind, hlin⟩
    exact ⟨hsub, hind, congrArg BHSP_1.UNITSTR.toRLSStruct hlin⟩
  · rintro ⟨hsub, hind, hlin⟩
    exact ⟨hsub, hind, eq_of_toRLSStruct_eq (Lin_isSubspace hV I) (RUSUB_1.th19 hV) hlin⟩

/-- Mizar `RUSUB_3:13`: Every linearly independent subset `A ⊆ V` is contained in a basis `I` of `V`. -/
theorem th13 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V.toRLSStruct A) :
    ∃ I, isBasis hV I ∧ A ⊆ I := by
  rcases th11 hV hA hind with ⟨B, hBV, hAB, hBind, hBLin⟩
  exact ⟨B, ⟨hBV, hBind, hBLin⟩, hAB⟩

/-- Mizar `RUSUB_3:14`: Every spanning set `A ⊆ V` contains a basis `I` of `V`. -/
theorem th14 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hspan : Lin hV A = V) :
    ∃ I, isBasis hV I ∧ I ⊆ A := by
  rcases th12 hV hA hspan with ⟨B, hBA, hBind, hBLin⟩
  exact ⟨B, ⟨fun x hx => hA x (hBA x hx), hBind, hBLin⟩, hBA⟩

/-- Mizar `RUSUB_3:15`: Every linearly independent subset `A ⊆ V` extends to a basis `I` of `V`. -/
theorem th15 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V.toRLSStruct A) :
    ∃ I, isBasis hV I ∧ A ⊆ I :=
  th13 hV hA hind

/-- Mizar `RUSUB_3:16`: If `rng F ⊆ Lin(A)`, then `Sum(L (#) F) = Sum(K)` for some linear combination `K` of `A`. -/
theorem th16 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {L A F : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hrng : RELAT_1.rng F ⊆ (Lin hV A).carrier) :
    ∃ K, RLVECT_2.isLinearCombinationOf V.toZeroStr A K ∧
      RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V.toRLSStruct L F) =
        RLVECT_2.SumLC V.toRLSStruct K := by
  have hLinSub := Lin_isSubspace hV A
  have hLF_seq : FINSEQ_1.isFinSequenceOf (Lin hV A).carrier (RLVECT_2.lcApply V.toRLSStruct L F) := by
    have hLF_V := (RLVECT_2.lcApply_isFinSequenceOf hV.2.1 hL.1 hF).1
    refine ⟨hLF_V.1, fun y hy => ?_⟩
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨i, hi⟩
    have ⟨hi_dom, heq⟩ := (FUNCT_1.th1 hLF_V.1.1.2).mp hi
    rw [(RLVECT_2.lcApply_spec V.toRLSStruct L F).2.1] at hi_dom
    rw [heq, (RLVECT_2.lcApply_spec V.toRLSStruct L F).2.2 i hi_dom]
    have hFi_rng : FUNCT_1.apply F i ∈ RELAT_1.rng F :=
      (RELAT_1.rng_iff F _).mpr ⟨i, (FUNCT_1.th1 hF.1.1.2).mpr ⟨hi_dom, rfl⟩⟩
    have hFi_Lin : FUNCT_1.apply F i ∈ (Lin hV A).carrier := hrng _ hFi_rng
    have hFi_V : FUNCT_1.apply F i ∈ V.carrier := hLinSub.1.2.1 _ hFi_Lin
    have hLFiR : XREAL_0.isReal (FUNCT_1.apply L (FUNCT_1.apply F i)) :=
      (XREAL_0.def1 _).mpr (FUNCT_2.th5 hL.1 REAL_ne_empty hFi_V)
    exact RLSUB_1.th21 hLinSub.1 hLFiR hFi_Lin
  have hSumIn : RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V.toRLSStruct L F) ∈ (Lin hV A).carrier :=
    (Sum_subspace_eq hV hLinSub hLF_seq).2
  exact (th1 hV).mp hSumIn

/-- Mizar `RUSUB_3:17`: If `Carrier(L) ⊆ Lin(A)`, then `Sum(L) = Sum(K)` for some linear combination `K` of `A`. -/
theorem th17 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {L A : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hC : RLVECT_2.Carrier V.toOneSorted L ⊆ (Lin hV A).carrier) :
    ∃ K, RLVECT_2.isLinearCombinationOf V.toZeroStr A K ∧
      RLVECT_2.SumLC V.toRLSStruct L = RLVECT_2.SumLC V.toRLSStruct K := by
  rcases (RLVECT_2.SumLC_def8 hV.2 hL).1 with ⟨F, hF, _, hFrng, hSum⟩
  rw [hSum]
  exact th16 hV hL hF (hFrng.symm ▸ hC)

/-- Mizar `RUSUB_3:18`: If `W` is a subspace of `V`, `Carrier(L) ⊆ W`, and `K = L | W.carrier`,
    then `Carrier(L) = Carrier(K)` and `Sum_V(L) = Sum_W(K)`. -/
theorem th18 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {L K : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hC : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier)
    (hK : RLVECT_2.isLinearCombination W.toZeroStr K)
    (hKeq : K = RELAT_1.restrict L W.carrier) :
    RLVECT_2.Carrier V.toOneSorted L = RLVECT_2.Carrier W.toOneSorted K ∧
    RLVECT_2.SumLC V.toRLSStruct L = RLVECT_2.SumLC W.toRLSStruct K := by
  have hKapp : ∀ x, x ∈ W.carrier → FUNCT_1.apply K x = FUNCT_1.apply L x := fun x hx => by
    rw [hKeq]
    exact FUNCT_1.th49 hL.1.1.1.2 hx
  have hCeq : RLVECT_2.Carrier V.toOneSorted L = RLVECT_2.Carrier W.toOneSorted K := by
    apply TARSKI.extensionality; intro x
    rw [RLVECT_2.mem_Carrier_iff, RLVECT_2.mem_Carrier_iff]
    constructor
    · rintro ⟨hxV, hne⟩
      have hxW : x ∈ W.carrier := hC x ((RLVECT_2.mem_Carrier_iff).mpr ⟨hxV, hne⟩)
      exact ⟨hxW, (hKapp x hxW).symm ▸ hne⟩
    · rintro ⟨hxW, hne⟩
      exact ⟨hW.1.2.1 x hxW, (hKapp x hxW) ▸ hne⟩
  refine ⟨hCeq, ?_⟩
  have hWrls : RLVECT_1.isRealLinearSpace W.toRLSStruct := hW.1.1
  rcases (RLVECT_2.SumLC_def8 hWrls hK).1 with ⟨F, hFW, hF11, hFrng, hSumW⟩
  have hFV : FINSEQ_1.isFinSequenceOf V.carrier F :=
    ⟨hFW.1, fun x hx => hW.1.2.1 x (hFW.2 x hx)⟩
  have hSumV : RLVECT_2.SumLC V.toRLSStruct L =
      RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V.toRLSStruct L F) :=
    (RLVECT_2.SumLC_def8 hV.2 hL).2 F hFV hF11 (hFrng.trans hCeq.symm)
  have hLF_eq : RLVECT_2.lcApply V.toRLSStruct L F = RLVECT_2.lcApply W.toRLSStruct K F := by
    have hS1 := RLVECT_2.lcApply_spec V.toRLSStruct L F
    have hS2 := RLVECT_2.lcApply_spec W.toRLSStruct K F
    apply FUNCT_1.th2 hS1.1 hS2.1 (hS1.2.1.trans hS2.2.1.symm)
    intro i hi
    rw [hS1.2.1] at hi
    rw [hS1.2.2 i hi, hS2.2.2 i hi]
    have hFiW : FUNCT_1.apply F i ∈ W.carrier :=
      hFW.2 _ ((RELAT_1.rng_iff F _).mpr ⟨i, (FUNCT_1.th1 hFW.1.1.2).mpr ⟨hi, rfl⟩⟩)
    have hKFiR : XREAL_0.isReal (FUNCT_1.apply K (FUNCT_1.apply F i)) :=
      (XREAL_0.def1 _).mpr (FUNCT_2.th5 hK.1 REAL_ne_empty hFiW)
    rw [← hKapp _ hFiW, ← RLSUB_1.th14 hW.1 hKFiR (mem_elem hFiW)]
  have hKF_seq : FINSEQ_1.isFinSequenceOf W.carrier (RLVECT_2.lcApply W.toRLSStruct K F) :=
    (RLVECT_2.lcApply_isFinSequenceOf hWrls.1 hK.1 hFW).1
  rw [hSumV, hSumW, hLF_eq]
  exact (Sum_subspace_eq hV hW hKF_seq).1

/-- Mizar `RUSUB_3:19`: Every linear combination `K` of a subspace `W` extends to a linear
    combination `L` of `V` with `Carrier(K) = Carrier(L)` and `Sum_W(K) = Sum_V(L)`. -/
theorem th19 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {K : TarskiSet.{u}}
    (hK : RLVECT_2.isLinearCombination W.toZeroStr K) :
    ∃ L, RLVECT_2.isLinearCombination V.toZeroStr L ∧
      RLVECT_2.Carrier W.toOneSorted K = RLVECT_2.Carrier V.toOneSorted L ∧
      RLVECT_2.SumLC W.toRLSStruct K = RLVECT_2.SumLC V.toRLSStruct L := by
  classical
  let G : TarskiSet.{u} → TarskiSet.{u} := fun x => if x ∈ W.carrier then FUNCT_1.apply K x else ∅
  have hG : ∀ x, x ∈ V.carrier → G x ∈ NUMBERS.REAL := by
    intro x _; dsimp only [G]
    by_cases hxW : x ∈ W.carrier
    · rw [ite_eq_left hxW]; exact FUNCT_2.th5 hK.1 REAL_ne_empty hxW
    · rw [ite_eq_right hxW]; exact zero_mem_REAL
  rcases FUNCT_2.sch_Lambda1 V.carrier NUMBERS.REAL G hG with ⟨L, hLfn, happ⟩
  have hKeq : K = RELAT_1.restrict L W.carrier := by
    have hfnR := FUNCT_1.restrict_isFunction hLfn.1.1 (X := W.carrier)
    have hdomR : RELAT_1.dom (RELAT_1.restrict L W.carrier) = W.carrier :=
      RELAT_1.th62 (by rw [hLfn.2.1 REAL_ne_empty]; exact hW.1.2.1)
    apply FUNCT_1.th2 hK.1.1.1 hfnR ((hK.1.2.1 REAL_ne_empty).trans hdomR.symm)
    intro x hx
    rw [hK.1.2.1 REAL_ne_empty] at hx
    rw [FUNCT_1.th49 hLfn.1.1.2 (hdomR.symm ▸ hx), happ x (hW.1.2.1 x hx)]
    dsimp only [G]; rw [ite_eq_left hx]
  have hCsubW : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier := by
    intro x hx
    rcases (RLVECT_2.mem_Carrier_iff).mp hx with ⟨hxV, hne⟩
    rw [happ x hxV] at hne; dsimp only [G] at hne
    exact Classical.byContradiction fun hnot => by rw [ite_eq_right hnot] at hne; exact hne rfl
  rcases hK.2 with ⟨T, hT, hTzero⟩
  have hTV : T ∈ FINSUB_1.Fin V.carrier :=
    (FINSUB_1.def5 V.carrier T).mpr
      ⟨fun x hx => hW.1.2.1 x (((FINSUB_1.def5 W.carrier T).mp hT).1 x hx),
       ((FINSUB_1.def5 W.carrier T).mp hT).2⟩
  have hL : RLVECT_2.isLinearCombination V.toZeroStr L := by
    refine ⟨hLfn, T, hTV, fun x hxV hxT => ?_⟩
    rw [happ x hxV]; dsimp only [G]
    by_cases hxW : x ∈ W.carrier
    · rw [ite_eq_left hxW]; exact hTzero x hxW hxT
    · rw [ite_eq_right hxW]
  have ⟨hCeq, hSumEq⟩ := th18 hV hW hL hCsubW hK hKeq
  exact ⟨L, hL, hCeq.symm, hSumEq.symm⟩

/-- Mizar `RUSUB_3:20`: Every linear combination `L` of `V` with `Carrier(L) ⊆ W` restricts to a
    linear combination `K` of `W` with `Carrier(K) = Carrier(L)` and `Sum_W(K) = Sum_V(L)`. -/
theorem th20 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {L : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hC : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier) :
    ∃ K, RLVECT_2.isLinearCombination W.toZeroStr K ∧
      RLVECT_2.Carrier W.toOneSorted K = RLVECT_2.Carrier V.toOneSorted L ∧
      RLVECT_2.SumLC W.toRLSStruct K = RLVECT_2.SumLC V.toRLSStruct L := by
  let K := RELAT_1.restrict L W.carrier
  have hKfn : FUNCT_2.isFunctionOf K W.carrier NUMBERS.REAL := by
    have hfn := FUNCT_1.restrict_isFunction hL.1.1.1 (X := W.carrier)
    have hdom : RELAT_1.dom K = W.carrier :=
      RELAT_1.th62 (by rw [hL.1.2.1 REAL_ne_empty]; exact hW.1.2.1)
    refine FUNCT_2.functionOf_of hfn hdom (fun y hy => ?_)
    rcases (RELAT_1.rng_iff K y).mp hy with ⟨x, hxy⟩
    exact ((ZFMISC_1.th87).mp (hL.1.1.2 _ (RELAT_1.th59 _ hxy))).2
  have hCW : RLVECT_2.Carrier V.toOneSorted L ∈ FINSUB_1.Fin W.carrier :=
    (FINSUB_1.def5 W.carrier _).mpr
      ⟨hC, ((FINSUB_1.def5 V.carrier _).mp (RLVECT_2.Carrier_mem_Fin hL)).2⟩
  have hK : RLVECT_2.isLinearCombination W.toZeroStr K := by
    refine ⟨hKfn, RLVECT_2.Carrier V.toOneSorted L, hCW, fun x hxW hxnot => ?_⟩
    change FUNCT_1.apply (RELAT_1.restrict L W.carrier) x = ∅
    rw [FUNCT_1.th49 hL.1.1.1.2 hxW]
    exact (RLVECT_2.th19 (hW.1.2.1 x hxW)).mpr hxnot
  have ⟨hCeq, hSumEq⟩ := th18 hV hW hL hC hK rfl
  exact ⟨K, hK, hCeq.symm, hSumEq.symm⟩

/-- Mizar `RUSUB_3:21`: For any basis `I` of `V` and `v ∈ V`, `v ∈ Lin(I)`. -/
theorem th21 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {I v : TarskiSet.{u}} (hI : isBasis hV I) (hv : v ∈ V.carrier) :
    v ∈ (Lin hV I).carrier := by
  rw [hI.2.2]; exact hv

/-- Mizar `RUSUB_3:22`: A linearly independent subset of a subspace `W` is linearly independent in `V`. -/
theorem th22 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hAW : A ⊆ W.carrier)
    (hind : RLVECT_3.isLinearlyIndependent W.toRLSStruct A) :
    RLVECT_3.isLinearlyIndependent V.toRLSStruct A := by
  intro L hL hsum
  have hCW : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier :=
    fun x hx => hAW x (hL.2 x hx)
  rcases th20 hV hW hL.1 hCW with ⟨K, hK, hCeq, hSumEq⟩
  have hKA : RLVECT_2.isLinearCombinationOf W.toZeroStr A K := ⟨hK, hCeq ▸ hL.2⟩
  have hKsum : RLVECT_2.SumLC W.toRLSStruct K = STRUCT_0.zero W.toZeroStr := by
    rw [hSumEq, hsum]; exact hW.1.2.2.1.symm
  rw [← hCeq]; exact hind K hKA hKsum

/-- Mizar `RUSUB_3:23`: A linearly independent subset of `V` contained in `W` is linearly independent in `W`. -/
theorem th23 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {A : TarskiSet.{u}} (_hAW : A ⊆ W.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V.toRLSStruct A) :
    RLVECT_3.isLinearlyIndependent W.toRLSStruct A := by
  intro K hK hsum
  rcases th19 hV hW hK.1 with ⟨L, hL, hCeq, hSumEq⟩
  have hLA : RLVECT_2.isLinearCombinationOf V.toZeroStr A L := ⟨hL, hCeq ▸ hK.2⟩
  have hLsum : RLVECT_2.SumLC V.toRLSStruct L = STRUCT_0.zero V.toZeroStr := by
    rw [← hSumEq, hsum]; exact hW.1.2.2.1
  rw [hCeq]; exact hind L hLA hLsum

/-- Mizar `RUSUB_3:24`: Every basis `A` of a subspace `W` of `V` extends to a basis `B` of `V`. -/
theorem th24 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {A : TarskiSet.{u}}
    (hA : isBasis (RUSUB_1.isSubspace_isRealUnitarySpace hV hW) A) :
    ∃ B, isBasis hV B ∧ A ⊆ B :=
  th15 hV (fun x hx => hW.1.2.1 x (hA.1 x hx)) (th22 hV hW hA.1 hA.2.1)

/-- Mizar `RUSUB_3:25`: If `A` is linearly independent and `v ∈ A`, then `v ∉ Lin(A \ {v})`. -/
theorem th25 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {A v B : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V.toRLSStruct A)
    (hvA : v ∈ A) (hB : B = A \ TARSKI.singleton v) :
    v ∉ (Lin hV B).carrier := by
  intro hvLin
  have hvV : v ∈ V.carrier := hA v hvA
  rcases (th1 hV).mp hvLin with ⟨L, hL, hvSum⟩
  rcases RLVECT_4.th37 hV.2 hvV one_isReal with ⟨L1, hL1, hL1v⟩
  have hDiff_lc : RLVECT_2.isLinearCombination V.toZeroStr (RLVECT_2.lcSub V.toOneSorted L1 L) :=
    RLVECT_2.lcSub_isLinearCombination hL1.1 hL.1
  have hDiff_sub : RLVECT_2.Carrier V.toOneSorted (RLVECT_2.lcSub V.toOneSorted L1 L) ⊆ A := by
    intro x hx
    have hxU := RLVECT_2.th55 hL1.1 hL.1 x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hxU with hx1 | hx2
    · rw [(TARSKI.def1 v x).mp (hL1.2 x hx1)]; exact hvA
    · have hxB : x ∈ A \ TARSKI.singleton v := hB ▸ hL.2 x hx2
      exact ((XBOOLE_0.def5 _ _ x).mp hxB).1
  have hSum0 : RLVECT_2.SumLC V.toRLSStruct (RLVECT_2.lcSub V.toOneSorted L1 L) =
      STRUCT_0.zero V.toZeroStr := by
    rw [RLVECT_3.th4 hV.2 hL1.1 hL.1, RLVECT_2.th32 hV.2 hvV hL1, hL1v,
        hV.2.2.2.2.2.2.2.2.2 v (mem_elem hvV), ← hvSum]
    exact RLVECT_1.th15 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 (mem_elem hvV)
  have hC0 := hind _ ⟨hDiff_lc, hDiff_sub⟩ hSum0
  have hLv0 : FUNCT_1.apply L v = ∅ := (RLVECT_2.th19 hvV).mpr fun hvC => by
    have hvB : v ∈ A \ TARSKI.singleton v := hB ▸ hL.2 v hvC
    exact ((XBOOLE_0.def5 _ _ v).mp hvB).2 ((TARSKI.def1 v v).mpr rfl)
  have hDiff_v : FUNCT_1.apply (RLVECT_2.lcSub V.toOneSorted L1 L) v = FUNCT_3.one := by
    rw [RLVECT_2.th54 hL1.1 hL.1 hvV, hL1v, hLv0]
    change FUNCT_3.one +ᶜ (XCMPLX_0.neg ∅) = FUNCT_3.one
    rw [XCMPLX_0.neg_real zero_mem_REAL, ARYTM_0.opp_zero,
        XCMPLX_0.add_real ((XREAL_0.def1 _).mp one_isReal) zero_mem_REAL]
    exact ARYTM_0.th11 ((XREAL_0.def1 _).mp one_isReal) zero_mem_REAL rfl
  have hvInC : v ∈ RLVECT_2.Carrier V.toOneSorted (RLVECT_2.lcSub V.toOneSorted L1 L) :=
    (RLVECT_2.mem_Carrier_iff).mpr ⟨hvV, hDiff_v ▸ one_ne_zero⟩
  rw [hC0] at hvInC
  exact (XBOOLE_0.empty_iff v).mp hvInC

/-- Mizar `RUSUB_3:26`: Adding any nonempty disjoint subset `A` to a basis `I` yields a linearly dependent set. -/
theorem th26 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {I A B : TarskiSet.{u}} (hI : isBasis hV I) (hAsub : A ⊆ V.carrier)
    (hAne : A ≠ ∅) (hmiss : XBOOLE_0.misses A I) (hB : B = I ∪ A) :
    ¬ RLVECT_3.isLinearlyIndependent V.toRLSStruct B := by
  intro hind
  rcases XBOOLE_0.th7 hAne with ⟨v, hvA⟩
  have hBsub : B ⊆ V.carrier := fun x hx =>
    ((XBOOLE_0.def3 I A x).mp (hB ▸ hx)).elim (hI.1 x) (hAsub x)
  have hvB : v ∈ B := hB.symm ▸ (XBOOLE_0.def3 I A v).mpr (Or.inr hvA)
  have hIsub : I ⊆ B \ TARSKI.singleton v := fun x hxI =>
    (XBOOLE_0.def5 B (TARSKI.singleton v) x).mpr
      ⟨hB.symm ▸ (XBOOLE_0.def3 I A x).mpr (Or.inl hxI), fun hxv => by
        have hvI : v ∈ I := ((TARSKI.def1 v x).mp hxv) ▸ hxI
        exact (XBOOLE_0.empty_iff v).mp (hmiss ▸ (XBOOLE_0.def4 A I v).mpr ⟨hvA, hvI⟩)⟩
  have hvIn : v ∈ (Lin hV (B \ TARSKI.singleton v)).carrier :=
    (th7 hV hIsub).1.2.1 v (th21 hV hI (hAsub v hvA))
  exact th25 hV hBsub hind hvB rfl hvIn

/-- Mizar `RUSUB_3:27`: If `A ⊆ W.carrier`, then `Lin(A)` is a subspace of `W`. -/
theorem th27 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hAW : A ⊆ W.carrier) :
    RUSUB_1.isSubspace (Lin hV A) W := by
  have h := th7 hV hAW
  rw [th5 hV hW rfl] at h
  exact h

/-- Mizar `RUSUB_3:28`: For `A ⊆ W.carrier`, `Lin_V(A) = Lin_W(A)`. -/
theorem th28 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : RUSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hAW : A ⊆ W.carrier) :
    Lin hV A = Lin (RUSUB_1.isSubspace_isRealUnitarySpace hV hW) A := by
  have hWsp := RUSUB_1.isSubspace_isRealUnitarySpace hV hW
  have hSubV1 : RUSUB_1.isSubspace (Lin hV A) V := Lin_isSubspace hV A
  have hSubV2 : RUSUB_1.isSubspace (Lin hWsp A) V := RUSUB_1.th21 (Lin_isSubspace hWsp A) hW
  apply RUSUB_1.th24 hSubV1 hSubV2
  apply TARSKI.extensionality; intro x
  rw [th1 hV, th1 hWsp]
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hCW : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier := fun y hy => hAW y (hL.2 y hy)
    rcases th20 hV hW hL.1 hCW with ⟨K, hK, hCeq, hSumEq⟩
    exact ⟨K, ⟨hK, hCeq ▸ hL.2⟩, hSumEq.symm⟩
  · rintro ⟨K, hK, rfl⟩
    rcases th19 hV hW hK.1 with ⟨L, hL, hCeq, hSumEq⟩
    exact ⟨L, ⟨hL, hCeq ▸ hK.2⟩, hSumEq⟩

-- ============================================================================
-- Section 3: Small Spans, Cosets, and Auxiliary Subspace Corollaries (Th29 - Th45)
-- ============================================================================

/-- Mizar `RUSUB_3:29`: `x ∈ Lin{v} ↔ ∃ a ∈ ℝ, x = a * v`. -/
theorem th29 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v x : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    x ∈ (Lin hV (TARSKI.singleton v)).carrier ↔
      ∃ a, XREAL_0.isReal a ∧ x = RLVECT_1.smul V.toRLSStruct a v :=
  RLVECT_4.th8 hV.2 hv

/-- Mizar `RUSUB_3:30`: `v ∈ Lin{v}`. -/
theorem th30 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    v ∈ (Lin hV (TARSKI.singleton v)).carrier :=
  RLVECT_4.th9 hV.2 hv

/-- Mizar `RUSUB_3:31`: `x ∈ v + Lin{w} ↔ ∃ a ∈ ℝ, x = v + a * w`. -/
theorem th31 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v w x : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier) :
    x ∈ RUSUB_1.coset V v (Lin hV (TARSKI.singleton w)) ↔
      ∃ a, XREAL_0.isReal a ∧ x = ALGSTR_0.add V.toAddMagma v (RLVECT_1.smul V.toRLSStruct a w) :=
  RLVECT_4.th10 hV.2 hv hw

/-- Mizar `RUSUB_3:32`: `x ∈ Lin{w1, w2} ↔ ∃ a b ∈ ℝ, x = a * w1 + b * w2`. -/
theorem th32 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {w1 w2 x : TarskiSet.{u}} (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) :
    x ∈ (Lin hV (TARSKI.upair w1 w2)).carrier ↔
      ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
        x = ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V.toRLSStruct a w1)
          (RLVECT_1.smul V.toRLSStruct b w2) :=
  RLVECT_4.th11 hV.2 hw1 hw2

/-- Mizar `RUSUB_3:33`: `w1 ∈ Lin{w1, w2} ∧ w2 ∈ Lin{w1, w2}`. -/
theorem th33 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {w1 w2 : TarskiSet.{u}} (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) :
    w1 ∈ (Lin hV (TARSKI.upair w1 w2)).carrier ∧ w2 ∈ (Lin hV (TARSKI.upair w1 w2)).carrier :=
  RLVECT_4.th12 hV.2 hw1 hw2

/-- Mizar `RUSUB_3:34`: `x ∈ v + Lin{w1, w2} ↔ ∃ a b ∈ ℝ, x = v + a * w1 + b * w2`. -/
theorem th34 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v w1 w2 x : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) :
    x ∈ RUSUB_1.coset V v (Lin hV (TARSKI.upair w1 w2)) ↔
      ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧
        x = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v (RLVECT_1.smul V.toRLSStruct a w1))
          (RLVECT_1.smul V.toRLSStruct b w2) :=
  RLVECT_4.th13 hV.2 hv hw1 hw2

/-- Mizar `RUSUB_3:35`: `x ∈ Lin{v1, v2, v3} ↔ ∃ a b c ∈ ℝ, x = a * v1 + b * v2 + c * v3`. -/
theorem th35 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v1 v2 v3 x : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier) :
    x ∈ (Lin hV (ENUMSET1.enumset3 v1 v2 v3)).carrier ↔
      ∃ a b c, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ XREAL_0.isReal c ∧
        x = ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V.toRLSStruct a v1)
            (RLVECT_1.smul V.toRLSStruct b v2))
          (RLVECT_1.smul V.toRLSStruct c v3) :=
  RLVECT_4.th14 hV.2 hv1 hv2 hv3

/-- Mizar `RUSUB_3:36`: `w1, w2, w3 ∈ Lin{w1, w2, w3}`. -/
theorem th36 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {w1 w2 w3 : TarskiSet.{u}}
    (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) (hw3 : w3 ∈ V.carrier) :
    w1 ∈ (Lin hV (ENUMSET1.enumset3 w1 w2 w3)).carrier ∧
    w2 ∈ (Lin hV (ENUMSET1.enumset3 w1 w2 w3)).carrier ∧
    w3 ∈ (Lin hV (ENUMSET1.enumset3 w1 w2 w3)).carrier :=
  RLVECT_4.th15 hV.2 hw1 hw2 hw3

/-- Mizar `RUSUB_3:37`: `x ∈ v + Lin{w1, w2, w3} ↔ ∃ a b c ∈ ℝ, x = v + a * w1 + b * w2 + c * w3`. -/
theorem th37 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v w1 w2 w3 x : TarskiSet.{u}}
    (hv : v ∈ V.carrier) (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier) (hw3 : w3 ∈ V.carrier) :
    x ∈ RUSUB_1.coset V v (Lin hV (ENUMSET1.enumset3 w1 w2 w3)) ↔
      ∃ a b c, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ XREAL_0.isReal c ∧
        x = ALGSTR_0.add V.toAddMagma
          (ALGSTR_0.add V.toAddMagma
            (ALGSTR_0.add V.toAddMagma v (RLVECT_1.smul V.toRLSStruct a w1))
            (RLVECT_1.smul V.toRLSStruct b w2))
          (RLVECT_1.smul V.toRLSStruct c w3) :=
  RLVECT_4.th16 hV.2 hv hw1 hw2 hw3

/-- Mizar `RUSUB_3:38`: `v ∈ Lin{w} ∧ v ≠ 0.V → Lin{v} = Lin{w}`. -/
theorem th38 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v w : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier)
    (hvw : v ∈ (Lin hV (TARSKI.singleton w)).carrier)
    (hv0 : v ≠ STRUCT_0.zero V.toZeroStr) :
    Lin hV (TARSKI.singleton v) = Lin hV (TARSKI.singleton w) :=
  eq_of_toRLSStruct_eq (Lin_isSubspace hV _) (Lin_isSubspace hV _)
    (RLVECT_4.th33 hV.2 hv hw hvw hv0)

/-- Mizar `RUSUB_3:39`: 2D span equality and linear independence transfer. -/
theorem th39 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v1 v2 w1 w2 : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hw1 : w1 ∈ V.carrier) (hw2 : w2 ∈ V.carrier)
    (hv12 : v1 ≠ v2)
    (hind : RLVECT_3.isLinearlyIndependent V.toRLSStruct (TARSKI.upair v1 v2))
    (h1 : v1 ∈ (Lin hV (TARSKI.upair w1 w2)).carrier)
    (h2 : v2 ∈ (Lin hV (TARSKI.upair w1 w2)).carrier) :
    Lin hV (TARSKI.upair w1 w2) = Lin hV (TARSKI.upair v1 v2) ∧
    RLVECT_3.isLinearlyIndependent V.toRLSStruct (TARSKI.upair w1 w2) ∧
    w1 ≠ w2 := by
  have ⟨hLin, hWind, hwne⟩ := RLVECT_4.th34 hV.2 hv1 hv2 hw1 hw2 hv12 hind h1 h2
  exact ⟨eq_of_toRLSStruct_eq (Lin_isSubspace hV _) (Lin_isSubspace hV _) hLin, hWind, hwne⟩

/-- Mizar `RUSUB_3:40`: `x ∈ (0).V ↔ x = 0.V`. -/
theorem th40 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) {x : TarskiSet.{u}} :
    x ∈ (RUSUB_1.ZeroSubspace hV).carrier ↔ x = STRUCT_0.zero V.toZeroStr := by
  rw [(RUSUB_1.ZeroSubspace_isSubspace hV).2.2]
  exact TARSKI.def1 _ x

/-- Mizar `RUSUB_3:41`: `W1 ⊆ W3 → W1 /\ W2 is Subspace of W3`. -/
theorem th41 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h13 : RUSUB_1.isSubspace W1 W3) :
    RUSUB_1.isSubspace (RUSUB_2.subMeet hV h1 h2) W3 :=
  isSubspace_of_toRLSStruct (RUSUB_2.subMeet_isSubspace hV h1 h2) h3
    (RLVECT_3.th30 hV.2 h1.1 h2.1 h3.1 h13.1)

/-- Mizar `RUSUB_3:42`: `W1 ⊆ W2 ∧ W1 ⊆ W3 → W1 is Subspace of W2 /\ W3`. -/
theorem th42 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h12 : RUSUB_1.isSubspace W1 W2) (h13 : RUSUB_1.isSubspace W1 W3) :
    RUSUB_1.isSubspace W1 (RUSUB_2.subMeet hV h2 h3) :=
  isSubspace_of_toRLSStruct h1 (RUSUB_2.subMeet_isSubspace hV h2 h3)
    (RLVECT_3.th31 hV.2 h1.1 h2.1 h3.1 h12.1 h13.1)

/-- Mizar `RUSUB_3:43`: `W1 ⊆ W3 ∧ W2 ⊆ W3 → W1 + W2 is Subspace of W3`. -/
theorem th43 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h13 : RUSUB_1.isSubspace W1 W3) (h23 : RUSUB_1.isSubspace W2 W3) :
    RUSUB_1.isSubspace (RUSUB_2.subAdd hV h1 h2) W3 :=
  isSubspace_of_toRLSStruct (RUSUB_2.subAdd_isSubspace hV h1 h2) h3
    (RLVECT_3.th32 hV.2 h1.1 h2.1 h3.1 h13.1 h23.1)


/-- Mizar `RUSUB_3:44`: `W1 ⊆ W2 → W1 is Subspace of W2 + W3`. -/
theorem th44 {V W1 W2 W3 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V) (h3 : RUSUB_1.isSubspace W3 V)
    (h12 : RUSUB_1.isSubspace W1 W2) :
    RUSUB_1.isSubspace W1 (RUSUB_2.subAdd hV h2 h3) :=
  isSubspace_of_toRLSStruct h1 (RUSUB_2.subAdd_isSubspace hV h2 h3)
    (RLVECT_3.th33 hV.2 h1.1 h2.1 h3.1 h12.1)

/-- Mizar `RUSUB_3:45`: `W1 ⊆ W2 → v + W1 ⊆ v + W2`. -/
theorem th45 {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : RUSUB_1.isSubspace W1 V) (h2 : RUSUB_1.isSubspace W2 V)
    (h12 : RUSUB_1.isSubspace W1 W2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    RUSUB_1.coset V v W1 ⊆ RUSUB_1.coset V v W2 :=
  RLVECT_4.th4 hV.2 h1.1 h2.1 h12.1 hv

end RUSUB_3
