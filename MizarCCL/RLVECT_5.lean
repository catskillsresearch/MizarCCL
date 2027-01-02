module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.WELLORD2
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.NAT_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.RLSUB_2
public import MizarCCL.RLVECT_2
public import MizarCCL.RLVECT_3
public import MizarCCL.RLVECT_4

/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under GPL-3.0.
See `doc/COPYING.*`.
-/

/-!
# Mizar RLVECT_5 — Dimension of Finite-Dimensional Real Linear Spaces

Lean 4 translation of Mizar article `RLVECT_5` (`vendor/mml/rlvect_5.miz`,
"Dimension of Real Linear Space" by Wojciech A. Trybulec).
Covers linear-combination uniqueness and subspace transfer (`th1`–`th20`),
the Steinitz exchange lemma (`th21`–`th22`), finite-dimensionality (`Def1`,
`th23`–`th27`), dimension `dim V` (`Def2`, `th28`–`th38`, including
Grassmann's formula `th35`), and `n Subspaces_of V` (`Def3`, `th39`–`th41`).
-/

@[expose] public section

namespace RLVECT_5

universe u

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg
local infixl:50 " ≤ᵉ " => XXREAL_0.le
local infixl:50 " <ᵉ " => XXREAL_0.lt

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem zero_isNat : ORDINAL1.isNatural (∅ : TarskiSet.{u}) :=
  ORDINAL1.empty_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal zero_isNat

private theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  (XREAL_0.def1 _).mp zero_isReal

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ ∅ := by
    apply TARSKI.extensionality; intro x
    rw [ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun h => Or.inr ((TARSKI.def1 _ _).mp h),
      fun h => h.elim (fun h0 => absurd h0 (XBOOLE_0.empty_iff _).mp)
        (fun h0 => (TARSKI.def1 _ _).mpr h0)⟩
  rw [h1]; exact ORDINAL1.succ_isNatural zero_isNat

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

private theorem elem_mem {V : STRUCT_0.OneSorted.{u}} (hne : V.carrier ≠ ∅)
    {v : TarskiSet.{u}} (hv : STRUCT_0.isElement v V) : v ∈ V.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hv

private theorem zero_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    STRUCT_0.zero V.toZeroStr ∈ V.carrier :=
  elem_mem hV.1 V.zeroF_elem

private theorem lc_apply_isReal {V : STRUCT_0.ZeroStr.{u}} {L v : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V L) (hv : v ∈ V.carrier) :
    XREAL_0.isReal (FUNCT_1.apply L v) :=
  (XREAL_0.def1 _).mpr (FUNCT_2.th5 hL.1 REAL_ne_empty hv)

private theorem card_finite_isNatural {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  rcases CARD_1.th43 hX with ⟨n, hn, heq⟩
  have hc : CARD_1.card X = CARD_1.card n := (CARD_1.th5 X n).mp heq
  rw [hc, CARD_1.card_of_cardinal (CARD_1.th37 ((ORDINAL1.def12 _).mp hn))]
  exact hn

private theorem card_le_of_sub {X Y : TarskiSet.{u}}
    (hX : FINSET_1.isFinite X) (hY : FINSET_1.isFinite Y) (hsub : X ⊆ Y) :
    CARD_1.card X ≤ᵉ CARD_1.card Y :=
  (NAT_1.th39 (card_finite_isNatural hX) (card_finite_isNatural hY)).mpr (CARD_1.th11 hsub)

private theorem nat_le_antisymm {a b : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ a) : a = b :=
  XXREAL_0.th1 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal ha))
    (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hb)) h1 h2

private theorem nat_le_trans {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : a ≤ᵉ b) (h2 : b ≤ᵉ c) : a ≤ᵉ c :=
  XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal ha))
    (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hb))
    (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hc)) h1 h2

private theorem real_add_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a +ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ((XREAL_0.def1 a).mp ha) zero_mem_REAL,
      ARYTM_0.th11 ((XREAL_0.def1 a).mp ha) zero_mem_REAL rfl]

private theorem real_sub_zero {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a -ᶜ (∅ : TarskiSet.{u}) = a := by
  change a +ᶜ (-ᶜ (∅ : TarskiSet.{u})) = a
  rw [XCMPLX_0.neg_real zero_mem_REAL, ARYTM_0.opp_zero, real_add_zero ha]

private theorem real_sub_eq_zero_iff {a b : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    a -ᶜ b = (∅ : TarskiSet.{u}) ↔ a = b := by
  constructor
  · intro h
    have h1 : (a -ᶜ b) +ᶜ b = a := (XCMPLX_1.th27 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex hb)).symm
    rw [h, XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex hb),
        real_add_zero hb] at h1
    exact h1.symm
  · rintro rfl
    exact XCMPLX_1.th14 (XREAL_0.real_isComplex ha)

private theorem real_inv_mul_cancel {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hne : a ≠ ∅) :
    XCMPLX_0.inv a *ᶜ a = FUNCT_3.one := by
  have h1 := (XCMPLX_0.def7 (XREAL_0.real_isComplex ha)).1 hne
  exact (XCMPLX_0.mul_comm (XREAL_0.real_isComplex (XREAL_0.inv_isReal ha)) (XREAL_0.real_isComplex ha)).trans h1

private theorem misses_of_forall {A B : TarskiSet.{u}}
    (h : ∀ x, x ∈ A → x ∈ B → False) : XBOOLE_0.misses A B := by
  unfold XBOOLE_0.misses
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4]
  exact ⟨fun ⟨ha, hb⟩ => absurd (h x ha hb) id, fun hf => absurd hf (XBOOLE_0.empty_iff x).mp⟩

/-- For any subspace `W` of `V` and `FinSequence G` of `W`, `Sum_V(G) = Sum_W(G) ∈ W`. -/
private theorem Sum_subspace_eq {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V)
    {G : TarskiSet.{u}} (hG : FINSEQ_1.isFinSequenceOf W.carrier G) :
    RLVECT_1.Sum V.toAddLoopStr G = RLVECT_1.Sum W.toAddLoopStr G ∧
    RLVECT_1.Sum V.toAddLoopStr G ∈ W.carrier := by
  have hWne : W.carrier ≠ ∅ := hW.1.1
  have hGV : FINSEQ_1.isFinSequenceOf V.carrier G :=
    ⟨hG.1, fun x hx => hW.2.1 x (hG.2 x hx)⟩
  rcases RLVECT_1.def12_exists hWne hG with ⟨f, hf, hSumW, hf0, hfs⟩
  have hSumV : RLVECT_1.Sum V.toAddLoopStr G = FUNCT_1.apply f (FINSEQ_1.len G) := by
    apply RLVECT_1.def12_eq hV.1 hGV
    · exact hf0.trans hW.2.2.1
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
          exact hlt.2 (nat_le_antisymm hj (FINSEQ_1.len_isNatural hG.1) hlt.1 hle)
        refine (FINSEQ_1.th1 hj1).mpr ⟨?_, hleLen⟩
        rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hj))
            (XREAL_0.real_isComplex one_isReal)]
        exact NAT_1.th11 one_isNat hj
      have hGjW : FUNCT_1.apply G (j +ᶜ FUNCT_3.one) ∈ W.carrier :=
        hG.2 _ ((RELAT_1.rng_iff G _).mpr ⟨_, (FUNCT_1.th1 hG.1.1.2).mpr ⟨hidx, rfl⟩⟩)
      rw [hfs j hj hlt, RLSUB_1.th13 hW (mem_elem hfjW) (mem_elem hGjW)]
  have hmem : FUNCT_1.apply f (FINSEQ_1.len G) ∈ W.carrier :=
    FUNCT_2.th5 hf hWne ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hG.1))
  exact ⟨hSumV.trans hSumW.symm, hSumV ▸ hmem⟩

-- ============================================================================
-- Section 1: Linear Combinations, Permutations, and Subspace Transfer (Th1 - Th20)
-- ============================================================================

/-- Mizar `RLVECT_5:1`: Uniqueness of representation on a linearly independent set. -/
theorem th1 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {X L1 L2 : TarskiSet.{u}}
    (hind : RLVECT_3.isLinearlyIndependent V X)
    (hL1 : RLVECT_2.isLinearCombinationOf V.toZeroStr X L1)
    (hL2 : RLVECT_2.isLinearCombinationOf V.toZeroStr X L2)
    (hsum : RLVECT_2.SumLC V L1 = RLVECT_2.SumLC V L2) :
    L1 = L2 := by
  have hDiff_lc := RLVECT_2.lcSub_isLinearCombination hL1.1 hL2.1
  have hDiff_sub : RLVECT_2.Carrier V.toOneSorted (RLVECT_2.lcSub V.toOneSorted L1 L2) ⊆ X := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp (RLVECT_2.th55 hL1.1 hL2.1 x hx) with h1 | h2
    · exact hL1.2 x h1
    · exact hL2.2 x h2
  have hSum0 : RLVECT_2.SumLC V (RLVECT_2.lcSub V.toOneSorted L1 L2) = STRUCT_0.zero V.toZeroStr := by
    rw [RLVECT_3.th4 hV hL1.1 hL2.1, hsum]
    exact RLVECT_1.th15 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (RLVECT_2.SumLC_isElement hV.1 hL2.1)
  have hC0 := hind _ ⟨hDiff_lc, hDiff_sub⟩ hSum0
  apply RLVECT_2.lc_ext hL1.1 hL2.1
  intro x hx
  have h0 : FUNCT_1.apply (RLVECT_2.lcSub V.toOneSorted L1 L2) x = ∅ :=
    (RLVECT_2.th19 hx).mpr (by rw [hC0]; exact (XBOOLE_0.empty_iff x).mp)
  rw [RLVECT_2.th54 hL1.1 hL2.1 hx] at h0
  exact (real_sub_eq_zero_iff (lc_apply_isReal hL1.1 hx) (lc_apply_isReal hL2.1 hx)).mp h0

/-- Mizar `RLVECT_5:2`: Every linearly independent subset `A ⊆ V` extends to a basis `I` of `V`. -/
theorem th2 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hind : RLVECT_3.isLinearlyIndependent V A) :
    ∃ I, RLVECT_3.isBasis hV I ∧ A ⊆ I :=
  RLVECT_3.th26 hV hA hind

/-- Mizar `RLVECT_5:3`: `x ∈ Carrier L ↔ ∃ v ∈ V, x = v ∧ L.v ≠ 0`. -/
theorem th3 {V : RLVECT_1.RLSStruct.{u}} {L x : TarskiSet.{u}} :
    x ∈ RLVECT_2.Carrier V.toOneSorted L ↔ ∃ v, v ∈ V.carrier ∧ x = v ∧ FUNCT_1.apply L v ≠ ∅ := by
  rw [RLVECT_2.mem_Carrier_iff]
  exact ⟨fun ⟨hx, hne⟩ => ⟨x, hx, rfl, hne⟩, fun ⟨_, hv, rfl, hne⟩ => ⟨hv, hne⟩⟩

/-- Mizar `RLVECT_5:4`: For any permutation `P` of `dom F` and `G = F * P`, `Sum(L (#) F) = Sum(L (#) G)`. -/
theorem th4 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L F G P : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G)
    (hP : FUNCT_2.isPermutation P (RELAT_1.dom F))
    (hGeq : G = RELAT_1.comp P F) :
    RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L F) =
      RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L G) := by
  have hLF := RLVECT_2.lcApply_isFinSequenceOf hV.1 hL.1 hF
  have hLG := RLVECT_2.lcApply_isFinSequenceOf hV.1 hL.1 hG
  have hS1 := RLVECT_2.lcApply_spec V L F
  have hS2 := RLVECT_2.lcApply_spec V L G
  have hPdom : RELAT_1.dom P = RELAT_1.dom F := by
    by_cases hde : RELAT_1.dom F = ∅
    · rw [hde] at hP ⊢
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => absurd hx (XBOOLE_0.empty_iff x).mp⟩
      rcases (RELAT_1.dom_iff P x).mp hx with ⟨y, hxy⟩
      exact ((ZFMISC_1.th87).mp (hP.1.1.2 _ hxy)).1
    · exact hP.1.2.1 hde
  have hPrng : RELAT_1.rng P = RELAT_1.dom F := hP.2.2
  have hGdom : RELAT_1.dom G = RELAT_1.dom F := by
    rw [hGeq]; apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hP.1.1.1.2]
    exact ⟨fun ⟨hx, _⟩ => hPdom ▸ hx, fun hx => ⟨hPdom.symm ▸ hx,
      hPrng ▸ (RELAT_1.rng_iff P _).mpr ⟨x, (FUNCT_1.th1 hP.1.1.1.2).mpr ⟨hPdom.symm ▸ hx, rfl⟩⟩⟩⟩
  have hPLF : FUNCT_2.isPermutation P (RELAT_1.dom (RLVECT_2.lcApply V L F)) := by
    rw [hS1.2.1]; exact hP
  have hComp : RLVECT_2.lcApply V L G = RELAT_1.comp P (RLVECT_2.lcApply V L F) := by
    have hCfn := FUNCT_1.comp_isFunction hP.1.1.1 hS1.1
    have hCdom : RELAT_1.dom (RELAT_1.comp P (RLVECT_2.lcApply V L F)) = RELAT_1.dom F := by
      apply TARSKI.extensionality; intro x
      rw [FUNCT_1.th11 hP.1.1.1.2, hPdom, hS1.2.1]
      exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx,
        hPrng ▸ (RELAT_1.rng_iff P _).mpr ⟨x, (FUNCT_1.th1 hP.1.1.1.2).mpr ⟨hPdom.symm ▸ hx, rfl⟩⟩⟩⟩
    apply FUNCT_1.th2 hS2.1 hCfn ((hS2.2.1.trans hGdom).trans hCdom.symm)
    intro i hi
    rw [hS2.2.1] at hi
    have hiF : i ∈ RELAT_1.dom F := hGdom ▸ hi
    have hPiF : FUNCT_1.apply P i ∈ RELAT_1.dom F :=
      hPrng ▸ (RELAT_1.rng_iff P _).mpr ⟨i, (FUNCT_1.th1 hP.1.1.1.2).mpr ⟨hPdom.symm ▸ hiF, rfl⟩⟩
    rw [hS2.2.2 i hi, FUNCT_1.th13 hP.1.1.1.2 hS1.1.2 (hPdom.symm ▸ hiF),
        hS1.2.2 (FUNCT_1.apply P i) hPiF, hGeq,
        FUNCT_1.th13 hP.1.1.1.2 hF.1.1.2 (hPdom.symm ▸ hiF)]
  exact RLVECT_2.th7 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hLF.1 hLG.1 hPLF hComp

/-- Mizar `RLVECT_5:5`: If `Carrier(L)` misses `rng F`, then `Sum(L (#) F) = 0.V`. -/
theorem th5 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L F : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hmiss : XBOOLE_0.misses (RLVECT_2.Carrier V.toOneSorted L) (RELAT_1.rng F)) :
    RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L F) = STRUCT_0.zero V.toZeroStr := by
  have hLF := RLVECT_2.lcApply_isFinSequenceOf hV.1 hL.1 hF
  have hS := RLVECT_2.lcApply_spec V L F
  rcases FUNCT_2.sch_Lambda1 ORDINAL1.omega V.carrier (fun _ => STRUCT_0.zero V.toZeroStr)
      (fun _ _ => zero_mem hV) with ⟨f, _, hfapp⟩
  have hSum : RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L F) =
      FUNCT_1.apply f (FINSEQ_1.len (RLVECT_2.lcApply V L F)) := by
    apply RLVECT_1.def12_eq hV.1 hLF.1
    · exact hfapp ∅ ((ORDINAL1.def12 _).mp zero_isNat)
    · intro j hj hlt
      have hj1 := NAT_1.add_isNatural hj one_isNat
      have hidx : j +ᶜ FUNCT_3.one ∈ RELAT_1.dom F := by
        rw [← hS.2.1, ← FINSEQ_1.def3 hLF.1.1]
        have hleLen : j +ᶜ FUNCT_3.one ≤ᵉ FINSEQ_1.len (RLVECT_2.lcApply V L F) := by
          refine Classical.byContradiction fun hnot => ?_
          have hgt : FINSEQ_1.len (RLVECT_2.lcApply V L F) <ᵉ j +ᶜ FUNCT_3.one := by
            rcases XXREAL_0.le_connected
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hj1))
              (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hLF.1.1))) with h1 | h2
            · exact absurd h1 hnot
            · exact ⟨h2, fun heq => hnot (by rw [← heq]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hLF.1.1))))⟩
          exact hlt.2 (nat_le_antisymm hj (FINSEQ_1.len_isNatural hLF.1.1) hlt.1
            ((NAT_1.th13 (FINSEQ_1.len_isNatural hLF.1.1) hj).mp hgt))
        refine (FINSEQ_1.th1 hj1).mpr ⟨?_, hleLen⟩
        rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hj))
            (XREAL_0.real_isComplex one_isReal)]
        exact NAT_1.th11 one_isNat hj
      have hFrng : FUNCT_1.apply F (j +ᶜ FUNCT_3.one) ∈ RELAT_1.rng F :=
        (RELAT_1.rng_iff F _).mpr ⟨_, (FUNCT_1.th1 hF.1.1.2).mpr ⟨hidx, rfl⟩⟩
      have hFV : FUNCT_1.apply F (j +ᶜ FUNCT_3.one) ∈ V.carrier := hF.2 _ hFrng
      have hL0 : FUNCT_1.apply L (FUNCT_1.apply F (j +ᶜ FUNCT_3.one)) = ∅ :=
        (RLVECT_2.th19 hFV).mpr fun hC =>
          (XBOOLE_0.empty_iff _).mp (hmiss ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hC, hFrng⟩)
      rw [hfapp _ ((ORDINAL1.def12 _).mp hj1), hfapp _ ((ORDINAL1.def12 _).mp hj),
          hS.2.2 _ hidx, hL0, RLVECT_1.th10 hV zero_isReal (mem_elem hFV) (Or.inl rfl),
          hV.2.2.2.1 _ (mem_elem (zero_mem hV))]
  rw [hSum, hfapp _ ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hLF.1.1))]

/-- Mizar `RLVECT_5:6`: For one-to-one `F` with `Carrier(L) ⊆ rng F`, `Sum(L (#) F) = Sum(L)`. -/
theorem th6 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L F : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F) (hF11 : FUNCT_1.isOneToOne F)
    (hsub : RLVECT_2.Carrier V.toOneSorted L ⊆ RELAT_1.rng F) :
    RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L F) = RLVECT_2.SumLC V L := by
  rcases (RLVECT_2.SumLC_def8 hV hL).1 with ⟨G, hG, hG11, hGrng, hSumG⟩
  -- Enumerate `D = rng F  Carrier(L)` by a 1-to-1 sequence `H`
  -- Let D = rng F \ Carrier L; D is finite (subset of finite rng F).
  let D := RELAT_1.rng F \ RLVECT_2.Carrier V.toOneSorted L
  have hDomFin : FINSET_1.isFinite (RELAT_1.dom F) := by
    rw [← FINSEQ_1.def3 hF.1]
    have hEqSeg : TARSKI.are_equipotent (FINSEQ_1.len F) (FINSEQ_1.Seg (FINSEQ_1.len F)) :=
      (CARD_1.th5 _ _).mpr ((CARD_1.card_of_cardinal (CARD_1.th37 ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hF.1)))).trans
        (FINSEQ_1.th57 (FINSEQ_1.len_isNatural hF.1)).symm)
    rcases (WELLORD2.are_equipotent_fun _ _).mp hEqSeg with ⟨e, he_fn, _, he_dom, he_rng⟩
    exact ⟨e, he_fn, he_rng, he_dom.symm ▸ FINSEQ_1.len_isNatural hF.1⟩
  have hDfin : FINSET_1.isFinite D := FINSET_1.th4 (FINSET_1.th8 hF.1.1 hDomFin)
  -- Enumerate D as a 1-1 FinSequence H of V.carrier
  let m := CARD_1.card D
  have hm : ORDINAL1.isNatural m := card_finite_isNatural hDfin
  have hm_eq : TARSKI.are_equipotent (FINSEQ_1.Seg m) D :=
    (CARD_1.th5 _ _).mpr (FINSEQ_1.th57 hm)
  rcases (WELLORD2.are_equipotent_fun _ _).mp hm_eq with ⟨H, hH_fn, hH11, hHdom, hHrng⟩
  have hH : FINSEQ_1.isFinSequenceOf V.carrier H :=
    ⟨⟨hH_fn, m, hm, hHdom⟩, fun x hx => hF.2 x ((XBOOLE_0.def5 _ _ x).mp (hHrng ▸ hx)).1⟩
  -- Concatenate G ^ H
  let GH := FINSEQ_1.concat G H
  have hGH : FINSEQ_1.isFinSequenceOf V.carrier GH := FINSEQ_1.th75 hG hH
  have hGHrng : RELAT_1.rng GH = RELAT_1.rng F := by
    rw [FINSEQ_1.th31 hG.1 hH.1, hGrng, hHrng]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def3, XBOOLE_0.def5]
    exact ⟨fun h => h.elim (fun hx => hsub x hx) (fun hx => hx.1),
      fun hx => by by_cases hc : x ∈ RLVECT_2.Carrier V.toOneSorted L
                   · exact Or.inl hc
                   · exact Or.inr ⟨hx, hc⟩⟩
  have hGH11 : FUNCT_1.isOneToOne GH := by
    intro x1 x2 hx1 hx2 hval
    have hGH_fn := hGH.1.1
    have hx1nat : ORDINAL1.isNatural x1 :=
      ((FINSEQ_1.def1 (FINSEQ_1.len GH) x1).mp ((FINSEQ_1.def3 hGH.1).symm ▸ hx1)).1
    have hx2nat : ORDINAL1.isNatural x2 :=
      ((FINSEQ_1.def1 (FINSEQ_1.len GH) x2).mp ((FINSEQ_1.def3 hGH.1).symm ▸ hx2)).1
    rcases FINSEQ_1.th25 hG.1 hH.1 hx1nat hx1 with h1G | ⟨n1, hn1, hn1H, rfl⟩
    · rcases FINSEQ_1.th25 hG.1 hH.1 hx2nat hx2 with h2G | ⟨n2, hn2, hn2H, rfl⟩
      · rw [(FINSEQ_1.def7 hG.1 hH.1).2.1 x1 h1G, (FINSEQ_1.def7 hG.1 hH.1).2.1 x2 h2G] at hval
        exact hG11 x1 x2 h1G h2G hval
      · exfalso
        rw [(FINSEQ_1.def7 hG.1 hH.1).2.1 x1 h1G, (FINSEQ_1.def7 hG.1 hH.1).2.2 n2 hn2H] at hval
        have hInG : FUNCT_1.apply G x1 ∈ RLVECT_2.Carrier V.toOneSorted L :=
          hGrng ▸ (RELAT_1.rng_iff G _).mpr ⟨x1, (FUNCT_1.th1 hG.1.1.2).mpr ⟨h1G, rfl⟩⟩
        have hInH : FUNCT_1.apply H n2 ∈ D :=
          hHrng ▸ (RELAT_1.rng_iff H _).mpr ⟨n2, (FUNCT_1.th1 hH.1.1.2).mpr ⟨hn2H, rfl⟩⟩
        exact ((XBOOLE_0.def5 _ _ _).mp hInH).2 (hval ▸ hInG)
    · rcases FINSEQ_1.th25 hG.1 hH.1 hx2nat hx2 with h2G | ⟨n2, hn2, hn2H, rfl⟩
      · exfalso
        rw [(FINSEQ_1.def7 hG.1 hH.1).2.2 n1 hn1H, (FINSEQ_1.def7 hG.1 hH.1).2.1 x2 h2G] at hval
        have hInG : FUNCT_1.apply G x2 ∈ RLVECT_2.Carrier V.toOneSorted L :=
          hGrng ▸ (RELAT_1.rng_iff G _).mpr ⟨x2, (FUNCT_1.th1 hG.1.1.2).mpr ⟨h2G, rfl⟩⟩
        have hInH : FUNCT_1.apply H n1 ∈ D :=
          hHrng ▸ (RELAT_1.rng_iff H _).mpr ⟨n1, (FUNCT_1.th1 hH.1.1.2).mpr ⟨hn1H, rfl⟩⟩
        exact ((XBOOLE_0.def5 _ _ _).mp hInH).2 (hval.symm ▸ hInG)
      · rw [(FINSEQ_1.def7 hG.1 hH.1).2.2 n1 hn1H, (FINSEQ_1.def7 hG.1 hH.1).2.2 n2 hn2H] at hval
        rw [hH11 n1 n2 hn1H hn2H hval]
  -- Build permutation P = GH * F~ of dom GH = dom F
  have hFinv_fn : FUNCT_1.isFunction (RELAT_1.converse F) := by
    refine ⟨RELAT_1.converse_isRelation F, fun x y1 y2 h1 h2 => ?_⟩
    have hy1 := (FUNCT_1.th1 hF.1.1.2).mp ((RELAT_1.def7 F x y1).mp h1)
    have hy2 := (FUNCT_1.th1 hF.1.1.2).mp ((RELAT_1.def7 F x y2).mp h2)
    exact hF11 y1 y2 hy1.1 hy2.1 (hy1.2.symm.trans hy2.2)
  have hFinv_11 : FUNCT_1.isOneToOne (RELAT_1.converse F) := by
    intro x1 x2 hx1 hx2 hval
    have h1 := (FUNCT_1.th1 hF.1.1.2).mp ((RELAT_1.def7 F x1 _).mp ((FUNCT_1.th1 hFinv_fn.2).mpr ⟨hx1, rfl⟩))
    have h2 := (FUNCT_1.th1 hF.1.1.2).mp ((RELAT_1.def7 F x2 _).mp ((FUNCT_1.th1 hFinv_fn.2).mpr ⟨hx2, rfl⟩))
    rw [h1.2, h2.2, hval]
  let P := RELAT_1.comp GH (RELAT_1.converse F)
  have hP_fn : FUNCT_1.isFunction P := FUNCT_1.comp_isFunction hGH.1.1 hFinv_fn
  have hP_11 : FUNCT_1.isOneToOne P := FUNCT_1.th24 hGH.1.1.2 hFinv_fn.2 hGH11 hFinv_11
  have hP_dom : RELAT_1.dom P = RELAT_1.dom GH := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hGH.1.1.2]
    refine ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, ?_⟩⟩
    have hmem : FUNCT_1.apply GH x ∈ RELAT_1.rng F :=
      hGHrng ▸ (RELAT_1.rng_iff GH _).mpr ⟨x, (FUNCT_1.th1 hGH.1.1.2).mpr ⟨hx, rfl⟩⟩
    rcases (RELAT_1.rng_iff F _).mp hmem with ⟨y, hy⟩
    exact (RELAT_1.dom_iff (RELAT_1.converse F) _).mpr ⟨y, (RELAT_1.def7 F _ y).mpr hy⟩
  have hP_rng : RELAT_1.rng P = RELAT_1.dom F := by
    apply TARSKI.extensionality; intro y
    rw [RELAT_1.rng_iff]
    constructor
    · rintro ⟨x, hxy⟩
      rcases (RELAT_1.def8 GH (RELAT_1.converse F) x y).mp hxy with ⟨z, _, hzy⟩
      exact (RELAT_1.dom_iff F y).mpr ⟨z, (RELAT_1.def7 F z y).mp hzy⟩
    · intro hy
      have hFy : FUNCT_1.apply F y ∈ RELAT_1.rng GH :=
        hGHrng.symm ▸ (RELAT_1.rng_iff F _).mpr ⟨y, (FUNCT_1.th1 hF.1.1.2).mpr ⟨hy, rfl⟩⟩
      rcases (RELAT_1.rng_iff GH _).mp hFy with ⟨x, hxz⟩
      exact ⟨x, (RELAT_1.def8 GH (RELAT_1.converse F) x y).mpr
        ⟨FUNCT_1.apply F y, hxz, (RELAT_1.def7 F (FUNCT_1.apply F y) y).mpr ((FUNCT_1.th1 hF.1.1.2).mpr ⟨hy, rfl⟩)⟩⟩
  have hDomEq : RELAT_1.dom GH = RELAT_1.dom F := by
    have hEq : TARSKI.are_equipotent (RELAT_1.dom GH) (RELAT_1.dom F) :=
      (WELLORD2.are_equipotent_fun _ _).mpr ⟨P, hP_fn, hP_11, hP_dom, hP_rng⟩
    have hLenEq : FINSEQ_1.len GH = FINSEQ_1.len F := by
      have h1 : CARD_1.card (RELAT_1.dom GH) = FINSEQ_1.len GH := by
        rw [← FINSEQ_1.def3 hGH.1]; exact FINSEQ_1.th57 (FINSEQ_1.len_isNatural hGH.1)
      have h2 : CARD_1.card (RELAT_1.dom F) = FINSEQ_1.len F := by
        rw [← FINSEQ_1.def3 hF.1]; exact FINSEQ_1.th57 (FINSEQ_1.len_isNatural hF.1)
      rw [← h1, ← h2]; exact (CARD_1.th5 _ _).mp hEq
    rw [← FINSEQ_1.def3 hGH.1, ← FINSEQ_1.def3 hF.1, hLenEq]
  have hP_perm : FUNCT_2.isPermutation P (RELAT_1.dom F) := by
    have hPrel : RELSET_1.isRelationOf P (RELAT_1.dom F) (RELAT_1.dom F) := by
      intro p hp
      rcases hP_fn.1 p hp with ⟨x, y, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨(hP_dom.trans hDomEq) ▸ (RELAT_1.dom_iff P x).mpr ⟨y, hp⟩,
        hP_rng ▸ (RELAT_1.rng_iff P y).mpr ⟨x, hp⟩⟩
    have hPqt : FUNCT_2.isQuasiTotal P (RELAT_1.dom F) (RELAT_1.dom F) :=
      ⟨fun _ => hP_dom.trans hDomEq, fun h0 => by
        apply TARSKI.extensionality; intro p
        refine ⟨fun hp => ?_, fun h => absurd h (XBOOLE_0.empty_iff p).mp⟩
        rcases hP_fn.1 p hp with ⟨x, y, rfl⟩
        have hx : x ∈ RELAT_1.dom F := (hP_dom.trans hDomEq) ▸ (RELAT_1.dom_iff P x).mpr ⟨y, hp⟩
        exact absurd (h0 ▸ hx) (XBOOLE_0.empty_iff x).mp⟩
    exact ⟨⟨⟨hP_fn, hPrel⟩, hPqt⟩, hP_11, hP_rng⟩
  have hGHeq : GH = RELAT_1.comp P F := by
    have hPF_fn := FUNCT_1.comp_isFunction hP_fn hF.1.1
    have hPF_dom : RELAT_1.dom (RELAT_1.comp P F) = RELAT_1.dom GH := by
      apply TARSKI.extensionality; intro x
      rw [FUNCT_1.th11 hP_fn.2, hP_dom]
      exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx,
        hP_rng ▸ (RELAT_1.rng_iff P _).mpr ⟨x, (FUNCT_1.th1 hP_fn.2).mpr ⟨hP_dom.symm ▸ hx, rfl⟩⟩⟩⟩
    apply FUNCT_1.th2 hGH.1.1 hPF_fn hPF_dom.symm
    intro x hx
    have hxP : x ∈ RELAT_1.dom P := hP_dom.symm ▸ hx
    rw [FUNCT_1.th13 hP_fn.2 hF.1.1.2 hxP]
    have hPpair : TARSKI.pair x (FUNCT_1.apply P x) ∈ P := (FUNCT_1.th1 hP_fn.2).mpr ⟨hxP, rfl⟩
    rcases (RELAT_1.def8 GH (RELAT_1.converse F) x (FUNCT_1.apply P x)).mp hPpair with ⟨z, hxz, hzP⟩
    have hz1 := ((FUNCT_1.th1 hGH.1.1.2).mp hxz).2
    have hz2 := ((FUNCT_1.th1 hF.1.1.2).mp ((RELAT_1.def7 F z (FUNCT_1.apply P x)).mp hzP)).2
    exact hz1.symm.trans hz2
  -- By th4, Sum(L (#) GH) = Sum(L (#) F)
  have hPermSum : RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L GH) =
      RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L F) :=
    (th4 hV hL hF hGH hP_perm hGHeq).symm
  -- And Sum(L (#) (G ^ H)) = Sum(L (#) G) + Sum(L (#) H) = Sum(L (#) G) + 0 = Sum(L (#) G)
  have hLG := RLVECT_2.lcApply_isFinSequenceOf hV.1 hL.1 hG
  have hLH := RLVECT_2.lcApply_isFinSequenceOf hV.1 hL.1 hH
  have hLC_GH : RLVECT_2.lcApply V L GH = FINSEQ_1.concat (RLVECT_2.lcApply V L G) (RLVECT_2.lcApply V L H) := by
    have hSGH := RLVECT_2.lcApply_spec V L GH
    have hSG := RLVECT_2.lcApply_spec V L G
    have hSH := RLVECT_2.lcApply_spec V L H
    have hC := FINSEQ_1.th75 hLG.1 hLH.1
    have hdom : RELAT_1.dom (RLVECT_2.lcApply V L GH) = RELAT_1.dom (FINSEQ_1.concat (RLVECT_2.lcApply V L G) (RLVECT_2.lcApply V L H)) := by
      rw [hSGH.2.1, ← FINSEQ_1.def3 hGH.1, ← FINSEQ_1.def3 hC.1,
          FINSEQ_1.th22 hG.1 hH.1, FINSEQ_1.th22 hLG.1.1 hLH.1.1, hLG.2, hLH.2]
    apply FUNCT_1.th2 hSGH.1 hC.1.1 hdom
    intro k hk
    have hkGH : k ∈ RELAT_1.dom GH := hSGH.2.1 ▸ hk
    have hknat : ORDINAL1.isNatural k :=
      ((FINSEQ_1.def1 (FINSEQ_1.len GH) k).mp ((FINSEQ_1.def3 hGH.1).symm ▸ hkGH)).1
    rw [hSGH.2.2 k hkGH]
    rcases FINSEQ_1.th25 hG.1 hH.1 hknat hkGH with hkG | ⟨n, _, hnH, rfl⟩
    · have hkLG : k ∈ RELAT_1.dom (RLVECT_2.lcApply V L G) := hSG.2.1.symm ▸ hkG
      rw [(FINSEQ_1.def7 hG.1 hH.1).2.1 k hkG, (FINSEQ_1.def7 hLG.1.1 hLH.1.1).2.1 k hkLG, hSG.2.2 k hkG]
    · have hnLH : n ∈ RELAT_1.dom (RLVECT_2.lcApply V L H) := hSH.2.1.symm ▸ hnH
      rw [(FINSEQ_1.def7 hG.1 hH.1).2.2 n hnH, ← hLG.2, (FINSEQ_1.def7 hLG.1.1 hLH.1.1).2.2 n hnLH, hSH.2.2 n hnH]
  have hSumSplit : RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L GH) =
      ALGSTR_0.add V.toAddMagma (RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L G))
        (RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L H)) := by
    rw [hLC_GH]; exact RLVECT_1.th41 hV.1 hV.2.2.1 hV.2.2.2.1 hLG.1 hLH.1
  have hSumH : RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L H) = V.ZeroF := by
    have hSH := RLVECT_2.lcApply_spec V L H
    rcases RLVECT_1.def12_exists hV.1 hLH.1 with ⟨f, _, hSum, hf0, hfstep⟩
    rw [hSum]
    let Q : TarskiSet.{u} → Prop := fun j =>
      j ≤ᵉ FINSEQ_1.len (RLVECT_2.lcApply V L H) → FUNCT_1.apply f j = V.ZeroF
    have hQ : ∀ j, ORDINAL1.isNatural j → Q j := by
      intro j hj
      have h1nat : ORDINAL1.isNatural FUNCT_3.one := by
        have h01 : FUNCT_3.one = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
          apply TARSKI.extensionality; intro z
          change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
          rw [XBOOLE_0.def3]
          exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (XBOOLE_0.empty_iff z).mp) id⟩
        rw [h01]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
      exact NAT_1.sch_Ind Q (fun _ => hf0) (fun k hk ih hle => by
        have hklt : k <ᵉ FINSEQ_1.len (RLVECT_2.lcApply V L H) := by
          have hk1 : k <ᵉ k +ᶜ FUNCT_3.one := by
            refine ⟨NAT_1.th11 hk h1nat, fun heq => ?_⟩
            have h10 : FUNCT_3.one = ∅ := by
              have h : (k +ᶜ FUNCT_3.one) -ᶜ k = k -ᶜ k := congrArg (fun z => z -ᶜ k) heq.symm
              rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk)) (XREAL_0.real_isComplex one_isReal),
                  ← XCMPLX_1.th26 (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk)),
                  XCMPLX_1.th14 (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk))] at h
              exact h
            exact one_ne_zero h10
          exact ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hk))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (NAT_1.add_isNatural hk h1nat)))
            (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hLH.1.1)))
            hk1.1 hle, fun heq =>
            hk1.2 (nat_le_antisymm hk (NAT_1.add_isNatural hk h1nat) hk1.1 (heq ▸ hle))⟩
        have hk1Seg : k +ᶜ FUNCT_3.one ∈ FINSEQ_1.Seg (FINSEQ_1.len H) := by
          rw [← hLH.2]
          exact (FINSEQ_1.th1 (NAT_1.add_isNatural hk h1nat)).mpr
            ⟨by rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex (XREAL_0.natural_isReal hk)) (XREAL_0.real_isComplex one_isReal)]
                exact NAT_1.th11 h1nat hk, hle⟩
        have hk1H : k +ᶜ FUNCT_3.one ∈ RELAT_1.dom H := (FINSEQ_1.def3 hH.1) ▸ hk1Seg
        have hHv : FUNCT_1.apply H (k +ᶜ FUNCT_3.one) ∈ V.carrier :=
          hH.2 _ ((RELAT_1.rng_iff H _).mpr ⟨k +ᶜ FUNCT_3.one, (FUNCT_1.th1 hH.1.1.2).mpr ⟨hk1H, rfl⟩⟩)
        have hNotC : FUNCT_1.apply H (k +ᶜ FUNCT_3.one) ∉ RLVECT_2.Carrier V.toOneSorted L :=
          ((XBOOLE_0.def5 _ _ _).mp (hHrng ▸ (RELAT_1.rng_iff H _).mpr
            ⟨k +ᶜ FUNCT_3.one, (FUNCT_1.th1 hH.1.1.2).mpr ⟨hk1H, rfl⟩⟩)).2
        have hL0 : FUNCT_1.apply L (FUNCT_1.apply H (k +ᶜ FUNCT_3.one)) = ∅ :=
          (RLVECT_2.th19 hHv).mpr hNotC
        rw [hfstep k hk hklt, ih hklt.1, hSH.2.2 (k +ᶜ FUNCT_3.one) hk1H, hL0,
            RLVECT_1.th10 hV zero_isReal (mem_elem hHv) (Or.inl rfl)]
        exact hV.2.2.2.1 V.ZeroF (mem_elem (RLSUB_1.th17 (RLSUB_1.th25 hV)))) j hj
    exact hQ (FINSEQ_1.len (RLVECT_2.lcApply V L H)) (FINSEQ_1.len_isNatural hLH.1.1)
      (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal (FINSEQ_1.len_isNatural hLH.1.1))))
  have hSumG_mem : RLVECT_2.SumLC V L ∈ V.carrier := by
    rw [hSumG]
    rcases RLVECT_1.def12_exists hV.1 hLG.1 with ⟨f, hf, hEq, _, _⟩
    rw [hEq]
    exact FUNCT_2.th5 hf hV.1 ((ORDINAL1.def12 _).mp (FINSEQ_1.len_isNatural hLG.1.1))
  rw [← hPermSum, hSumSplit, hSumH, ← hSumG]
  exact hV.2.2.2.1 (RLVECT_2.SumLC V L) (mem_elem hSumG_mem)

/-- Mizar `RLVECT_5:7`: Restricting `L` to `rng F` gives `K` with `Carrier(K) = rng F ∩ Carrier(L)` and `L (#) F = K (#) F`. -/
theorem th7 {V : RLVECT_1.RLSStruct.{u}} (_hV : RLVECT_1.isRealLinearSpace V)
    {L F : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F) :
    ∃ K, RLVECT_2.isLinearCombination V.toZeroStr K ∧
      RLVECT_2.Carrier V.toOneSorted K = RELAT_1.rng F ∩ RLVECT_2.Carrier V.toOneSorted L ∧
      RLVECT_2.lcApply V L F = RLVECT_2.lcApply V K F := by
  classical
  let G : TarskiSet.{u} → TarskiSet.{u} := fun x => if x ∈ RELAT_1.rng F then FUNCT_1.apply L x else ∅
  have hG : ∀ x, x ∈ V.carrier → G x ∈ NUMBERS.REAL := by
    intro x hx; dsimp only [G]
    by_cases hxr : x ∈ RELAT_1.rng F
    · rw [ite_eq_left hxr]; exact FUNCT_2.th5 hL.1 REAL_ne_empty hx
    · rw [ite_eq_right hxr]; exact zero_mem_REAL
  rcases FUNCT_2.sch_Lambda1 V.carrier NUMBERS.REAL G hG with ⟨K, hKfn, hKapp⟩
  have hK : RLVECT_2.isLinearCombination V.toZeroStr K := by
    rcases hL.2 with ⟨T, hT, hT0⟩
    refine ⟨hKfn, T, hT, fun x hxV hxT => ?_⟩
    rw [hKapp x hxV]; dsimp only [G]
    by_cases hxr : x ∈ RELAT_1.rng F
    · rw [ite_eq_left hxr]; exact hT0 x hxV hxT
    · rw [ite_eq_right hxr]
  have hCK : RLVECT_2.Carrier V.toOneSorted K = RELAT_1.rng F ∩ RLVECT_2.Carrier V.toOneSorted L := by
    apply TARSKI.extensionality; intro x
    rw [RLVECT_2.mem_Carrier_iff, XBOOLE_0.def4, RLVECT_2.mem_Carrier_iff]
    constructor
    · rintro ⟨hxV, hne⟩
      rw [hKapp x hxV] at hne; dsimp only [G] at hne
      by_cases hxr : x ∈ RELAT_1.rng F
      · rw [ite_eq_left hxr] at hne; exact ⟨hxr, hxV, hne⟩
      · rw [ite_eq_right hxr] at hne; exact absurd rfl hne
    · rintro ⟨hxr, hxV, hne⟩
      refine ⟨hxV, ?_⟩
      rw [hKapp x hxV]; dsimp only [G]; rw [ite_eq_left hxr]; exact hne
  have hEq : RLVECT_2.lcApply V L F = RLVECT_2.lcApply V K F := by
    have hS1 := RLVECT_2.lcApply_spec V L F
    have hS2 := RLVECT_2.lcApply_spec V K F
    apply FUNCT_1.th2 hS1.1 hS2.1 (hS1.2.1.trans hS2.2.1.symm)
    intro i hi
    rw [hS1.2.1] at hi
    rw [hS1.2.2 i hi, hS2.2.2 i hi]
    have hFiR : FUNCT_1.apply F i ∈ RELAT_1.rng F :=
      (RELAT_1.rng_iff F _).mpr ⟨i, (FUNCT_1.th1 hF.1.1.2).mpr ⟨hi, rfl⟩⟩
    rw [hKapp _ (hF.2 _ hFiR)]; dsimp only [G]; rw [ite_eq_left hFiR]
  exact ⟨K, hK, hCK, hEq⟩

/-- Mizar `RLVECT_5:8`: If `rng F ⊆ Lin(A)`, then `Sum(L (#) F) = Sum(K)` for some linear combination `K` of `A`. -/
theorem th8 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L A F : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hrng : RELAT_1.rng F ⊆ (RLVECT_3.Lin hV A).carrier) :
    ∃ K, RLVECT_2.isLinearCombinationOf V.toZeroStr A K ∧
      RLVECT_1.Sum V.toAddLoopStr (RLVECT_2.lcApply V L F) = RLVECT_2.SumLC V K := by
  have hLinSub := RLVECT_3.Lin_isSubspace hV A
  have hLF_V := (RLVECT_2.lcApply_isFinSequenceOf hV.1 hL.1 hF).1
  have hLF_seq : FINSEQ_1.isFinSequenceOf (RLVECT_3.Lin hV A).carrier (RLVECT_2.lcApply V L F) := by
    refine ⟨hLF_V.1, fun y hy => ?_⟩
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨i, hi⟩
    have ⟨hi_dom, heq⟩ := (FUNCT_1.th1 hLF_V.1.1.2).mp hi
    rw [(RLVECT_2.lcApply_spec V L F).2.1] at hi_dom
    rw [heq, (RLVECT_2.lcApply_spec V L F).2.2 i hi_dom]
    have hFi_Lin : FUNCT_1.apply F i ∈ (RLVECT_3.Lin hV A).carrier :=
      hrng _ ((RELAT_1.rng_iff F _).mpr ⟨i, (FUNCT_1.th1 hF.1.1.2).mpr ⟨hi_dom, rfl⟩⟩)
    exact RLSUB_1.th21 hLinSub (lc_apply_isReal hL (hLinSub.2.1 _ hFi_Lin)) hFi_Lin
  exact (RLVECT_3.th14 hV).mp (Sum_subspace_eq hV hLinSub hLF_seq).2

/-- Mizar `RLVECT_5:9`: If `Carrier(L) ⊆ Lin(A)`, then `Sum(L) = Sum(K)` for some linear combination `K` of `A`. -/
theorem th9 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L A : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hC : RLVECT_2.Carrier V.toOneSorted L ⊆ (RLVECT_3.Lin hV A).carrier) :
    ∃ K, RLVECT_2.isLinearCombinationOf V.toZeroStr A K ∧
      RLVECT_2.SumLC V L = RLVECT_2.SumLC V K := by
  rcases (RLVECT_2.SumLC_def8 hV hL).1 with ⟨F, hF, _, hFrng, hSum⟩
  rw [hSum]
  exact th8 hV hL hF (hFrng.symm ▸ hC)

/-- Mizar `RLVECT_5:10`: Restriction `K = L | W.carrier` preserves `Carrier` and `Sum`. -/
theorem th10 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {L K : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hC : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier)
    (hK : RLVECT_2.isLinearCombination W.toZeroStr K)
    (hKeq : K = RELAT_1.restrict L W.carrier) :
    RLVECT_2.Carrier V.toOneSorted L = RLVECT_2.Carrier W.toOneSorted K ∧
    RLVECT_2.SumLC V L = RLVECT_2.SumLC W K := by
  have hKapp : ∀ x, x ∈ W.carrier → FUNCT_1.apply K x = FUNCT_1.apply L x := fun x hx => by
    rw [hKeq]; exact FUNCT_1.th49 hL.1.1.1.2 hx
  have hCeq : RLVECT_2.Carrier V.toOneSorted L = RLVECT_2.Carrier W.toOneSorted K := by
    apply TARSKI.extensionality; intro x
    rw [RLVECT_2.mem_Carrier_iff, RLVECT_2.mem_Carrier_iff]
    constructor
    · rintro ⟨hxV, hne⟩
      have hxW : x ∈ W.carrier := hC x ((RLVECT_2.mem_Carrier_iff).mpr ⟨hxV, hne⟩)
      exact ⟨hxW, (hKapp x hxW).symm ▸ hne⟩
    · rintro ⟨hxW, hne⟩
      exact ⟨hW.2.1 x hxW, (hKapp x hxW) ▸ hne⟩
  refine ⟨hCeq, ?_⟩
  rcases (RLVECT_2.SumLC_def8 hW.1 hK).1 with ⟨F, hFW, hF11, hFrng, hSumW⟩
  have hFV : FINSEQ_1.isFinSequenceOf V.carrier F := ⟨hFW.1, fun x hx => hW.2.1 x (hFW.2 x hx)⟩
  have hSumV := (RLVECT_2.SumLC_def8 hV hL).2 F hFV hF11 (hFrng.trans hCeq.symm)
  have hLF_eq : RLVECT_2.lcApply V L F = RLVECT_2.lcApply W K F := by
    have hS1 := RLVECT_2.lcApply_spec V L F
    have hS2 := RLVECT_2.lcApply_spec W K F
    apply FUNCT_1.th2 hS1.1 hS2.1 (hS1.2.1.trans hS2.2.1.symm)
    intro i hi
    rw [hS1.2.1] at hi
    rw [hS1.2.2 i hi, hS2.2.2 i hi]
    have hFiW : FUNCT_1.apply F i ∈ W.carrier :=
      hFW.2 _ ((RELAT_1.rng_iff F _).mpr ⟨i, (FUNCT_1.th1 hFW.1.1.2).mpr ⟨hi, rfl⟩⟩)
    rw [← hKapp _ hFiW, ← RLSUB_1.th14 hW (lc_apply_isReal hK hFiW) (mem_elem hFiW)]
  rw [hSumV, hSumW, hLF_eq]
  exact (Sum_subspace_eq hV hW (RLVECT_2.lcApply_isFinSequenceOf hW.1.1 hK.1 hFW).1).1

/-- Mizar `RLVECT_5:11`: Every linear combination `K` of `W` extends to `L` of `V` with equal `Carrier` and `Sum`. -/
theorem th11 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {K : TarskiSet.{u}}
    (hK : RLVECT_2.isLinearCombination W.toZeroStr K) :
    ∃ L, RLVECT_2.isLinearCombination V.toZeroStr L ∧
      RLVECT_2.Carrier W.toOneSorted K = RLVECT_2.Carrier V.toOneSorted L ∧
      RLVECT_2.SumLC W K = RLVECT_2.SumLC V L := by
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
      RELAT_1.th62 (by rw [hLfn.2.1 REAL_ne_empty]; exact hW.2.1)
    apply FUNCT_1.th2 hK.1.1.1 hfnR ((hK.1.2.1 REAL_ne_empty).trans hdomR.symm)
    intro x hx
    rw [hK.1.2.1 REAL_ne_empty] at hx
    rw [FUNCT_1.th49 hLfn.1.1.2 hx, happ x (hW.2.1 x hx)]; dsimp only [G]; rw [ite_eq_left hx]
  have hCsubW : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier := by
    intro x hx
    rcases (RLVECT_2.mem_Carrier_iff).mp hx with ⟨hxV, hne⟩
    rw [happ x hxV] at hne; dsimp only [G] at hne
    exact Classical.byContradiction fun hnot => by rw [ite_eq_right hnot] at hne; exact hne rfl
  rcases hK.2 with ⟨T, hT, hTzero⟩
  have hTV : T ∈ FINSUB_1.Fin V.carrier :=
    (FINSUB_1.def5 V.carrier T).mpr
      ⟨fun x hx => hW.2.1 x (((FINSUB_1.def5 W.carrier T).mp hT).1 x hx),
       ((FINSUB_1.def5 W.carrier T).mp hT).2⟩
  have hL : RLVECT_2.isLinearCombination V.toZeroStr L := by
    refine ⟨hLfn, T, hTV, fun x hxV hxT => ?_⟩
    rw [happ x hxV]; dsimp only [G]
    by_cases hxW : x ∈ W.carrier
    · rw [ite_eq_left hxW]; exact hTzero x hxW hxT
    · rw [ite_eq_right hxW]
  have ⟨hCeq, hSumEq⟩ := th10 hV hW hL hCsubW hK hKeq
  exact ⟨L, hL, hCeq.symm, hSumEq.symm⟩

/-- Mizar `RLVECT_5:12`: Every linear combination `L` of `V` with `Carrier(L) ⊆ W` restricts to `K` of `W`. -/
theorem th12 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {L : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hC : RLVECT_2.Carrier V.toOneSorted L ⊆ W.carrier) :
    ∃ K, RLVECT_2.isLinearCombination W.toZeroStr K ∧
      RLVECT_2.Carrier W.toOneSorted K = RLVECT_2.Carrier V.toOneSorted L ∧
      RLVECT_2.SumLC W K = RLVECT_2.SumLC V L := by
  let K := RELAT_1.restrict L W.carrier
  have hKfn : FUNCT_2.isFunctionOf K W.carrier NUMBERS.REAL := by
    have hfn := FUNCT_1.restrict_isFunction hL.1.1.1 (X := W.carrier)
    have hdom : RELAT_1.dom K = W.carrier :=
      RELAT_1.th62 (by rw [hL.1.2.1 REAL_ne_empty]; exact hW.2.1)
    refine FUNCT_2.functionOf_of hfn hdom (fun y hy => ?_)
    rcases (RELAT_1.rng_iff K y).mp hy with ⟨x, hxy⟩
    exact ((ZFMISC_1.th87).mp (hL.1.1.2 _ (RELAT_1.th59 _ hxy))).2
  have hCW : RLVECT_2.Carrier V.toOneSorted L ∈ FINSUB_1.Fin W.carrier :=
    (FINSUB_1.def5 W.carrier _).mpr ⟨hC, ((FINSUB_1.def5 V.carrier _).mp (RLVECT_2.Carrier_mem_Fin hL)).2⟩
  have hK : RLVECT_2.isLinearCombination W.toZeroStr K := by
    refine ⟨hKfn, RLVECT_2.Carrier V.toOneSorted L, hCW, fun x hxW hxnot => ?_⟩
    change FUNCT_1.apply (RELAT_1.restrict L W.carrier) x = ∅
    rw [FUNCT_1.th49 hL.1.1.1.2 hxW]
    exact (RLVECT_2.th19 (hW.2.1 x hxW)).mpr hxnot
  have ⟨hCeq, hSumEq⟩ := th10 hV hW hL hC hK rfl
  exact ⟨K, hK, hCeq.symm, hSumEq.symm⟩

/-- Mizar `RLVECT_5:13`: For any basis `I` of `V` and `v ∈ V`, `v ∈ Lin(I)`. -/
theorem th13 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {I v : TarskiSet.{u}} (hI : RLVECT_3.isBasis hV I) (hv : v ∈ V.carrier) :
    v ∈ (RLVECT_3.Lin hV I).carrier := by
  rw [hI.2.2]; exact hv

/-- Mizar `RLVECT_5:14`: Linear independence transfers from a subspace `W` to `V`. -/
theorem th14 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hAW : A ⊆ W.carrier)
    (hind : RLVECT_3.isLinearlyIndependent W A) :
    RLVECT_3.isLinearlyIndependent V A := by
  intro L hL hsum
  rcases th12 hV hW hL.1 (fun x hx => hAW x (hL.2 x hx)) with ⟨K, hK, hCeq, hSumEq⟩
  rw [← hCeq]; exact hind K ⟨hK, hCeq ▸ hL.2⟩ (by rw [hSumEq, hsum]; exact hW.2.2.1.symm)

/-- Mizar `RLVECT_5:15`: Linear independence transfers from `V` to a subspace `W`. -/
theorem th15 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {A : TarskiSet.{u}} (_hAW : A ⊆ W.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V A) :
    RLVECT_3.isLinearlyIndependent W A := by
  intro K hK hsum
  rcases th11 hV hW hK.1 with ⟨L, hL, hCeq, hSumEq⟩
  rw [hCeq]; exact hind L ⟨hL, hCeq ▸ hK.2⟩ (by rw [← hSumEq, hsum]; exact hW.2.2.1)

/-- Mizar `RLVECT_5:16`: Every basis `A` of a subspace `W` extends to a basis `B` of `V`. -/
theorem th16 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hA : RLVECT_3.isBasis hW.1 A) :
    ∃ B, RLVECT_3.isBasis hV B ∧ A ⊆ B :=
  th2 hV (fun x hx => hW.2.1 x (hA.1 x hx)) (th14 hV hW hA.1 hA.2.1)

/-- Mizar `RLVECT_5:17`: If `A` is linearly independent and `v ∈ A`, then `v ∉ Lin(A \ {v})`. -/
theorem th17 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A v B : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V A)
    (hvA : v ∈ A) (hB : B = A \ TARSKI.singleton v) :
    v ∉ (RLVECT_3.Lin hV B).carrier := by
  intro hvLin
  have hvV := hA v hvA
  rcases (RLVECT_3.th14 hV).mp hvLin with ⟨L, hL, hvSum⟩
  rcases RLVECT_4.th37 hV hvV one_isReal with ⟨L1, hL1, hL1v⟩
  have hDiff_lc := RLVECT_2.lcSub_isLinearCombination hL1.1 hL.1
  have hDiff_sub : RLVECT_2.Carrier V.toOneSorted (RLVECT_2.lcSub V.toOneSorted L1 L) ⊆ A := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp (RLVECT_2.th55 hL1.1 hL.1 x hx) with hx1 | hx2
    · rw [(TARSKI.def1 v x).mp (hL1.2 x hx1)]; exact hvA
    · exact ((XBOOLE_0.def5 _ _ x).mp (hB ▸ hL.2 x hx2)).1
  have hSum0 : RLVECT_2.SumLC V (RLVECT_2.lcSub V.toOneSorted L1 L) = STRUCT_0.zero V.toZeroStr := by
    rw [RLVECT_3.th4 hV hL1.1 hL.1, RLVECT_2.th32 hV hvV hL1, hL1v,
        hV.2.2.2.2.2.2.2.2 v (mem_elem hvV), ← hvSum]
    exact RLVECT_1.th15 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hvV)
  have hC0 := hind _ ⟨hDiff_lc, hDiff_sub⟩ hSum0
  have hLv0 : FUNCT_1.apply L v = ∅ := (RLVECT_2.th19 hvV).mpr fun hvC =>
    ((XBOOLE_0.def5 _ _ v).mp (hB ▸ hL.2 v hvC)).2 ((TARSKI.def1 v v).mpr rfl)
  have hDiff_v : FUNCT_1.apply (RLVECT_2.lcSub V.toOneSorted L1 L) v = FUNCT_3.one := by
    rw [RLVECT_2.th54 hL1.1 hL.1 hvV, hL1v, hLv0, real_sub_zero one_isReal]
  have hvInC : v ∈ RLVECT_2.Carrier V.toOneSorted (RLVECT_2.lcSub V.toOneSorted L1 L) :=
    (RLVECT_2.mem_Carrier_iff).mpr ⟨hvV, hDiff_v ▸ one_ne_zero⟩
  rw [hC0] at hvInC
  exact (XBOOLE_0.empty_iff v).mp hvInC

/-- Mizar `RLVECT_5:18`: Adding a nonempty disjoint set `A` to a basis `I` gives a linearly dependent set. -/
theorem th18 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {I A B : TarskiSet.{u}} (hI : RLVECT_3.isBasis hV I) (hAsub : A ⊆ V.carrier)
    (hAne : A ≠ ∅) (hmiss : XBOOLE_0.misses A I) (hB : B = I ∪ A) :
    ¬ RLVECT_3.isLinearlyIndependent V B := by
  intro hind
  rcases XBOOLE_0.th7 hAne with ⟨v, hvA⟩
  have hBsub : B ⊆ V.carrier := fun x hx =>
    ((XBOOLE_0.def3 I A x).mp (hB ▸ hx)).elim (hI.1 x) (hAsub x)
  have hvB : v ∈ B := hB.symm ▸ (XBOOLE_0.def3 I A v).mpr (Or.inr hvA)
  have hIsub : I ⊆ B \ TARSKI.singleton v := fun x hxI =>
    (XBOOLE_0.def5 B (TARSKI.singleton v) x).mpr
      ⟨hB.symm ▸ (XBOOLE_0.def3 I A x).mpr (Or.inl hxI), fun hxv =>
        (XBOOLE_0.empty_iff v).mp (hmiss ▸ (XBOOLE_0.def4 A I v).mpr ⟨hvA, ((TARSKI.def1 v x).mp hxv) ▸ hxI⟩)⟩
  have hvIn : v ∈ (RLVECT_3.Lin hV (B \ TARSKI.singleton v)).carrier :=
    (RLVECT_3.th20 hV hIsub).2.1 v (th13 hV hI (hAsub v hvA))
  exact th17 hV hBsub hind hvB rfl hvIn

/-- Mizar `RLVECT_5:19`: `A ⊆ W.carrier → Lin(A) is Subspace of W`. -/
theorem th19 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hAW : A ⊆ W.carrier) :
    RLSUB_1.isSubspace (RLVECT_3.Lin hV A) W := by
  have h := RLVECT_3.th20 hV hAW
  rw [RLVECT_3.th18 hV hW rfl] at h
  exact h

/-- Mizar `RLVECT_5:20`: For `A ⊆ W.carrier`, `Lin_V(A) = Lin_W(A)`. -/
theorem th20 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hAW : A ⊆ W.carrier) :
    RLVECT_3.Lin hV A = RLVECT_3.Lin hW.1 A := by
  have hSubV2 : RLSUB_1.isSubspace (RLVECT_3.Lin hW.1 A) V :=
    RLSUB_1.th27 (RLVECT_3.Lin_isSubspace hW.1 A) hW
  apply RLSUB_1.th30 (RLVECT_3.Lin_isSubspace hV A) hSubV2
  apply TARSKI.extensionality; intro x
  rw [RLVECT_3.th14 hV, RLVECT_3.th14 hW.1]
  constructor
  · rintro ⟨L, hL, rfl⟩
    rcases th12 hV hW hL.1 (fun y hy => hAW y (hL.2 y hy)) with ⟨K, hK, hCeq, hSumEq⟩
    exact ⟨K, ⟨hK, hCeq ▸ hL.2⟩, hSumEq.symm⟩
  · rintro ⟨K, hK, rfl⟩
    rcases th11 hV hW hK.1 with ⟨L, hL, hCeq, hSumEq⟩
    exact ⟨L, ⟨hL, hCeq ▸ hK.2⟩, hSumEq⟩

-- ============================================================================
-- Section 2: Steinitz Exchange Lemma (Th21 - Th22)
-- ============================================================================

/-- Mizar `RLVECT_5:21`: Single-vector exchange lemma. -/
theorem th21 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A B v : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hB : B ⊆ V.carrier)
    (hvIn : v ∈ (RLVECT_3.Lin hV (A ∪ B)).carrier)
    (hvNot : v ∉ (RLVECT_3.Lin hV B).carrier) :
    ∃ w, w ∈ A ∧ w ∈ (RLVECT_3.Lin hV (((A ∪ B) \ TARSKI.singleton w) ∪ TARSKI.singleton v)).carrier := by
  rcases (RLVECT_3.th14 hV).mp hvIn with ⟨L, hL, hvSum⟩
  have hvV : v ∈ V.carrier := (RLVECT_3.Lin_isSubspace hV (A ∪ B)).2.1 v hvIn
  -- There must be some `w ∈ Carrier(L) ∩ A` (otherwise `Carrier(L) ⊆ B` and `v ∈ Lin(B)`).
  have hexW : ∃ w, w ∈ RLVECT_2.Carrier V.toOneSorted L ∧ w ∈ A := by
    refine Classical.byContradiction fun hno => ?_
    have hCB : RLVECT_2.Carrier V.toOneSorted L ⊆ B := fun x hx =>
      ((XBOOLE_0.def3 A B x).mp (hL.2 x hx)).elim (fun hxA => absurd ⟨x, hx, hxA⟩ hno) id
    exact hvNot ((RLVECT_3.th14 hV).mpr ⟨L, ⟨hL.1, hCB⟩, hvSum⟩)
  rcases hexW with ⟨w, hwC, hwA⟩
  have hwV : w ∈ V.carrier := hA w hwA
  have hLw_ne : FUNCT_1.apply L w ≠ ∅ := ((RLVECT_2.mem_Carrier_iff).mp hwC).2
  have hLwR : XREAL_0.isReal (FUNCT_1.apply L w) := lc_apply_isReal hL.1 hwV
  -- Split `L = L_w + L'` where `L_w` has `L_w(w) = L(w)` and `L' = L - L_w` is supported on `(A ∪ B)  {w}`.
  rcases RLVECT_4.th37 hV hwV hLwR with ⟨Lw, hLw, hLw_val⟩
  let L' := RLVECT_2.lcSub V.toOneSorted L Lw
  have hL'_lc := RLVECT_2.lcSub_isLinearCombination hL.1 hLw.1
  have hL'_sub : RLVECT_2.Carrier V.toOneSorted L' ⊆ (A ∪ B) \ TARSKI.singleton w := by
    intro x hx
    have hxU := RLVECT_2.th55 hL.1 hLw.1 x hx
    have hxV := RLVECT_2.Carrier_subset V.toOneSorted L' x hx
    have hxAB : x ∈ A ∪ B := ((XBOOLE_0.def3 _ _ x).mp hxU).elim (hL.2 x) (fun hx1 => by
      rw [(TARSKI.def1 w x).mp (hLw.2 x hx1)]; exact (XBOOLE_0.def3 A B w).mpr (Or.inl hwA))
    refine (XBOOLE_0.def5 _ _ x).mpr ⟨hxAB, fun hxw => ?_⟩
    have hx_eq : x = w := (TARSKI.def1 w x).mp hxw
    rw [hx_eq] at hx
    have h0 : FUNCT_1.apply L' w = ∅ := by
      rw [RLVECT_2.th54 hL.1 hLw.1 hwV, hLw_val, XCMPLX_1.th14 (XREAL_0.real_isComplex hLwR)]
    exact ((RLVECT_2.mem_Carrier_iff).mp hx).2 h0
  -- `Sum(L') = Sum(L) - L(w) * w = v - L(w) * w`, so `L(w) * w = v - Sum(L') ∈ Lin(((A ∪ B)  {w}) ∪ {v})`
  let S := ((A ∪ B) \ TARSKI.singleton w) ∪ TARSKI.singleton v
  have hSsub : S ⊆ V.carrier := fun x hx =>
    ((XBOOLE_0.def3 _ _ x).mp hx).elim
      (fun h1 => ((XBOOLE_0.def3 A B x).mp ((XBOOLE_0.def5 _ _ x).mp h1).1).elim (hA x) (hB x))
      (fun h2 => by rw [(TARSKI.def1 v x).mp h2]; exact hvV)
  have hSumL'_in : RLVECT_2.SumLC V L' ∈ (RLVECT_3.Lin hV S).carrier :=
    (RLVECT_3.th14 hV).mpr ⟨L', ⟨hL'_lc, fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl (hL'_sub x hx))⟩, rfl⟩
  have hv_in : v ∈ (RLVECT_3.Lin hV S).carrier :=
    RLVECT_3.th15 hV hSsub ((XBOOLE_0.def3 _ _ v).mpr (Or.inr ((TARSKI.def1 v v).mpr rfl)))
  have hLwW_eq : RLVECT_1.smul V (FUNCT_1.apply L w) w =
      ALGSTR_0.sub V.toAddLoopStr v (RLVECT_2.SumLC V L') := by
    have hSumL' : RLVECT_2.SumLC V L' =
        ALGSTR_0.sub V.toAddLoopStr v (RLVECT_1.smul V (FUNCT_1.apply L w) w) := by
      rw [RLVECT_3.th4 hV hL.1 hLw.1, ← hvSum, RLVECT_2.th32 hV hwV hLw, hLw_val]
    rw [hSumL']
    have hsmV : RLVECT_1.smul V (FUNCT_1.apply L w) w ∈ V.carrier :=
      FUNCT_2.th5 V.Mult_isFunctionOf hV.1 (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp hLwR, hwV⟩)
    exact (RLVECT_4.th1 hV hvV hsmV).2.2.2.2.2.2.symm
  have hLwW_in : RLVECT_1.smul V (FUNCT_1.apply L w) w ∈ (RLVECT_3.Lin hV S).carrier := by
    rw [hLwW_eq]
    exact RLSUB_1.th23 hV (RLVECT_3.Lin_isSubspace hV S) hv_in hSumL'_in
  have hw_eq : w = RLVECT_1.smul V (XCMPLX_0.inv (FUNCT_1.apply L w)) (RLVECT_1.smul V (FUNCT_1.apply L w) w) := by
    rw [← hV.2.2.2.2.2.2.2.1 _ _ w (XREAL_0.inv_isReal hLwR) hLwR (mem_elem hwV),
        real_inv_mul_cancel hLwR hLw_ne, hV.2.2.2.2.2.2.2.2 w (mem_elem hwV)]
  have hw_in : w ∈ (RLVECT_3.Lin hV S).carrier := by
    have h := RLSUB_1.th21 (RLVECT_3.Lin_isSubspace hV S) (XREAL_0.inv_isReal hLwR) hLwW_in
    rw [← hw_eq] at h; exact h
  exact ⟨w, hwA, hw_in⟩

/-- Mizar `RLVECT_5:22`: Steinitz exchange theorem for finite spanning set `A` and finite linearly independent set `B`. -/
theorem th22 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A B : TarskiSet.{u}} (hAsub : A ⊆ V.carrier) (hBsub : B ⊆ V.carrier)
    (hAfin : FINSET_1.isFinite A) (hBfin : FINSET_1.isFinite B)
    (hSpan : RLVECT_3.Lin hV A = V)
    (hBind : RLVECT_3.isLinearlyIndependent V B) :
    CARD_1.card B ≤ᵉ CARD_1.card A ∧
    ∃ C, C ⊆ A ∧ FINSET_1.isFinite C ∧
      CARD_1.card C = CARD_1.card A -ᶜ CARD_1.card B ∧
      RLVECT_3.Lin hV (B ∪ C) = V := by
  let P : TarskiSet.{u} → Prop := fun B' =>
    B' ⊆ B →
    CARD_1.card B' ≤ᵉ CARD_1.card A ∧
    ∃ C, C ⊆ A ∧ FINSET_1.isFinite C ∧
      CARD_1.card C = CARD_1.card A -ᶜ CARD_1.card B' ∧
      RLVECT_3.Lin hV (B' ∪ C) = V
  have hP : P B := by
    apply FINSET_1.sch_Finite P hBfin
    · intro _
      refine ⟨?_, A, fun _ h => h, hAfin, ?_, ?_⟩
      · rw [CARD_1.th27]; exact NAT_1.th2 (card_finite_isNatural hAfin)
      · rw [CARD_1.th27, real_sub_zero (XREAL_0.natural_isReal (card_finite_isNatural hAfin))]
      · have hAE : (∅ : TarskiSet.{u}) ∪ A = A := by
          apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
          exact ⟨fun h => h.elim (fun h0 => absurd h0 (XBOOLE_0.empty_iff x).mp) id, Or.inr⟩
        rw [hAE]; exact hSpan
    · intro v B' hvB hB'B ih hsub'
      have hB'sub : B' ⊆ B := fun x hx => hsub' x ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hx))
      have hB'fin : FINSET_1.isFinite B' := FINSET_1.th1 hB'sub hBfin
      by_cases hvInB' : v ∈ B'
      · have heq : B' ∪ TARSKI.singleton v = B' := by
          apply TARSKI.extensionality; intro x
          rw [XBOOLE_0.def3, TARSKI.def1]
          exact ⟨fun h => h.elim id (fun hx => hx ▸ hvInB'), Or.inl⟩
        rw [heq]; exact ih hB'sub
      · rcases ih hB'sub with ⟨_, C', hC'A, hC'fin, hC'card, hC'span⟩
        have hvV : v ∈ V.carrier := hBsub v hvB
        have hvInSpan : v ∈ (RLVECT_3.Lin hV (C' ∪ B')).carrier := by
          rw [XBOOLE_0.union_comm, hC'span]; exact hvV
        have hB'v_ind : RLVECT_3.isLinearlyIndependent V (B' ∪ TARSKI.singleton v) :=
          RLVECT_3.th5 hsub' hBind
        have hvNotB' : v ∉ (RLVECT_3.Lin hV B').carrier := by
          have hdiff : B' = (B' ∪ TARSKI.singleton v) \ TARSKI.singleton v := by
            apply TARSKI.extensionality; intro x
            rw [XBOOLE_0.def5, XBOOLE_0.def3, TARSKI.def1]
            exact ⟨fun hx => ⟨Or.inl hx, fun hxv => hvInB' (hxv ▸ hx)⟩,
              fun ⟨hx, hne⟩ => hx.elim id (fun hxv => absurd hxv hne)⟩
          exact th17 hV (fun x hx => hBsub x (hsub' x hx)) hB'v_ind
            ((XBOOLE_0.def3 _ _ v).mpr (Or.inr ((TARSKI.def1 v v).mpr rfl))) hdiff
        rcases th21 hV (fun x hx => hAsub x (hC'A x hx)) (fun x hx => hBsub x (hB'sub x hx))
            hvInSpan hvNotB' with ⟨w, hwC', hwEx⟩
        let C := C' \ TARSKI.singleton w
        have hCA : C ⊆ A := fun x hx => hC'A x ((XBOOLE_0.def5 _ _ x).mp hx).1
        have hCfin : FINSET_1.isFinite C := FINSET_1.th4 hC'fin
        have hCw : TARSKI.singleton w ⊆ C' := fun x hx => by rw [(TARSKI.def1 w x).mp hx]; exact hwC'
        have hSingCard : CARD_1.card (TARSKI.singleton w) = FUNCT_3.one := by
          have hEq : TARSKI.singleton w = (∅ : TarskiSet.{u}) ∪ TARSKI.singleton w := by
            apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
            exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (XBOOLE_0.empty_iff x).mp) id⟩
          rw [hEq, CARD_2.th41 FINSET_1.empty_isFinite (XBOOLE_0.empty_iff w).mp,
              CARD_1.th27, XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex one_isReal)]
          have h27 := (XCMPLX_1.th27 (XREAL_0.real_isComplex one_isReal) (XREAL_0.real_isComplex zero_isReal)).symm
          rw [real_sub_zero one_isReal] at h27
          exact h27
        have hCcard : CARD_1.card C = CARD_1.card C' -ᶜ FUNCT_3.one := by
          rw [CARD_2.th44 hC'fin (FINSET_1.singleton_isFinite w) hCw, hSingCard]
        have hB'vCard : CARD_1.card (B' ∪ TARSKI.singleton v) = CARD_1.card B' +ᶜ FUNCT_3.one :=
          CARD_2.th41 hB'fin hvInB'
        have hCardEq : CARD_1.card C = CARD_1.card A -ᶜ CARD_1.card (B' ∪ TARSKI.singleton v) := by
          rw [hCcard, hC'card, hB'vCard]
          have hA_c := XREAL_0.real_isComplex (XREAL_0.natural_isReal (card_finite_isNatural hAfin))
          have hB'_c := XREAL_0.real_isComplex (XREAL_0.natural_isReal (card_finite_isNatural hB'fin))
          have h1_c := XREAL_0.real_isComplex one_isReal
          exact (XCMPLX_1.th36 hA_c hB'_c h1_c).symm
        have hB'vLe : CARD_1.card (B' ∪ TARSKI.singleton v) ≤ᵉ CARD_1.card A := by
          have hAdd : CARD_1.card (B' ∪ TARSKI.singleton v) +ᶜ CARD_1.card C = CARD_1.card A := by
            have hA_c := XREAL_0.real_isComplex (XREAL_0.natural_isReal (card_finite_isNatural hAfin))
            have hBv_c := XREAL_0.real_isComplex (XREAL_0.natural_isReal (card_finite_isNatural (FINSET_1.th2 hB'fin (FINSET_1.singleton_isFinite v))))
            have hC_c := XREAL_0.real_isComplex (XREAL_0.natural_isReal (card_finite_isNatural hCfin))
            rw [XCMPLX_0.add_comm hBv_c hC_c, hCardEq]
            exact (XCMPLX_1.th27 hA_c hBv_c).symm
          rw [← hAdd]
          exact NAT_1.th11
            (card_finite_isNatural (FINSET_1.th2 hB'fin (FINSET_1.singleton_isFinite v)))
            (card_finite_isNatural hCfin)
        have hSpanNew : RLVECT_3.Lin hV ((B' ∪ TARSKI.singleton v) ∪ C) = V := by
          have hsubEx : ((C' ∪ B') \ TARSKI.singleton w) ∪ TARSKI.singleton v ⊆ (B' ∪ TARSKI.singleton v) ∪ C := by
            intro x hx
            rcases (XBOOLE_0.def3 _ _ x).mp hx with h1 | h2
            · rcases (XBOOLE_0.def5 _ _ x).mp h1 with ⟨hxCB, hxw⟩
              rcases (XBOOLE_0.def3 _ _ x).mp hxCB with hxC' | hxB'
              · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inr ((XBOOLE_0.def5 _ _ x).mpr ⟨hxC', hxw⟩))
              · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hxB')))
            · exact (XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inr h2)))
          have hwInNew : w ∈ (RLVECT_3.Lin hV ((B' ∪ TARSKI.singleton v) ∪ C)).carrier :=
            (RLVECT_3.th20 hV hsubEx).2.1 w hwEx
          have hUsub : (B' ∪ TARSKI.singleton v) ∪ C ⊆ V.carrier := fun x hx =>
            ((XBOOLE_0.def3 _ _ x).mp hx).elim
              (fun h1 => hBsub x (hsub' x h1)) (fun h2 => hAsub x (hCA x h2))
          have hB'C'_sub : B' ∪ C' ⊆ (RLVECT_3.Lin hV ((B' ∪ TARSKI.singleton v) ∪ C)).carrier := by
            intro x hx
            rcases (XBOOLE_0.def3 _ _ x).mp hx with hxB' | hxC'
            · exact RLVECT_3.th15 hV hUsub ((XBOOLE_0.def3 _ _ x).mpr (Or.inl ((XBOOLE_0.def3 _ _ x).mpr (Or.inl hxB'))))
            · by_cases hxw : x = w
              · exact hxw ▸ hwInNew
              · exact RLVECT_3.th15 hV hUsub ((XBOOLE_0.def3 _ _ x).mpr (Or.inr
                  ((XBOOLE_0.def5 _ _ x).mpr ⟨hxC', fun h => hxw ((TARSKI.def1 w x).mp h)⟩)))
          have hLe := th19 hV (RLVECT_3.Lin_isSubspace hV ((B' ∪ TARSKI.singleton v) ∪ C)) hB'C'_sub
          rw [hC'span] at hLe
          exact RLSUB_1.th26 (RLVECT_3.Lin_isSubspace hV _) hLe
        exact ⟨hB'vLe, C, hCA, hCfin, hCardEq, hSpanNew⟩
  exact hP (fun _ h => h)

-- ============================================================================
-- Section 3: Finite-Dimensionality & Dimension (Def1 - Def3 & Th23 - Th41)
-- ============================================================================

/-- Mizar `RLVECT_5:def 1`: `V` is `finite-dimensional` iff it has a finite basis. -/
def isFiniteDimensional {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) : Prop :=
  ∃ A, FINSET_1.isFinite A ∧ RLVECT_3.isBasis hV A

/-- Helper: every infinite set contains a finite subset of any given natural cardinality `n`. -/
private theorem infinite_has_finite_subset_of_card {I : TarskiSet.{u}}
    (hInf : ¬ FINSET_1.isFinite I) :
    ∀ n, ORDINAL1.isNatural n → ∃ B, B ⊆ I ∧ FINSET_1.isFinite B ∧ CARD_1.card B = n := by
  intro n hn
  apply NAT_1.sch_NatInd (fun k => ∃ B, B ⊆ I ∧ FINSET_1.isFinite B ∧ CARD_1.card B = k) _ _ n hn
  · exact ⟨∅, fun _ h => absurd h (XBOOLE_0.empty_iff _).mp, FINSET_1.empty_isFinite, CARD_1.th27⟩
  · rintro k _ ⟨B, hBI, hBfin, hBcard⟩
    have hne : I \ B ≠ ∅ := by
      intro hemp
      have hIB : I ⊆ B := fun x hx => Classical.byContradiction fun hnot =>
        (XBOOLE_0.empty_iff x).mp (hemp ▸ (XBOOLE_0.def5 I B x).mpr ⟨hx, hnot⟩)
      exact hInf (FINSET_1.th1 hIB hBfin)
    rcases XBOOLE_0.th7 hne with ⟨x, hx⟩
    have ⟨hxI, hxnotB⟩ := (XBOOLE_0.def5 I B x).mp hx
    refine ⟨B ∪ TARSKI.singleton x, fun y hy =>
      ((XBOOLE_0.def3 _ _ y).mp hy).elim (hBI y) (fun h => by rw [(TARSKI.def1 x y).mp h]; exact hxI),
      FINSET_1.th2 hBfin (FINSET_1.singleton_isFinite x), ?_⟩
    rw [CARD_2.th41 hBfin hxnotB, hBcard]

/-- Mizar `RLVECT_5:23`: Every basis `I` of a finite-dimensional real linear space is finite. -/
theorem th23 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) {I : TarskiSet.{u}} (hI : RLVECT_3.isBasis hV I) :
    FINSET_1.isFinite I := by
  rcases hfd with ⟨A, hAfin, hAbasis⟩
  refine Classical.byContradiction fun hInf => ?_
  have hnA := card_finite_isNatural hAfin
  rcases infinite_has_finite_subset_of_card hInf (CARD_1.card A +ᶜ FUNCT_3.one)
      (NAT_1.add_isNatural hnA one_isNat) with ⟨B, hBI, hBfin, hBcard⟩
  have hBind : RLVECT_3.isLinearlyIndependent V B := RLVECT_3.th5 hBI hI.2.1
  have hBsub : B ⊆ V.carrier := fun x hx => hI.1 x (hBI x hx)
  have hLe := (th22 hV hAbasis.1 hBsub hAfin hBfin hAbasis.2.2 hBind).1
  rw [hBcard] at hLe
  have hlt : CARD_1.card A <ᵉ CARD_1.card A +ᶜ FUNCT_3.one :=
    (NAT_1.th13 hnA hnA).mpr (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hnA)))
  exact hlt.2 (nat_le_antisymm hnA (NAT_1.add_isNatural hnA one_isNat) hlt.1 hLe)

/-- Mizar `RLVECT_5:24`: Every linearly independent subset of a finite-dimensional space is finite. -/
theorem th24 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) {A : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V A) :
    FINSET_1.isFinite A := by
  rcases th2 hV hA hind with ⟨I, hI, hAI⟩
  exact FINSET_1.th1 hAI (th23 hV hfd hI)

/-- Mizar `RLVECT_5:25`: All bases of a finite-dimensional space have the same cardinality. -/
theorem th25 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) {A B : TarskiSet.{u}}
    (hA : RLVECT_3.isBasis hV A) (hB : RLVECT_3.isBasis hV B) :
    CARD_1.card A = CARD_1.card B := by
  have hAfin := th23 hV hfd hA
  have hBfin := th23 hV hfd hB
  exact nat_le_antisymm (card_finite_isNatural hAfin) (card_finite_isNatural hBfin)
    (th22 hV hB.1 hA.1 hBfin hAfin hB.2.2 hA.2.1).1
    (th22 hV hA.1 hB.1 hAfin hBfin hA.2.2 hB.2.1).1

/-- Mizar `RLVECT_5:26`: `(0).V` is finite-dimensional. -/
theorem th26 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    isFiniteDimensional (RLSUB_1.ZeroSubspace_isSubspace hV).1 := by
  refine ⟨∅, FINSET_1.empty_isFinite, fun _ h => absurd h (XBOOLE_0.empty_iff _).mp,
    RLVECT_3.th7 _, ?_⟩
  have h0 := RLSUB_1.ZeroSubspace_isSubspace hV
  rw [RLVECT_3.th16 h0.1]
  apply RLSUB_1.th30 (RLSUB_1.th27 (RLSUB_1.ZeroSubspace_isSubspace h0.1) h0) h0
  change TARSKI.singleton (RLSUB_1.ZeroSubspace hV).ZeroF = TARSKI.singleton V.ZeroF
  rw [h0.2.2.1]

/-- Mizar `RLVECT_5:27`: Every subspace `W` of a finite-dimensional space `V` is finite-dimensional. -/
theorem th27 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) (hW : RLSUB_1.isSubspace W V) :
    isFiniteDimensional hW.1 := by
  rcases RLVECT_3.th26 hW.1 (fun _ h => absurd h (XBOOLE_0.empty_iff _).mp) (RLVECT_3.th7 W) with
    ⟨A, hAbasis, _⟩
  rcases th16 hV hW hAbasis with ⟨I, hIbasis, hAI⟩
  exact ⟨A, FINSET_1.th1 hAI (th23 hV hfd hIbasis), hAbasis⟩

/-- Mizar `RLVECT_5:def 2`: Dimension `dim V` of a finite-dimensional real linear space `V`. -/
noncomputable def dim {V : RLVECT_1.RLSStruct.{u}} {hV : RLVECT_1.isRealLinearSpace V}
    (hfd : isFiniteDimensional hV) : TarskiSet.{u} :=
  CARD_1.card (Classical.choose hfd)

theorem dim_isNatural {V : RLVECT_1.RLSStruct.{u}} {hV : RLVECT_1.isRealLinearSpace V}
    (hfd : isFiniteDimensional hV) :
    ORDINAL1.isNatural (dim hfd) :=
  card_finite_isNatural (Classical.choose_spec hfd).1

theorem dim_eq_card_basis {V : RLVECT_1.RLSStruct.{u}} {hV : RLVECT_1.isRealLinearSpace V}
    (hfd : isFiniteDimensional hV) {I : TarskiSet.{u}} (hI : RLVECT_3.isBasis hV I) :
    dim hfd = CARD_1.card I :=
  th25 hV hfd (Classical.choose_spec hfd).2 hI

/-- Mizar `RLVECT_5:28`: For any subspace `W` of a finite-dimensional space `V`, `dim W ≤ dim V`. -/
theorem th28 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) (hW : RLSUB_1.isSubspace W V) :
    dim (th27 hV hfd hW) ≤ᵉ dim hfd := by
  have hB := (Classical.choose_spec (th27 hV hfd hW))
  rcases th16 hV hW hB.2 with ⟨I, hI, hBI⟩
  rw [dim_eq_card_basis hfd hI]
  exact card_le_of_sub hB.1 (th23 hV hfd hI) hBI

/-- Mizar `RLVECT_5:29`: For linearly independent `A ⊆ V`, `card A = dim Lin(A)`. -/
theorem th29 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) {A : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hind : RLVECT_3.isLinearlyIndependent V A) :
    CARD_1.card A = dim (th27 hV hfd (RLVECT_3.Lin_isSubspace hV A)) := by
  have hLinSub := RLVECT_3.Lin_isSubspace hV A
  have hALin : A ⊆ (RLVECT_3.Lin hV A).carrier := fun x hx => RLVECT_3.th15 hV hA hx
  have hBasis : RLVECT_3.isBasis hLinSub.1 A :=
    ⟨hALin, th15 hV hLinSub hALin hind, (th20 hV hLinSub hALin).symm⟩
  exact (dim_eq_card_basis (th27 hV hfd hLinSub) hBasis).symm

/-- Mizar `RLVECT_5:30`: `dim V = dim (Omega).V`. -/
theorem th30 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = dim (th27 hV hfd (RLSUB_1.th25 hV)) :=
  dim_eq_card_basis hfd (Classical.choose_spec (th27 hV hfd (RLSUB_1.th25 hV))).2

/-- Mizar `RLVECT_5:31`: For a subspace `W` of finite-dimensional `V`, `dim V = dim W ↔ V = W`. -/
theorem th31 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) (hW : RLSUB_1.isSubspace W V) :
    dim hfd = dim (th27 hV hfd hW) ↔ V = W := by
  constructor
  · intro hdim
    have hA := Classical.choose_spec (th27 hV hfd hW)
    rcases th16 hV hW hA.2 with ⟨I, hI, hAI⟩
    have hIfin := th23 hV hfd hI
    have hCardEq : CARD_1.card (Classical.choose (th27 hV hfd hW)) = CARD_1.card I := by
      rw [← dim_eq_card_basis hfd hI, hdim]; rfl
    have hAIeq : Classical.choose (th27 hV hfd hW) = I := by
      have hdiff0 : CARD_1.card (I \ Classical.choose (th27 hV hfd hW)) = ∅ := by
        rw [CARD_2.th44 hIfin hA.1 hAI, ← hCardEq,
            XCMPLX_1.th14 (XREAL_0.real_isComplex (XREAL_0.natural_isReal (card_finite_isNatural hA.1)))]
      have hemp : I \ Classical.choose (th27 hV hfd hW) = ∅ :=
        CARD_1.th26 ((CARD_1.th5 _ ∅).mpr (hdiff0.trans CARD_1.th27.symm))
      apply TARSKI.extensionality; intro x
      exact ⟨hAI x, fun hxI => Classical.byContradiction fun hnot =>
        (XBOOLE_0.empty_iff x).mp (hemp ▸ (XBOOLE_0.def5 _ _ x).mpr ⟨hxI, hnot⟩)⟩
    have hLin := th20 hV hW hA.2.1
    rw [hA.2.2.2, hAIeq, hI.2.2] at hLin
    exact hLin
  · rintro rfl
    exact th30 hV hfd

/-- Mizar `RLVECT_5:32`: `dim V = 0 ↔ V = (0).V`. -/
theorem th32 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = ∅ ↔ V = RLSUB_1.ZeroSubspace hV := by
  have h0 := RLSUB_1.ZeroSubspace_isSubspace hV
  have hdim0 : dim (th27 hV hfd h0) = ∅ := by
    have hB : RLVECT_3.isBasis h0.1 (∅ : TarskiSet.{u}) :=
      ⟨fun _ h => absurd h (XBOOLE_0.empty_iff _).mp, RLVECT_3.th7 _, by
        rw [RLVECT_3.th16 h0.1]
        apply RLSUB_1.th30 (RLSUB_1.th27 (RLSUB_1.ZeroSubspace_isSubspace h0.1) h0) h0
        change TARSKI.singleton (RLSUB_1.ZeroSubspace hV).ZeroF = TARSKI.singleton V.ZeroF
        rw [h0.2.2.1]⟩
    rw [dim_eq_card_basis (th27 hV hfd h0) hB, CARD_1.th27]
  rw [← hdim0, th31 hV hfd h0]

/-- Mizar `RLVECT_5:33`: `dim V = 1 ↔ ∃ v ∈ V, v ≠ 0.V ∧ V = Lin{v}`. -/
theorem th33 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = CARD_1.num1 ↔
      ∃ v, v ∈ V.carrier ∧ v ≠ STRUCT_0.zero V.toZeroStr ∧
        V = RLVECT_3.Lin hV (TARSKI.singleton v) := by
  constructor
  · intro h1
    rcases (CARD_2.th42 (Classical.choose hfd)).mp h1 with ⟨v, hvEq⟩
    have hB := (Classical.choose_spec hfd).2
    rw [hvEq] at hB
    have hvV : v ∈ V.carrier := hB.1 v ((TARSKI.def1 v v).mpr rfl)
    exact ⟨v, hvV, (RLVECT_3.th8 hV hvV).mp hB.2.1, hB.2.2.symm⟩
  · rintro ⟨v, hvV, hv0, hVeq⟩
    have hB : RLVECT_3.isBasis hV (TARSKI.singleton v) :=
      ⟨fun x hx => by rw [(TARSKI.def1 v x).mp hx]; exact hvV,
       (RLVECT_3.th8 hV hvV).mpr hv0, hVeq.symm⟩
    rw [dim_eq_card_basis hfd hB]
    exact (CARD_2.th42 (TARSKI.singleton v)).mpr ⟨v, rfl⟩

/-- Mizar `RLVECT_5:34`: `dim V = 2 ↔ ∃ u v ∈ V, u ≠ v ∧ {u, v} lin. ind. ∧ V = Lin{u, v}`. -/
theorem th34 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) :
    dim hfd = CARD_1.num2 ↔
      ∃ u v, u ∈ V.carrier ∧ v ∈ V.carrier ∧ u ≠ v ∧
        RLVECT_3.isLinearlyIndependent V (TARSKI.upair u v) ∧
        V = RLVECT_3.Lin hV (TARSKI.upair u v) := by
  constructor
  · intro h2
    rcases CARD_2.th60 h2 with ⟨u, v, huv, huvEq⟩
    have hB := (Classical.choose_spec hfd).2
    rw [huvEq] at hB
    exact ⟨u, v, hB.1 u ((TARSKI.def2 u v u).mpr (Or.inl rfl)),
      hB.1 v ((TARSKI.def2 u v v).mpr (Or.inr rfl)), huv, hB.2.1, hB.2.2.symm⟩
  · rintro ⟨u, v, hu, hv, huv, hind, hVeq⟩
    have hB : RLVECT_3.isBasis hV (TARSKI.upair u v) :=
      ⟨fun x hx => ((TARSKI.def2 u v x).mp hx).elim (fun h => h ▸ hu) (fun h => h ▸ hv),
       hind, hVeq.symm⟩
    rw [dim_eq_card_basis hfd hB]
    exact CARD_2.th57 huv

/-- Mizar `RLVECT_5:35`: Grassmann's formula: `dim(W1 + W2) + dim(W1 /\ W2) = dim W1 + dim W2`. -/
theorem th35 {V W1 W2 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV)
    (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    dim (th27 hV hfd (RLSUB_2.subAdd_isSubspace hV h1 h2)) +ᶜ
      dim (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2)) =
    dim (th27 hV hfd h1) +ᶜ dim (th27 hV hfd h2) := by
  let Wm := RLSUB_2.subMeet hV h1 h2
  let Wa := RLSUB_2.subAdd hV h1 h2
  have hWmV := RLSUB_2.subMeet_isSubspace hV h1 h2
  have hWaV := RLSUB_2.subAdd_isSubspace hV h1 h2
  have ⟨hWm1, hWm2⟩ := RLSUB_2.th16 hV h1 h2
  have ⟨h1Wa, h2Wa⟩ := RLSUB_2.th7 hV h1 h2
  -- Start with a finite basis `I` of `W1 / W2` and extend to bases `I1` of `W1` and `I2` of `W2`.
  rcases th27 hV hfd hWmV with ⟨I, hIfin, hIbasis⟩
  rcases th16 h1.1 hWm1 hIbasis with ⟨I1, hI1basis, hII1⟩
  rcases th16 h2.1 hWm2 hIbasis with ⟨I2, hI2basis, hII2⟩
  have hI1fin := th23 h1.1 (th27 hV hfd h1) hI1basis
  have hI2fin := th23 h2.1 (th27 hV hfd h2) hI2basis
  -- Show `I1 ∩ I2 = I`:
  have hInter : I1 ∩ I2 = I := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hx1, hx2⟩ => Classical.byContradiction fun hxnotI => ?_, fun hxI => ⟨hII1 x hxI, hII2 x hxI⟩⟩
    have hxWm : x ∈ Wm.carrier := (RLSUB_2.th3 hV h1 h2).mpr ⟨hI1basis.1 x hx1, hI2basis.1 x hx2⟩
    have hxInLinI : x ∈ (RLVECT_3.Lin h1.1 I).carrier := by
      rw [th20 h1.1 hWm1 hIbasis.1, hIbasis.2.2]; exact hxWm
    have hIsub : I ⊆ I1 \ TARSKI.singleton x := fun y hy =>
      (XBOOLE_0.def5 _ _ y).mpr ⟨hII1 y hy, fun hyx => hxnotI (((TARSKI.def1 x y).mp hyx) ▸ hy)⟩
    have hxIn : x ∈ (RLVECT_3.Lin h1.1 (I1 \ TARSKI.singleton x)).carrier :=
      (RLVECT_3.th20 h1.1 hIsub).2.1 x hxInLinI
    exact th17 h1.1 hI1basis.1 hI1basis.2.1 hx1 rfl hxIn
  -- Show `I1 ∪ I2` is a basis of `W1 + W2`:
  have hUsubWa : I1 ∪ I2 ⊆ Wa.carrier := fun x hx =>
    ((XBOOLE_0.def3 I1 I2 x).mp hx).elim
      (fun h => h1Wa.2.1 x (hI1basis.1 x h)) (fun h => h2Wa.2.1 x (hI2basis.1 x h))
  have hUsubV : I1 ∪ I2 ⊆ V.carrier := fun x hx => hWaV.2.1 x (hUsubWa x hx)
  have hUspanV : RLVECT_3.Lin hV (I1 ∪ I2) = Wa := by
    have hL1 : RLVECT_3.Lin hV I1 = W1 := (th20 hV h1 hI1basis.1).trans hI1basis.2.2
    have hL2 : RLVECT_3.Lin hV I2 = W2 := (th20 hV h2 hI2basis.1).trans hI2basis.2.2
    rw [RLVECT_3.th22 hV (fun x hx => h1.2.1 x (hI1basis.1 x hx)) (fun x hx => h2.2.1 x (hI2basis.1 x hx))]
    apply RLSUB_1.th30 (RLSUB_2.subAdd_isSubspace hV (RLVECT_3.Lin_isSubspace hV I1) (RLVECT_3.Lin_isSubspace hV I2)) hWaV
    apply TARSKI.extensionality; intro x
    rw [RLSUB_2.th1 hV (RLVECT_3.Lin_isSubspace hV I1) (RLVECT_3.Lin_isSubspace hV I2),
        RLSUB_2.th1 hV h1 h2, hL1, hL2]
  have hUindV : RLVECT_3.isLinearlyIndependent V (I1 ∪ I2) := by
    intro L hL hSum0
    -- Split `L = L1 + L2` where `L1` is supported on `I1` and `L2` is supported on `I2 \ I`.
    classical
    let G1 : TarskiSet.{u} → TarskiSet.{u} := fun x => if x ∈ I1 then FUNCT_1.apply L x else ∅
    have hG1 : ∀ x, x ∈ V.carrier → G1 x ∈ NUMBERS.REAL := by
      intro x hx; dsimp only [G1]
      by_cases hx1 : x ∈ I1
      · rw [ite_eq_left hx1]; exact FUNCT_2.th5 hL.1.1 REAL_ne_empty hx
      · rw [ite_eq_right hx1]; exact zero_mem_REAL
    rcases FUNCT_2.sch_Lambda1 V.carrier NUMBERS.REAL G1 hG1 with ⟨L1, hL1fn, hL1app⟩
    have hL1 : RLVECT_2.isLinearCombination V.toZeroStr L1 := by
      rcases hL.1.2 with ⟨T, hT, hT0⟩
      refine ⟨hL1fn, T, hT, fun x hxV hxT => ?_⟩
      rw [hL1app x hxV]; dsimp only [G1]
      by_cases hx1 : x ∈ I1
      · rw [ite_eq_left hx1]; exact hT0 x hxV hxT
      · rw [ite_eq_right hx1]
    have hL1sub : RLVECT_2.Carrier V.toOneSorted L1 ⊆ I1 := by
      intro x hx
      rcases (RLVECT_2.mem_Carrier_iff).mp hx with ⟨hxV, hne⟩
      rw [hL1app x hxV] at hne; dsimp only [G1] at hne
      exact Classical.byContradiction fun hnot => by rw [ite_eq_right hnot] at hne; exact hne rfl
    let L2 := RLVECT_2.lcSub V.toOneSorted L L1
    have hL2 := RLVECT_2.lcSub_isLinearCombination hL.1 hL1
    have hL2sub : RLVECT_2.Carrier V.toOneSorted L2 ⊆ I2 \ I := by
      intro x hx
      have hxV := RLVECT_2.Carrier_subset V.toOneSorted L2 x hx
      have hne := ((RLVECT_2.mem_Carrier_iff).mp hx).2
      have hnot1 : x ∉ I1 := fun hx1 => by
        have h0 : FUNCT_1.apply L2 x = ∅ := by
          rw [RLVECT_2.th54 hL.1 hL1 hxV, hL1app x hxV]; dsimp only [G1]; rw [ite_eq_left hx1]
          exact XCMPLX_1.th14 (XREAL_0.real_isComplex (lc_apply_isReal hL.1 hxV))
        exact hne h0
      have hxL : x ∈ RLVECT_2.Carrier V.toOneSorted L := by
        rcases (XBOOLE_0.def3 _ _ x).mp (RLVECT_2.th55 hL.1 hL1 x hx) with h | h
        · exact h
        · exact absurd (hL1sub x h) hnot1
      have hx2 : x ∈ I2 := ((XBOOLE_0.def3 I1 I2 x).mp (hL.2 x hxL)).elim (fun h => absurd h hnot1) id
      exact (XBOOLE_0.def5 I2 I x).mpr ⟨hx2, fun hxI => hnot1 (hII1 x hxI)⟩
    -- `Sum(L2) = -Sum(L1) ∈ W1 ∩ W2 = Lin(I)`
    have hSumL2_inW1 : RLVECT_2.SumLC V L2 ∈ W1.carrier := by
      have h1_in : RLVECT_2.SumLC V L1 ∈ W1.carrier := by
        have hIn : RLVECT_2.SumLC V L1 ∈ (RLVECT_3.Lin hV I1).carrier :=
          (RLVECT_3.th14 hV).mpr ⟨L1, ⟨hL1, hL1sub⟩, rfl⟩
        rw [th20 hV h1 hI1basis.1, hI1basis.2.2] at hIn; exact hIn
      have heq : RLVECT_2.SumLC V L2 = ALGSTR_0.neg V.toAddLoopStr (RLVECT_2.SumLC V L1) := by
        rw [RLVECT_3.th4 hV hL.1 hL1, hSum0]
        unfold ALGSTR_0.sub
        rw [hV.2.1 _ _ (mem_elem (zero_mem hV)) (ALGSTR_0.neg_isElement V.toAddLoopStr _),
            hV.2.2.2.1 _ (ALGSTR_0.neg_isElement V.toAddLoopStr _)]
      rw [heq]; exact RLSUB_1.th22 hV h1 h1_in
    have hSumL2_inW2 : RLVECT_2.SumLC V L2 ∈ W2.carrier := by
      have hIn : RLVECT_2.SumLC V L2 ∈ (RLVECT_3.Lin hV I2).carrier :=
        (RLVECT_3.th14 hV).mpr ⟨L2, ⟨hL2, fun x hx => ((XBOOLE_0.def5 _ _ x).mp (hL2sub x hx)).1⟩, rfl⟩
      rw [th20 hV h2 hI2basis.1, hI2basis.2.2] at hIn; exact hIn
    have hSumL2_inLinI : RLVECT_2.SumLC V L2 ∈ (RLVECT_3.Lin hV I).carrier := by
      rw [th20 hV hWmV hIbasis.1, hIbasis.2.2]
      exact (RLSUB_2.th3 hV h1 h2).mpr ⟨hSumL2_inW1, hSumL2_inW2⟩
    rcases (RLVECT_3.th14 hV).mp hSumL2_inLinI with ⟨LI, hLI, hSumEq⟩
    -- Both `L2` and `LI` are supported on `I2` (which is lin. ind. in `V`), so `L2 = LI`!
    have hI2indV : RLVECT_3.isLinearlyIndependent V I2 := th14 hV h2 hI2basis.1 hI2basis.2.1
    have hL2_eq_LI : L2 = LI := th1 hV hI2indV
      ⟨hL2, fun x hx => ((XBOOLE_0.def5 _ _ x).mp (hL2sub x hx)).1⟩
      ⟨hLI.1, fun x hx => hII2 x (hLI.2 x hx)⟩ hSumEq
    -- Since `Carrier(L2) ⊆ I2 \ I` and `Carrier(LI) ⊆ I`, `Carrier(L2) = ∅`!
    have hCL2_empty : RLVECT_2.Carrier V.toOneSorted L2 = ∅ := by
      apply TARSKI.extensionality; intro x
      refine ⟨fun hx => ?_, fun hx => absurd hx (XBOOLE_0.empty_iff x).mp⟩
      have hnotI := ((XBOOLE_0.def5 I2 I x).mp (hL2sub x hx)).2
      rw [hL2_eq_LI] at hx
      exact absurd (hLI.2 x hx) hnotI
    have hL2_zero : L2 = RLVECT_2.ZeroLC V.toOneSorted :=
      RLVECT_2.th23 ⟨hL2, hCL2_empty ▸ fun _ h => h⟩
    have hL_eq_L1 : L = L1 := by
      apply RLVECT_2.lc_ext hL.1 hL1; intro x hx
      have h0 : FUNCT_1.apply L2 x = ∅ := by rw [hL2_zero]; exact RLVECT_2.th20 hx
      rw [RLVECT_2.th54 hL.1 hL1 hx] at h0
      exact (real_sub_eq_zero_iff (lc_apply_isReal hL.1 hx) (lc_apply_isReal hL1 hx)).mp h0
    have hI1indV : RLVECT_3.isLinearlyIndependent V I1 := th14 hV h1 hI1basis.1 hI1basis.2.1
    rw [hL_eq_L1] at hSum0 ⊢
    exact hI1indV L1 ⟨hL1, hL1sub⟩ hSum0
  have hUbasisWa : RLVECT_3.isBasis hWaV.1 (I1 ∪ I2) :=
    ⟨hUsubWa, th15 hV hWaV hUsubWa hUindV, by rw [← th20 hV hWaV hUsubWa, hUspanV]⟩
  -- Compute cardinalities via `CARD_2.th45`: `card(I1 ∪ I2) = card I1 + card I2 - card(I1 ∩ I2)`!
  rw [dim_eq_card_basis (th27 hV hfd hWaV) hUbasisWa,
      dim_eq_card_basis (th27 hV hfd hWmV) hIbasis,
      dim_eq_card_basis (th27 hV hfd h1) hI1basis,
      dim_eq_card_basis (th27 hV hfd h2) hI2basis,
      CARD_2.th45 hI1fin hI2fin, hInter]
  exact (XCMPLX_1.th27
    (XREAL_0.real_isComplex (XREAL_0.add_isReal (XREAL_0.natural_isReal (card_finite_isNatural hI1fin))
      (XREAL_0.natural_isReal (card_finite_isNatural hI2fin))))
    (XREAL_0.real_isComplex (XREAL_0.natural_isReal (card_finite_isNatural hIfin)))).symm

/-- Mizar `RLVECT_5:36`: `dim(W1 /\ W2) ≥ dim W1 + dim W2 - dim V`. -/
theorem th36 {V W1 W2 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV)
    (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    (dim (th27 hV hfd h1) +ᶜ dim (th27 hV hfd h2)) -ᶜ dim hfd ≤ᵉ
      dim (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2)) := by
  have hG := th35 hV hfd h1 h2
  have hLe := th28 hV hfd (RLSUB_2.subAdd_isSubspace hV h1 h2)
  have hA := XREAL_0.natural_isReal (dim_isNatural (th27 hV hfd (RLSUB_2.subAdd_isSubspace hV h1 h2)))
  have hM := XREAL_0.natural_isReal (dim_isNatural (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2)))
  have hV_r := XREAL_0.natural_isReal (dim_isNatural hfd)
  rw [← hG]
  have hStep : (dim (th27 hV hfd (RLSUB_2.subAdd_isSubspace hV h1 h2)) +ᶜ
      dim (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2))) -ᶜ dim hfd ≤ᵉ
      (dim hfd +ᶜ dim (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2))) -ᶜ dim hfd := by
    have h1' := (XREAL_1.th6 hA hV_r hM).mp hLe
    exact (XREAL_1.th9 (XREAL_0.add_isReal hA hM) (XREAL_0.add_isReal hV_r hM) hV_r).mp h1'
  have hSimp : (dim hfd +ᶜ dim (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2))) -ᶜ dim hfd =
      dim (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2)) := by
    rw [XCMPLX_0.add_comm (XREAL_0.real_isComplex hV_r) (XREAL_0.real_isComplex hM)]
    exact (XCMPLX_1.th26 (XREAL_0.real_isComplex hM) (XREAL_0.real_isComplex hV_r)).symm
  rw [hSimp] at hStep
  exact hStep

/-- Mizar `RLVECT_5:37`: If `V` is the direct sum of `W1, W2`, then `dim V = dim W1 + dim W2`. -/
theorem th37 {V W1 W2 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV)
    (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : RLSUB_2.isTheDirectSumOf hV h1 h2) :
    dim hfd = dim (th27 hV hfd h1) +ᶜ dim (th27 hV hfd h2) := by
  have hG := th35 hV hfd h1 h2
  have hAddDim : dim (th27 hV hfd (RLSUB_2.subAdd_isSubspace hV h1 h2)) = dim hfd := by
    have h := (th31 hV hfd (RLSUB_2.subAdd_isSubspace hV h1 h2)).mpr hds.1.symm
    exact h.symm
  have hMeetDim : dim (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2)) = ∅ := by
    have hMsub := RLSUB_2.subMeet_isSubspace hV h1 h2
    have hMeet0 : RLSUB_2.subMeet hV h1 h2 = RLSUB_1.ZeroSubspace hV := hds.2
    have hB : RLVECT_3.isBasis hMsub.1 (∅ : TarskiSet.{u}) := by
      refine ⟨fun _ h => absurd h (XBOOLE_0.empty_iff _).mp, RLVECT_3.th7 _, ?_⟩
      rw [RLVECT_3.th16 hMsub.1]
      apply RLSUB_1.th30 (RLSUB_1.th27 (RLSUB_1.ZeroSubspace_isSubspace hMsub.1) hMsub) hMsub
      have hc0 : (RLSUB_2.subMeet hV h1 h2).carrier = TARSKI.singleton V.ZeroF := by
        rw [hMeet0]; rfl
      change TARSKI.singleton (RLSUB_2.subMeet hV h1 h2).ZeroF = (RLSUB_2.subMeet hV h1 h2).carrier
      rw [hc0, hMsub.2.2.1]
    rw [dim_eq_card_basis (th27 hV hfd (RLSUB_2.subMeet_isSubspace hV h1 h2)) hB, CARD_1.th27]
  rw [hAddDim, hMeetDim, real_add_zero (XREAL_0.natural_isReal (dim_isNatural hfd))] at hG
  exact hG

/-- Helper: every finite set `I` of cardinality `≥ n` has a subset `B ⊆ I` of cardinality `n`. -/
private theorem finite_subset_of_card {I n : TarskiSet.{u}}
    (hIfin : FINSET_1.isFinite I) (hn : ORDINAL1.isNatural n) (hle : n ≤ᵉ CARD_1.card I) :
    ∃ B, B ⊆ I ∧ FINSET_1.isFinite B ∧ CARD_1.card B = n := by
  let P : TarskiSet.{u} → Prop := fun k =>
    k ≤ᵉ CARD_1.card I → ∃ B, B ⊆ I ∧ FINSET_1.isFinite B ∧ CARD_1.card B = k
  have hP : P n := by
    apply NAT_1.sch_NatInd P _ _ n hn
    · intro _; exact ⟨∅, fun _ h => absurd h (XBOOLE_0.empty_iff _).mp, FINSET_1.empty_isFinite, CARD_1.th27⟩
    · intro k hk ih hk1le
      have hk_le : k ≤ᵉ CARD_1.card I :=
        nat_le_trans hk (NAT_1.add_isNatural hk one_isNat) (card_finite_isNatural hIfin)
          (NAT_1.th11 hk one_isNat) hk1le
      rcases ih hk_le with ⟨B, hBI, hBfin, hBcard⟩
      have hne : I \ B ≠ ∅ := by
        intro hemp
        have hIB : I ⊆ B := fun x hx => Classical.byContradiction fun hnot =>
          (XBOOLE_0.empty_iff x).mp (hemp ▸ (XBOOLE_0.def5 I B x).mpr ⟨hx, hnot⟩)
        have hCeq : CARD_1.card I = k :=
          nat_le_antisymm (card_finite_isNatural hIfin) hk
            (hBcard ▸ card_le_of_sub hIfin hBfin hIB) hk_le
        rw [hCeq] at hk1le
        have hlt : k <ᵉ k +ᶜ FUNCT_3.one :=
          (NAT_1.th13 hk hk).mpr (XXREAL_0.le_refl (XREAL_0.real_isExtReal (XREAL_0.natural_isReal hk)))
        exact hlt.2 (nat_le_antisymm hk (NAT_1.add_isNatural hk one_isNat) hlt.1 hk1le)
      rcases XBOOLE_0.th7 hne with ⟨x, hx⟩
      have ⟨hxI, hxnotB⟩ := (XBOOLE_0.def5 I B x).mp hx
      refine ⟨B ∪ TARSKI.singleton x, fun y hy =>
        ((XBOOLE_0.def3 _ _ y).mp hy).elim (hBI y) (fun h => by rw [(TARSKI.def1 x y).mp h]; exact hxI),
        FINSET_1.th2 hBfin (FINSET_1.singleton_isFinite x), ?_⟩
      rw [CARD_2.th41 hBfin hxnotB, hBcard]
  exact hP hle

/-- Mizar `RLVECT_5:38`: `n ≤ dim V ↔ ∃ W subspace of V, dim W = n`. -/
theorem th38 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n ≤ᵉ dim hfd ↔ ∃ W, ∃ hW : RLSUB_1.isSubspace W V, dim (th27 hV hfd hW) = n := by
  constructor
  · intro hle
    have hI := Classical.choose_spec hfd
    rcases finite_subset_of_card hI.1 hn hle with ⟨B, hBI, _, hBcard⟩
    have hBsub : B ⊆ V.carrier := fun x hx => hI.2.1 x (hBI x hx)
    have hBind : RLVECT_3.isLinearlyIndependent V B := RLVECT_3.th5 hBI hI.2.2.1
    exact ⟨RLVECT_3.Lin hV B, RLVECT_3.Lin_isSubspace hV B,
      (th29 hV hfd hBsub hBind).symm.trans hBcard⟩
  · rintro ⟨_, hW, rfl⟩
    exact th28 hV hfd hW

/-- Mizar `RLVECT_5:def 3`: `n Subspaces_of V`, the set of carriers of `n`-dimensional subspaces of `V`. -/
noncomputable def nSubspacesOf {V : RLVECT_1.RLSStruct.{u}} {hV : RLVECT_1.isRealLinearSpace V}
    (hfd : isFiniteDimensional hV) (n : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (RLSUB_2.Subspaces V)
    (fun A => ∃ W, ∃ hW : RLSUB_1.isSubspace W V, W.carrier = A ∧ dim (th27 hV hfd hW) = n))

theorem nSubspacesOf_mem {V : RLVECT_1.RLSStruct.{u}} {hV : RLVECT_1.isRealLinearSpace V}
    (hfd : isFiniteDimensional hV) {n A : TarskiSet.{u}} :
    A ∈ nSubspacesOf hfd n ↔
      ∃ W, ∃ hW : RLSUB_1.isSubspace W V, W.carrier = A ∧ dim (th27 hV hfd hW) = n := by
  unfold nSubspacesOf
  rw [Classical.choose_spec (XBOOLE_0.sch_separation (RLSUB_2.Subspaces V) _)]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨W, hW, hcar, hdim⟩ =>
    ⟨RLSUB_2.Subspaces_mem.mpr ⟨W, hW, hcar⟩, W, hW, hcar, hdim⟩⟩

/-- Mizar `RLVECT_5:39`: `n ≤ dim V → n Subspaces_of V ≠ ∅`. -/
theorem th39 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hle : n ≤ᵉ dim hfd) :
    nSubspacesOf hfd n ≠ ∅ := by
  rcases (th38 hV hfd hn).mp hle with ⟨W, hW, hdim⟩
  intro hemp
  exact (XBOOLE_0.empty_iff W.carrier).mp (hemp ▸ (nSubspacesOf_mem hfd).mpr ⟨W, hW, rfl, hdim⟩)

/-- Mizar `RLVECT_5:40`: `dim V < n → n Subspaces_of V = ∅`. -/
theorem th40 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n)
    (hlt : dim hfd <ᵉ n) :
    nSubspacesOf hfd n = ∅ := by
  apply TARSKI.extensionality; intro A
  refine ⟨fun hA => ?_, fun h => absurd h (XBOOLE_0.empty_iff A).mp⟩
  rcases (nSubspacesOf_mem hfd).mp hA with ⟨_, hW, _, hdim⟩
  have hle : n ≤ᵉ dim hfd := hdim ▸ th28 hV hfd hW
  exact False.elim (hlt.2 (nat_le_antisymm (dim_isNatural hfd) hn hlt.1 hle))

/-- Mizar `RLVECT_5:41`: For a subspace `W` of `V`, `n Subspaces_of W ⊆ n Subspaces_of V`. -/
theorem th41 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hfd : isFiniteDimensional hV) (hW : RLSUB_1.isSubspace W V) (n : TarskiSet.{u}) :
    nSubspacesOf (th27 hV hfd hW) n ⊆ nSubspacesOf hfd n := by
  intro A hA
  rcases (nSubspacesOf_mem (th27 hV hfd hW)).mp hA with ⟨W1, hW1W, hcar, hdim⟩
  have hW1V : RLSUB_1.isSubspace W1 V := RLSUB_1.th27 hW1W hW
  refine (nSubspacesOf_mem hfd).mpr ⟨W1, hW1V, hcar, ?_⟩
  rw [← hdim]

end RLVECT_5

