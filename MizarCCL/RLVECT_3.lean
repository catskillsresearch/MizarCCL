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
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.ARYTM_0
public import MizarCCL.ORDERS_1
public import MizarCCL.SETWISEO
public import MizarCCL.SETWOP_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.RLSUB_2
public import MizarCCL.RLVECT_2

/-!
# RLVECT_3 — Basis of Real Linear Space

Faithful translation of Mizar MML `RLVECT_3` (Wojciech A. Trybulec).
Covers linearity of `SumLC` (`th1`–`th4`), linear independence (`Def1`, `th5`–`th13`),
linear span `Lin(A)` (`Def2`, `th14`–`th23`), basis extension and extraction via Zorn's
lemma (`th24`–`th25`), bases (`Def3`, `th26`–`th27`), and auxiliary theorems (`th28`–`th34`).
-/

@[expose] public section

namespace RLVECT_3

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg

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

private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal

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

private theorem add_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.add_isElement V.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem smul_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ V.carrier) :
    RLVECT_1.smul V a x ∈ V.carrier :=
  FUNCT_2.th5 V.Mult_isFunctionOf hV.1 (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 a).mp ha, hx⟩)

private theorem lc_apply_isReal {V : STRUCT_0.ZeroStr.{u}} {L v : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V L) (hv : v ∈ V.carrier) :
    XREAL_0.isReal (FUNCT_1.apply L v) :=
  (XREAL_0.def1 _).mpr (FUNCT_2.th5 hL.1 REAL_ne_empty hv)

private theorem addF_comm {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    BINOP_1.isCommutative V.addF V.carrier :=
  fun x y hx hy => hV.2.1 x y hx hy

private theorem addF_assoc {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    BINOP_1.isAssociative V.addF V.carrier :=
  fun x y z hx hy hz => (hV.2.2.1 x y z hx hy hz).symm

private theorem addF_unity {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    BINOP_1.is_a_unity_wrt (STRUCT_0.zero V.toZeroStr) V.addF V.carrier :=
  ⟨fun x hx => (hV.2.1 (STRUCT_0.zero V.toZeroStr) x V.zeroF_elem hx).trans (hV.2.2.2.1 x hx),
   fun x hx => hV.2.2.2.1 x hx⟩

private theorem addF_hasUnity {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    SETWISEO.isHavingAUnity V.addF V.carrier :=
  ⟨STRUCT_0.zero V.toZeroStr, V.zeroF_elem, addF_unity hV⟩

private theorem addF_theUnity {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    SETWISEO.unity V.addF V.carrier = STRUCT_0.zero V.toZeroStr :=
  BINOP_1.th10 (SETWISEO.unity_isElement (addF_hasUnity hV)) V.zeroF_elem
    (SETWISEO.unity_spec (addF_hasUnity hV)) (addF_unity hV)

private theorem lcTermFn_apply {V : RLVECT_1.RLSStruct.{u}} (L : TarskiSet.{u})
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    FUNCT_1.apply (RLVECT_2.lcTermFn V L) v = RLVECT_1.smul V (FUNCT_1.apply L v) v := by
  unfold RLVECT_2.lcTermFn
  exact (Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun w => RLVECT_1.smul V (FUNCT_1.apply L w) w))).2.2 v hv

private theorem lcTermFn_isFunctionOf {V : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) {L : TarskiSet.{u}}
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L) :
    FUNCT_2.isFunctionOf (RLVECT_2.lcTermFn V L) V.carrier V.carrier := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun w => RLVECT_1.smul V (FUNCT_1.apply L w) w))
  have hrel : RELSET_1.isRelationOf (RLVECT_2.lcTermFn V L) V.carrier V.carrier := by
    intro z hz
    rcases hfn.1 z hz with ⟨v, y, rfl⟩
    have hv : v ∈ V.carrier := hdom ▸ (RELAT_1.dom_iff _ v).mpr ⟨y, hz⟩
    have hy : y = RLVECT_1.smul V (FUNCT_1.apply L v) v :=
      (hfn.2 v y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hv))).trans (happ v hv)
    rw [hy]
    exact ZFMISC_1.th87.mpr ⟨hv, smul_mem hV (lc_apply_isReal hL hv) hv⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h hV.1⟩

private theorem mem_Fin_iff {X T : TarskiSet.{u}} :
    T ∈ FINSUB_1.Fin X ↔ T ⊆ X ∧ FINSET_1.isFinite T :=
  FINSUB_1.def5 X T

private theorem fold_empty {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L : TarskiSet.{u}} (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (he : (∅ : TarskiSet.{u}) ∈ FINSUB_1.Fin V.carrier) :
    SETWISEO.setwiseFold V.addF ∅ (RLVECT_2.lcTermFn V L) V.carrier V.carrier hV.1 he =
      STRUCT_0.zero V.toZeroStr := by
  exact (SETWISEO.th31 hV.1 hV.1 V.addF_binOp (lcTermFn_isFunctionOf hV hL)
    (addF_comm hV) (addF_assoc hV) (addF_hasUnity hV)).trans (addF_theUnity hV)

private theorem fold_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L T : TarskiSet.{u}} (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hT : T ∈ FINSUB_1.Fin V.carrier) :
    SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L) V.carrier V.carrier hV.1 hT ∈ V.carrier := by
  by_cases hTe : T = ∅
  · subst hTe; rw [fold_empty hV hL hT]; exact zero_mem hV
  · exact SETWISEO.setwiseFold_mem hV.1 hT hTe V.addF_binOp (lcTermFn_isFunctionOf hV hL)

private theorem fold_insert {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L T x : TarskiSet.{u}} (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hT : T ∈ FINSUB_1.Fin V.carrier) (hx : x ∈ V.carrier) (hxT : x ∉ T)
    (hTx : (T ∪ TARSKI.singleton x) ∈ FINSUB_1.Fin V.carrier) :
    SETWISEO.setwiseFold V.addF (T ∪ TARSKI.singleton x)
      (RLVECT_2.lcTermFn V L) V.carrier V.carrier hV.1 hTx =
    ALGSTR_0.add V.toAddMagma
      (SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L) V.carrier V.carrier hV.1 hT)
      (RLVECT_1.smul V (FUNCT_1.apply L x) x) := by
  have h := SETWOP_2.th2 hV.1 hV.1 V.addF_binOp (lcTermFn_isFunctionOf hV hL)
    hT hx (addF_comm hV) (addF_assoc hV) (Or.inr (addF_hasUnity hV)) hxT
  rw [lcTermFn_apply L hx] at h
  exact h

-- ============================================================================
-- Section 1: Linearity of SumLC (RLVECT_3:1–4)
-- ============================================================================

/-- Mizar `RLVECT_3:1`: `Sum(L1 + L2) = Sum(L1) + Sum(L2)`. -/
theorem th1 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L1 L2 : TarskiSet.{u}}
    (hL1 : RLVECT_2.isLinearCombination V.toZeroStr L1)
    (hL2 : RLVECT_2.isLinearCombination V.toZeroStr L2) :
    RLVECT_2.SumLC V (RLVECT_2.lcAdd V.toOneSorted L1 L2) =
      ALGSTR_0.add V.toAddMagma (RLVECT_2.SumLC V L1) (RLVECT_2.SumLC V L2) := by
  have hL12 := RLVECT_2.lcAdd_isLinearCombination hL1 hL2
  have hInd : ∀ T, FINSET_1.isFinite T → T ⊆ V.carrier →
      ∀ hT : T ∈ FINSUB_1.Fin V.carrier,
        SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V (RLVECT_2.lcAdd V.toOneSorted L1 L2))
          V.carrier V.carrier hV.1 hT =
        ALGSTR_0.add V.toAddMagma
          (SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L1) V.carrier V.carrier hV.1 hT)
          (SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L2) V.carrier V.carrier hV.1 hT) := by
    intro T0 hT0fin
    refine FINSET_1.sch_Finite (fun T => T ⊆ V.carrier →
      ∀ hT : T ∈ FINSUB_1.Fin V.carrier,
        SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V (RLVECT_2.lcAdd V.toOneSorted L1 L2))
          V.carrier V.carrier hV.1 hT =
        ALGSTR_0.add V.toAddMagma
          (SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L1) V.carrier V.carrier hV.1 hT)
          (SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L2) V.carrier V.carrier hV.1 hT)) hT0fin ?_ ?_
    · intro _ hT
      rw [fold_empty hV hL12 hT, fold_empty hV hL1 hT, fold_empty hV hL2 hT]
      exact (hV.2.2.2.1 (STRUCT_0.zero V.toZeroStr) V.zeroF_elem).symm
    · intro x T _ _ ih hsub hTx
      by_cases hxT : x ∈ T
      · have heq : T ∪ TARSKI.singleton x = T :=
          XBOOLE_0.union_comm (TARSKI.singleton x) T ▸
            XBOOLE_1.th12 (fun y hy => ((TARSKI.def1 x y).mp hy) ▸ hxT)
        have hTsub : T ⊆ V.carrier := fun y hy => hsub y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hy))
        have hT : T ∈ FINSUB_1.Fin V.carrier := heq ▸ hTx
        have := ih hTsub hT
        revert hTx; rw [heq]; intro hTx; exact ih hTsub hTx
      · have hx : x ∈ V.carrier := hsub x ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
        have hTsub : T ⊆ V.carrier := fun y hy => hsub y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hy))
        have hTfin : FINSET_1.isFinite T :=
          FINSET_1.th1 (fun y hy => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)) (mem_Fin_iff.mp hTx).2
        have hT : T ∈ FINSUB_1.Fin V.carrier := mem_Fin_iff.mpr ⟨hTsub, hTfin⟩
        rw [fold_insert hV hL12 hT hx hxT hTx,
            fold_insert hV hL1 hT hx hxT hTx,
            fold_insert hV hL2 hT hx hxT hTx,
            ih hTsub hT, (RLVECT_2.lcAdd_spec V.toOneSorted L1 L2).2.2 _ hx,
          hV.2.2.2.2.2.2.1 _ _ x (lc_apply_isReal hL1 hx) (lc_apply_isReal hL2 hx) (mem_elem hx)]
      -- (s1 + s2) + (t1 + t2) = (s1 + t1) + (s2 + t2)
        let s1 := SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L1) V.carrier V.carrier hV.1 hT
        let s2 := SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L2) V.carrier V.carrier hV.1 hT
        let t1 := RLVECT_1.smul V (FUNCT_1.apply L1 x) x
        let t2 := RLVECT_1.smul V (FUNCT_1.apply L2 x) x
        have hs1 := mem_elem (fold_mem hV hL1 hT)
        have hs2 := mem_elem (fold_mem hV hL2 hT)
        have ht1 := mem_elem (smul_mem hV (lc_apply_isReal hL1 hx) hx)
        have ht2 := mem_elem (smul_mem hV (lc_apply_isReal hL2 hx) hx)
        have ht1t2 := ALGSTR_0.add_isElement V.toAddMagma ht1 ht2
        change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma s1 s2) (ALGSTR_0.add V.toAddMagma t1 t2) =
          ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma s1 t1) (ALGSTR_0.add V.toAddMagma s2 t2)
        rw [hV.2.2.1 s1 s2 _ hs1 hs2 ht1t2,
            ← hV.2.2.1 s2 t1 t2 hs2 ht1 ht2,
            hV.2.1 s2 t1 hs2 ht1,
            hV.2.2.1 t1 s2 t2 ht1 hs2 ht2,
            ← hV.2.2.1 s1 t1 _ hs1 ht1 (ALGSTR_0.add_isElement V.toAddMagma hs2 ht2)]
  let S := RLVECT_2.Carrier V.toOneSorted L1 ∪ RLVECT_2.Carrier V.toOneSorted L2
  have hSsub : S ⊆ V.carrier := fun y hy =>
    ((XBOOLE_0.def3 _ _ _).mp hy).elim
      (fun h => RLVECT_2.Carrier_subset V.toOneSorted L1 y h)
      (fun h => RLVECT_2.Carrier_subset V.toOneSorted L2 y h)
  have hSfin : FINSET_1.isFinite S :=
    FINSET_1.union_isFinite (mem_Fin_iff.mp (RLVECT_2.Carrier_mem_Fin hL1)).2
      (mem_Fin_iff.mp (RLVECT_2.Carrier_mem_Fin hL2)).2
  have hS : S ∈ FINSUB_1.Fin V.carrier := mem_Fin_iff.mpr ⟨hSsub, hSfin⟩
  rw [RLVECT_2.SumLC_eq_fold_superset hV hL12 hS (RLVECT_2.th37 hL1 hL2),
      RLVECT_2.SumLC_eq_fold_superset hV hL1 hS (fun y hy => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)),
      RLVECT_2.SumLC_eq_fold_superset hV hL2 hS (fun y hy => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hy))]
  exact hInd S hSfin hSsub hS

/-- Mizar `RLVECT_3:2`: `Sum(a * L) = a * Sum(L)`. -/
theorem th2 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a L : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L) :
    RLVECT_2.SumLC V (RLVECT_2.lcSmul V.toOneSorted a L) =
      RLVECT_1.smul V a (RLVECT_2.SumLC V L) := by
  have haL := RLVECT_2.lcSmul_isLinearCombination ha hL
  have hInd : ∀ T, FINSET_1.isFinite T → T ⊆ V.carrier →
      ∀ hT : T ∈ FINSUB_1.Fin V.carrier,
        SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V (RLVECT_2.lcSmul V.toOneSorted a L))
          V.carrier V.carrier hV.1 hT =
        RLVECT_1.smul V a
          (SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L) V.carrier V.carrier hV.1 hT) := by
    intro T0 hT0fin
    refine FINSET_1.sch_Finite (fun T => T ⊆ V.carrier →
      ∀ hT : T ∈ FINSUB_1.Fin V.carrier,
        SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V (RLVECT_2.lcSmul V.toOneSorted a L))
          V.carrier V.carrier hV.1 hT =
        RLVECT_1.smul V a
          (SETWISEO.setwiseFold V.addF T (RLVECT_2.lcTermFn V L) V.carrier V.carrier hV.1 hT)) hT0fin ?_ ?_
    · intro _ hT
      rw [fold_empty hV haL hT, fold_empty hV hL hT, RLVECT_1.th10 hV ha (mem_elem (zero_mem hV)) (Or.inr rfl)]
    · intro x T _ _ ih hsub hTx
      by_cases hxT : x ∈ T
      · have heq : T ∪ TARSKI.singleton x = T :=
          XBOOLE_0.union_comm (TARSKI.singleton x) T ▸
            XBOOLE_1.th12 (fun y hy => ((TARSKI.def1 x y).mp hy) ▸ hxT)
        have hTsub : T ⊆ V.carrier := fun y hy => hsub y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hy))
        revert hTx; rw [heq]; intro hTx; exact ih hTsub hTx
      · have hx : x ∈ V.carrier := hsub x ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
        have hTsub : T ⊆ V.carrier := fun y hy => hsub y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hy))
        have hTfin : FINSET_1.isFinite T :=
          FINSET_1.th1 (fun y hy => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)) (mem_Fin_iff.mp hTx).2
        have hT : T ∈ FINSUB_1.Fin V.carrier := mem_Fin_iff.mpr ⟨hTsub, hTfin⟩
        rw [fold_insert hV haL hT hx hxT hTx,
            fold_insert hV hL hT hx hxT hTx,
            ih hTsub hT, (RLVECT_2.lcSmul_spec V.toOneSorted a L).2.2 _ hx,
          hV.2.2.2.2.2.2.2.1 a (FUNCT_1.apply L x) x ha (lc_apply_isReal hL hx) (mem_elem hx),
          ← hV.2.2.2.2.2.1 a _ _ ha (mem_elem (fold_mem hV hL hT))
              (mem_elem (smul_mem hV (lc_apply_isReal hL hx) hx))]
  let S := RLVECT_2.Carrier V.toOneSorted L
  have hSsub : S ⊆ V.carrier := RLVECT_2.Carrier_subset V.toOneSorted L
  have hSfin : FINSET_1.isFinite S := (mem_Fin_iff.mp (RLVECT_2.Carrier_mem_Fin hL)).2
  have hS : S ∈ FINSUB_1.Fin V.carrier := mem_Fin_iff.mpr ⟨hSsub, hSfin⟩
  have hsubC : RLVECT_2.Carrier V.toOneSorted (RLVECT_2.lcSmul V.toOneSorted a L) ⊆ S := by
    by_cases ha0 : a = ∅
    · subst ha0
      rw [RLVECT_2.th43 hL]
      intro y hy
      exact ((XBOOLE_0.empty_iff y).mp (RLVECT_2.Carrier_ZeroLC V.toOneSorted ▸ hy)).elim
    · rw [RLVECT_2.th42 ha ha0 hL]
  rw [RLVECT_2.SumLC_eq_fold_superset hV haL hS hsubC,
      RLVECT_2.SumLC_eq_fold_superset hV hL hS (fun _ h => h)]
  exact hInd S hSfin hSsub hS

/-- Mizar `RLVECT_3:3`: `Sum(-L) = -Sum(L)`. -/
theorem th3 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L : TarskiSet.{u}} (hL : RLVECT_2.isLinearCombination V.toZeroStr L) :
    RLVECT_2.SumLC V (RLVECT_2.lcNeg V.toOneSorted L) =
      ALGSTR_0.neg V.toAddLoopStr (RLVECT_2.SumLC V L) := by
  change RLVECT_2.SumLC V (RLVECT_2.lcSmul V.toOneSorted (-ᶜ FUNCT_3.one) L) = _
  rw [th2 hV neg_one_isReal hL]
  exact (RLVECT_1.th16 hV (RLVECT_2.SumLC_isElement hV.1 hL)).symm

/-- Mizar `RLVECT_3:4`: `Sum(L1 - L2) = Sum(L1) - Sum(L2)`. -/
theorem th4 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {L1 L2 : TarskiSet.{u}}
    (hL1 : RLVECT_2.isLinearCombination V.toZeroStr L1)
    (hL2 : RLVECT_2.isLinearCombination V.toZeroStr L2) :
    RLVECT_2.SumLC V (RLVECT_2.lcSub V.toOneSorted L1 L2) =
      ALGSTR_0.sub V.toAddLoopStr (RLVECT_2.SumLC V L1) (RLVECT_2.SumLC V L2) := by
  change RLVECT_2.SumLC V (RLVECT_2.lcAdd V.toOneSorted L1 (RLVECT_2.lcNeg V.toOneSorted L2)) = _
  rw [th1 hV hL1 (RLVECT_2.lcNeg_isLinearCombination hL2), th3 hV hL2]
  rfl

-- ============================================================================
-- Section 2: Linear Independence (RLVECT_3:Def1, Th5–Th13)
-- ============================================================================

/-- Mizar `RLVECT_3:def 1`: `A is linearly-independent`. -/
def isLinearlyIndependent (V : RLVECT_1.RLSStruct.{u}) (A : TarskiSet.{u}) : Prop :=
  ∀ L, RLVECT_2.isLinearCombinationOf V.toZeroStr A L →
    RLVECT_2.SumLC V L = STRUCT_0.zero V.toZeroStr →
    RLVECT_2.Carrier V.toOneSorted L = ∅

/-- Mizar `RLVECT_3:5`: `A ⊆ B ∧ B is linearly-independent → A is linearly-independent`. -/
theorem th5 {V : RLVECT_1.RLSStruct.{u}} {A B : TarskiSet.{u}}
    (hAB : A ⊆ B) (hB : isLinearlyIndependent V B) :
    isLinearlyIndependent V A :=
  fun L hLA hsum => hB L (⟨hLA.1, fun x hx => hAB x (hLA.2 x hx)⟩) hsum

-- Helper: build a single-vector linear combination `L` with `L(v) = a` and `L(w) = 0` for `w ≠ v`.
open Classical in
private noncomputable def singleLC (V : RLVECT_1.RLSStruct.{u}) (v a : TarskiSet.{u}) :
    TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda V.carrier
    (fun w => if w = v then a else (∅ : TarskiSet.{u})))

open Classical in
private theorem singleLC_spec {V : RLVECT_1.RLSStruct.{u}}
    {v a : TarskiSet.{u}} (hv : v ∈ V.carrier) (ha : XREAL_0.isReal a) :
    RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.singleton v) (singleLC V v a) ∧
    FUNCT_1.apply (singleLC V v a) v = a ∧
    (∀ w, w ∈ V.carrier → w ≠ v → FUNCT_1.apply (singleLC V v a) w = ∅) := by
  have ⟨hfn, hdom, happ⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
    (fun w => if w = v then a else (∅ : TarskiSet.{u})))
  have hLfn : FUNCT_2.isFunctionOf (singleLC V v a) V.carrier NUMBERS.REAL := by
    have hrel : RELSET_1.isRelationOf (singleLC V v a) V.carrier NUMBERS.REAL := by
      intro z hz
      rcases hfn.1 z hz with ⟨w, y, rfl⟩
      have hw : w ∈ V.carrier := hdom ▸ (RELAT_1.dom_iff _ w).mpr ⟨y, hz⟩
      have hy : y = if w = v then a else (∅ : TarskiSet.{u}) :=
        (hfn.2 w y _ hz (FUNCT_1.def2.1 (hdom.symm ▸ hw))).trans (happ w hw)
      rw [hy]
      refine ZFMISC_1.th87.mpr ⟨hw, ?_⟩
      by_cases hwv : w = v
      · rw [ite_eq_left hwv]; exact (XREAL_0.def1 a).mp ha
      · rw [ite_eq_right hwv]; exact zero_mem_REAL
    exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun h => absurd h REAL_ne_empty⟩
  have hv_app : FUNCT_1.apply (singleLC V v a) v = a := by
    unfold singleLC; rw [happ v hv, ite_eq_left rfl]
  have hw_app : ∀ w, w ∈ V.carrier → w ≠ v → FUNCT_1.apply (singleLC V v a) w = ∅ := by
    intro w hw hne; unfold singleLC; rw [happ w hw, ite_eq_right hne]
  have hLC : RLVECT_2.isLinearCombination V.toZeroStr (singleLC V v a) :=
    ⟨hLfn, TARSKI.singleton v,
     mem_Fin_iff.mpr ⟨fun w hw => ((TARSKI.def1 v w).mp hw) ▸ hv, FINSET_1.singleton_isFinite v⟩,
     fun w hwV hwT => hw_app w hwV (fun heq => hwT ((TARSKI.def1 v w).mpr heq))⟩
  have hCsub : RLVECT_2.Carrier V.toOneSorted (singleLC V v a) ⊆ TARSKI.singleton v := by
    intro w hw
    have ⟨hwV, hne0⟩ := RLVECT_2.mem_Carrier_iff.mp hw
    by_cases hwv : w = v
    · exact (TARSKI.def1 _ _).mpr hwv
    · exact absurd (hw_app w hwV hwv) hne0
  exact ⟨⟨hLC, hCsub⟩, hv_app, hw_app⟩

/-- Mizar `RLVECT_3:6`: `A is linearly-independent → 0.V ∉ A`. -/
theorem th6 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hA : isLinearlyIndependent V A) :
    STRUCT_0.zero V.toZeroStr ∉ A := by
  intro h0A
  have ⟨hLC, happ, _⟩ := singleLC_spec (V := V) (zero_mem hV) one_isReal
  have hLCA : RLVECT_2.isLinearCombinationOf V.toZeroStr A (singleLC V (STRUCT_0.zero V.toZeroStr) FUNCT_3.one) :=
    ⟨hLC.1, fun x hx => by
      rw [(TARSKI.def1 _ _).mp (hLC.2 x hx)]; exact h0A⟩
  have hsum : RLVECT_2.SumLC V (singleLC V (STRUCT_0.zero V.toZeroStr) FUNCT_3.one) =
      STRUCT_0.zero V.toZeroStr := by
    rw [RLVECT_2.th32 hV (zero_mem hV) hLC, happ]
    exact RLVECT_1.th10 hV one_isReal V.zeroF_elem (Or.inr rfl)
  have hCe := hA _ hLCA hsum
  have hm : STRUCT_0.zero V.toZeroStr ∈
      RLVECT_2.Carrier V.toOneSorted (singleLC V (STRUCT_0.zero V.toZeroStr) FUNCT_3.one) :=
    RLVECT_2.mem_Carrier_iff.mpr ⟨zero_mem hV, happ.symm ▸ one_ne_zero⟩
  rw [hCe] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

/-- Mizar `RLVECT_3:7`: `∅` is linearly independent. -/
theorem th7 (V : RLVECT_1.RLSStruct.{u}) :
    isLinearlyIndependent V ∅ := by
  intro L hL _
  exact XBOOLE_1.th3 hL.2

/-- Mizar `RLVECT_3:8`: `{v} is linearly-independent ↔ v ≠ 0.V`. -/
theorem th8 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    isLinearlyIndependent V (TARSKI.singleton v) ↔ v ≠ STRUCT_0.zero V.toZeroStr := by
  constructor
  · intro hind heq
    exact th6 hV hind (heq ▸ (TARSKI.def1 _ _).mpr rfl)
  · intro hne L hL hsum
    rw [RLVECT_2.th32 hV hv hL] at hsum
    have ha0 : FUNCT_1.apply L v = ∅ :=
      (RLVECT_1.th11 hV (lc_apply_isReal hL.1 hv) (mem_elem hv) hsum).resolve_right hne
    apply XBOOLE_0.empty_eq
    rintro ⟨w, hw⟩
    have hwv : w = v := (TARSKI.def1 _ _).mp (hL.2 w hw)
    have hne0 := (RLVECT_2.mem_Carrier_iff.mp hw).2
    exact hne0 (hwv ▸ ha0)

/-- Mizar `RLVECT_3:9`: `{0.V}` is linearly dependent. -/
theorem th9 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    ¬ isLinearlyIndependent V (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) :=
  fun h => (th8 hV (zero_mem hV)).mp h rfl

/-- Mizar `RLVECT_3:10`: `{v1, v2} is linearly-independent → v1 ≠ 0.V ∧ v2 ≠ 0.V`. -/
theorem th10 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 : TarskiSet.{u}} (h : isLinearlyIndependent V (TARSKI.upair v1 v2)) :
    v1 ≠ STRUCT_0.zero V.toZeroStr ∧ v2 ≠ STRUCT_0.zero V.toZeroStr :=
  ⟨fun h1 => th6 hV h (h1 ▸ (TARSKI.def2 _ _ _).mpr (Or.inl rfl)),
   fun h2 => th6 hV h (h2 ▸ (TARSKI.def2 _ _ _).mpr (Or.inr rfl))⟩

/-- Mizar `RLVECT_3:11`: `{v, 0.V}` and `{0.V, v}` are linearly dependent. -/
theorem th11 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (v : TarskiSet.{u}) :
    ¬ isLinearlyIndependent V (TARSKI.upair v (STRUCT_0.zero V.toZeroStr)) ∧
    ¬ isLinearlyIndependent V (TARSKI.upair (STRUCT_0.zero V.toZeroStr) v) :=
  ⟨fun h => (th10 hV h).2 rfl, fun h => (th10 hV h).1 rfl⟩

/-- Mizar `RLVECT_3:13`: `v1 ≠ v2 ∧ {v1, v2} is linearly-independent ↔
    (∀ a b : Real, a * v1 + b * v2 = 0.V → a = 0 ∧ b = 0)`. -/
theorem th13 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) :
    (v1 ≠ v2 ∧ isLinearlyIndependent V (TARSKI.upair v1 v2)) ↔
      (∀ a b, XREAL_0.isReal a → XREAL_0.isReal b →
        ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v1) (RLVECT_1.smul V b v2) =
          STRUCT_0.zero V.toZeroStr → a = ∅ ∧ b = ∅) := by
  constructor
  · rintro ⟨h12, hind⟩ a b ha hb hsum
    have ⟨hL1, ha1, h1o⟩ := singleLC_spec (V := V) hv1 ha
    have ⟨hL2, hb2, h2o⟩ := singleLC_spec (V := V) hv2 hb
    let L := RLVECT_2.lcAdd V.toOneSorted (singleLC V v1 a) (singleLC V v2 b)
    have hL : RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.upair v1 v2) L := by
      have hL1' : RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.upair v1 v2) (singleLC V v1 a) :=
        ⟨hL1.1, fun w hw => (TARSKI.def2 v1 v2 w).mpr (Or.inl ((TARSKI.def1 v1 w).mp (hL1.2 w hw)))⟩
      have hL2' : RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.upair v1 v2) (singleLC V v2 b) :=
        ⟨hL2.1, fun w hw => (TARSKI.def2 v1 v2 w).mpr (Or.inr ((TARSKI.def1 v2 w).mp (hL2.2 w hw)))⟩
      exact RLVECT_2.th38 hL1' hL2'
    have hLv1 : FUNCT_1.apply L v1 = a := by
      rw [(RLVECT_2.lcAdd_spec V.toOneSorted _ _).2.2 _ hv1, ha1, h2o v1 hv1 h12, XCMPLX_0.add_real ha zero_isReal]
      exact ARYTM_0.th11 ha zero_isReal rfl
    have hLv2 : FUNCT_1.apply L v2 = b := by
      rw [(RLVECT_2.lcAdd_spec V.toOneSorted _ _).2.2 _ hv2, h1o v2 hv2 h12.symm, hb2,
          XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex hb),
          XCMPLX_0.add_real hb zero_isReal]
      exact ARYTM_0.th11 hb zero_isReal rfl
    have hSumL : RLVECT_2.SumLC V L = STRUCT_0.zero V.toZeroStr := by
      rw [RLVECT_2.th33 hV hv1 hv2 h12 hL, hLv1, hLv2]; exact hsum
    have hCe := hind L hL hSumL
    constructor
    · exact Classical.byContradiction fun ha0 =>
        (XBOOLE_0.empty_iff v1).mp (hCe ▸ RLVECT_2.mem_Carrier_iff.mpr ⟨hv1, hLv1.symm ▸ ha0⟩)
    · exact Classical.byContradiction fun hb0 =>
        (XBOOLE_0.empty_iff v2).mp (hCe ▸ RLVECT_2.mem_Carrier_iff.mpr ⟨hv2, hLv2.symm ▸ hb0⟩)
  · intro hall
    have h12 : v1 ≠ v2 := by
      intro heq; subst heq
      have h0 : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V FUNCT_3.one v1)
          (RLVECT_1.smul V (-ᶜ FUNCT_3.one) v1) = STRUCT_0.zero V.toZeroStr := by
        rw [hV.2.2.2.2.2.2.2.2 v1 (mem_elem hv1), ← RLVECT_1.th16 hV (mem_elem hv1)]
        exact (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hv1)).1
      exact one_ne_zero (hall _ _ one_isReal neg_one_isReal h0).1
    refine ⟨h12, fun L hL hsum => ?_⟩
    rw [RLVECT_2.th33 hV hv1 hv2 h12 hL] at hsum
    have ⟨ha0, hb0⟩ := hall _ _ (lc_apply_isReal hL.1 hv1) (lc_apply_isReal hL.1 hv2) hsum
    apply XBOOLE_0.empty_eq
    rintro ⟨w, hw⟩
    have hne0 := (RLVECT_2.mem_Carrier_iff.mp hw).2
    rcases (TARSKI.def2 _ _ _).mp (hL.2 w hw) with rfl | rfl
    · exact hne0 ha0
    · exact hne0 hb0

/-- Mizar `RLVECT_3:12`: `v1 ≠ v2 ∧ {v1, v2} is linearly-independent ↔
    v2 ≠ 0.V ∧ ∀ a : Real, v1 ≠ a * v2`. -/
theorem th12 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) :
    (v1 ≠ v2 ∧ isLinearlyIndependent V (TARSKI.upair v1 v2)) ↔
      (v2 ≠ STRUCT_0.zero V.toZeroStr ∧ ∀ a, XREAL_0.isReal a → v1 ≠ RLVECT_1.smul V a v2) := by
  rw [th13 hV hv1 hv2]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro h20
      have hsum : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V ∅ v1) (RLVECT_1.smul V FUNCT_3.one v2) =
          STRUCT_0.zero V.toZeroStr := by
        rw [h20, RLVECT_1.th10 hV zero_isReal (mem_elem hv1) (Or.inl rfl),
            RLVECT_1.th10 hV one_isReal (mem_elem (zero_mem hV)) (Or.inr rfl)]
        exact hV.2.2.2.1 (STRUCT_0.zero V.toZeroStr) (mem_elem (zero_mem hV))
      exact one_ne_zero (hall ∅ FUNCT_3.one zero_isReal one_isReal hsum).2
    · intro a ha heq
      have hsum : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V FUNCT_3.one v1)
          (RLVECT_1.smul V (-ᶜ a) v2) = STRUCT_0.zero V.toZeroStr := by
        rw [hV.2.2.2.2.2.2.2.2 v1 (mem_elem hv1), heq,
            ← hV.2.2.2.2.2.2.1 a (-ᶜ a) v2 ha (XREAL_0.neg_isReal ha) (mem_elem hv2),
            XCMPLX_0.def6 (XREAL_0.real_isComplex ha),
            RLVECT_1.th10 hV zero_isReal (mem_elem hv2) (Or.inl rfl)]
      exact one_ne_zero (hall FUNCT_3.one (-ᶜ a) one_isReal (XREAL_0.neg_isReal ha) hsum).1
  · rintro ⟨hv2ne, hna⟩ a b ha hb hsum
    by_cases ha0 : a = ∅
    · subst ha0
      rw [RLVECT_1.th10 hV zero_isReal (mem_elem hv1) (Or.inl rfl),
          hV.2.1 (STRUCT_0.zero V.toZeroStr) _ (mem_elem (zero_mem hV)) (mem_elem (smul_mem hV hb hv2)),
          hV.2.2.2.1 _ (mem_elem (smul_mem hV hb hv2))] at hsum
      exact ⟨rfl, (RLVECT_1.th11 hV hb (mem_elem hv2) hsum).resolve_right hv2ne⟩
    · exfalso
      have hainv : XREAL_0.isReal (XCMPLX_0.inv a) := XREAL_0.inv_isReal ha
      have hmul := congrArg (RLVECT_1.smul V (XCMPLX_0.inv a)) hsum
      rw [hV.2.2.2.2.2.1 _ _ _ hainv (mem_elem (smul_mem hV ha hv1)) (mem_elem (smul_mem hV hb hv2)),
          ← hV.2.2.2.2.2.2.2.1 _ a v1 hainv ha (mem_elem hv1),
          ← hV.2.2.2.2.2.2.2.1 _ b v2 hainv hb (mem_elem hv2),
          XCMPLX_0.mul_comm (XREAL_0.real_isComplex hainv) (XREAL_0.real_isComplex ha),
          (XCMPLX_0.def7 (XREAL_0.real_isComplex ha)).1 ha0,
          hV.2.2.2.2.2.2.2.2 v1 (mem_elem hv1),
          RLVECT_1.th10 hV hainv (mem_elem (zero_mem hV)) (Or.inr rfl)] at hmul
      have hneg := RLVECT_1.th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hv1)
        (mem_elem (smul_mem hV (XREAL_0.mul_isReal hainv hb) hv2)) hmul
      have hneg2 : ALGSTR_0.neg V.toAddLoopStr (RLVECT_1.smul V (XCMPLX_0.inv a *ᶜ b) v2) =
          RLVECT_1.smul V (-ᶜ (XCMPLX_0.inv a *ᶜ b)) v2 := by
        rw [RLVECT_1.th16 hV (mem_elem (smul_mem hV (XREAL_0.mul_isReal hainv hb) hv2)),
            ← hV.2.2.2.2.2.2.2.1 _ _ v2 neg_one_isReal (XREAL_0.mul_isReal hainv hb) (mem_elem hv2),
            XCMPLX_1.th179 (XREAL_0.real_isComplex (XREAL_0.mul_isReal hainv hb))]
      exact hna (-ᶜ (XCMPLX_0.inv a *ᶜ b)) (XREAL_0.neg_isReal (XREAL_0.mul_isReal hainv hb))
        (hneg.trans hneg2)

-- ============================================================================
-- Section 3: Linear Span Lin(A) (RLVECT_3:Def2, Th14–Th23)
-- ============================================================================

noncomputable def linCarrier (V : RLVECT_1.RLSStruct.{u}) (A : TarskiSet.{u}) :
    TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr A L ∧ x = RLVECT_2.SumLC V L))

private theorem mem_linCarrier_iff {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A x : TarskiSet.{u}} :
    x ∈ linCarrier V A ↔
      ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr A L ∧ x = RLVECT_2.SumLC V L := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr A L ∧ x = RLVECT_2.SumLC V L)) x
  constructor
  · intro h; exact (hsp.mp h).2
  · rintro ⟨L, hL, rfl⟩
    exact hsp.mpr ⟨elem_mem hV.1 (RLVECT_2.SumLC_isElement hV.1 hL.1), L, hL, rfl⟩

/-- Mizar `RLVECT_3:def 2`: `Lin(A)` — the subspace spanned by `A ⊆ V.carrier`. -/
noncomputable def Lin {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (A : TarskiSet.{u}) : RLVECT_1.RLSStruct.{u} :=
  have hsub : linCarrier V A ⊆ V.carrier := fun x hx =>
    ((Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
      (fun x => ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr A L ∧ x = RLVECT_2.SumLC V L)) x).mp hx).1
  have hne : linCarrier V A ≠ ∅ := by
    intro h
    have h0 : STRUCT_0.zero V.toZeroStr ∈ linCarrier V A :=
      (mem_linCarrier_iff hV).mpr ⟨RLVECT_2.ZeroLC V.toOneSorted, RLVECT_2.th22 V.toZeroStr A,
        (RLVECT_2.th30 hV).symm⟩
    rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0
  have hcl : RLSUB_1.isLinearlyClosed V (linCarrier V A) := by
    constructor
    · intro x y hx hy
      rcases (mem_linCarrier_iff hV).mp hx with ⟨L1, hL1, rfl⟩
      rcases (mem_linCarrier_iff hV).mp hy with ⟨L2, hL2, rfl⟩
      exact (mem_linCarrier_iff hV).mpr
        ⟨RLVECT_2.lcAdd V.toOneSorted L1 L2, RLVECT_2.th38 hL1 hL2, (th1 hV hL1.1 hL2.1).symm⟩
    · intro a x ha hx
      rcases (mem_linCarrier_iff hV).mp hx with ⟨L, hL, rfl⟩
      exact (mem_linCarrier_iff hV).mpr
        ⟨RLVECT_2.lcSmul V.toOneSorted a L, RLVECT_2.th44 ha hL, (th2 hV ha hL.1).symm⟩
  RLSUB_1.mkSubspace hV hsub hne hcl

theorem Lin_isSubspace {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (A : TarskiSet.{u}) :
    RLSUB_1.isSubspace (Lin hV A) V := by
  unfold Lin
  exact RLSUB_1.th24 hV _ _ _

/-- Mizar `RLVECT_3:14`: `x ∈ Lin(A) ↔ ∃ L : Linear_Combination of A, x = Sum(L)`. -/
theorem th14 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A x : TarskiSet.{u}} :
    x ∈ (Lin hV A).carrier ↔
      ∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr A L ∧ x = RLVECT_2.SumLC V L :=
  mem_linCarrier_iff hV

/-- Mizar `RLVECT_3:15`: `x ∈ A → x ∈ Lin(A)` (for `A ⊆ V.carrier`). -/
theorem th15 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A x : TarskiSet.{u}} (hAsub : A ⊆ V.carrier) (hx : x ∈ A) :
    x ∈ (Lin hV A).carrier := by
  have hxV := hAsub x hx
  have ⟨hLC, happ, _⟩ := singleLC_spec (V := V) hxV one_isReal
  have hLCA : RLVECT_2.isLinearCombinationOf V.toZeroStr A (singleLC V x FUNCT_3.one) :=
    ⟨hLC.1, fun w hw => by rw [(TARSKI.def1 _ _).mp (hLC.2 w hw)]; exact hx⟩
  refine (th14 hV).mpr ⟨singleLC V x FUNCT_3.one, hLCA, ?_⟩
  rw [RLVECT_2.th32 hV hxV hLC, happ, hV.2.2.2.2.2.2.2.2 x (mem_elem hxV)]

/-- Mizar `RLVECT_3:16`: `Lin(∅) = (0).V`. -/
theorem th16 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    Lin hV ∅ = RLSUB_1.ZeroSubspace hV := by
  apply RLSUB_1.th30 (Lin_isSubspace hV ∅) (RLSUB_1.ZeroSubspace_isSubspace hV)
  apply TARSKI.extensionality; intro x
  rw [th14 hV]
  change (∃ L, RLVECT_2.isLinearCombinationOf V.toZeroStr ∅ L ∧ x = RLVECT_2.SumLC V L) ↔
    x ∈ TARSKI.singleton (STRUCT_0.zero V.toZeroStr)
  rw [TARSKI.def1]
  constructor
  · rintro ⟨L, hL, rfl⟩; exact RLVECT_2.th31 hV hL
  · rintro rfl
    exact ⟨RLVECT_2.ZeroLC V.toOneSorted, RLVECT_2.th22 V.toZeroStr ∅, (RLVECT_2.th30 hV).symm⟩

/-- Mizar `RLVECT_3:17`: `Lin(A) = (0).V → A = ∅ ∨ A = {0.V}`. -/
theorem th17 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hAsub : A ⊆ V.carrier)
    (heq : Lin hV A = RLSUB_1.ZeroSubspace hV) :
    A = ∅ ∨ A = TARSKI.singleton (STRUCT_0.zero V.toZeroStr) := by
  by_cases hAe : A = ∅
  · exact Or.inl hAe
  · right
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def1]
    constructor
    · intro hx
      have hxL := th15 hV hAsub hx
      rw [heq] at hxL
      exact (TARSKI.def1 _ _).mp hxL
    · rintro rfl
      have ⟨y, hy⟩ : ∃ y, y ∈ A :=
        Classical.byContradiction fun hn => hAe (XBOOLE_0.empty_eq fun ⟨y, hy⟩ => hn ⟨y, hy⟩)
      have hyL := th15 hV hAsub hy
      rw [heq] at hyL
      rwa [(TARSKI.def1 _ _).mp hyL] at hy

/-- Mizar `RLVECT_3:18`: `W is Subspace of V ∧ A = W.carrier → Lin(A) = W`. -/
theorem th18 {V W : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW : RLSUB_1.isSubspace W V) {A : TarskiSet.{u}} (hA : A = W.carrier) :
    Lin hV A = W := by
  subst hA
  apply RLSUB_1.th30 (Lin_isSubspace hV W.carrier) hW
  apply TARSKI.extensionality; intro x
  rw [th14 hV]
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hcl : W.carrier ≠ ∅ ∧ RLSUB_1.isLinearlyClosed V W.carrier :=
      ⟨hW.1.1, RLSUB_1.th34 hW⟩
    exact ((RLVECT_2.th29 hV hW.2.1).mp hcl) L hL
  · intro hx
    exact (th14 hV).mp (th15 hV hW.2.1 hx)

/-- Mizar `RLVECT_3:19`: `A = V.carrier → Lin(A) = V`. -/
theorem th19 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hA : A = V.carrier) :
    Lin hV A = V :=
  th18 hV (RLSUB_1.th25 hV) hA

/-- Mizar `RLVECT_3:20`: `A ⊆ B → Lin(A) is Subspace of Lin(B)`. -/
theorem th20 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    RLSUB_1.isSubspace (Lin hV A) (Lin hV B) := by
  apply RLSUB_1.th28 (Lin_isSubspace hV A) (Lin_isSubspace hV B)
  intro x hx
  rcases (th14 hV).mp hx with ⟨L, hL, rfl⟩
  exact (th14 hV).mpr ⟨L, ⟨hL.1, fun x hx => hAB x (hL.2 x hx)⟩, rfl⟩

/-- Mizar `RLVECT_3:21`: `Lin(A) = V ∧ A ⊆ B → Lin(B) = V`. -/
theorem th21 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A B : TarskiSet.{u}} (hA : Lin hV A = V) (hAB : A ⊆ B) :
    Lin hV B = V := by
  have h1 := th20 hV hAB
  rw [hA] at h1
  exact RLSUB_1.th26 (Lin_isSubspace hV B) h1

/-- Mizar `RLVECT_3:22`: `Lin(A ∪ B) = Lin(A) + Lin(B)`. -/
theorem th22 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A B : TarskiSet.{u}} (_hAsub : A ⊆ V.carrier) (_hBsub : B ⊆ V.carrier) :
    Lin hV (A ∪ B) = RLSUB_2.subAdd hV (Lin_isSubspace hV A) (Lin_isSubspace hV B) := by
  have hAdd := RLSUB_2.subAdd_isSubspace hV (Lin_isSubspace hV A) (Lin_isSubspace hV B)
  apply RLSUB_1.th30 (Lin_isSubspace hV (A ∪ B)) hAdd
  apply TARSKI.extensionality; intro x
  rw [th14 hV, RLSUB_2.th1]
  constructor
  · rintro ⟨L, hL, rfl⟩
    -- Split L into L_A (supported on A) and L_B (supported on B  A)
    open Classical in
    let LA := Classical.choose (FUNCT_1.sch_Lambda V.carrier
      (fun v => if v ∈ A then FUNCT_1.apply L v else (∅ : TarskiSet.{u})))
    open Classical in
    let LB := Classical.choose (FUNCT_1.sch_Lambda V.carrier
      (fun v => if v ∈ A then (∅ : TarskiSet.{u}) else FUNCT_1.apply L v))
    have ⟨hAfn, hAdom, hAapp⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
      (fun v => if v ∈ A then FUNCT_1.apply L v else (∅ : TarskiSet.{u})))
    have ⟨hBfn, hBdom, hBapp⟩ := Classical.choose_spec (FUNCT_1.sch_Lambda V.carrier
      (fun v => if v ∈ A then (∅ : TarskiSet.{u}) else FUNCT_1.apply L v))
    have hLA_fn : FUNCT_2.isFunctionOf LA V.carrier NUMBERS.REAL := by
      have hrel : RELSET_1.isRelationOf LA V.carrier NUMBERS.REAL := by
        intro z hz
        rcases hAfn.1 z hz with ⟨v, y, rfl⟩
        have hv : v ∈ V.carrier := hAdom ▸ (RELAT_1.dom_iff _ v).mpr ⟨y, hz⟩
        have hy := (hAfn.2 v y _ hz (FUNCT_1.def2.1 (hAdom.symm ▸ hv))).trans (hAapp v hv)
        rw [hy]
        refine ZFMISC_1.th87.mpr ⟨hv, ?_⟩
        by_cases hvA : v ∈ A
        · rw [ite_eq_left hvA]; exact FUNCT_2.th5 hL.1.1 REAL_ne_empty hv
        · rw [ite_eq_right hvA]; exact zero_mem_REAL
      exact ⟨⟨hAfn, hrel⟩, fun _ => hAdom, fun h => absurd h REAL_ne_empty⟩
    have hLB_fn : FUNCT_2.isFunctionOf LB V.carrier NUMBERS.REAL := by
      have hrel : RELSET_1.isRelationOf LB V.carrier NUMBERS.REAL := by
        intro z hz
        rcases hBfn.1 z hz with ⟨v, y, rfl⟩
        have hv : v ∈ V.carrier := hBdom ▸ (RELAT_1.dom_iff _ v).mpr ⟨y, hz⟩
        have hy := (hBfn.2 v y _ hz (FUNCT_1.def2.1 (hBdom.symm ▸ hv))).trans (hBapp v hv)
        rw [hy]
        refine ZFMISC_1.th87.mpr ⟨hv, ?_⟩
        by_cases hvA : v ∈ A
        · rw [ite_eq_left hvA]; exact zero_mem_REAL
        · rw [ite_eq_right hvA]; exact FUNCT_2.th5 hL.1.1 REAL_ne_empty hv
      exact ⟨⟨hBfn, hrel⟩, fun _ => hBdom, fun h => absurd h REAL_ne_empty⟩
    have hLA_LC : RLVECT_2.isLinearCombination V.toZeroStr LA := by
      refine ⟨hLA_fn, RLVECT_2.Carrier V.toOneSorted L, RLVECT_2.Carrier_mem_Fin hL.1, fun v hvV hvT => ?_⟩
      rw [hAapp v hvV]
      by_cases hvA : v ∈ A
      · rw [ite_eq_left hvA]
        exact Classical.byContradiction fun hne0 =>
          hvT (RLVECT_2.mem_Carrier_iff.mpr ⟨hvV, hne0⟩)
      · rw [ite_eq_right hvA]
    have hLB_LC : RLVECT_2.isLinearCombination V.toZeroStr LB := by
      refine ⟨hLB_fn, RLVECT_2.Carrier V.toOneSorted L, RLVECT_2.Carrier_mem_Fin hL.1, fun v hvV hvT => ?_⟩
      rw [hBapp v hvV]
      by_cases hvA : v ∈ A
      · rw [ite_eq_left hvA]
      · rw [ite_eq_right hvA]
        exact Classical.byContradiction fun hne0 =>
          hvT (RLVECT_2.mem_Carrier_iff.mpr ⟨hvV, hne0⟩)
    have hLA_of : RLVECT_2.isLinearCombinationOf V.toZeroStr A LA := by
      refine ⟨hLA_LC, fun v hv => ?_⟩
      have ⟨hvV, hne0⟩ := RLVECT_2.mem_Carrier_iff.mp hv
      rw [hAapp v hvV] at hne0
      exact Classical.byContradiction fun hvA => hne0 (ite_eq_right hvA)
    have hLB_of : RLVECT_2.isLinearCombinationOf V.toZeroStr B LB := by
      refine ⟨hLB_LC, fun v hv => ?_⟩
      have ⟨hvV, hne0⟩ := RLVECT_2.mem_Carrier_iff.mp hv
      rw [hBapp v hvV] at hne0
      have hvA : v ∉ A := fun h => hne0 (ite_eq_left h)
      rw [ite_eq_right hvA] at hne0
      have hvC : v ∈ RLVECT_2.Carrier V.toOneSorted L :=
        RLVECT_2.mem_Carrier_iff.mpr ⟨hvV, hne0⟩
      exact ((XBOOLE_0.def3 _ _ _).mp (hL.2 v hvC)).resolve_left hvA
    have hLeq : L = RLVECT_2.lcAdd V.toOneSorted LA LB := by
      have hAddLC := RLVECT_2.lcAdd_isLinearCombination hLA_LC hLB_LC
      apply FUNCT_1.th2 hL.1.1.1.1 hAddLC.1.1.1
        ((hL.1.1.2.1 REAL_ne_empty).trans (hAddLC.1.2.1 REAL_ne_empty).symm)
      intro v hv
      have hvV : v ∈ V.carrier := hL.1.1.2.1 REAL_ne_empty ▸ hv
      rw [(RLVECT_2.lcAdd_spec V.toOneSorted LA LB).2.2 _ hvV, hAapp v hvV, hBapp v hvV]
      have hLvR := lc_apply_isReal hL.1 hvV
      by_cases hvA : v ∈ A
      · rw [ite_eq_left hvA, ite_eq_left hvA, XCMPLX_0.add_real hLvR zero_isReal]
        exact (ARYTM_0.th11 hLvR zero_isReal rfl).symm
      · rw [ite_eq_right hvA, ite_eq_right hvA,
            XCMPLX_0.add_comm (XREAL_0.real_isComplex zero_isReal) (XREAL_0.real_isComplex hLvR),
            XCMPLX_0.add_real hLvR zero_isReal]
        exact (ARYTM_0.th11 hLvR zero_isReal rfl).symm
    refine ⟨RLVECT_2.SumLC V LA, RLVECT_2.SumLC V LB,
      (th14 hV).mpr ⟨LA, hLA_of, rfl⟩, (th14 hV).mpr ⟨LB, hLB_of, rfl⟩, ?_⟩
    rw [hLeq, th1 hV hLA_LC hLB_LC]
  · rintro ⟨u, v, hu, hv, rfl⟩
    rcases (th14 hV).mp hu with ⟨L1, hL1, rfl⟩
    rcases (th14 hV).mp hv with ⟨L2, hL2, rfl⟩
    exact ⟨RLVECT_2.lcAdd V.toOneSorted L1 L2,
      RLVECT_2.th38 ⟨hL1.1, fun w hw => (XBOOLE_0.def3 A B w).mpr (Or.inl (hL1.2 w hw))⟩
        ⟨hL2.1, fun w hw => (XBOOLE_0.def3 A B w).mpr (Or.inr (hL2.2 w hw))⟩,
      (th1 hV hL1.1 hL2.1).symm⟩

/-- Mizar `RLVECT_3:23`: `Lin(A ∩ B) is Subspace of Lin(A) ∩ Lin(B)`. -/
theorem th23 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (A B : TarskiSet.{u}) :
    RLSUB_1.isSubspace (Lin hV (A ∩ B))
      (RLSUB_2.subMeet hV (Lin_isSubspace hV A) (Lin_isSubspace hV B)) := by
  have hMeet := RLSUB_2.subMeet_isSubspace hV (Lin_isSubspace hV A) (Lin_isSubspace hV B)
  apply RLSUB_1.th28 (Lin_isSubspace hV (A ∩ B)) hMeet
  intro x hx
  rw [RLSUB_2.th3]
  exact ⟨(th20 hV (fun y hy => ((XBOOLE_0.def4 A B y).mp hy).1)).2.1 x hx,
    (th20 hV (fun y hy => ((XBOOLE_0.def4 A B y).mp hy).2)).2.1 x hx⟩

-- ============================================================================
-- Basis Extension and Extraction (th24–th25) and Bases (Def3, th26–th27)
-- ============================================================================

/-- Finite subset of a non-empty inclusion-chain union lies in a single member of the chain. -/
private theorem finite_sub_chain_union {Z F : TarskiSet.{u}}
    (hZne : Z ≠ ∅) (hZch : ORDINAL1.isCLinear Z)
    (hF : FINSET_1.isFinite F) (hFsub : F ⊆ TARSKI.union Z) :
    ∃ X : TarskiSet.{u}, X ∈ Z ∧ F ⊆ X := by
  refine FINSET_1.sch_Finite (fun B => B ⊆ TARSKI.union Z → ∃ X, X ∈ Z ∧ B ⊆ X) hF ?_ ?_ hFsub
  · intro _
    rcases XBOOLE_0.th7 hZne with ⟨X, hX⟩
    exact ⟨X, hX, XBOOLE_1.th2⟩
  · intro x A _ _ hIH hAx
    have hAsub : A ⊆ TARSKI.union Z := fun y hy => hAx y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
    rcases hIH hAsub with ⟨X1, hX1, hAX1⟩
    have hxU : x ∈ TARSKI.union Z :=
      hAx x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
    rcases (TARSKI.def4 Z x).mp hxU with ⟨X2, hxX2, hX2⟩
    rcases hZch X1 X2 hX1 hX2 with h12 | h21
    · refine ⟨X2, hX2, fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ y).mp hy with hyA | hyx
      · exact h12 y (hAX1 y hyA)
      · rw [(TARSKI.def1 x y).mp hyx]; exact hxX2
    · refine ⟨X1, hX1, fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ y).mp hy with hyA | hyx
      · exact hAX1 y hyA
      · rw [(TARSKI.def1 x y).mp hyx]; exact h21 x hxX2

/-- Extending a linearly independent set by a vector outside its span preserves independence. -/
private theorem extend_linIndep_of_not_mem_Lin {V : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) {B v : TarskiSet.{u}}
    (hBind : isLinearlyIndependent V B)
    (hv : v ∈ V.carrier) (hvnot : v ∉ (Lin hV B).carrier) :
    isLinearlyIndependent V (B ∪ TARSKI.singleton v) := by
  intro L hL hSum
  have hLvR : XREAL_0.isReal (FUNCT_1.apply L v) := lc_apply_isReal hL.1 hv
  by_cases hLv0 : FUNCT_1.apply L v = ∅
  · have hLB : RLVECT_2.isLinearCombinationOf V.toZeroStr B L := by
      refine ⟨hL.1, fun w hw => ?_⟩
      rcases (XBOOLE_0.def3 _ _ w).mp (hL.2 w hw) with hwB | hwv
      · exact hwB
      · have hw_eq : w = v := (TARSKI.def1 v w).mp hwv
        subst hw_eq
        exact absurd hLv0 (RLVECT_2.mem_Carrier_iff.mp hw).2
    exact hBind L hLB hSum
  · let a := FUNCT_1.apply L v
    let S := singleLC V v FUNCT_3.one
    let M := RLVECT_2.lcAdd V.toOneSorted L (RLVECT_2.lcSmul V.toOneSorted (-ᶜ a) S)
    have ⟨hS_of, hS_self, hS_ne⟩ := singleLC_spec (V := V) hv one_isReal
    have hS : RLVECT_2.isLinearCombination V.toZeroStr S := hS_of.1
    have hnegAR : XREAL_0.isReal (-ᶜ a) := XREAL_0.neg_isReal hLvR
    have hnegS : RLVECT_2.isLinearCombination V.toZeroStr (RLVECT_2.lcSmul V.toOneSorted (-ᶜ a) S) :=
      RLVECT_2.lcSmul_isLinearCombination hnegAR hS
    have hM_lc : RLVECT_2.isLinearCombination V.toZeroStr M :=
      RLVECT_2.lcAdd_isLinearCombination hL.1 hnegS
    have hM_of_B : RLVECT_2.isLinearCombinationOf V.toZeroStr B M := by
      refine ⟨hM_lc, fun w hw => ?_⟩
      have hwV : w ∈ V.carrier := (RLVECT_2.mem_Carrier_iff.mp hw).1
      have hMw_ne : FUNCT_1.apply M w ≠ ∅ := (RLVECT_2.mem_Carrier_iff.mp hw).2
      have hMw_eq : FUNCT_1.apply M w =
          FUNCT_1.apply L w +ᶜ ((-ᶜ a) *ᶜ FUNCT_1.apply S w) := by
        rw [(RLVECT_2.lcAdd_spec V.toOneSorted L _).2.2 _ hwV,
            (RLVECT_2.lcSmul_spec V.toOneSorted (-ᶜ a) S).2.2 _ hwV]
      by_cases hwv : w = v
      · subst hwv
        rw [hS_self,
            XCMPLX_0.mul_real hnegAR one_isReal,
            ARYTM_0.th19 hnegAR ((XREAL_0.def1 _).mp one_isReal) rfl,
            XCMPLX_0.def6 (XREAL_0.real_isComplex hLvR)] at hMw_eq
        exact absurd hMw_eq hMw_ne
      · have hLwR := lc_apply_isReal hL.1 hwV
        rw [hS_ne w hwV hwv,
            XCMPLX_0.mul_real hnegAR zero_isReal,
            ARYTM_0.th12 hnegAR zero_isReal rfl,
            XCMPLX_0.add_real hLwR zero_isReal,
            ARYTM_0.th11 hLwR zero_isReal rfl] at hMw_eq
        have hwC : w ∈ RLVECT_2.Carrier V.toOneSorted L :=
          RLVECT_2.mem_Carrier_iff.mpr ⟨hwV, hMw_eq ▸ hMw_ne⟩
        rcases (XBOOLE_0.def3 _ _ w).mp (hL.2 w hwC) with hwB | hw_s
        · exact hwB
        · exact absurd ((TARSKI.def1 v w).mp hw_s) hwv
    have hSumS : RLVECT_2.SumLC V S = v := by
      rw [RLVECT_2.th32 hV hv hS_of, hS_self]
      exact hV.2.2.2.2.2.2.2.2 v (mem_elem hv)
    have hSumM : RLVECT_2.SumLC V M = RLVECT_1.smul V (-ᶜ a) v := by
      rw [th1 hV hL.1 hnegS, hSum, th2 hV hnegAR hS, hSumS]
      exact (hV.2.1 (STRUCT_0.zero V.toZeroStr) _ (mem_elem (zero_mem hV))
          (mem_elem (smul_mem hV hnegAR hv))).trans
        (hV.2.2.2.1 _ (mem_elem (smul_mem hV hnegAR hv)))
    let invNegA := XCMPLX_0.inv (-ᶜ a)
    have hnegA_ne : (-ᶜ a) ≠ ∅ := fun h0 => hLv0 (XCMPLX_1.th134 (XREAL_0.real_isComplex hLvR) h0)
    have hinvR : XREAL_0.isReal invNegA := XREAL_0.inv_isReal hnegAR
    let N := RLVECT_2.lcSmul V.toOneSorted invNegA M
    have hN_of_B : RLVECT_2.isLinearCombinationOf V.toZeroStr B N :=
      RLVECT_2.th44 hinvR hM_of_B
    have hSumN : RLVECT_2.SumLC V N = v := by
      rw [th2 hV hinvR hM_lc, hSumM,
          ← hV.2.2.2.2.2.2.2.1 invNegA (-ᶜ a) v hinvR hnegAR (mem_elem hv),
          XCMPLX_0.mul_comm (XREAL_0.real_isComplex hinvR) (XREAL_0.real_isComplex hnegAR),
          (XCMPLX_0.def7 (XREAL_0.real_isComplex hnegAR)).1 hnegA_ne]
      exact hV.2.2.2.2.2.2.2.2 v (mem_elem hv)
    exact (hvnot ((th14 hV).mpr ⟨N, hN_of_B, hSumN.symm⟩)).elim

/-- Union of a non-empty chain of linearly independent sets is linearly independent. -/
private theorem chain_union_linIndep {V : RLVECT_1.RLSStruct.{u}}
    {Z : TarskiSet.{u}} (hZne : Z ≠ ∅) (hZch : ORDINAL1.isCLinear Z)
    (hZind : ∀ X, X ∈ Z → isLinearlyIndependent V X) :
    isLinearlyIndependent V (TARSKI.union Z) := by
  intro L hL hSum
  have hCfin : FINSET_1.isFinite (RLVECT_2.Carrier V.toOneSorted L) :=
    (mem_Fin_iff.mp (RLVECT_2.Carrier_mem_Fin hL.1)).2
  rcases finite_sub_chain_union hZne hZch hCfin hL.2 with ⟨X, hXZ, hCX⟩
  exact hZind X hXZ L ⟨hL.1, hCX⟩ hSum

/-- Mizar `RLVECT_3:24` (`Th24`): every linearly independent subset extends to a basis. -/
theorem th24 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hAind : isLinearlyIndependent V A) :
    ∃ B : TarskiSet.{u}, B ⊆ V.carrier ∧ A ⊆ B ∧ isLinearlyIndependent V B ∧ Lin hV B = V := by
  rcases XBOOLE_0.sch_separation (ZFMISC_1.bool V.carrier)
    (fun X => A ⊆ X ∧ isLinearlyIndependent V X) with ⟨Q, hQ⟩
  have hQne : Q ≠ ∅ := by
    intro h0
    have hAQ : A ∈ Q := (hQ A).mpr ⟨(ZFMISC_1.def1 V.carrier A).mpr hA, fun _ h => h, hAind⟩
    rw [h0] at hAQ
    exact (XBOOLE_0.empty_iff A).mp hAQ
  have hQchain : ∀ Z : TarskiSet.{u}, Z ≠ ∅ → Z ⊆ Q → ORDINAL1.isCLinear Z →
      TARSKI.union Z ∈ Q := by
    intro Z hZne hZQ hZch
    refine (hQ (TARSKI.union Z)).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, ?_, ?_⟩
    · intro x hx
      rcases (TARSKI.def4 Z x).mp hx with ⟨X, hxX, hXZ⟩
      exact ((ZFMISC_1.def1 _ _).mp ((hQ X).mp (hZQ X hXZ)).1) x hxX
    · rcases XBOOLE_0.th7 hZne with ⟨X, hXZ⟩
      have hAX : A ⊆ X := ((hQ X).mp (hZQ X hXZ)).2.1
      intro x hxA
      exact (TARSKI.def4 Z x).mpr ⟨X, hAX x hxA, hXZ⟩
    · exact chain_union_linIndep hZne hZch (fun X hXZ => ((hQ X).mp (hZQ X hXZ)).2.2)
  rcases ORDERS_1.th67 hQne hQchain with ⟨B, hBQ, hBmax⟩
  have hB : B ⊆ V.carrier := (ZFMISC_1.def1 _ _).mp ((hQ B).mp hBQ).1
  have hAB : A ⊆ B := ((hQ B).mp hBQ).2.1
  have hBind : isLinearlyIndependent V B := ((hQ B).mp hBQ).2.2
  refine ⟨B, hB, hAB, hBind, ?_⟩
  apply RLSUB_1.th33 hV (Lin_isSubspace hV B)
  intro v
  refine ⟨fun hv => (Lin_isSubspace hV B).2.1 v hv, fun hv => Classical.byContradiction fun hvnot => ?_⟩
  let B' := B ∪ TARSKI.singleton v
  have hB'sub : B' ⊆ V.carrier := fun x hx =>
    ((XBOOLE_0.def3 _ _ x).mp hx).elim (hB x) (fun h => ((TARSKI.def1 v x).mp h) ▸ hv)
  have hB'Q : B' ∈ Q := (hQ B').mpr
    ⟨(ZFMISC_1.def1 _ _).mpr hB'sub,
     fun x hx => (XBOOLE_0.def3 _ _ x).mpr (Or.inl (hAB x hx)),
     extend_linIndep_of_not_mem_Lin hV hBind hv hvnot⟩
  have hBB' : B ⊆ B' := XBOOLE_1.th7
  have hBeq : B = B' := Classical.byContradiction fun hne => hBmax B' hB'Q (Ne.symm hne) hBB'
  have hvB : v ∈ B := hBeq ▸ ((XBOOLE_0.def3 _ _ v).mpr (Or.inr ((TARSKI.def1 v v).mpr rfl)))
  exact hvnot (th15 hV hB hvB)

/-- Mizar `RLVECT_3:25` (`Th25`): every generating subset contains a basis. -/
theorem th25 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hLin : Lin hV A = V) :
    ∃ B : TarskiSet.{u}, B ⊆ V.carrier ∧ B ⊆ A ∧ isLinearlyIndependent V B ∧ Lin hV B = V := by
  rcases XBOOLE_0.sch_separation (ZFMISC_1.bool A)
    (fun X => isLinearlyIndependent V X) with ⟨Q, hQ⟩
  have hQne : Q ≠ ∅ := by
    intro h0
    have h0Q : ∅ ∈ Q := (hQ ∅).mpr ⟨(ZFMISC_1.def1 A ∅).mpr XBOOLE_1.th2, th7 V⟩
    rw [h0] at h0Q
    exact (XBOOLE_0.empty_iff ∅).mp h0Q
  have hQchain : ∀ Z : TarskiSet.{u}, Z ≠ ∅ → Z ⊆ Q → ORDINAL1.isCLinear Z →
      TARSKI.union Z ∈ Q := by
    intro Z hZne hZQ hZch
    refine (hQ (TARSKI.union Z)).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, ?_⟩
    · intro x hx
      rcases (TARSKI.def4 Z x).mp hx with ⟨X, hxX, hXZ⟩
      exact ((ZFMISC_1.def1 _ _).mp ((hQ X).mp (hZQ X hXZ)).1) x hxX
    · exact chain_union_linIndep hZne hZch (fun X hXZ => ((hQ X).mp (hZQ X hXZ)).2)
  rcases ORDERS_1.th67 hQne hQchain with ⟨B, hBQ, hBmax⟩
  have hBA : B ⊆ A := (ZFMISC_1.def1 _ _).mp ((hQ B).mp hBQ).1
  have hB : B ⊆ V.carrier := fun x hx => hA x (hBA x hx)
  have hBind : isLinearlyIndependent V B := ((hQ B).mp hBQ).2
  refine ⟨B, hB, hBA, hBind, ?_⟩
  have hAsubLinB : A ⊆ (Lin hV B).carrier := by
    intro v hvA
    refine Classical.byContradiction fun hvnot => ?_
    let B' := B ∪ TARSKI.singleton v
    have hB'A : B' ⊆ A := fun x hx =>
      ((XBOOLE_0.def3 _ _ x).mp hx).elim (hBA x) (fun h => ((TARSKI.def1 v x).mp h) ▸ hvA)
    have hB'Q : B' ∈ Q := (hQ B').mpr
      ⟨(ZFMISC_1.def1 _ _).mpr hB'A,
       extend_linIndep_of_not_mem_Lin hV hBind (hA v hvA) hvnot⟩
    have hBB' : B ⊆ B' := XBOOLE_1.th7
    have hBeq : B = B' := Classical.byContradiction fun hne => hBmax B' hB'Q (Ne.symm hne) hBB'
    have hvB : v ∈ B := hBeq ▸ ((XBOOLE_0.def3 _ _ v).mpr (Or.inr ((TARSKI.def1 v v).mpr rfl)))
    exact hvnot (th15 hV hB hvB)
  have hLinB_sub : RLSUB_1.isSubspace (Lin hV B) V := Lin_isSubspace hV B
  have hLinA_sub : RLSUB_1.isSubspace (Lin hV A) (Lin hV (Lin hV B).carrier) :=
    th20 hV hAsubLinB
  rw [hLin, th18 hV hLinB_sub rfl] at hLinA_sub
  exact RLSUB_1.th32 hV hLinB_sub (XBOOLE_0.def10.mpr ⟨hLinB_sub.2.1, hLinA_sub.2.1⟩)

/-- Mizar `RLVECT_3:def 3` (`Def3`): `I` is a basis of `V`. -/
def isBasis {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (I : TarskiSet.{u}) : Prop :=
  I ⊆ V.carrier ∧ isLinearlyIndependent V I ∧ Lin hV I = V

/-- Mizar `RLVECT_3:26`: every linearly independent subset extends to a basis of `V`. -/
theorem th26 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hAind : isLinearlyIndependent V A) :
    ∃ I : TarskiSet.{u}, isBasis hV I ∧ A ⊆ I := by
  rcases th24 hV hA hAind with ⟨B, hB, hAB, hBind, hLin⟩
  exact ⟨B, ⟨hB, hBind, hLin⟩, hAB⟩

/-- Mizar `RLVECT_3:27`: every generating subset contains a basis of `V`. -/
theorem th27 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hLin : Lin hV A = V) :
    ∃ I : TarskiSet.{u}, isBasis hV I ∧ I ⊆ A := by
  rcases th25 hV hA hLin with ⟨B, hB, hBA, hBind, hLinB⟩
  exact ⟨B, ⟨hB, hBind, hLinB⟩, hBA⟩

-- ============================================================================
-- Auxiliary Theorems (th28–th34)
-- ============================================================================

/-- Mizar `RLVECT_3:28`: if `∅ ∉ M`, the domain of a choice function on `M` is `M`. -/
theorem th28 {M CF : TarskiSet.{u}} (hCF : ORDERS_1.isChoiceFunctionOf CF M)
    (h0 : (∅ : TarskiSet.{u}) ∉ M) :
    RELAT_1.dom CF = M := by
  by_cases hM : M = ∅
  · subst hM
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
    rcases (RELAT_1.dom_iff CF x).mp hx with ⟨y, hxy⟩
    exact (ZFMISC_1.th87.mp (hCF.1.1.2 _ hxy)).1
  · have hUne : TARSKI.union M ≠ ∅ := by
      intro hU0
      rcases XBOOLE_0.th7 hM with ⟨X, hXM⟩
      have hX0 : X = ∅ := by
        apply TARSKI.extensionality; intro x
        refine ⟨fun hx => ?_, fun hx => ((XBOOLE_0.empty_iff x).mp hx).elim⟩
        have hxU : x ∈ TARSKI.union M := (TARSKI.def4 M x).mpr ⟨X, hx, hXM⟩
        rw [hU0] at hxU
        exact hxU
      exact h0 (hX0 ▸ hXM)
    exact hCF.1.2.1 hUne

/-- Mizar `RLVECT_3:29`: `x ∈ (0).V ↔ x = 0.V`. -/
theorem th29 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x : TarskiSet.{u}} :
    x ∈ (RLSUB_1.ZeroSubspace hV).carrier ↔ x = STRUCT_0.zero V.toZeroStr := by
  change x ∈ TARSKI.singleton (STRUCT_0.zero V.toZeroStr) ↔ x = STRUCT_0.zero V.toZeroStr
  exact TARSKI.def1 (STRUCT_0.zero V.toZeroStr) x

/-- Mizar `RLVECT_3:30`: `W1 ⊆ W3 → W1 /\ W2 ⊆ W3`. -/
theorem th30 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW1 : RLSUB_1.isSubspace W1 V) (hW2 : RLSUB_1.isSubspace W2 V)
    (hW3 : RLSUB_1.isSubspace W3 V) (h13 : RLSUB_1.isSubspace W1 W3) :
    RLSUB_1.isSubspace (RLSUB_2.subMeet hV hW1 hW2) W3 := by
  apply RLSUB_1.th28 (RLSUB_2.subMeet_isSubspace hV hW1 hW2) hW3
  intro x hx
  rw [RLSUB_2.subMeet_carrier] at hx
  exact h13.2.1 x ((XBOOLE_0.def4 _ _ x).mp hx).1

/-- Mizar `RLVECT_3:31`: `W1 ⊆ W2 ∧ W1 ⊆ W3 → W1 ⊆ W2 /\ W3`. -/
theorem th31 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW1 : RLSUB_1.isSubspace W1 V) (hW2 : RLSUB_1.isSubspace W2 V)
    (hW3 : RLSUB_1.isSubspace W3 V)
    (h12 : RLSUB_1.isSubspace W1 W2) (h13 : RLSUB_1.isSubspace W1 W3) :
    RLSUB_1.isSubspace W1 (RLSUB_2.subMeet hV hW2 hW3) := by
  apply RLSUB_1.th28 hW1 (RLSUB_2.subMeet_isSubspace hV hW2 hW3)
  intro x hx
  rw [RLSUB_2.subMeet_carrier]
  exact (XBOOLE_0.def4 _ _ x).mpr ⟨h12.2.1 x hx, h13.2.1 x hx⟩

/-- Mizar `RLVECT_3:32`: `W1 ⊆ W3 ∧ W2 ⊆ W3 → W1 + W2 ⊆ W3`. -/
theorem th32 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW1 : RLSUB_1.isSubspace W1 V) (hW2 : RLSUB_1.isSubspace W2 V)
    (hW3 : RLSUB_1.isSubspace W3 V)
    (h13 : RLSUB_1.isSubspace W1 W3) (h23 : RLSUB_1.isSubspace W2 W3) :
    RLSUB_1.isSubspace (RLSUB_2.subAdd hV hW1 hW2) W3 := by
  apply RLSUB_1.th28 (RLSUB_2.subAdd_isSubspace hV hW1 hW2) hW3
  intro x hx
  rcases (RLSUB_2.th1 hV hW1 hW2).mp hx with ⟨u, v, hu, hv, rfl⟩
  exact RLSUB_1.th20 hW3 (h13.2.1 u hu) (h23.2.1 v hv)

/-- Mizar `RLVECT_3:33`: `W1 ⊆ W2 → W1 ⊆ W2 + W3`. -/
theorem th33 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    (hW1 : RLSUB_1.isSubspace W1 V) (hW2 : RLSUB_1.isSubspace W2 V)
    (hW3 : RLSUB_1.isSubspace W3 V) (h12 : RLSUB_1.isSubspace W1 W2) :
    RLSUB_1.isSubspace W1 (RLSUB_2.subAdd hV hW2 hW3) := by
  apply RLSUB_1.th28 hW1 (RLSUB_2.subAdd_isSubspace hV hW2 hW3)
  intro x hx
  have hx2 : x ∈ W2.carrier := h12.2.1 x hx
  have h03 : STRUCT_0.zero V.toZeroStr ∈ W3.carrier := RLSUB_1.th17 hW3
  refine (RLSUB_2.th1 hV hW2 hW3).mpr ⟨x, STRUCT_0.zero V.toZeroStr, hx2, h03, ?_⟩
  exact (hV.2.2.2.1 x (mem_elem (hW2.2.1 x hx2))).symm

/-- Mizar `RLVECT_3:34`: `f (#) (F ^ G) = (f (#) F) ^ (f (#) G)`. -/
theorem th34 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {f F G : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f V.carrier NUMBERS.REAL)
    (hF : FINSEQ_1.isFinSequenceOf V.carrier F)
    (hG : FINSEQ_1.isFinSequenceOf V.carrier G) :
    RLVECT_2.lcApply V f (FINSEQ_1.concat F G) =
      FINSEQ_1.concat (RLVECT_2.lcApply V f F) (RLVECT_2.lcApply V f G) := by
  have hFG_seq : FINSEQ_1.isFinSequence (FINSEQ_1.concat F G) :=
    FINSEQ_1.concat_isFinSequence hF.1 hG.1
  have hdef7 := FINSEQ_1.def7 hF.1 hG.1
  have hFG : FINSEQ_1.isFinSequenceOf V.carrier (FINSEQ_1.concat F G) := by
    refine ⟨hFG_seq, fun y hy => ?_⟩
    rcases (FUNCT_1.def3 hFG_seq.1.2).mp hy with ⟨k, hkDom, rfl⟩
    have hkNat : ORDINAL1.isNatural k :=
      (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hFG_seq k hkDom)
    rcases FINSEQ_1.th25 hF.1 hG.1 hkNat hkDom with hkF | ⟨j, _, hjG, rfl⟩
    · rw [hdef7.2.1 k hkF]
      exact hF.2 _ ((FUNCT_1.def3 hF.1.1.2).mpr ⟨k, hkF, rfl⟩)
    · rw [hdef7.2.2 j hjG]
      exact hG.2 _ ((FUNCT_1.def3 hG.1.1.2).mpr ⟨j, hjG, rfl⟩)
  have ⟨hL_seq, hL_len⟩ := RLVECT_2.lcApply_isFinSequenceOf hV.1 hf hFG
  have ⟨hF'_seq, hF'_len⟩ := RLVECT_2.lcApply_isFinSequenceOf hV.1 hf hF
  have ⟨hG'_seq, hG'_len⟩ := RLVECT_2.lcApply_isFinSequenceOf hV.1 hf hG
  have hL_sp := RLVECT_2.lcApply_spec V f (FINSEQ_1.concat F G)
  have hF'_sp := RLVECT_2.lcApply_spec V f F
  have hG'_sp := RLVECT_2.lcApply_spec V f G
  have hC_seq : FINSEQ_1.isFinSequence (FINSEQ_1.concat (RLVECT_2.lcApply V f F) (RLVECT_2.lcApply V f G)) :=
    FINSEQ_1.concat_isFinSequence hF'_seq.1 hG'_seq.1
  have hdef7' := FINSEQ_1.def7 hF'_seq.1 hG'_seq.1
  have hdomEq : RELAT_1.dom (RLVECT_2.lcApply V f (FINSEQ_1.concat F G)) =
      RELAT_1.dom (FINSEQ_1.concat (RLVECT_2.lcApply V f F) (RLVECT_2.lcApply V f G)) := by
    rw [hL_sp.2.1, hdef7.1, hdef7'.1, hF'_len, hG'_len]
  refine FUNCT_1.th2 hL_seq.1.1 hC_seq.1 hdomEq fun k hk => ?_
  have hkDom : k ∈ RELAT_1.dom (FINSEQ_1.concat F G) := hL_sp.2.1 ▸ hk
  have hkNat : ORDINAL1.isNatural k :=
    (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hFG_seq k hkDom)
  rw [hL_sp.2.2 k hkDom]
  rcases FINSEQ_1.th25 hF.1 hG.1 hkNat hkDom with hkF | ⟨j, _, hjG, rfl⟩
  · have hkF' : k ∈ RELAT_1.dom (RLVECT_2.lcApply V f F) := hF'_sp.2.1.symm ▸ hkF
    rw [hdef7.2.1 k hkF, hdef7'.2.1 k hkF', hF'_sp.2.2 k hkF]
  · have hjG' : j ∈ RELAT_1.dom (RLVECT_2.lcApply V f G) := hG'_sp.2.1.symm ▸ hjG
    rw [hdef7.2.2 j hjG, ← hF'_len, hdef7'.2.2 j hjG', hG'_sp.2.2 j hjG]

end RLVECT_3
