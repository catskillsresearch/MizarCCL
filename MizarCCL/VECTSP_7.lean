module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.ORDERS_1
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.VECTSP_1
public import MizarCCL.VECTSP_4
public import MizarCCL.VECTSP_5
public import MizarCCL.VECTSP_6

/-!
# VECTSP_7 — Basis of Vector Space

Lean 4 translation of Mizar `VECTSP_7` (`vendor/mml/vectsp_7.miz`).
-/

@[expose] public section

namespace VECTSP_7

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

private theorem zero_mem_F {F : STRUCT_0.ZeroStr.{u}} (hne : F.carrier ≠ ∅) :
    STRUCT_0.zero F ∈ F.carrier :=
  elem_mem hne F.zeroF_elem

private theorem one_mem_F {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ ∅) :
    STRUCT_0.one F.toOneStr ∈ F.carrier :=
  elem_mem hne F.oneF_elem

private theorem zero_mem_V {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hne : V.carrier ≠ ∅) : STRUCT_0.zero V.toZeroStr ∈ V.carrier :=
  elem_mem hne V.zeroF_elem

private theorem neg_mem_F {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ ∅)
    {a : TarskiSet.{u}} : ALGSTR_0.neg F.toAddLoopStr a ∈ F.carrier :=
  elem_mem hne (ALGSTR_0.neg_isElement F.toAddLoopStr a)

private theorem mul_mem_F {F : ALGSTR_0.DoubleLoopStr.{u}} (hne : F.carrier ≠ ∅)
    {a b : TarskiSet.{u}} (ha : a ∈ F.carrier) (hb : b ∈ F.carrier) :
    ALGSTR_0.mul F.toMultMagma a b ∈ F.carrier :=
  elem_mem hne (ALGSTR_0.mul_isElement F.toMultMagma (mem_elem ha) (mem_elem hb))

private theorem smul_mem_V {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hFne : F.carrier ≠ ∅) (hVne : V.carrier ≠ ∅)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hv : v ∈ V.carrier) :
    VECTSP_1.smul V a v ∈ V.carrier :=
  elem_mem hVne (VECTSP_1.smul_isElement V hFne hVne (mem_elem ha) (mem_elem hv))

private theorem one_ne_zero_F {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF) :
    STRUCT_0.one GF.toOneStr ≠ STRUCT_0.zero GF.toZeroStr :=
  fun h => hF.2.2.2.2.2.2.2.2.2.2 h.symm

private theorem field_left_inv {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {a : TarskiSet.{u}} (ha : a ∈ GF.carrier) (ha0 : a ≠ STRUCT_0.zero GF.toZeroStr) :
    ∃ b, b ∈ GF.carrier ∧ ALGSTR_0.mul GF.toMultMagma b a = STRUCT_0.one GF.toOneStr := by
  rcases hF.2.2.2.2.2.2.2.2.2.1 a (mem_elem ha) ha0 with ⟨b, hb, hba⟩
  exact ⟨b, elem_mem hF.1 hb, hba⟩

/-- Single-point linear combination sending `u ↦ a` and every other vector to `0.GF`. -/
private theorem exists_singleton_lc {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {u a : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (ha : a ∈ GF.carrier) :
    ∃ L, VECTSP_6.isLinearCombinationOf GF V (TARSKI.singleton u) L ∧
      FUNCT_1.apply L u = a ∧
      ∀ v, v ∈ V.carrier → v ≠ u → FUNCT_1.apply L v = STRUCT_0.zero GF := by
  let gfn : TarskiSet.{u} → TarskiSet.{u} := fun v =>
    @dite _ (v = u) (Classical.propDecidable _) (fun _ => a) (fun _ => STRUCT_0.zero GF)
  rcases FUNCT_1.sch_Lambda V.carrier gfn with ⟨L, hLfn, hLdom, hLapp⟩
  have hLof : FUNCT_2.isFunctionOf L V.carrier GF.carrier := by
    refine ⟨⟨hLfn, ?_⟩, fun _ => hLdom, fun h => absurd h hFne⟩
    intro z hz
    rcases hLfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hLdom ▸ (RELAT_1.dom_iff L x).mpr ⟨y, hz⟩
    have hy : y = gfn x := (hLfn.2 x y _ hz (FUNCT_1.def2.1 (hLdom.symm ▸ hx))).trans (hLapp x hx)
    rw [hy]
    refine ZFMISC_1.th87.mpr ⟨hx, ?_⟩
    unfold gfn; split
    · exact ha
    · exact zero_mem_F hFne
  have hLlc : VECTSP_6.isLinearCombination GF V L := by
    refine ⟨hLof, TARSKI.singleton u, fun x hx => (TARSKI.def1 u x).mp hx ▸ hu,
      FINSET_1.singleton_isFinite u, fun v hv hnv => ?_⟩
    rw [hLapp v hv]
    unfold gfn; rw [dite_eq_right (fun h => hnv ((TARSKI.def1 u v).mpr h))]
  have hCsub : VECTSP_6.Carrier GF V L ⊆ TARSKI.singleton u := by
    intro v hv
    rcases VECTSP_6.mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
    rw [hLapp v hvV] at hne
    unfold gfn at hne
    exact Classical.byContradiction fun hnu => by
      rw [dite_eq_right (fun h => hnu ((TARSKI.def1 u v).mpr h))] at hne
      exact hne rfl
  refine ⟨L, ⟨hLlc, hCsub⟩, ?_, fun v hv hvu => ?_⟩
  · rw [hLapp u hu]; unfold gfn; rw [dite_eq_left rfl]
  · rw [hLapp v hv]; unfold gfn; rw [dite_eq_right hvu]

/-- Two-point linear combination sending `u ↦ a`, `w ↦ b` for `u ≠ w`. -/
private theorem exists_pair_lc {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {u w a b : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (hw : w ∈ V.carrier) (huw : u ≠ w)
    (ha : a ∈ GF.carrier) (hb : b ∈ GF.carrier) :
    ∃ L, VECTSP_6.isLinearCombinationOf GF V (TARSKI.upair u w) L ∧
      FUNCT_1.apply L u = a ∧ FUNCT_1.apply L w = b := by
  let gfn : TarskiSet.{u} → TarskiSet.{u} := fun v =>
    @dite _ (v = u) (Classical.propDecidable _) (fun _ => a)
      (fun _ => @dite _ (v = w) (Classical.propDecidable _) (fun _ => b) (fun _ => STRUCT_0.zero GF))
  rcases FUNCT_1.sch_Lambda V.carrier gfn with ⟨L, hLfn, hLdom, hLapp⟩
  have hLof : FUNCT_2.isFunctionOf L V.carrier GF.carrier := by
    refine ⟨⟨hLfn, ?_⟩, fun _ => hLdom, fun h => absurd h hFne⟩
    intro z hz
    rcases hLfn.1 z hz with ⟨x, y, rfl⟩
    have hx : x ∈ V.carrier := hLdom ▸ (RELAT_1.dom_iff L x).mpr ⟨y, hz⟩
    have hy : y = gfn x := (hLfn.2 x y _ hz (FUNCT_1.def2.1 (hLdom.symm ▸ hx))).trans (hLapp x hx)
    rw [hy]
    refine ZFMISC_1.th87.mpr ⟨hx, ?_⟩
    unfold gfn; split
    · exact ha
    · split
      · exact hb
      · exact zero_mem_F hFne
  have hPsub : TARSKI.upair u w ⊆ V.carrier := fun x hx =>
    ((TARSKI.def2 u w x).mp hx).elim (fun h => h ▸ hu) (fun h => h ▸ hw)
  have hLlc : VECTSP_6.isLinearCombination GF V L := by
    refine ⟨hLof, TARSKI.upair u w, hPsub, FINSET_1.upair_isFinite u w, fun v hv hnv => ?_⟩
    rw [hLapp v hv]
    unfold gfn
    rw [dite_eq_right (fun h => hnv ((TARSKI.def2 u w v).mpr (Or.inl h))),
        dite_eq_right (fun h => hnv ((TARSKI.def2 u w v).mpr (Or.inr h)))]
  have hCsub : VECTSP_6.Carrier GF V L ⊆ TARSKI.upair u w := by
    intro v hv
    rcases VECTSP_6.mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
    rw [hLapp v hvV] at hne
    unfold gfn at hne
    exact Classical.byContradiction fun hnp => by
      rw [dite_eq_right (fun h => hnp ((TARSKI.def2 u w v).mpr (Or.inl h))),
          dite_eq_right (fun h => hnp ((TARSKI.def2 u w v).mpr (Or.inr h)))] at hne
      exact hne rfl
  refine ⟨L, ⟨hLlc, hCsub⟩, ?_, ?_⟩
  · rw [hLapp u hu]; unfold gfn; rw [dite_eq_left rfl]
  · rw [hLapp w hw]; unfold gfn; rw [dite_eq_right huw.symm, dite_eq_left rfl]

-- ============================================================================
-- Section 1: Linear Independence (Def1, Registrations, Th1 - Th6)
-- ============================================================================

/-- Mizar `VECTSP_7:def 1`: `A` is linearly independent in `V`. -/
def isLinearlyIndependent (GF : STRUCT_0.ZeroStr.{u})
    (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) (A : TarskiSet.{u}) : Prop :=
  ∀ L, VECTSP_6.isLinearCombinationOf GF V A L →
    VECTSP_6.SumLC GF V L = STRUCT_0.zero V.toZeroStr →
    VECTSP_6.Carrier GF V L = (∅ : TarskiSet.{u})

/-- Registration: the empty subset is linearly independent. -/
theorem empty_isLinearlyIndependent (GF : STRUCT_0.ZeroStr.{u})
    (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) :
    isLinearlyIndependent GF V (∅ : TarskiSet.{u}) := by
  intro L hL _
  exact XBOOLE_1.th3 hL.2

/-- Registration: existence of a finite linearly independent subset of `V`. -/
theorem exists_finite_linearlyIndependent (GF : STRUCT_0.ZeroStr.{u})
    (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) :
    ∃ A, A ⊆ V.carrier ∧ FINSET_1.isFinite A ∧ isLinearlyIndependent GF V A :=
  ⟨∅, XBOOLE_1.th2, FINSET_1.empty_isFinite, empty_isLinearlyIndependent GF V⟩

/-- Mizar `VECTSP_7:1`: subset of a linearly independent set is linearly independent. -/
theorem th1 {GF : STRUCT_0.ZeroStr.{u}} {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted}
    {A B : TarskiSet.{u}} (hAB : A ⊆ B) (hB : isLinearlyIndependent GF V B) :
    isLinearlyIndependent GF V A :=
  fun L hL hSum => hB L (VECTSP_6.th4 hAB hL) hSum

/-- Mizar `VECTSP_7:2`: a linearly independent set does not contain `0.V`. -/
theorem th2 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hA : isLinearlyIndependent GF.toZeroStr V A) :
    STRUCT_0.zero V.toZeroStr ∉ A := by
  intro h0A
  rcases exists_singleton_lc hF.1 (zero_mem_V hV.1) (one_mem_F hF.1) with ⟨L, hL, hL0, _⟩
  have hLA : VECTSP_6.isLinearCombinationOf GF.toZeroStr V A L :=
    VECTSP_6.th4 (fun x hx => (TARSKI.def1 _ x).mp hx ▸ h0A) hL
  have hSum : VECTSP_6.SumLC GF.toZeroStr V L = STRUCT_0.zero V.toZeroStr := by
    rw [VECTSP_6.th17 hF hV (zero_mem_V hV.1) hL, hL0]
    exact hV.2.2.2.2.2.2.2.2 _ V.zeroF_elem
  have hC0 := hA L hLA hSum
  have hmem : STRUCT_0.zero V.toZeroStr ∈ VECTSP_6.Carrier GF.toZeroStr V L :=
    VECTSP_6.mem_Carrier_iff.mpr ⟨zero_mem_V hV.1, hL0 ▸ one_ne_zero_F hF⟩
  rw [hC0] at hmem
  exact (XBOOLE_0.empty_iff _).mp hmem

/-- Mizar `VECTSP_7:3`: `{v} is linearly-independent ↔ v ≠ 0.V`. -/
theorem th3 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    isLinearlyIndependent GF.toZeroStr V (TARSKI.singleton v) ↔
      v ≠ STRUCT_0.zero V.toZeroStr := by
  constructor
  · intro hind hv0
    exact th2 hF hV hind (hv0 ▸ (TARSKI.def1 v v).mpr rfl)
  · intro hv0 L hL hSum
    rw [VECTSP_6.th17 hF hV hv hL] at hSum
    rcases (VECTSP_1.th15 hF hV (mem_elem (VECTSP_6.lc_apply_mem hF.1 hL.1 hv)) (mem_elem hv)).mp hSum with hLv0 | hv0'
    · apply TARSKI.extensionality; intro x
      constructor
      · intro hx
        have hxv : x = v := (TARSKI.def1 v x).mp (hL.2 x hx)
        subst hxv
        exact False.elim ((VECTSP_6.mem_Carrier_iff.mp hx).2 hLv0)
      · intro hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
    · exact absurd hv0' hv0

/-- Mizar `VECTSP_7:4`: `{v1, v2} is linearly-independent → v1 ≠ 0.V`. -/
theorem th4 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v1 v2 : TarskiSet.{u}}
    (hind : isLinearlyIndependent GF.toZeroStr V (TARSKI.upair v1 v2)) :
    v1 ≠ STRUCT_0.zero V.toZeroStr :=
  fun h0 => th2 hF hV hind (h0 ▸ (TARSKI.def2 v1 v2 v1).mpr (Or.inl rfl))

/-- Mizar `VECTSP_7:6`: `v1 ≠ v2 ∧ {v1, v2} linearly-independent ↔ ∀ a b, a*v1 + b*v2 = 0 → a = 0 ∧ b = 0`. -/
theorem th6 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v1 v2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) :
    (v1 ≠ v2 ∧ isLinearlyIndependent GF.toZeroStr V (TARSKI.upair v1 v2)) ↔
      ∀ a b, a ∈ GF.carrier → b ∈ GF.carrier →
        ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V a v1) (VECTSP_1.smul V b v2) =
          STRUCT_0.zero V.toZeroStr →
        a = STRUCT_0.zero GF.toZeroStr ∧ b = STRUCT_0.zero GF.toZeroStr := by
  constructor
  · rintro ⟨hne, hind⟩ a b ha hb hsum
    rcases exists_pair_lc hF.1 hv1 hv2 hne ha hb with ⟨L, hL, hL1, hL2⟩
    have hSumL : VECTSP_6.SumLC GF.toZeroStr V L = STRUCT_0.zero V.toZeroStr := by
      rw [VECTSP_6.th18 hF hV hv1 hv2 hne hL, hL1, hL2]; exact hsum
    have hC0 := hind L hL hSumL
    refine ⟨Classical.byContradiction fun ha0 => ?_, Classical.byContradiction fun hb0 => ?_⟩
    · have h1 : v1 ∈ VECTSP_6.Carrier GF.toZeroStr V L :=
        VECTSP_6.mem_Carrier_iff.mpr ⟨hv1, hL1 ▸ ha0⟩
      rw [hC0] at h1; exact (XBOOLE_0.empty_iff _).mp h1
    · have h2 : v2 ∈ VECTSP_6.Carrier GF.toZeroStr V L :=
        VECTSP_6.mem_Carrier_iff.mpr ⟨hv2, hL2 ▸ hb0⟩
      rw [hC0] at h2; exact (XBOOLE_0.empty_iff _).mp h2
  · intro hall
    have hne : v1 ≠ v2 := by
      intro heq; subst heq
      have h10 := (hall (STRUCT_0.one GF.toOneStr) (ALGSTR_0.neg GF.toAddLoopStr (STRUCT_0.one GF.toOneStr))
        (one_mem_F hF.1) (neg_mem_F hF.1) ?_).1
      · exact one_ne_zero_F hF h10
      · rw [hV.2.2.2.2.2.2.2.2 v1 (mem_elem hv1),
            (VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
              hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
              (mem_elem (one_mem_F hF.1)) (mem_elem hv1)).2.1]
        exact (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hv1)).1
    refine ⟨hne, fun L hL hSum => ?_⟩
    rw [VECTSP_6.th18 hF hV hv1 hv2 hne hL] at hSum
    have ⟨hL1, hL2⟩ := hall (FUNCT_1.apply L v1) (FUNCT_1.apply L v2)
      (VECTSP_6.lc_apply_mem hF.1 hL.1 hv1) (VECTSP_6.lc_apply_mem hF.1 hL.1 hv2) hSum
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (TARSKI.def2 v1 v2 x).mp (hL.2 x hx) with rfl | rfl
      · exact False.elim ((VECTSP_6.mem_Carrier_iff.mp hx).2 hL1)
      · exact False.elim ((VECTSP_6.mem_Carrier_iff.mp hx).2 hL2)
    · intro hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)

/-- Mizar `VECTSP_7:5`: `v1 ≠ v2 ∧ {v1, v2} linearly-independent ↔ v2 ≠ 0.V ∧ ∀ a, v1 ≠ a * v2`. -/
theorem th5 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v1 v2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) :
    (v1 ≠ v2 ∧ isLinearlyIndependent GF.toZeroStr V (TARSKI.upair v1 v2)) ↔
      (v2 ≠ STRUCT_0.zero V.toZeroStr ∧ ∀ a, a ∈ GF.carrier → v1 ≠ VECTSP_1.smul V a v2) := by
  rw [th6 hF hV hv1 hv2]
  constructor
  · intro hall
    refine ⟨?_, fun a ha heq => ?_⟩
    · intro hv20
      have h01 := (hall (STRUCT_0.zero GF.toZeroStr) (STRUCT_0.one GF.toOneStr)
        (zero_mem_F hF.1) (one_mem_F hF.1) ?_).2
      · exact one_ne_zero_F hF h01
      · rw [(VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
              hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
              (mem_elem (zero_mem_F hF.1)) (mem_elem hv1)).1,
            hv20, hV.2.2.2.2.2.2.2.2 _ (mem_elem (zero_mem_V hV.1))]
        exact hV.2.2.2.1 _ (mem_elem (zero_mem_V hV.1))
    · have h1 := (hall (STRUCT_0.one GF.toOneStr) (ALGSTR_0.neg GF.toAddLoopStr a)
        (one_mem_F hF.1) (neg_mem_F hF.1) ?_).1
      · exact one_ne_zero_F hF h1
      · rw [hV.2.2.2.2.2.2.2.2 v1 (mem_elem hv1), heq,
            ← hV.2.2.2.2.2.2.1 a (ALGSTR_0.neg GF.toAddLoopStr a) v2
              (mem_elem ha) (mem_elem (neg_mem_F hF.1)) (mem_elem hv2),
            (RLVECT_1.th5 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mem_elem ha)).1]
        exact (VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
          hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
          (mem_elem (zero_mem_F hF.1)) (mem_elem hv2)).1
  · rintro ⟨hv20, hno⟩ a b ha hb hsum
    by_cases ha0 : a = STRUCT_0.zero GF.toZeroStr
    · subst ha0
      rw [(VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
            hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
            (mem_elem (zero_mem_F hF.1)) (mem_elem hv1)).1,
          hV.2.1 _ _ (mem_elem (zero_mem_V hV.1)) (mem_elem (smul_mem_V hF.1 hV.1 hb hv2)),
          hV.2.2.2.1 _ (mem_elem (smul_mem_V hF.1 hV.1 hb hv2))] at hsum
      rcases (VECTSP_1.th15 hF hV (mem_elem hb) (mem_elem hv2)).mp hsum with rfl | hv2'
      · exact ⟨rfl, rfl⟩
      · exact absurd hv2' hv20
    · exfalso
      rcases field_left_inv hF ha ha0 with ⟨ainv, hainv, hainv_a⟩
      have hneg : VECTSP_1.smul V a v1 = ALGSTR_0.neg V.toAddLoopStr (VECTSP_1.smul V b v2) :=
        ((VECTSP_1.th16 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
          (mem_elem (smul_mem_V hF.1 hV.1 hb hv2)) (mem_elem (smul_mem_V hF.1 hV.1 ha hv1))).mp
          ((hV.2.1 _ _ (mem_elem (smul_mem_V hF.1 hV.1 hb hv2))
            (mem_elem (smul_mem_V hF.1 hV.1 ha hv1))).trans hsum)).symm
      have hnegb : ALGSTR_0.neg V.toAddLoopStr (VECTSP_1.smul V b v2) =
          VECTSP_1.smul V (ALGSTR_0.neg GF.toAddLoopStr b) v2 := by
        rw [← (VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1
              hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2
              (mem_elem (one_mem_F hF.1)) (mem_elem (smul_mem_V hF.1 hV.1 hb hv2))).2.1,
            ← hV.2.2.2.2.2.2.2.1 _ b v2 (mem_elem (neg_mem_F hF.1)) (mem_elem hb) (mem_elem hv2),
            VECTSP_6.th48 hF hb]
      rw [hnegb] at hneg
      have hmul := congrArg (VECTSP_1.smul V ainv) hneg
      rw [← hV.2.2.2.2.2.2.2.1 ainv a v1 (mem_elem hainv) (mem_elem ha) (mem_elem hv1),
          hainv_a, hV.2.2.2.2.2.2.2.2 v1 (mem_elem hv1),
          ← hV.2.2.2.2.2.2.2.1 ainv (ALGSTR_0.neg GF.toAddLoopStr b) v2
            (mem_elem hainv) (mem_elem (neg_mem_F hF.1)) (mem_elem hv2)] at hmul
      exact hno _ (mul_mem_F hF.1 hainv (neg_mem_F hF.1)) hmul

-- ============================================================================
-- Section 2: Linear Span `Lin(A)` (Def2, Th7 - Th16)
-- ============================================================================

noncomputable def linCarrier (GF : STRUCT_0.ZeroStr.{u})
    (V : VECTSP_1.VectSpStr.{u} GF.toOneSorted) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ L, VECTSP_6.isLinearCombinationOf GF V A L ∧ x = VECTSP_6.SumLC GF V L))

theorem mem_linCarrier_iff {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr)
    {A x : TarskiSet.{u}} :
    x ∈ linCarrier GF V A ↔ ∃ L, VECTSP_6.isLinearCombinationOf GF V A L ∧ x = VECTSP_6.SumLC GF V L := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun y => ∃ L, VECTSP_6.isLinearCombinationOf GF V A L ∧ y = VECTSP_6.SumLC GF V L)) x
  constructor
  · intro h; exact (hspec.mp h).2
  · rintro ⟨L, hL, rfl⟩
    exact hspec.mpr ⟨VECTSP_6.SumLC_mem hFne hVne hab hass h0 hL.1, L, hL, rfl⟩

theorem linCarrier_sub {GF : STRUCT_0.ZeroStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (A : TarskiSet.{u}) :
    linCarrier GF V A ⊆ V.carrier :=
  fun x hx => ((Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun y => ∃ L, VECTSP_6.isLinearCombinationOf GF V A L ∧ y = VECTSP_6.SumLC GF V L)) x).mp hx).1

theorem linCarrier_ne {GF : STRUCT_0.ZeroStr.{u}} (hFne : GF.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (h0 : RLVECT_1.isRightZeroed V.toAddLoopStr) (A : TarskiSet.{u}) :
    linCarrier GF V A ≠ ∅ := by
  have hmem : STRUCT_0.zero V.toZeroStr ∈ linCarrier GF V A :=
    (mem_linCarrier_iff hFne hVne hab hass h0).mpr
      ⟨VECTSP_6.ZeroLC GF V, VECTSP_6.th5 hFne V A, (VECTSP_6.th15 hFne hVne hab hass h0).symm⟩
  exact fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hmem)

theorem linCarrier_lc {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V) (A : TarskiSet.{u}) :
    VECTSP_4.isLinearlyClosed V (linCarrier GF.toZeroStr V A) := by
  constructor
  · intro u v _ _ hu hv
    rcases (mem_linCarrier_iff hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).mp hu with ⟨L1, hL1, rfl⟩
    rcases (mem_linCarrier_iff hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).mp hv with ⟨L2, hL2, rfl⟩
    exact (mem_linCarrier_iff hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).mpr
      ⟨VECTSP_6.lcAdd GF.toAddLoopStr V L1 L2, VECTSP_6.th24 hF hL1 hL2,
       (VECTSP_6.th44 hF hV hL1.1 hL2.1).symm⟩
  · intro a v ha _ hv
    rcases (mem_linCarrier_iff hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).mp hv with ⟨L, hL, rfl⟩
    exact (mem_linCarrier_iff hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).mpr
      ⟨VECTSP_6.lcSmul GF V a L, VECTSP_6.th31 hF ha hL, (VECTSP_6.th45 hF hV ha hL.1).symm⟩

/-- Mizar `VECTSP_7:def 2`: linear span `Lin(A)` as a subspace of `V`. -/
noncomputable def Lin {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V) (A : TarskiSet.{u}) :
    VECTSP_1.VectSpStr.{u} GF.toOneSorted :=
  VECTSP_4.mkSubspace (VECTSP_4.isField_isRing hF) hV
    (linCarrier_sub A)
    (linCarrier_ne hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 A)
    (linCarrier_lc hF hV A)

theorem Lin_isSubspace {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V) (A : TarskiSet.{u}) :
    VECTSP_4.isSubspace (Lin hF hV A) V :=
  VECTSP_4.mkSubspace_isSubspace (VECTSP_4.isField_isRing hF) hV
    (linCarrier_sub A)
    (linCarrier_ne hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 A)
    (linCarrier_lc hF hV A)

/-- Mizar `VECTSP_7:7`: `x ∈ Lin(A) ↔ ∃ l : Linear_Combination of A, x = Sum(l)`. -/
theorem th7 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A x : TarskiSet.{u}} :
    x ∈ (Lin hF hV A).carrier ↔
      ∃ L, VECTSP_6.isLinearCombinationOf GF.toZeroStr V A L ∧ x = VECTSP_6.SumLC GF.toZeroStr V L :=
  mem_linCarrier_iff hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1

/-- Mizar `VECTSP_7:8`: `x ∈ A → x ∈ Lin(A)` (for `A ⊆ V.carrier`). -/
theorem th8 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A x : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hx : x ∈ A) :
    x ∈ (Lin hF hV A).carrier := by
  have hxV := hA x hx
  rcases exists_singleton_lc hF.1 hxV (one_mem_F hF.1) with ⟨L, hL, hLx, _⟩
  refine (th7 hF hV).mpr ⟨L, VECTSP_6.th4 (fun y hy => (TARSKI.def1 x y).mp hy ▸ hx) hL, ?_⟩
  rw [VECTSP_6.th17 hF hV hxV hL, hLx]
  exact (hV.2.2.2.2.2.2.2.2 x (mem_elem hxV)).symm

/-- Mizar `VECTSP_7:9`: `Lin(∅) = (0).V`. -/
theorem th9 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V) :
    Lin hF hV (∅ : TarskiSet.{u}) = VECTSP_4.ZeroSubspace (VECTSP_4.isField_isRing hF) hV := by
  apply VECTSP_4.th30 (Lin_isSubspace hF hV ∅)
    (VECTSP_4.ZeroSubspace_isSubspace (VECTSP_4.isField_isRing hF) hV)
  intro x
  rw [th7 hF hV, VECTSP_4.ZeroSubspace_carrier, TARSKI.def1]
  constructor
  · rintro ⟨L, hL, rfl⟩; exact VECTSP_6.th16 hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hL
  · rintro rfl
    exact ⟨VECTSP_6.ZeroLC GF.toZeroStr V, VECTSP_6.th5 hF.1 V ∅,
      (VECTSP_6.th15 hF.1 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1).symm⟩

/-- Mizar `VECTSP_7:10`: `Lin(A) = (0).V → A = ∅ ∨ A = {0.V}`. -/
theorem th10 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier)
    (hLin : Lin hF hV A = VECTSP_4.ZeroSubspace (VECTSP_4.isField_isRing hF) hV) :
    A = (∅ : TarskiSet.{u}) ∨ A = TARSKI.singleton (STRUCT_0.zero V.toZeroStr) := by
  by_cases hAe : A = ∅
  · exact Or.inl hAe
  · right
    apply TARSKI.extensionality; intro x
    rw [TARSKI.def1]
    constructor
    · intro hxA
      have hxLin := th8 hF hV hA hxA
      rw [hLin, VECTSP_4.ZeroSubspace_carrier, TARSKI.def1] at hxLin
      exact hxLin
    · rintro rfl
      rcases XBOOLE_0.th7 hAe with ⟨y, hyA⟩
      have hyLin := th8 hF hV hA hyA
      rw [hLin, VECTSP_4.ZeroSubspace_carrier, TARSKI.def1] at hyLin
      exact hyLin ▸ hyA

/-- Mizar `VECTSP_7:11`: for subspace `W` of `V`, `A = W.carrier → Lin(A) = W`. -/
theorem th11 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V W : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) {A : TarskiSet.{u}} (hAW : A = W.carrier) :
    Lin hF hV A = W := by
  subst hAW
  apply VECTSP_4.th30 (Lin_isSubspace hF hV W.carrier) hW
  intro x
  rw [th7 hF hV]
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hWne : W.carrier ≠ ∅ := hW.1.1
    exact ((VECTSP_6.th14 hF hV hW.2.1).mp ⟨hWne, VECTSP_4.th33 hF.1 hV.1 hW⟩) L hL
  · intro hxW
    exact (th7 hF hV).mp (th8 hF hV hW.2.1 hxW)

/-- Mizar `VECTSP_7:12`: `A = V.carrier → Lin(A) = V`. -/
theorem th12 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hAV : A = V.carrier) :
    Lin hF hV A = V :=
  th11 hF hV (VECTSP_4.th24 hV) hAV

/-- Mizar `VECTSP_7:13`: `A ⊆ B → Lin(A) is Subspace of Lin(B)`. -/
theorem th13 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A B : TarskiSet.{u}} (hAB : A ⊆ B) :
    VECTSP_4.isSubspace (Lin hF hV A) (Lin hF hV B) := by
  apply VECTSP_4.th27 (Lin_isSubspace hF hV A) (Lin_isSubspace hF hV B)
  intro x hx
  rcases (th7 hF hV).mp hx with ⟨L, hL, rfl⟩
  exact (th7 hF hV).mpr ⟨L, VECTSP_6.th4 hAB hL, rfl⟩

/-- Mizar `VECTSP_7:14`: `Lin(A) = V ∧ A ⊆ B → Lin(B) = V`. -/
theorem th14 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A B : TarskiSet.{u}} (hLin : Lin hF hV A = V) (hAB : A ⊆ B) :
    Lin hF hV B = V := by
  have hsub := th13 hF hV hAB
  rw [hLin] at hsub
  exact VECTSP_4.th25 (Lin_isSubspace hF hV B) hsub

/-- Mizar `VECTSP_7:15`: `Lin(A ∪ B) = Lin(A) + Lin(B)`. -/
theorem th15 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (A B : TarskiSet.{u}) :
    Lin hF hV (A ∪ B) =
      VECTSP_5.subAdd (VECTSP_4.isField_isRing hF) hV
        (Lin_isSubspace hF hV A) (Lin_isSubspace hF hV B) := by
  have hAdd := VECTSP_5.subAdd_isSubspace (VECTSP_4.isField_isRing hF) hV
    (Lin_isSubspace hF hV A) (Lin_isSubspace hF hV B)
  apply VECTSP_4.th30 (Lin_isSubspace hF hV (A ∪ B)) hAdd
  intro x
  rw [th7 hF hV, VECTSP_5.th1 (VECTSP_4.isField_isRing hF) hV (Lin_isSubspace hF hV A) (Lin_isSubspace hF hV B)]
  constructor
  · rintro ⟨L, hL, rfl⟩
    -- Split L into L_A (supported on A) + L_B (supported on B  A)
    let gA : TarskiSet.{u} → TarskiSet.{u} := fun v =>
      @dite _ (v ∈ A) (Classical.propDecidable _) (fun _ => FUNCT_1.apply L v) (fun _ => STRUCT_0.zero GF.toZeroStr)
    let gB : TarskiSet.{u} → TarskiSet.{u} := fun v =>
      @dite _ (v ∈ A) (Classical.propDecidable _) (fun _ => STRUCT_0.zero GF.toZeroStr) (fun _ => FUNCT_1.apply L v)
    rcases FUNCT_1.sch_Lambda V.carrier gA with ⟨LA, hLAfn, hLAdom, hLAapp⟩
    rcases FUNCT_1.sch_Lambda V.carrier gB with ⟨LB, hLBfn, hLBdom, hLBapp⟩
    have hLAof : FUNCT_2.isFunctionOf LA V.carrier GF.carrier := by
      refine ⟨⟨hLAfn, ?_⟩, fun _ => hLAdom, fun h => absurd h hF.1⟩
      intro z hz
      rcases hLAfn.1 z hz with ⟨u, y, rfl⟩
      have hu : u ∈ V.carrier := hLAdom ▸ (RELAT_1.dom_iff LA u).mpr ⟨y, hz⟩
      have hy : y = gA u := (hLAfn.2 u y _ hz (FUNCT_1.def2.1 (hLAdom.symm ▸ hu))).trans (hLAapp u hu)
      rw [hy]; refine ZFMISC_1.th87.mpr ⟨hu, ?_⟩
      unfold gA; split
      · exact VECTSP_6.lc_apply_mem hF.1 hL.1 hu
      · exact zero_mem_F hF.1
    have hLBof : FUNCT_2.isFunctionOf LB V.carrier GF.carrier := by
      refine ⟨⟨hLBfn, ?_⟩, fun _ => hLBdom, fun h => absurd h hF.1⟩
      intro z hz
      rcases hLBfn.1 z hz with ⟨u, y, rfl⟩
      have hu : u ∈ V.carrier := hLBdom ▸ (RELAT_1.dom_iff LB u).mpr ⟨y, hz⟩
      have hy : y = gB u := (hLBfn.2 u y _ hz (FUNCT_1.def2.1 (hLBdom.symm ▸ hu))).trans (hLBapp u hu)
      rw [hy]; refine ZFMISC_1.th87.mpr ⟨hu, ?_⟩
      unfold gB; split
      · exact zero_mem_F hF.1
      · exact VECTSP_6.lc_apply_mem hF.1 hL.1 hu
    rcases hL.1.2 with ⟨T, hTs, hTf, hTz⟩
    have hLAlc : VECTSP_6.isLinearCombination GF.toZeroStr V LA := by
      refine ⟨hLAof, T, hTs, hTf, fun v hv hnv => ?_⟩
      rw [hLAapp v hv]; unfold gA; split
      · exact hTz v hv hnv
      · rfl
    have hLBlc : VECTSP_6.isLinearCombination GF.toZeroStr V LB := by
      refine ⟨hLBof, T, hTs, hTf, fun v hv hnv => ?_⟩
      rw [hLBapp v hv]; unfold gB; split
      · rfl
      · exact hTz v hv hnv
    have hLAofA : VECTSP_6.isLinearCombinationOf GF.toZeroStr V A LA := by
      refine ⟨hLAlc, fun v hv => ?_⟩
      rcases VECTSP_6.mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
      rw [hLAapp v hvV] at hne; unfold gA at hne
      exact Classical.byContradiction fun hna => by rw [dite_eq_right hna] at hne; exact hne rfl
    have hLBofB : VECTSP_6.isLinearCombinationOf GF.toZeroStr V B LB := by
      refine ⟨hLBlc, fun v hv => ?_⟩
      rcases VECTSP_6.mem_Carrier_iff.mp hv with ⟨hvV, hne⟩
      rw [hLBapp v hvV] at hne; unfold gB at hne
      have hna : v ∉ A := fun ha => by rw [dite_eq_left ha] at hne; exact hne rfl
      rw [dite_eq_right hna] at hne
      have hvC : v ∈ VECTSP_6.Carrier GF.toZeroStr V L := VECTSP_6.mem_Carrier_iff.mpr ⟨hvV, hne⟩
      exact ((XBOOLE_0.def3 A B v).mp (hL.2 v hvC)).elim (fun ha => absurd ha hna) id
    have hLeq : L = VECTSP_6.lcAdd GF.toAddLoopStr V LA LB := by
      apply VECTSP_6.lc_ext hF.1 hL.1 (VECTSP_6.lcAdd_isLinearCombination hF hLAlc hLBlc)
      intro v hv
      rw [VECTSP_6.th22 hv, hLAapp v hv, hLBapp v hv]
      unfold gA gB
      by_cases hvA : v ∈ A
      · rw [dite_eq_left hvA, dite_eq_left hvA]
        exact (hF.2.2.1 _ (mem_elem (VECTSP_6.lc_apply_mem hF.1 hL.1 hv))).symm
      · rw [dite_eq_right hvA, dite_eq_right hvA]
        exact ((hF.2.2.2.2.1 _ _ (mem_elem (zero_mem_F hF.1)) (mem_elem (VECTSP_6.lc_apply_mem hF.1 hL.1 hv))).trans
          (hF.2.2.1 _ (mem_elem (VECTSP_6.lc_apply_mem hF.1 hL.1 hv)))).symm
    refine ⟨VECTSP_6.SumLC GF.toZeroStr V LA, VECTSP_6.SumLC GF.toZeroStr V LB,
      (th7 hF hV).mpr ⟨LA, hLAofA, rfl⟩, (th7 hF hV).mpr ⟨LB, hLBofB, rfl⟩, ?_⟩
    rw [hLeq, VECTSP_6.th44 hF hV hLAlc hLBlc]
  · rintro ⟨u, v, hu, hv, rfl⟩
    rcases (th7 hF hV).mp hu with ⟨LA, hLA, rfl⟩
    rcases (th7 hF hV).mp hv with ⟨LB, hLB, rfl⟩
    have hLAu : VECTSP_6.isLinearCombinationOf GF.toZeroStr V (A ∪ B) LA :=
      VECTSP_6.th4 XBOOLE_1.th7 hLA
    have hLBu : VECTSP_6.isLinearCombinationOf GF.toZeroStr V (A ∪ B) LB :=
      VECTSP_6.th4 (fun y hy => (XBOOLE_0.def3 A B y).mpr (Or.inr hy)) hLB
    exact ⟨VECTSP_6.lcAdd GF.toAddLoopStr V LA LB, VECTSP_6.th24 hF hLAu hLBu,
      (VECTSP_6.th44 hF hV hLA.1 hLB.1).symm⟩

/-- Mizar `VECTSP_7:16`: `Lin(A ∩ B) is Subspace of Lin(A) ∩ Lin(B)`. -/
theorem th16 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (A B : TarskiSet.{u}) :
    VECTSP_4.isSubspace (Lin hF hV (A ∩ B))
      (VECTSP_5.subMeet (VECTSP_4.isField_isRing hF) hV
        (Lin_isSubspace hF hV A) (Lin_isSubspace hF hV B)) := by
  have hMeet := VECTSP_5.subMeet_isSubspace (VECTSP_4.isField_isRing hF) hV
    (Lin_isSubspace hF hV A) (Lin_isSubspace hF hV B)
  apply VECTSP_4.th27 (Lin_isSubspace hF hV (A ∩ B)) hMeet
  intro x hx
  rw [VECTSP_5.subMeet_carrier, XBOOLE_0.def4]
  exact ⟨(th13 hF hV (fun y hy => ((XBOOLE_0.def4 A B y).mp hy).1)).2.1 x hx,
         (th13 hF hV (fun y hy => ((XBOOLE_0.def4 A B y).mp hy).2)).2.1 x hx⟩

-- ============================================================================
-- Section 3: Basis Extension, Basis Extraction, and Bases (Def3, Th17 - Th20)
-- ============================================================================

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

private theorem chain_union_linIndep {GF : STRUCT_0.ZeroStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} {Z : TarskiSet.{u}}
    (hZne : Z ≠ ∅) (hZch : ORDINAL1.isCLinear Z)
    (hZind : ∀ X, X ∈ Z → isLinearlyIndependent GF V X) :
    isLinearlyIndependent GF V (TARSKI.union Z) := by
  intro L hL hSum
  have hCfin : FINSET_1.isFinite (VECTSP_6.Carrier GF V L) :=
    ((FINSUB_1.def5 V.carrier _).mp (VECTSP_6.Carrier_mem_Fin hL.1)).2
  rcases finite_sub_chain_union hZne hZch hCfin hL.2 with ⟨X, hXZ, hCX⟩
  exact hZind X hXZ L ⟨hL.1, hCX⟩ hSum

private theorem extend_linIndep_of_not_mem_Lin {GF : ALGSTR_0.DoubleLoopStr.{u}}
    (hF : VECTSP_1.isField GF) {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {B v : TarskiSet.{u}} (hBind : isLinearlyIndependent GF.toZeroStr V B)
    (hv : v ∈ V.carrier) (hvnot : v ∉ (Lin hF hV B).carrier) :
    isLinearlyIndependent GF.toZeroStr V (B ∪ TARSKI.singleton v) := by
  intro L hL hSum
  have hLvF : FUNCT_1.apply L v ∈ GF.carrier := VECTSP_6.lc_apply_mem hF.1 hL.1 hv
  by_cases hLv0 : FUNCT_1.apply L v = STRUCT_0.zero GF.toZeroStr
  · have hLB : VECTSP_6.isLinearCombinationOf GF.toZeroStr V B L := by
      refine ⟨hL.1, fun w hw => ?_⟩
      rcases (XBOOLE_0.def3 _ _ w).mp (hL.2 w hw) with hwB | hwv
      · exact hwB
      · have hw_eq : w = v := (TARSKI.def1 v w).mp hwv
        subst hw_eq
        exact absurd hLv0 (VECTSP_6.mem_Carrier_iff.mp hw).2
    exact hBind L hLB hSum
  · exfalso
    let a := FUNCT_1.apply L v
    rcases exists_singleton_lc hF.1 hv (one_mem_F hF.1) with ⟨S, hS_of, hS_self, hS_ne⟩
    have hnegA : ALGSTR_0.neg GF.toAddLoopStr a ∈ GF.carrier := neg_mem_F hF.1
    let M := VECTSP_6.lcAdd GF.toAddLoopStr V L (VECTSP_6.lcSmul GF V (ALGSTR_0.neg GF.toAddLoopStr a) S)
    have hnegS := VECTSP_6.lcSmul_isLinearCombination hF hnegA hS_of.1
    have hM_lc := VECTSP_6.lcAdd_isLinearCombination hF hL.1 hnegS
    have hM_of_B : VECTSP_6.isLinearCombinationOf GF.toZeroStr V B M := by
      refine ⟨hM_lc, fun w hw => ?_⟩
      have hwV := (VECTSP_6.mem_Carrier_iff.mp hw).1
      have hMw_ne := (VECTSP_6.mem_Carrier_iff.mp hw).2
      have hMw_eq : FUNCT_1.apply M w =
          ALGSTR_0.add GF.toAddMagma (FUNCT_1.apply L w)
            (ALGSTR_0.mul GF.toMultMagma (ALGSTR_0.neg GF.toAddLoopStr a) (FUNCT_1.apply S w)) := by
        rw [VECTSP_6.th22 hwV, (VECTSP_6.lcSmul_spec GF V _ S).2.2 w hwV]
      by_cases hwv : w = v
      · subst hwv
        rw [hS_self, (hF.2.2.2.2.2.2.2.1 _ (mem_elem hnegA)).1,
            (RLVECT_1.th5 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mem_elem hLvF)).1] at hMw_eq
        exact absurd hMw_eq hMw_ne
      · have hLwF := VECTSP_6.lc_apply_mem hF.1 hL.1 hwV
        rw [hS_ne w hwV hwv,
            VECTSP_1.th6 hF.2.1 hF.2.2.1 hF.2.2.2.1
              (fun x y z hx hy hz => (hF.2.2.2.2.2.2.2.2.1 x y z hx hy hz).1) (mem_elem hnegA),
            hF.2.2.1 _ (mem_elem hLwF)] at hMw_eq
        have hwC : w ∈ VECTSP_6.Carrier GF.toZeroStr V L :=
          VECTSP_6.mem_Carrier_iff.mpr ⟨hwV, hMw_eq ▸ hMw_ne⟩
        rcases (XBOOLE_0.def3 _ _ w).mp (hL.2 w hwC) with hwB | hw_s
        · exact hwB
        · exact absurd ((TARSKI.def1 v w).mp hw_s) hwv
    have hSumS : VECTSP_6.SumLC GF.toZeroStr V S = v := by
      rw [VECTSP_6.th17 hF hV hv hS_of, hS_self]
      exact hV.2.2.2.2.2.2.2.2 v (mem_elem hv)
    have hSumM : VECTSP_6.SumLC GF.toZeroStr V M = VECTSP_1.smul V (ALGSTR_0.neg GF.toAddLoopStr a) v := by
      rw [VECTSP_6.th44 hF hV hL.1 hnegS, hSum, VECTSP_6.th45 hF hV hnegA hS_of.1, hSumS]
      exact (hV.2.1 _ _ V.zeroF_elem (mem_elem (smul_mem_V hF.1 hV.1 hnegA hv))).trans
        (hV.2.2.2.1 _ (mem_elem (smul_mem_V hF.1 hV.1 hnegA hv)))
    have hnegA_ne : ALGSTR_0.neg GF.toAddLoopStr a ≠ STRUCT_0.zero GF.toZeroStr := by
      intro h0
      have h1 := congrArg (ALGSTR_0.neg GF.toAddLoopStr) h0
      rw [RLVECT_1.th17 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mem_elem hLvF),
          RLVECT_1.th12 hF.2.1 hF.2.2.1 hF.2.2.2.1] at h1
      exact hLv0 h1
    rcases field_left_inv hF hnegA hnegA_ne with ⟨invNegA, hinvF, hinv_mul⟩
    let N := VECTSP_6.lcSmul GF V invNegA M
    have hN_of_B := VECTSP_6.th31 hF hinvF hM_of_B
    have hSumN : VECTSP_6.SumLC GF.toZeroStr V N = v := by
      rw [VECTSP_6.th45 hF hV hinvF hM_lc, hSumM,
          ← hV.2.2.2.2.2.2.2.1 invNegA _ v (mem_elem hinvF) (mem_elem hnegA) (mem_elem hv),
          hinv_mul, hV.2.2.2.2.2.2.2.2 v (mem_elem hv)]
    exact hvnot ((th7 hF hV).mpr ⟨N, hN_of_B, hSumN.symm⟩)

/-- Mizar `VECTSP_7:17`: every linearly independent subset extends to a maximal one spanning `V`. -/
theorem th17 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hAind : isLinearlyIndependent GF.toZeroStr V A) :
    ∃ B, B ⊆ V.carrier ∧ A ⊆ B ∧ isLinearlyIndependent GF.toZeroStr V B ∧ Lin hF hV B = V := by
  rcases XBOOLE_0.sch_separation (ZFMISC_1.bool V.carrier)
    (fun X => A ⊆ X ∧ isLinearlyIndependent GF.toZeroStr V X) with ⟨Q, hQ⟩
  have hAQ : A ∈ Q := (hQ A).mpr ⟨(ZFMISC_1.def1 _ _).mpr hA, fun _ h => h, hAind⟩
  have hQne : Q ≠ ∅ := fun h => (XBOOLE_0.empty_iff A).mp (h ▸ hAQ)
  have hQchain : ∀ Z, Z ≠ ∅ → Z ⊆ Q → ORDINAL1.isCLinear Z → TARSKI.union Z ∈ Q := by
    intro Z hZne hZQ hZch
    rcases XBOOLE_0.th7 hZne with ⟨X0, hX0⟩
    refine (hQ (TARSKI.union Z)).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, ?_, ?_⟩
    · intro x hx
      rcases (TARSKI.def4 Z x).mp hx with ⟨X, hxX, hXZ⟩
      exact ((ZFMISC_1.def1 _ _).mp ((hQ X).mp (hZQ X hXZ)).1) x hxX
    · intro a ha
      exact (TARSKI.def4 Z a).mpr ⟨X0, ((hQ X0).mp (hZQ X0 hX0)).2.1 a ha, hX0⟩
    · exact chain_union_linIndep hZne hZch (fun X hXZ => ((hQ X).mp (hZQ X hXZ)).2.2)
  rcases ORDERS_1.th67 hQne hQchain with ⟨B, hBQ, hBmax⟩
  have hB : B ⊆ V.carrier := (ZFMISC_1.def1 _ _).mp ((hQ B).mp hBQ).1
  have hAB : A ⊆ B := ((hQ B).mp hBQ).2.1
  have hBind : isLinearlyIndependent GF.toZeroStr V B := ((hQ B).mp hBQ).2.2
  refine ⟨B, hB, hAB, hBind, ?_⟩
  apply VECTSP_4.th32 hV (Lin_isSubspace hF hV B)
  intro v hv
  refine Classical.byContradiction fun hvnot => ?_
  let B' := B ∪ TARSKI.singleton v
  have hB'V : B' ⊆ V.carrier := fun x hx =>
    ((XBOOLE_0.def3 _ _ x).mp hx).elim (hB x) (fun h => ((TARSKI.def1 v x).mp h) ▸ hv)
  have hB'Q : B' ∈ Q := (hQ B').mpr
    ⟨(ZFMISC_1.def1 _ _).mpr hB'V, XBOOLE_1.th1 hAB XBOOLE_1.th7,
     extend_linIndep_of_not_mem_Lin hF hV hBind hv hvnot⟩
  have hBeq : B = B' := Classical.byContradiction fun hne => hBmax B' hB'Q (Ne.symm hne) XBOOLE_1.th7
  have hvB : v ∈ B := hBeq ▸ ((XBOOLE_0.def3 _ _ v).mpr (Or.inr ((TARSKI.def1 v v).mpr rfl)))
  exact hvnot (th8 hF hV hB hvB)

/-- Mizar `VECTSP_7:18`: every spanning subset contains a linearly independent spanning subset. -/
theorem th18 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hLin : Lin hF hV A = V) :
    ∃ B, B ⊆ V.carrier ∧ B ⊆ A ∧ isLinearlyIndependent GF.toZeroStr V B ∧ Lin hF hV B = V := by
  rcases XBOOLE_0.sch_separation (ZFMISC_1.bool A)
    (fun X => isLinearlyIndependent GF.toZeroStr V X) with ⟨Q, hQ⟩
  have hEQ : (∅ : TarskiSet.{u}) ∈ Q :=
    (hQ ∅).mpr ⟨(ZFMISC_1.def1 _ _).mpr XBOOLE_1.th2, empty_isLinearlyIndependent GF.toZeroStr V⟩
  have hQne : Q ≠ ∅ := fun h => (XBOOLE_0.empty_iff ∅).mp (h ▸ hEQ)
  have hQchain : ∀ Z, Z ≠ ∅ → Z ⊆ Q → ORDINAL1.isCLinear Z → TARSKI.union Z ∈ Q := by
    intro Z hZne hZQ hZch
    refine (hQ (TARSKI.union Z)).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, ?_⟩
    · intro x hx
      rcases (TARSKI.def4 Z x).mp hx with ⟨X, hxX, hXZ⟩
      exact ((ZFMISC_1.def1 _ _).mp ((hQ X).mp (hZQ X hXZ)).1) x hxX
    · exact chain_union_linIndep hZne hZch (fun X hXZ => ((hQ X).mp (hZQ X hXZ)).2)
  rcases ORDERS_1.th67 hQne hQchain with ⟨B, hBQ, hBmax⟩
  have hBA : B ⊆ A := (ZFMISC_1.def1 _ _).mp ((hQ B).mp hBQ).1
  have hB : B ⊆ V.carrier := XBOOLE_1.th1 hBA hA
  have hBind : isLinearlyIndependent GF.toZeroStr V B := ((hQ B).mp hBQ).2
  refine ⟨B, hB, hBA, hBind, ?_⟩
  have hAsubLinB : A ⊆ (Lin hF hV B).carrier := by
    intro v hvA
    refine Classical.byContradiction fun hvnot => ?_
    let B' := B ∪ TARSKI.singleton v
    have hB'A : B' ⊆ A := fun x hx =>
      ((XBOOLE_0.def3 _ _ x).mp hx).elim (hBA x) (fun h => ((TARSKI.def1 v x).mp h) ▸ hvA)
    have hB'Q : B' ∈ Q := (hQ B').mpr
      ⟨(ZFMISC_1.def1 _ _).mpr hB'A,
       extend_linIndep_of_not_mem_Lin hF hV hBind (hA v hvA) hvnot⟩
    have hBeq : B = B' := Classical.byContradiction fun hne => hBmax B' hB'Q (Ne.symm hne) XBOOLE_1.th7
    have hvB : v ∈ B := hBeq ▸ ((XBOOLE_0.def3 _ _ v).mpr (Or.inr ((TARSKI.def1 v v).mpr rfl)))
    exact hvnot (th8 hF hV hB hvB)
  have hLinB_sub := Lin_isSubspace hF hV B
  have hLinA_sub := th13 hF hV hAsubLinB
  rw [hLin, th11 hF hV hLinB_sub rfl] at hLinA_sub
  exact VECTSP_4.th25 hLinB_sub hLinA_sub

/-- Mizar `VECTSP_7:def 3`: `I` is a `Basis of V`. -/
def isBasis {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (I : TarskiSet.{u}) : Prop :=
  I ⊆ V.carrier ∧ isLinearlyIndependent GF.toZeroStr V I ∧ Lin hF hV I = V

/-- Existence of a basis (existence proof for `VECTSP_7:def 3`). -/
theorem exists_basis {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V) :
    ∃ I, isBasis hF hV I := by
  rcases th17 hF hV (A := ∅) XBOOLE_1.th2 (empty_isLinearlyIndependent GF.toZeroStr V) with
    ⟨B, hBV, _, hBind, hLin⟩
  exact ⟨B, hBV, hBind, hLin⟩

/-- Mizar `VECTSP_7:19`: every linearly independent subset extends to a basis of `V`. -/
theorem th19 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hAind : isLinearlyIndependent GF.toZeroStr V A) :
    ∃ I, isBasis hF hV I ∧ A ⊆ I := by
  rcases th17 hF hV hA hAind with ⟨B, hBV, hAB, hBind, hLin⟩
  exact ⟨B, ⟨hBV, hBind, hLin⟩, hAB⟩

/-- Mizar `VECTSP_7:20`: every spanning subset contains a basis of `V`. -/
theorem th20 {GF : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField GF)
    {V : VECTSP_1.VectSpStr.{u} GF.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {A : TarskiSet.{u}} (hA : A ⊆ V.carrier) (hLin : Lin hF hV A = V) :
    ∃ I, isBasis hF hV I ∧ I ⊆ A := by
  rcases th18 hF hV hA hLin with ⟨B, hBV, hBA, hBind, hLinB⟩
  exact ⟨B, ⟨hBV, hBind, hLinB⟩, hBA⟩

end VECTSP_7
