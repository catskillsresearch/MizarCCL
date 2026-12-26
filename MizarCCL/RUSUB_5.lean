module

public import MizarCCL.RUSUB_4
public import MizarCCL.RUSUB_1
public import MizarCCL.BHSP_2
public import MizarCCL.BHSP_1
public import MizarCCL.RLSUB_1
public import MizarCCL.RLVECT_1
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.SETFAM_1
public import MizarCCL.SQUARE_1
public import MizarCCL.ABSVALUE
public import MizarCCL.XREAL_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0

@[expose] public section

/-!
# RUSUB_5 — Parallelity of Affine Subsets, Orthogonal Complements, and the Topology of Real Unitary Spaces

1-to-1 Lean 4 formalization of Mizar `RUSUB_5` (Noboru Endou, Takashi Mitsuishi, Yasunari Shidama, 2002).
- Section 1: Parallelism of affine subsets and Minkowski difference (`Def1`–`Def2`, `th1`–`th20`).
- Section 2: Orthogonal complements of subspaces and subsets, Pythagoras, parallelogram law (`Def3`–`Def4`, `th21`–`th32`).
- Section 3: Open-set family `FamilyOpenSet(V)`, `TopUnitSpace(V)`, balls, closed balls, spheres (`Def5`–`Def6`, `th33`–`th54`).
-/

namespace RUSUB_5

universe u

private theorem mem_bunion_iff {A B x : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

private theorem mem_binter_iff {A B x : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_sdiff_iff {A B x : TarskiSet.{u}} : x ∈ A \ B ↔ x ∈ A ∧ ¬(x ∈ B) :=
  XBOOLE_0.def5 A B x

private theorem mem_singleton_iff {a x : TarskiSet.{u}} : x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem mem_bool_iff {X A : TarskiSet.{u}} : A ∈ ZFMISC_1.bool X ↔ A ⊆ X :=
  ZFMISC_1.def1 X A

private theorem not_mem_empty (x : TarskiSet.{u}) : ¬(x ∈ (∅ : TarskiSet.{u})) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nonempty_exists {A : TarskiSet.{u}} (hne : A ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ A :=
  Classical.byContradiction fun h => hne (TARSKI.extensionality fun x =>
    ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

private theorem add_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ V.carrier :=
  FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hx, hy⟩)

private theorem neg_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (_hx : x ∈ V.carrier) :
    ALGSTR_0.neg V x ∈ V.carrier :=
  elem_mem hne (ALGSTR_0.neg_isElement V x)

private theorem sub_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.sub V x y ∈ V.carrier :=
  add_mem hne hx (neg_mem hne hy)

private theorem smul_mem {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ V.carrier) :
    RLVECT_1.smul V a x ∈ V.carrier :=
  FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hx⟩)

private theorem zero_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) :
    V.ZeroF ∈ V.carrier :=
  elem_mem hne V.zeroF_elem

private theorem add_zero_eq {V : ALGSTR_0.AddLoopStr.{u}} (hrz : RLVECT_1.isRightZeroed V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x V.ZeroF = x :=
  hrz x (mem_elem hx)

private theorem neg_add_self {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hrc : ALGSTR_0.isRightComplementable V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V x) x = V.ZeroF := by
  obtain ⟨w, hw, hxw⟩ := hrc x (mem_elem hx)
  have hlc : ALGSTR_0.isLeftComplementableElem V x :=
    ⟨w, hw, (hab w x hw (mem_elem hx)).trans hxw⟩
  have _ := hne
  exact ALGSTR_0.neg_spec hlc

private theorem add_neg_self {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hrc : ALGSTR_0.isRightComplementable V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x (ALGSTR_0.neg V x) = V.ZeroF :=
  (hab x (ALGSTR_0.neg V x) (mem_elem hx) (mem_elem (neg_mem hne hx))).trans (neg_add_self hne hab hrc hx)

private theorem sub_eq_add_neg {V : ALGSTR_0.AddLoopStr.{u}} (x y : TarskiSet.{u}) :
    ALGSTR_0.sub V x y = ALGSTR_0.add V.toAddMagma x (ALGSTR_0.neg V y) := rfl

private theorem neg_add_cancel {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (ha : RLVECT_1.isAddAssociative V.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed V) (hrc : ALGSTR_0.isRightComplementable V) {x y : TarskiSet.{u}}
    (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma x y) (ALGSTR_0.neg V y) = x := by
  rw [ha x y (ALGSTR_0.neg V y) (mem_elem hx) (mem_elem hy) (mem_elem (neg_mem hne hy)),
      add_neg_self hne hab hrc hy, add_zero_eq hrz hx]

private theorem sub_add_cancel {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (ha : RLVECT_1.isAddAssociative V.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed V) (hrc : ALGSTR_0.isRightComplementable V) {x y : TarskiSet.{u}}
    (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.sub V x y) y = x := by
  rw [sub_eq_add_neg, ha _ _ _ (mem_elem hx) (mem_elem (neg_mem hne hy)) (mem_elem hy),
      neg_add_self hne hab hrc hy, add_zero_eq hrz hx]

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := by
  have h01 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro z
    change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
    rw [mem_bunion_iff]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (not_mem_empty z)) id⟩
  rw [h01]; exact XREAL_0.natural_isReal (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add a (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem inner_symm {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    BHSP_1.inner V x y = BHSP_1.inner V y x :=
  (hV.1 x y x (∅ : TarskiSet.{u}) hx hy hx zero_isReal).2.2.1

private theorem inner_add_left {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {x y z : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) (hz : z ∈ V.carrier) :
    BHSP_1.inner V (ALGSTR_0.add V.toAddMagma x y) z =
      XCMPLX_0.add (BHSP_1.inner V x z) (BHSP_1.inner V y z) :=
  (hV.1 x y z (∅ : TarskiSet.{u}) hx hy hz zero_isReal).2.2.2.1

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := by
  have h1 : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
    have h01 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro z
      change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
      rw [mem_bunion_iff]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (not_mem_empty z)) id⟩
    rw [h01]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
  exact XREAL_0.natural_isReal (ORDINAL1.succ_isNatural h1)

/-! ## Section 1: Parallelism of Affine Subsets and Minkowski Difference (Def1–Def2, Th1–Th20) -/

/-- RUSUB_5:def 1: M is_parallel_to N iff ∃ v ∈ V, M = N + {v}. -/
def isParallelTo (V : RLVECT_1.RLSStruct.{u}) (M N : TarskiSet.{u}) : Prop :=
  ∃ v, v ∈ V.carrier ∧ M = RUSUB_4.setAdd V.toAddLoopStr N (TARSKI.singleton v)

/-- RUSUB_5:1: M is_parallel_to M (for right_zeroed non-empty RLSStruct V and M ⊆ V). -/
theorem th1 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    isParallelTo V M M := by
  refine ⟨V.ZeroF, zero_mem hne, ?_⟩
  apply TARSKI.extensionality; intro x
  rw [RUSUB_4.setAdd_mem hne]
  constructor
  · intro hxM
    exact ⟨x, V.ZeroF, hM x hxM, zero_mem hne, hxM, mem_singleton_iff.mpr rfl, (hrz x (mem_elem (hM x hxM))).symm⟩
  · rintro ⟨u, v, huV, _, huM, hvS, rfl⟩
    rw [mem_singleton_iff.mp hvS, add_zero_eq hrz huV]; exact huM

/-- RUSUB_5:2: M is_parallel_to N → N is_parallel_to M. -/
theorem th2 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : RLVECT_1.isAddAssociative V.toAddMagma) (hrz : RLVECT_1.isRightZeroed V.toAddLoopStr)
    (hrc : ALGSTR_0.isRightComplementable V.toAddLoopStr)
    {M N : TarskiSet.{u}} (hN : N ⊆ V.carrier)
    (hpar : isParallelTo V M N) :
    isParallelTo V N M := by
  obtain ⟨v, hvV, rfl⟩ := hpar
  obtain ⟨w, hwE, hvw⟩ := hrc v (mem_elem hvV)
  have hwV : w ∈ V.carrier := elem_mem hne hwE
  have hcancel : ∀ x, x ∈ V.carrier → ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma x v) w = x := by
    intro x hxV
    rw [hass x v w (mem_elem hxV) (mem_elem hvV) hwE]
    change ALGSTR_0.add V.toAddMagma x (ALGSTR_0.add V.toAddMagma v w) = x
    rw [hvw]; exact add_zero_eq hrz hxV
  refine ⟨w, hwV, ?_⟩
  apply TARSKI.extensionality; intro x
  rw [RUSUB_4.setAdd_mem hne]
  constructor
  · intro hxN
    have hxV := hN x hxN
    exact ⟨ALGSTR_0.add V.toAddMagma x v, w, add_mem hne hxV hvV, hwV,
      (RUSUB_4.setAdd_mem hne).mpr ⟨x, v, hxV, hvV, hxN, mem_singleton_iff.mpr rfl, rfl⟩,
      mem_singleton_iff.mpr rfl, (hcancel x hxV).symm⟩
  · rintro ⟨u, w', _, _, huM, hw'S, rfl⟩
    rw [mem_singleton_iff.mp hw'S]
    obtain ⟨n, v', hnV, _, hnN, hv'S, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp huM
    rw [mem_singleton_iff.mp hv'S, hcancel n hnV]
    exact hnN

/-- RUSUB_5:3: M is_parallel_to L ∧ L is_parallel_to N → M is_parallel_to N. -/
theorem th3 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    {M L N : TarskiSet.{u}}
    (hML : isParallelTo V M L) (hLN : isParallelTo V L N) :
    isParallelTo V M N := by
  obtain ⟨v1, hv1V, rfl⟩ := hML
  obtain ⟨v2, hv2V, rfl⟩ := hLN
  refine ⟨ALGSTR_0.add V.toAddMagma v2 v1, add_mem hne hv2V hv1V, ?_⟩
  apply TARSKI.extensionality; intro x
  rw [RUSUB_4.setAdd_mem hne, RUSUB_4.setAdd_mem hne]
  constructor
  · rintro ⟨u, w1, _, _, huL, hw1S, rfl⟩
    rw [mem_singleton_iff.mp hw1S]
    obtain ⟨n, w2, hnV, _, hnN, hw2S, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp huL
    rw [mem_singleton_iff.mp hw2S]
    exact ⟨n, ALGSTR_0.add V.toAddMagma v2 v1, hnV, add_mem hne hv2V hv1V, hnN,
      mem_singleton_iff.mpr rfl, hass n v2 v1 (mem_elem hnV) (mem_elem hv2V) (mem_elem hv1V)⟩
  · rintro ⟨n, w, hnV, _, hnN, hwS, rfl⟩
    rw [mem_singleton_iff.mp hwS]
    exact ⟨ALGSTR_0.add V.toAddMagma n v2, v1, add_mem hne hnV hv2V, hv1V,
      (RUSUB_4.setAdd_mem hne).mpr ⟨n, v2, hnV, hv2V, hnN, mem_singleton_iff.mpr rfl, rfl⟩,
      mem_singleton_iff.mpr rfl, (hass n v2 v1 (mem_elem hnV) (mem_elem hv2V) (mem_elem hv1V)).symm⟩

/-- RUSUB_5:def 2: Minkowski difference `M - N = { u - v | u ∈ M, v ∈ N }`. -/
noncomputable def setSub (V : ALGSTR_0.AddLoopStr.{u}) (M N : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep V.carrier (fun x =>
    ∃ u v, u ∈ V.carrier ∧ v ∈ V.carrier ∧ u ∈ M ∧ v ∈ N ∧ x = ALGSTR_0.sub V u v)

theorem setSub_sub (V : ALGSTR_0.AddLoopStr.{u}) (M N : TarskiSet.{u}) :
    setSub V M N ⊆ V.carrier :=
  fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1

theorem setSub_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N x : TarskiSet.{u}} :
    x ∈ setSub V M N ↔ ∃ u v, u ∈ V.carrier ∧ v ∈ V.carrier ∧ u ∈ M ∧ v ∈ N ∧ x = ALGSTR_0.sub V u v := by
  unfold setSub; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨u, v, huV, hvV, huM, hvN, rfl⟩
    exact ⟨sub_mem hne huV hvV, u, v, huV, hvV, huM, hvN, rfl⟩

/-- RUSUB_5:4: For a RealLinearSpace V, if M and N are Affine then M - N is Affine. -/
theorem th4 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M N : TarskiSet.{u}} (hM : RUSUB_4.isAffine V M) (hN : RUSUB_4.isAffine V N) :
    RUSUB_4.isAffine V (setSub V.toAddLoopStr M N) := by
  have hne := hV.1
  intro x y a _ _ ha hx hy
  obtain ⟨u1, v1, hu1V, hv1V, hu1M, hv1N, rfl⟩ := (setSub_mem hne).mp hx
  obtain ⟨u2, v2, hu2V, hv2V, hu2M, hv2N, rfl⟩ := (setSub_mem hne).mp hy
  have h1a : XREAL_0.isReal (XCMPLX_0.sub (FUNCT_3.one : TarskiSet.{u}) a) := XREAL_0.sub_isReal one_isReal ha
  have huM : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (XCMPLX_0.sub (FUNCT_3.one : TarskiSet.{u}) a) u1)
      (RLVECT_1.smul V a u2) ∈ M := hM u1 u2 a hu1V hu2V ha hu1M hu2M
  have hvN : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (XCMPLX_0.sub (FUNCT_3.one : TarskiSet.{u}) a) v1)
      (RLVECT_1.smul V a v2) ∈ N := hN v1 v2 a hv1V hv2V ha hv1N hv2N
  have huV : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (XCMPLX_0.sub (FUNCT_3.one : TarskiSet.{u}) a) u1)
      (RLVECT_1.smul V a u2) ∈ V.carrier := add_mem hne (smul_mem hne h1a hu1V) (smul_mem hne ha hu2V)
  have hvV : ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V (XCMPLX_0.sub (FUNCT_3.one : TarskiSet.{u}) a) v1)
      (RLVECT_1.smul V a v2) ∈ V.carrier := add_mem hne (smul_mem hne h1a hv1V) (smul_mem hne ha hv2V)
  refine (setSub_mem hne).mpr ⟨_, _, huV, hvV, huM, hvN, ?_⟩
  rw [RLVECT_1.th34 hV h1a (mem_elem hu1V) (mem_elem hv1V),
      RLVECT_1.th34 hV ha (mem_elem hu2V) (mem_elem hv2V)]
  have hsu1 := smul_mem hne h1a hu1V
  have hsv1 := smul_mem hne h1a hv1V
  have hsu2 := smul_mem hne ha hu2V
  have hsv2 := smul_mem hne ha hv2V
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      RLVECT_1.th31 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hsv1) (mem_elem hsv2)]
  -- Rearrange (su1 + -sv1) + (su2 + -sv2) = (su1 + su2) + (-sv1 + -sv2)
  have hnsv1 := neg_mem hne hsv1
  have hnsv2 := neg_mem hne hsv2
  have haddA := hV.2.2.1
  have hab := hV.2.1
  rw [haddA _ _ _ (mem_elem hsu1) (mem_elem hnsv1) (mem_elem (add_mem hne hsu2 hnsv2)),
      ← haddA _ _ _ (mem_elem hnsv1) (mem_elem hsu2) (mem_elem hnsv2),
      hab _ _ (mem_elem hnsv1) (mem_elem hsu2),
      haddA _ _ _ (mem_elem hsu2) (mem_elem hnsv1) (mem_elem hnsv2),
      ← haddA _ _ _ (mem_elem hsu1) (mem_elem hsu2) (mem_elem (add_mem hne hnsv1 hnsv2))]
  rfl

/-- RUSUB_5:5: If M is empty or N is empty, M + N is empty. -/
theorem th5 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N : TarskiSet.{u}} (h : M = (∅ : TarskiSet.{u}) ∨ N = (∅ : TarskiSet.{u})) :
    RUSUB_4.setAdd V M N = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [RUSUB_4.setAdd_mem hne]
  refine ⟨fun ⟨u, v, _, _, huM, hvN, _⟩ => ?_, fun hx => absurd hx (not_mem_empty x)⟩
  rcases h with rfl | rfl
  · exact absurd huM (not_mem_empty u)
  · exact absurd hvN (not_mem_empty v)

/-- RUSUB_5:6: If M and N are non-empty subsets of V, M + N is non-empty. -/
theorem th6 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hN : N ⊆ V.carrier)
    (hMne : M ≠ (∅ : TarskiSet.{u})) (hNne : N ≠ (∅ : TarskiSet.{u})) :
    RUSUB_4.setAdd V M N ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨u, huM⟩ := nonempty_exists hMne
  obtain ⟨v, hvN⟩ := nonempty_exists hNne
  intro he
  exact not_mem_empty (ALGSTR_0.add V.toAddMagma u v)
    (he ▸ (RUSUB_4.setAdd_mem hne).mpr ⟨u, v, hM u huM, hN v hvN, huM, hvN, rfl⟩)

/-- RUSUB_5:7: If M is empty or N is empty, M - N is empty. -/
theorem th7 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N : TarskiSet.{u}} (h : M = (∅ : TarskiSet.{u}) ∨ N = (∅ : TarskiSet.{u})) :
    setSub V M N = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [setSub_mem hne]
  refine ⟨fun ⟨u, v, _, _, huM, hvN, _⟩ => ?_, fun hx => absurd hx (not_mem_empty x)⟩
  rcases h with rfl | rfl
  · exact absurd huM (not_mem_empty u)
  · exact absurd hvN (not_mem_empty v)

/-- RUSUB_5:8: If M and N are non-empty subsets of V, M - N is non-empty. -/
theorem th8 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hN : N ⊆ V.carrier)
    (hMne : M ≠ (∅ : TarskiSet.{u})) (hNne : N ≠ (∅ : TarskiSet.{u})) :
    setSub V M N ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨u, huM⟩ := nonempty_exists hMne
  obtain ⟨v, hvN⟩ := nonempty_exists hNne
  intro he
  exact not_mem_empty (ALGSTR_0.sub V u v)
    (he ▸ (setSub_mem hne).mpr ⟨u, v, hM u huM, hN v hvN, huM, hvN, rfl⟩)

/-- RUSUB_5:9: M = N + {v} ↔ M - {v} = N. -/
theorem th9 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    (hass : RLVECT_1.isAddAssociative V.toAddMagma) (hrz : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {M N v : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hN : N ⊆ V.carrier) (hv : v ∈ V.carrier) :
    M = RUSUB_4.setAdd V N (TARSKI.singleton v) ↔ setSub V M (TARSKI.singleton v) = N := by
  constructor
  · rintro rfl
    apply TARSKI.extensionality; intro x
    rw [setSub_mem hne]
    constructor
    · rintro ⟨u, w, _, _, hu, hwS, rfl⟩
      rw [mem_singleton_iff.mp hwS]
      obtain ⟨n, v', hnV, _, hnN, hv'S, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hu
      rw [mem_singleton_iff.mp hv'S, sub_eq_add_neg, neg_add_cancel hne hab hass hrz hrc hnV hv]
      exact hnN
    · intro hxN
      have hxV := hN x hxN
      exact ⟨ALGSTR_0.add V.toAddMagma x v, v, add_mem hne hxV hv, hv,
        (RUSUB_4.setAdd_mem hne).mpr ⟨x, v, hxV, hv, hxN, mem_singleton_iff.mpr rfl, rfl⟩,
        mem_singleton_iff.mpr rfl, (neg_add_cancel hne hab hass hrz hrc hxV hv).symm⟩
  · rintro rfl
    apply TARSKI.extensionality; intro x
    rw [RUSUB_4.setAdd_mem hne]
    constructor
    · intro hxM
      have hxV := hM x hxM
      exact ⟨ALGSTR_0.sub V x v, v, sub_mem hne hxV hv, hv,
        (setSub_mem hne).mpr ⟨x, v, hxV, hv, hxM, mem_singleton_iff.mpr rfl, rfl⟩,
        mem_singleton_iff.mpr rfl, (sub_add_cancel hne hab hass hrz hrc hxV hv).symm⟩
    · rintro ⟨u, w, _, _, hu, hwS, rfl⟩
      rw [mem_singleton_iff.mp hwS]
      obtain ⟨m, v', hmV, _, hmM, hv'S, rfl⟩ := (setSub_mem hne).mp hu
      rw [mem_singleton_iff.mp hv'S, sub_add_cancel hne hab hass hrz hrc hmV hv]
      exact hmM

/-- RUSUB_5:10: v ∈ N → M + {v} ⊆ M + N. -/
theorem th10 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N v : TarskiSet.{u}} (hvN : v ∈ N) :
    RUSUB_4.setAdd V M (TARSKI.singleton v) ⊆ RUSUB_4.setAdd V M N := by
  intro x hx
  obtain ⟨u, w, huV, hwV, huM, hwS, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hx
  rw [mem_singleton_iff.mp hwS] at hwV ⊢
  exact (RUSUB_4.setAdd_mem hne).mpr ⟨u, v, huV, hwV, huM, hvN, rfl⟩

/-- RUSUB_5:11: v ∈ N → M - {v} ⊆ M - N. -/
theorem th11 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N v : TarskiSet.{u}} (hvN : v ∈ N) :
    setSub V M (TARSKI.singleton v) ⊆ setSub V M N := by
  intro x hx
  obtain ⟨u, w, huV, hwV, huM, hwS, rfl⟩ := (setSub_mem hne).mp hx
  rw [mem_singleton_iff.mp hwS] at hwV ⊢
  exact (setSub_mem hne).mpr ⟨u, v, huV, hwV, huM, hvN, rfl⟩

/-- RUSUB_5:12: For a non-empty subset M of a RealLinearSpace V, 0.V ∈ M - M. -/
theorem th12 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hMne : M ≠ (∅ : TarskiSet.{u})) :
    V.ZeroF ∈ setSub V.toAddLoopStr M M := by
  obtain ⟨v, hvM⟩ := nonempty_exists hMne
  have hvV := hM v hvM
  exact (setSub_mem hV.1).mpr ⟨v, v, hvV, hvV, hvM, hvM, (add_neg_self hV.1 hV.2.1 hV.2.2.2.2.1 hvV).symm⟩

/-- RUSUB_5:13: If M is Subspace-like and v ∈ M, then M + {v} ⊆ M. -/
theorem th13 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M v : TarskiSet.{u}} (hSL : RUSUB_4.isSubspaceLike V M) (hvM : v ∈ M) :
    RUSUB_4.setAdd V.toAddLoopStr M (TARSKI.singleton v) ⊆ M := by
  intro x hx
  obtain ⟨u, w, huV, hwV, huM, hwS, rfl⟩ := (RUSUB_4.setAdd_mem hV.1).mp hx
  rw [mem_singleton_iff.mp hwS] at hwV ⊢
  exact (hSL.2 u v (∅ : TarskiSet.{u}) huV hwV zero_isReal huM hvM).1

/-- RUSUB_5:14: Uniqueness of the subspace parallel to a non-empty affine subset M. -/
theorem th14 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M N1 N2 : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hN1 : N1 ⊆ V.carrier) (hN2 : N2 ⊆ V.carrier)
    (hSL1 : RUSUB_4.isSubspaceLike V N1) (hSL2 : RUSUB_4.isSubspaceLike V N2)
    (hp1 : isParallelTo V M N1) (hp2 : isParallelTo V M N2) :
    N1 = N2 := by
  have hne := hV.1
  have hass := hV.2.2.1
  have hrz := hV.2.2.2.1
  have hrc := hV.2.2.2.2.1
  have h12 : isParallelTo V N1 N2 := th3 hne hass (th2 hne hass hrz hrc hN1 hp1) hp2
  obtain ⟨v, hvV, hEq⟩ := h12
  -- 0.V ∈ N1 = N2 + {v}, so 0.V = u + v for some u ∈ N2, hence v = -u ∈ N2
  have h0N1 : V.ZeroF ∈ RUSUB_4.setAdd V.toAddLoopStr N2 (TARSKI.singleton v) := hEq ▸ hSL1.1
  obtain ⟨u, w, huV, _, huN2, hwS, h0eq⟩ := (RUSUB_4.setAdd_mem hne).mp h0N1
  rw [mem_singleton_iff.mp hwS] at h0eq
  have hvEq : v = ALGSTR_0.neg V.toAddLoopStr u := by
    have h := congrArg (fun z => ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u) z) h0eq
    rw [add_zero_eq hrz (neg_mem hne huV),
        ← hass _ _ _ (mem_elem (neg_mem hne huV)) (mem_elem huV) (mem_elem hvV),
        neg_add_self hne hV.2.1 hrc huV,
        hV.2.1 _ _ (mem_elem (zero_mem hne)) (mem_elem hvV), add_zero_eq hrz hvV] at h
    exact h.symm
  have hneg1 : XREAL_0.isReal (XCMPLX_0.neg (FUNCT_3.one : TarskiSet.{u})) := XREAL_0.neg_isReal one_isReal
  have hvN2 : v ∈ N2 := by
    rw [hvEq, RLVECT_1.th16 hV (mem_elem huV)]
    exact (hSL2.2 u u _ huV huV hneg1 huN2 huN2).2
  have hN1subN2 : N1 ⊆ N2 := by
    rw [hEq]; exact th13 hV hSL2 hvN2
  -- Symmetric direction: N2 = N1 + {-v} and -v ∈ N1
  have h21 : isParallelTo V N2 N1 := th2 hne hass hrz hrc hN2 ⟨v, hvV, hEq⟩
  obtain ⟨v', hv'V, hEq2⟩ := h21
  have h0N2 : V.ZeroF ∈ RUSUB_4.setAdd V.toAddLoopStr N1 (TARSKI.singleton v') := hEq2 ▸ hSL2.1
  obtain ⟨u', w', hu'V, _, hu'N1, hw'S, h0eq'⟩ := (RUSUB_4.setAdd_mem hne).mp h0N2
  rw [mem_singleton_iff.mp hw'S] at h0eq'
  have hv'Eq : v' = ALGSTR_0.neg V.toAddLoopStr u' := by
    have h := congrArg (fun z => ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u') z) h0eq'
    rw [add_zero_eq hrz (neg_mem hne hu'V),
        ← hass _ _ _ (mem_elem (neg_mem hne hu'V)) (mem_elem hu'V) (mem_elem hv'V),
        neg_add_self hne hV.2.1 hrc hu'V,
        hV.2.1 _ _ (mem_elem (zero_mem hne)) (mem_elem hv'V), add_zero_eq hrz hv'V] at h
    exact h.symm
  have hv'N1 : v' ∈ N1 := by
    rw [hv'Eq, RLVECT_1.th16 hV (mem_elem hu'V)]
    exact (hSL1.2 u' u' _ hu'V hu'V hneg1 hu'N1 hu'N1).2
  have hN2subN1 : N2 ⊆ N1 := by
    rw [hEq2]; exact th13 hV hSL1 hv'N1
  have _ := hM
  exact TARSKI.extensionality fun x => ⟨hN1subN2 x, hN2subN1 x⟩

/-- RUSUB_5:15: v ∈ M → 0.V ∈ M - {v}. -/
theorem th15 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M v : TarskiSet.{u}} (hvV : v ∈ V.carrier) (hvM : v ∈ M) :
    V.ZeroF ∈ setSub V.toAddLoopStr M (TARSKI.singleton v) :=
  (setSub_mem hV.1).mpr ⟨v, v, hvV, hvV, hvM, mem_singleton_iff.mpr rfl, (add_neg_self hV.1 hV.2.1 hV.2.2.2.2.1 hvV).symm⟩

/-- RUSUB_5:16: For non-empty Affine M and v ∈ M, N = M - {v} is non-empty Affine, Subspace-like, and M is_parallel_to N. -/
theorem th16 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M v : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hMaff : RUSUB_4.isAffine V M) (hvM : v ∈ M) :
    let N := setSub V.toAddLoopStr M (TARSKI.singleton v)
    N ≠ (∅ : TarskiSet.{u}) ∧ RUSUB_4.isAffine V N ∧ isParallelTo V M N ∧ RUSUB_4.isSubspaceLike V N := by
  have hvV := hM v hvM
  let N := setSub V.toAddLoopStr M (TARSKI.singleton v)
  have h0N : V.ZeroF ∈ N := th15 hV hvV hvM
  have hNne : N ≠ (∅ : TarskiSet.{u}) := fun he => not_mem_empty V.ZeroF (he ▸ h0N)
  have hSingAff : RUSUB_4.isAffine V (TARSKI.singleton v) :=
    RUSUB_4.th23 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2 hvV
  have hNaff : RUSUB_4.isAffine V N := th4 hV hMaff hSingAff
  have hNsub : N ⊆ V.carrier := setSub_sub V.toAddLoopStr M (TARSKI.singleton v)
  have hPar : isParallelTo V M N :=
    ⟨v, hvV, (th9 hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hM hNsub hvV).mpr rfl⟩
  have hSL : RUSUB_4.isSubspaceLike V N := (RUSUB_4.th26 hV hNsub hNaff h0N).1
  exact ⟨hNne, hNaff, hPar, hSL⟩

/-- RUSUB_5:17: For Affine M and u, v ∈ M, M - {v} = M - {u}. -/
theorem th17 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M u v : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hMaff : RUSUB_4.isAffine V M)
    (huM : u ∈ M) (hvM : v ∈ M) :
    setSub V.toAddLoopStr M (TARSKI.singleton v) = setSub V.toAddLoopStr M (TARSKI.singleton u) := by
  have h1 := th16 hV hM hMaff hvM
  have h2 := th16 hV hM hMaff huM
  exact th14 hV hM (setSub_sub _ _ _) (setSub_sub _ _ _) h1.2.2.2 h2.2.2.2 h1.2.2.1 h2.2.2.1

/-- RUSUB_5:18: M - M = ⋃ { M - {v} | v ∈ M }. -/
theorem th18 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M : TarskiSet.{u}} (_hM : M ⊆ V.carrier) :
    setSub V.toAddLoopStr M M =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool V.carrier)
        (fun A => ∃ v, v ∈ M ∧ A = setSub V.toAddLoopStr M (TARSKI.singleton v))) := by
  apply TARSKI.extensionality; intro x
  rw [setSub_mem hV.1, TARSKI.def4]
  constructor
  · rintro ⟨u, v, huV, hvV, huM, hvM, rfl⟩
    refine ⟨setSub V.toAddLoopStr M (TARSKI.singleton v),
      (setSub_mem hV.1).mpr ⟨u, v, huV, hvV, huM, mem_singleton_iff.mpr rfl, rfl⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (setSub_sub _ _ _), v, hvM, rfl⟩⟩
  · rintro ⟨A, hxA, hAF⟩
    obtain ⟨v, hvM, rfl⟩ := ((AXIOMS.sep_iff _ _ A).mp hAF).2
    exact (setSub_mem hV.1).mp (th11 hV.1 hvM x hxA)

/-- RUSUB_5:19: For Affine M and v ∈ M, M - {v} = ⋃ { M - {u} | u ∈ M }. -/
theorem th19 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M v : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hMaff : RUSUB_4.isAffine V M) (hvM : v ∈ M) :
    setSub V.toAddLoopStr M (TARSKI.singleton v) =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool V.carrier)
        (fun A => ∃ u, u ∈ M ∧ A = setSub V.toAddLoopStr M (TARSKI.singleton u))) := by
  apply TARSKI.extensionality; intro x
  rw [TARSKI.def4]
  constructor
  · intro hx
    exact ⟨setSub V.toAddLoopStr M (TARSKI.singleton v), hx,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (setSub_sub _ _ _), v, hvM, rfl⟩⟩
  · rintro ⟨A, hxA, hAF⟩
    obtain ⟨u, huM, rfl⟩ := ((AXIOMS.sep_iff _ _ A).mp hAF).2
    rwa [th17 hV hM hMaff huM hvM]

/-- RUSUB_5:20: For non-empty Affine M, L = M - M is non-empty Affine, Subspace-like, and M is_parallel_to L. -/
theorem th20 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hMne : M ≠ (∅ : TarskiSet.{u}))
    (hMaff : RUSUB_4.isAffine V M) :
    let L := setSub V.toAddLoopStr M M
    L ≠ (∅ : TarskiSet.{u}) ∧ RUSUB_4.isAffine V L ∧ RUSUB_4.isSubspaceLike V L ∧ isParallelTo V M L := by
  obtain ⟨v, hvM⟩ := nonempty_exists hMne
  have hEq : setSub V.toAddLoopStr M M = setSub V.toAddLoopStr M (TARSKI.singleton v) :=
    (th18 hV hM).trans (th19 hV hM hMaff hvM).symm
  have h16 := th16 hV hM hMaff hvM
  rw [hEq]
  exact ⟨h16.1, h16.2.1, h16.2.2.2, h16.2.2.1⟩

/-! ## Section 2: Orthogonal Complements and Inner Product Identities (Def3–Def4, Th21–Th32) -/

/-- Underlying set of the orthogonal complement of a subset M in V. -/
noncomputable def ortCompCarrier (V : BHSP_1.UNITSTR.{u}) (M : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep V.carrier (fun v => ∀ w, w ∈ V.carrier → w ∈ M → BHSP_1.areOrthogonal V w v)

theorem mem_ortCompCarrier_iff {V : BHSP_1.UNITSTR.{u}} {M v : TarskiSet.{u}} :
    v ∈ ortCompCarrier V M ↔ v ∈ V.carrier ∧ ∀ w, w ∈ V.carrier → w ∈ M → BHSP_1.areOrthogonal V w v :=
  AXIOMS.sep_iff _ _ v

theorem ortCompCarrier_sub (V : BHSP_1.UNITSTR.{u}) (M : TarskiSet.{u}) :
    ortCompCarrier V M ⊆ V.carrier :=
  fun _ hv => (mem_ortCompCarrier_iff.mp hv).1

theorem ortCompCarrier_zero {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (M : TarskiSet.{u}) :
    V.ZeroF ∈ ortCompCarrier V M := by
  have h0V : V.ZeroF ∈ V.carrier := zero_mem hV.2.1
  refine mem_ortCompCarrier_iff.mpr ⟨h0V, fun w hwV _ => ?_⟩
  exact BHSP_1.th15 hV hwV

theorem ortCompCarrier_linearlyClosed {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (M : TarskiSet.{u}) :
    RLSUB_1.isLinearlyClosed V.toRLSStruct (ortCompCarrier V M) := by
  have hne := hV.2.1
  refine ⟨fun u v hu hv => ?_, fun a u ha hu => ?_⟩
  · have ⟨huV, huOrt⟩ := mem_ortCompCarrier_iff.mp hu
    have ⟨hvV, hvOrt⟩ := mem_ortCompCarrier_iff.mp hv
    refine mem_ortCompCarrier_iff.mpr ⟨add_mem hne huV hvV, fun w hwV hwM => ?_⟩
    show BHSP_1.inner V w (ALGSTR_0.add V.toAddMagma u v) = (∅ : TarskiSet.{u})
    rw [BHSP_1.th2 hV hwV huV hvV, huOrt w hwV hwM, hvOrt w hwV hwM, add_zero_r zero_isReal]
  · have ⟨huV, huOrt⟩ := mem_ortCompCarrier_iff.mp hu
    refine mem_ortCompCarrier_iff.mpr ⟨smul_mem hne ha huV, fun w hwV hwM => ?_⟩
    show BHSP_1.inner V w (RLVECT_1.smul V.toRLSStruct a u) = (∅ : TarskiSet.{u})
    rw [BHSP_1.th3 hV ha hwV huV, huOrt w hwV hwM, mul_zero_r ha]

/-- RUSUB_5:def 4: Orthogonal complement `Ort_Comp M` of a subset M of a RealUnitarySpace V. -/
noncomputable def OrtCompSet {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (M : TarskiSet.{u}) : BHSP_1.UNITSTR.{u} :=
  RUSUB_1.mkSubspace hV (ortCompCarrier_sub V M)
    (fun he => (XBOOLE_0.empty_iff V.ZeroF).mp (he ▸ ortCompCarrier_zero hV M))
    (ortCompCarrier_linearlyClosed hV M)

/-- RUSUB_5:def 3: Orthogonal complement `Ort_Comp W` of a Subspace W of a RealUnitarySpace V. -/
noncomputable def OrtCompSub {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (W : BHSP_1.UNITSTR.{u}) : BHSP_1.UNITSTR.{u} :=
  OrtCompSet hV W.carrier

theorem OrtCompSet_isSubspace {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (M : TarskiSet.{u}) :
    RUSUB_1.isSubspace (OrtCompSet hV M) V ∧ (OrtCompSet hV M).carrier = ortCompCarrier V M :=
  ⟨(RUSUB_1.mkSubspace_isSubspace hV _ _ _).1, rfl⟩

theorem OrtCompSub_isSubspace {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (W : BHSP_1.UNITSTR.{u}) :
    RUSUB_1.isSubspace (OrtCompSub hV W) V ∧ (OrtCompSub hV W).carrier = ortCompCarrier V W.carrier :=
  OrtCompSet_isSubspace hV W.carrier

/-- RUSUB_5:21: 0.V ∈ Ort_Comp W. -/
theorem th21 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) (W : BHSP_1.UNITSTR.{u}) :
    V.ZeroF ∈ (OrtCompSub hV W).carrier :=
  ortCompCarrier_zero hV W.carrier

/-- RUSUB_5:22: Ort_Comp (0).V = (Omega).V (same carrier, hence equal strict subspaces). -/
theorem th22 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    (OrtCompSub hV (RUSUB_1.ZeroSubspace hV)).carrier = (RUSUB_1.OmegaSubspace V).carrier := by
  apply TARSKI.extensionality; intro v
  change v ∈ ortCompCarrier V (RUSUB_1.ZeroSubspace hV).carrier ↔ v ∈ V.carrier
  rw [mem_ortCompCarrier_iff]
  refine ⟨fun h => h.1, fun hvV => ⟨hvV, fun w hwV hw0 => ?_⟩⟩
  have hwEq : w = V.ZeroF := mem_singleton_iff.mp hw0
  rw [hwEq]
  exact BHSP_1.th14 hV hvV

/-- RUSUB_5:23: Ort_Comp (Omega).V = (0).V. -/
theorem th23 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    (OrtCompSub hV (RUSUB_1.OmegaSubspace V)).carrier = (RUSUB_1.ZeroSubspace hV).carrier := by
  apply TARSKI.extensionality; intro v
  change v ∈ ortCompCarrier V V.carrier ↔ v ∈ TARSKI.singleton V.ZeroF
  rw [mem_ortCompCarrier_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hvV, hort⟩
    have hvv : BHSP_1.inner V v v = (∅ : TarskiSet.{u}) := hort v hvV hvV
    exact (hV.1 v v v (∅ : TarskiSet.{u}) hvV hvV hvV zero_isReal).1.mp hvv
  · rintro rfl
    exact mem_ortCompCarrier_iff.mp (ortCompCarrier_zero hV V.carrier)

/-- RUSUB_5:24: If v ≠ 0.V and v ∈ W, then v ∉ Ort_Comp W. -/
theorem th24 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {W : BHSP_1.UNITSTR.{u}} {v : TarskiSet.{u}}
    (hvV : v ∈ V.carrier) (hvne : v ≠ V.ZeroF) (hvW : v ∈ W.carrier) :
    ¬(v ∈ (OrtCompSub hV W).carrier) := by
  intro hvO
  have hvv : BHSP_1.inner V v v = (∅ : TarskiSet.{u}) := (mem_ortCompCarrier_iff.mp hvO).2 v hvV hvW
  exact hvne ((hV.1 v v v (∅ : TarskiSet.{u}) hvV hvV hvV zero_isReal).1.mp hvv)

/-- RUSUB_5:25: M ⊆ Ort_Comp (Ort_Comp M). -/
theorem th25 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    M ⊆ (OrtCompSub hV (OrtCompSet hV M)).carrier := by
  intro v hvM
  have hvV := hM v hvM
  refine mem_ortCompCarrier_iff.mpr ⟨hvV, fun w hwV hwO => ?_⟩
  have hvw : BHSP_1.inner V v w = (∅ : TarskiSet.{u}) := (mem_ortCompCarrier_iff.mp hwO).2 v hvV hvM
  show BHSP_1.inner V w v = (∅ : TarskiSet.{u})
  rw [inner_symm hV hwV hvV]; exact hvw

/-- RUSUB_5:26: M ⊆ N → Ort_Comp N ⊆ Ort_Comp M. -/
theorem th26 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {M N : TarskiSet.{u}} (hMN : M ⊆ N) :
    (OrtCompSet hV N).carrier ⊆ (OrtCompSet hV M).carrier := by
  intro v hv
  have ⟨hvV, hort⟩ := mem_ortCompCarrier_iff.mp hv
  exact mem_ortCompCarrier_iff.mpr ⟨hvV, fun w hwV hwM => hort w hwV (hMN w hwM)⟩

/-- RUSUB_5:27: If M = W.carrier, then Ort_Comp M = Ort_Comp W. -/
theorem th27 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {W : BHSP_1.UNITSTR.{u}} {M : TarskiSet.{u}} (hMW : M = W.carrier) :
    OrtCompSet hV M = OrtCompSub hV W := by
  rw [hMW]; rfl

/-- RUSUB_5:28: Ort_Comp M = Ort_Comp (Ort_Comp (Ort_Comp M)) (equal carriers). -/
theorem th28 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    (OrtCompSet hV M).carrier = (OrtCompSub hV (OrtCompSub hV (OrtCompSet hV M))).carrier := by
  apply TARSKI.extensionality; intro x
  constructor
  · exact th25 hV (ortCompCarrier_sub V M) x
  · exact th26 hV (th25 hV hM) x

/-- RUSUB_5:29: ||x + y||² = ||x||² + 2(x·y) + ||y||² and ||x - y||² = ||x||² - 2(x·y) + ||y||². -/
theorem th29 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    SQUARE_1.sq (BHSP_1.norm V (ALGSTR_0.add V.toAddMagma x y)) =
      XCMPLX_0.add (XCMPLX_0.add (SQUARE_1.sq (BHSP_1.norm V x)) (XCMPLX_0.mul XCMPLX_1.two (BHSP_1.inner V x y))) (SQUARE_1.sq (BHSP_1.norm V y)) ∧
    SQUARE_1.sq (BHSP_1.norm V (ALGSTR_0.sub V.toAddLoopStr x y)) =
      XCMPLX_0.add (XCMPLX_0.sub (SQUARE_1.sq (BHSP_1.norm V x)) (XCMPLX_0.mul XCMPLX_1.two (BHSP_1.inner V x y))) (SQUARE_1.sq (BHSP_1.norm V y)) := by
  have hne := hV.2.1
  have hxy := add_mem hne hx hy
  have hny := neg_mem hne hy
  have hxmy := sub_mem hne hx hy
  have hsq : ∀ z, z ∈ V.carrier → SQUARE_1.sq (BHSP_1.norm V z) = BHSP_1.inner V z z := fun z hz => by
    have hnn : XXREAL_0.le (∅ : TarskiSet.{u}) (BHSP_1.inner V z z) :=
      (hV.1 z z z (∅ : TarskiSet.{u}) hz hz hz zero_isReal).2.1
    exact (SQUARE_1.def2 (BHSP_1.inner_isReal hne hz hz) hnn).2
  have hxxR := BHSP_1.inner_isReal hne hx hx
  have hyyR := BHSP_1.inner_isReal hne hy hy
  have hxyR := BHSP_1.inner_isReal hne hx hy
  constructor
  · rw [hsq _ hxy, hsq _ hx, hsq _ hy]
    rw [inner_add_left hV hx hy hxy, BHSP_1.th2 hV hx hx hy, BHSP_1.th2 hV hy hx hy,
        inner_symm hV hy hx]
    -- (xx + xy) + (xy + yy) = (xx + 2*xy) + yy
    rw [XCMPLX_1.th11 (XCMPLX_0.real_isComplex hxyR)]
    have c1 := XCMPLX_0.real_isComplex hxxR
    have c2 := XCMPLX_0.real_isComplex hxyR
    have c3 := XCMPLX_0.real_isComplex hyyR
    rw [← XCMPLX_1.th1 c1 c2 (XCMPLX_0.add_isComplex c2 c3),
        XCMPLX_1.th1 c2 c2 c3,
        XCMPLX_1.th1 c1 (XCMPLX_0.add_isComplex c2 c2) c3]
  · rw [hsq _ hxmy, hsq _ hx, hsq _ hy]
    rw [BHSP_1.th11 hV hx hy hxmy, BHSP_1.th12 hV hx hx hy, BHSP_1.th12 hV hy hx hy,
        inner_symm hV hy hx]
    -- (xx - xy) - (xy - yy) = (xx - 2*xy) + yy
    have c1 := XCMPLX_0.real_isComplex hxxR
    have c2 := XCMPLX_0.real_isComplex hxyR
    have c3 := XCMPLX_0.real_isComplex hyyR
    -- (xx - xy) - (xy - yy) = ((xx - xy) - xy) + yy = (xx - (xy + xy)) + yy
    rw [XCMPLX_1.th11 c2,
        XCMPLX_1.th37 (XCMPLX_0.sub_isComplex c1 c2) c2 c3,
        ← XCMPLX_1.th36 c1 c2 c2]

/-- RUSUB_5:30: Pythagorean theorem — if x, y are orthogonal, ||x + y||² = ||x||² + ||y||². -/
theorem th30 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier)
    (hort : BHSP_1.areOrthogonal V x y) :
    SQUARE_1.sq (BHSP_1.norm V (ALGSTR_0.add V.toAddMagma x y)) =
      XCMPLX_0.add (SQUARE_1.sq (BHSP_1.norm V x)) (SQUARE_1.sq (BHSP_1.norm V y)) := by
  have h29 := (th29 hV hx hy).1
  have h0 : BHSP_1.inner V x y = (∅ : TarskiSet.{u}) := hort
  rw [h0, mul_zero_r two_isReal, add_zero_r (SQUARE_1.sq_isReal (BHSP_1.norm_isReal V x))] at h29
  exact h29

/-- RUSUB_5:31: Parallelogram law — ||x + y||² + ||x - y||² = 2||x||² + 2||y||². -/
theorem th31 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    XCMPLX_0.add (SQUARE_1.sq (BHSP_1.norm V (ALGSTR_0.add V.toAddMagma x y)))
      (SQUARE_1.sq (BHSP_1.norm V (ALGSTR_0.sub V.toAddLoopStr x y))) =
      XCMPLX_0.add (XCMPLX_0.mul XCMPLX_1.two (SQUARE_1.sq (BHSP_1.norm V x)))
        (XCMPLX_0.mul XCMPLX_1.two (SQUARE_1.sq (BHSP_1.norm V y))) := by
  have ⟨h1, h2⟩ := th29 hV hx hy
  rw [h1, h2]
  have ca := XCMPLX_0.real_isComplex (SQUARE_1.sq_isReal (BHSP_1.norm_isReal V x))
  have cb := XCMPLX_0.real_isComplex (XREAL_0.mul_isReal two_isReal (BHSP_1.inner_isReal hV.2.1 hx hy))
  have cc := XCMPLX_0.real_isComplex (SQUARE_1.sq_isReal (BHSP_1.norm_isReal V y))
  rw [XCMPLX_1.th11 ca, XCMPLX_1.th11 cc]
  let a := SQUARE_1.sq (BHSP_1.norm V x)
  let b := XCMPLX_0.mul XCMPLX_1.two (BHSP_1.inner V x y)
  let c := SQUARE_1.sq (BHSP_1.norm V y)
  have hsub : XCMPLX_0.add (XCMPLX_0.add a b) (XCMPLX_0.sub a b) = XCMPLX_0.add a a := by
    have h1 : XCMPLX_0.add (XCMPLX_0.add a b) (XCMPLX_0.sub a b) = XCMPLX_0.add a (XCMPLX_0.add b (XCMPLX_0.sub a b)) :=
      (XCMPLX_1.th1 ca cb (XCMPLX_0.sub_isComplex ca cb)).symm
    have h2 : XCMPLX_0.add b (XCMPLX_0.sub a b) = a := by
      rw [XCMPLX_0.add_comm cb (XCMPLX_0.sub_isComplex ca cb)]
      exact (XCMPLX_1.th27 ca cb).symm
    rw [h1, h2]
  have hrearr : XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.add a b) c) (XCMPLX_0.add (XCMPLX_0.sub a b) c) =
      XCMPLX_0.add (XCMPLX_0.add (XCMPLX_0.add a b) (XCMPLX_0.sub a b)) (XCMPLX_0.add c c) := by
    have cab := XCMPLX_0.add_isComplex ca cb
    have camb := XCMPLX_0.sub_isComplex ca cb
    rw [← XCMPLX_1.th1 cab cc (XCMPLX_0.add_isComplex camb cc),
        XCMPLX_1.th1 cc camb cc,
        XCMPLX_0.add_comm cc camb,
        ← XCMPLX_1.th1 camb cc cc,
        XCMPLX_1.th1 cab camb (XCMPLX_0.add_isComplex cc cc)]
  exact hrearr.trans (by rw [hsub])

/-- RUSUB_5:32: For any v ∈ V, { u ∈ V | u · v = 0 } is the carrier of a Subspace of V. -/
theorem th32 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ∃ W : BHSP_1.UNITSTR.{u}, RUSUB_1.isSubspace W V ∧
      W.carrier = AXIOMS.sep V.carrier (fun u => BHSP_1.inner V u v = (∅ : TarskiSet.{u})) := by
  refine ⟨OrtCompSet hV (TARSKI.singleton v), (OrtCompSet_isSubspace hV _).1, ?_⟩
  apply TARSKI.extensionality; intro u
  change u ∈ ortCompCarrier V (TARSKI.singleton v) ↔ _
  rw [mem_ortCompCarrier_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨huV, hort⟩
    have hvu : BHSP_1.inner V v u = (∅ : TarskiSet.{u}) := hort v hv (mem_singleton_iff.mpr rfl)
    exact ⟨huV, by rw [inner_symm hV huV hv]; exact hvu⟩
  · rintro ⟨huV, huv⟩
    refine ⟨huV, fun w hwV hwS => ?_⟩
    rw [mem_singleton_iff.mp hwS]
    show BHSP_1.inner V v u = (∅ : TarskiSet.{u})
    rw [inner_symm hV hv huV]; exact huv


/-! ## Section 3: Open-Set Family, TopUnitSpace, Balls, and Spheres (Def5–Def6, Th33–Th54) -/

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one := by
  have h1nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
    have h01 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro z
      change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
      rw [mem_bunion_iff]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (not_mem_empty z)) id⟩
    rw [h01]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
  refine ⟨NAT_1.th2 h1nat, fun h => ?_⟩
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  exact not_mem_empty (∅ : TarskiSet.{u}) (h ▸ hmem)

private theorem zero_lt_two : XXREAL_0.lt (∅ : TarskiSet.{u}) XCMPLX_1.two := by
  have h1nat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
    have h01 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro z
      change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
      rw [mem_bunion_iff]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (not_mem_empty z)) id⟩
    rw [h01]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
  have h2nat : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) := ORDINAL1.succ_isNatural h1nat
  refine ⟨NAT_1.th2 h2nat, fun h => ?_⟩
  have hm : (FUNCT_3.one : TarskiSet.{u}) ∈ (XCMPLX_1.two : TarskiSet.{u}) := by
    change (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.succ FUNCT_3.one
    exact mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
  exact not_mem_empty _ (h ▸ hm)

private theorem lt_of_lt_of_le_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.lt a b) (h2 : XXREAL_0.le b c) : XXREAL_0.lt a c :=
  ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) h1.1 h2,
   fun heq => h1.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) h1.1 (heq ▸ h2))⟩

private theorem lt_of_le_of_lt_r {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.lt b c) : XXREAL_0.lt a c :=
  ⟨XXREAL_0.th2 (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) h1 h2.1,
   fun heq => h2.2 (XXREAL_0.th1 (XREAL_0.real_isExtReal hb) (XREAL_0.real_isExtReal hc) h2.1 (heq.symm ▸ h1))⟩

private theorem real_le_total {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XXREAL_0.le a b ∨ XXREAL_0.le b a :=
  XXREAL_0.le_connected (XREAL_0.real_isExtReal ha) (XREAL_0.real_isExtReal hb)

/-- RUSUB_5:def 5: The family of open sets `Family_open_set(V)` of a RealUnitarySpace V. -/
noncomputable def FamilyOpenSet (V : BHSP_1.UNITSTR.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool V.carrier) (fun M =>
    ∀ x, x ∈ V.carrier → x ∈ M →
      ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧ BHSP_2.Ball V x r ⊆ M)

theorem FamilyOpenSet_sub (V : BHSP_1.UNITSTR.{u}) :
    FamilyOpenSet V ⊆ ZFMISC_1.bool V.carrier :=
  fun _ hM => ((AXIOMS.sep_iff _ _ _).mp hM).1

theorem mem_FamilyOpenSet_iff {V : BHSP_1.UNITSTR.{u}} {M : TarskiSet.{u}} :
    M ∈ FamilyOpenSet V ↔ M ⊆ V.carrier ∧
      ∀ x, x ∈ V.carrier → x ∈ M →
        ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧ BHSP_2.Ball V x r ⊆ M := by
  unfold FamilyOpenSet; rw [AXIOMS.sep_iff, mem_bool_iff]

/-- RUSUB_5:33: r ≤ p → Ball(v, r) ⊆ Ball(v, p). -/
theorem th33 {V : BHSP_1.UNITSTR.{u}} {v r p : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p) (hrp : XXREAL_0.le r p) :
    BHSP_2.Ball V v r ⊆ BHSP_2.Ball V v p := by
  intro y hy
  have hyV := BHSP_2.Ball_sub V v r y hy
  have hlt := (BHSP_2.th40 hyV).mp hy
  exact (BHSP_2.th40 hyV).mpr (lt_of_lt_of_le_r (BHSP_1.norm_isReal V _) hr hp hlt hrp)

/-- RUSUB_5:34: For every v ∈ V, ∃ r > 0 with Ball(v, r) ⊆ V.carrier. -/
theorem th34 {V : BHSP_1.UNITSTR.{u}} (v : TarskiSet.{u}) :
    ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧ BHSP_2.Ball V v r ⊆ V.carrier :=
  ⟨FUNCT_3.one, one_isReal, zero_lt_one, BHSP_2.Ball_sub V v FUNCT_3.one⟩

/-- RUSUB_5:35: If u ∈ Ball(v, r), then ∃ p > 0 with Ball(u, p) ⊆ Ball(v, r). -/
theorem th35 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v u r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hu : u ∈ V.carrier)
    (hr : XREAL_0.isReal r) (huB : u ∈ BHSP_2.Ball V v r) :
    ∃ p, XREAL_0.isReal p ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) p ∧ BHSP_2.Ball V u p ⊆ BHSP_2.Ball V v r := by
  have hdvu : XXREAL_0.lt (BHSP_1.dist V v u) r := (BHSP_2.th41 hu).mp huB
  have hdR : XREAL_0.isReal (BHSP_1.dist V v u) := BHSP_1.norm_isReal V _
  let p := XCMPLX_0.sub r (BHSP_1.dist V v u)
  have hpR : XREAL_0.isReal p := XREAL_0.sub_isReal hr hdR
  have hpPos : XXREAL_0.lt (∅ : TarskiSet.{u}) p := XREAL_1.th50 hdR hr hdvu
  refine ⟨p, hpR, hpPos, fun w hw => ?_⟩
  have hwV := BHSP_2.Ball_sub V u p w hw
  have hduw : XXREAL_0.lt (BHSP_1.dist V u w) p := (BHSP_2.th41 hwV).mp hw
  have htri : XXREAL_0.le (BHSP_1.dist V v w) (XCMPLX_0.add (BHSP_1.dist V v u) (BHSP_1.dist V u w)) :=
    BHSP_1.th35 hV hv hu hwV
  have hsum : XXREAL_0.lt (XCMPLX_0.add (BHSP_1.dist V v u) (BHSP_1.dist V u w))
      (XCMPLX_0.add (BHSP_1.dist V v u) p) := by
    have := XREAL_1.th8 (BHSP_1.norm_isReal V _) hpR hdR hdR hduw (XXREAL_0.le_refl (XREAL_0.real_isExtReal hdR))
    rwa [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (BHSP_1.norm_isReal V _)) (XCMPLX_0.real_isComplex hdR),
         XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hpR) (XCMPLX_0.real_isComplex hdR)] at this
  have hcancel : XCMPLX_0.add (BHSP_1.dist V v u) p = r := by
    rw [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hdR) (XCMPLX_0.real_isComplex hpR)]
    exact (XCMPLX_1.th27 (XCMPLX_0.real_isComplex hr) (XCMPLX_0.real_isComplex hdR)).symm
  rw [hcancel] at hsum
  exact (BHSP_2.th41 hwV).mpr
    (lt_of_le_of_lt_r (BHSP_1.norm_isReal V _) (XREAL_0.add_isReal hdR (BHSP_1.norm_isReal V _)) hr htri hsum)

/-- RUSUB_5:36: If v ∈ Ball(u, r) ∩ Ball(w, p), then ∃ q > 0 with Ball(v, q) ⊆ Ball(u, r) and Ball(v, q) ⊆ Ball(w, p). -/
theorem th36 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {u v w r p : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) (hw : w ∈ V.carrier)
    (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p)
    (hvI : v ∈ BHSP_2.Ball V u r ∩ BHSP_2.Ball V w p) :
    ∃ q, XREAL_0.isReal q ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) q ∧
      BHSP_2.Ball V v q ⊆ BHSP_2.Ball V u r ∧ BHSP_2.Ball V v q ⊆ BHSP_2.Ball V w p := by
  have ⟨hvu, hvw⟩ := mem_binter_iff.mp hvI
  obtain ⟨q1, hq1R, hq1Pos, hq1sub⟩ := th35 hV hu hv hr hvu
  obtain ⟨q2, hq2R, hq2Pos, hq2sub⟩ := th35 hV hw hv hp hvw
  rcases real_le_total hq1R hq2R with hle | hle
  · exact ⟨q1, hq1R, hq1Pos, hq1sub, fun z hz => hq2sub z (th33 hq1R hq2R hle z hz)⟩
  · exact ⟨q2, hq2R, hq2Pos, fun z hz => hq1sub z (th33 hq2R hq1R hle z hz), hq2sub⟩

/-- RUSUB_5:37: Every open ball Ball(v, r) belongs to Family_open_set(V). -/
theorem th37 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    BHSP_2.Ball V v r ∈ FamilyOpenSet V :=
  mem_FamilyOpenSet_iff.mpr ⟨BHSP_2.Ball_sub V v r, fun _ hu huB => th35 hV hv hu hr huB⟩

/-- RUSUB_5:38: V.carrier ∈ Family_open_set(V). -/
theorem th38 (V : BHSP_1.UNITSTR.{u}) :
    V.carrier ∈ FamilyOpenSet V :=
  mem_FamilyOpenSet_iff.mpr ⟨fun _ h => h, fun x _ _ => th34 x⟩

/-- RUSUB_5:39: Family_open_set(V) is closed under binary intersection. -/
theorem th39 {V : BHSP_1.UNITSTR.{u}} (_hV : BHSP_1.isRealUnitarySpace V)
    {M N : TarskiSet.{u}} (hM : M ∈ FamilyOpenSet V) (hN : N ∈ FamilyOpenSet V) :
    M ∩ N ∈ FamilyOpenSet V := by
  have ⟨hMsub, hMop⟩ := mem_FamilyOpenSet_iff.mp hM
  have ⟨_hNsub, hNop⟩ := mem_FamilyOpenSet_iff.mp hN
  refine mem_FamilyOpenSet_iff.mpr ⟨fun x hx => hMsub x (mem_binter_iff.mp hx).1, fun x hxV hxMN => ?_⟩
  have ⟨hxM, hxN⟩ := mem_binter_iff.mp hxMN
  obtain ⟨r1, hr1R, hr1Pos, hr1sub⟩ := hMop x hxV hxM
  obtain ⟨r2, hr2R, hr2Pos, hr2sub⟩ := hNop x hxV hxN
  rcases real_le_total hr1R hr2R with hle | hle
  · refine ⟨r1, hr1R, hr1Pos, fun y hy => mem_binter_iff.mpr ⟨hr1sub y hy, hr2sub y (th33 hr1R hr2R hle y hy)⟩⟩
  · refine ⟨r2, hr2R, hr2Pos, fun y hy => mem_binter_iff.mpr ⟨hr1sub y (th33 hr2R hr1R hle y hy), hr2sub y hy⟩⟩

/-- RUSUB_5:40: Family_open_set(V) is closed under arbitrary union. -/
theorem th40 {V : BHSP_1.UNITSTR.{u}} {A : TarskiSet.{u}} (hA : A ⊆ FamilyOpenSet V) :
    TARSKI.union A ∈ FamilyOpenSet V := by
  refine mem_FamilyOpenSet_iff.mpr ⟨fun x hx => ?_, fun x hxV hxU => ?_⟩
  · obtain ⟨M, hxM, hMA⟩ := (TARSKI.def4 A x).mp hx
    exact (mem_FamilyOpenSet_iff.mp (hA M hMA)).1 x hxM
  · obtain ⟨M, hxM, hMA⟩ := (TARSKI.def4 A x).mp hxU
    obtain ⟨r, hrR, hrPos, hrSub⟩ := (mem_FamilyOpenSet_iff.mp (hA M hMA)).2 x hxV hxM
    exact ⟨r, hrR, hrPos, fun y hy => (TARSKI.def4 A y).mpr ⟨M, hrSub y hy, hMA⟩⟩

/-- RUSUB_5:def 6: TopUnitSpace V = TopStruct (# V.carrier, Family_open_set(V) #). -/
noncomputable def TopUnitSpace (V : BHSP_1.UNITSTR.{u}) : PRE_TOPC.TopStruct.{u} where
  carrier := V.carrier
  topology := FamilyOpenSet V
  topology_family := FamilyOpenSet_sub V

/-- RUSUB_5:41: TopUnitSpace V is a TopSpace. -/
theorem th41 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    PRE_TOPC.isTopSpace (TopUnitSpace V) :=
  ⟨th38 V, fun _ _ hF => th40 hF, fun _ _ _ _ hM hN => th39 hV hM hN⟩

/-- RUSUB_5:42: [#]V is both open and closed in TopUnitSpace V. -/
theorem th42 {V : BHSP_1.UNITSTR.{u}} (_hV : BHSP_1.isRealUnitarySpace V) :
    PRE_TOPC.isOpen (TopUnitSpace V) V.carrier ∧ PRE_TOPC.isClosed (TopUnitSpace V) V.carrier := by
  refine ⟨th38 V, ?_⟩
  change (V.carrier \ V.carrier) ∈ FamilyOpenSet V
  have he : V.carrier \ V.carrier = (∅ : TarskiSet.{u}) :=
    TARSKI.extensionality fun x => ⟨fun hx => absurd (mem_sdiff_iff.mp hx).1 (mem_sdiff_iff.mp hx).2, fun h => absurd h (not_mem_empty x)⟩
  rw [he]
  exact mem_FamilyOpenSet_iff.mpr ⟨fun _ h => absurd h (not_mem_empty _), fun _ _ h => absurd h (not_mem_empty _)⟩

/-- RUSUB_5:43: {}V is both open and closed in TopUnitSpace V. -/
theorem th43 {V : BHSP_1.UNITSTR.{u}} (_hV : BHSP_1.isRealUnitarySpace V) :
    PRE_TOPC.isOpen (TopUnitSpace V) (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isClosed (TopUnitSpace V) (∅ : TarskiSet.{u}) := by
  refine ⟨mem_FamilyOpenSet_iff.mpr ⟨fun _ h => absurd h (not_mem_empty _), fun _ _ h => absurd h (not_mem_empty _)⟩, ?_⟩
  change (V.carrier \ (∅ : TarskiSet.{u})) ∈ FamilyOpenSet V
  have he : V.carrier \ (∅ : TarskiSet.{u}) = V.carrier :=
    TARSKI.extensionality fun x => ⟨fun hx => (mem_sdiff_iff.mp hx).1, fun hx => mem_sdiff_iff.mpr ⟨hx, not_mem_empty x⟩⟩
  rw [he]; exact th38 V

/-- RUSUB_5:44: If V.carrier = {0.V} and r ≠ 0, then Sphere(v, r) is empty. -/
theorem th44 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (htriv : V.carrier = TARSKI.singleton V.ZeroF)
    (hr : r ≠ (∅ : TarskiSet.{u})) :
    BHSP_2.Sphere V v r = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro y
  refine ⟨fun hy => ?_, fun h => absurd h (not_mem_empty y)⟩
  have hyV := BHSP_2.Sphere_sub V v r y hy
  have hnorm : BHSP_1.norm V (ALGSTR_0.sub V.toAddLoopStr v y) = r := ((AXIOMS.sep_iff _ _ y).mp hy).2
  have hv0 : v = V.ZeroF := mem_singleton_iff.mp (htriv ▸ hv)
  have hy0 : y = V.ZeroF := mem_singleton_iff.mp (htriv ▸ hyV)
  rw [hv0, hy0] at hnorm
  have hsub0 : ALGSTR_0.sub V.toAddLoopStr V.ZeroF V.ZeroF = V.ZeroF :=
    add_neg_self hV.2.1 hV.2.2.1 hV.2.2.2.2.2.1 (zero_mem hV.2.1)
  rw [hsub0, (BHSP_1.th26 hV (zero_mem hV.2.1)).mpr rfl] at hnorm
  exact absurd hnorm.symm hr

/-- RUSUB_5:45: If V.carrier ≠ {0.V} and r > 0, then Sphere(v, r) is non-empty. -/
theorem th45 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hnt : V.carrier ≠ TARSKI.singleton V.ZeroF)
    (hr : XREAL_0.isReal r) (hrPos : XXREAL_0.lt (∅ : TarskiSet.{u}) r) :
    BHSP_2.Sphere V v r ≠ (∅ : TarskiSet.{u}) := by
  have hne := hV.2.1
  have hex : ∃ u, u ∈ V.carrier ∧ u ≠ V.ZeroF := by
    apply Classical.byContradiction; intro h
    apply hnt
    apply TARSKI.extensionality; intro z
    rw [mem_singleton_iff]
    constructor
    · intro hz; exact Classical.byContradiction fun hne0 => h ⟨z, hz, hne0⟩
    · rintro rfl; exact zero_mem hne
  obtain ⟨u, huV, hu0⟩ := hex
  have hnuR : XREAL_0.isReal (BHSP_1.norm V u) := BHSP_1.norm_isReal V u
  have hnuNe : BHSP_1.norm V u ≠ (∅ : TarskiSet.{u}) := fun h0 => hu0 ((BHSP_1.th26 hV huV).mp h0)
  have hnuPos : XXREAL_0.lt (∅ : TarskiSet.{u}) (BHSP_1.norm V u) :=
    ⟨BHSP_1.th28 hV huV, hnuNe.symm⟩
  let a := XCMPLX_0.div r (BHSP_1.norm V u)
  have haR : XREAL_0.isReal a := XREAL_0.div_isReal hr hnuR
  have haPos : XXREAL_0.lt (∅ : TarskiSet.{u}) a := XREAL_1.th139 hr hnuR hrPos hnuPos
  let y := ALGSTR_0.sub V.toAddLoopStr v (RLVECT_1.smul V.toRLSStruct a u)
  have hyV : y ∈ V.carrier := sub_mem hne hv (smul_mem hne haR huV)
  have hvy : ALGSTR_0.sub V.toAddLoopStr v y = RLVECT_1.smul V.toRLSStruct a u := by
    have hau := smul_mem hne haR huV
    change ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr (RLVECT_1.smul V.toRLSStruct a u)))) = _
    rw [RLVECT_1.th31 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 (mem_elem hv) (mem_elem (neg_mem hne hau)),
        sub_eq_add_neg, RLVECT_1.th17 hV.2.2.2.1 hV.2.2.2.2.1 hV.2.2.2.2.2.1 (mem_elem hau),
        ← hV.2.2.2.1 _ _ _ (mem_elem hv) (mem_elem (neg_mem hne hv)) (mem_elem hau),
        add_neg_self hne hV.2.2.1 hV.2.2.2.2.2.1 hv,
        hV.2.2.1 _ _ (mem_elem (zero_mem hne)) (mem_elem hau),
        add_zero_eq hV.2.2.2.2.1 hau]
  have hnormY : BHSP_1.norm V (ALGSTR_0.sub V.toAddLoopStr v y) = r := by
    rw [hvy, BHSP_1.th27 hV haR huV, COMPLEX1.th43 haR haPos.1,
        XCMPLX_1.th87 (XCMPLX_0.real_isComplex hr) (XCMPLX_0.real_isComplex hnuR) hnuNe]
  intro he
  exact not_mem_empty y (he ▸ (AXIOMS.sep_iff _ _ y).mpr ⟨hyV, hnormY⟩)

/-- RUSUB_5:46: If r = 0, then Ball(v, r) is empty. -/
theorem th46 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    BHSP_2.Ball V v (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro y
  refine ⟨fun hy => ?_, fun h => absurd h (not_mem_empty y)⟩
  have hyV := BHSP_2.Ball_sub V v (∅ : TarskiSet.{u}) y hy
  have hlt := (BHSP_2.th40 hyV).mp hy
  have hge := BHSP_1.th28 hV (sub_mem hV.2.1 hv hyV)
  exact absurd (XXREAL_0.th1 (XREAL_0.real_isExtReal (BHSP_1.norm_isReal V _)) (XREAL_0.real_isExtReal zero_isReal) hlt.1 hge) hlt.2

/-- RUSUB_5:47: If V.carrier = {0.V} and r > 0, then Ball(v, r) = {0.V}. -/
theorem th47 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (htriv : V.carrier = TARSKI.singleton V.ZeroF)
    (hrPos : XXREAL_0.lt (∅ : TarskiSet.{u}) r) :
    BHSP_2.Ball V v r = TARSKI.singleton V.ZeroF := by
  have hv0 : v = V.ZeroF := mem_singleton_iff.mp (htriv ▸ hv)
  apply TARSKI.extensionality; intro y
  rw [mem_singleton_iff]
  constructor
  · intro hy; exact mem_singleton_iff.mp (htriv ▸ BHSP_2.Ball_sub V v r y hy)
  · rintro rfl; rw [hv0]; exact BHSP_2.th42 hV (zero_mem hV.2.1) hrPos

/-- RUSUB_5:48: If V.carrier ≠ {0.V} and r > 0, then ∃ w ∈ Ball(v, r) with w ≠ v. -/
theorem th48 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hnt : V.carrier ≠ TARSKI.singleton V.ZeroF)
    (hr : XREAL_0.isReal r) (hrPos : XXREAL_0.lt (∅ : TarskiSet.{u}) r) :
    ∃ w, w ∈ V.carrier ∧ w ≠ v ∧ w ∈ BHSP_2.Ball V v r := by
  let r2 := XCMPLX_0.div r XCMPLX_1.two
  have hr2R : XREAL_0.isReal r2 := XREAL_0.div_isReal hr two_isReal
  have hr2Pos : XXREAL_0.lt (∅ : TarskiSet.{u}) r2 := XREAL_1.th139 hr two_isReal hrPos zero_lt_two
  have hSphNe := th45 hV hv hnt hr2R hr2Pos
  obtain ⟨w, hwS⟩ := nonempty_exists hSphNe
  have hwV := BHSP_2.Sphere_sub V v r2 w hwS
  have hnormW : BHSP_1.norm V (ALGSTR_0.sub V.toAddLoopStr v w) = r2 := ((AXIOMS.sep_iff _ _ w).mp hwS).2
  have hwNe : w ≠ v := by
    rintro rfl
    have hsub0 : ALGSTR_0.sub V.toAddLoopStr w w = V.ZeroF :=
      add_neg_self hV.2.1 hV.2.2.1 hV.2.2.2.2.2.1 hwV
    rw [hsub0, (BHSP_1.th26 hV (zero_mem hV.2.1)).mpr rfl] at hnormW
    exact hr2Pos.2 hnormW
  have hr2Lt : XXREAL_0.lt r2 r := XREAL_1.th216 hr hrPos
  exact ⟨w, hwV, hwNe, (BHSP_2.th40 hwV).mpr (hnormW.symm ▸ hr2Lt)⟩

/-- RUSUB_5:49: carrier and topology of TopUnitSpace V. -/
theorem th49 (V : BHSP_1.UNITSTR.{u}) :
    (TopUnitSpace V).carrier = V.carrier ∧ (TopUnitSpace V).topology = FamilyOpenSet V :=
  ⟨rfl, rfl⟩

/-- RUSUB_5:50: Ball(v, r) is open in TopUnitSpace V. -/
theorem th50 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    PRE_TOPC.isOpen (TopUnitSpace V) (BHSP_2.Ball V v r) :=
  th37 hV hv hr

/-- RUSUB_5:51: M is open in TopUnitSpace V iff every v ∈ M has a positive ball Ball(v, r) ⊆ M. -/
theorem th51 {V : BHSP_1.UNITSTR.{u}} {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    PRE_TOPC.isOpen (TopUnitSpace V) M ↔
      ∀ v, v ∈ V.carrier → v ∈ M →
        ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧ BHSP_2.Ball V v r ⊆ M := by
  change M ∈ FamilyOpenSet V ↔ _
  rw [mem_FamilyOpenSet_iff]
  exact ⟨fun h => h.2, fun h => ⟨hM, h⟩⟩

/-- RUSUB_5:52: Any two open balls Ball(v1, r1) ∪ Ball(v2, r2) are contained in a single ball Ball(u, r). -/
theorem th52 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v1 v2 r1 r2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier)
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) :
    ∃ u r, u ∈ V.carrier ∧ XREAL_0.isReal r ∧
      BHSP_2.Ball V v1 r1 ∪ BHSP_2.Ball V v2 r2 ⊆ BHSP_2.Ball V u r := by
  have hdR : XREAL_0.isReal (BHSP_1.dist V v1 v2) := BHSP_1.norm_isReal V _
  let s1 := XCMPLX_0.add (BHSP_1.dist V v1 v2) r2
  have hs1R : XREAL_0.isReal s1 := XREAL_0.add_isReal hdR hr2
  -- Choose r = max(r1, dist(v1, v2) + r2)
  rcases real_le_total hr1 hs1R with hle | hle
  · refine ⟨v1, s1, hv1, hs1R, fun y hy => ?_⟩
    rcases mem_bunion_iff.mp hy with h1 | h2
    · exact th33 hr1 hs1R hle y h1
    · have hyV := BHSP_2.Ball_sub V v2 r2 y h2
      have hd2y : XXREAL_0.lt (BHSP_1.dist V v2 y) r2 := (BHSP_2.th41 hyV).mp h2
      have htri := BHSP_1.th35 hV hv1 hv2 hyV
      have hsum : XXREAL_0.lt (XCMPLX_0.add (BHSP_1.dist V v1 v2) (BHSP_1.dist V v2 y)) s1 := by
        have := XREAL_1.th8 (BHSP_1.norm_isReal V _) hr2 hdR hdR hd2y (XXREAL_0.le_refl (XREAL_0.real_isExtReal hdR))
        rwa [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (BHSP_1.norm_isReal V _)) (XCMPLX_0.real_isComplex hdR),
             XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hr2) (XCMPLX_0.real_isComplex hdR)] at this
      exact (BHSP_2.th41 hyV).mpr
        (lt_of_le_of_lt_r (BHSP_1.norm_isReal V _) (XREAL_0.add_isReal hdR (BHSP_1.norm_isReal V _)) hs1R htri hsum)
  · refine ⟨v1, r1, hv1, hr1, fun y hy => ?_⟩
    rcases mem_bunion_iff.mp hy with h1 | h2
    · exact h1
    · have hyV := BHSP_2.Ball_sub V v2 r2 y h2
      have hd2y : XXREAL_0.lt (BHSP_1.dist V v2 y) r2 := (BHSP_2.th41 hyV).mp h2
      have htri := BHSP_1.th35 hV hv1 hv2 hyV
      have hsum : XXREAL_0.lt (XCMPLX_0.add (BHSP_1.dist V v1 v2) (BHSP_1.dist V v2 y)) s1 := by
        have := XREAL_1.th8 (BHSP_1.norm_isReal V _) hr2 hdR hdR hd2y (XXREAL_0.le_refl (XREAL_0.real_isExtReal hdR))
        rwa [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (BHSP_1.norm_isReal V _)) (XCMPLX_0.real_isComplex hdR),
             XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hr2) (XCMPLX_0.real_isComplex hdR)] at this
      exact (BHSP_2.th41 hyV).mpr
        (lt_of_lt_of_le_r (BHSP_1.norm_isReal V _) hs1R hr1
          (lt_of_le_of_lt_r (BHSP_1.norm_isReal V _) (XREAL_0.add_isReal hdR (BHSP_1.norm_isReal V _)) hs1R htri hsum) hle)

/-- RUSUB_5:53: cl_Ball(v, r) is closed in TopUnitSpace V. -/
theorem th53 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    PRE_TOPC.isClosed (TopUnitSpace V) (BHSP_2.cl_Ball V v r) := by
  change (V.carrier \ BHSP_2.cl_Ball V v r) ∈ FamilyOpenSet V
  refine mem_FamilyOpenSet_iff.mpr ⟨fun x hx => (mem_sdiff_iff.mp hx).1, fun x hxV hxC => ?_⟩
  have hxNot : ¬(x ∈ BHSP_2.cl_Ball V v r) := (mem_sdiff_iff.mp hxC).2
  have hdR : XREAL_0.isReal (BHSP_1.dist V v x) := BHSP_1.norm_isReal V _
  have hgt : XXREAL_0.lt r (BHSP_1.dist V v x) := by
    rcases real_le_total hdR hr with hle | hle
    · exact absurd ((AXIOMS.sep_iff _ _ x).mpr ⟨hxV, hle⟩) hxNot
    · exact ⟨hle, fun heq => hxNot ((AXIOMS.sep_iff _ _ x).mpr ⟨hxV, by rw [heq]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal hdR)⟩)⟩
  let p := XCMPLX_0.sub (BHSP_1.dist V v x) r
  have hpR : XREAL_0.isReal p := XREAL_0.sub_isReal hdR hr
  have hpPos : XXREAL_0.lt (∅ : TarskiSet.{u}) p := XREAL_1.th50 hr hdR hgt
  refine ⟨p, hpR, hpPos, fun y hy => ?_⟩
  have hyV := BHSP_2.Ball_sub V x p y hy
  refine mem_sdiff_iff.mpr ⟨hyV, fun hyCl => ?_⟩
  have hdyv : XXREAL_0.le (BHSP_1.dist V v y) r := ((AXIOMS.sep_iff _ _ y).mp hyCl).2
  have hdxv : XXREAL_0.lt (BHSP_1.dist V x y) p := (BHSP_2.th41 hyV).mp hy
  have hdyx : XXREAL_0.lt (BHSP_1.dist V y x) p := by rw [BHSP_1.dist_symm hV hyV hxV]; exact hdxv
  have htri : XXREAL_0.le (BHSP_1.dist V v x) (XCMPLX_0.add (BHSP_1.dist V v y) (BHSP_1.dist V y x)) :=
    BHSP_1.th35 hV hv hyV hxV
  have hsum : XXREAL_0.lt (XCMPLX_0.add (BHSP_1.dist V v y) (BHSP_1.dist V y x)) (XCMPLX_0.add r p) := by
    have h1 := XREAL_1.th8 (BHSP_1.norm_isReal V _) hpR (BHSP_1.norm_isReal V _) hr hdyx hdyv
    rwa [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex (BHSP_1.norm_isReal V _)) (XCMPLX_0.real_isComplex (BHSP_1.norm_isReal V _)),
         XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hpR) (XCMPLX_0.real_isComplex hr)] at h1
  have hcancel : XCMPLX_0.add r p = BHSP_1.dist V v x := by
    rw [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hr) (XCMPLX_0.real_isComplex hpR)]
    exact (XCMPLX_1.th27 (XCMPLX_0.real_isComplex hdR) (XCMPLX_0.real_isComplex hr)).symm
  rw [hcancel] at hsum
  exact (lt_of_le_of_lt_r hdR (XREAL_0.add_isReal (BHSP_1.norm_isReal V _) (BHSP_1.norm_isReal V _)) hdR htri hsum).2 rfl

/-- RUSUB_5:54: Sphere(v, r) is closed in TopUnitSpace V. -/
theorem th54 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    PRE_TOPC.isClosed (TopUnitSpace V) (BHSP_2.Sphere V v r) := by
  have hT := th41 hV
  have hEq : BHSP_2.Sphere V v r = BHSP_2.cl_Ball V v r \ BHSP_2.Ball V v r := by
    apply TARSKI.extensionality; intro y
    rw [mem_sdiff_iff]
    unfold BHSP_2.Sphere BHSP_2.cl_Ball BHSP_2.Ball
    rw [AXIOMS.sep_iff, AXIOMS.sep_iff, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hyV, heq⟩
      exact ⟨⟨hyV, by rw [heq]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal hr)⟩, fun h => h.2.2 heq⟩
    · rintro ⟨⟨hyV, hle⟩, hnot⟩
      exact ⟨hyV, Classical.byContradiction fun hne => hnot ⟨hyV, hle, hne⟩⟩
  rw [hEq]
  have hclBall := th53 hV hv hr
  have hopBall := th50 hV hv hr
  have hcompBall : PRE_TOPC.isClosed (TopUnitSpace V) (V.carrier \ BHSP_2.Ball V v r) := by
    change (V.carrier \ (V.carrier \ BHSP_2.Ball V v r)) ∈ FamilyOpenSet V
    have hdd : V.carrier \ (V.carrier \ BHSP_2.Ball V v r) = BHSP_2.Ball V v r := by
      apply TARSKI.extensionality; intro y; rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hyV, hn⟩ => Classical.byContradiction fun hyB => hn ⟨hyV, hyB⟩,
        fun hyB => ⟨BHSP_2.Ball_sub V v r y hyB, fun h => h.2 hyB⟩⟩
    rw [hdd]; exact hopBall
  have hInter : BHSP_2.cl_Ball V v r \ BHSP_2.Ball V v r =
      BHSP_2.cl_Ball V v r ∩ (V.carrier \ BHSP_2.Ball V v r) := by
    apply TARSKI.extensionality; intro y; rw [mem_sdiff_iff, mem_binter_iff, mem_sdiff_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, BHSP_2.cl_Ball_sub V v r y h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  rw [hInter]
  -- Complement of intersection is union of complements
  change (V.carrier \ (BHSP_2.cl_Ball V v r ∩ (V.carrier \ BHSP_2.Ball V v r))) ∈ FamilyOpenSet V
  have hU : V.carrier \ (BHSP_2.cl_Ball V v r ∩ (V.carrier \ BHSP_2.Ball V v r)) =
      (V.carrier \ BHSP_2.cl_Ball V v r) ∪ (V.carrier \ (V.carrier \ BHSP_2.Ball V v r)) := by
    apply TARSKI.extensionality; intro y
    rw [mem_sdiff_iff, mem_bunion_iff, mem_sdiff_iff, mem_sdiff_iff, mem_binter_iff]
    constructor
    · rintro ⟨hyV, hn⟩
      by_cases h1 : y ∈ BHSP_2.cl_Ball V v r
      · exact Or.inr ⟨hyV, fun h2 => hn ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hyV, h1⟩
    · rintro (⟨hyV, hn1⟩ | ⟨hyV, hn2⟩)
      · exact ⟨hyV, fun h => hn1 h.1⟩
      · exact ⟨hyV, fun h => hn2 h.2⟩
  rw [hU]
  have hpair : TARSKI.upair (V.carrier \ BHSP_2.cl_Ball V v r) (V.carrier \ (V.carrier \ BHSP_2.Ball V v r)) ⊆ FamilyOpenSet V := fun W hW => by
    rcases (TARSKI.def2 _ _ W).mp hW with rfl | rfl
    · exact hclBall
    · exact hcompBall
  have hEqU : (V.carrier \ BHSP_2.cl_Ball V v r) ∪ (V.carrier \ (V.carrier \ BHSP_2.Ball V v r)) =
      TARSKI.union (TARSKI.upair (V.carrier \ BHSP_2.cl_Ball V v r) (V.carrier \ (V.carrier \ BHSP_2.Ball V v r))) := by
    apply TARSKI.extensionality; intro y; rw [mem_bunion_iff, TARSKI.def4]
    constructor
    · rintro (h | h)
      · exact ⟨_, h, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩
      · exact ⟨_, h, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩
    · rintro ⟨W, hyW, hW⟩
      rcases (TARSKI.def2 _ _ W).mp hW with rfl | rfl
      · exact Or.inl hyW
      · exact Or.inr hyW
  have _ := hT
  rw [hEqU]; exact th40 hpair

end RUSUB_5
