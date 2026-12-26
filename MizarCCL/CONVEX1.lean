module

public import MizarCCL.RUSUB_5
public import MizarCCL.RUSUB_4
public import MizarCCL.BHSP_1
public import MizarCCL.RLVECT_2
public import MizarCCL.RLSUB_1
public import MizarCCL.RLVECT_1
public import MizarCCL.RVSUM_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.ENUMSET1
public import MizarCCL.SETFAM_1
public import MizarCCL.XREAL_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0

@[expose] public section

/-!
# CONVEX1 — Convex Sets and Convex Combinations

1-to-1 Lean 4 formalization of Mizar `CONVEX1` (Noboru Endou, Takashi Mitsuishi, Yasunari Shidama, 2002).
- Section 1: Scalar multiplication of subsets `r * M` (`Def1`), convex sets (`Def2`),
  basic closure properties, half-spaces (`lm1`–`lm10`, `th1`–`th20`).
- Section 2: Convex linear combinations (`Def3`, `lm11`–`lm15`, `th21`–`th29`).
- Section 3: Convex hull `ConvexFamily M` (`Def4`), `conv M` (`Def5`), and `th30`–`th41`.
-/

namespace CONVEX1

universe u

private theorem mem_bunion_iff {A B x : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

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

private theorem smul_mem {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ V.carrier) :
    RLVECT_1.smul V a x ∈ V.carrier :=
  FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨(XREAL_0.def1 _).mp ha, hx⟩)

private theorem zero_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) :
    V.ZeroF ∈ V.carrier :=
  elem_mem hne V.zeroF_elem

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h01 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro z
    change z ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u})
    rw [mem_bunion_iff]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => absurd h0 (not_mem_empty z)) id⟩
  rw [h01]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  XREAL_0.natural_isReal one_isNatural

private theorem rC {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) : XCMPLX_0.isComplex a :=
  XCMPLX_0.real_isComplex ha

private theorem add_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add a (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem zero_add_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.add (∅ : TarskiSet.{u}) a = a := by
  rw [XCMPLX_0.add_comm (rC zero_isReal) (rC ha)]; exact add_zero_r ha

private theorem mul_zero_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  rw [XCMPLX_0.mul_real ha zero_isReal, ARYTM_0.th12 ha zero_isReal rfl]

private theorem one_ne_zero : (FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => by
  have h0 : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) :=
    (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
  rw [h] at h0
  exact not_mem_empty _ h0

private theorem mul_one_r {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    XCMPLX_0.mul a FUNCT_3.one = a := by
  rw [XCMPLX_0.mul_real ha one_isReal]
  exact ARYTM_0.th19 ha one_isReal rfl

private theorem add_zero_vec {V : ALGSTR_0.AddLoopStr.{u}} (hrz : RLVECT_1.isRightZeroed V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x V.ZeroF = x :=
  hrz x (mem_elem hx)

private theorem zero_add_vec {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hrz : RLVECT_1.isRightZeroed V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma V.ZeroF x = x :=
  (hab V.ZeroF x (mem_elem (zero_mem hne)) (mem_elem hx)).trans (add_zero_vec hrz hx)

private theorem add_neg_self {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hrc : ALGSTR_0.isRightComplementable V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x (ALGSTR_0.neg V x) = V.ZeroF := by
  obtain ⟨w, hw, hxw⟩ := hrc x (mem_elem hx)
  have hlc : ALGSTR_0.isLeftComplementableElem V x := ⟨w, hw, (hab w x hw (mem_elem hx)).trans hxw⟩
  exact (hab x (ALGSTR_0.neg V x) (mem_elem hx) (mem_elem (neg_mem hne hx))).trans (ALGSTR_0.neg_spec hlc)

private theorem neg_add_self {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hrc : ALGSTR_0.isRightComplementable V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V x) x = V.ZeroF :=
  (hab (ALGSTR_0.neg V x) x (mem_elem (neg_mem hne hx)) (mem_elem hx)).trans (add_neg_self hne hab hrc hx)

/-! ## Section 1: Scalar Multiplication of Subsets and Convex Sets (Def1–Def2, Lm1–Lm10, Th1–Th20) -/

/-- CONVEX1:def 1: Scalar multiplication `r * M = { r * v | v ∈ M }`. -/
noncomputable def setSmul (V : RLVECT_1.RLSStruct.{u}) (r M : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep V.carrier (fun x => ∃ v, v ∈ V.carrier ∧ v ∈ M ∧ x = RLVECT_1.smul V r v)

theorem setSmul_sub (V : RLVECT_1.RLSStruct.{u}) (r M : TarskiSet.{u}) :
    setSmul V r M ⊆ V.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem setSmul_mem {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {r M x : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    x ∈ setSmul V r M ↔ ∃ v, v ∈ V.carrier ∧ v ∈ M ∧ x = RLVECT_1.smul V r v := by
  unfold setSmul; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨v, hvV, hvM, rfl⟩
    exact ⟨smul_mem hne hr hvV, v, hvV, hvM, rfl⟩

/-- CONVEX1:def 2: `M is convex` iff for all u, v ∈ M and 0 < r < 1, r*u + (1-r)*v ∈ M. -/
def isConvex (V : RLVECT_1.RLSStruct.{u}) (M : TarskiSet.{u}) : Prop :=
  ∀ u v r, u ∈ V.carrier → v ∈ V.carrier → XREAL_0.isReal r →
    XXREAL_0.lt (∅ : TarskiSet.{u}) r → XXREAL_0.lt r FUNCT_3.one →
    u ∈ M → v ∈ M →
    ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V r u)
      (RLVECT_1.smul V (XCMPLX_0.sub FUNCT_3.one r) v) ∈ M

/-- CONVEX1:1: If M is convex, then r * M is convex. -/
theorem th1 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hvd : RLVECT_1.isVectorDistributive V) (hsa : RLVECT_1.isScalarAssociative V)
    {M r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hM : isConvex V M) :
    isConvex V (setSmul V r M) := by
  intro u v t _ _ ht ht0 ht1 hu hv
  obtain ⟨u0, hu0V, hu0M, rfl⟩ := (setSmul_mem hne hr).mp hu
  obtain ⟨v0, hv0V, hv0M, rfl⟩ := (setSmul_mem hne hr).mp hv
  have h1t : XREAL_0.isReal (XCMPLX_0.sub FUNCT_3.one t) := XREAL_0.sub_isReal one_isReal ht
  have hcombM := hM u0 v0 t hu0V hv0V ht ht0 ht1 hu0M hv0M
  have htu0 := smul_mem hne ht hu0V
  have h1tv0 := smul_mem hne h1t hv0V
  refine (setSmul_mem hne hr).mpr ⟨_, add_mem hne htu0 h1tv0, hcombM, ?_⟩
  rw [hvd r _ _ hr (mem_elem htu0) (mem_elem h1tv0),
      ← hsa r t u0 hr ht (mem_elem hu0V),
      ← hsa r (XCMPLX_0.sub FUNCT_3.one t) v0 hr h1t (mem_elem hv0V),
      XCMPLX_0.mul_comm (rC hr) (rC ht),
      XCMPLX_0.mul_comm (rC hr) (rC h1t),
      hsa t r u0 ht hr (mem_elem hu0V),
      hsa (XCMPLX_0.sub FUNCT_3.one t) r v0 h1t hr (mem_elem hv0V)]

/-- CONVEX1:2: If M and N are convex, then M + N is convex. -/
theorem th2 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (hvd : RLVECT_1.isVectorDistributive V)
    {M N : TarskiSet.{u}} (hM : isConvex V M) (hN : isConvex V N) :
    isConvex V (RUSUB_4.setAdd V.toAddLoopStr M N) := by
  intro u v t _ _ ht ht0 ht1 hu hv
  obtain ⟨m1, n1, hm1V, hn1V, hm1M, hn1N, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hu
  obtain ⟨m2, n2, hm2V, hn2V, hm2M, hn2N, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hv
  have h1t : XREAL_0.isReal (XCMPLX_0.sub FUNCT_3.one t) := XREAL_0.sub_isReal one_isReal ht
  have hmM := hM m1 m2 t hm1V hm2V ht ht0 ht1 hm1M hm2M
  have hnN := hN n1 n2 t hn1V hn2V ht ht0 ht1 hn1N hn2N
  have htm1 := smul_mem hne ht hm1V
  have htn1 := smul_mem hne ht hn1V
  have h1tm2 := smul_mem hne h1t hm2V
  have h1tn2 := smul_mem hne h1t hn2V
  refine (RUSUB_4.setAdd_mem hne).mpr ⟨_, _, add_mem hne htm1 h1tm2, add_mem hne htn1 h1tn2, hmM, hnN, ?_⟩
  rw [hvd t m1 n1 ht (mem_elem hm1V) (mem_elem hn1V),
      hvd (XCMPLX_0.sub FUNCT_3.one t) m2 n2 h1t (mem_elem hm2V) (mem_elem hn2V),
      hass _ _ _ (mem_elem htm1) (mem_elem htn1) (mem_elem (add_mem hne h1tm2 h1tn2)),
      ← hass _ _ _ (mem_elem htn1) (mem_elem h1tm2) (mem_elem h1tn2),
      hab _ _ (mem_elem htn1) (mem_elem h1tm2),
      hass _ _ _ (mem_elem h1tm2) (mem_elem htn1) (mem_elem h1tn2),
      ← hass _ _ _ (mem_elem htm1) (mem_elem h1tm2) (mem_elem (add_mem hne htn1 h1tn2))]

/-- CONVEX1:3: If M and N are convex in a RealLinearSpace V, then M - N is convex. -/
theorem th3 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M N : TarskiSet.{u}} (hM : isConvex V M) (hN : isConvex V N) :
    isConvex V (RUSUB_5.setSub V.toAddLoopStr M N) := by
  have hne := hV.1
  have hab := hV.2.1
  have hass := hV.2.2.1
  intro u v t _ _ ht ht0 ht1 hu hv
  obtain ⟨m1, n1, hm1V, hn1V, hm1M, hn1N, rfl⟩ := (RUSUB_5.setSub_mem hne).mp hu
  obtain ⟨m2, n2, hm2V, hn2V, hm2M, hn2N, rfl⟩ := (RUSUB_5.setSub_mem hne).mp hv
  have h1t : XREAL_0.isReal (XCMPLX_0.sub FUNCT_3.one t) := XREAL_0.sub_isReal one_isReal ht
  have hmM := hM m1 m2 t hm1V hm2V ht ht0 ht1 hm1M hm2M
  have hnN := hN n1 n2 t hn1V hn2V ht ht0 ht1 hn1N hn2N
  have htm1 := smul_mem hne ht hm1V
  have htn1 := smul_mem hne ht hn1V
  have h1tm2 := smul_mem hne h1t hm2V
  have h1tn2 := smul_mem hne h1t hn2V
  refine (RUSUB_5.setSub_mem hne).mpr ⟨_, _, add_mem hne htm1 h1tm2, add_mem hne htn1 h1tn2, hmM, hnN, ?_⟩
  rw [RLVECT_1.th34 hV ht (mem_elem hm1V) (mem_elem hn1V),
      RLVECT_1.th34 hV h1t (mem_elem hm2V) (mem_elem hn2V)]
  change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma _ (ALGSTR_0.neg V.toAddLoopStr _))
    (ALGSTR_0.add V.toAddMagma _ (ALGSTR_0.neg V.toAddLoopStr _)) =
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma _ _) (ALGSTR_0.neg V.toAddLoopStr (ALGSTR_0.add V.toAddMagma _ _))
  rw [RLVECT_1.th31 hab hass hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem htn1) (mem_elem h1tn2)]
  change _ = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma _ _)
    (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr _) (ALGSTR_0.neg V.toAddLoopStr _))
  have hntn1 := neg_mem hne htn1
  have hn1tn2 := neg_mem hne h1tn2
  rw [hass _ _ _ (mem_elem htm1) (mem_elem hntn1) (mem_elem (add_mem hne h1tm2 hn1tn2)),
      ← hass _ _ _ (mem_elem hntn1) (mem_elem h1tm2) (mem_elem hn1tn2),
      hab _ _ (mem_elem hntn1) (mem_elem h1tm2),
      hass _ _ _ (mem_elem h1tm2) (mem_elem hntn1) (mem_elem hn1tn2),
      ← hass _ _ _ (mem_elem htm1) (mem_elem h1tm2) (mem_elem (add_mem hne hntn1 hn1tn2))]

/-- CONVEX1:4: M is convex ↔ ∀ r ∈ (0, 1), r*M + (1-r)*M ⊆ M. -/
theorem th4 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M : TarskiSet.{u}} :
    isConvex V M ↔ ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r → XXREAL_0.lt r FUNCT_3.one →
      RUSUB_4.setAdd V.toAddLoopStr (setSmul V r M) (setSmul V (XCMPLX_0.sub FUNCT_3.one r) M) ⊆ M := by
  constructor
  · intro hM r hr hr0 hr1 x hx
    have h1r := XREAL_0.sub_isReal one_isReal hr
    obtain ⟨u, v, _, _, hu, hv, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hx
    obtain ⟨u0, hu0V, hu0M, rfl⟩ := (setSmul_mem hne hr).mp hu
    obtain ⟨v0, hv0V, hv0M, rfl⟩ := (setSmul_mem hne h1r).mp hv
    exact hM u0 v0 r hu0V hv0V hr hr0 hr1 hu0M hv0M
  · intro h u v r huV hvV hr hr0 hr1 huM hvM
    have h1r := XREAL_0.sub_isReal one_isReal hr
    exact h r hr hr0 hr1 _ ((RUSUB_4.setAdd_mem hne).mpr
      ⟨RLVECT_1.smul V r u, RLVECT_1.smul V (XCMPLX_0.sub FUNCT_3.one r) v,
       smul_mem hne hr huV, smul_mem hne h1r hvV,
       (setSmul_mem hne hr).mpr ⟨u, huV, huM, rfl⟩,
       (setSmul_mem hne h1r).mpr ⟨v, hvV, hvM, rfl⟩, rfl⟩)

/-- CONVEX1:5: If M is convex in an Abelian RLSStruct, then ∀ r ∈ (0, 1), (1-r)*M + r*M ⊆ M. -/
theorem th5 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    {M : TarskiSet.{u}} (hM : isConvex V M) :
    ∀ r, XREAL_0.isReal r → XXREAL_0.lt (∅ : TarskiSet.{u}) r → XXREAL_0.lt r FUNCT_3.one →
      RUSUB_4.setAdd V.toAddLoopStr (setSmul V (XCMPLX_0.sub FUNCT_3.one r) M) (setSmul V r M) ⊆ M := by
  intro r hr hr0 hr1
  rw [RUSUB_4.setAdd_comm hne hab]
  exact (th4 hne).mp hM r hr hr0 hr1

/-- CONVEX1:6: If M and N are convex, then for any real r, r*M + (1-r)*N is convex. -/
theorem th6 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (hvd : RLVECT_1.isVectorDistributive V) (hsa : RLVECT_1.isScalarAssociative V)
    {M N r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hM : isConvex V M) (hN : isConvex V N) :
    isConvex V (RUSUB_4.setAdd V.toAddLoopStr (setSmul V r M) (setSmul V (XCMPLX_0.sub FUNCT_3.one r) N)) :=
  th2 hne hab hass hvd (th1 hne hvd hsa hr hM) (th1 hne hvd hsa (XREAL_0.sub_isReal one_isReal hr) hN)

/-- CONVEX1 Lm1 & Th32: 1 * M = M. -/
theorem lm1 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hsu : RLVECT_1.isScalarUnital V) {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    setSmul V FUNCT_3.one M = M := by
  apply TARSKI.extensionality; intro x
  rw [setSmul_mem hne one_isReal]
  constructor
  · rintro ⟨v, hvV, hvM, rfl⟩; rwa [hsu v (mem_elem hvV)]
  · intro hxM; exact ⟨x, hM x hxM, hxM, (hsu x (mem_elem (hM x hxM))).symm⟩

/-- CONVEX1 Lm2 & Th34: For non-empty M ⊆ V in a RealLinearSpace, 0 * M = {0.V}. -/
theorem lm2 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hMne : M ≠ (∅ : TarskiSet.{u})) :
    setSmul V (∅ : TarskiSet.{u}) M = TARSKI.singleton V.ZeroF := by
  apply TARSKI.extensionality; intro x
  rw [setSmul_mem hV.1 zero_isReal, mem_singleton_iff]
  constructor
  · rintro ⟨v, hvV, _, rfl⟩
    exact RLVECT_1.th10 hV zero_isReal (mem_elem hvV) (Or.inl rfl)
  · rintro rfl
    obtain ⟨v, hvM⟩ := nonempty_exists hMne
    have hvV := hM v hvM
    exact ⟨v, hvV, hvM, (RLVECT_1.th10 hV zero_isReal (mem_elem hvV) (Or.inl rfl)).symm⟩

/-- CONVEX1 Lm3 & Th36: (M1 + M2) + M3 = M1 + (M2 + M3). -/
theorem lm3 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : RLVECT_1.isAddAssociative V.toAddMagma) (M1 M2 M3 : TarskiSet.{u}) :
    RUSUB_4.setAdd V (RUSUB_4.setAdd V M1 M2) M3 = RUSUB_4.setAdd V M1 (RUSUB_4.setAdd V M2 M3) := by
  apply TARSKI.extensionality; intro x
  rw [RUSUB_4.setAdd_mem hne, RUSUB_4.setAdd_mem hne]
  constructor
  · rintro ⟨u, m3, _, hm3V, hu, hm3M3, rfl⟩
    obtain ⟨m1, m2, hm1V, hm2V, hm1M1, hm2M2, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hu
    exact ⟨m1, ALGSTR_0.add V.toAddMagma m2 m3, hm1V, add_mem hne hm2V hm3V, hm1M1,
      (RUSUB_4.setAdd_mem hne).mpr ⟨m2, m3, hm2V, hm3V, hm2M2, hm3M3, rfl⟩,
      hass m1 m2 m3 (mem_elem hm1V) (mem_elem hm2V) (mem_elem hm3V)⟩
  · rintro ⟨m1, u, hm1V, _, hm1M1, hu, rfl⟩
    obtain ⟨m2, m3, hm2V, hm3V, hm2M2, hm3M3, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hu
    exact ⟨ALGSTR_0.add V.toAddMagma m1 m2, m3, add_mem hne hm1V hm2V, hm3V,
      (RUSUB_4.setAdd_mem hne).mpr ⟨m1, m2, hm1V, hm2V, hm1M1, hm2M2, rfl⟩, hm3M3,
      (hass m1 m2 m3 (mem_elem hm1V) (mem_elem hm2V) (mem_elem hm3V)).symm⟩

/-- CONVEX1 Lm4 & Th37: r1 * (r2 * M) = (r1 * r2) * M. -/
theorem lm4 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hsa : RLVECT_1.isScalarAssociative V) {M r1 r2 : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) :
    setSmul V r1 (setSmul V r2 M) = setSmul V (XCMPLX_0.mul r1 r2) M := by
  apply TARSKI.extensionality; intro x
  rw [setSmul_mem hne hr1, setSmul_mem hne (XREAL_0.mul_isReal hr1 hr2)]
  constructor
  · rintro ⟨u, _, hu, rfl⟩
    obtain ⟨v, hvV, hvM, rfl⟩ := (setSmul_mem hne hr2).mp hu
    exact ⟨v, hvV, hvM, (hsa r1 r2 v hr1 hr2 (mem_elem hvV)).symm⟩
  · rintro ⟨v, hvV, hvM, rfl⟩
    exact ⟨RLVECT_1.smul V r2 v, smul_mem hne hr2 hvV, (setSmul_mem hne hr2).mpr ⟨v, hvV, hvM, rfl⟩,
      hsa r1 r2 v hr1 hr2 (mem_elem hvV)⟩

/-- CONVEX1 Lm5 & Th38: r * (M1 + M2) = r * M1 + r * M2. -/
theorem lm5 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hvd : RLVECT_1.isVectorDistributive V) {M1 M2 r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    setSmul V r (RUSUB_4.setAdd V.toAddLoopStr M1 M2) =
      RUSUB_4.setAdd V.toAddLoopStr (setSmul V r M1) (setSmul V r M2) := by
  apply TARSKI.extensionality; intro x
  rw [setSmul_mem hne hr, RUSUB_4.setAdd_mem hne]
  constructor
  · rintro ⟨u, _, hu, rfl⟩
    obtain ⟨m1, m2, hm1V, hm2V, hm1M1, hm2M2, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hu
    exact ⟨RLVECT_1.smul V r m1, RLVECT_1.smul V r m2, smul_mem hne hr hm1V, smul_mem hne hr hm2V,
      (setSmul_mem hne hr).mpr ⟨m1, hm1V, hm1M1, rfl⟩,
      (setSmul_mem hne hr).mpr ⟨m2, hm2V, hm2M2, rfl⟩,
      hvd r m1 m2 hr (mem_elem hm1V) (mem_elem hm2V)⟩
  · rintro ⟨u1, u2, _, _, hu1, hu2, rfl⟩
    obtain ⟨m1, hm1V, hm1M1, rfl⟩ := (setSmul_mem hne hr).mp hu1
    obtain ⟨m2, hm2V, hm2M2, rfl⟩ := (setSmul_mem hne hr).mp hu2
    exact ⟨ALGSTR_0.add V.toAddMagma m1 m2, add_mem hne hm1V hm2V,
      (RUSUB_4.setAdd_mem hne).mpr ⟨m1, m2, hm1V, hm2V, hm1M1, hm2M2, rfl⟩,
      (hvd r m1 m2 hr (mem_elem hm1V) (mem_elem hm2V)).symm⟩

/-- CONVEX1 Lm6 & Th39: M ⊆ N → r * M ⊆ r * N. -/
theorem lm6 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hMN : M ⊆ N) :
    setSmul V r M ⊆ setSmul V r N := by
  intro x hx
  obtain ⟨v, hvV, hvM, rfl⟩ := (setSmul_mem hne hr).mp hx
  exact (setSmul_mem hne hr).mpr ⟨v, hvV, hMN v hvM, rfl⟩

/-- CONVEX1 Lm7 & Th33: r * ∅ = ∅. -/
theorem lm7 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    setSmul V r (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro x
  rw [setSmul_mem hne hr]
  exact ⟨fun ⟨v, _, hv, _⟩ => absurd hv (not_mem_empty v), fun h => absurd h (not_mem_empty x)⟩

/-- CONVEX1 Lm8 & Th40: ∅ + N = ∅. -/
theorem lm8 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) (N : TarskiSet.{u}) :
    RUSUB_4.setAdd V (∅ : TarskiSet.{u}) N = (∅ : TarskiSet.{u}) :=
  RUSUB_5.th5 hne (Or.inl rfl)

/-- CONVEX1 Lm9 & Th35: M + {0.V} = M. -/
theorem lm9 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hrz : RLVECT_1.isRightZeroed V) {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    RUSUB_4.setAdd V M (TARSKI.singleton V.ZeroF) = M := by
  apply TARSKI.extensionality; intro x
  rw [RUSUB_4.setAdd_mem hne]
  constructor
  · rintro ⟨u, w, huV, _, huM, hwS, rfl⟩
    rw [mem_singleton_iff.mp hwS, add_zero_vec hrz huV]; exact huM
  · intro hxM
    exact ⟨x, V.ZeroF, hM x hxM, zero_mem hne, hxM, mem_singleton_iff.mpr rfl, (add_zero_vec hrz (hM x hxM)).symm⟩

/-- CONVEX1:7: M is convex ↔ v + M is convex. -/
theorem th7 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M v : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hvV : v ∈ V.carrier) :
    isConvex V M ↔ isConvex V (RUSUB_4.setAddVec V.toAddLoopStr v M) := by
  have hne := hV.1
  have hab := hV.2.1
  have hass := hV.2.2.1
  have hrz := hV.2.2.2.1
  have hrc := hV.2.2.2.2.1
  have hvd := hV.2.2.2.2.2.1
  have hsd := hV.2.2.2.2.2.2.1
  have hsu := hV.2.2.2.2.2.2.2.2
  have hEq : RUSUB_4.setAddVec V.toAddLoopStr v M = RUSUB_4.setAdd V.toAddLoopStr (TARSKI.singleton v) M := by
    apply TARSKI.extensionality; intro x
    rw [RUSUB_4.setAddVec_mem hne hvV, RUSUB_4.setAdd_mem hne]
    constructor
    · rintro ⟨u, huV, huM, rfl⟩; exact ⟨v, u, hvV, huV, mem_singleton_iff.mpr rfl, huM, rfl⟩
    · rintro ⟨w, u, _, huV, hwS, huM, rfl⟩; rw [mem_singleton_iff.mp hwS]; exact ⟨u, huV, huM, rfl⟩
  have hSingConv : ∀ w, w ∈ V.carrier → isConvex V (TARSKI.singleton w) := fun w hwV => by
    intro x y r _ _ hr _ _ hx hy
    rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy,
        ← hsd r (XCMPLX_0.sub FUNCT_3.one r) w hr (XREAL_0.sub_isReal one_isReal hr) (mem_elem hwV),
        XCMPLX_0.add_comm (rC hr) (rC (XREAL_0.sub_isReal one_isReal hr)),
        (XCMPLX_1.th27 (rC one_isReal) (rC hr)).symm, hsu w (mem_elem hwV)]
    exact mem_singleton_iff.mpr rfl
  constructor
  · intro hMc; rw [hEq]; exact th2 hne hab hass hvd (hSingConv v hvV) hMc
  · intro hvMc
    have hMeq : M = RUSUB_4.setAdd V.toAddLoopStr (TARSKI.singleton (ALGSTR_0.neg V.toAddLoopStr v))
        (RUSUB_4.setAddVec V.toAddLoopStr v M) := by
      apply TARSKI.extensionality; intro x
      rw [RUSUB_4.setAdd_mem hne]
      constructor
      · intro hxM
        have hxV := hM x hxM
        refine ⟨ALGSTR_0.neg V.toAddLoopStr v, ALGSTR_0.add V.toAddMagma v x,
          neg_mem hne hvV, add_mem hne hvV hxV, mem_singleton_iff.mpr rfl,
          (RUSUB_4.setAddVec_mem hne hvV).mpr ⟨x, hxV, hxM, rfl⟩, ?_⟩
        rw [← hass _ _ _ (mem_elem (neg_mem hne hvV)) (mem_elem hvV) (mem_elem hxV),
            neg_add_self hne hab hrc hvV, zero_add_vec hne hab hrz hxV]
      · rintro ⟨w, u, _, _, hwS, hu, rfl⟩
        rw [mem_singleton_iff.mp hwS]
        obtain ⟨m, hmV, hmM, rfl⟩ := (RUSUB_4.setAddVec_mem hne hvV).mp hu
        rw [← hass _ _ _ (mem_elem (neg_mem hne hvV)) (mem_elem hvV) (mem_elem hmV),
            neg_add_self hne hab hrc hvV, zero_add_vec hne hab hrz hmV]
        exact hmM
    rw [hMeq]; exact th2 hne hab hass hvd (hSingConv _ (neg_mem hne hvV)) hvMc

/-- CONVEX1:8: Up((0).V) = {0.V} is convex. -/
theorem th8 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    isConvex V (RUSUB_4.UpRLS (RLSUB_1.ZeroSubspace hV)) := by
  have hAff := (RUSUB_4.th24 (RLSUB_1.ZeroSubspace_isSubspace hV)).1
  intro u v r huV hvV hr _ _ hu hv
  have h1r := XREAL_0.sub_isReal one_isReal hr
  have hsub : XCMPLX_0.sub FUNCT_3.one (XCMPLX_0.sub FUNCT_3.one r) = r := by
    rw [XCMPLX_1.th37 (rC one_isReal) (rC one_isReal) (rC hr), XCMPLX_1.th14 (rC one_isReal), zero_add_r hr]
  have hmem := hAff v u r hvV huV hr hv hu
  rwa [hV.2.1 _ _ (mem_elem (smul_mem hV.1 h1r hvV)) (mem_elem (smul_mem hV.1 hr huV))] at hmem

/-- CONVEX1:9: Up((Omega).V) = V.carrier is convex. -/
theorem th9 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    isConvex V (RUSUB_4.UpRLS (RLSUB_1.OmegaSubspace V)) := by
  intro u v r huV hvV hr _ _ _ _
  exact add_mem hV.1 (smul_mem hV.1 hr huV) (smul_mem hV.1 (XREAL_0.sub_isReal one_isReal hr) hvV)

/-- CONVEX1:10: The empty set is convex. -/
theorem th10 (V : RLVECT_1.RLSStruct.{u}) : isConvex V (∅ : TarskiSet.{u}) :=
  fun _ _ _ _ _ _ _ _ hu _ => absurd hu (not_mem_empty _)

/-- CONVEX1:11: If M1, M2 are convex, then r1*M1 + r2*M2 is convex. -/
theorem th11 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (hvd : RLVECT_1.isVectorDistributive V) (hsa : RLVECT_1.isScalarAssociative V)
    {M1 M2 r1 r2 : TarskiSet.{u}} (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hM1 : isConvex V M1) (hM2 : isConvex V M2) :
    isConvex V (RUSUB_4.setAdd V.toAddLoopStr (setSmul V r1 M1) (setSmul V r2 M2)) :=
  th2 hne hab hass hvd (th1 hne hvd hsa hr1 hM1) (th1 hne hvd hsa hr2 hM2)

/-- CONVEX1:12: (r1 + r2) * M ⊆ r1 * M + r2 * M. -/
theorem th12 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hsd : RLVECT_1.isScalarDistributive V) {M r1 r2 : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) :
    setSmul V (XCMPLX_0.add r1 r2) M ⊆ RUSUB_4.setAdd V.toAddLoopStr (setSmul V r1 M) (setSmul V r2 M) := by
  intro x hx
  obtain ⟨v, hvV, hvM, rfl⟩ := (setSmul_mem hne (XREAL_0.add_isReal hr1 hr2)).mp hx
  exact (RUSUB_4.setAdd_mem hne).mpr ⟨RLVECT_1.smul V r1 v, RLVECT_1.smul V r2 v,
    smul_mem hne hr1 hvV, smul_mem hne hr2 hvV,
    (setSmul_mem hne hr1).mpr ⟨v, hvV, hvM, rfl⟩,
    (setSmul_mem hne hr2).mpr ⟨v, hvV, hvM, rfl⟩,
    hsd r1 r2 v hr1 hr2 (mem_elem hvV)⟩

/-- CONVEX1 Lm10: If r1 ≥ 0, r2 ≥ 0, and M is convex in a RealLinearSpace, then r1*M + r2*M ⊆ (r1 + r2)*M. -/
theorem lm10 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M r1 r2 : TarskiSet.{u}} (hMsub : M ⊆ V.carrier)
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hr1nn : XXREAL_0.le (∅ : TarskiSet.{u}) r1) (hr2nn : XXREAL_0.le (∅ : TarskiSet.{u}) r2)
    (hM : isConvex V M) :
    RUSUB_4.setAdd V.toAddLoopStr (setSmul V r1 M) (setSmul V r2 M) ⊆ setSmul V (XCMPLX_0.add r1 r2) M := by
  have hne := hV.1
  by_cases hMe : M = (∅ : TarskiSet.{u})
  · rw [hMe, lm7 hne hr1, lm8 hne]; exact fun _ h => absurd h (not_mem_empty _)
  by_cases hr1z : r1 = (∅ : TarskiSet.{u})
  · rw [hr1z, lm2 hV hMsub hMe, zero_add_r hr2, RUSUB_4.setAdd_comm hne hV.2.1, lm9 hne hV.2.2.2.1 (setSmul_sub V r2 M)]
  by_cases hr2z : r2 = (∅ : TarskiSet.{u})
  · rw [hr2z, lm2 hV hMsub hMe, add_zero_r hr1, lm9 hne hV.2.2.2.1 (setSmul_sub V r1 M)]
  have hr1Pos : XXREAL_0.lt (∅ : TarskiSet.{u}) r1 := ⟨hr1nn, fun h => hr1z h.symm⟩
  have hr2Pos : XXREAL_0.lt (∅ : TarskiSet.{u}) r2 := ⟨hr2nn, fun h => hr2z h.symm⟩
  let s := XCMPLX_0.add r1 r2
  have hsR : XREAL_0.isReal s := XREAL_0.add_isReal hr1 hr2
  have hsPos : XXREAL_0.lt (∅ : TarskiSet.{u}) s := by
    have h := XREAL_1.th8 zero_isReal hr1 zero_isReal hr2 hr1Pos hr2nn
    rwa [add_zero_r zero_isReal] at h
  have hsNe : s ≠ (∅ : TarskiSet.{u}) := fun h => hsPos.2 h.symm
  let t := XCMPLX_0.div r1 s
  have htR : XREAL_0.isReal t := XREAL_0.div_isReal hr1 hsR
  have htPos : XXREAL_0.lt (∅ : TarskiSet.{u}) t := XREAL_1.th139 hr1 hsR hr1Pos hsPos
  have hr1LtS : XXREAL_0.lt r1 s := by
    have h := XREAL_1.th8 zero_isReal hr2 hr1 hr1 hr2Pos (XXREAL_0.le_refl (XREAL_0.real_isExtReal hr1))
    rw [zero_add_r hr1, XCMPLX_0.add_comm (rC hr2) (rC hr1)] at h
    exact h
  have htLt1 : XXREAL_0.lt t FUNCT_3.one := by
    have h := XREAL_1.th74 hr1 hsR hsR hsPos hr1LtS
    rwa [XCMPLX_1.th60 (rC hsR) hsNe] at h
  have h1mt : XCMPLX_0.sub FUNCT_3.one t = XCMPLX_0.div r2 s := by
    have hsum : XCMPLX_0.add t (XCMPLX_0.div r2 s) = FUNCT_3.one := by
      change XCMPLX_0.add (XCMPLX_0.div r1 s) (XCMPLX_0.div r2 s) = FUNCT_3.one
      rw [XCMPLX_1.th62 (rC hr1) (rC hr2) (rC hsR), XCMPLX_1.th60 (rC hsR) hsNe]
    have h := congrArg (fun z => XCMPLX_0.sub z t) hsum
    have h2 : XCMPLX_0.sub (XCMPLX_0.add t (XCMPLX_0.div r2 s)) t = XCMPLX_0.div r2 s := by
      rw [XCMPLX_0.add_comm (rC htR) (rC (XREAL_0.div_isReal hr2 hsR))]
      exact (XCMPLX_1.th26 (rC (XREAL_0.div_isReal hr2 hsR)) (rC htR)).symm
    exact h.symm.trans h2
  intro x hx
  obtain ⟨u, v, _, _, hu, hv, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hx
  obtain ⟨u0, hu0V, hu0M, rfl⟩ := (setSmul_mem hne hr1).mp hu
  obtain ⟨v0, hv0V, hv0M, rfl⟩ := (setSmul_mem hne hr2).mp hv
  have hcombM := hM u0 v0 t hu0V hv0V htR htPos htLt1 hu0M hv0M
  have htu0 := smul_mem hne htR hu0V
  have h1tv0 := smul_mem hne (XREAL_0.sub_isReal one_isReal htR) hv0V
  refine (setSmul_mem hne hsR).mpr ⟨_, add_mem hne htu0 h1tv0, hcombM, ?_⟩
  rw [hV.2.2.2.2.2.1 s _ _ hsR (mem_elem htu0) (mem_elem h1tv0),
      ← hV.2.2.2.2.2.2.2.1 s t u0 hsR htR (mem_elem hu0V),
      ← hV.2.2.2.2.2.2.2.1 s (XCMPLX_0.sub FUNCT_3.one t) v0 hsR (XREAL_0.sub_isReal one_isReal htR) (mem_elem hv0V),
      h1mt,
      XCMPLX_0.mul_comm (rC hsR) (rC htR), XCMPLX_1.th87 (rC hr1) (rC hsR) hsNe,
      XCMPLX_0.mul_comm (rC hsR) (rC (XREAL_0.div_isReal hr2 hsR)), XCMPLX_1.th87 (rC hr2) (rC hsR) hsNe]

/-- CONVEX1:13: If r1 ≥ 0, r2 ≥ 0, and M is convex in a RealLinearSpace, then r1*M + r2*M = (r1 + r2)*M. -/
theorem th13 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M r1 r2 : TarskiSet.{u}} (hMsub : M ⊆ V.carrier)
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2)
    (hr1nn : XXREAL_0.le (∅ : TarskiSet.{u}) r1) (hr2nn : XXREAL_0.le (∅ : TarskiSet.{u}) r2)
    (hM : isConvex V M) :
    RUSUB_4.setAdd V.toAddLoopStr (setSmul V r1 M) (setSmul V r2 M) = setSmul V (XCMPLX_0.add r1 r2) M :=
  TARSKI.extensionality fun x =>
    ⟨lm10 hV hMsub hr1 hr2 hr1nn hr2nn hM x, th12 hV.1 hV.2.2.2.2.2.2.1 hr1 hr2 x⟩

/-- CONVEX1:14: If M1, M2, M3 are convex, then r1*M1 + r2*M2 + r3*M3 is convex. -/
theorem th14 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma) (hass : RLVECT_1.isAddAssociative V.toAddMagma)
    (hvd : RLVECT_1.isVectorDistributive V) (hsa : RLVECT_1.isScalarAssociative V)
    {M1 M2 M3 r1 r2 r3 : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) (hr3 : XREAL_0.isReal r3)
    (hM1 : isConvex V M1) (hM2 : isConvex V M2) (hM3 : isConvex V M3) :
    isConvex V (RUSUB_4.setAdd V.toAddLoopStr
      (RUSUB_4.setAdd V.toAddLoopStr (setSmul V r1 M1) (setSmul V r2 M2)) (setSmul V r3 M3)) :=
  th2 hne hab hass hvd (th11 hne hab hass hvd hsa hr1 hr2 hM1 hM2) (th1 hne hvd hsa hr3 hM3)

/-- CONVEX1:15: The intersection `meet F` of any family of convex subsets is convex. -/
theorem th15 {V : RLVECT_1.RLSStruct.{u}} {F : TarskiSet.{u}}
    (hF : ∀ M, M ∈ F → isConvex V M) :
    isConvex V (SETFAM_1.meet F) := by
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · rw [hFe, SETFAM_1.def1_empty]; exact th10 V
  · intro u v r huV hvV hr hr0 hr1 hu hv
    refine (SETFAM_1.def1 hFe).mpr fun M hMF =>
      hF M hMF u v r huV hvV hr hr0 hr1 ((SETFAM_1.def1 hFe).mp hu M hMF) ((SETFAM_1.def1 hFe).mp hv M hMF)

/-- CONVEX1:16: Every Affine subset of an Abelian RLSStruct is convex. -/
theorem th16 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hab : RLVECT_1.isAbelian V.toAddMagma)
    {M : TarskiSet.{u}} (hAff : RUSUB_4.isAffine V M) :
    isConvex V M := by
  intro u v r huV hvV hr _ _ huM hvM
  have h1r := XREAL_0.sub_isReal one_isReal hr
  have hmem := hAff v u r hvV huV hr hvM huM
  rwa [hab _ _ (mem_elem (smul_mem hne h1r hvV)) (mem_elem (smul_mem hne hr huV))] at hmem

/-- CONVEX1:17: Closed half-space { u ∈ V | u · v ≥ r } is convex. -/
theorem th17 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    isConvex V.toRLSStruct (AXIOMS.sep V.carrier (fun u => XXREAL_0.le r (BHSP_1.inner V u v))) := by
  have hne := hV.2.1
  intro u1 u2 t hu1V hu2V ht ht0 ht1 hu1M hu2M
  have h1t := XREAL_0.sub_isReal one_isReal ht
  have h1tPos : XXREAL_0.lt (∅ : TarskiSet.{u}) (XCMPLX_0.sub FUNCT_3.one t) := XREAL_1.th50 ht one_isReal ht1
  have hle1 : XXREAL_0.le r (BHSP_1.inner V u1 v) := ((AXIOMS.sep_iff _ _ u1).mp hu1M).2
  have hle2 : XXREAL_0.le r (BHSP_1.inner V u2 v) := ((AXIOMS.sep_iff _ _ u2).mp hu2M).2
  have hm1 := XREAL_1.th64 hr (BHSP_1.inner_isReal hne hu1V hv) ht hle1 ht0.1
  have hm2 := XREAL_1.th64 hr (BHSP_1.inner_isReal hne hu2V hv) h1t hle2 h1tPos.1
  have hsum := XREAL_1.th7 (XREAL_0.mul_isReal hr ht) (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu1V hv) ht)
    (XREAL_0.mul_isReal hr h1t) (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu2V hv) h1t) hm1 hm2
  have hlhs : XCMPLX_0.add (XCMPLX_0.mul r t) (XCMPLX_0.mul r (XCMPLX_0.sub FUNCT_3.one t)) = r := by
    rw [← XCMPLX_1.th8 (rC hr) (rC ht) (rC h1t), XCMPLX_0.add_comm (rC ht) (rC h1t),
        (XCMPLX_1.th27 (rC one_isReal) (rC ht)).symm, mul_one_r hr]
  rw [hlhs] at hsum
  have htu1 := smul_mem hne ht hu1V
  have h1tu2 := smul_mem hne h1t hu2V
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨add_mem hne htu1 h1tu2, ?_⟩
  rw [(hV.1 (RLVECT_1.smul V.toRLSStruct t u1) (RLVECT_1.smul V.toRLSStruct (XCMPLX_0.sub FUNCT_3.one t) u2) v (∅ : TarskiSet.{u}) htu1 h1tu2 hv zero_isReal).2.2.2.1,
      (hV.1 u1 v v t hu1V hv hv ht).2.2.2.2,
      (hV.1 u2 v v (XCMPLX_0.sub FUNCT_3.one t) hu2V hv hv h1t).2.2.2.2,
      XCMPLX_0.mul_comm (rC ht) (rC (BHSP_1.inner_isReal hne hu1V hv)),
      XCMPLX_0.mul_comm (rC h1t) (rC (BHSP_1.inner_isReal hne hu2V hv))]
  exact hsum

/-- CONVEX1:18: Open half-space { u ∈ V | u · v > r } is convex. -/
theorem th18 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    isConvex V.toRLSStruct (AXIOMS.sep V.carrier (fun u => XXREAL_0.lt r (BHSP_1.inner V u v))) := by
  have hne := hV.2.1
  intro u1 u2 t hu1V hu2V ht ht0 ht1 hu1M hu2M
  have h1t := XREAL_0.sub_isReal one_isReal ht
  have h1tPos : XXREAL_0.lt (∅ : TarskiSet.{u}) (XCMPLX_0.sub FUNCT_3.one t) := XREAL_1.th50 ht one_isReal ht1
  have hlt1 : XXREAL_0.lt r (BHSP_1.inner V u1 v) := ((AXIOMS.sep_iff _ _ u1).mp hu1M).2
  have hlt2 : XXREAL_0.lt r (BHSP_1.inner V u2 v) := ((AXIOMS.sep_iff _ _ u2).mp hu2M).2
  have hm1 := XREAL_1.th68 hr (BHSP_1.inner_isReal hne hu1V hv) ht ht0 hlt1
  have hm2 := XREAL_1.th68 hr (BHSP_1.inner_isReal hne hu2V hv) h1t h1tPos hlt2
  have hsum := XREAL_1.th8 (XREAL_0.mul_isReal hr ht) (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu1V hv) ht)
    (XREAL_0.mul_isReal hr h1t) (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu2V hv) h1t) hm1 hm2.1
  have hlhs : XCMPLX_0.add (XCMPLX_0.mul r t) (XCMPLX_0.mul r (XCMPLX_0.sub FUNCT_3.one t)) = r := by
    rw [← XCMPLX_1.th8 (rC hr) (rC ht) (rC h1t), XCMPLX_0.add_comm (rC ht) (rC h1t),
        (XCMPLX_1.th27 (rC one_isReal) (rC ht)).symm, mul_one_r hr]
  rw [hlhs] at hsum
  have htu1 := smul_mem hne ht hu1V
  have h1tu2 := smul_mem hne h1t hu2V
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨add_mem hne htu1 h1tu2, ?_⟩
  rw [(hV.1 (RLVECT_1.smul V.toRLSStruct t u1) (RLVECT_1.smul V.toRLSStruct (XCMPLX_0.sub FUNCT_3.one t) u2) v (∅ : TarskiSet.{u}) htu1 h1tu2 hv zero_isReal).2.2.2.1,
      (hV.1 u1 v v t hu1V hv hv ht).2.2.2.2,
      (hV.1 u2 v v (XCMPLX_0.sub FUNCT_3.one t) hu2V hv hv h1t).2.2.2.2,
      XCMPLX_0.mul_comm (rC ht) (rC (BHSP_1.inner_isReal hne hu1V hv)),
      XCMPLX_0.mul_comm (rC h1t) (rC (BHSP_1.inner_isReal hne hu2V hv))]
  exact hsum

/-- CONVEX1:19: Closed half-space { u ∈ V | u · v ≤ r } is convex. -/
theorem th19 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    isConvex V.toRLSStruct (AXIOMS.sep V.carrier (fun u => XXREAL_0.le (BHSP_1.inner V u v) r)) := by
  have hne := hV.2.1
  intro u1 u2 t hu1V hu2V ht ht0 ht1 hu1M hu2M
  have h1t := XREAL_0.sub_isReal one_isReal ht
  have h1tPos : XXREAL_0.lt (∅ : TarskiSet.{u}) (XCMPLX_0.sub FUNCT_3.one t) := XREAL_1.th50 ht one_isReal ht1
  have hle1 : XXREAL_0.le (BHSP_1.inner V u1 v) r := ((AXIOMS.sep_iff _ _ u1).mp hu1M).2
  have hle2 : XXREAL_0.le (BHSP_1.inner V u2 v) r := ((AXIOMS.sep_iff _ _ u2).mp hu2M).2
  have hm1 := XREAL_1.th64 (BHSP_1.inner_isReal hne hu1V hv) hr ht hle1 ht0.1
  have hm2 := XREAL_1.th64 (BHSP_1.inner_isReal hne hu2V hv) hr h1t hle2 h1tPos.1
  have hsum := XREAL_1.th7 (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu1V hv) ht) (XREAL_0.mul_isReal hr ht)
    (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu2V hv) h1t) (XREAL_0.mul_isReal hr h1t) hm1 hm2
  have hrhs : XCMPLX_0.add (XCMPLX_0.mul r t) (XCMPLX_0.mul r (XCMPLX_0.sub FUNCT_3.one t)) = r := by
    rw [← XCMPLX_1.th8 (rC hr) (rC ht) (rC h1t), XCMPLX_0.add_comm (rC ht) (rC h1t),
        (XCMPLX_1.th27 (rC one_isReal) (rC ht)).symm, mul_one_r hr]
  rw [hrhs] at hsum
  have htu1 := smul_mem hne ht hu1V
  have h1tu2 := smul_mem hne h1t hu2V
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨add_mem hne htu1 h1tu2, ?_⟩
  rw [(hV.1 (RLVECT_1.smul V.toRLSStruct t u1) (RLVECT_1.smul V.toRLSStruct (XCMPLX_0.sub FUNCT_3.one t) u2) v (∅ : TarskiSet.{u}) htu1 h1tu2 hv zero_isReal).2.2.2.1,
      (hV.1 u1 v v t hu1V hv hv ht).2.2.2.2,
      (hV.1 u2 v v (XCMPLX_0.sub FUNCT_3.one t) hu2V hv hv h1t).2.2.2.2,
      XCMPLX_0.mul_comm (rC ht) (rC (BHSP_1.inner_isReal hne hu1V hv)),
      XCMPLX_0.mul_comm (rC h1t) (rC (BHSP_1.inner_isReal hne hu2V hv))]
  exact hsum

/-- CONVEX1:20: Open half-space { u ∈ V | u · v < r } is convex. -/
theorem th20 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v r : TarskiSet.{u}} (hv : v ∈ V.carrier) (hr : XREAL_0.isReal r) :
    isConvex V.toRLSStruct (AXIOMS.sep V.carrier (fun u => XXREAL_0.lt (BHSP_1.inner V u v) r)) := by
  have hne := hV.2.1
  intro u1 u2 t hu1V hu2V ht ht0 ht1 hu1M hu2M
  have h1t := XREAL_0.sub_isReal one_isReal ht
  have h1tPos : XXREAL_0.lt (∅ : TarskiSet.{u}) (XCMPLX_0.sub FUNCT_3.one t) := XREAL_1.th50 ht one_isReal ht1
  have hlt1 : XXREAL_0.lt (BHSP_1.inner V u1 v) r := ((AXIOMS.sep_iff _ _ u1).mp hu1M).2
  have hlt2 : XXREAL_0.lt (BHSP_1.inner V u2 v) r := ((AXIOMS.sep_iff _ _ u2).mp hu2M).2
  have hm1 := XREAL_1.th68 (BHSP_1.inner_isReal hne hu1V hv) hr ht ht0 hlt1
  have hm2 := XREAL_1.th68 (BHSP_1.inner_isReal hne hu2V hv) hr h1t h1tPos hlt2
  have hsum := XREAL_1.th8 (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu1V hv) ht) (XREAL_0.mul_isReal hr ht)
    (XREAL_0.mul_isReal (BHSP_1.inner_isReal hne hu2V hv) h1t) (XREAL_0.mul_isReal hr h1t) hm1 hm2.1
  have hrhs : XCMPLX_0.add (XCMPLX_0.mul r t) (XCMPLX_0.mul r (XCMPLX_0.sub FUNCT_3.one t)) = r := by
    rw [← XCMPLX_1.th8 (rC hr) (rC ht) (rC h1t), XCMPLX_0.add_comm (rC ht) (rC h1t),
        (XCMPLX_1.th27 (rC one_isReal) (rC ht)).symm, mul_one_r hr]
  rw [hrhs] at hsum
  have htu1 := smul_mem hne ht hu1V
  have h1tu2 := smul_mem hne h1t hu2V
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨add_mem hne htu1 h1tu2, ?_⟩
  rw [(hV.1 (RLVECT_1.smul V.toRLSStruct t u1) (RLVECT_1.smul V.toRLSStruct (XCMPLX_0.sub FUNCT_3.one t) u2) v (∅ : TarskiSet.{u}) htu1 h1tu2 hv zero_isReal).2.2.2.1,
      (hV.1 u1 v v t hu1V hv hv ht).2.2.2.2,
      (hV.1 u2 v v (XCMPLX_0.sub FUNCT_3.one t) hu2V hv hv h1t).2.2.2.2,
      XCMPLX_0.mul_comm (rC ht) (rC (BHSP_1.inner_isReal hne hu1V hv)),
      XCMPLX_0.mul_comm (rC h1t) (rC (BHSP_1.inner_isReal hne hu2V hv))]
  exact hsum

/-! ## Section 2: Convex Linear Combinations (Def3, Lm11–Lm15, Th21–Th29) -/

private theorem num1_eq_one : (CARD_1.num1 : TarskiSet.{u}) = FUNCT_3.one := by
  apply TARSKI.extensionality; intro z
  change z ∈ (∅ : TarskiSet.{u}) ∪ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ z ∈ TARSKI.singleton (∅ : TarskiSet.{u})
  rw [mem_bunion_iff]
  exact ⟨fun h => h.elim (fun h0 => absurd h0 (not_mem_empty z)) id, Or.inr⟩

private theorem two_isNatural : ORDINAL1.isNatural (CARD_1.num2 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural (num1_eq_one.symm ▸ one_isNatural)

private theorem three_isNatural : ORDINAL1.isNatural (CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural two_isNatural

private theorem four_isNatural : ORDINAL1.isNatural (ORDINAL1.succ CARD_1.num3 : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural three_isNatural

private theorem nat_ext {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) : XXREAL_0.isExtReal n :=
  XXREAL_0.real_isExtReal (XREAL_0.natural_isReal hn)

private theorem nat_le_trans {a b c : TarskiSet.{u}}
    (ha : ORDINAL1.isNatural a) (hb : ORDINAL1.isNatural b) (hc : ORDINAL1.isNatural c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.le b c) : XXREAL_0.le a c :=
  XXREAL_0.th2 (nat_ext ha) (nat_ext hb) (nat_ext hc) h1 h2

private theorem one_ne_two : (FUNCT_3.one : TarskiSet.{u}) ≠ (CARD_1.num2 : TarskiSet.{u}) := by
  intro h
  have h1 : (FUNCT_3.one : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) := by
    rw [← num1_eq_one]; exact ORDINAL1.th6 CARD_1.num1
  rw [← h] at h1
  exact ORDINAL1.not_mem_self _ h1

private theorem one_ne_three : (FUNCT_3.one : TarskiSet.{u}) ≠ (CARD_1.num3 : TarskiSet.{u}) := by
  intro h
  have h12 : (FUNCT_3.one : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) := by
    rw [← num1_eq_one]; exact ORDINAL1.th6 CARD_1.num1
  have h13 : (FUNCT_3.one : TarskiSet.{u}) ∈ (CARD_1.num3 : TarskiSet.{u}) :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl h12)
  rw [← h] at h13
  exact ORDINAL1.not_mem_self _ h13

private theorem two_ne_three : (CARD_1.num2 : TarskiSet.{u}) ≠ (CARD_1.num3 : TarskiSet.{u}) := by
  intro h
  have h23 : (CARD_1.num2 : TarskiSet.{u}) ∈ (CARD_1.num3 : TarskiSet.{u}) := ORDINAL1.th6 CARD_1.num2
  rw [← h] at h23
  exact ORDINAL1.not_mem_self _ h23

private theorem num2_eq_add : (CARD_1.num2 : TarskiSet.{u}) = XCMPLX_0.add FUNCT_3.one FUNCT_3.one := by
  change ORDINAL1.succ CARD_1.num1 = XCMPLX_0.add FUNCT_3.one FUNCT_3.one
  rw [num1_eq_one, NAT_1.th38 one_isNatural]

private theorem num3_eq_add : (CARD_1.num3 : TarskiSet.{u}) = XCMPLX_0.add CARD_1.num2 FUNCT_3.one :=
  NAT_1.th38 two_isNatural

private theorem num4_eq_add : (ORDINAL1.succ CARD_1.num3 : TarskiSet.{u}) = XCMPLX_0.add CARD_1.num3 FUNCT_3.one :=
  NAT_1.th38 three_isNatural

private theorem one_le_two : XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) CARD_1.num2 := by
  rw [num2_eq_add]; exact NAT_1.th11 one_isNatural one_isNatural

private theorem two_le_three : XXREAL_0.le (CARD_1.num2 : TarskiSet.{u}) CARD_1.num3 := by
  rw [num3_eq_add]; exact NAT_1.th11 two_isNatural one_isNatural

private theorem three_le_four : XXREAL_0.le (CARD_1.num3 : TarskiSet.{u}) (ORDINAL1.succ CARD_1.num3) := by
  rw [num4_eq_add]; exact NAT_1.th11 three_isNatural one_isNatural

private theorem one_le_three : XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) CARD_1.num3 :=
  nat_le_trans one_isNatural two_isNatural three_isNatural one_le_two two_le_three

private theorem one_le_four : XXREAL_0.le (FUNCT_3.one : TarskiSet.{u}) (ORDINAL1.succ CARD_1.num3) :=
  nat_le_trans one_isNatural three_isNatural four_isNatural one_le_three three_le_four

private theorem two_le_four : XXREAL_0.le (CARD_1.num2 : TarskiSet.{u}) (ORDINAL1.succ CARD_1.num3) :=
  nat_le_trans two_isNatural three_isNatural four_isNatural two_le_three three_le_four

private theorem one_mem_Seg1 : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg FUNCT_3.one := by
  rw [FINSEQ_1.th2.1]; exact mem_singleton_iff.mpr rfl

private theorem one_mem_Seg2 : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg CARD_1.num2 := by
  rw [FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)

private theorem two_mem_Seg2 : (CARD_1.num2 : TarskiSet.{u}) ∈ FINSEQ_1.Seg CARD_1.num2 := by
  rw [FINSEQ_1.th2.2]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)

private theorem one_mem_Seg3 : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg CARD_1.num3 :=
  (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_ext one_isNatural), one_le_three⟩

private theorem two_mem_Seg3 : (CARD_1.num2 : TarskiSet.{u}) ∈ FINSEQ_1.Seg CARD_1.num3 :=
  (FINSEQ_1.th1 two_isNatural).mpr ⟨one_le_two, two_le_three⟩

private theorem three_mem_Seg3 : (CARD_1.num3 : TarskiSet.{u}) ∈ FINSEQ_1.Seg CARD_1.num3 :=
  (FINSEQ_1.th1 three_isNatural).mpr ⟨one_le_three, XXREAL_0.le_refl (nat_ext three_isNatural)⟩

private theorem finseq_dom_eq_Seg {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    RELAT_1.dom p = FINSEQ_1.Seg (FINSEQ_1.len p) :=
  (FINSEQ_1.def3 hp).symm

private theorem len_eq_zero_iff {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.len p = (∅ : TarskiSet.{u}) ↔ p = (∅ : TarskiSet.{u}) := by
  constructor
  · intro h
    have hd : RELAT_1.dom p = (∅ : TarskiSet.{u}) := by
      rw [finseq_dom_eq_Seg hp, h, FINSEQ_1.seg_zero]
    exact RELAT_1.th41 hp.1.1 (Or.inl hd)
  · rintro rfl; exact FINSEQ_1.len_empty

private theorem nat_cases_le3 {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    n = (∅ : TarskiSet.{u}) ∨ n = FUNCT_3.one ∨ n = CARD_1.num2 ∨ n = CARD_1.num3 ∨
      FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num3) ⊆ FINSEQ_1.Seg n := by
  by_cases h0 : n = (∅ : TarskiSet.{u}); · exact Or.inl h0
  by_cases h1 : n = FUNCT_3.one; · exact Or.inr (Or.inl h1)
  by_cases h2 : n = CARD_1.num2; · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : n = CARD_1.num3; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  right; right; right; right
  rcases XXREAL_0.le_connected (nat_ext hn) (nat_ext three_isNatural) with hle3 | h3le
  · exfalso
    rw [num3_eq_add] at hle3
    rcases NAT_1.th8 hn two_isNatural hle3 with hle2 | rfl
    · rw [num2_eq_add] at hle2
      rcases NAT_1.th8 hn one_isNatural hle2 with hle1 | rfl
      · have h1eq : (FUNCT_3.one : TarskiSet.{u}) = XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one :=
          (zero_add_r one_isReal).symm
        rw [h1eq] at hle1
        rcases NAT_1.th8 hn ORDINAL1.empty_isNatural hle1 with hle0 | hEq1
        · exact h0 (XXREAL_0.th1 (nat_ext hn) (nat_ext ORDINAL1.empty_isNatural) hle0 (NAT_1.th2 hn))
        · exact h1 (hEq1.trans h1eq.symm)
      · exact h2 (num2_eq_add.symm)
    · exact h3 (num3_eq_add.symm)
  · have h3lt : XXREAL_0.lt CARD_1.num3 n := ⟨h3le, fun h => h3 h.symm⟩
    have h4le : XXREAL_0.le (ORDINAL1.succ CARD_1.num3) n := by
      rcases XXREAL_0.le_connected (nat_ext four_isNatural) (nat_ext hn) with h | h
      · exact h
      · by_cases heq : n = ORDINAL1.succ CARD_1.num3
        · rw [heq]; exact XXREAL_0.le_refl (nat_ext four_isNatural)
        · exfalso
          have hlt4 : XXREAL_0.lt n (XCMPLX_0.add CARD_1.num3 FUNCT_3.one) := by
            rw [← num4_eq_add]; exact ⟨h, heq⟩
          exact h3lt.2 (XXREAL_0.th1 (nat_ext three_isNatural) (nat_ext hn) h3le ((NAT_1.th13 hn three_isNatural).mp hlt4))
    exact (FINSEQ_1.th5 four_isNatural hn).mp h4le

private theorem singleton_finseq_of_oneToOne {p x : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hrng : RELAT_1.rng p = TARSKI.singleton x) :
    p = FINSEQ_1.singletonSeq x := by
  have hfn : FUNCT_1.isFunction p := hp.1
  have hnat := FINSEQ_1.len_isNatural hp
  have hdom := finseq_dom_eq_Seg hp
  have hlen1 : FINSEQ_1.len p = FUNCT_3.one := by
    rcases nat_cases_le3 hnat with h0 | h1 | h2 | h3 | h4
    · have hpe : p = (∅ : TarskiSet.{u}) := (len_eq_zero_iff hp).mp h0
      rw [hpe, RELAT_1.th38.2] at hrng
      exact absurd (hrng ▸ mem_singleton_iff.mpr rfl) (not_mem_empty x)
    · exact h1
    · have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, h2]; exact one_mem_Seg2
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, h2]; exact two_mem_Seg2
      have hv1 : FUNCT_1.apply p FUNCT_3.one = x := mem_singleton_iff.mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
      have hv2 : FUNCT_1.apply p CARD_1.num2 = x := mem_singleton_iff.mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
      exact absurd (h11 _ _ h1d h2d (hv1.trans hv2.symm)) one_ne_two
    · have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, h3]; exact one_mem_Seg3
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, h3]; exact two_mem_Seg3
      have hv1 : FUNCT_1.apply p FUNCT_3.one = x := mem_singleton_iff.mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
      have hv2 : FUNCT_1.apply p CARD_1.num2 = x := mem_singleton_iff.mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
      exact absurd (h11 _ _ h1d h2d (hv1.trans hv2.symm)) one_ne_two
    · have h1s : (FUNCT_3.one : TarskiSet.{u}) ∈ FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num3) :=
        (FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_ext one_isNatural), one_le_four⟩
      have h2s : (CARD_1.num2 : TarskiSet.{u}) ∈ FINSEQ_1.Seg (ORDINAL1.succ CARD_1.num3) :=
        (FINSEQ_1.th1 two_isNatural).mpr ⟨one_le_two, two_le_four⟩
      have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom]; exact h4 _ h1s
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom]; exact h4 _ h2s
      have hv1 : FUNCT_1.apply p FUNCT_3.one = x := mem_singleton_iff.mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
      have hv2 : FUNCT_1.apply p CARD_1.num2 = x := mem_singleton_iff.mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
      exact absurd (h11 _ _ h1d h2d (hv1.trans hv2.symm)) one_ne_two
  have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, hlen1]; exact one_mem_Seg1
  have hv1 : FUNCT_1.apply p FUNCT_3.one = x := mem_singleton_iff.mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
  exact (FINSEQ_1.th40 hp).mpr ⟨hlen1, hv1⟩

private theorem pair_finseq_of_oneToOne {p x y : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hrng : RELAT_1.rng p = TARSKI.upair x y) (hxy : x ≠ y) :
    p = FINSEQ_1.pairSeq x y ∨ p = FINSEQ_1.pairSeq y x := by
  have hfn : FUNCT_1.isFunction p := hp.1
  have hnat := FINSEQ_1.len_isNatural hp
  have hdom := finseq_dom_eq_Seg hp
  have hlen2 : FINSEQ_1.len p = CARD_1.num2 := by
    rcases nat_cases_le3 hnat with h0 | h1 | h2 | h3 | h4
    · have hpe : p = (∅ : TarskiSet.{u}) := (len_eq_zero_iff hp).mp h0
      rw [hpe, RELAT_1.th38.2] at hrng
      exact absurd (hrng ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl)) (not_mem_empty x)
    · obtain ⟨a, had, hax⟩ := (FUNCT_1.def3 hfn.2).mp (hrng.symm ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl))
      obtain ⟨b, hbd, hby⟩ := (FUNCT_1.def3 hfn.2).mp (hrng.symm ▸ (TARSKI.def2 x y y).mpr (Or.inr rfl))
      rw [hdom, h1, FINSEQ_1.th2.1, TARSKI.def1] at had hbd
      rw [had, ← hbd] at hax
      exact absurd (hax.trans hby.symm) hxy
    · exact h2
    · have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, h3]; exact one_mem_Seg3
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, h3]; exact two_mem_Seg3
      have h3d : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, h3]; exact three_mem_Seg3
      have hv1 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
      have hv2 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
      have hv3 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h3d, rfl⟩)
      rcases hv1 with h1v | h1v <;> rcases hv2 with h2v | h2v <;> rcases hv3 with h3v | h3v
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · exact absurd (h11 _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
      · exact absurd (h11 _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
      · exact absurd (h11 _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
      · exact absurd (h11 _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
    · have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by
        rw [hdom]; exact h4 _ ((FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_ext one_isNatural), one_le_four⟩)
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by
        rw [hdom]; exact h4 _ ((FINSEQ_1.th1 two_isNatural).mpr ⟨one_le_two, two_le_four⟩)
      have h3d : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom p := by
        rw [hdom]; exact h4 _ ((FINSEQ_1.th1 three_isNatural).mpr ⟨one_le_three, three_le_four⟩)
      have hv1 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
      have hv2 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
      have hv3 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h3d, rfl⟩)
      rcases hv1 with h1v | h1v <;> rcases hv2 with h2v | h2v <;> rcases hv3 with h3v | h3v
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · exact absurd (h11 _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
      · exact absurd (h11 _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
      · exact absurd (h11 _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
      · exact absurd (h11 _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, hlen2]; exact one_mem_Seg2
  have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, hlen2]; exact two_mem_Seg2
  have hv1 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
  have hv2 := (TARSKI.def2 x y _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
  rcases hv1 with h1v | h1v <;> rcases hv2 with h2v | h2v
  · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact Or.inl ((FINSEQ_1.th44 hp).mpr ⟨hlen2, h1v, h2v⟩)
  · exact Or.inr ((FINSEQ_1.th44 hp).mpr ⟨hlen2, h1v, h2v⟩)
  · exact absurd (h11 _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two

/-- CONVEX1 Lm13 & Th31: A one-to-one FinSequence with range {x, y, z} (pairwise distinct)
    is one of the 6 permutations of <*x, y, z*>. -/
theorem lm13 {p x y z : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hrng : RELAT_1.rng p = ENUMSET1.enumset3 x y z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    p = FINSEQ_1.tripleSeq x y z ∨ p = FINSEQ_1.tripleSeq x z y ∨
    p = FINSEQ_1.tripleSeq y x z ∨ p = FINSEQ_1.tripleSeq y z x ∨
    p = FINSEQ_1.tripleSeq z x y ∨ p = FINSEQ_1.tripleSeq z y x := by
  have hfn : FUNCT_1.isFunction p := hp.1
  have hnat := FINSEQ_1.len_isNatural hp
  have hdom := finseq_dom_eq_Seg hp
  have hlen3 : FINSEQ_1.len p = CARD_1.num3 := by
    rcases nat_cases_le3 hnat with h0 | h1 | h2 | h3 | h4
    · have hpe : p = (∅ : TarskiSet.{u}) := (len_eq_zero_iff hp).mp h0
      rw [hpe, RELAT_1.th38.2] at hrng
      exact absurd (hrng ▸ (ENUMSET1.def1 x y z x).mpr (Or.inl rfl)) (not_mem_empty x)
    · obtain ⟨a, had, hax⟩ := (FUNCT_1.def3 hfn.2).mp (hrng.symm ▸ (ENUMSET1.def1 x y z x).mpr (Or.inl rfl))
      obtain ⟨b, hbd, hby⟩ := (FUNCT_1.def3 hfn.2).mp (hrng.symm ▸ (ENUMSET1.def1 x y z y).mpr (Or.inr (Or.inl rfl)))
      rw [hdom, h1, FINSEQ_1.th2.1, TARSKI.def1] at had hbd; rw [had, ← hbd] at hax
      exact absurd (hax.trans hby.symm) hxy
    · obtain ⟨a, had, hax⟩ := (FUNCT_1.def3 hfn.2).mp (hrng.symm ▸ (ENUMSET1.def1 x y z x).mpr (Or.inl rfl))
      obtain ⟨b, hbd, hby⟩ := (FUNCT_1.def3 hfn.2).mp (hrng.symm ▸ (ENUMSET1.def1 x y z y).mpr (Or.inr (Or.inl rfl)))
      obtain ⟨c, hcd, hcz⟩ := (FUNCT_1.def3 hfn.2).mp (hrng.symm ▸ (ENUMSET1.def1 x y z z).mpr (Or.inr (Or.inr rfl)))
      rw [hdom, h2, FINSEQ_1.th2.2, TARSKI.def2] at had hbd hcd
      rcases had with rfl | rfl <;> rcases hbd with rfl | rfl <;> rcases hcd with rfl | rfl
      · exact absurd (hax.trans hby.symm) hxy
      · exact absurd (hax.trans hby.symm) hxy
      · exact absurd (hcz.trans hax.symm) hzx
      · exact absurd (hby.trans hcz.symm) hyz
      · exact absurd (hby.trans hcz.symm) hyz
      · exact absurd (hcz.trans hax.symm) hzx
      · exact absurd (hax.trans hby.symm) hxy
      · exact absurd (hax.trans hby.symm) hxy
    · exact h3
    · have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by
        rw [hdom]; exact h4 _ ((FINSEQ_1.th1 one_isNatural).mpr ⟨XXREAL_0.le_refl (nat_ext one_isNatural), one_le_four⟩)
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by
        rw [hdom]; exact h4 _ ((FINSEQ_1.th1 two_isNatural).mpr ⟨one_le_two, two_le_four⟩)
      have h3d : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom p := by
        rw [hdom]; exact h4 _ ((FINSEQ_1.th1 three_isNatural).mpr ⟨one_le_three, three_le_four⟩)
      have h4d : ORDINAL1.succ CARD_1.num3 ∈ RELAT_1.dom p := by
        rw [hdom]; exact h4 _ ((FINSEQ_1.th1 four_isNatural).mpr ⟨one_le_four, XXREAL_0.le_refl (nat_ext four_isNatural)⟩)
      have h14 : (FUNCT_3.one : TarskiSet.{u}) ≠ ORDINAL1.succ CARD_1.num3 := fun h => by
        have h12 : (FUNCT_3.one : TarskiSet.{u}) ∈ (CARD_1.num2 : TarskiSet.{u}) := by
          rw [← num1_eq_one]; exact ORDINAL1.th6 CARD_1.num1
        have h13 : (FUNCT_3.one : TarskiSet.{u}) ∈ (CARD_1.num3 : TarskiSet.{u}) :=
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl h12)
        have h14m : (FUNCT_3.one : TarskiSet.{u}) ∈ ORDINAL1.succ CARD_1.num3 :=
          (XBOOLE_0.def3 _ _ _).mpr (Or.inl h13)
        rw [← h] at h14m; exact ORDINAL1.not_mem_self _ h14m
      have h24 : (CARD_1.num2 : TarskiSet.{u}) ≠ ORDINAL1.succ CARD_1.num3 := fun h => by
        have h23 : (CARD_1.num2 : TarskiSet.{u}) ∈ (CARD_1.num3 : TarskiSet.{u}) := ORDINAL1.th6 CARD_1.num2
        have h24m : (CARD_1.num2 : TarskiSet.{u}) ∈ ORDINAL1.succ CARD_1.num3 := (XBOOLE_0.def3 _ _ _).mpr (Or.inl h23)
        rw [← h] at h24m; exact ORDINAL1.not_mem_self _ h24m
      have h34 : (CARD_1.num3 : TarskiSet.{u}) ≠ ORDINAL1.succ CARD_1.num3 := fun h => by
        have h34m : (CARD_1.num3 : TarskiSet.{u}) ∈ ORDINAL1.succ CARD_1.num3 := ORDINAL1.th6 CARD_1.num3
        rw [← h] at h34m; exact ORDINAL1.not_mem_self _ h34m
      have hv1 := (ENUMSET1.def1 x y z _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
      have hv2 := (ENUMSET1.def1 x y z _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
      have hv3 := (ENUMSET1.def1 x y z _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h3d, rfl⟩)
      have hv4 := (ENUMSET1.def1 x y z _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h4d, rfl⟩)
      have inj := h11
      rcases hv1 with h1v | h1v | h1v <;> rcases hv2 with h2v | h2v | h2v
      · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · rcases hv3 with h3v | h3v | h3v
        · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
        · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
        · rcases hv4 with h4v | h4v | h4v
          · exact absurd (inj _ _ h1d h4d (h1v.trans h4v.symm)) h14
          · exact absurd (inj _ _ h2d h4d (h2v.trans h4v.symm)) h24
          · exact absurd (inj _ _ h3d h4d (h3v.trans h4v.symm)) h34
      · rcases hv3 with h3v | h3v | h3v
        · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
        · rcases hv4 with h4v | h4v | h4v
          · exact absurd (inj _ _ h1d h4d (h1v.trans h4v.symm)) h14
          · exact absurd (inj _ _ h3d h4d (h3v.trans h4v.symm)) h34
          · exact absurd (inj _ _ h2d h4d (h2v.trans h4v.symm)) h24
        · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
      · rcases hv3 with h3v | h3v | h3v
        · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
        · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
        · rcases hv4 with h4v | h4v | h4v
          · exact absurd (inj _ _ h2d h4d (h2v.trans h4v.symm)) h24
          · exact absurd (inj _ _ h1d h4d (h1v.trans h4v.symm)) h14
          · exact absurd (inj _ _ h3d h4d (h3v.trans h4v.symm)) h34
      · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
      · rcases hv3 with h3v | h3v | h3v
        · rcases hv4 with h4v | h4v | h4v
          · exact absurd (inj _ _ h3d h4d (h3v.trans h4v.symm)) h34
          · exact absurd (inj _ _ h1d h4d (h1v.trans h4v.symm)) h14
          · exact absurd (inj _ _ h2d h4d (h2v.trans h4v.symm)) h24
        · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
        · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
      · rcases hv3 with h3v | h3v | h3v
        · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
        · rcases hv4 with h4v | h4v | h4v
          · exact absurd (inj _ _ h2d h4d (h2v.trans h4v.symm)) h24
          · exact absurd (inj _ _ h3d h4d (h3v.trans h4v.symm)) h34
          · exact absurd (inj _ _ h1d h4d (h1v.trans h4v.symm)) h14
        · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
      · rcases hv3 with h3v | h3v | h3v
        · rcases hv4 with h4v | h4v | h4v
          · exact absurd (inj _ _ h3d h4d (h3v.trans h4v.symm)) h34
          · exact absurd (inj _ _ h2d h4d (h2v.trans h4v.symm)) h24
          · exact absurd (inj _ _ h1d h4d (h1v.trans h4v.symm)) h14
        · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
        · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
      · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, hlen3]; exact one_mem_Seg3
  have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, hlen3]; exact two_mem_Seg3
  have h3d : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom p := by rw [hdom, hlen3]; exact three_mem_Seg3
  have hv1 := (ENUMSET1.def1 x y z _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h1d, rfl⟩)
  have hv2 := (ENUMSET1.def1 x y z _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h2d, rfl⟩)
  have hv3 := (ENUMSET1.def1 x y z _).mp (hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨_, h3d, rfl⟩)
  have inj := h11
  rcases hv1 with h1v | h1v | h1v <;> rcases hv2 with h2v | h2v | h2v <;> rcases hv3 with h3v | h3v | h3v
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
  · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
  · exact Or.inl ((FINSEQ_1.th45 hp).mpr ⟨hlen3, h1v, h2v, h3v⟩)
  · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
  · exact Or.inr (Or.inl ((FINSEQ_1.th45 hp).mpr ⟨hlen3, h1v, h2v, h3v⟩))
  · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
  · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
  · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
  · exact Or.inr (Or.inr (Or.inl ((FINSEQ_1.th45 hp).mpr ⟨hlen3, h1v, h2v, h3v⟩)))
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((FINSEQ_1.th45 hp).mpr ⟨hlen3, h1v, h2v, h3v⟩))))
  · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
  · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
  · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((FINSEQ_1.th45 hp).mpr ⟨hlen3, h1v, h2v, h3v⟩)))))
  · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((FINSEQ_1.th45 hp).mpr ⟨hlen3, h1v, h2v, h3v⟩)))))
  · exact absurd (inj _ _ h2d h3d (h2v.trans h3v.symm)) two_ne_three
  · exact absurd (inj _ _ h1d h3d (h1v.trans h3v.symm)) one_ne_three
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two
  · exact absurd (inj _ _ h1d h2d (h1v.trans h2v.symm)) one_ne_two

/-- CONVEX1:def 3: A linear combination `L` of `V` is convex. -/
def isConvexLC (V : RLVECT_1.RLSStruct.{u}) (L : TarskiSet.{u}) : Prop :=
  ∃ F, FINSEQ_1.isFinSequenceOf V.carrier F ∧ FUNCT_1.isOneToOne F ∧
    RELAT_1.rng F = RLVECT_2.Carrier V.toOneSorted L ∧
    ∃ f, FINSEQ_1.isFinSequenceOf NUMBERS.REAL f ∧
      FINSEQ_1.len f = FINSEQ_1.len F ∧ RVSUM_1.Sum f = FUNCT_3.one ∧
      ∀ n, ORDINAL1.isNatural n → n ∈ RELAT_1.dom f →
        FUNCT_1.apply f n = FUNCT_1.apply L (FUNCT_1.apply F n) ∧
        XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply f n)

/-- CONVEX1:21: If L is a convex linear combination, then Carrier(L) ≠ ∅. -/
theorem th21 {V : RLVECT_1.RLSStruct.{u}} {L : TarskiSet.{u}}
    (hL : isConvexLC V L) :
    RLVECT_2.Carrier V.toOneSorted L ≠ (∅ : TarskiSet.{u}) := by
  intro hCe
  obtain ⟨F, hF, _, hFrng, f, hf, hlen, hSum, _⟩ := hL
  have hFe : F = (∅ : TarskiSet.{u}) := RELAT_1.th41 hF.1.1.1 (Or.inr (hFrng.trans hCe))
  have hFlen : FINSEQ_1.len F = (∅ : TarskiSet.{u}) := (len_eq_zero_iff hF.1).mpr hFe
  have hfe : f = (∅ : TarskiSet.{u}) := (len_eq_zero_iff hf.1).mp (hlen.trans hFlen)
  rw [hfe, RVSUM_1.th72] at hSum
  exact one_ne_zero hSum.symm

/-- CONVEX1:22: If L is a convex linear combination and L.v ≤ 0, then v ∉ Carrier(L). -/
theorem th22 {V : RLVECT_1.RLSStruct.{u}} {L v : TarskiSet.{u}}
    (hL : isConvexLC V L) (hv0 : XXREAL_0.le (FUNCT_1.apply L v) (∅ : TarskiSet.{u})) :
    ¬(v ∈ RLVECT_2.Carrier V.toOneSorted L) := by
  intro hvC
  obtain ⟨F, hF, _, hFrng, f, hf, hlen, _, hfn⟩ := hL
  obtain ⟨n, hnd, hFn⟩ := (FUNCT_1.def3 hF.1.1.2).mp (hFrng.symm ▸ hvC)
  have hndf : n ∈ RELAT_1.dom f := by
    rw [finseq_dom_eq_Seg hf.1, hlen, ← finseq_dom_eq_Seg hF.1]; exact hnd
  have hnnat : ORDINAL1.isNatural n :=
    (ORDINAL1.def12 n).mpr (((FINSEQ_1.def1 _ n).mp (finseq_dom_eq_Seg hf.1 ▸ hndf)).1)
  have ⟨hfeq, hfge⟩ := hfn n hnnat hndf
  rw [← hFn] at hfeq
  have hfR : XREAL_0.isReal (FUNCT_1.apply f n) :=
    (XREAL_0.def1 _).mpr (hf.2 _ ((FUNCT_1.def3 hf.1.1.2).mpr ⟨n, hndf, rfl⟩))
  have hLv0 : FUNCT_1.apply L v = (∅ : TarskiSet.{u}) :=
    XXREAL_0.th1 (XXREAL_0.real_isExtReal (hfeq ▸ hfR)) (XXREAL_0.real_isExtReal zero_isReal) hv0 (hfeq ▸ hfge)
  have hLvNe : FUNCT_1.apply L v ≠ (∅ : TarskiSet.{u}) := ((AXIOMS.sep_iff _ _ v).mp hvC).2
  exact hLvNe hLv0

/-- CONVEX1:23: If L is a convex linear combination, then L ≠ ZeroLC(V). -/
theorem th23 {V : RLVECT_1.RLSStruct.{u}} {L : TarskiSet.{u}}
    (hL : isConvexLC V L) :
    L ≠ RLVECT_2.ZeroLC V.toOneSorted := by
  intro hEq
  exact th21 hL (hEq ▸ RLVECT_2.Carrier_ZeroLC V.toOneSorted)

private theorem lc_apply_isReal {V : RLVECT_1.RLSStruct.{u}}
    {L v : TarskiSet.{u}} (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hv : v ∈ V.carrier) : XREAL_0.isReal (FUNCT_1.apply L v) := by
  have hRne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ (NUMBERS.REAL : TarskiSet.{u}) := (XREAL_0.def1 (∅ : TarskiSet.{u})).mp zero_isReal
    rw [h] at h0; exact not_mem_empty _ h0
  exact (XREAL_0.def1 _).mpr (FUNCT_2.th5 hL.1 hRne hv)

/-- CONVEX1 Lm11: If L is convex and Carrier(L) = {v}, then L.v = 1 and Sum(L) = L.v * v. -/
theorem lm11 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v L : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hLc : isConvexLC V L) (hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v) :
    FUNCT_1.apply L v = FUNCT_3.one ∧ RLVECT_2.SumLC V L = RLVECT_1.smul V (FUNCT_1.apply L v) v := by
  obtain ⟨F, hF, hF11, hFrng, f, hf, hlen, hSum, hfn⟩ := hLc
  have hFeq : F = FINSEQ_1.singletonSeq v := singleton_finseq_of_oneToOne hF.1 hF11 (hFrng.trans hC)
  have hF1 : FINSEQ_1.len F = FUNCT_3.one ∧ FUNCT_1.apply F FUNCT_3.one = v :=
    (FINSEQ_1.th40 hF.1).mp hFeq
  have hflen : FINSEQ_1.len f = FUNCT_3.one := hlen.trans hF1.1
  have h1df : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by
    rw [finseq_dom_eq_Seg hf.1, hflen]; exact one_mem_Seg1
  have hf1 : FUNCT_1.apply f FUNCT_3.one = FUNCT_1.apply L v := by
    have h := (hfn FUNCT_3.one one_isNatural h1df).1
    rwa [hF1.2] at h
  have hfeq : f = FINSEQ_1.singletonSeq (FUNCT_1.apply L v) :=
    (FINSEQ_1.th40 hf.1).mpr ⟨hflen, hf1⟩
  have hLv1 : FUNCT_1.apply L v = FUNCT_3.one := by
    rw [hfeq, RVSUM_1.th73 (lc_apply_isReal hL hv)] at hSum
    exact hSum
  exact ⟨hLv1, RLVECT_2.th35 hV hv hL hC⟩

/-- CONVEX1 Lm12: If L is convex and Carrier(L) = {v1, v2} with v1 ≠ v2, then
    L.v1 + L.v2 = 1, L.v1 ≥ 0, L.v2 ≥ 0, and Sum(L) = L.v1 * v1 + L.v2 * v2. -/
theorem lm12 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 L : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (h12 : v1 ≠ v2)
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hLc : isConvexLC V L) (hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.upair v1 v2) :
    XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2) = FUNCT_3.one ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) ∧
    RLVECT_2.SumLC V L = ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V (FUNCT_1.apply L v1) v1) (RLVECT_1.smul V (FUNCT_1.apply L v2) v2) := by
  obtain ⟨F, hF, hF11, hFrng, f, hf, hlen, hSum, hfn⟩ := hLc
  have hL1R := lc_apply_isReal hL hv1
  have hL2R := lc_apply_isReal hL hv2
  have hFcases := pair_finseq_of_oneToOne hF.1 hF11 (hFrng.trans hC) h12
  have hSumEq : XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2) = FUNCT_3.one ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) := by
    rcases hFcases with hFeq | hFeq
    · obtain ⟨hFlen, hF1, hF2⟩ := (FINSEQ_1.th44 hF.1).mp hFeq
      have hflen : FINSEQ_1.len f = CARD_1.num2 := hlen.trans hFlen
      have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by rw [finseq_dom_eq_Seg hf.1, hflen]; exact one_mem_Seg2
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f := by rw [finseq_dom_eq_Seg hf.1, hflen]; exact two_mem_Seg2
      obtain ⟨hf1, hge1⟩ := hfn FUNCT_3.one one_isNatural h1d
      obtain ⟨hf2, hge2⟩ := hfn CARD_1.num2 two_isNatural h2d
      rw [hF1] at hf1; rw [hF2] at hf2
      have hfeq : f = FINSEQ_1.pairSeq (FUNCT_1.apply L v1) (FUNCT_1.apply L v2) :=
        (FINSEQ_1.th44 hf.1).mpr ⟨hflen, hf1, hf2⟩
      rw [hfeq, RVSUM_1.th77 hL1R hL2R] at hSum
      exact ⟨hSum, hf1 ▸ hge1, hf2 ▸ hge2⟩
    · obtain ⟨hFlen, hF1, hF2⟩ := (FINSEQ_1.th44 hF.1).mp hFeq
      have hflen : FINSEQ_1.len f = CARD_1.num2 := hlen.trans hFlen
      have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by rw [finseq_dom_eq_Seg hf.1, hflen]; exact one_mem_Seg2
      have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f := by rw [finseq_dom_eq_Seg hf.1, hflen]; exact two_mem_Seg2
      obtain ⟨hf1, hge1⟩ := hfn FUNCT_3.one one_isNatural h1d
      obtain ⟨hf2, hge2⟩ := hfn CARD_1.num2 two_isNatural h2d
      rw [hF1] at hf1; rw [hF2] at hf2
      have hfeq : f = FINSEQ_1.pairSeq (FUNCT_1.apply L v2) (FUNCT_1.apply L v1) :=
        (FINSEQ_1.th44 hf.1).mpr ⟨hflen, hf1, hf2⟩
      rw [hfeq, RVSUM_1.th77 hL2R hL1R, XCMPLX_0.add_comm (rC hL2R) (rC hL1R)] at hSum
      exact ⟨hSum, hf2 ▸ hge2, hf1 ▸ hge1⟩
  exact ⟨hSumEq.1, hSumEq.2.1, hSumEq.2.2, RLVECT_2.th36 hV hv1 hv2 h12 hL hC⟩

/-- CONVEX1 Lm14: For v1, v2, v3 pairwise distinct and L a linear combination of {v1, v2, v3},
    Sum(L) = L.v1 * v1 + L.v2 * v2 + L.v3 * v3. -/
theorem lm14 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 v3 L : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier)
    (h12 : v1 ≠ v2) (h23 : v2 ≠ v3) (h31 : v3 ≠ v1)
    (hL : RLVECT_2.isLinearCombinationOf V.toZeroStr (ENUMSET1.enumset3 v1 v2 v3) L) :
    RLVECT_2.SumLC V L = ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma
        (RLVECT_1.smul V (FUNCT_1.apply L v1) v1)
        (RLVECT_1.smul V (FUNCT_1.apply L v2) v2))
      (RLVECT_1.smul V (FUNCT_1.apply L v3) v3) := by
  have hne := hV.1
  have hab := hV.2.1
  have hrz := hV.2.2.2.1
  have h1R := lc_apply_isReal hL.1 hv1
  have h2R := lc_apply_isReal hL.1 hv2
  have h3R := lc_apply_isReal hL.1 hv3
  have hs1 := smul_mem hne h1R hv1
  have hs2 := smul_mem hne h2R hv2
  have hs3 := smul_mem hne h3R hv3
  have hzero_smul : ∀ v, v ∈ V.carrier → ¬(v ∈ RLVECT_2.Carrier V.toOneSorted L) →
      RLVECT_1.smul V (FUNCT_1.apply L v) v = V.ZeroF := fun v hv hnot => by
    have hz : FUNCT_1.apply L v = (∅ : TarskiSet.{u}) :=
      Classical.byContradiction fun hne0 => hnot ((AXIOMS.sep_iff _ _ v).mpr ⟨hv, hne0⟩)
    rw [hz]; exact RLVECT_1.th10 hV zero_isReal (mem_elem hv) (Or.inl rfl)
  by_cases h3 : v3 ∈ RLVECT_2.Carrier V.toOneSorted L
  · by_cases h1 : v1 ∈ RLVECT_2.Carrier V.toOneSorted L
    · by_cases h2 : v2 ∈ RLVECT_2.Carrier V.toOneSorted L
      · have hC : RLVECT_2.Carrier V.toOneSorted L = ENUMSET1.enumset3 v1 v2 v3 := by
          apply TARSKI.extensionality; intro x
          exact ⟨fun hx => hL.2 x hx,
            fun hx => ((ENUMSET1.def1 v1 v2 v3 x).mp hx).elim (· ▸ h1) (fun h => h.elim (· ▸ h2) (· ▸ h3))⟩
        let F := FINSEQ_1.tripleSeq v1 v2 v3
        have hFfs : FINSEQ_1.isFinSequence F := FINSEQ_1.tripleSeq_isFinSequence v1 v2 v3
        obtain ⟨hFlen, hF1, hF2, hF3⟩ := (FINSEQ_1.th45 hFfs).mp rfl
        have hFdom : RELAT_1.dom F = FINSEQ_1.Seg CARD_1.num3 := by rw [finseq_dom_eq_Seg hFfs, hFlen]
        have hFrng : RELAT_1.rng F = ENUMSET1.enumset3 v1 v2 v3 := by
          apply TARSKI.extensionality; intro x
          rw [FUNCT_1.def3 hFfs.1.2, ENUMSET1.def1]
          constructor
          · rintro ⟨k, hk, rfl⟩
            rw [hFdom] at hk
            have ⟨hko, h1k, hk3⟩ := (FINSEQ_1.def1 CARD_1.num3 k).mp hk
            have hkn := (ORDINAL1.def12 k).mpr hko
            rw [num3_eq_add] at hk3
            rcases NAT_1.th8 hkn two_isNatural hk3 with hk2 | hk3eq
            · rw [num2_eq_add] at hk2
              rcases NAT_1.th8 hkn one_isNatural hk2 with hk1 | hk2eq
              · have hk1e : k = FUNCT_3.one := XXREAL_0.th1 (nat_ext hkn) (nat_ext one_isNatural) hk1 h1k
                exact Or.inl (hk1e ▸ hF1)
              · have hk2e : k = CARD_1.num2 := hk2eq.trans num2_eq_add.symm
                exact Or.inr (Or.inl (hk2e ▸ hF2))
            · have hk3e : k = CARD_1.num3 := hk3eq.trans num3_eq_add.symm
              exact Or.inr (Or.inr (hk3e ▸ hF3))
          · rintro (rfl | rfl | rfl)
            · exact ⟨FUNCT_3.one, hFdom ▸ one_mem_Seg3, hF1.symm⟩
            · exact ⟨CARD_1.num2, hFdom ▸ two_mem_Seg3, hF2.symm⟩
            · exact ⟨CARD_1.num3, hFdom ▸ three_mem_Seg3, hF3.symm⟩
        have hFof : FINSEQ_1.isFinSequenceOf V.carrier F := by
          refine ⟨hFfs, fun x hx => ?_⟩
          rw [hFrng] at hx
          rcases (ENUMSET1.def1 v1 v2 v3 x).mp hx with rfl | rfl | rfl
          · exact hv1
          · exact hv2
          · exact hv3
        have hF11 : FUNCT_1.isOneToOne F := by
          intro a b ha hb heq
          rw [hFdom] at ha hb
          have hmem3 : ∀ k, k ∈ FINSEQ_1.Seg CARD_1.num3 → k = FUNCT_3.one ∨ k = CARD_1.num2 ∨ k = CARD_1.num3 := by
            intro k hk
            have ⟨hko, h1k, hk3⟩ := (FINSEQ_1.def1 CARD_1.num3 k).mp hk
            have hkn := (ORDINAL1.def12 k).mpr hko
            rw [num3_eq_add] at hk3
            rcases NAT_1.th8 hkn two_isNatural hk3 with hk2 | hk3eq
            · rw [num2_eq_add] at hk2
              rcases NAT_1.th8 hkn one_isNatural hk2 with hk1 | hk2eq
              · exact Or.inl (XXREAL_0.th1 (nat_ext hkn) (nat_ext one_isNatural) hk1 h1k)
              · exact Or.inr (Or.inl (hk2eq.trans num2_eq_add.symm))
            · exact Or.inr (Or.inr (hk3eq.trans num3_eq_add.symm))
          rcases hmem3 a ha with rfl | rfl | rfl <;> rcases hmem3 b hb with rfl | rfl | rfl
          · rfl
          · rw [hF1, hF2] at heq; exact absurd heq h12
          · rw [hF1, hF3] at heq; exact absurd heq.symm h31
          · rw [hF2, hF1] at heq; exact absurd heq.symm h12
          · rfl
          · rw [hF2, hF3] at heq; exact absurd heq h23
          · rw [hF3, hF1] at heq; exact absurd heq h31
          · rw [hF3, hF2] at heq; exact absurd heq.symm h23
          · rfl
        have hSumEq := (RLVECT_2.SumLC_def8 hV hL.1).2 F hFof hF11 (hFrng.trans hC.symm)
        have ⟨hlcFs, hlcLen⟩ := RLVECT_2.lcApply_isFinSequenceOf hne hL.1.1 hFof
        have hlcSpec := RLVECT_2.lcApply_spec V L F
        have hlcTrip : RLVECT_2.lcApply V L F = FINSEQ_1.tripleSeq
            (RLVECT_1.smul V (FUNCT_1.apply L v1) v1)
            (RLVECT_1.smul V (FUNCT_1.apply L v2) v2)
            (RLVECT_1.smul V (FUNCT_1.apply L v3) v3) := by
          refine (FINSEQ_1.th45 hlcFs.1).mpr ⟨hlcLen.trans hFlen, ?_, ?_, ?_⟩
          · rw [hlcSpec.2.2 FUNCT_3.one (hFdom ▸ one_mem_Seg3), hF1]
          · rw [hlcSpec.2.2 CARD_1.num2 (hFdom ▸ two_mem_Seg3), hF2]
          · rw [hlcSpec.2.2 CARD_1.num3 (hFdom ▸ three_mem_Seg3), hF3]
        rw [hSumEq, hlcTrip, RLVECT_1.th46 hne hV.2.2.1 hrz hV.2.2.2.2.1 (mem_elem hs1) (mem_elem hs2) (mem_elem hs3)]
      · have hsub13 : RLVECT_2.Carrier V.toOneSorted L ⊆ TARSKI.upair v1 v3 := fun x hx => by
          rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with hx1 | hx2 | hx3
          · exact (TARSKI.def2 v1 v3 x).mpr (Or.inl hx1)
          · exact absurd (hx2 ▸ hx) h2
          · exact (TARSKI.def2 v1 v3 x).mpr (Or.inr hx3)
        rw [RLVECT_2.th33 hV hv1 hv3 h31.symm ⟨hL.1, hsub13⟩, hzero_smul v2 hv2 h2, add_zero_vec hrz hs1]
    · have hsub23 : RLVECT_2.Carrier V.toOneSorted L ⊆ TARSKI.upair v2 v3 := fun x hx => by
        rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with hx1 | hx2 | hx3
        · exact absurd (hx1 ▸ hx) h1
        · exact (TARSKI.def2 v2 v3 x).mpr (Or.inl hx2)
        · exact (TARSKI.def2 v2 v3 x).mpr (Or.inr hx3)
      rw [RLVECT_2.th33 hV hv2 hv3 h23 ⟨hL.1, hsub23⟩, hzero_smul v1 hv1 h1, zero_add_vec hne hab hrz hs2]
  · have hsub12 : RLVECT_2.Carrier V.toOneSorted L ⊆ TARSKI.upair v1 v2 := fun x hx => by
      rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with hx1 | hx2 | hx3
      · exact (TARSKI.def2 v1 v2 x).mpr (Or.inl hx1)
      · exact (TARSKI.def2 v1 v2 x).mpr (Or.inr hx2)
      · exact absurd (hx3 ▸ hx) h3
    rw [RLVECT_2.th33 hV hv1 hv2 h12 ⟨hL.1, hsub12⟩, hzero_smul v3 hv3 h3,
        add_zero_vec hrz (add_mem hne hs1 hs2)]

private theorem real_add3_perm132 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    XCMPLX_0.add (XCMPLX_0.add a c) b = XCMPLX_0.add (XCMPLX_0.add a b) c := by
  rw [← XCMPLX_1.th1 (rC ha) (rC hc) (rC hb), XCMPLX_0.add_comm (rC hc) (rC hb),
      XCMPLX_1.th1 (rC ha) (rC hb) (rC hc)]

private theorem real_add3_perm213 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (_hc : XREAL_0.isReal c) :
    XCMPLX_0.add (XCMPLX_0.add b a) c = XCMPLX_0.add (XCMPLX_0.add a b) c := by
  rw [XCMPLX_0.add_comm (rC hb) (rC ha)]

private theorem real_add3_perm231 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    XCMPLX_0.add (XCMPLX_0.add b c) a = XCMPLX_0.add (XCMPLX_0.add a b) c := by
  rw [XCMPLX_0.add_comm (rC (XREAL_0.add_isReal hb hc)) (rC ha), XCMPLX_1.th1 (rC ha) (rC hb) (rC hc)]

private theorem real_add3_perm312 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    XCMPLX_0.add (XCMPLX_0.add c a) b = XCMPLX_0.add (XCMPLX_0.add a b) c := by
  rw [XCMPLX_0.add_comm (rC hc) (rC ha), real_add3_perm132 ha hb hc]

private theorem real_add3_perm321 {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c) :
    XCMPLX_0.add (XCMPLX_0.add c b) a = XCMPLX_0.add (XCMPLX_0.add a b) c := by
  rw [XCMPLX_0.add_comm (rC hc) (rC hb), real_add3_perm231 ha hb hc]

/-- CONVEX1 Lm15 & Th29: If L is convex and Carrier(L) = {v1, v2, v3} (pairwise distinct), then
    L.v1 + L.v2 + L.v3 = 1, L.v1 ≥ 0, L.v2 ≥ 0, L.v3 ≥ 0, and Sum(L) = L.v1*v1 + L.v2*v2 + L.v3*v3. -/
theorem lm15 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 v3 L : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier)
    (h12 : v1 ≠ v2) (h23 : v2 ≠ v3) (h31 : v3 ≠ v1)
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hLc : isConvexLC V L) (hC : RLVECT_2.Carrier V.toOneSorted L = ENUMSET1.enumset3 v1 v2 v3) :
    XCMPLX_0.add (XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2)) (FUNCT_1.apply L v3) = FUNCT_3.one ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v3) ∧
    RLVECT_2.SumLC V L = ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma
        (RLVECT_1.smul V (FUNCT_1.apply L v1) v1)
        (RLVECT_1.smul V (FUNCT_1.apply L v2) v2))
      (RLVECT_1.smul V (FUNCT_1.apply L v3) v3) := by
  obtain ⟨F, hF, hF11, hFrng, f, hf, hlen, hSum, hfn⟩ := hLc
  have h1R := lc_apply_isReal hL hv1
  have h2R := lc_apply_isReal hL hv2
  have h3R := lc_apply_isReal hL hv3
  have hSum3 : ∀ a b c, XREAL_0.isReal (FUNCT_1.apply L a) → XREAL_0.isReal (FUNCT_1.apply L b) →
      XREAL_0.isReal (FUNCT_1.apply L c) → F = FINSEQ_1.tripleSeq a b c →
      XCMPLX_0.add (XCMPLX_0.add (FUNCT_1.apply L a) (FUNCT_1.apply L b)) (FUNCT_1.apply L c) = FUNCT_3.one ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L a) ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L b) ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L c) := by
    intro a b c haR hbR hcR hFeq
    obtain ⟨hFlen, hF1, hF2, hF3⟩ := (FINSEQ_1.th45 hF.1).mp hFeq
    have hflen : FINSEQ_1.len f = CARD_1.num3 := hlen.trans hFlen
    have h1d : (FUNCT_3.one : TarskiSet.{u}) ∈ RELAT_1.dom f := by rw [finseq_dom_eq_Seg hf.1, hflen]; exact one_mem_Seg3
    have h2d : (CARD_1.num2 : TarskiSet.{u}) ∈ RELAT_1.dom f := by rw [finseq_dom_eq_Seg hf.1, hflen]; exact two_mem_Seg3
    have h3d : (CARD_1.num3 : TarskiSet.{u}) ∈ RELAT_1.dom f := by rw [finseq_dom_eq_Seg hf.1, hflen]; exact three_mem_Seg3
    obtain ⟨hf1, hge1⟩ := hfn FUNCT_3.one one_isNatural h1d
    obtain ⟨hf2, hge2⟩ := hfn CARD_1.num2 two_isNatural h2d
    obtain ⟨hf3, hge3⟩ := hfn CARD_1.num3 three_isNatural h3d
    rw [hF1] at hf1; rw [hF2] at hf2; rw [hF3] at hf3
    have hfeq : f = FINSEQ_1.tripleSeq (FUNCT_1.apply L a) (FUNCT_1.apply L b) (FUNCT_1.apply L c) :=
      (FINSEQ_1.th45 hf.1).mpr ⟨hflen, hf1, hf2, hf3⟩
    have hS := hSum; rw [hfeq, RVSUM_1.th78 haR hbR hcR] at hS
    exact ⟨hS, hf1 ▸ hge1, hf2 ▸ hge2, hf3 ▸ hge3⟩
  have hFcases := lm13 hF.1 hF11 (hFrng.trans hC) h12 h23 h31
  have hCore : XCMPLX_0.add (XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2)) (FUNCT_1.apply L v3) = FUNCT_3.one ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) ∧
      XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v3) := by
    rcases hFcases with h | h | h | h | h | h
    · exact hSum3 v1 v2 v3 h1R h2R h3R h
    · obtain ⟨hs, g1, g3, g2⟩ := hSum3 v1 v3 v2 h1R h3R h2R h
      exact ⟨(real_add3_perm132 h1R h2R h3R).symm.trans hs, g1, g2, g3⟩
    · obtain ⟨hs, g2, g1, g3⟩ := hSum3 v2 v1 v3 h2R h1R h3R h
      exact ⟨(real_add3_perm213 h1R h2R h3R).symm.trans hs, g1, g2, g3⟩
    · obtain ⟨hs, g2, g3, g1⟩ := hSum3 v2 v3 v1 h2R h3R h1R h
      exact ⟨(real_add3_perm231 h1R h2R h3R).symm.trans hs, g1, g2, g3⟩
    · obtain ⟨hs, g3, g1, g2⟩ := hSum3 v3 v1 v2 h3R h1R h2R h
      exact ⟨(real_add3_perm312 h1R h2R h3R).symm.trans hs, g1, g2, g3⟩
    · obtain ⟨hs, g3, g2, g1⟩ := hSum3 v3 v2 v1 h3R h2R h1R h
      exact ⟨(real_add3_perm321 h1R h2R h3R).symm.trans hs, g1, g2, g3⟩
  exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2,
    lm14 hV hv1 hv2 hv3 h12 h23 h31 ⟨hL, hC ▸ fun _ h => h⟩⟩

private theorem apply_zero_of_not_mem_Carrier {V : RLVECT_1.RLSStruct.{u}}
    {L v : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hnot : ¬(v ∈ RLVECT_2.Carrier V.toOneSorted L)) :
    FUNCT_1.apply L v = (∅ : TarskiSet.{u}) :=
  Classical.byContradiction fun hne => hnot ((AXIOMS.sep_iff _ _ v).mpr ⟨hv, hne⟩)

/-- CONVEX1:24: For a convex Linear_Combination L of {v}, L.v = 1 and Sum(L) = L.v * v. -/
theorem th24 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v L : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hL : RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.singleton v) L)
    (hLc : isConvexLC V L) :
    FUNCT_1.apply L v = FUNCT_3.one ∧ RLVECT_2.SumLC V L = RLVECT_1.smul V (FUNCT_1.apply L v) v := by
  have hCne := th21 hLc
  have hCeq : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v := by
    apply TARSKI.extensionality; intro x
    constructor
    · exact fun hx => hL.2 x hx
    · intro hx; rw [mem_singleton_iff.mp hx]
      obtain ⟨y, hy⟩ := nonempty_exists hCne
      rwa [mem_singleton_iff.mp (hL.2 y hy)] at hy
  exact lm11 hV hv hL.1 hLc hCeq

/-- CONVEX1:25: For a convex Linear_Combination L of {v1, v2} (v1 ≠ v2),
    L.v1 + L.v2 = 1, L.v1 ≥ 0, L.v2 ≥ 0, and Sum(L) = L.v1 * v1 + L.v2 * v2. -/
theorem th25 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 L : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (h12 : v1 ≠ v2)
    (hL : RLVECT_2.isLinearCombinationOf V.toZeroStr (TARSKI.upair v1 v2) L)
    (hLc : isConvexLC V L) :
    XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2) = FUNCT_3.one ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) ∧
    RLVECT_2.SumLC V L = ALGSTR_0.add V.toAddMagma
      (RLVECT_1.smul V (FUNCT_1.apply L v1) v1) (RLVECT_1.smul V (FUNCT_1.apply L v2) v2) := by
  by_cases h1 : v1 ∈ RLVECT_2.Carrier V.toOneSorted L <;>
  by_cases h2 : v2 ∈ RLVECT_2.Carrier V.toOneSorted L
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.upair v1 v2 := by
      apply TARSKI.extensionality; intro x
      exact ⟨fun hx => hL.2 x hx, fun hx => ((TARSKI.def2 v1 v2 x).mp hx).elim (· ▸ h1) (· ▸ h2)⟩
    exact lm12 hV hv1 hv2 h12 hL.1 hLc hC
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v1 := by
      apply TARSKI.extensionality; intro x
      constructor
      · intro hx; rcases (TARSKI.def2 v1 v2 x).mp (hL.2 x hx) with rfl | rfl
        · exact mem_singleton_iff.mpr rfl
        · exact absurd hx h2
      · intro hx; rw [mem_singleton_iff.mp hx]; exact h1
    have ⟨hLv1, _⟩ := lm11 hV hv1 hL.1 hLc hC
    have hLv2 : FUNCT_1.apply L v2 = (∅ : TarskiSet.{u}) := apply_zero_of_not_mem_Carrier hv2 h2
    refine ⟨?_, ?_, ?_, RLVECT_2.th33 hV hv1 hv2 h12 hL⟩
    · rw [hLv1, hLv2, add_zero_r one_isReal]
    · rw [hLv1]; exact NAT_1.th2 one_isNatural
    · rw [hLv2]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v2 := by
      apply TARSKI.extensionality; intro x
      constructor
      · intro hx; rcases (TARSKI.def2 v1 v2 x).mp (hL.2 x hx) with rfl | rfl
        · exact absurd hx h1
        · exact mem_singleton_iff.mpr rfl
      · intro hx; rw [mem_singleton_iff.mp hx]; exact h2
    have ⟨hLv2, _⟩ := lm11 hV hv2 hL.1 hLc hC
    have hLv1 : FUNCT_1.apply L v1 = (∅ : TarskiSet.{u}) := apply_zero_of_not_mem_Carrier hv1 h1
    refine ⟨?_, ?_, ?_, RLVECT_2.th33 hV hv1 hv2 h12 hL⟩
    · rw [hLv1, hLv2, zero_add_r one_isReal]
    · rw [hLv1]; exact XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
    · rw [hLv2]; exact NAT_1.th2 one_isNatural
  · exfalso; obtain ⟨x, hx⟩ := nonempty_exists (th21 hLc)
    rcases (TARSKI.def2 v1 v2 x).mp (hL.2 x hx) with rfl | rfl
    · exact h1 hx
    · exact h2 hx

/-- CONVEX1:26: For a convex Linear_Combination L of {v1, v2, v3} (pairwise distinct),
    L.v1 + L.v2 + L.v3 = 1, L.v1 ≥ 0, L.v2 ≥ 0, L.v3 ≥ 0, and Sum(L) = L.v1*v1 + L.v2*v2 + L.v3*v3. -/
theorem th26 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 v3 L : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier)
    (h12 : v1 ≠ v2) (h23 : v2 ≠ v3) (h31 : v3 ≠ v1)
    (hL : RLVECT_2.isLinearCombinationOf V.toZeroStr (ENUMSET1.enumset3 v1 v2 v3) L)
    (hLc : isConvexLC V L) :
    XCMPLX_0.add (XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2)) (FUNCT_1.apply L v3) = FUNCT_3.one ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v3) ∧
    RLVECT_2.SumLC V L = ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma
        (RLVECT_1.smul V (FUNCT_1.apply L v1) v1)
        (RLVECT_1.smul V (FUNCT_1.apply L v2) v2))
      (RLVECT_1.smul V (FUNCT_1.apply L v3) v3) := by
  have h0le0 := XXREAL_0.le_refl (XREAL_0.real_isExtReal zero_isReal)
  have h0le1 : XXREAL_0.le (∅ : TarskiSet.{u}) FUNCT_3.one :=
    NAT_1.th2 one_isNatural
  have hSum := lm14 hV hv1 hv2 hv3 h12 h23 h31 hL
  by_cases h1 : v1 ∈ RLVECT_2.Carrier V.toOneSorted L <;>
  by_cases h2 : v2 ∈ RLVECT_2.Carrier V.toOneSorted L <;>
  by_cases h3 : v3 ∈ RLVECT_2.Carrier V.toOneSorted L
  · have hC : RLVECT_2.Carrier V.toOneSorted L = ENUMSET1.enumset3 v1 v2 v3 := by
      apply TARSKI.extensionality; intro x
      exact ⟨fun hx => hL.2 x hx, fun hx => ((ENUMSET1.def1 v1 v2 v3 x).mp hx).elim (· ▸ h1) (fun h => h.elim (· ▸ h2) (· ▸ h3))⟩
    exact lm15 hV hv1 hv2 hv3 h12 h23 h31 hL.1 hLc hC
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.upair v1 v2 := by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with hx1 | hx2 | hx3
        · exact (TARSKI.def2 v1 v2 x).mpr (Or.inl hx1)
        · exact (TARSKI.def2 v1 v2 x).mpr (Or.inr hx2)
        · exact absurd (hx3 ▸ hx) h3
      · intro hx; exact ((TARSKI.def2 v1 v2 x).mp hx).elim (· ▸ h1) (· ▸ h2)
    have ⟨hs, g1, g2, _⟩ := lm12 hV hv1 hv2 h12 hL.1 hLc hC
    have hLv3 := apply_zero_of_not_mem_Carrier hv3 h3
    exact ⟨by rw [hs, hLv3, add_zero_r one_isReal], g1, g2, hLv3 ▸ h0le0, hSum⟩
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.upair v1 v3 := by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with hx1 | hx2 | hx3
        · exact (TARSKI.def2 v1 v3 x).mpr (Or.inl hx1)
        · exact absurd (hx2 ▸ hx) h2
        · exact (TARSKI.def2 v1 v3 x).mpr (Or.inr hx3)
      · intro hx; exact ((TARSKI.def2 v1 v3 x).mp hx).elim (· ▸ h1) (· ▸ h3)
    have ⟨hs, g1, g3, _⟩ := lm12 hV hv1 hv3 h31.symm hL.1 hLc hC
    have hLv2 := apply_zero_of_not_mem_Carrier hv2 h2
    exact ⟨by rw [hLv2, add_zero_r (lc_apply_isReal hL.1 hv1), hs], g1, hLv2 ▸ h0le0, g3, hSum⟩
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v1 := by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with rfl | rfl | rfl
        · exact mem_singleton_iff.mpr rfl
        · exact absurd hx h2
        · exact absurd hx h3
      · intro hx; rw [mem_singleton_iff.mp hx]; exact h1
    have ⟨hLv1, _⟩ := lm11 hV hv1 hL.1 hLc hC
    have hLv2 := apply_zero_of_not_mem_Carrier hv2 h2
    have hLv3 := apply_zero_of_not_mem_Carrier hv3 h3
    exact ⟨by rw [hLv1, hLv2, hLv3, add_zero_r one_isReal, add_zero_r one_isReal], hLv1 ▸ h0le1, hLv2 ▸ h0le0, hLv3 ▸ h0le0, hSum⟩
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.upair v2 v3 := by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with hx1 | hx2 | hx3
        · exact absurd (hx1 ▸ hx) h1
        · exact (TARSKI.def2 v2 v3 x).mpr (Or.inl hx2)
        · exact (TARSKI.def2 v2 v3 x).mpr (Or.inr hx3)
      · intro hx; exact ((TARSKI.def2 v2 v3 x).mp hx).elim (· ▸ h2) (· ▸ h3)
    have ⟨hs, g2, g3, _⟩ := lm12 hV hv2 hv3 h23 hL.1 hLc hC
    have hLv1 := apply_zero_of_not_mem_Carrier hv1 h1
    exact ⟨by rw [hLv1, zero_add_r (lc_apply_isReal hL.1 hv2), hs], hLv1 ▸ h0le0, g2, g3, hSum⟩
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v2 := by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with rfl | rfl | rfl
        · exact absurd hx h1
        · exact mem_singleton_iff.mpr rfl
        · exact absurd hx h3
      · intro hx; rw [mem_singleton_iff.mp hx]; exact h2
    have ⟨hLv2, _⟩ := lm11 hV hv2 hL.1 hLc hC
    have hLv1 := apply_zero_of_not_mem_Carrier hv1 h1
    have hLv3 := apply_zero_of_not_mem_Carrier hv3 h3
    exact ⟨by rw [hLv1, hLv2, hLv3, zero_add_r one_isReal, add_zero_r one_isReal], hLv1 ▸ h0le0, hLv2 ▸ h0le1, hLv3 ▸ h0le0, hSum⟩
  · have hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v3 := by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with rfl | rfl | rfl
        · exact absurd hx h1
        · exact absurd hx h2
        · exact mem_singleton_iff.mpr rfl
      · intro hx; rw [mem_singleton_iff.mp hx]; exact h3
    have ⟨hLv3, _⟩ := lm11 hV hv3 hL.1 hLc hC
    have hLv1 := apply_zero_of_not_mem_Carrier hv1 h1
    have hLv2 := apply_zero_of_not_mem_Carrier hv2 h2
    exact ⟨by rw [hLv1, hLv2, hLv3, add_zero_r zero_isReal, zero_add_r one_isReal], hLv1 ▸ h0le0, hLv2 ▸ h0le0, hLv3 ▸ h0le1, hSum⟩
  · exfalso; obtain ⟨x, hx⟩ := nonempty_exists (th21 hLc)
    rcases (ENUMSET1.def1 v1 v2 v3 x).mp (hL.2 x hx) with rfl | rfl | rfl
    · exact h1 hx
    · exact h2 hx
    · exact h3 hx

/-- CONVEX1:27: If L is convex and Carrier(L) = {v}, then L.v = 1. -/
theorem th27 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v L : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hLc : isConvexLC V L) (hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.singleton v) :
    FUNCT_1.apply L v = FUNCT_3.one :=
  (lm11 hV hv hL hLc hC).1

/-- CONVEX1:28: If L is convex and Carrier(L) = {v1, v2} (v1 ≠ v2), then
    L.v1 + L.v2 = 1, L.v1 ≥ 0, L.v2 ≥ 0. -/
theorem th28 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 L : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (h12 : v1 ≠ v2)
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hLc : isConvexLC V L) (hC : RLVECT_2.Carrier V.toOneSorted L = TARSKI.upair v1 v2) :
    XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2) = FUNCT_3.one ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) :=
  let ⟨h1, h2, h3, _⟩ := lm12 hV hv1 hv2 h12 hL hLc hC
  ⟨h1, h2, h3⟩

/-- CONVEX1:29: If L is convex and Carrier(L) = {v1, v2, v3} (pairwise distinct), then
    L.v1 + L.v2 + L.v3 = 1, L.v1 ≥ 0, L.v2 ≥ 0, L.v3 ≥ 0, Sum(L) = L.v1*v1 + L.v2*v2 + L.v3*v3. -/
theorem th29 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {v1 v2 v3 L : TarskiSet.{u}}
    (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) (hv3 : v3 ∈ V.carrier)
    (h12 : v1 ≠ v2) (h23 : v2 ≠ v3) (h31 : v3 ≠ v1)
    (hL : RLVECT_2.isLinearCombination V.toZeroStr L)
    (hLc : isConvexLC V L) (hC : RLVECT_2.Carrier V.toOneSorted L = ENUMSET1.enumset3 v1 v2 v3) :
    XCMPLX_0.add (XCMPLX_0.add (FUNCT_1.apply L v1) (FUNCT_1.apply L v2)) (FUNCT_1.apply L v3) = FUNCT_3.one ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v1) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v2) ∧
    XXREAL_0.le (∅ : TarskiSet.{u}) (FUNCT_1.apply L v3) ∧
    RLVECT_2.SumLC V L = ALGSTR_0.add V.toAddMagma
      (ALGSTR_0.add V.toAddMagma
        (RLVECT_1.smul V (FUNCT_1.apply L v1) v1)
        (RLVECT_1.smul V (FUNCT_1.apply L v2) v2))
      (RLVECT_1.smul V (FUNCT_1.apply L v3) v3) :=
  lm15 hV hv1 hv2 hv3 h12 h23 h31 hL hLc hC

/-! ## Section 3: Convex Hull (Def4–Def5, Th30–Th41, and Addendum Cluster) -/

/-- CONVEX1:def 4: `Convex-Family M` is the family of all convex subsets of V containing M. -/
noncomputable def ConvexFamily (V : RLVECT_1.RLSStruct.{u}) (M : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool V.carrier) (fun N => isConvex V N ∧ M ⊆ N)

theorem ConvexFamily_mem {V : RLVECT_1.RLSStruct.{u}} {M N : TarskiSet.{u}} :
    N ∈ ConvexFamily V M ↔ N ⊆ V.carrier ∧ isConvex V N ∧ M ⊆ N := by
  unfold ConvexFamily; rw [AXIOMS.sep_iff, mem_bool_iff]

/-- CONVEX1:def 5: Convex hull `conv(M) = meet (Convex-Family M)`. -/
noncomputable def conv (V : RLVECT_1.RLSStruct.{u}) (M : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (ConvexFamily V M)

theorem conv_isConvex (V : RLVECT_1.RLSStruct.{u}) (M : TarskiSet.{u}) :
    isConvex V (conv V M) :=
  th15 fun _ hN => (ConvexFamily_mem.mp hN).2.1

/-- CONVEX1:30: If N is a convex subset of V and M ⊆ N, then conv(M) ⊆ N. -/
theorem th30 {V : RLVECT_1.RLSStruct.{u}} {M N : TarskiSet.{u}}
    (hNsub : N ⊆ V.carrier) (hNc : isConvex V N) (hMN : M ⊆ N) :
    conv V M ⊆ N :=
  SETFAM_1.th3 (ConvexFamily_mem.mpr ⟨hNsub, hNc, hMN⟩)

/-- CONVEX1:31: Restates `lm13`. -/
theorem th31 {p x y z : TarskiSet.{u}}
    (hp : FINSEQ_1.isFinSequence p) (h11 : FUNCT_1.isOneToOne p)
    (hrng : RELAT_1.rng p = ENUMSET1.enumset3 x y z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    p = FINSEQ_1.tripleSeq x y z ∨ p = FINSEQ_1.tripleSeq x z y ∨
    p = FINSEQ_1.tripleSeq y x z ∨ p = FINSEQ_1.tripleSeq y z x ∨
    p = FINSEQ_1.tripleSeq z x y ∨ p = FINSEQ_1.tripleSeq z y x :=
  lm13 hp h11 hrng hxy hyz hzx

/-- CONVEX1:32: 1 * M = M. -/
theorem th32 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hsu : RLVECT_1.isScalarUnital V) {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    setSmul V FUNCT_3.one M = M :=
  lm1 hne hsu hM

/-- CONVEX1:33: r * ∅ = ∅. -/
theorem th33 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    setSmul V r (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) :=
  lm7 hne hr

/-- CONVEX1:34: For non-empty M ⊆ V in a RealLinearSpace, 0 * M = {0.V}. -/
theorem th34 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) (hMne : M ≠ (∅ : TarskiSet.{u})) :
    setSmul V (∅ : TarskiSet.{u}) M = TARSKI.singleton V.ZeroF :=
  lm2 hV hM hMne

/-- CONVEX1:35: M + {0.V} = M. -/
theorem th35 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hrz : RLVECT_1.isRightZeroed V) {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    RUSUB_4.setAdd V M (TARSKI.singleton V.ZeroF) = M :=
  lm9 hne hrz hM

/-- CONVEX1:36: (M1 + M2) + M3 = M1 + (M2 + M3). -/
theorem th36 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hass : RLVECT_1.isAddAssociative V.toAddMagma) (M1 M2 M3 : TarskiSet.{u}) :
    RUSUB_4.setAdd V (RUSUB_4.setAdd V M1 M2) M3 = RUSUB_4.setAdd V M1 (RUSUB_4.setAdd V M2 M3) :=
  lm3 hne hass M1 M2 M3

/-- CONVEX1:37: r1 * (r2 * M) = (r1 * r2) * M. -/
theorem th37 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hsa : RLVECT_1.isScalarAssociative V) {M r1 r2 : TarskiSet.{u}}
    (hr1 : XREAL_0.isReal r1) (hr2 : XREAL_0.isReal r2) :
    setSmul V r1 (setSmul V r2 M) = setSmul V (XCMPLX_0.mul r1 r2) M :=
  lm4 hne hsa hr1 hr2

/-- CONVEX1:38: r * (M1 + M2) = r * M1 + r * M2. -/
theorem th38 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    (hvd : RLVECT_1.isVectorDistributive V) {M1 M2 r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    setSmul V r (RUSUB_4.setAdd V.toAddLoopStr M1 M2) =
      RUSUB_4.setAdd V.toAddLoopStr (setSmul V r M1) (setSmul V r M2) :=
  lm5 hne hvd hr

/-- CONVEX1:39: M ⊆ N → r * M ⊆ r * N. -/
theorem th39 {V : RLVECT_1.RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {M N r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hMN : M ⊆ N) :
    setSmul V r M ⊆ setSmul V r N :=
  lm6 hne hr hMN

/-- CONVEX1:40: ∅ + N = ∅. -/
theorem th40 {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) (N : TarskiSet.{u}) :
    RUSUB_4.setAdd V (∅ : TarskiSet.{u}) N = (∅ : TarskiSet.{u}) :=
  lm8 hne N

/-- CONVEX1 addendum cluster: The intersection of two convex subsets is convex. -/
theorem isConvex_inter {V : RLVECT_1.RLSStruct.{u}} {M N : TarskiSet.{u}}
    (hM : isConvex V M) (hN : isConvex V N) :
    isConvex V (M ∩ N) := by
  intro u v r huV hvV hr hr0 hr1 hu hv
  exact (XBOOLE_0.def4 M N _).mpr
    ⟨hM u v r huV hvV hr hr0 hr1 ((XBOOLE_0.def4 M N u).mp hu).1 ((XBOOLE_0.def4 M N v).mp hv).1,
     hN u v r huV hvV hr hr0 hr1 ((XBOOLE_0.def4 M N u).mp hu).2 ((XBOOLE_0.def4 M N v).mp hv).2⟩

/-- CONVEX1:41: For any subset M of a RealLinearSpace V, M ⊆ conv(M). -/
theorem th41 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {M : TarskiSet.{u}} (hM : M ⊆ V.carrier) :
    M ⊆ conv V M := by
  have hVmem : V.carrier ∈ ConvexFamily V M :=
    ConvexFamily_mem.mpr ⟨fun _ h => h, th9 hV, hM⟩
  have hFne : ConvexFamily V M ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty _ (h ▸ hVmem)
  intro x hxM
  exact (SETFAM_1.def1 hFne).mpr fun N hNF => (ConvexFamily_mem.mp hNF).2.2 x hxM

end CONVEX1
