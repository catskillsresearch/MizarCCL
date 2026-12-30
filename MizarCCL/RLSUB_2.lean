module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.BINOP_1
public import MizarCCL.ORDERS_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.LATTICES
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.VECTSP_1

@[expose] public section

namespace RLSUB_2

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem elem_mem {X x : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  VECTSP_1.elem_mem hne hx

private theorem mem_elem {X x : TarskiSet.{u}} (hx : x ∈ X) : SUBSET_1.isElement x X :=
  VECTSP_1.mem_elem hx

private theorem add_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.add_isElement V.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem neg_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x : TarskiSet.{u}} (_hx : x ∈ V.carrier) :
    ALGSTR_0.neg V.toAddLoopStr x ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.neg_isElement V.toAddLoopStr x)

private theorem sub_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.sub V.toAddLoopStr x y ∈ V.carrier :=
  add_mem hV hx (neg_mem hV hy)

private theorem smul_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ V.carrier) :
    RLVECT_1.smul V a x ∈ V.carrier :=
  elem_mem hV.1 (RLVECT_1.smul_isElement V ha (mem_elem hx))

private theorem zero_mem {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    STRUCT_0.zero V.toZeroStr ∈ V.carrier :=
  elem_mem hV.1 (STRUCT_0.zero_isElement V.toZeroStr)

private theorem sub_zero_mem {V W : RLVECT_1.RLSStruct.{u}}
    (_hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    STRUCT_0.zero V.toZeroStr ∈ W.carrier := by
  have h0 : STRUCT_0.zero W.toZeroStr = STRUCT_0.zero V.toZeroStr := hW.2.2.1
  rw [← h0]
  have hWne : W.carrier ≠ (∅ : TarskiSet.{u}) := hW.1.1
  exact elem_mem hWne (STRUCT_0.zero_isElement W.toZeroStr)

private theorem sub_add_mem {V W : RLVECT_1.RLSStruct.{u}}
    (_hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V)
    {x y : TarskiSet.{u}} (hx : x ∈ W.carrier) (hy : y ∈ W.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ W.carrier :=
  RLSUB_1.th20 hW hx hy

private theorem sub_smul_mem {V W : RLVECT_1.RLSStruct.{u}}
    (_hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V)
    {a x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ W.carrier) :
    RLVECT_1.smul V a x ∈ W.carrier :=
  RLSUB_1.th21 hW ha hx

private theorem sub_neg_mem {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V)
    {x : TarskiSet.{u}} (hx : x ∈ W.carrier) :
    ALGSTR_0.neg V.toAddLoopStr x ∈ W.carrier :=
  RLSUB_1.th22 hV hW hx

private theorem sub_sub_mem {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V)
    {x y : TarskiSet.{u}} (hx : x ∈ W.carrier) (hy : y ∈ W.carrier) :
    ALGSTR_0.sub V.toAddLoopStr x y ∈ W.carrier :=
  RLSUB_1.th23 hV hW hx hy

private theorem rls_hab {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isAbelian V.toAddMagma := hV.2.1

private theorem rls_hadd {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isAddAssociative V.toAddMagma := hV.2.2.1

private theorem rls_hrz {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isRightZeroed V.toAddLoopStr := hV.2.2.2.1

private theorem rls_hrc {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    ALGSTR_0.isRightComplementable V.toAddLoopStr := hV.2.2.2.2.1

private theorem rls_hax {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    RLVECT_1.isVectorDistributive V ∧ RLVECT_1.isScalarDistributive V ∧
    RLVECT_1.isScalarAssociative V ∧ RLVECT_1.isScalarUnital V := hV.2.2.2.2.2

-- ============================================================================
-- Section 1: Sum and Intersection of Subspaces (Def1 - Def2 & Th1 - Th32)
-- ============================================================================

/-- Carrier of the sum `W1 + W2`: `{ v + u | v ∈ W1, u ∈ W2 }`. -/
noncomputable def sumCarrier (V W1 W2 : RLVECT_1.RLSStruct.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2))

theorem sumCarrier_mem {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    {x : TarskiSet.{u}} :
    x ∈ sumCarrier V W1 W2 ↔
      ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2 := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2))
  unfold sumCarrier
  rw [hspec x]
  exact ⟨And.right, fun ⟨v1, v2, hv1, hv2, hx⟩ =>
    ⟨hx ▸ add_mem hV (h1.2.1 v1 hv1) (h2.2.1 v2 hv2), v1, v2, hv1, hv2, hx⟩⟩

theorem sumCarrier_sub (V W1 W2 : RLVECT_1.RLSStruct.{u}) :
    sumCarrier V W1 W2 ⊆ V.carrier := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2)) x).mp hx).1

theorem sumCarrier_ne {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    sumCarrier V W1 W2 ≠ (∅ : TarskiSet.{u}) := by
  have h0m : STRUCT_0.zero V.toZeroStr ∈ sumCarrier V W1 W2 := by
    rw [sumCarrier_mem hV h1 h2]
    exact ⟨STRUCT_0.zero V.toZeroStr, STRUCT_0.zero V.toZeroStr,
           sub_zero_mem hV h1, sub_zero_mem hV h2,
           (rls_hrz hV _ (STRUCT_0.zero_isElement V.toZeroStr)).symm⟩
  intro h; rw [h] at h0m; exact (XBOOLE_0.empty_iff _).mp h0m

theorem sumCarrier_lc {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isLinearlyClosed V (sumCarrier V W1 W2) := by
  refine ⟨fun u v hu hv => ?_, fun a u ha hu => ?_⟩
  · rcases (sumCarrier_mem hV h1 h2).mp hu with ⟨u1, u2, hu1, hu2, rfl⟩
    rcases (sumCarrier_mem hV h1 h2).mp hv with ⟨v1, v2, hv1, hv2, rfl⟩
    rw [sumCarrier_mem hV h1 h2]
    refine ⟨ALGSTR_0.add V.toAddMagma u1 v1, ALGSTR_0.add V.toAddMagma u2 v2,
            sub_add_mem hV h1 hu1 hv1, sub_add_mem hV h2 hu2 hv2, ?_⟩
    have hu1e := mem_elem (h1.2.1 u1 hu1)
    have hu2e := mem_elem (h2.2.1 u2 hu2)
    have hv1e := mem_elem (h1.2.1 v1 hv1)
    have hv2e := mem_elem (h2.2.1 v2 hv2)
    have hu12 := ALGSTR_0.add_isElement V.toAddMagma hu1e hu2e
    have hv12 := ALGSTR_0.add_isElement V.toAddMagma hv1e hv2e
    rw [rls_hadd hV _ _ _ hu1e hu2e hv12,
        ← rls_hadd hV _ _ _ hu2e hv1e hv2e,
        rls_hab hV _ _ hu2e hv1e,
        rls_hadd hV _ _ _ hv1e hu2e hv2e,
        ← rls_hadd hV _ _ _ hu1e hv1e (ALGSTR_0.add_isElement V.toAddMagma hu2e hv2e)]
  · rcases (sumCarrier_mem hV h1 h2).mp hu with ⟨u1, u2, hu1, hu2, rfl⟩
    rw [sumCarrier_mem hV h1 h2]
    refine ⟨RLVECT_1.smul V a u1, RLVECT_1.smul V a u2,
            sub_smul_mem hV h1 ha hu1, sub_smul_mem hV h2 ha hu2, ?_⟩
    exact (rls_hax hV).1 a _ _ ha (mem_elem (h1.2.1 u1 hu1)) (mem_elem (h2.2.1 u2 hu2))

/-- Mizar `RLSUB_2:def 1`: sum of subspaces `W1 + W2`. -/
noncomputable def subAdd {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLVECT_1.RLSStruct.{u} :=
  RLSUB_1.mkSubspace hV (sumCarrier_sub V W1 W2) (sumCarrier_ne hV h1 h2) (sumCarrier_lc hV h1 h2)

theorem subAdd_isSubspace {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isSubspace (subAdd hV h1 h2) V :=
  RLSUB_1.th24 hV (sumCarrier_sub V W1 W2) (sumCarrier_ne hV h1 h2) (sumCarrier_lc hV h1 h2)

theorem subAdd_carrier {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    (subAdd hV h1 h2).carrier = sumCarrier V W1 W2 := rfl

theorem interCarrier_sub {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (h1 : RLSUB_1.isSubspace W1 V) : W1.carrier ∩ W2.carrier ⊆ V.carrier :=
  fun x hx => h1.2.1 x ((XBOOLE_0.def4 _ _ x).mp hx).1

theorem interCarrier_ne {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    W1.carrier ∩ W2.carrier ≠ (∅ : TarskiSet.{u}) := by
  have h0m : STRUCT_0.zero V.toZeroStr ∈ W1.carrier ∩ W2.carrier :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨sub_zero_mem hV h1, sub_zero_mem hV h2⟩
  intro h; rw [h] at h0m; exact (XBOOLE_0.empty_iff _).mp h0m

theorem interCarrier_lc {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isLinearlyClosed V (W1.carrier ∩ W2.carrier) := by
  refine ⟨fun u v hu hv => ?_, fun a u ha hu => ?_⟩
  · rcases (XBOOLE_0.def4 _ _ u).mp hu with ⟨hu1, hu2⟩
    rcases (XBOOLE_0.def4 _ _ v).mp hv with ⟨hv1, hv2⟩
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨sub_add_mem hV h1 hu1 hv1, sub_add_mem hV h2 hu2 hv2⟩
  · rcases (XBOOLE_0.def4 _ _ u).mp hu with ⟨hu1, hu2⟩
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨sub_smul_mem hV h1 ha hu1, sub_smul_mem hV h2 ha hu2⟩

/-- Mizar `RLSUB_2:def 2`: intersection of subspaces `W1 / W2`. -/
noncomputable def subMeet {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLVECT_1.RLSStruct.{u} :=
  RLSUB_1.mkSubspace hV (interCarrier_sub h1) (interCarrier_ne hV h1 h2) (interCarrier_lc hV h1 h2)

theorem subMeet_isSubspace {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isSubspace (subMeet hV h1 h2) V :=
  RLSUB_1.th24 hV (interCarrier_sub h1) (interCarrier_ne hV h1 h2) (interCarrier_lc hV h1 h2)

theorem subMeet_carrier {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    (subMeet hV h1 h2).carrier = W1.carrier ∩ W2.carrier := rfl

/-- Mizar `RLSUB_2:1`: `x ∈ W1 + W2 ↔ ∃ v1 ∈ W1, ∃ v2 ∈ W2, x = v1 + v2`. -/
theorem th1 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    {x : TarskiSet.{u}} :
    x ∈ (subAdd hV h1 h2).carrier ↔
      ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2 :=
  sumCarrier_mem hV h1 h2

/-- Mizar `RLSUB_2:2`: `v ∈ W1 ∨ v ∈ W2 → v ∈ W1 + W2`. -/
theorem th2 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    {v : TarskiSet.{u}} (h : v ∈ W1.carrier ∨ v ∈ W2.carrier) :
    v ∈ (subAdd hV h1 h2).carrier := by
  rw [th1]
  rcases h with hv1 | hv2
  · exact ⟨v, STRUCT_0.zero V.toZeroStr, hv1, sub_zero_mem hV h2,
           (rls_hrz hV v (mem_elem (h1.2.1 v hv1))).symm⟩
  · exact ⟨STRUCT_0.zero V.toZeroStr, v, sub_zero_mem hV h1, hv2,
           ((RLVECT_1.th4 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) (mem_elem (h2.2.1 v hv2))).2).symm⟩

/-- Mizar `RLSUB_2:3`: `x ∈ W1 / W2 ↔ x ∈ W1 ∧ x ∈ W2`. -/
theorem th3 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    {x : TarskiSet.{u}} :
    x ∈ (subMeet hV h1 h2).carrier ↔ x ∈ W1.carrier ∧ x ∈ W2.carrier :=
  XBOOLE_0.def4 W1.carrier W2.carrier x

/-- Mizar `RLSUB_2:4`: `W + W = W`. -/
theorem th4 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    subAdd hV hW hW = W := by
  apply RLSUB_1.th30 (subAdd_isSubspace hV hW hW) hW
  apply TARSKI.extensionality; intro x; rw [th1]
  constructor
  · rintro ⟨v1, v2, hv1, hv2, rfl⟩; exact sub_add_mem hV hW hv1 hv2
  · intro hx; exact ⟨x, STRUCT_0.zero V.toZeroStr, hx, sub_zero_mem hV hW,
                     (rls_hrz hV x (mem_elem (hW.2.1 x hx))).symm⟩

/-- Mizar `RLSUB_2:5`: `W1 + W2 = W2 + W1`. -/
theorem th5 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    subAdd hV h1 h2 = subAdd hV h2 h1 := by
  apply RLSUB_1.th30 (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h1)
  apply TARSKI.extensionality; intro x; rw [th1, th1]
  constructor
  · rintro ⟨v1, v2, hv1, hv2, rfl⟩
    exact ⟨v2, v1, hv2, hv1, rls_hab hV v1 v2 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2))⟩
  · rintro ⟨v2, v1, hv2, hv1, rfl⟩
    exact ⟨v1, v2, hv1, hv2, rls_hab hV v2 v1 (mem_elem (h2.2.1 v2 hv2)) (mem_elem (h1.2.1 v1 hv1))⟩

/-- Mizar `RLSUB_2:6`: `W1 + (W2 + W3) = (W1 + W2) + W3`. -/
theorem th6 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V) :
    subAdd hV h1 (subAdd_isSubspace hV h2 h3) = subAdd hV (subAdd_isSubspace hV h1 h2) h3 := by
  apply RLSUB_1.th30 (subAdd_isSubspace hV h1 (subAdd_isSubspace hV h2 h3))
                     (subAdd_isSubspace hV (subAdd_isSubspace hV h1 h2) h3)
  apply TARSKI.extensionality; intro x; rw [th1, th1]
  constructor
  · rintro ⟨v1, v23, hv1, hv23, rfl⟩
    rcases (th1 hV h2 h3).mp hv23 with ⟨v2, v3, hv2, hv3, rfl⟩
    refine ⟨ALGSTR_0.add V.toAddMagma v1 v2, v3, (th1 hV h1 h2).mpr ⟨v1, v2, hv1, hv2, rfl⟩, hv3,
            (rls_hadd hV v1 v2 v3 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2)) (mem_elem (h3.2.1 v3 hv3))).symm⟩
  · rintro ⟨v12, v3, hv12, hv3, rfl⟩
    rcases (th1 hV h1 h2).mp hv12 with ⟨v1, v2, hv1, hv2, rfl⟩
    refine ⟨v1, ALGSTR_0.add V.toAddMagma v2 v3, hv1, (th1 hV h2 h3).mpr ⟨v2, v3, hv2, hv3, rfl⟩,
            rls_hadd hV v1 v2 v3 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2)) (mem_elem (h3.2.1 v3 hv3))⟩

/-- Mizar `RLSUB_2:7`: `W1 is Subspace of W1 + W2 ∧ W2 is Subspace of W1 + W2`. -/
theorem th7 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isSubspace W1 (subAdd hV h1 h2) ∧ RLSUB_1.isSubspace W2 (subAdd hV h1 h2) :=
  ⟨RLSUB_1.th28 h1 (subAdd_isSubspace hV h1 h2) (fun _ hx => th2 hV h1 h2 (Or.inl hx)),
   RLSUB_1.th28 h2 (subAdd_isSubspace hV h1 h2) (fun _ hx => th2 hV h1 h2 (Or.inr hx))⟩

/-- Mizar `RLSUB_2:8`: `W1 is Subspace of W2 ↔ W1 + W2 = W2`. -/
theorem th8 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isSubspace W1 W2 ↔ subAdd hV h1 h2 = W2 := by
  constructor
  · intro h12
    apply RLSUB_1.th30 (subAdd_isSubspace hV h1 h2) h2
    apply TARSKI.extensionality; intro x; rw [th1]
    constructor
    · rintro ⟨v1, v2, hv1, hv2, rfl⟩; exact sub_add_mem hV h2 (h12.2.1 v1 hv1) hv2
    · intro hx; exact ⟨STRUCT_0.zero V.toZeroStr, x, sub_zero_mem hV h1, hx,
                       ((RLVECT_1.th4 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) (mem_elem (h2.2.1 x hx))).2).symm⟩
  · intro heq; rw [← heq]; exact (th7 hV h1 h2).1

/-- Mizar `RLSUB_2:9`: `(0).V + W = W ∧ W + (0).V = W`. -/
theorem th9 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    subAdd hV (RLSUB_1.ZeroSubspace_isSubspace hV) hW = W ∧
    subAdd hV hW (RLSUB_1.ZeroSubspace_isSubspace hV) = W := by
  have h0W : RLSUB_1.isSubspace (RLSUB_1.ZeroSubspace hV) W :=
    RLSUB_1.th28 (RLSUB_1.ZeroSubspace_isSubspace hV) hW (fun x hx => by
      rw [(TARSKI.def1 _ x).mp hx]; exact sub_zero_mem hV hW)
  have h1 := (th8 hV (RLSUB_1.ZeroSubspace_isSubspace hV) hW).mp h0W
  exact ⟨h1, (th5 hV hW (RLSUB_1.ZeroSubspace_isSubspace hV)).trans h1⟩

/-- Mizar `RLSUB_2:10`: `(0).V + (Omega).V = V ∧ (Omega).V + (0).V = V`. -/
theorem th10 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    subAdd hV (RLSUB_1.ZeroSubspace_isSubspace hV) (RLSUB_1.th25 hV) = V ∧
    subAdd hV (RLSUB_1.th25 hV) (RLSUB_1.ZeroSubspace_isSubspace hV) = V :=
  th9 hV (RLSUB_1.th25 hV)

/-- Mizar `RLSUB_2:11`: `(Omega).V + W = V ∧ W + (Omega).V = V`. -/
theorem th11 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    subAdd hV (RLSUB_1.th25 hV) hW = V ∧ subAdd hV hW (RLSUB_1.th25 hV) = V := by
  have h2 := (th8 hV hW (RLSUB_1.th25 hV)).mp hW
  exact ⟨(th5 hV (RLSUB_1.th25 hV) hW).trans h2, h2⟩

/-- Mizar `RLSUB_2:12`: `(Omega).V + (Omega).V = V`. -/
theorem th12 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    subAdd hV (RLSUB_1.th25 hV) (RLSUB_1.th25 hV) = V :=
  (th11 hV (RLSUB_1.th25 hV)).1

/-- Mizar `RLSUB_2:13`: `W / W = W`. -/
theorem th13 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    subMeet hV hW hW = W := by
  apply RLSUB_1.th30 (subMeet_isSubspace hV hW hW) hW
  apply TARSKI.extensionality; intro x; rw [th3]; exact ⟨And.left, fun h => ⟨h, h⟩⟩

/-- Mizar `RLSUB_2:14`: `W1 / W2 = W2 / W1`. -/
theorem th14 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    subMeet hV h1 h2 = subMeet hV h2 h1 := by
  apply RLSUB_1.th30 (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h1)
  apply TARSKI.extensionality; intro x; rw [th3, th3]; exact And.comm

/-- Mizar `RLSUB_2:15`: `W1 / (W2 / W3) = (W1 / W2) / W3`. -/
theorem th15 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V) :
    subMeet hV h1 (subMeet_isSubspace hV h2 h3) = subMeet hV (subMeet_isSubspace hV h1 h2) h3 := by
  apply RLSUB_1.th30 (subMeet_isSubspace hV h1 (subMeet_isSubspace hV h2 h3))
                     (subMeet_isSubspace hV (subMeet_isSubspace hV h1 h2) h3)
  apply TARSKI.extensionality; intro x; rw [th3, th3, th3, th3]; exact and_assoc.symm

/-- Mizar `RLSUB_2:16`: `W1 / W2 is Subspace of W1 ∧ W1 / W2 is Subspace of W2`. -/
theorem th16 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isSubspace (subMeet hV h1 h2) W1 ∧ RLSUB_1.isSubspace (subMeet hV h1 h2) W2 :=
  ⟨RLSUB_1.th28 (subMeet_isSubspace hV h1 h2) h1 (fun _ hx => ((th3 hV h1 h2).mp hx).1),
   RLSUB_1.th28 (subMeet_isSubspace hV h1 h2) h2 (fun _ hx => ((th3 hV h1 h2).mp hx).2)⟩

/-- Mizar `RLSUB_2:17`: `W1 is Subspace of W2 ↔ W1 / W2 = W1`. -/
theorem th17 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isSubspace W1 W2 ↔ subMeet hV h1 h2 = W1 := by
  constructor
  · intro h12
    apply RLSUB_1.th30 (subMeet_isSubspace hV h1 h2) h1
    apply TARSKI.extensionality; intro x; rw [th3]
    exact ⟨And.left, fun hx => ⟨hx, h12.2.1 x hx⟩⟩
  · intro heq; rw [← heq]; exact (th16 hV h1 h2).2

/-- Mizar `RLSUB_2:18`: `(0).V / W = (0).V ∧ W / (0).V = (0).V`. -/
theorem th18 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    subMeet hV (RLSUB_1.ZeroSubspace_isSubspace hV) hW = RLSUB_1.ZeroSubspace hV ∧
    subMeet hV hW (RLSUB_1.ZeroSubspace_isSubspace hV) = RLSUB_1.ZeroSubspace hV := by
  have h0W : RLSUB_1.isSubspace (RLSUB_1.ZeroSubspace hV) W :=
    RLSUB_1.th28 (RLSUB_1.ZeroSubspace_isSubspace hV) hW (fun x hx => by
      rw [(TARSKI.def1 _ x).mp hx]; exact sub_zero_mem hV hW)
  have h1 := (th17 hV (RLSUB_1.ZeroSubspace_isSubspace hV) hW).mp h0W
  exact ⟨h1, (th14 hV hW (RLSUB_1.ZeroSubspace_isSubspace hV)).trans h1⟩

/-- Mizar `RLSUB_2:19`: `(0).V / (Omega).V = (0).V ∧ (Omega).V / (0).V = (0).V`. -/
theorem th19 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    subMeet hV (RLSUB_1.ZeroSubspace_isSubspace hV) (RLSUB_1.th25 hV) = RLSUB_1.ZeroSubspace hV ∧
    subMeet hV (RLSUB_1.th25 hV) (RLSUB_1.ZeroSubspace_isSubspace hV) = RLSUB_1.ZeroSubspace hV :=
  th18 hV (RLSUB_1.th25 hV)

/-- Mizar `RLSUB_2:20`: `(Omega).V / W = W ∧ W / (Omega).V = W`. -/
theorem th20 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    subMeet hV (RLSUB_1.th25 hV) hW = W ∧ subMeet hV hW (RLSUB_1.th25 hV) = W := by
  have h2 := (th17 hV hW (RLSUB_1.th25 hV)).mp hW
  exact ⟨(th14 hV (RLSUB_1.th25 hV) hW).trans h2, h2⟩

/-- Mizar `RLSUB_2:21`: `(Omega).V / (Omega).V = V`. -/
theorem th21 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    subMeet hV (RLSUB_1.th25 hV) (RLSUB_1.th25 hV) = V :=
  (th20 hV (RLSUB_1.th25 hV)).1

/-- Mizar `RLSUB_2:22`: `W1 / W2 is Subspace of W1 + W2`. -/
theorem th22 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    RLSUB_1.isSubspace (subMeet hV h1 h2) (subAdd hV h1 h2) :=
  RLSUB_1.th28 (subMeet_isSubspace hV h1 h2) (subAdd_isSubspace hV h1 h2)
    (fun _ hx => th2 hV h1 h2 (Or.inl ((th3 hV h1 h2).mp hx).1))

/-- Mizar `RLSUB_2:23`: `(W1 / W2) + W2 = W2`. -/
theorem th23 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    subAdd hV (subMeet_isSubspace hV h1 h2) h2 = W2 :=
  (th8 hV (subMeet_isSubspace hV h1 h2) h2).mp (th16 hV h1 h2).2

/-- Mizar `RLSUB_2:24`: `W1 / (W1 + W2) = W1`. -/
theorem th24 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    subMeet hV h1 (subAdd_isSubspace hV h1 h2) = W1 :=
  (th17 hV h1 (subAdd_isSubspace hV h1 h2)).mp (th7 hV h1 h2).1

/-- Mizar `RLSUB_2:25`: `(W1 / W2) + (W2 / W3) is Subspace of W2 / (W1 + W3)`. -/
theorem th25 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V) :
    RLSUB_1.isSubspace
      (subAdd hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3))
      (subMeet hV h2 (subAdd_isSubspace hV h1 h3)) := by
  apply RLSUB_1.th28
    (subAdd_isSubspace hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3))
    (subMeet_isSubspace hV h2 (subAdd_isSubspace hV h1 h3))
  intro x hx
  rcases (th1 hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3)).mp hx with
    ⟨v1, v2, hv1, hv2, rfl⟩
  rcases (th3 hV h1 h2).mp hv1 with ⟨hv11, hv12⟩
  rcases (th3 hV h2 h3).mp hv2 with ⟨hv22, hv23⟩
  exact (th3 hV h2 (subAdd_isSubspace hV h1 h3)).mpr
    ⟨sub_add_mem hV h2 hv12 hv22, (th1 hV h1 h3).mpr ⟨v1, v2, hv11, hv23, rfl⟩⟩

/-- Mizar `RLSUB_2:26`: `W1 ⊆ W2 → W2 / (W1 + W3) = (W1 / W2) + (W2 / W3)`. -/
theorem th26 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V)
    (h12 : RLSUB_1.isSubspace W1 W2) :
    subMeet hV h2 (subAdd_isSubspace hV h1 h3) =
      subAdd hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3) := by
  apply RLSUB_1.th30
    (subMeet_isSubspace hV h2 (subAdd_isSubspace hV h1 h3))
    (subAdd_isSubspace hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3))
  apply TARSKI.extensionality; intro x
  refine ⟨fun hx => ?_, (th25 hV h1 h2 h3).2.1 x⟩
  rcases (th3 hV h2 (subAdd_isSubspace hV h1 h3)).mp hx with ⟨hx2, hx13⟩
  rcases (th1 hV h1 h3).mp hx13 with ⟨v1, v3, hv1, hv3, rfl⟩
  have hv12 : v1 ∈ W2.carrier := h12.2.1 v1 hv1
  have hv32 : v3 ∈ W2.carrier := by
    have hsub := sub_sub_mem hV h2 hx2 hv12
    have heq : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v1 v3) v1 = v3 := by
      have hv1e := mem_elem (h1.2.1 v1 hv1)
      have hv3e := mem_elem (h3.2.1 v3 hv3)
      rw [rls_hab hV v1 v3 hv1e hv3e]
      change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v3 v1)
          (ALGSTR_0.neg V.toAddLoopStr v1) = v3
      rw [rls_hadd hV v3 v1 _ hv3e hv1e (ALGSTR_0.neg_isElement V.toAddLoopStr v1),
          (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hv1e).1,
          rls_hrz hV v3 hv3e]
    rw [heq] at hsub; exact hsub
  exact (th1 hV (subMeet_isSubspace hV h1 h2) (subMeet_isSubspace hV h2 h3)).mpr
    ⟨v1, v3, (th3 hV h1 h2).mpr ⟨hv1, hv12⟩, (th3 hV h2 h3).mpr ⟨hv32, hv3⟩, rfl⟩

/-- Mizar `RLSUB_2:27`: `W2 + (W1 / W3) is Subspace of (W1 + W2) / (W2 + W3)`. -/
theorem th27 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V) :
    RLSUB_1.isSubspace
      (subAdd hV h2 (subMeet_isSubspace hV h1 h3))
      (subMeet hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3)) := by
  apply RLSUB_1.th28
    (subAdd_isSubspace hV h2 (subMeet_isSubspace hV h1 h3))
    (subMeet_isSubspace hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3))
  intro x hx
  rcases (th1 hV h2 (subMeet_isSubspace hV h1 h3)).mp hx with ⟨v2, v13, hv2, hv13, rfl⟩
  rcases (th3 hV h1 h3).mp hv13 with ⟨hv1, hv3⟩
  exact (th3 hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3)).mpr
    ⟨(th1 hV h1 h2).mpr ⟨v13, v2, hv1, hv2, rls_hab hV v2 v13 (mem_elem (h2.2.1 v2 hv2)) (mem_elem (h1.2.1 v13 hv1))⟩,
     (th1 hV h2 h3).mpr ⟨v2, v13, hv2, hv3, rfl⟩⟩

/-- Mizar `RLSUB_2:28`: `W1 ⊆ W2 → W2 + (W1 / W3) = (W1 + W2) / (W2 + W3)`. -/
theorem th28 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V)
    (h12 : RLSUB_1.isSubspace W1 W2) :
    subAdd hV h2 (subMeet_isSubspace hV h1 h3) =
      subMeet hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3) := by
  apply RLSUB_1.th30
    (subAdd_isSubspace hV h2 (subMeet_isSubspace hV h1 h3))
    (subMeet_isSubspace hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3))
  apply TARSKI.extensionality; intro x
  refine ⟨(th27 hV h1 h2 h3).2.1 x, fun hx => ?_⟩
  rcases (th3 hV (subAdd_isSubspace hV h1 h2) (subAdd_isSubspace hV h2 h3)).mp hx with ⟨hx12, _⟩
  rcases (th1 hV h1 h2).mp hx12 with ⟨v1, v2, hv1, hv2, rfl⟩
  exact th2 hV h2 (subMeet_isSubspace hV h1 h3) (Or.inl (sub_add_mem hV h2 (h12.2.1 v1 hv1) hv2))

/-- Mizar `RLSUB_2:29` (modular law): `W1 ⊆ W3 → W1 + (W2 / W3) = (W1 + W2) / W3`. -/
theorem th29 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V)
    (h13 : RLSUB_1.isSubspace W1 W3) :
    subAdd hV h1 (subMeet_isSubspace hV h2 h3) = subMeet hV (subAdd_isSubspace hV h1 h2) h3 := by
  have h := th26 hV h1 h3 h2 h13
  apply RLSUB_1.th30 (subAdd_isSubspace hV h1 (subMeet_isSubspace hV h2 h3))
    (subMeet_isSubspace hV (subAdd_isSubspace hV h1 h2) h3)
  have h1' : (subMeet hV h3 (subAdd_isSubspace hV h1 h2)).carrier =
      (subMeet hV (subAdd_isSubspace hV h1 h2) h3).carrier :=
    congrArg (fun S => S.carrier) (th14 hV h3 (subAdd_isSubspace hV h1 h2))
  have h2' : (subAdd hV (subMeet_isSubspace hV h1 h3) (subMeet_isSubspace hV h3 h2)).carrier =
      (subAdd hV h1 (subMeet_isSubspace hV h2 h3)).carrier := by
    apply TARSKI.extensionality; intro x
    rw [th1 hV (subMeet_isSubspace hV h1 h3) (subMeet_isSubspace hV h3 h2),
        th1 hV h1 (subMeet_isSubspace hV h2 h3),
        (th17 hV h1 h3).mp h13, th14 hV h3 h2]
  exact h2'.symm.trans ((congrArg (fun S => S.carrier) h).symm.trans h1')

/-- Mizar `RLSUB_2:30`: `W1 + W2 = W2 ↔ W1 / W2 = W1`. -/
theorem th30 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    subAdd hV h1 h2 = W2 ↔ subMeet hV h1 h2 = W1 :=
  (th8 hV h1 h2).symm.trans (th17 hV h1 h2)

/-- Mizar `RLSUB_2:31`: `W1 ⊆ W2 → W1 + W3 ⊆ W2 + W3`. -/
theorem th31 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V)
    (h12 : RLSUB_1.isSubspace W1 W2) :
    RLSUB_1.isSubspace (subAdd hV h1 h3) (subAdd hV h2 h3) := by
  apply RLSUB_1.th28 (subAdd_isSubspace hV h1 h3) (subAdd_isSubspace hV h2 h3)
  intro x hx
  rcases (th1 hV h1 h3).mp hx with ⟨v1, v3, hv1, hv3, rfl⟩
  exact (th1 hV h2 h3).mpr ⟨v1, v3, h12.2.1 v1 hv1, hv3, rfl⟩

/-- Mizar `RLSUB_2:32`: union of two subspaces is a subspace iff one contains the other. -/
theorem th32 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    (∃ W, RLSUB_1.isSubspace W V ∧ W.carrier = W1.carrier ∪ W2.carrier) ↔
      RLSUB_1.isSubspace W1 W2 ∨ RLSUB_1.isSubspace W2 W1 := by
  constructor
  · rintro ⟨W, hW, hWcar⟩
    refine Classical.byContradiction (fun hnot => ?_)
    have hnot12 : ¬ W1.carrier ⊆ W2.carrier := fun h => hnot (Or.inl (RLSUB_1.th28 h1 h2 h))
    have hnot21 : ¬ W2.carrier ⊆ W1.carrier := fun h => hnot (Or.inr (RLSUB_1.th28 h2 h1 h))
    have hex1 : ∃ v1, v1 ∈ W1.carrier ∧ v1 ∉ W2.carrier :=
      Classical.byContradiction (fun h => hnot12 (fun x hx => Classical.byContradiction (fun hnx => h ⟨x, hx, hnx⟩)))
    have hex2 : ∃ v2, v2 ∈ W2.carrier ∧ v2 ∉ W1.carrier :=
      Classical.byContradiction (fun h => hnot21 (fun x hx => Classical.byContradiction (fun hnx => h ⟨x, hx, hnx⟩)))
    rcases hex1 with ⟨v1, hv1, hv1n2⟩
    rcases hex2 with ⟨v2, hv2, hv2n1⟩
    have hv1W : v1 ∈ W.carrier := hWcar.symm ▸ (XBOOLE_0.def3 _ _ v1).mpr (Or.inl hv1)
    have hv2W : v2 ∈ W.carrier := hWcar.symm ▸ (XBOOLE_0.def3 _ _ v2).mpr (Or.inr hv2)
    have hsumW : ALGSTR_0.add V.toAddMagma v1 v2 ∈ W1.carrier ∪ W2.carrier :=
      hWcar ▸ sub_add_mem hV hW hv1W hv2W
    have hv1e := mem_elem (h1.2.1 v1 hv1)
    have hv2e := mem_elem (h2.2.1 v2 hv2)
    rcases (XBOOLE_0.def3 _ _ _).mp hsumW with h1m | h2m
    · have hsub := sub_sub_mem hV h1 h1m hv1
      have heq : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v1 v2) v1 = v2 := by
        rw [rls_hab hV v1 v2 hv1e hv2e]
        change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v2 v1) (ALGSTR_0.neg V.toAddLoopStr v1) = v2
        rw [rls_hadd hV v2 v1 _ hv2e hv1e (ALGSTR_0.neg_isElement V.toAddLoopStr v1),
            (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hv1e).1, rls_hrz hV v2 hv2e]
      exact hv2n1 (heq ▸ hsub)
    · have hsub := sub_sub_mem hV h2 h2m hv2
      have heq : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v1 v2) v2 = v1 := by
        change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 v2) (ALGSTR_0.neg V.toAddLoopStr v2) = v1
        rw [rls_hadd hV v1 v2 _ hv1e hv2e (ALGSTR_0.neg_isElement V.toAddLoopStr v2),
            (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hv2e).1, rls_hrz hV v1 hv1e]
      exact hv1n2 (heq ▸ hsub)
  · rintro (h12 | h21)
    · refine ⟨W2, h2, ?_⟩
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
      exact ⟨Or.inr, fun h => h.elim (h12.2.1 x) id⟩
    · refine ⟨W1, h1, ?_⟩
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
      exact ⟨Or.inl, fun h => h.elim id (h21.2.1 x)⟩

-- ============================================================================
-- Section 2: Subspaces(V), Direct Sums, Linear Complements (Def3 - Def6 & Th33 - Th53)
-- ============================================================================

/-- Mizar `RLSUB_2:def 3`: `Subspaces(V)` (encoded by subspace carriers in `bool V.carrier`). -/
noncomputable def Subspaces (V : RLVECT_1.RLSStruct.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool V.carrier)
    (fun A => ∃ W, RLSUB_1.isSubspace W V ∧ W.carrier = A))

theorem Subspaces_mem {V : RLVECT_1.RLSStruct.{u}} {A : TarskiSet.{u}} :
    A ∈ Subspaces V ↔ ∃ W, RLSUB_1.isSubspace W V ∧ W.carrier = A := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool V.carrier)
    (fun A => ∃ W, RLSUB_1.isSubspace W V ∧ W.carrier = A))
  unfold Subspaces
  rw [hspec A]
  exact ⟨And.right, fun ⟨W, hW, hA⟩ => ⟨(ZFMISC_1.def1 V.carrier A).mpr (hA ▸ hW.2.1), W, hW, hA⟩⟩

/-- Recover the unique subspace of `V` whose carrier is `A ∈ Subspaces(V)`. -/
noncomputable def subspaceOf (V : RLVECT_1.RLSStruct.{u}) (A : TarskiSet.{u}) (h : ∃ W : RLVECT_1.RLSStruct.{u}, RLSUB_1.isSubspace W V ∧ W.carrier = A) :
    RLVECT_1.RLSStruct.{u} :=
  Classical.choose h

/-- Mizar `RLSUB_2:33`: `V.carrier ∈ Subspaces(V)`. -/
theorem th33 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) : V.carrier ∈ Subspaces V :=
  Subspaces_mem.mpr ⟨V, RLSUB_1.th25 hV, rfl⟩

/-- Mizar `RLSUB_2:def 4`: `V is_the_direct_sum_of W1, W2`. -/
def isTheDirectSumOf {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    Prop :=
  subAdd hV h1 h2 = V ∧ subMeet hV h1 h2 = RLSUB_1.ZeroSubspace hV

/-- Mizar `RLSUB_2:def 5`: `L is Linear_Compl of W`. -/
def isLinearCompl {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V) :
    Prop :=
  isTheDirectSumOf hV hL hW

/-- Existence of a linear complement (Zorn's lemma, `ORDERS_1.th67`). -/
theorem exists_linear_compl {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) :
    ∃ L, ∃ hL : RLSUB_1.isSubspace L V, isLinearCompl hV hW hL := by
  let zeroSing := TARSKI.singleton (STRUCT_0.zero V.toZeroStr)
  rcases XBOOLE_0.sch_separation (Subspaces V) (fun A => A ∩ W.carrier = zeroSing) with ⟨X, hX⟩
  have h0X : zeroSing ∈ X := (hX zeroSing).mpr
    ⟨Subspaces_mem.mpr ⟨RLSUB_1.ZeroSubspace hV, RLSUB_1.ZeroSubspace_isSubspace hV, rfl⟩,
     by
       have h18 := (th18 hV hW).1
       exact congrArg (fun S => S.carrier) h18⟩
  have hXne : X ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h0X)
  have hChain : ∀ Z, Z ≠ (∅ : TarskiSet.{u}) → Z ⊆ X → ORDINAL1.isCLinear Z →
      TARSKI.union Z ∈ X := by
    intro Z hZne hZX hZlin
    have hUsub : TARSKI.union Z ⊆ V.carrier := by
      intro x hx
      rcases (TARSKI.def4 Z x).mp hx with ⟨A, hxA, hAZ⟩
      rcases Subspaces_mem.mp ((hX A).mp (hZX A hAZ)).1 with ⟨W', hW', rfl⟩
      exact hW'.2.1 x hxA
    have hUne : TARSKI.union Z ≠ (∅ : TarskiSet.{u}) := by
      rcases XBOOLE_0.th7 hZne with ⟨A, hAZ⟩
      rcases Subspaces_mem.mp ((hX A).mp (hZX A hAZ)).1 with ⟨W', hW', rfl⟩
      have h0m : STRUCT_0.zero V.toZeroStr ∈ TARSKI.union Z :=
        (TARSKI.def4 Z _).mpr ⟨W'.carrier, sub_zero_mem hV hW', hAZ⟩
      intro h0; rw [h0] at h0m; exact (XBOOLE_0.empty_iff _).mp h0m
    have hUlc : RLSUB_1.isLinearlyClosed V (TARSKI.union Z) := by
      refine ⟨fun u v hu hv => ?_, fun a u ha hu => ?_⟩
      · rcases (TARSKI.def4 Z u).mp hu with ⟨A1, hu1, hA1Z⟩
        rcases (TARSKI.def4 Z v).mp hv with ⟨A2, hv2, hA2Z⟩
        rcases Subspaces_mem.mp ((hX A1).mp (hZX A1 hA1Z)).1 with ⟨W1, hW1, rfl⟩
        rcases Subspaces_mem.mp ((hX A2).mp (hZX A2 hA2Z)).1 with ⟨W2, hW2, rfl⟩
        rcases hZlin W1.carrier W2.carrier hA1Z hA2Z with h12 | h21
        · exact (TARSKI.def4 Z _).mpr ⟨W2.carrier, sub_add_mem hV hW2 (h12 u hu1) hv2, hA2Z⟩
        · exact (TARSKI.def4 Z _).mpr ⟨W1.carrier, sub_add_mem hV hW1 hu1 (h21 v hv2), hA1Z⟩
      · rcases (TARSKI.def4 Z u).mp hu with ⟨A1, hu1, hA1Z⟩
        rcases Subspaces_mem.mp ((hX A1).mp (hZX A1 hA1Z)).1 with ⟨W1, hW1, rfl⟩
        exact (TARSKI.def4 Z _).mpr ⟨W1.carrier, sub_smul_mem hV hW1 ha hu1, hA1Z⟩
    rcases RLSUB_1.th35 hV hUsub hUne hUlc with ⟨WU, hWU, hWUcar⟩
    refine (hX (TARSKI.union Z)).mpr ⟨Subspaces_mem.mpr ⟨WU, hWU, hWUcar.symm⟩, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, TARSKI.def4, TARSKI.def1]
    constructor
    · rintro ⟨⟨A, hxA, hAZ⟩, hxW⟩
      have hAW := ((hX A).mp (hZX A hAZ)).2
      have hxm : x ∈ zeroSing := hAW ▸ (XBOOLE_0.def4 A W.carrier x).mpr ⟨hxA, hxW⟩
      exact (TARSKI.def1 _ x).mp hxm
    · intro hx0; rw [hx0]
      rcases XBOOLE_0.th7 hZne with ⟨A, hAZ⟩
      rcases Subspaces_mem.mp ((hX A).mp (hZX A hAZ)).1 with ⟨W', hW', rfl⟩
      exact ⟨⟨W'.carrier, sub_zero_mem hV hW', hAZ⟩, sub_zero_mem hV hW⟩
  rcases ORDERS_1.th67 hXne hChain with ⟨Lcar, hLcarX, hMax⟩
  rcases Subspaces_mem.mp ((hX Lcar).mp hLcarX).1 with ⟨L, hL, rfl⟩
  have hLW : L.carrier ∩ W.carrier = zeroSing := ((hX L.carrier).mp hLcarX).2
  have hMeet : subMeet hV hL hW = RLSUB_1.ZeroSubspace hV :=
    RLSUB_1.th30 (subMeet_isSubspace hV hL hW) (RLSUB_1.ZeroSubspace_isSubspace hV) hLW
  have hAdd : subAdd hV hL hW = V := by
    apply RLSUB_1.th30 (subAdd_isSubspace hV hL hW) (RLSUB_1.th25 hV)
    apply TARSKI.extensionality; intro v
    refine ⟨fun hv => (subAdd_isSubspace hV hL hW).2.1 v hv, fun hv => ?_⟩
    refine Classical.byContradiction (fun hvNot => ?_)
    -- Build L' = { u + a * v | u ∈ L, a ∈ ℝ }
    rcases XBOOLE_0.sch_separation V.carrier
        (fun x => ∃ u a, u ∈ L.carrier ∧ XREAL_0.isReal a ∧
          x = ALGSTR_0.add V.toAddMagma u (RLVECT_1.smul V a v)) with ⟨L', hL'⟩
    have hL'sub : L' ⊆ V.carrier := fun x hx => ((hL' x).mp hx).1
    have hLsubL' : L.carrier ⊆ L' := by
      intro u hu
      refine (hL' u).mpr ⟨hL.2.1 u hu, u, (∅ : TarskiSet.{u}), hu, VECTSP_1.zero_isReal, ?_⟩
      rw [RLVECT_1.th10 hV VECTSP_1.zero_isReal (mem_elem hv) (Or.inl rfl), rls_hrz hV u (mem_elem (hL.2.1 u hu))]
    have hvL' : v ∈ L' := by
      refine (hL' v).mpr ⟨hv, STRUCT_0.zero V.toZeroStr, FUNCT_3.one, sub_zero_mem hV hL,
        VECTSP_1.one_isReal, ?_⟩
      rw [(rls_hax hV).2.2.2 v (mem_elem hv),
          (RLVECT_1.th4 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) (mem_elem hv)).2]
    have hL'ne : L' ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hvL')
    have hL'lc : RLSUB_1.isLinearlyClosed V L' := by
      refine ⟨fun x y hx hy => ?_, fun b x hb hx => ?_⟩
      · rcases ((hL' x).mp hx).2 with ⟨u1, a1, hu1, ha1, rfl⟩
        rcases ((hL' y).mp hy).2 with ⟨u2, a2, hu2, ha2, rfl⟩
        refine (hL' _).mpr ⟨add_mem hV ((hL' _).mp hx).1 ((hL' _).mp hy).1,
          ALGSTR_0.add V.toAddMagma u1 u2, a1 +ᶜ a2, sub_add_mem hV hL hu1 hu2,
          XREAL_0.add_isReal ha1 ha2, ?_⟩
        have hu1e := mem_elem (hL.2.1 u1 hu1)
        have hu2e := mem_elem (hL.2.1 u2 hu2)
        have hv1e := RLVECT_1.smul_isElement V ha1 (mem_elem hv)
        have hv2e := RLVECT_1.smul_isElement V ha2 (mem_elem hv)
        rw [(rls_hax hV).2.1 a1 a2 v ha1 ha2 (mem_elem hv),
            rls_hadd hV _ _ _ hu1e hv1e (ALGSTR_0.add_isElement V.toAddMagma hu2e hv2e),
            ← rls_hadd hV _ _ _ hv1e hu2e hv2e,
            rls_hab hV _ _ hv1e hu2e,
            rls_hadd hV _ _ _ hu2e hv1e hv2e,
            ← rls_hadd hV _ _ _ hu1e hu2e (ALGSTR_0.add_isElement V.toAddMagma hv1e hv2e)]
      · rcases ((hL' x).mp hx).2 with ⟨u1, a1, hu1, ha1, rfl⟩
        refine (hL' _).mpr ⟨smul_mem hV hb ((hL' _).mp hx).1,
          RLVECT_1.smul V b u1, b *ᶜ a1, sub_smul_mem hV hL hb hu1,
          XREAL_0.mul_isReal hb ha1, ?_⟩
        rw [(rls_hax hV).1 b _ _ hb (mem_elem (hL.2.1 u1 hu1))
              (RLVECT_1.smul_isElement V ha1 (mem_elem hv)),
            (rls_hax hV).2.2.1 b a1 v hb ha1 (mem_elem hv)]
    rcases RLSUB_1.th35 hV hL'sub hL'ne hL'lc with ⟨WL', hWL', hWL'car⟩
    have hL'inter : L' ∩ W.carrier = zeroSing := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, TARSKI.def1]
      constructor
      · rintro ⟨hxL', hxW⟩
        rcases ((hL' x).mp hxL').2 with ⟨u, a, hu, ha, hxEq⟩
        by_cases ha0 : a = (∅ : TarskiSet.{u})
        · rw [ha0, RLVECT_1.th10 hV VECTSP_1.zero_isReal (mem_elem hv) (Or.inl rfl), rls_hrz hV u (mem_elem (hL.2.1 u hu))] at hxEq
          have huW : u ∈ W.carrier := hxEq ▸ hxW
          have hum : u ∈ zeroSing := hLW ▸ (XBOOLE_0.def4 _ _ u).mpr ⟨hu, huW⟩
          rw [hxEq]; exact (TARSKI.def1 _ u).mp hum
        · -- a ≠ 0 gives v = a⁻¹ * (x - u) ∈ L + W, contradicting hvNot!
          have hai : XREAL_0.isReal (XCMPLX_0.inv a) := XREAL_0.inv_isReal ha
          have hav : RLVECT_1.smul V a v = ALGSTR_0.sub V.toAddLoopStr x u := by
            have h1 := congrArg (fun z => ALGSTR_0.sub V.toAddLoopStr z u) hxEq
            have hue := mem_elem (hL.2.1 u hu)
            have have1 := RLVECT_1.smul_isElement V ha (mem_elem hv)
            have h2 : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma u (RLVECT_1.smul V a v)) u =
                RLVECT_1.smul V a v := by
              rw [rls_hab hV u _ hue have1]
              change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (RLVECT_1.smul V a v) u)
                  (ALGSTR_0.neg V.toAddLoopStr u) = _
              rw [rls_hadd hV _ u _ have1 hue (ALGSTR_0.neg_isElement V.toAddLoopStr u),
                  (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hue).1,
                  rls_hrz hV _ have1]
            exact h2.symm.trans h1.symm
          have hvEq : v = ALGSTR_0.add V.toAddMagma
              (RLVECT_1.smul V (XCMPLX_0.inv a) (ALGSTR_0.neg V.toAddLoopStr u))
              (RLVECT_1.smul V (XCMPLX_0.inv a) x) := by
            have h1 : RLVECT_1.smul V (XCMPLX_0.inv a) (RLVECT_1.smul V a v) = v := by
              rw [← (rls_hax hV).2.2.1 (XCMPLX_0.inv a) a v hai ha (mem_elem hv),
                  XCMPLX_0.mul_comm (XREAL_0.real_isComplex hai) (XREAL_0.real_isComplex ha),
                  (XCMPLX_0.def7 (XREAL_0.real_isComplex ha)).1 ha0,
                  (rls_hax hV).2.2.2 v (mem_elem hv)]
            rw [← h1, hav]
            change RLVECT_1.smul V (XCMPLX_0.inv a)
                (ALGSTR_0.add V.toAddMagma x (ALGSTR_0.neg V.toAddLoopStr u)) = _
            rw [(rls_hax hV).1 (XCMPLX_0.inv a) x _ hai (mem_elem (hW.2.1 x hxW))
                  (ALGSTR_0.neg_isElement V.toAddLoopStr u),
                rls_hab hV _ _ (RLVECT_1.smul_isElement V hai (mem_elem (hW.2.1 x hxW)))
                  (RLVECT_1.smul_isElement V hai (ALGSTR_0.neg_isElement V.toAddLoopStr u))]
          have hvIn : v ∈ (subAdd hV hL hW).carrier :=
            (th1 hV hL hW).mpr ⟨_, _, sub_smul_mem hV hL hai (sub_neg_mem hV hL hu),
              sub_smul_mem hV hW hai hxW, hvEq⟩
          exact False.elim (hvNot hvIn)
      · intro hx0; rw [hx0]
        exact ⟨hLsubL' _ (sub_zero_mem hV hL), sub_zero_mem hV hW⟩
    have hL'X : L' ∈ X := (hX L').mpr ⟨Subspaces_mem.mpr ⟨WL', hWL', hWL'car.symm⟩, hL'inter⟩
    have hL'neq : L' ≠ L.carrier := fun heq =>
      hvNot (th2 hV hL hW (Or.inl (heq ▸ hvL')))
    exact hMax L' hL'X hL'neq hLsubL'
  exact ⟨L, hL, hAdd, hMeet⟩

/-- Mizar `RLSUB_2:34`: `V is_the_direct_sum_of W1, W2 → W2 is Linear_Compl of W1`. -/
theorem th34 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) : isLinearCompl hV h1 h2 :=
  ⟨(th5 hV h2 h1).trans hds.1, (th14 hV h2 h1).trans hds.2⟩

/-- Mizar `RLSUB_2:35`: `L is Linear_Compl of W → V is_the_direct_sum_of L, W ∧ V is_the_direct_sum_of W, L`. -/
theorem th35 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) :
    isTheDirectSumOf hV hL hW ∧ isTheDirectSumOf hV hW hL :=
  ⟨hlc, th34 hV hL hW hlc⟩

/-- Mizar `RLSUB_2:36`: `L is Linear_Compl of W → W + L = V ∧ L + W = V`. -/
theorem th36 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) :
    subAdd hV hW hL = V ∧ subAdd hV hL hW = V :=
  ⟨(th35 hV hW hL hlc).2.1, hlc.1⟩

/-- Mizar `RLSUB_2:37`: `L is Linear_Compl of W → W / L = (0).V ∧ L / W = (0).V`. -/
theorem th37 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) :
    subMeet hV hW hL = RLSUB_1.ZeroSubspace hV ∧ subMeet hV hL hW = RLSUB_1.ZeroSubspace hV :=
  ⟨(th35 hV hW hL hlc).2.2, hlc.2⟩

/-- Mizar `RLSUB_2:38`: direct sum is symmetric. -/
theorem th38 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) : isTheDirectSumOf hV h2 h1 :=
  th34 hV h1 h2 hds

/-- Mizar `RLSUB_2:39`: `V` is the direct sum of `(0).V` and `(Omega).V`. -/
theorem th39 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    isTheDirectSumOf hV (RLSUB_1.ZeroSubspace_isSubspace hV) (RLSUB_1.th25 hV) ∧
    isTheDirectSumOf hV (RLSUB_1.th25 hV) (RLSUB_1.ZeroSubspace_isSubspace hV) :=
  ⟨⟨(th10 hV).1, (th19 hV).1⟩, ⟨(th10 hV).2, (th19 hV).2⟩⟩

/-- Mizar `RLSUB_2:40`: `L is Linear_Compl of W → W is Linear_Compl of L`. -/
theorem th40 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) : isLinearCompl hV hL hW :=
  (th35 hV hW hL hlc).2

/-- Mizar `RLSUB_2:41`: `(0).V` and `(Omega).V` are linear complements of each other. -/
theorem th41 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    isLinearCompl hV (RLSUB_1.th25 hV) (RLSUB_1.ZeroSubspace_isSubspace hV) ∧
    isLinearCompl hV (RLSUB_1.ZeroSubspace_isSubspace hV) (RLSUB_1.th25 hV) :=
  th39 hV

/-- Mizar `RLSUB_2:42`: nonempty intersection of cosets of `W1` and `W2` is a coset of `W1 / W2`. -/
theorem th42 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    {C1 C2 : TarskiSet.{u}} (hC1 : RLSUB_1.isCoset V W1 C1) (hC2 : RLSUB_1.isCoset V W2 C2)
    (hmeets : C1 ∩ C2 ≠ (∅ : TarskiSet.{u})) :
    RLSUB_1.isCoset V (subMeet hV h1 h2) (C1 ∩ C2) := by
  rcases XBOOLE_0.th7 hmeets with ⟨v, hv⟩
  rcases (XBOOLE_0.def4 C1 C2 v).mp hv with ⟨hv1, hv2⟩
  have hvV : v ∈ V.carrier := by
    rcases hC1 with ⟨u1, _, rfl⟩
    exact RLSUB_1.coset_subset V u1 W1 v hv1
  have hC1eq : C1 = RLSUB_1.coset V v W1 := (RLSUB_1.th78 hV h1 hC1 (mem_elem hvV)).mp hv1
  have hC2eq : C2 = RLSUB_1.coset V v W2 := (RLSUB_1.th78 hV h2 hC2 (mem_elem hvV)).mp hv2
  refine ⟨v, mem_elem hvV, ?_⟩
  rw [hC1eq, hC2eq]
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, RLSUB_1.th63 hV h1 (mem_elem hvV),
      RLSUB_1.th63 hV h2 (mem_elem hvV),
      RLSUB_1.th63 hV (subMeet_isSubspace hV h1 h2) (mem_elem hvV)]
  constructor
  · rintro ⟨⟨w1, hw1, hx1⟩, ⟨w2, hw2, hx2⟩⟩
    have hw12 : w1 = w2 := RLVECT_1.th8 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV)
      (mem_elem hvV) (mem_elem (h1.2.1 w1 hw1)) (mem_elem (h2.2.1 w2 hw2)) (Or.inl (hx1.symm.trans hx2))
    exact ⟨w1, (th3 hV h1 h2).mpr ⟨hw1, hw12 ▸ hw2⟩, hx1⟩
  · rintro ⟨w, hw, hxw⟩
    rcases (th3 hV h1 h2).mp hw with ⟨hw1, hw2⟩
    exact ⟨⟨w, hw1, hxw⟩, ⟨w, hw2, hxw⟩⟩

/-- Mizar `RLSUB_2:43`: direct sum iff every coset of `W1` and coset of `W2` intersect in a singleton. -/
theorem th43 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    isTheDirectSumOf hV h1 h2 ↔
      ∀ C1 C2, RLSUB_1.isCoset V W1 C1 → RLSUB_1.isCoset V W2 C2 →
        ∃ v, v ∈ V.carrier ∧ C1 ∩ C2 = TARSKI.singleton v := by
  constructor
  · rintro ⟨hAdd, hMeet⟩ C1 C2 hC1 hC2
    rcases hC1 with ⟨u1, hu1e, rfl⟩
    rcases hC2 with ⟨u2, hu2e, rfl⟩
    have hu1 := elem_mem hV.1 hu1e
    have hu2 := elem_mem hV.1 hu2e
    have hdiff : ALGSTR_0.sub V.toAddLoopStr u2 u1 ∈ (subAdd hV h1 h2).carrier := by
      rw [hAdd]; exact sub_mem hV hu2 hu1
    rcases (th1 hV h1 h2).mp hdiff with ⟨w1, w2, hw1, hw2, hdeq⟩
    let v := ALGSTR_0.add V.toAddMagma u1 w1
    have hvV : v ∈ V.carrier := add_mem hV hu1 (h1.2.1 w1 hw1)
    have hv1 : v ∈ RLSUB_1.coset V u1 W1 :=
      (RLSUB_1.th63 hV h1 hu1e).mpr ⟨w1, hw1, rfl⟩
    have hv2 : v ∈ RLSUB_1.coset V u2 W2 := by
      rw [RLSUB_1.th63 hV h2 hu2e]
      refine ⟨ALGSTR_0.neg V.toAddLoopStr w2, sub_neg_mem hV h2 hw2, ?_⟩
      have hw1e := mem_elem (h1.2.1 w1 hw1)
      have hw2e := mem_elem (h2.2.1 w2 hw2)
      have hnw2 := ALGSTR_0.neg_isElement V.toAddLoopStr w2
      have hnu1 := ALGSTR_0.neg_isElement V.toAddLoopStr u1
      have h1' : ALGSTR_0.add V.toAddMagma u1 (ALGSTR_0.sub V.toAddLoopStr u2 u1) = u2 := by
        rw [rls_hab hV u1 _ hu1e (mem_elem (sub_mem hV hu2 hu1))]
        change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma u2 (ALGSTR_0.neg V.toAddLoopStr u1)) u1 = u2
        rw [rls_hadd hV u2 _ u1 hu2e hnu1 hu1e,
            (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hu1e).2, rls_hrz hV u2 hu2e]
      have h2' : u2 = ALGSTR_0.add V.toAddMagma v w2 := by
        rw [← h1', hdeq, ← rls_hadd hV u1 w1 w2 hu1e hw1e hw2e]
      rw [h2', rls_hadd hV v w2 _ (mem_elem hvV) hw2e hnw2,
          (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hw2e).1, rls_hrz hV v (mem_elem hvV)]
    refine ⟨v, hvV, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, TARSKI.def1]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hxv : ALGSTR_0.sub V.toAddLoopStr x v ∈ W1.carrier ∩ W2.carrier := by
        have h1' := (RLSUB_1.th78 hV h1 ⟨u1, hu1e, rfl⟩ (mem_elem hvV)).mp hv1
        have h2' := (RLSUB_1.th78 hV h2 ⟨u2, hu2e, rfl⟩ (mem_elem hvV)).mp hv2
        rcases (RLSUB_1.th63 hV h1 (mem_elem hvV)).mp (h1' ▸ hx1) with ⟨a1, ha1, rfl⟩
        rcases (RLSUB_1.th63 hV h2 (mem_elem hvV)).mp (h2' ▸ hx2) with ⟨a2, ha2, ha12⟩
        have hsub : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v a1) v = a1 := by
          rw [rls_hab hV v a1 (mem_elem hvV) (mem_elem (h1.2.1 a1 ha1))]
          change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma a1 v) (ALGSTR_0.neg V.toAddLoopStr v) = a1
          rw [rls_hadd hV a1 v _ (mem_elem (h1.2.1 a1 ha1)) (mem_elem hvV) (ALGSTR_0.neg_isElement V.toAddLoopStr v),
              (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) (mem_elem hvV)).1,
              rls_hrz hV a1 (mem_elem (h1.2.1 a1 ha1))]
        have heq12 : a1 = a2 := RLVECT_1.th8 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV)
          (mem_elem hvV) (mem_elem (h1.2.1 a1 ha1)) (mem_elem (h2.2.1 a2 ha2)) (Or.inl ha12)
        rw [hsub]; exact (XBOOLE_0.def4 _ _ a1).mpr ⟨ha1, heq12 ▸ ha2⟩
      have h0 : ALGSTR_0.sub V.toAddLoopStr x v = STRUCT_0.zero V.toZeroStr := by
        have hm : ALGSTR_0.sub V.toAddLoopStr x v ∈ (RLSUB_1.ZeroSubspace hV).carrier :=
          hMeet ▸ hxv
        exact (TARSKI.def1 _ _).mp hm
      exact VECTSP_1.th27 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV)
        (mem_elem ((RLSUB_1.coset_subset V u1 W1) x hx1)) (mem_elem hvV) h0
    · intro hxv; rw [hxv]; exact ⟨hv1, hv2⟩
  · intro hall
    have hAdd : subAdd hV h1 h2 = V := by
      apply RLSUB_1.th30 (subAdd_isSubspace hV h1 h2) (RLSUB_1.th25 hV)
      apply TARSKI.extensionality; intro u
      refine ⟨fun hu => (subAdd_isSubspace hV h1 h2).2.1 u hu, fun hu => ?_⟩
      rcases hall (RLSUB_1.coset V (STRUCT_0.zero V.toZeroStr) W1) (RLSUB_1.coset V u W2)
        ⟨STRUCT_0.zero V.toZeroStr, STRUCT_0.zero_isElement V.toZeroStr, rfl⟩
        ⟨u, mem_elem hu, rfl⟩ with ⟨v, _, hvEq⟩
      have hvm : v ∈ RLSUB_1.coset V (STRUCT_0.zero V.toZeroStr) W1 ∩ RLSUB_1.coset V u W2 :=
        hvEq.symm ▸ (TARSKI.def1 v v).mpr rfl
      rcases (XBOOLE_0.def4 _ _ v).mp hvm with ⟨hv1, hv2⟩
      rcases (RLSUB_1.th63 hV h1 (STRUCT_0.zero_isElement V.toZeroStr)).mp hv1 with ⟨w1, hw1, hvw1⟩
      rcases (RLSUB_1.th63 hV h2 (mem_elem hu)).mp hv2 with ⟨w2, hw2, hvw2⟩
      rw [(RLVECT_1.th4 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) (mem_elem (h1.2.1 w1 hw1))).2] at hvw1
      have huEq : u = ALGSTR_0.add V.toAddMagma w1 (ALGSTR_0.neg V.toAddLoopStr w2) := by
        have h1' : ALGSTR_0.add V.toAddMagma u w2 = w1 := hvw2.symm.trans hvw1
        have h2' := congrArg (fun z => ALGSTR_0.add V.toAddMagma z (ALGSTR_0.neg V.toAddLoopStr w2)) h1'
        rw [rls_hadd hV u w2 _ (mem_elem hu) (mem_elem (h2.2.1 w2 hw2)) (ALGSTR_0.neg_isElement V.toAddLoopStr w2),
            (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) (mem_elem (h2.2.1 w2 hw2))).1,
            rls_hrz hV u (mem_elem hu)] at h2'
        exact h2'
      exact (th1 hV h1 h2).mpr ⟨w1, ALGSTR_0.neg V.toAddLoopStr w2, hw1, sub_neg_mem hV h2 hw2, huEq⟩
    have hMeet : subMeet hV h1 h2 = RLSUB_1.ZeroSubspace hV := by
      apply RLSUB_1.th30 (subMeet_isSubspace hV h1 h2) (RLSUB_1.ZeroSubspace_isSubspace hV)
      have hC1 : RLSUB_1.coset V (STRUCT_0.zero V.toZeroStr) W1 = W1.carrier := RLSUB_1.th44 hV h1
      have hC2 : RLSUB_1.coset V (STRUCT_0.zero V.toZeroStr) W2 = W2.carrier := RLSUB_1.th44 hV h2
      rcases hall W1.carrier W2.carrier
        ⟨STRUCT_0.zero V.toZeroStr, STRUCT_0.zero_isElement V.toZeroStr, hC1.symm⟩
        ⟨STRUCT_0.zero V.toZeroStr, STRUCT_0.zero_isElement V.toZeroStr, hC2.symm⟩ with ⟨v, _, hvEq⟩
      have h0in : STRUCT_0.zero V.toZeroStr ∈ W1.carrier ∩ W2.carrier :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨sub_zero_mem hV h1, sub_zero_mem hV h2⟩
      rw [hvEq] at h0in
      have hv0 : STRUCT_0.zero V.toZeroStr = v := (TARSKI.def1 v _).mp h0in
      rw [subMeet_carrier, hvEq, ← hv0]; rfl
    exact ⟨hAdd, hMeet⟩

/-- Mizar `RLSUB_2:44`: `W1 + W2 = V ↔ ∀ v ∈ V, ∃ v1 ∈ W1, ∃ v2 ∈ W2, v = v1 + v2`. -/
theorem th44 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    subAdd hV h1 h2 = V ↔
      ∀ v, v ∈ V.carrier → ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧
        v = ALGSTR_0.add V.toAddMagma v1 v2 := by
  constructor
  · intro heq v hv
    exact (th1 hV h1 h2).mp (heq.symm ▸ hv)
  · intro hall
    apply RLSUB_1.th30 (subAdd_isSubspace hV h1 h2) (RLSUB_1.th25 hV)
    apply TARSKI.extensionality; intro v
    exact ⟨fun hv => (subAdd_isSubspace hV h1 h2).2.1 v hv, fun hv => (th1 hV h1 h2).mpr (hall v hv)⟩

/-- Mizar `RLSUB_2:45`: uniqueness of direct-sum decomposition. -/
theorem th45 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2)
    {v v1 v2 u1 u2 : TarskiSet.{u}}
    (hv1 : v1 ∈ W1.carrier) (hu1 : u1 ∈ W1.carrier)
    (hv2 : v2 ∈ W2.carrier) (hu2 : u2 ∈ W2.carrier)
    (heq1 : v = ALGSTR_0.add V.toAddMagma v1 v2)
    (heq2 : v = ALGSTR_0.add V.toAddMagma u1 u2) :
    v1 = u1 ∧ v2 = u2 := by
  have hv1e := mem_elem (h1.2.1 v1 hv1)
  have hu1e := mem_elem (h1.2.1 u1 hu1)
  have hv2e := mem_elem (h2.2.1 v2 hv2)
  have hu2e := mem_elem (h2.2.1 u2 hu2)
  have hsum : ALGSTR_0.add V.toAddMagma v1 v2 = ALGSTR_0.add V.toAddMagma u1 u2 := heq1.symm.trans heq2
  have hdiffEq : ALGSTR_0.sub V.toAddLoopStr v1 u1 = ALGSTR_0.sub V.toAddLoopStr u2 v2 := by
    have h1' := congrArg (fun z => ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u1)
      (ALGSTR_0.add V.toAddMagma z (ALGSTR_0.neg V.toAddLoopStr v2))) hsum
    have hnu1 := ALGSTR_0.neg_isElement V.toAddLoopStr u1
    have hnv2 := ALGSTR_0.neg_isElement V.toAddLoopStr v2
    have hL : ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u1)
        (ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 v2) (ALGSTR_0.neg V.toAddLoopStr v2)) =
        ALGSTR_0.sub V.toAddLoopStr v1 u1 := by
      rw [rls_hadd hV v1 v2 _ hv1e hv2e hnv2,
          (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hv2e).1,
          rls_hrz hV v1 hv1e, rls_hab hV _ v1 hnu1 hv1e]; rfl
    have hR : ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u1)
        (ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma u1 u2) (ALGSTR_0.neg V.toAddLoopStr v2)) =
        ALGSTR_0.sub V.toAddLoopStr u2 v2 := by
      rw [← rls_hadd hV _ _ _ hnu1 (ALGSTR_0.add_isElement V.toAddMagma hu1e hu2e) hnv2,
          ← rls_hadd hV _ u1 u2 hnu1 hu1e hu2e,
          (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hu1e).2,
          (RLVECT_1.th4 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hu2e).2]; rfl
    exact hL.symm.trans (h1'.trans hR)
  have hmem : ALGSTR_0.sub V.toAddLoopStr v1 u1 ∈ (subMeet hV h1 h2).carrier :=
    (th3 hV h1 h2).mpr ⟨sub_sub_mem hV h1 hv1 hu1, hdiffEq ▸ sub_sub_mem hV h2 hu2 hv2⟩
  rw [hds.2] at hmem
  have h0 : ALGSTR_0.sub V.toAddLoopStr v1 u1 = STRUCT_0.zero V.toZeroStr := (TARSKI.def1 _ _).mp hmem
  have hvu1 : v1 = u1 := VECTSP_1.th27 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hv1e hu1e h0
  have hvu2 : u2 = v2 := VECTSP_1.th27 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hu2e hv2e (hdiffEq ▸ h0)
  exact ⟨hvu1, hvu2.symm⟩

/-- Mizar `RLSUB_2:46`: `V = W1 + W2` + unique decomposition at one vector implies direct sum. -/
theorem th46 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hAdd : subAdd hV h1 h2 = V)
    (huniq : ∃ v, v ∈ V.carrier ∧ ∀ v1 v2 u1 u2,
      v1 ∈ W1.carrier → u1 ∈ W1.carrier → v2 ∈ W2.carrier → u2 ∈ W2.carrier →
      v = ALGSTR_0.add V.toAddMagma v1 v2 → v = ALGSTR_0.add V.toAddMagma u1 u2 →
      v1 = u1 ∧ v2 = u2) :
    isTheDirectSumOf hV h1 h2 := by
  refine ⟨hAdd, ?_⟩
  rcases huniq with ⟨v, hvV, hU⟩
  rcases (th44 hV h1 h2).mp hAdd v hvV with ⟨v1, v2, hv1, hv2, hveq⟩
  apply RLSUB_1.th30 (subMeet_isSubspace hV h1 h2) (RLSUB_1.ZeroSubspace_isSubspace hV)
  apply TARSKI.extensionality; intro x
  rw [th3, RLSUB_1.ZeroSubspace_carrier, TARSKI.def1]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hv1e := mem_elem (h1.2.1 v1 hv1)
    have hv2e := mem_elem (h2.2.1 v2 hv2)
    have hxe := mem_elem (h1.2.1 x hx1)
    have hnx := ALGSTR_0.neg_isElement V.toAddLoopStr x
    have hvEq2 : v = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 x)
        (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr x) v2) := by
      rw [hveq, rls_hadd hV v1 x _ hv1e hxe (ALGSTR_0.add_isElement V.toAddMagma hnx hv2e),
          ← rls_hadd hV x _ v2 hxe hnx hv2e,
          (RLVECT_1.th5 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hxe).1,
          (RLVECT_1.th4 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV) hv2e).2]
    have hv1eq := (hU v1 v2 (ALGSTR_0.add V.toAddMagma v1 x)
      (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr x) v2)
      hv1 (sub_add_mem hV h1 hv1 hx1) hv2 (sub_add_mem hV h2 (sub_neg_mem hV h2 hx2) hv2)
      hveq hvEq2).1
    have h1' : ALGSTR_0.add V.toAddMagma v1 x = ALGSTR_0.add V.toAddMagma v1 (STRUCT_0.zero V.toZeroStr) := by
      rw [rls_hrz hV v1 hv1e]; exact hv1eq.symm
    exact RLVECT_1.th8 (rls_hadd hV) (rls_hrz hV) (rls_hrc hV)
      hv1e hxe (STRUCT_0.zero_isElement V.toZeroStr) (Or.inl h1')
  · intro hx0; rw [hx0]; exact ⟨sub_zero_mem hV h1, sub_zero_mem hV h2⟩

theorem decomp_ex {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ∃ t, t ∈ ZFMISC_1.product V.carrier V.carrier ∧
      v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t) ∧
      XTUPLE_0.fst t ∈ W1.carrier ∧ XTUPLE_0.snd t ∈ W2.carrier := by
  rcases (th44 hV h1 h2).mp hds.1 v hv with ⟨v1, v2, hv1, hv2, hveq⟩
  refine ⟨TARSKI.pair v1 v2, (ZFMISC_1.def2 _ _ _).mpr ⟨v1, v2, h1.2.1 v1 hv1, h2.2.1 v2 hv2, rfl⟩, ?_⟩
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨hveq, hv1, hv2⟩

/-- Mizar `RLSUB_2:def 6`: direct-sum decomposition `v |-- (W1, W2)`. -/
noncomputable def decomp {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) (v : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if hv : v ∈ V.carrier then
    Classical.choose (decomp_ex hV h1 h2 hds hv)
  else
    TARSKI.pair (STRUCT_0.zero V.toZeroStr) (STRUCT_0.zero V.toZeroStr)

theorem decomp_spec {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    decomp hV h1 h2 hds v ∈ ZFMISC_1.product V.carrier V.carrier ∧
    v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst (decomp hV h1 h2 hds v))
          (XTUPLE_0.snd (decomp hV h1 h2 hds v)) ∧
    XTUPLE_0.fst (decomp hV h1 h2 hds v) ∈ W1.carrier ∧
    XTUPLE_0.snd (decomp hV h1 h2 hds v) ∈ W2.carrier := by
  classical
  unfold decomp; rw [dite_eq_left hv]
  exact Classical.choose_spec (decomp_ex hV h1 h2 hds hv)

theorem decomp_unique {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v t : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (ht : t ∈ ZFMISC_1.product V.carrier V.carrier)
    (hsum : v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t))
    (ht1 : XTUPLE_0.fst t ∈ W1.carrier) (ht2 : XTUPLE_0.snd t ∈ W2.carrier) :
    t = decomp hV h1 h2 hds v := by
  have hs := decomp_spec hV h1 h2 hds hv
  rcases (ZFMISC_1.def2 _ _ _).mp ht with ⟨a, b, _, _, rfl⟩
  rcases (ZFMISC_1.def2 _ _ _).mp hs.1 with ⟨c, d, _, _, hcd⟩
  rw [XTUPLE_0.fst_pair] at hsum ht1
  rw [XTUPLE_0.snd_pair] at hsum ht2
  have h1' : v = ALGSTR_0.add V.toAddMagma c d := by
    have h := hs.2.1; rw [hcd, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h; exact h
  have hc : c ∈ W1.carrier := by have h := hs.2.2.1; rw [hcd, XTUPLE_0.fst_pair] at h; exact h
  have hd : d ∈ W2.carrier := by have h := hs.2.2.2; rw [hcd, XTUPLE_0.snd_pair] at h; exact h
  rcases th45 hV h1 h2 hds ht1 hc ht2 hd hsum h1' with ⟨rfl, rfl⟩
  exact hcd.symm

/-- Mizar `RLSUB_2:47`: `(v |-- (W1, W2))`1 = (v |-- (W2, W1))`2`. -/
theorem th47 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hV h1 h2 hds v) = XTUPLE_0.snd (decomp hV h2 h1 (th38 hV h1 h2 hds) v) := by
  have hs1 := decomp_spec hV h1 h2 hds hv
  have hs2 := decomp_spec hV h2 h1 (th38 hV h1 h2 hds) hv
  have heq2 : v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.snd (decomp hV h2 h1 (th38 hV h1 h2 hds) v))
      (XTUPLE_0.fst (decomp hV h2 h1 (th38 hV h1 h2 hds) v)) :=
    hs2.2.1.trans (rls_hab hV _ _ (mem_elem (h2.2.1 _ hs2.2.2.1)) (mem_elem (h1.2.1 _ hs2.2.2.2)))
  exact (th45 hV h1 h2 hds hs1.2.2.1 hs2.2.2.2 hs1.2.2.2 hs2.2.2.1 hs1.2.1 heq2).1

/-- Mizar `RLSUB_2:48`: `(v |-- (W1, W2))`2 = (v |-- (W2, W1))`1`. -/
theorem th48 {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V)
    (hds : isTheDirectSumOf hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.snd (decomp hV h1 h2 hds v) = XTUPLE_0.fst (decomp hV h2 h1 (th38 hV h1 h2 hds) v) :=
  (th47 hV h2 h1 (th38 hV h1 h2 hds) hv).symm

/-- Mizar `RLSUB_2:49`: uniqueness of `v |-- (W, L)` for a linear complement `L`. -/
theorem th49 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v t : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (ht : t ∈ ZFMISC_1.product V.carrier V.carrier)
    (hsum : ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t) = v)
    (ht1 : XTUPLE_0.fst t ∈ W.carrier) (ht2 : XTUPLE_0.snd t ∈ L.carrier) :
    t = decomp hV hW hL (th35 hV hW hL hlc).2 v :=
  decomp_unique hV hW hL (th35 hV hW hL hlc).2 hv ht hsum.symm ht1 ht2

/-- Mizar `RLSUB_2:50`: `(v |-- (W, L))`1 + (v |-- (W, L))`2 = v`. -/
theorem th50 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst (decomp hV hW hL (th35 hV hW hL hlc).2 v))
      (XTUPLE_0.snd (decomp hV hW hL (th35 hV hW hL hlc).2 v)) = v :=
  (decomp_spec hV hW hL (th35 hV hW hL hlc).2 hv).2.1.symm

/-- Mizar `RLSUB_2:51`: `(v |-- (W, L))`1 ∈ W ∧ (v |-- (W, L))`2 ∈ L`. -/
theorem th51 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hV hW hL (th35 hV hW hL hlc).2 v) ∈ W.carrier ∧
    XTUPLE_0.snd (decomp hV hW hL (th35 hV hW hL hlc).2 v) ∈ L.carrier :=
  (decomp_spec hV hW hL (th35 hV hW hL hlc).2 hv).2.2

/-- Mizar `RLSUB_2:52`: `(v |-- (W, L))`1 = (v |-- (L, W))`2`. -/
theorem th52 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hV hW hL (th35 hV hW hL hlc).2 v) =
      XTUPLE_0.snd (decomp hV hL hW hlc v) :=
  th47 hV hW hL (th35 hV hW hL hlc).2 hv

/-- Mizar `RLSUB_2:53`: `(v |-- (W, L))`2 = (v |-- (L, W))`1`. -/
theorem th53 {V W L : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V) (hL : RLSUB_1.isSubspace L V)
    (hlc : isLinearCompl hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.snd (decomp hV hW hL (th35 hV hW hL hlc).2 v) =
      XTUPLE_0.fst (decomp hV hL hW hlc v) :=
  th48 hV hW hL (th35 hV hW hL hlc).2 hv

-- ============================================================================
-- Section 3: Lattice of Subspaces (Def7 - Def8 & Th54 - Th65)
-- ============================================================================

theorem SubJoin_ex {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f (Subspaces V) ∧
      ∀ W1 W2, (h1 : RLSUB_1.isSubspace W1 V) → (h2 : RLSUB_1.isSubspace W2 V) →
        BINOP_1.apply2 f W1.carrier W2.carrier = (subAdd hV h1 h2).carrier := by
  classical
  let F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun A1 A2 =>
    if h : A1 ∈ Subspaces V ∧ A2 ∈ Subspaces V then
      let h1 := Subspaces_mem.mp h.1
      let h2 := Subspaces_mem.mp h.2
      (subAdd hV (Classical.choose_spec h1).1 (Classical.choose_spec h2).1).carrier
    else
      V.carrier
  have hFmem : ∀ p, p ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) →
      F (XTUPLE_0.fst p) (XTUPLE_0.snd p) ∈ Subspaces V := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨A1, A2, hA1, hA2, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    dsimp only [F]; rw [dite_eq_left ⟨hA1, hA2⟩]
    exact Subspaces_mem.mpr ⟨_, subAdd_isSubspace hV _ _, rfl⟩
  have hSne : Subspaces V ≠ (∅ : TarskiSet.{u}) := fun h => by have h0 : Subspaces V = (∅ : TarskiSet.{u}) := h; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ th33 hV)
  have hPne : ZFMISC_1.product (Subspaces V) (Subspaces V) ≠ (∅ : TarskiSet.{u}) := by
    have hm : TARSKI.pair V.carrier V.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨V.carrier, V.carrier, (th33 hV), (th33 hV), rfl⟩
    intro h; rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  rcases FUNCT_2.sch_LambdaD (ZFMISC_1.product (Subspaces V) (Subspaces V)) (Subspaces V)
      hPne hSne (fun p => F (XTUPLE_0.fst p) (XTUPLE_0.snd p)) hFmem with ⟨f, hf, hval⟩
  refine ⟨f, hf, fun W1 W2 h1 h2 => ?_⟩
  have hA1 : W1.carrier ∈ Subspaces V := Subspaces_mem.mpr ⟨W1, h1, rfl⟩
  have hA2 : W2.carrier ∈ Subspaces V := Subspaces_mem.mpr ⟨W2, h2, rfl⟩
  have hp : TARSKI.pair W1.carrier W2.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨W1.carrier, W2.carrier, hA1, hA2, rfl⟩
  change FUNCT_1.apply f (TARSKI.pair W1.carrier W2.carrier) = _
  rw [hval _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  dsimp only [F]; rw [dite_eq_left ⟨hA1, hA2⟩]
  have hW1eq : Classical.choose (Subspaces_mem.mp hA1) = W1 :=
    RLSUB_1.th30 (Classical.choose_spec (Subspaces_mem.mp hA1)).1 h1
      (Classical.choose_spec (Subspaces_mem.mp hA1)).2
  have hW2eq : Classical.choose (Subspaces_mem.mp hA2) = W2 :=
    RLSUB_1.th30 (Classical.choose_spec (Subspaces_mem.mp hA2)).1 h2
      (Classical.choose_spec (Subspaces_mem.mp hA2)).2
  apply TARSKI.extensionality; intro x
  rw [th1, th1, (Classical.choose_spec (Subspaces_mem.mp hA1)).2,
      (Classical.choose_spec (Subspaces_mem.mp hA2)).2]

/-- Mizar `RLSUB_2:def 7`: `SubJoin(V) : BinOp of Subspaces(V)`. -/
noncomputable def SubJoin {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    TarskiSet.{u} :=
  Classical.choose (SubJoin_ex hV)

theorem SubJoin_isBinOp {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    BINOP_1.isBinOp (SubJoin hV) (Subspaces V) :=
  (Classical.choose_spec (SubJoin_ex hV)).1

theorem SubJoin_apply {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    BINOP_1.apply2 (SubJoin hV) W1.carrier W2.carrier = (subAdd hV h1 h2).carrier :=
  (Classical.choose_spec (SubJoin_ex hV)).2 W1 W2 h1 h2

theorem SubMeet_ex {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f (Subspaces V) ∧
      ∀ W1 W2, (h1 : RLSUB_1.isSubspace W1 V) → (h2 : RLSUB_1.isSubspace W2 V) →
        BINOP_1.apply2 f W1.carrier W2.carrier = (subMeet hV h1 h2).carrier := by
  have hFmem : ∀ p, p ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) →
      XTUPLE_0.fst p ∩ XTUPLE_0.snd p ∈ Subspaces V := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨A1, A2, hA1, hA2, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    rcases Subspaces_mem.mp hA1 with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hA2 with ⟨W2, h2, rfl⟩
    exact Subspaces_mem.mpr ⟨subMeet hV h1 h2, subMeet_isSubspace hV h1 h2, rfl⟩
  have hSne : Subspaces V ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ th33 hV)
  have hPne : ZFMISC_1.product (Subspaces V) (Subspaces V) ≠ (∅ : TarskiSet.{u}) := by
    have hm : TARSKI.pair V.carrier V.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨V.carrier, V.carrier, (th33 hV), (th33 hV), rfl⟩
    intro h; rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  rcases FUNCT_2.sch_LambdaD (ZFMISC_1.product (Subspaces V) (Subspaces V)) (Subspaces V)
      hPne hSne (fun p => XTUPLE_0.fst p ∩ XTUPLE_0.snd p) hFmem with ⟨f, hf, hval⟩
  refine ⟨f, hf, fun W1 W2 h1 h2 => ?_⟩
  have hp : TARSKI.pair W1.carrier W2.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨W1.carrier, W2.carrier,
      Subspaces_mem.mpr ⟨W1, h1, rfl⟩, Subspaces_mem.mpr ⟨W2, h2, rfl⟩, rfl⟩
  change FUNCT_1.apply f (TARSKI.pair W1.carrier W2.carrier) = _
  rw [hval _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; rfl

/-- Mizar `RLSUB_2:def 8`: `SubMeet(V) : BinOp of Subspaces(V)`. -/
noncomputable def SubMeet {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    TarskiSet.{u} :=
  Classical.choose (SubMeet_ex hV)

theorem SubMeet_isBinOp {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    BINOP_1.isBinOp (SubMeet hV) (Subspaces V) :=
  (Classical.choose_spec (SubMeet_ex hV)).1

theorem SubMeet_apply {V W1 W2 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V) (h2 : RLSUB_1.isSubspace W2 V) :
    BINOP_1.apply2 (SubMeet hV) W1.carrier W2.carrier = (subMeet hV h1 h2).carrier :=
  (Classical.choose_spec (SubMeet_ex hV)).2 W1 W2 h1 h2

/-- The subspace lattice `LattStr (# Subspaces(V), SubJoin(V), SubMeet(V) #)`. -/
noncomputable def SubspaceLattice {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    LATTICES.LattStr.{u} :=
  { carrier := Subspaces V
    L_join := SubJoin hV
    hJoin := SubJoin_isBinOp hV
    L_meet := SubMeet hV
    hMeet := SubMeet_isBinOp hV }

/-- Mizar `RLSUB_2:54`: `SubspaceLattice V` is a Lattice. -/
theorem th54 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    LATTICES.isLattice (SubspaceLattice hV) := by
  refine ⟨fun h => by have h0 : Subspaces V = (∅ : TarskiSet.{u}) := h; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ th33 hV), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubJoin hV) W1.carrier W2.carrier =
           BINOP_1.apply2 (SubJoin hV) W2.carrier W1.carrier
    rw [SubJoin_apply hV h1 h2, SubJoin_apply hV h2 h1, th5 hV h1 h2]
  · intro a b c ha hb hc
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    rcases Subspaces_mem.mp hc with ⟨W3, h3, rfl⟩
    change BINOP_1.apply2 (SubJoin hV) W1.carrier (BINOP_1.apply2 (SubJoin hV) W2.carrier W3.carrier) =
           BINOP_1.apply2 (SubJoin hV) (BINOP_1.apply2 (SubJoin hV) W1.carrier W2.carrier) W3.carrier
    rw [SubJoin_apply hV h2 h3, SubJoin_apply hV h1 (subAdd_isSubspace hV h2 h3),
        SubJoin_apply hV h1 h2, SubJoin_apply hV (subAdd_isSubspace hV h1 h2) h3, th6 hV h1 h2 h3]
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubJoin hV) (BINOP_1.apply2 (SubMeet hV) W1.carrier W2.carrier) W2.carrier = W2.carrier
    rw [SubMeet_apply hV h1 h2, SubJoin_apply hV (subMeet_isSubspace hV h1 h2) h2, th23 hV h1 h2]
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubMeet hV) W1.carrier W2.carrier =
           BINOP_1.apply2 (SubMeet hV) W2.carrier W1.carrier
    rw [SubMeet_apply hV h1 h2, SubMeet_apply hV h2 h1, th14 hV h1 h2]
  · intro a b c ha hb hc
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    rcases Subspaces_mem.mp hc with ⟨W3, h3, rfl⟩
    change BINOP_1.apply2 (SubMeet hV) W1.carrier (BINOP_1.apply2 (SubMeet hV) W2.carrier W3.carrier) =
           BINOP_1.apply2 (SubMeet hV) (BINOP_1.apply2 (SubMeet hV) W1.carrier W2.carrier) W3.carrier
    rw [SubMeet_apply hV h2 h3, SubMeet_apply hV h1 (subMeet_isSubspace hV h2 h3),
        SubMeet_apply hV h1 h2, SubMeet_apply hV (subMeet_isSubspace hV h1 h2) h3, th15 hV h1 h2 h3]
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubMeet hV) W1.carrier (BINOP_1.apply2 (SubJoin hV) W1.carrier W2.carrier) = W1.carrier
    rw [SubJoin_apply hV h1 h2, SubMeet_apply hV h1 (subAdd_isSubspace hV h1 h2), th24 hV h1 h2]

/-- Mizar `RLSUB_2:55`: `SubspaceLattice V` is lower-bounded (bottom = `(0).V`). -/
theorem th55 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    LATTICES.isLowerBounded (SubspaceLattice hV).toMeetSemiLattStr := by
  refine ⟨(RLSUB_1.ZeroSubspace hV).carrier,
          Subspaces_mem.mpr ⟨RLSUB_1.ZeroSubspace hV, RLSUB_1.ZeroSubspace_isSubspace hV, rfl⟩,
          fun a ha => ?_⟩
  rcases Subspaces_mem.mp ha with ⟨W, hW, rfl⟩
  change BINOP_1.apply2 (SubMeet hV) (RLSUB_1.ZeroSubspace hV).carrier W.carrier = _ ∧
         BINOP_1.apply2 (SubMeet hV) W.carrier (RLSUB_1.ZeroSubspace hV).carrier = _
  rw [SubMeet_apply hV (RLSUB_1.ZeroSubspace_isSubspace hV) hW,
      SubMeet_apply hV hW (RLSUB_1.ZeroSubspace_isSubspace hV),
      (th18 hV hW).1, (th18 hV hW).2]
  exact ⟨rfl, rfl⟩

/-- Mizar `RLSUB_2:56`: `SubspaceLattice V` is upper-bounded (top = `(Omega).V`). -/
theorem th56 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    LATTICES.isUpperBounded (SubspaceLattice hV).toJoinSemiLattStr := by
  refine ⟨V.carrier, (th33 hV), fun a ha => ?_⟩
  rcases Subspaces_mem.mp ha with ⟨W, hW, rfl⟩
  change BINOP_1.apply2 (SubJoin hV) V.carrier W.carrier = V.carrier ∧
         BINOP_1.apply2 (SubJoin hV) W.carrier V.carrier = V.carrier
  rw [SubJoin_apply hV (RLSUB_1.th25 hV) hW, SubJoin_apply hV hW (RLSUB_1.th25 hV),
      (th11 hV hW).1, (th11 hV hW).2]
  exact ⟨rfl, rfl⟩

/-- Mizar `RLSUB_2:57`: `SubspaceLattice V` is a bounded (01) lattice. -/
theorem th57 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    LATTICES.isLattice (SubspaceLattice hV) ∧ LATTICES.isBounded (SubspaceLattice hV) :=
  ⟨th54 hV, th55 hV, th56 hV⟩

/-- Mizar `RLSUB_2:58`: `SubspaceLattice V` is modular. -/
theorem th58 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    LATTICES.isModular (SubspaceLattice hV) := by
  intro a b c ha hb hc hac
  rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
  rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
  rcases Subspaces_mem.mp hc with ⟨W3, h3, rfl⟩
  change BINOP_1.apply2 (SubJoin hV) W1.carrier W3.carrier = W3.carrier at hac
  rw [SubJoin_apply hV h1 h3] at hac
  have h13 : RLSUB_1.isSubspace W1 W3 :=
    (th8 hV h1 h3).mpr (RLSUB_1.th30 (subAdd_isSubspace hV h1 h3) h3 hac)
  change BINOP_1.apply2 (SubJoin hV) W1.carrier (BINOP_1.apply2 (SubMeet hV) W2.carrier W3.carrier) =
         BINOP_1.apply2 (SubMeet hV) (BINOP_1.apply2 (SubJoin hV) W1.carrier W2.carrier) W3.carrier
  rw [SubMeet_apply hV h2 h3, SubJoin_apply hV h1 (subMeet_isSubspace hV h2 h3),
      SubJoin_apply hV h1 h2, SubMeet_apply hV (subAdd_isSubspace hV h1 h2) h3,
      th29 hV h1 h2 h3 h13]

/-- Mizar `RLSUB_2:59`: `SubspaceLattice V` is complemented. -/
theorem th59 {V : RLVECT_1.RLSStruct.{u}} (hV : RLVECT_1.isRealLinearSpace V) :
    LATTICES.isComplemented (SubspaceLattice hV) := by
  intro b hb
  rcases Subspaces_mem.mp hb with ⟨W, hW, rfl⟩
  rcases exists_linear_compl hV hW with ⟨L, hL, hlc⟩
  have hBot : LATTICES.Bottom (SubspaceLattice hV).toMeetSemiLattStr = (RLSUB_1.ZeroSubspace hV).carrier := by
    apply (LATTICES.Bottom_unique (th55 hV)
      (Subspaces_mem.mpr ⟨RLSUB_1.ZeroSubspace hV, RLSUB_1.ZeroSubspace_isSubspace hV, rfl⟩)
      (fun a ha => ?_)).symm
    rcases Subspaces_mem.mp ha with ⟨W', hW', rfl⟩
    change BINOP_1.apply2 (SubMeet hV) (RLSUB_1.ZeroSubspace hV).carrier W'.carrier = _ ∧
           BINOP_1.apply2 (SubMeet hV) W'.carrier (RLSUB_1.ZeroSubspace hV).carrier = _
    rw [SubMeet_apply hV (RLSUB_1.ZeroSubspace_isSubspace hV) hW',
        SubMeet_apply hV hW' (RLSUB_1.ZeroSubspace_isSubspace hV),
        (th18 hV hW').1, (th18 hV hW').2]
    exact ⟨rfl, rfl⟩
  have hTop : LATTICES.Top (SubspaceLattice hV).toJoinSemiLattStr = V.carrier := by
    apply (LATTICES.Top_unique (th56 hV) (th33 hV) (fun a ha => ?_)).symm
    rcases Subspaces_mem.mp ha with ⟨W', hW', rfl⟩
    change BINOP_1.apply2 (SubJoin hV) V.carrier W'.carrier = V.carrier ∧
           BINOP_1.apply2 (SubJoin hV) W'.carrier V.carrier = V.carrier
    rw [SubJoin_apply hV (RLSUB_1.th25 hV) hW', SubJoin_apply hV hW' (RLSUB_1.th25 hV),
        (th11 hV hW').1, (th11 hV hW').2]
    exact ⟨rfl, rfl⟩
  refine ⟨L.carrier, Subspaces_mem.mpr ⟨L, hL, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change BINOP_1.apply2 (SubJoin hV) L.carrier W.carrier = _
    rw [SubJoin_apply hV hL hW, hlc.1, hTop]
  · change BINOP_1.apply2 (SubJoin hV) W.carrier L.carrier = _
    rw [SubJoin_apply hV hW hL, (th36 hV hW hL hlc).1, hTop]
  · change BINOP_1.apply2 (SubMeet hV) L.carrier W.carrier = _
    rw [SubMeet_apply hV hL hW, hlc.2, hBot]
  · change BINOP_1.apply2 (SubMeet hV) W.carrier L.carrier = _
    rw [SubMeet_apply hV hW hL, (th37 hV hW hL hlc).1, hBot]

/-- Mizar `RLSUB_2:60`: `W1 ⊆ W2 → W1 / W3 ⊆ W2 / W3`. -/
theorem th60 {V W1 W2 W3 : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (h1 : RLSUB_1.isSubspace W1 V)
    (h2 : RLSUB_1.isSubspace W2 V) (h3 : RLSUB_1.isSubspace W3 V)
    (h12 : RLSUB_1.isSubspace W1 W2) :
    RLSUB_1.isSubspace (subMeet hV h1 h3) (subMeet hV h2 h3) := by
  apply RLSUB_1.th28 (subMeet_isSubspace hV h1 h3) (subMeet_isSubspace hV h2 h3)
  intro x hx
  rcases (th3 hV h1 h3).mp hx with ⟨hx1, hx3⟩
  exact (th3 hV h2 h3).mpr ⟨h12.2.1 x hx1, hx3⟩

/-- Mizar `RLSUB_2:61`: `v = v1 + v2 ↔ v1 = v - v2` in an `AddGroup`. -/
theorem th61 {V : ALGSTR_0.AddLoopStr.{u}}
    (hadd : RLVECT_1.isAddAssociative V.toAddMagma)
    (hrz : RLVECT_1.isRightZeroed V)
    (hrc : ALGSTR_0.isRightComplementable V)
    {v v1 v2 : TarskiSet.{u}}
    (hv : STRUCT_0.isElement v V.toOneSorted)
    (hv1 : STRUCT_0.isElement v1 V.toOneSorted)
    (hv2 : STRUCT_0.isElement v2 V.toOneSorted) :
    v = ALGSTR_0.add V.toAddMagma v1 v2 ↔ v1 = ALGSTR_0.sub V v v2 := by
  have hnv2 := ALGSTR_0.neg_isElement V v2
  constructor
  · intro heq; rw [heq]
    change v1 = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 v2) (ALGSTR_0.neg V v2)
    rw [hadd v1 v2 _ hv1 hv2 hnv2, (RLVECT_1.th5 hadd hrz hrc hv2).1, hrz v1 hv1]
  · intro heq; rw [heq]
    change v = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V v2)) v2
    rw [hadd v _ v2 hv hnv2 hv2, (RLVECT_1.th5 hadd hrz hrc hv2).2, hrz v hv]

/-- Mizar `RLSUB_2:62`: `(∀ v ∈ V, v ∈ W) → W = V`. -/
theorem th62 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V)
    (hall : ∀ v, v ∈ V.carrier → v ∈ W.carrier) : W = V :=
  RLSUB_1.th30 hW (RLSUB_1.th25 hV) (TARSKI.extensionality (fun x => ⟨hW.2.1 x, hall x⟩))

/-- Mizar `RLSUB_2:63`: for every vector `v ∈ V`, there exists a coset `C` of `W` with `v ∈ C`. -/
theorem th63 {V W : RLVECT_1.RLSStruct.{u}}
    (hV : RLVECT_1.isRealLinearSpace V) (hW : RLSUB_1.isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ∃ C, RLSUB_1.isCoset V W C ∧ v ∈ C :=
  ⟨RLSUB_1.coset V v W, ⟨v, mem_elem hv, rfl⟩,
   (RLSUB_1.th63 hV hW (mem_elem hv)).mpr
     ⟨STRUCT_0.zero V.toZeroStr, sub_zero_mem hV hW, (rls_hrz hV v (mem_elem hv)).symm⟩⟩

/-- Mizar `RLSUB_2:64`: `(∀ a, a / b = b) → b = Bottom L`. -/
theorem th64 {L : LATTICES.LattStr.{u}} (hlat : LATTICES.isLattice L)
    (hlb : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {b : TarskiSet.{u}} (hb : b ∈ L.carrier)
    (hall : ∀ a, a ∈ L.carrier → LATTICES.meet L.toMeetSemiLattStr a b = b) :
    b = LATTICES.Bottom L.toMeetSemiLattStr := by
  apply LATTICES.Bottom_unique hlb hb
  intro a ha
  exact ⟨(hlat.2.2.2.2.1 b a hb ha).trans (hall a ha), hall a ha⟩

/-- Mizar `RLSUB_2:65`: `(∀ a, a / b = b) → b = Top L`. -/
theorem th65 {L : LATTICES.LattStr.{u}} (hlat : LATTICES.isLattice L)
    (hub : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {b : TarskiSet.{u}} (hb : b ∈ L.carrier)
    (hall : ∀ a, a ∈ L.carrier → LATTICES.join L.toJoinSemiLattStr a b = b) :
    b = LATTICES.Top L.toJoinSemiLattStr := by
  apply LATTICES.Top_unique hub hb
  intro a ha
  exact ⟨(hlat.2.1 b a hb ha).trans (hall a ha), hall a ha⟩

end RLSUB_2
