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
public import MizarCCL.ORDINAL1
public import MizarCCL.BINOP_1
public import MizarCCL.ORDERS_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.LATTICES
public import MizarCCL.RLVECT_1
public import MizarCCL.GROUP_1
public import MizarCCL.VECTSP_1
public import MizarCCL.VECTSP_4

@[expose] public section

namespace VECTSP_5

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

private theorem add_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {x y : TarskiSet.{u}}
    (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.add_isElement V.toAddMagma (mem_elem hx) (mem_elem hy))

private theorem neg_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {x : TarskiSet.{u}} (_hx : x ∈ V.carrier) :
    ALGSTR_0.neg V.toAddLoopStr x ∈ V.carrier :=
  elem_mem hV.1 (ALGSTR_0.neg_isElement V.toAddLoopStr x)

private theorem sub_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {x y : TarskiSet.{u}}
    (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.sub V.toAddLoopStr x y ∈ V.carrier :=
  add_mem hV hx (neg_mem hV hy)

private theorem smul_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) {a x : TarskiSet.{u}}
    (ha : a ∈ F.carrier) (hx : x ∈ V.carrier) :
    VECTSP_1.smul V a x ∈ V.carrier :=
  elem_mem hV.1 (VECTSP_1.smul_isElement V hF.1 hV.1 (mem_elem ha) (mem_elem hx))

private theorem zero_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : STRUCT_0.zero V.toZeroStr ∈ V.carrier :=
  elem_mem hV.1 V.zeroF_elem

private theorem zeroF_mem {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_4.isRing F) :
    STRUCT_0.zero F.toZeroStr ∈ F.carrier :=
  elem_mem hF.1 F.zeroF_elem

private theorem oneF_mem {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_4.isRing F) :
    STRUCT_0.one F.toOneStr ∈ F.carrier :=
  elem_mem hF.1 F.oneF_elem

private theorem addF_mem {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_4.isRing F)
    {a b : TarskiSet.{u}} (ha : a ∈ F.carrier) (hb : b ∈ F.carrier) :
    ALGSTR_0.add F.toAddMagma a b ∈ F.carrier :=
  elem_mem hF.1 (ALGSTR_0.add_isElement F.toAddMagma (mem_elem ha) (mem_elem hb))

private theorem mulF_mem {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_4.isRing F)
    {a b : TarskiSet.{u}} (ha : a ∈ F.carrier) (hb : b ∈ F.carrier) :
    ALGSTR_0.mul F.toMultMagma a b ∈ F.carrier :=
  elem_mem hF.1 (ALGSTR_0.mul_isElement F.toMultMagma (mem_elem ha) (mem_elem hb))

private theorem sub_zero_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (_hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V) :
    STRUCT_0.zero V.toZeroStr ∈ W.carrier :=
  VECTSP_4.th17 hW

private theorem sub_add_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V)
    {x y : TarskiSet.{u}} (hx : x ∈ W.carrier) (hy : y ∈ W.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ W.carrier :=
  VECTSP_4.th20 hV.1 hW hx hy

private theorem sub_smul_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V)
    {a x : TarskiSet.{u}} (ha : a ∈ F.carrier) (hx : x ∈ W.carrier) :
    VECTSP_1.smul V a x ∈ W.carrier :=
  VECTSP_4.th21 hF.1 hV.1 hW ha hx

private theorem sub_neg_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V)
    {x : TarskiSet.{u}} (hx : x ∈ W.carrier) :
    ALGSTR_0.neg V.toAddLoopStr x ∈ W.carrier :=
  VECTSP_4.th22 hV hW hx

private theorem sub_sub_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V)
    {x y : TarskiSet.{u}} (hx : x ∈ W.carrier) (hy : y ∈ W.carrier) :
    ALGSTR_0.sub V.toAddLoopStr x y ∈ W.carrier :=
  VECTSP_4.th23 hV hW hx hy

private theorem v_hab {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : RLVECT_1.isAbelian V.toAddMagma := hV.2.1

private theorem v_hadd {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : RLVECT_1.isAddAssociative V.toAddMagma := hV.2.2.1

private theorem v_hrz {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : RLVECT_1.isRightZeroed V.toAddLoopStr := hV.2.2.2.1

private theorem v_hrc {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : ALGSTR_0.isRightComplementable V.toAddLoopStr := hV.2.2.2.2.1

private theorem v_hvd {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : VECTSP_1.isVectorDistributive V := hV.2.2.2.2.2.1

private theorem v_hsd {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : VECTSP_1.isScalarDistributive V := hV.2.2.2.2.2.2.1

private theorem v_hsa {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : VECTSP_1.isScalarAssociative V := hV.2.2.2.2.2.2.2.1

private theorem v_hsu {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : VECTSP_1.isScalarUnital V := hV.2.2.2.2.2.2.2.2

private theorem zero_smul {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    VECTSP_1.smul V (STRUCT_0.zero F.toZeroStr) v = STRUCT_0.zero V.toZeroStr := by
  have h0F : STRUCT_0.zero F.toZeroStr ∈ F.carrier := zeroF_mem hF
  have h00 : ALGSTR_0.add F.toAddMagma (STRUCT_0.zero F.toZeroStr) (STRUCT_0.zero F.toZeroStr) =
      STRUCT_0.zero F.toZeroStr :=
    hF.2.2.1 (STRUCT_0.zero F.toZeroStr) (mem_elem h0F)
  have hsd := v_hsd hV (STRUCT_0.zero F.toZeroStr) (STRUCT_0.zero F.toZeroStr) v
    (mem_elem h0F) (mem_elem h0F) (mem_elem hv)
  rw [h00] at hsd
  have h0v : VECTSP_1.smul V (STRUCT_0.zero F.toZeroStr) v ∈ V.carrier := smul_mem hF hV h0F hv
  have h1 : ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V (STRUCT_0.zero F.toZeroStr) v)
      (VECTSP_1.smul V (STRUCT_0.zero F.toZeroStr) v) =
      ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V (STRUCT_0.zero F.toZeroStr) v)
      (STRUCT_0.zero V.toZeroStr) := by
    rw [← hsd, v_hrz hV _ (mem_elem h0v)]
  exact RLVECT_1.th8 (v_hadd hV) (v_hrz hV) (v_hrc hV) (mem_elem h0v) (mem_elem h0v)
    (mem_elem (zero_mem hV)) (Or.inl h1)

-- ============================================================================
-- Section 1: Sum and Intersection of Subspaces (Def1 - Def2 & Th1 - Th35)
-- ============================================================================

/-- Carrier `{ v + u | v ∈ W1, u ∈ W2 }` for subspace sum `W1 + W2`. -/
noncomputable def sumCarrier {F : ALGSTR_0.DoubleLoopStr.{u}}
    (V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2))

theorem sumCarrier_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    {x : TarskiSet.{u}} :
    x ∈ sumCarrier V W1 W2 ↔
      ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2 := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2))
  unfold sumCarrier
  rw [hspec x]
  constructor
  · exact And.right
  · rintro ⟨v1, v2, hv1, hv2, rfl⟩
    exact ⟨add_mem hV (h1.2.1 v1 hv1) (h2.2.1 v2 hv2), v1, v2, hv1, hv2, rfl⟩

theorem sumCarrier_sub {F : ALGSTR_0.DoubleLoopStr.{u}}
    (V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted) :
    sumCarrier V W1 W2 ⊆ V.carrier := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2))
  intro x hx; exact ((hspec x).mp hx).1

theorem sumCarrier_ne {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    sumCarrier V W1 W2 ≠ (∅ : TarskiSet.{u}) := by
  have h0m : STRUCT_0.zero V.toZeroStr ∈ sumCarrier V W1 W2 :=
    (sumCarrier_mem hV h1 h2).mpr ⟨STRUCT_0.zero V.toZeroStr, STRUCT_0.zero V.toZeroStr,
      sub_zero_mem hV h1, sub_zero_mem hV h2,
      (v_hrz hV _ (mem_elem (zero_mem hV))).symm⟩
  intro h; rw [h] at h0m; exact (XBOOLE_0.empty_iff _).mp h0m

theorem sumCarrier_lc {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isLinearlyClosed V (sumCarrier V W1 W2) := by
  refine ⟨fun u v _ _ hu hv => ?_, fun a u ha _ hu => ?_⟩
  · rcases (sumCarrier_mem hV h1 h2).mp hu with ⟨u1, u2, hu1, hu2, rfl⟩
    rcases (sumCarrier_mem hV h1 h2).mp hv with ⟨v1, v2, hv1, hv2, rfl⟩
    refine (sumCarrier_mem hV h1 h2).mpr ⟨ALGSTR_0.add V.toAddMagma u1 v1,
      ALGSTR_0.add V.toAddMagma u2 v2, sub_add_mem hV h1 hu1 hv1, sub_add_mem hV h2 hu2 hv2, ?_⟩
    have hu1e := mem_elem (h1.2.1 u1 hu1)
    have hu2e := mem_elem (h2.2.1 u2 hu2)
    have hv1e := mem_elem (h1.2.1 v1 hv1)
    have hv2e := mem_elem (h2.2.1 v2 hv2)
    rw [v_hadd hV u1 u2 _ hu1e hu2e (ALGSTR_0.add_isElement V.toAddMagma hv1e hv2e),
        ← v_hadd hV u2 v1 v2 hu2e hv1e hv2e,
        v_hab hV u2 v1 hu2e hv1e,
        v_hadd hV v1 u2 v2 hv1e hu2e hv2e,
        ← v_hadd hV u1 v1 _ hu1e hv1e (ALGSTR_0.add_isElement V.toAddMagma hu2e hv2e)]
  · rcases (sumCarrier_mem hV h1 h2).mp hu with ⟨u1, u2, hu1, hu2, rfl⟩
    refine (sumCarrier_mem hV h1 h2).mpr ⟨VECTSP_1.smul V a u1, VECTSP_1.smul V a u2,
      sub_smul_mem hF hV h1 ha hu1, sub_smul_mem hF hV h2 ha hu2, ?_⟩
    exact v_hvd hV a u1 u2 (mem_elem ha) (mem_elem (h1.2.1 u1 hu1)) (mem_elem (h2.2.1 u2 hu2))

/-- Mizar `VECTSP_5:def 1`: sum `W1 + W2` of two subspaces of `V`. -/
noncomputable def subAdd {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_1.VectSpStr.{u} F.toOneSorted :=
  VECTSP_4.mkSubspace hF hV (sumCarrier_sub V W1 W2) (sumCarrier_ne hV h1 h2)
    (sumCarrier_lc hF hV h1 h2)

theorem subAdd_isSubspace {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isSubspace (subAdd hF hV h1 h2) V :=
  VECTSP_4.mkSubspace_isSubspace hF hV (sumCarrier_sub V W1 W2) (sumCarrier_ne hV h1 h2)
    (sumCarrier_lc hF hV h1 h2)

theorem subAdd_carrier {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    (subAdd hF hV h1 h2).carrier = sumCarrier V W1 W2 := rfl

theorem interCarrier_sub {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : VECTSP_4.isSubspace W1 V) :
    W1.carrier ∩ W2.carrier ⊆ V.carrier :=
  fun x hx => h1.2.1 x ((XBOOLE_0.def4 _ _ x).mp hx).1

theorem interCarrier_ne {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    W1.carrier ∩ W2.carrier ≠ (∅ : TarskiSet.{u}) := by
  have h0m : STRUCT_0.zero V.toZeroStr ∈ W1.carrier ∩ W2.carrier :=
    (XBOOLE_0.def4 _ _ _).mpr ⟨sub_zero_mem hV h1, sub_zero_mem hV h2⟩
  intro h; rw [h] at h0m; exact (XBOOLE_0.empty_iff _).mp h0m

theorem interCarrier_lc {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isLinearlyClosed V (W1.carrier ∩ W2.carrier) :=
  VECTSP_4.th7 (VECTSP_4.th33 hF.1 hV.1 h1) (VECTSP_4.th33 hF.1 hV.1 h2)

/-- Mizar `VECTSP_5:def 2`: intersection `W1 /\ W2` of two subspaces of `V`. -/
noncomputable def subMeet {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_1.VectSpStr.{u} F.toOneSorted :=
  VECTSP_4.mkSubspace hF hV (interCarrier_sub h1) (interCarrier_ne hV h1 h2)
    (interCarrier_lc hF hV h1 h2)

theorem subMeet_isSubspace {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isSubspace (subMeet hF hV h1 h2) V :=
  VECTSP_4.mkSubspace_isSubspace hF hV (interCarrier_sub h1) (interCarrier_ne hV h1 h2)
    (interCarrier_lc hF hV h1 h2)

theorem subMeet_carrier {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    (subMeet hF hV h1 h2).carrier = W1.carrier ∩ W2.carrier := rfl

/-- Mizar `VECTSP_5:1`: `x ∈ W1 + W2 ↔ ∃ v1 ∈ W1, v2 ∈ W2, x = v1 + v2`. -/
theorem th1 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) {x : TarskiSet.{u}} :
    x ∈ (subAdd hF hV h1 h2).carrier ↔
      ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧ x = ALGSTR_0.add V.toAddMagma v1 v2 :=
  sumCarrier_mem hV h1 h2

/-- Mizar `VECTSP_5:2`: `v ∈ W1 ∨ v ∈ W2 → v ∈ W1 + W2`. -/
theorem th2 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) {v : TarskiSet.{u}}
    (hv : v ∈ W1.carrier ∨ v ∈ W2.carrier) :
    v ∈ (subAdd hF hV h1 h2).carrier := by
  rcases hv with hv1 | hv2
  · exact (th1 hF hV h1 h2).mpr ⟨v, STRUCT_0.zero V.toZeroStr, hv1, sub_zero_mem hV h2,
      (v_hrz hV v (mem_elem (h1.2.1 v hv1))).symm⟩
  · exact (th1 hF hV h1 h2).mpr ⟨STRUCT_0.zero V.toZeroStr, v, sub_zero_mem hV h1, hv2,
      ((RLVECT_1.th4 (v_hadd hV) (v_hrz hV) (v_hrc hV) (mem_elem (h2.2.1 v hv2))).2).symm⟩

/-- Mizar `VECTSP_5:3`: `x ∈ W1 /\ W2 ↔ x ∈ W1 ∧ x ∈ W2`. -/
theorem th3 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) {x : TarskiSet.{u}} :
    x ∈ (subMeet hF hV h1 h2).carrier ↔ x ∈ W1.carrier ∧ x ∈ W2.carrier :=
  XBOOLE_0.def4 W1.carrier W2.carrier x

/-- Mizar `VECTSP_5:4`: `W + W = W`. -/
theorem th4 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V) :
    subAdd hF hV hW hW = W := by
  apply VECTSP_4.th29 (subAdd_isSubspace hF hV hW hW) hW
  apply TARSKI.extensionality; intro x
  rw [th1 hF hV hW hW]
  constructor
  · rintro ⟨v1, v2, hv1, hv2, rfl⟩; exact sub_add_mem hV hW hv1 hv2
  · intro hx; exact ⟨x, STRUCT_0.zero V.toZeroStr, hx, sub_zero_mem hV hW,
      (v_hrz hV x (mem_elem (hW.2.1 x hx))).symm⟩

/-- Mizar `VECTSP_5:5`: `W1 + W2 = W2 + W1`. -/
theorem th5 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    subAdd hF hV h1 h2 = subAdd hF hV h2 h1 := by
  apply VECTSP_4.th29 (subAdd_isSubspace hF hV h1 h2) (subAdd_isSubspace hF hV h2 h1)
  apply TARSKI.extensionality; intro x
  rw [th1 hF hV h1 h2, th1 hF hV h2 h1]
  constructor
  · rintro ⟨v1, v2, hv1, hv2, rfl⟩
    exact ⟨v2, v1, hv2, hv1, v_hab hV v1 v2 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2))⟩
  · rintro ⟨v2, v1, hv2, hv1, rfl⟩
    exact ⟨v1, v2, hv1, hv2, v_hab hV v2 v1 (mem_elem (h2.2.1 v2 hv2)) (mem_elem (h1.2.1 v1 hv1))⟩

/-- Mizar `VECTSP_5:6`: `W1 + (W2 + W3) = (W1 + W2) + W3`. -/
theorem th6 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V) :
    subAdd hF hV h1 (subAdd_isSubspace hF hV h2 h3) =
      subAdd hF hV (subAdd_isSubspace hF hV h1 h2) h3 := by
  apply VECTSP_4.th29 (subAdd_isSubspace hF hV h1 (subAdd_isSubspace hF hV h2 h3))
    (subAdd_isSubspace hF hV (subAdd_isSubspace hF hV h1 h2) h3)
  apply TARSKI.extensionality; intro x
  rw [th1 hF hV h1 (subAdd_isSubspace hF hV h2 h3), th1 hF hV (subAdd_isSubspace hF hV h1 h2) h3]
  constructor
  · rintro ⟨v1, u, hv1, hu, rfl⟩
    rcases (th1 hF hV h2 h3).mp hu with ⟨v2, v3, hv2, hv3, rfl⟩
    exact ⟨ALGSTR_0.add V.toAddMagma v1 v2, v3,
      (th1 hF hV h1 h2).mpr ⟨v1, v2, hv1, hv2, rfl⟩, hv3,
      (v_hadd hV v1 v2 v3 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2))
        (mem_elem (h3.2.1 v3 hv3))).symm⟩
  · rintro ⟨u, v3, hu, hv3, rfl⟩
    rcases (th1 hF hV h1 h2).mp hu with ⟨v1, v2, hv1, hv2, rfl⟩
    exact ⟨v1, ALGSTR_0.add V.toAddMagma v2 v3, hv1,
      (th1 hF hV h2 h3).mpr ⟨v2, v3, hv2, hv3, rfl⟩,
      v_hadd hV v1 v2 v3 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2))
        (mem_elem (h3.2.1 v3 hv3))⟩

/-- Mizar `VECTSP_5:7`: `W1 is Subspace of W1 + W2 ∧ W2 is Subspace of W1 + W2`. -/
theorem th7 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isSubspace W1 (subAdd hF hV h1 h2) ∧ VECTSP_4.isSubspace W2 (subAdd hF hV h1 h2) :=
  ⟨VECTSP_4.th27 h1 (subAdd_isSubspace hF hV h1 h2) (fun _ hx => th2 hF hV h1 h2 (Or.inl hx)),
   VECTSP_4.th27 h2 (subAdd_isSubspace hF hV h1 h2) (fun _ hx => th2 hF hV h1 h2 (Or.inr hx))⟩

/-- Mizar `VECTSP_5:8`: `W1 is Subspace of W2 ↔ W1 + W2 = W2`. -/
theorem th8 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isSubspace W1 W2 ↔ subAdd hF hV h1 h2 = W2 := by
  constructor
  · intro h12
    apply VECTSP_4.th29 (subAdd_isSubspace hF hV h1 h2) h2
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => th2 hF hV h1 h2 (Or.inr hx)⟩
    rcases (th1 hF hV h1 h2).mp hx with ⟨v1, v2, hv1, hv2, rfl⟩
    exact sub_add_mem hV h2 (h12.2.1 v1 hv1) hv2
  · intro heq
    have hsub := (th7 hF hV h1 h2).1
    rw [heq] at hsub; exact hsub

/-- Mizar `VECTSP_5:9`: `(0).V + W = W ∧ W + (0).V = W`. -/
theorem th9 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V) :
    subAdd hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW = W ∧
    subAdd hF hV hW (VECTSP_4.ZeroSubspace_isSubspace hF hV) = W := by
  have h1 : subAdd hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW = W :=
    (th8 hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW).mp (VECTSP_4.th39 hF hV hW)
  exact ⟨h1, (th5 hF hV hW (VECTSP_4.ZeroSubspace_isSubspace hF hV)).trans h1⟩

/-- Mizar `VECTSP_5:10`: `(0).V + (Omega).V = V ∧ (Omega).V + (0).V = V`. -/
theorem th10 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    subAdd hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) (VECTSP_4.th24 hV) = V ∧
    subAdd hF hV (VECTSP_4.th24 hV) (VECTSP_4.ZeroSubspace_isSubspace hF hV) = V :=
  th9 hF hV (VECTSP_4.th24 hV)

/-- Mizar `VECTSP_5:11`: `(Omega).V + W = V ∧ W + (Omega).V = V`. -/
theorem th11 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V) :
    subAdd hF hV (VECTSP_4.th24 hV) hW = V ∧
    subAdd hF hV hW (VECTSP_4.th24 hV) = V := by
  have h1 : subAdd hF hV hW (VECTSP_4.th24 hV) = V :=
    (th8 hF hV hW (VECTSP_4.th24 hV)).mp hW
  exact ⟨(th5 hF hV (VECTSP_4.th24 hV) hW).trans h1, h1⟩

/-- Mizar `VECTSP_5:12`: `(Omega).V + (Omega).V = V`. -/
theorem th12 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    subAdd hF hV (VECTSP_4.th24 hV) (VECTSP_4.th24 hV) = V :=
  (th11 hF hV (VECTSP_4.th24 hV)).1

/-- Mizar `VECTSP_5:13`: `W /\ W = W`. -/
theorem th13 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V) :
    subMeet hF hV hW hW = W :=
  VECTSP_4.th29 (subMeet_isSubspace hF hV hW hW) hW
    (TARSKI.extensionality (fun x => by rw [th3 hF hV hW hW]; exact ⟨And.left, fun h => ⟨h, h⟩⟩))

/-- Helper: commutativity of `W1 /\ W2`. -/
theorem subMeet_comm {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    subMeet hF hV h1 h2 = subMeet hF hV h2 h1 :=
  VECTSP_4.th29 (subMeet_isSubspace hF hV h1 h2) (subMeet_isSubspace hF hV h2 h1)
    (TARSKI.extensionality (fun x => by rw [th3 hF hV h1 h2, th3 hF hV h2 h1]; exact and_comm))

/-- Mizar `VECTSP_5:14`: `W1 /\ (W2 /\ W3) = (W1 /\ W2) /\ W3`. -/
theorem th14 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V) :
    subMeet hF hV h1 (subMeet_isSubspace hF hV h2 h3) =
      subMeet hF hV (subMeet_isSubspace hF hV h1 h2) h3 :=
  VECTSP_4.th29 (subMeet_isSubspace hF hV h1 (subMeet_isSubspace hF hV h2 h3))
    (subMeet_isSubspace hF hV (subMeet_isSubspace hF hV h1 h2) h3)
    (TARSKI.extensionality (fun x => by
      rw [th3 hF hV h1 (subMeet_isSubspace hF hV h2 h3), th3 hF hV h2 h3,
          th3 hF hV (subMeet_isSubspace hF hV h1 h2) h3, th3 hF hV h1 h2]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩))

/-- Mizar `VECTSP_5:15`: `W1 /\ W2 is Subspace of W1 ∧ W1 /\ W2 is Subspace of W2`. -/
theorem th15 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isSubspace (subMeet hF hV h1 h2) W1 ∧ VECTSP_4.isSubspace (subMeet hF hV h1 h2) W2 :=
  ⟨VECTSP_4.th27 (subMeet_isSubspace hF hV h1 h2) h1 (fun _ hx => ((th3 hF hV h1 h2).mp hx).1),
   VECTSP_4.th27 (subMeet_isSubspace hF hV h1 h2) h2 (fun _ hx => ((th3 hF hV h1 h2).mp hx).2)⟩

/-- Mizar `VECTSP_5:16`: `W1 is Subspace of W2 ↔ W1 /\ W2 = W1`. -/
theorem th16 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isSubspace W1 W2 ↔ subMeet hF hV h1 h2 = W1 := by
  constructor
  · intro h12
    apply VECTSP_4.th29 (subMeet_isSubspace hF hV h1 h2) h1
    apply TARSKI.extensionality; intro x
    rw [th3 hF hV h1 h2]
    exact ⟨And.left, fun hx => ⟨hx, h12.2.1 x hx⟩⟩
  · intro heq
    have hsub := (th15 hF hV h1 h2).2
    rw [heq] at hsub; exact hsub

/-- Mizar `VECTSP_5:17`: `W1 ⊆ W2 → W1 /\ W3 ⊆ W2 /\ W3`. -/
theorem th17 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h12 : VECTSP_4.isSubspace W1 W2) :
    VECTSP_4.isSubspace (subMeet hF hV h1 h3) (subMeet hF hV h2 h3) :=
  VECTSP_4.th27 (subMeet_isSubspace hF hV h1 h3) (subMeet_isSubspace hF hV h2 h3)
    (fun x hx => by
      rcases (th3 hF hV h1 h3).mp hx with ⟨hx1, hx3⟩
      exact (th3 hF hV h2 h3).mpr ⟨h12.2.1 x hx1, hx3⟩)

/-- Mizar `VECTSP_5:18`: `W1 ⊆ W3 → W1 /\ W2 ⊆ W3`. -/
theorem th18 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (_h3 : VECTSP_4.isSubspace W3 V)
    (h13 : VECTSP_4.isSubspace W1 W3) :
    VECTSP_4.isSubspace (subMeet hF hV h1 h2) W3 :=
  VECTSP_4.th26 (th15 hF hV h1 h2).1 h13

/-- Mizar `VECTSP_5:19`: `W1 ⊆ W2 ∧ W1 ⊆ W3 → W1 ⊆ W2 /\ W3`. -/
theorem th19 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h12 : VECTSP_4.isSubspace W1 W2) (h13 : VECTSP_4.isSubspace W1 W3) :
    VECTSP_4.isSubspace W1 (subMeet hF hV h2 h3) :=
  VECTSP_4.th27 h1 (subMeet_isSubspace hF hV h2 h3)
    (fun x hx => (th3 hF hV h2 h3).mpr ⟨h12.2.1 x hx, h13.2.1 x hx⟩)

/-- Mizar `VECTSP_5:20`: `(0).V /\ W = (0).V ∧ W /\ (0).V = (0).V`. -/
theorem th20 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V) :
    subMeet hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW = VECTSP_4.ZeroSubspace hF hV ∧
    subMeet hF hV hW (VECTSP_4.ZeroSubspace_isSubspace hF hV) = VECTSP_4.ZeroSubspace hF hV := by
  have h1 : subMeet hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW = VECTSP_4.ZeroSubspace hF hV :=
    (th16 hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW).mp (VECTSP_4.th39 hF hV hW)
  exact ⟨h1, (subMeet_comm hF hV hW (VECTSP_4.ZeroSubspace_isSubspace hF hV)).trans h1⟩

/-- Mizar `VECTSP_5:21`: `(Omega).V /\ W = W ∧ W /\ (Omega).V = W`. -/
theorem th21 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) (hW : VECTSP_4.isSubspace W V) :
    subMeet hF hV (VECTSP_4.th24 hV) hW = W ∧
    subMeet hF hV hW (VECTSP_4.th24 hV) = W := by
  have h1 : subMeet hF hV hW (VECTSP_4.th24 hV) = W :=
    (th16 hF hV hW (VECTSP_4.th24 hV)).mp hW
  exact ⟨(subMeet_comm hF hV (VECTSP_4.th24 hV) hW).trans h1, h1⟩

/-- Mizar `VECTSP_5:22`: `(Omega).V /\ (Omega).V = V`. -/
theorem th22 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    subMeet hF hV (VECTSP_4.th24 hV) (VECTSP_4.th24 hV) = V :=
  (th21 hF hV (VECTSP_4.th24 hV)).1

/-- Mizar `VECTSP_5:23`: `W1 /\ W2 is Subspace of W1 + W2`. -/
theorem th23 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    VECTSP_4.isSubspace (subMeet hF hV h1 h2) (subAdd hF hV h1 h2) :=
  VECTSP_4.th26 (th15 hF hV h1 h2).1 (th7 hF hV h1 h2).1

/-- Mizar `VECTSP_5:24`: `(W1 /\ W2) + W2 = W2`. -/
theorem th24 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    subAdd hF hV (subMeet_isSubspace hF hV h1 h2) h2 = W2 :=
  (th8 hF hV (subMeet_isSubspace hF hV h1 h2) h2).mp (th15 hF hV h1 h2).2

/-- Mizar `VECTSP_5:25`: `W1 /\ (W1 + W2) = W1`. -/
theorem th25 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    subMeet hF hV h1 (subAdd_isSubspace hF hV h1 h2) = W1 :=
  (th16 hF hV h1 (subAdd_isSubspace hF hV h1 h2)).mp (th7 hF hV h1 h2).1

/-- Mizar `VECTSP_5:26`: `(W1 /\ W2) + (W2 /\ W3) is Subspace of W2 /\ (W1 + W3)`. -/
theorem th26 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V) :
    VECTSP_4.isSubspace
      (subAdd hF hV (subMeet_isSubspace hF hV h1 h2) (subMeet_isSubspace hF hV h2 h3))
      (subMeet hF hV h2 (subAdd_isSubspace hF hV h1 h3)) := by
  apply VECTSP_4.th27
    (subAdd_isSubspace hF hV (subMeet_isSubspace hF hV h1 h2) (subMeet_isSubspace hF hV h2 h3))
    (subMeet_isSubspace hF hV h2 (subAdd_isSubspace hF hV h1 h3))
  intro x hx
  rcases (th1 hF hV (subMeet_isSubspace hF hV h1 h2) (subMeet_isSubspace hF hV h2 h3)).mp hx with
    ⟨v1, v2, hv1, hv2, rfl⟩
  rcases (th3 hF hV h1 h2).mp hv1 with ⟨hv11, hv12⟩
  rcases (th3 hF hV h2 h3).mp hv2 with ⟨hv22, hv23⟩
  exact (th3 hF hV h2 (subAdd_isSubspace hF hV h1 h3)).mpr
    ⟨sub_add_mem hV h2 hv12 hv22, (th1 hF hV h1 h3).mpr ⟨v1, v2, hv11, hv23, rfl⟩⟩

/-- Mizar `VECTSP_5:27`: `W1 ⊆ W2 → W2 /\ (W1 + W3) = (W1 /\ W2) + (W2 /\ W3)`. -/
theorem th27 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h12 : VECTSP_4.isSubspace W1 W2) :
    subMeet hF hV h2 (subAdd_isSubspace hF hV h1 h3) =
      subAdd hF hV (subMeet_isSubspace hF hV h1 h2) (subMeet_isSubspace hF hV h2 h3) := by
  apply VECTSP_4.th29
    (subMeet_isSubspace hF hV h2 (subAdd_isSubspace hF hV h1 h3))
    (subAdd_isSubspace hF hV (subMeet_isSubspace hF hV h1 h2) (subMeet_isSubspace hF hV h2 h3))
  apply TARSKI.extensionality; intro x
  refine ⟨fun hx => ?_, fun hx => (th26 hF hV h1 h2 h3).2.1 x hx⟩
  rcases (th3 hF hV h2 (subAdd_isSubspace hF hV h1 h3)).mp hx with ⟨hx2, hx13⟩
  rcases (th1 hF hV h1 h3).mp hx13 with ⟨v1, v3, hv1, hv3, rfl⟩
  have hv1_2 : v1 ∈ W2.carrier := h12.2.1 v1 hv1
  have hv3_2 : v3 ∈ W2.carrier := by
    have hsub : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v1 v3) v1 ∈ W2.carrier :=
      sub_sub_mem hV h2 hx2 hv1_2
    have heq : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v1 v3) v1 = v3 := by
      have hv1e := mem_elem (h1.2.1 v1 hv1)
      have hv3e := mem_elem (h3.2.1 v3 hv3)
      rw [v_hab hV v1 v3 hv1e hv3e]
      change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v3 v1)
          (ALGSTR_0.neg V.toAddLoopStr v1) = v3
      rw [v_hadd hV v3 v1 _ hv3e hv1e (ALGSTR_0.neg_isElement V.toAddLoopStr v1),
          (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hv1e).1,
          v_hrz hV v3 hv3e]
    rw [← heq]; exact hsub
  exact (th1 hF hV (subMeet_isSubspace hF hV h1 h2) (subMeet_isSubspace hF hV h2 h3)).mpr
    ⟨v1, v3, (th3 hF hV h1 h2).mpr ⟨hv1, hv1_2⟩, (th3 hF hV h2 h3).mpr ⟨hv3_2, hv3⟩, rfl⟩

/-- Mizar `VECTSP_5:28`: `W2 + (W1 /\ W3) is Subspace of (W1 + W2) /\ (W2 + W3)`. -/
theorem th28 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V) :
    VECTSP_4.isSubspace
      (subAdd hF hV h2 (subMeet_isSubspace hF hV h1 h3))
      (subMeet hF hV (subAdd_isSubspace hF hV h1 h2) (subAdd_isSubspace hF hV h2 h3)) := by
  apply VECTSP_4.th27
    (subAdd_isSubspace hF hV h2 (subMeet_isSubspace hF hV h1 h3))
    (subMeet_isSubspace hF hV (subAdd_isSubspace hF hV h1 h2) (subAdd_isSubspace hF hV h2 h3))
  intro x hx
  rcases (th1 hF hV h2 (subMeet_isSubspace hF hV h1 h3)).mp hx with ⟨v2, u, hv2, hu, rfl⟩
  rcases (th3 hF hV h1 h3).mp hu with ⟨hu1, hu3⟩
  exact (th3 hF hV (subAdd_isSubspace hF hV h1 h2) (subAdd_isSubspace hF hV h2 h3)).mpr
    ⟨(th1 hF hV h1 h2).mpr ⟨u, v2, hu1, hv2,
       v_hab hV v2 u (mem_elem (h2.2.1 v2 hv2)) (mem_elem (h1.2.1 u hu1))⟩,
     (th1 hF hV h2 h3).mpr ⟨v2, u, hv2, hu3, rfl⟩⟩

/-- Mizar `VECTSP_5:29`: `W1 ⊆ W2 → W2 + (W1 /\ W3) = (W1 + W2) /\ (W2 + W3)`. -/
theorem th29 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h12 : VECTSP_4.isSubspace W1 W2) :
    subAdd hF hV h2 (subMeet_isSubspace hF hV h1 h3) =
      subMeet hF hV (subAdd_isSubspace hF hV h1 h2) (subAdd_isSubspace hF hV h2 h3) := by
  apply VECTSP_4.th29
    (subAdd_isSubspace hF hV h2 (subMeet_isSubspace hF hV h1 h3))
    (subMeet_isSubspace hF hV (subAdd_isSubspace hF hV h1 h2) (subAdd_isSubspace hF hV h2 h3))
  apply TARSKI.extensionality; intro x
  refine ⟨fun hx => (th28 hF hV h1 h2 h3).2.1 x hx, fun hx => ?_⟩
  rcases (th3 hF hV (subAdd_isSubspace hF hV h1 h2) (subAdd_isSubspace hF hV h2 h3)).mp hx with ⟨hx12, _⟩
  rw [(th8 hF hV h1 h2).mp h12] at hx12
  exact th2 hF hV h2 (subMeet_isSubspace hF hV h1 h3) (Or.inl hx12)

/-- Mizar `VECTSP_5:30`: modular law: `W1 ⊆ W3 → W1 + (W2 /\ W3) = (W1 + W2) /\ W3`. -/
theorem th30 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h13 : VECTSP_4.isSubspace W1 W3) :
    subAdd hF hV h1 (subMeet_isSubspace hF hV h2 h3) =
      subMeet hF hV (subAdd_isSubspace hF hV h1 h2) h3 := by
  have hmod := th27 hF hV h1 h3 h2 h13
  have h13eq : subMeet hF hV h1 h3 = W1 := (th16 hF hV h1 h3).mp h13
  have h32eq : subMeet hF hV h3 h2 = subMeet hF hV h2 h3 := subMeet_comm hF hV h3 h2
  have hlhs : subMeet hF hV (subAdd_isSubspace hF hV h1 h2) h3 =
      subMeet hF hV h3 (subAdd_isSubspace hF hV h1 h2) :=
    subMeet_comm hF hV (subAdd_isSubspace hF hV h1 h2) h3
  rw [hlhs, hmod]
  apply VECTSP_4.th29
    (subAdd_isSubspace hF hV h1 (subMeet_isSubspace hF hV h2 h3))
    (subAdd_isSubspace hF hV (subMeet_isSubspace hF hV h1 h3) (subMeet_isSubspace hF hV h3 h2))
  apply TARSKI.extensionality; intro x
  rw [th1 hF hV h1 (subMeet_isSubspace hF hV h2 h3),
      th1 hF hV (subMeet_isSubspace hF hV h1 h3) (subMeet_isSubspace hF hV h3 h2),
      h13eq, h32eq]

/-- Mizar `VECTSP_5:31`: `W1 + W2 = W2 ↔ W1 /\ W2 = W1`. -/
theorem th31 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    subAdd hF hV h1 h2 = W2 ↔ subMeet hF hV h1 h2 = W1 :=
  (th8 hF hV h1 h2).symm.trans (th16 hF hV h1 h2)

/-- Mizar `VECTSP_5:32`: `W1 ⊆ W2 → W1 + W3 ⊆ W2 + W3`. -/
theorem th32 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h12 : VECTSP_4.isSubspace W1 W2) :
    VECTSP_4.isSubspace (subAdd hF hV h1 h3) (subAdd hF hV h2 h3) := by
  apply VECTSP_4.th27 (subAdd_isSubspace hF hV h1 h3) (subAdd_isSubspace hF hV h2 h3)
  intro x hx
  rcases (th1 hF hV h1 h3).mp hx with ⟨v1, v3, hv1, hv3, rfl⟩
  exact (th1 hF hV h2 h3).mpr ⟨v1, v3, h12.2.1 v1 hv1, hv3, rfl⟩

/-- Mizar `VECTSP_5:33`: `W1 ⊆ W2 → W1 ⊆ W2 + W3`. -/
theorem th33 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (_h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h12 : VECTSP_4.isSubspace W1 W2) :
    VECTSP_4.isSubspace W1 (subAdd hF hV h2 h3) :=
  VECTSP_4.th26 h12 (th7 hF hV h2 h3).1

/-- Mizar `VECTSP_5:34`: `W1 ⊆ W3 ∧ W2 ⊆ W3 → W1 + W2 ⊆ W3`. -/
theorem th34 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 W3 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) (h3 : VECTSP_4.isSubspace W3 V)
    (h13 : VECTSP_4.isSubspace W1 W3) (h23 : VECTSP_4.isSubspace W2 W3) :
    VECTSP_4.isSubspace (subAdd hF hV h1 h2) W3 := by
  apply VECTSP_4.th27 (subAdd_isSubspace hF hV h1 h2) h3
  intro x hx
  rcases (th1 hF hV h1 h2).mp hx with ⟨v1, v2, hv1, hv2, rfl⟩
  exact sub_add_mem hV h3 (h13.2.1 v1 hv1) (h23.2.1 v2 hv2)

/-- Mizar `VECTSP_5:35`: union of two subspaces is a subspace iff one is contained in the other. -/
theorem th35 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    (∃ W, VECTSP_4.isSubspace W V ∧ W.carrier = W1.carrier ∪ W2.carrier) ↔
      VECTSP_4.isSubspace W1 W2 ∨ VECTSP_4.isSubspace W2 W1 := by
  constructor
  · rintro ⟨W, hW, hWcar⟩
    by_cases h12 : W1.carrier ⊆ W2.carrier
    · exact Or.inl (VECTSP_4.th27 h1 h2 h12)
    · right
      apply VECTSP_4.th27 h2 h1
      intro u hu2
      have hex : ∃ v, v ∈ W1.carrier ∧ v ∉ W2.carrier :=
        Classical.byContradiction (fun h => h12 (fun v hv =>
          Classical.byContradiction (fun hv2 => h ⟨v, hv, hv2⟩)))
      rcases hex with ⟨v, hv1, hv2⟩
      have hvW : v ∈ W.carrier := hWcar.symm ▸ (XBOOLE_0.def3 W1.carrier W2.carrier v).mpr (Or.inl hv1)
      have huW : u ∈ W.carrier := hWcar.symm ▸ (XBOOLE_0.def3 W1.carrier W2.carrier u).mpr (Or.inr hu2)
      have hsum : ALGSTR_0.add V.toAddMagma v u ∈ W.carrier := sub_add_mem hV hW hvW huW
      rw [hWcar, XBOOLE_0.def3] at hsum
      rcases hsum with hsum1 | hsum2
      · have hsub : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v u) v ∈ W1.carrier :=
          sub_sub_mem hV h1 hsum1 hv1
        have heq : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v u) v = u := by
          have hve := mem_elem (h1.2.1 v hv1)
          have hue := mem_elem (h2.2.1 u hu2)
          rw [v_hab hV v u hve hue]
          change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma u v)
              (ALGSTR_0.neg V.toAddLoopStr v) = u
          rw [v_hadd hV u v _ hue hve (ALGSTR_0.neg_isElement V.toAddLoopStr v),
              (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hve).1,
              v_hrz hV u hue]
        rw [← heq]; exact hsub
      · exfalso
        have hsub : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v u) u ∈ W2.carrier :=
          sub_sub_mem hV h2 hsum2 hu2
        have heq : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v u) u = v := by
          have hve := mem_elem (h1.2.1 v hv1)
          have hue := mem_elem (h2.2.1 u hu2)
          change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v u)
              (ALGSTR_0.neg V.toAddLoopStr u) = v
          rw [v_hadd hV v u _ hve hue (ALGSTR_0.neg_isElement V.toAddLoopStr u),
              (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hue).1,
              v_hrz hV v hve]
        exact hv2 (heq ▸ hsub)
  · rintro (h12 | h21)
    · refine ⟨W2, h2, TARSKI.extensionality (fun x => ?_)⟩
      rw [XBOOLE_0.def3]; exact ⟨Or.inr, fun hx => hx.elim (h12.2.1 x) id⟩
    · refine ⟨W1, h1, TARSKI.extensionality (fun x => ?_)⟩
      rw [XBOOLE_0.def3]; exact ⟨Or.inl, fun hx => hx.elim id (h21.2.1 x)⟩

-- ============================================================================
-- Section 2: Subspaces(M), Direct Sums, Linear Complements, Decompositions
--            (Def3 - Def6 & Th36 - Th56)
-- ============================================================================

/-- Mizar `VECTSP_5:def 3`: `Subspaces(V)` (encoded by subspace carriers in `bool V.carrier`). -/
noncomputable def Subspaces {F : ALGSTR_0.DoubleLoopStr.{u}}
    (V : VECTSP_1.VectSpStr.{u} F.toOneSorted) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool V.carrier)
    (fun A => ∃ W, VECTSP_4.isSubspace W V ∧ W.carrier = A))

theorem Subspaces_mem {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} {A : TarskiSet.{u}} :
    A ∈ Subspaces V ↔ ∃ W, VECTSP_4.isSubspace W V ∧ W.carrier = A := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.bool V.carrier)
    (fun A => ∃ W, VECTSP_4.isSubspace W V ∧ W.carrier = A))
  unfold Subspaces
  rw [hspec A]
  exact ⟨And.right, fun ⟨W, hW, hA⟩ => ⟨(ZFMISC_1.def1 V.carrier A).mpr (hA ▸ hW.2.1), W, hW, hA⟩⟩

/-- Mizar `VECTSP_5:36`: `V.carrier ∈ Subspaces(V)`. -/
theorem th36 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : V.carrier ∈ Subspaces V :=
  Subspaces_mem.mpr ⟨V, VECTSP_4.th24 hV, rfl⟩

/-- Mizar `VECTSP_5` registration: `Subspaces(V)` is non-empty. -/
theorem Subspaces_nonempty {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V) :
    Subspaces V ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ th36 hV)

/-- Mizar `VECTSP_5:def 4`: `V is_the_direct_sum_of W1, W2`. -/
def isTheDirectSumOf {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) : Prop :=
  subAdd hF hV h1 h2 = V ∧ subMeet hF hV h1 h2 = VECTSP_4.ZeroSubspace hF hV

/-- Mizar `VECTSP_5:def 5`: `L is Linear_Compl of W`. -/
def isLinearCompl {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V) : Prop :=
  isTheDirectSumOf hF hV hL hW

/-- Existence of a linear complement over a field `F` (Zorn's lemma, `ORDERS_1.th67`). -/
theorem exists_linear_compl {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hField : VECTSP_1.isField F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) :
    ∃ L, ∃ hL : VECTSP_4.isSubspace L V,
      isLinearCompl (VECTSP_4.isField_isRing hField) hV hW hL := by
  have hF : VECTSP_4.isRing F := VECTSP_4.isField_isRing hField
  let zeroSing := TARSKI.singleton (STRUCT_0.zero V.toZeroStr)
  rcases XBOOLE_0.sch_separation (Subspaces V) (fun A => A ∩ W.carrier = zeroSing) with ⟨X, hX⟩
  have h0X : zeroSing ∈ X := (hX zeroSing).mpr
    ⟨Subspaces_mem.mpr ⟨VECTSP_4.ZeroSubspace hF hV, VECTSP_4.ZeroSubspace_isSubspace hF hV, rfl⟩,
     congrArg (fun S => S.carrier) (th20 hF hV hW).1⟩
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
    have hUlc : VECTSP_4.isLinearlyClosed V (TARSKI.union Z) := by
      refine ⟨fun u v _ _ hu hv => ?_, fun a u ha _ hu => ?_⟩
      · rcases (TARSKI.def4 Z u).mp hu with ⟨A1, hu1, hA1Z⟩
        rcases (TARSKI.def4 Z v).mp hv with ⟨A2, hv2, hA2Z⟩
        rcases Subspaces_mem.mp ((hX A1).mp (hZX A1 hA1Z)).1 with ⟨W1, hW1, rfl⟩
        rcases Subspaces_mem.mp ((hX A2).mp (hZX A2 hA2Z)).1 with ⟨W2, hW2, rfl⟩
        rcases hZlin W1.carrier W2.carrier hA1Z hA2Z with h12 | h21
        · exact (TARSKI.def4 Z _).mpr ⟨W2.carrier, sub_add_mem hV hW2 (h12 u hu1) hv2, hA2Z⟩
        · exact (TARSKI.def4 Z _).mpr ⟨W1.carrier, sub_add_mem hV hW1 hu1 (h21 v hv2), hA1Z⟩
      · rcases (TARSKI.def4 Z u).mp hu with ⟨A1, hu1, hA1Z⟩
        rcases Subspaces_mem.mp ((hX A1).mp (hZX A1 hA1Z)).1 with ⟨W1, hW1, rfl⟩
        exact (TARSKI.def4 Z _).mpr ⟨W1.carrier, sub_smul_mem hF hV hW1 ha hu1, hA1Z⟩
    rcases VECTSP_4.th34 hF hV hUsub hUne hUlc with ⟨WU, hWU, hWUcar⟩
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
  have hMeet : subMeet hF hV hL hW = VECTSP_4.ZeroSubspace hF hV :=
    VECTSP_4.th29 (subMeet_isSubspace hF hV hL hW) (VECTSP_4.ZeroSubspace_isSubspace hF hV) hLW
  have hAdd : subAdd hF hV hL hW = V := by
    apply VECTSP_4.th29 (subAdd_isSubspace hF hV hL hW) (VECTSP_4.th24 hV)
    apply TARSKI.extensionality; intro v
    refine ⟨fun hv => (subAdd_isSubspace hF hV hL hW).2.1 v hv, fun hv => ?_⟩
    refine Classical.byContradiction (fun hvNot => ?_)
    -- Build L' = { u + a * v | u ∈ L, a ∈ F }
    rcases XBOOLE_0.sch_separation V.carrier
        (fun x => ∃ u a, u ∈ L.carrier ∧ a ∈ F.carrier ∧
          x = ALGSTR_0.add V.toAddMagma u (VECTSP_1.smul V a v)) with ⟨L', hL'⟩
    have hL'sub : L' ⊆ V.carrier := fun x hx => ((hL' x).mp hx).1
    have hLsubL' : L.carrier ⊆ L' := by
      intro u hu
      refine (hL' u).mpr ⟨hL.2.1 u hu, u, STRUCT_0.zero F.toZeroStr, hu, zeroF_mem hF, ?_⟩
      rw [zero_smul hF hV hv, v_hrz hV u (mem_elem (hL.2.1 u hu))]
    have hvL' : v ∈ L' := by
      refine (hL' v).mpr ⟨hv, STRUCT_0.zero V.toZeroStr, STRUCT_0.one F.toOneStr,
        sub_zero_mem hV hL, oneF_mem hF, ?_⟩
      rw [v_hsu hV v (mem_elem hv),
          (RLVECT_1.th4 (v_hadd hV) (v_hrz hV) (v_hrc hV) (mem_elem hv)).2]
    have hL'ne : L' ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ hvL')
    have hL'lc : VECTSP_4.isLinearlyClosed V L' := by
      refine ⟨fun x y _ _ hx hy => ?_, fun b x hb _ hx => ?_⟩
      · rcases ((hL' x).mp hx).2 with ⟨u1, a1, hu1, ha1, rfl⟩
        rcases ((hL' y).mp hy).2 with ⟨u2, a2, hu2, ha2, rfl⟩
        refine (hL' _).mpr ⟨add_mem hV ((hL' _).mp hx).1 ((hL' _).mp hy).1,
          ALGSTR_0.add V.toAddMagma u1 u2, ALGSTR_0.add F.toAddMagma a1 a2,
          sub_add_mem hV hL hu1 hu2, addF_mem hF ha1 ha2, ?_⟩
        have hu1e := mem_elem (hL.2.1 u1 hu1)
        have hu2e := mem_elem (hL.2.1 u2 hu2)
        have hv1e := VECTSP_1.smul_isElement V hF.1 hV.1 (mem_elem ha1) (mem_elem hv)
        have hv2e := VECTSP_1.smul_isElement V hF.1 hV.1 (mem_elem ha2) (mem_elem hv)
        rw [v_hsd hV a1 a2 v (mem_elem ha1) (mem_elem ha2) (mem_elem hv),
            v_hadd hV _ _ _ hu1e hv1e (ALGSTR_0.add_isElement V.toAddMagma hu2e hv2e),
            ← v_hadd hV _ _ _ hv1e hu2e hv2e,
            v_hab hV _ _ hv1e hu2e,
            v_hadd hV _ _ _ hu2e hv1e hv2e,
            ← v_hadd hV _ _ _ hu1e hu2e (ALGSTR_0.add_isElement V.toAddMagma hv1e hv2e)]
      · rcases ((hL' x).mp hx).2 with ⟨u1, a1, hu1, ha1, rfl⟩
        refine (hL' _).mpr ⟨smul_mem hF hV hb ((hL' _).mp hx).1,
          VECTSP_1.smul V b u1, ALGSTR_0.mul F.toMultMagma b a1,
          sub_smul_mem hF hV hL hb hu1, mulF_mem hF hb ha1, ?_⟩
        rw [v_hvd hV b _ _ (mem_elem hb) (mem_elem (hL.2.1 u1 hu1))
              (VECTSP_1.smul_isElement V hF.1 hV.1 (mem_elem ha1) (mem_elem hv)),
            v_hsa hV b a1 v (mem_elem hb) (mem_elem ha1) (mem_elem hv)]
    rcases VECTSP_4.th34 hF hV hL'sub hL'ne hL'lc with ⟨WL', hWL', hWL'car⟩
    have hL'inter : L' ∩ W.carrier = zeroSing := by
      apply TARSKI.extensionality; intro x
      rw [XBOOLE_0.def4, TARSKI.def1]
      constructor
      · rintro ⟨hxL', hxW⟩
        rcases ((hL' x).mp hxL').2 with ⟨u, a, hu, ha, hxEq⟩
        by_cases ha0 : a = STRUCT_0.zero F.toZeroStr
        · rw [ha0, zero_smul hF hV hv, v_hrz hV u (mem_elem (hL.2.1 u hu))] at hxEq
          have huW : u ∈ W.carrier := hxEq ▸ hxW
          have hum : u ∈ zeroSing := hLW ▸ (XBOOLE_0.def4 _ _ u).mpr ⟨hu, huW⟩
          rw [hxEq]; exact (TARSKI.def1 _ u).mp hum
        · -- a ≠ 0.F gives b ∈ F with b * a = 1.F, hence v = b * (x - u) ∈ L + W, contradicting hvNot!
          have hali : ALGSTR_0.isAlmostLeftInvertible F.toMultLoopStr0 := hField.2.2.2.2.2.2.2.2.2.1
          rcases hali a (mem_elem ha) ha0 with ⟨b, hb_el, hba⟩
          have hb : b ∈ F.carrier := elem_mem hF.1 hb_el
          have hav : VECTSP_1.smul V a v = ALGSTR_0.sub V.toAddLoopStr x u := by
            have h1 := congrArg (fun z => ALGSTR_0.sub V.toAddLoopStr z u) hxEq
            have hue := mem_elem (hL.2.1 u hu)
            have have1 := VECTSP_1.smul_isElement V hF.1 hV.1 (mem_elem ha) (mem_elem hv)
            have h2 : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma u (VECTSP_1.smul V a v)) u =
                VECTSP_1.smul V a v := by
              rw [v_hab hV u _ hue have1]
              change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V a v) u)
                  (ALGSTR_0.neg V.toAddLoopStr u) = _
              rw [v_hadd hV _ u _ have1 hue (ALGSTR_0.neg_isElement V.toAddLoopStr u),
                  (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hue).1,
                  v_hrz hV _ have1]
            exact h2.symm.trans h1.symm
          have hvEq : v = ALGSTR_0.add V.toAddMagma
              (VECTSP_1.smul V b (ALGSTR_0.neg V.toAddLoopStr u))
              (VECTSP_1.smul V b x) := by
            have h1 : VECTSP_1.smul V b (VECTSP_1.smul V a v) = v := by
              rw [← v_hsa hV b a v (mem_elem hb) (mem_elem ha) (mem_elem hv), hba,
                  v_hsu hV v (mem_elem hv)]
            rw [← h1, hav]
            change VECTSP_1.smul V b (ALGSTR_0.add V.toAddMagma x (ALGSTR_0.neg V.toAddLoopStr u)) = _
            rw [v_hvd hV b x _ (mem_elem hb) (mem_elem (hW.2.1 x hxW))
                  (ALGSTR_0.neg_isElement V.toAddLoopStr u),
                v_hab hV _ _ (VECTSP_1.smul_isElement V hF.1 hV.1 (mem_elem hb) (mem_elem (hW.2.1 x hxW)))
                  (VECTSP_1.smul_isElement V hF.1 hV.1 (mem_elem hb) (ALGSTR_0.neg_isElement V.toAddLoopStr u))]
          have hvIn : v ∈ (subAdd hF hV hL hW).carrier :=
            (th1 hF hV hL hW).mpr ⟨_, _, sub_smul_mem hF hV hL hb (sub_neg_mem hV hL hu),
              sub_smul_mem hF hV hW hb hxW, hvEq⟩
          exact False.elim (hvNot hvIn)
      · intro hx0; rw [hx0]
        exact ⟨hLsubL' _ (sub_zero_mem hV hL), sub_zero_mem hV hW⟩
    have hL'X : L' ∈ X := (hX L').mpr ⟨Subspaces_mem.mpr ⟨WL', hWL', hWL'car.symm⟩, hL'inter⟩
    have hL'neq : L' ≠ L.carrier := fun heq =>
      hvNot (th2 hF hV hL hW (Or.inl (heq ▸ hvL')))
    exact hMax L' hL'X hL'neq hLsubL'
  exact ⟨L, hL, hAdd, hMeet⟩

/-- Mizar `VECTSP_5:37`: `V is_the_direct_sum_of W1, W2 → W2 is Linear_Compl of W1`. -/
theorem th37 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2) :
    isLinearCompl hF hV h1 h2 :=
  ⟨(th5 hF hV h2 h1).trans hds.1, (subMeet_comm hF hV h2 h1).trans hds.2⟩

/-- Mizar `VECTSP_5:38`: `L is Linear_Compl of W → V is_the_direct_sum_of L, W ∧ V is_the_direct_sum_of W, L`. -/
theorem th38 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) :
    isTheDirectSumOf hF hV hL hW ∧ isTheDirectSumOf hF hV hW hL :=
  ⟨hlc, th37 hF hV hL hW hlc⟩

/-- Mizar `VECTSP_5:39`: `L is Linear_Compl of W → W + L = V ∧ L + W = V`. -/
theorem th39 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) :
    subAdd hF hV hW hL = V ∧ subAdd hF hV hL hW = V :=
  ⟨(th38 hF hV hW hL hlc).2.1, hlc.1⟩

/-- Mizar `VECTSP_5:40`: `L is Linear_Compl of W → W /\ L = (0).V ∧ L /\ W = (0).V`. -/
theorem th40 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) :
    subMeet hF hV hW hL = VECTSP_4.ZeroSubspace hF hV ∧
    subMeet hF hV hL hW = VECTSP_4.ZeroSubspace hF hV :=
  ⟨(th38 hF hV hW hL hlc).2.2, hlc.2⟩

/-- Mizar `VECTSP_5:41`: `V is_the_direct_sum_of W1, W2 → V is_the_direct_sum_of W2, W1`. -/
theorem th41 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2) :
    isTheDirectSumOf hF hV h2 h1 :=
  th37 hF hV h1 h2 hds

/-- Mizar `VECTSP_5:42`: `V is_the_direct_sum_of (0).V, (Omega).V ∧ V is_the_direct_sum_of (Omega).V, (0).V`. -/
theorem th42 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    isTheDirectSumOf hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) (VECTSP_4.th24 hV) ∧
    isTheDirectSumOf hF hV (VECTSP_4.th24 hV) (VECTSP_4.ZeroSubspace_isSubspace hF hV) :=
  ⟨⟨(th10 hF hV).1, (th20 hF hV (VECTSP_4.th24 hV)).1⟩,
   ⟨(th10 hF hV).2, (th20 hF hV (VECTSP_4.th24 hV)).2⟩⟩

/-- Mizar `VECTSP_5:43`: `L is Linear_Compl of W → W is Linear_Compl of L`. -/
theorem th43 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) :
    isLinearCompl hF hV hL hW :=
  (th38 hF hV hW hL hlc).2

/-- Mizar `VECTSP_5:44`: `(0).V is Linear_Compl of (Omega).V ∧ (Omega).V is Linear_Compl of (0).V`. -/
theorem th44 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    isLinearCompl hF hV (VECTSP_4.th24 hV) (VECTSP_4.ZeroSubspace_isSubspace hF hV) ∧
    isLinearCompl hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) (VECTSP_4.th24 hV) :=
  th42 hF hV

/-- Mizar `VECTSP_5:45`: nonempty intersection of cosets of `W1` and `W2` is a coset of `W1 /\ W2`. -/
theorem th45 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    {C1 C2 : TarskiSet.{u}} (hC1 : VECTSP_4.isCoset V W1 C1) (hC2 : VECTSP_4.isCoset V W2 C2)
    (hmeets : C1 ∩ C2 ≠ (∅ : TarskiSet.{u})) :
    VECTSP_4.isCoset V (subMeet hF hV h1 h2) (C1 ∩ C2) := by
  rcases XBOOLE_0.th7 hmeets with ⟨v, hv⟩
  rcases (XBOOLE_0.def4 C1 C2 v).mp hv with ⟨hv1, hv2⟩
  have hvV : v ∈ V.carrier := by
    rcases hC1 with ⟨u1, hu1, rfl⟩
    rcases (VECTSP_4.th42 hV.1 h1 hu1).mp hv1 with ⟨w1, hw1, rfl⟩
    exact add_mem hV hu1 (h1.2.1 w1 hw1)
  have hC1eq : C1 = VECTSP_4.coset V v W1 := (VECTSP_4.th77 hV h1 hC1 hvV).mp hv1
  have hC2eq : C2 = VECTSP_4.coset V v W2 := (VECTSP_4.th77 hV h2 hC2 hvV).mp hv2
  refine ⟨v, hvV, ?_⟩
  rw [hC1eq, hC2eq]
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4, VECTSP_4.th42 hV.1 h1 hvV,
      VECTSP_4.th42 hV.1 h2 hvV,
      VECTSP_4.th42 hV.1 (subMeet_isSubspace hF hV h1 h2) hvV]
  constructor
  · rintro ⟨⟨w1, hw1, hx1⟩, ⟨w2, hw2, hx2⟩⟩
    have hw12 : w1 = w2 := RLVECT_1.th8 (v_hadd hV) (v_hrz hV) (v_hrc hV)
      (mem_elem hvV) (mem_elem (h1.2.1 w1 hw1)) (mem_elem (h2.2.1 w2 hw2)) (Or.inl (hx1.symm.trans hx2))
    exact ⟨w1, (th3 hF hV h1 h2).mpr ⟨hw1, hw12 ▸ hw2⟩, hx1⟩
  · rintro ⟨w, hw, hxw⟩
    rcases (th3 hF hV h1 h2).mp hw with ⟨hw1, hw2⟩
    exact ⟨⟨w, hw1, hxw⟩, ⟨w, hw2, hxw⟩⟩

/-- Mizar `VECTSP_5:46`: direct sum iff every coset of `W1` and coset of `W2` intersect in a singleton. -/
theorem th46 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    isTheDirectSumOf hF hV h1 h2 ↔
      ∀ C1 C2, VECTSP_4.isCoset V W1 C1 → VECTSP_4.isCoset V W2 C2 →
        ∃ v, v ∈ V.carrier ∧ C1 ∩ C2 = TARSKI.singleton v := by
  constructor
  · rintro ⟨hAdd, hMeet⟩ C1 C2 ⟨v1, hv1, rfl⟩ ⟨v2, hv2, rfl⟩
    have hdiff : ALGSTR_0.sub V.toAddLoopStr v2 v1 ∈ (subAdd hF hV h1 h2).carrier := by
      rw [hAdd]; exact sub_mem hV hv2 hv1
    rcases (th1 hF hV h1 h2).mp hdiff with ⟨u1, u2, hu1, hu2, hdiffEq⟩
    let v := ALGSTR_0.add V.toAddMagma v1 u1
    have hvV : v ∈ V.carrier := add_mem hV hv1 (h1.2.1 u1 hu1)
    have hvC1 : v ∈ VECTSP_4.coset V v1 W1 :=
      (VECTSP_4.th42 hV.1 h1 hv1).mpr ⟨u1, hu1, rfl⟩
    have hvC2 : v ∈ VECTSP_4.coset V v2 W2 := by
      refine (VECTSP_4.th42 hV.1 h2 hv2).mpr ⟨ALGSTR_0.neg V.toAddLoopStr u2, sub_neg_mem hV h2 hu2, ?_⟩
      have hv1e := mem_elem hv1; have hv2e := mem_elem hv2
      have hu1e := mem_elem (h1.2.1 u1 hu1); have hu2e := mem_elem (h2.2.1 u2 hu2)
      have h1' : ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 u1) u2 = v2 := by
        rw [v_hadd hV v1 u1 u2 hv1e hu1e hu2e, ← hdiffEq]
        change ALGSTR_0.add V.toAddMagma v1 (ALGSTR_0.add V.toAddMagma v2 (ALGSTR_0.neg V.toAddLoopStr v1)) = v2
        rw [v_hab hV v2 _ hv2e (ALGSTR_0.neg_isElement V.toAddLoopStr v1),
            ← v_hadd hV v1 _ v2 hv1e (ALGSTR_0.neg_isElement V.toAddLoopStr v1) hv2e,
            (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hv1e).1,
            (RLVECT_1.th4 (v_hadd hV) (v_hrz hV) (v_hrc hV) hv2e).2]
      have h2' := congrArg (fun z => ALGSTR_0.add V.toAddMagma z (ALGSTR_0.neg V.toAddLoopStr u2)) h1'
      rw [v_hadd hV _ u2 _ (mem_elem hvV) hu2e (ALGSTR_0.neg_isElement V.toAddLoopStr u2),
          (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hu2e).1,
          v_hrz hV _ (mem_elem hvV)] at h2'
      exact h2'
    refine ⟨v, hvV, TARSKI.extensionality (fun x => ?_)⟩
    rw [XBOOLE_0.def4, TARSKI.def1]
    constructor
    · rintro ⟨hx1, hx2⟩
      have hC1v : VECTSP_4.coset V v1 W1 = VECTSP_4.coset V v W1 :=
        (VECTSP_4.th77 hV h1 ⟨v1, hv1, rfl⟩ hvV).mp hvC1
      have hC2v : VECTSP_4.coset V v2 W2 = VECTSP_4.coset V v W2 :=
        (VECTSP_4.th77 hV h2 ⟨v2, hv2, rfl⟩ hvV).mp hvC2
      rw [hC1v, VECTSP_4.th42 hV.1 h1 hvV] at hx1
      rw [hC2v, VECTSP_4.th42 hV.1 h2 hvV] at hx2
      rcases hx1 with ⟨w1, hw1, rfl⟩
      rcases hx2 with ⟨w2, hw2, hxeq⟩
      have hw12 : w1 = w2 := RLVECT_1.th8 (v_hadd hV) (v_hrz hV) (v_hrc hV)
        (mem_elem hvV) (mem_elem (h1.2.1 w1 hw1)) (mem_elem (h2.2.1 w2 hw2)) (Or.inl hxeq)
      have hw1m : w1 ∈ (subMeet hF hV h1 h2).carrier := (th3 hF hV h1 h2).mpr ⟨hw1, hw12 ▸ hw2⟩
      rw [hMeet] at hw1m
      have hw10 : w1 = STRUCT_0.zero V.toZeroStr := (TARSKI.def1 _ w1).mp hw1m
      rw [hw10, v_hrz hV v (mem_elem hvV)]
    · intro hxv; rw [hxv]; exact ⟨hvC1, hvC2⟩
  · intro hall
    constructor
    · apply VECTSP_4.th29 (subAdd_isSubspace hF hV h1 h2) (VECTSP_4.th24 hV)
      apply TARSKI.extensionality; intro v
      refine ⟨fun hv => (subAdd_isSubspace hF hV h1 h2).2.1 v hv, fun hv => ?_⟩
      have hC1 : VECTSP_4.isCoset V W1 (VECTSP_4.coset V v W1) := ⟨v, hv, rfl⟩
      have hC2 : VECTSP_4.isCoset V W2 (VECTSP_4.coset V (STRUCT_0.zero V.toZeroStr) W2) :=
        ⟨STRUCT_0.zero V.toZeroStr, zero_mem hV, rfl⟩
      rcases hall _ _ hC1 hC2 with ⟨u, _, hinter⟩
      have huMem : u ∈ VECTSP_4.coset V v W1 ∩ VECTSP_4.coset V (STRUCT_0.zero V.toZeroStr) W2 := by
        rw [hinter]; exact (TARSKI.def1 u u).mpr rfl
      rcases (XBOOLE_0.def4 _ _ u).mp huMem with ⟨hu1, hu2⟩
      rcases (VECTSP_4.th42 hV.1 h1 hv).mp hu1 with ⟨w1, hw1, huEq1⟩
      rcases (VECTSP_4.th42 hV.1 h2 (zero_mem hV)).mp hu2 with ⟨w2, hw2, huEq2⟩
      rw [(RLVECT_1.th4 (v_hadd hV) (v_hrz hV) (v_hrc hV) (mem_elem (h2.2.1 w2 hw2))).2] at huEq2
      refine (th1 hF hV h1 h2).mpr ⟨ALGSTR_0.neg V.toAddLoopStr w1, w2,
        sub_neg_mem hV h1 hw1, hw2, ?_⟩
      have h12eq : ALGSTR_0.add V.toAddMagma v w1 = w2 := huEq1.symm.trans huEq2
      have h3 := congrArg (fun z => ALGSTR_0.add V.toAddMagma z (ALGSTR_0.neg V.toAddLoopStr w1)) h12eq
      have hw1e := mem_elem (h1.2.1 w1 hw1)
      rw [v_hadd hV v w1 _ (mem_elem hv) hw1e (ALGSTR_0.neg_isElement V.toAddLoopStr w1),
          (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hw1e).1,
          v_hrz hV v (mem_elem hv),
          v_hab hV w2 _ (mem_elem (h2.2.1 w2 hw2)) (ALGSTR_0.neg_isElement V.toAddLoopStr w1)] at h3
      exact h3
    · apply VECTSP_4.th29 (subMeet_isSubspace hF hV h1 h2) (VECTSP_4.ZeroSubspace_isSubspace hF hV)
      have hC1 : VECTSP_4.isCoset V W1 (VECTSP_4.coset V (STRUCT_0.zero V.toZeroStr) W1) :=
        ⟨STRUCT_0.zero V.toZeroStr, zero_mem hV, rfl⟩
      have hC2 : VECTSP_4.isCoset V W2 (VECTSP_4.coset V (STRUCT_0.zero V.toZeroStr) W2) :=
        ⟨STRUCT_0.zero V.toZeroStr, zero_mem hV, rfl⟩
      rcases hall _ _ hC1 hC2 with ⟨v, _, hinter⟩
      rw [VECTSP_4.th45 hV h1, VECTSP_4.th45 hV h2] at hinter
      have h0in : STRUCT_0.zero V.toZeroStr ∈ TARSKI.singleton v :=
        hinter ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨sub_zero_mem hV h1, sub_zero_mem hV h2⟩
      have hv0 : STRUCT_0.zero V.toZeroStr = v := (TARSKI.def1 v _).mp h0in
      rw [← hv0] at hinter
      exact hinter

/-- Mizar `VECTSP_5:47`: `W1 + W2 = V ↔ ∀ v ∈ V, ∃ v1 ∈ W1, v2 ∈ W2, v = v1 + v2`. -/
theorem th47 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    subAdd hF hV h1 h2 = V ↔
      ∀ v, v ∈ V.carrier → ∃ v1 v2, v1 ∈ W1.carrier ∧ v2 ∈ W2.carrier ∧
        v = ALGSTR_0.add V.toAddMagma v1 v2 := by
  constructor
  · intro heq v hv
    rw [← heq] at hv
    exact (th1 hF hV h1 h2).mp hv
  · intro hall
    apply VECTSP_4.th29 (subAdd_isSubspace hF hV h1 h2) (VECTSP_4.th24 hV)
    apply TARSKI.extensionality; intro v
    exact ⟨fun hv => (subAdd_isSubspace hF hV h1 h2).2.1 v hv,
           fun hv => (th1 hF hV h1 h2).mpr (hall v hv)⟩

/-- Mizar `VECTSP_5:48`: uniqueness of direct sum decomposition. -/
theorem th48 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2)
    {v v1 v2 u1 u2 : TarskiSet.{u}}
    (hv1 : v1 ∈ W1.carrier) (hu1 : u1 ∈ W1.carrier)
    (hv2 : v2 ∈ W2.carrier) (hu2 : u2 ∈ W2.carrier)
    (heq1 : v = ALGSTR_0.add V.toAddMagma v1 v2) (heq2 : v = ALGSTR_0.add V.toAddMagma u1 u2) :
    v1 = u1 ∧ v2 = u2 := by
  have heq : ALGSTR_0.add V.toAddMagma v1 v2 = ALGSTR_0.add V.toAddMagma u1 u2 := heq1.symm.trans heq2
  have hv1e := mem_elem (h1.2.1 v1 hv1); have hu1e := mem_elem (h1.2.1 u1 hu1)
  have hv2e := mem_elem (h2.2.1 v2 hv2); have hu2e := mem_elem (h2.2.1 u2 hu2)
  have hdiff : ALGSTR_0.sub V.toAddLoopStr v1 u1 = ALGSTR_0.sub V.toAddLoopStr u2 v2 := by
    have h1' := congrArg (fun z => ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u1)
        (ALGSTR_0.add V.toAddMagma z (ALGSTR_0.neg V.toAddLoopStr v2))) heq
    have hL : ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u1)
        (ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 v2) (ALGSTR_0.neg V.toAddLoopStr v2)) =
        ALGSTR_0.sub V.toAddLoopStr v1 u1 := by
      rw [v_hadd hV v1 v2 _ hv1e hv2e (ALGSTR_0.neg_isElement V.toAddLoopStr v2),
          (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hv2e).1,
          v_hrz hV v1 hv1e,
          v_hab hV _ v1 (ALGSTR_0.neg_isElement V.toAddLoopStr u1) hv1e]
      rfl
    have hR : ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr u1)
        (ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma u1 u2) (ALGSTR_0.neg V.toAddLoopStr v2)) =
        ALGSTR_0.sub V.toAddLoopStr u2 v2 := by
      rw [← v_hadd hV _ _ _ (ALGSTR_0.neg_isElement V.toAddLoopStr u1)
            (ALGSTR_0.add_isElement V.toAddMagma hu1e hu2e) (ALGSTR_0.neg_isElement V.toAddLoopStr v2),
          ← v_hadd hV _ u1 u2 (ALGSTR_0.neg_isElement V.toAddLoopStr u1) hu1e hu2e,
          (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hu1e).2,
          (RLVECT_1.th4 (v_hadd hV) (v_hrz hV) (v_hrc hV) hu2e).2]
      rfl
    exact hL.symm.trans (h1'.trans hR)
  have hmem : ALGSTR_0.sub V.toAddLoopStr v1 u1 ∈ (subMeet hF hV h1 h2).carrier :=
    (th3 hF hV h1 h2).mpr ⟨sub_sub_mem hV h1 hv1 hu1, hdiff ▸ sub_sub_mem hV h2 hu2 hv2⟩
  rw [hds.2] at hmem
  have h01 : ALGSTR_0.sub V.toAddLoopStr v1 u1 = STRUCT_0.zero V.toZeroStr := (TARSKI.def1 _ _).mp hmem
  have hvu1 : v1 = u1 := RLVECT_1.th21 (v_hadd hV) (v_hrz hV) (v_hrc hV) hv1e hu1e h01
  have h02 : ALGSTR_0.sub V.toAddLoopStr u2 v2 = STRUCT_0.zero V.toZeroStr := hdiff.symm.trans h01
  have hvu2 : u2 = v2 := RLVECT_1.th21 (v_hadd hV) (v_hrz hV) (v_hrc hV) hu2e hv2e h02
  exact ⟨hvu1, hvu2.symm⟩

/-- Mizar `VECTSP_5:49`: `W1 + W2 = V` and unique decomposition for some `v` implies direct sum. -/
theorem th49 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hAdd : subAdd hF hV h1 h2 = V)
    (huniq : ∃ v, v ∈ V.carrier ∧ ∀ v1 v2 u1 u2,
      v1 ∈ W1.carrier → u1 ∈ W1.carrier → v2 ∈ W2.carrier → u2 ∈ W2.carrier →
      v = ALGSTR_0.add V.toAddMagma v1 v2 → v = ALGSTR_0.add V.toAddMagma u1 u2 →
      v1 = u1 ∧ v2 = u2) :
    isTheDirectSumOf hF hV h1 h2 := by
  refine ⟨hAdd, VECTSP_4.th29 (subMeet_isSubspace hF hV h1 h2) (VECTSP_4.ZeroSubspace_isSubspace hF hV) ?_⟩
  rcases huniq with ⟨v, hv, hu⟩
  have hvAdd : v ∈ (subAdd hF hV h1 h2).carrier := hAdd.symm ▸ hv
  rcases (th1 hF hV h1 h2).mp hvAdd with ⟨v1, v2, hv1, hv2, hveq⟩
  apply TARSKI.extensionality; intro x
  rw [th3 hF hV h1 h2]; change x ∈ W1.carrier ∧ x ∈ W2.carrier ↔ x ∈ TARSKI.singleton (STRUCT_0.zero V.toZeroStr); rw [TARSKI.def1]
  constructor
  · rintro ⟨hx1, hx2⟩
    have h1e := mem_elem (h1.2.1 v1 hv1); have h2e := mem_elem (h2.2.1 v2 hv2)
    have hxe := mem_elem (h1.2.1 x hx1)
    have hveq2 : v = ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v1 x)
        (ALGSTR_0.sub V.toAddLoopStr v2 x) := by
      rw [hveq]; unfold ALGSTR_0.sub; rw [v_hadd hV v1 x _ h1e hxe (ALGSTR_0.add_isElement V.toAddMagma h2e (ALGSTR_0.neg_isElement V.toAddLoopStr x))]
      change ALGSTR_0.add V.toAddMagma v1 v2 =
        ALGSTR_0.add V.toAddMagma v1 (ALGSTR_0.add V.toAddMagma x
          (ALGSTR_0.add V.toAddMagma v2 (ALGSTR_0.neg V.toAddLoopStr x)))
      rw [v_hab hV v2 _ h2e (ALGSTR_0.neg_isElement V.toAddLoopStr x),
          ← v_hadd hV x _ v2 hxe (ALGSTR_0.neg_isElement V.toAddLoopStr x) h2e,
          (RLVECT_1.th5 (v_hadd hV) (v_hrz hV) (v_hrc hV) hxe).1,
          (RLVECT_1.th4 (v_hadd hV) (v_hrz hV) (v_hrc hV) h2e).2]
    have h1eq := (hu v1 v2 (ALGSTR_0.add V.toAddMagma v1 x) (ALGSTR_0.sub V.toAddLoopStr v2 x)
      hv1 (sub_add_mem hV h1 hv1 hx1) hv2 (sub_sub_mem hV h2 hv2 hx2) hveq hveq2).1
    have h1eq' : ALGSTR_0.add V.toAddMagma v1 x = ALGSTR_0.add V.toAddMagma v1 (STRUCT_0.zero V.toZeroStr) :=
      h1eq.symm.trans (v_hrz hV v1 h1e).symm
    exact RLVECT_1.th8 (v_hadd hV) (v_hrz hV) (v_hrc hV) h1e hxe (mem_elem (zero_mem hV)) (Or.inl h1eq')
  · intro hx0; rw [hx0]; exact ⟨sub_zero_mem hV h1, sub_zero_mem hV h2⟩

/-- Mizar `VECTSP_5:def 6`: direct-sum decomposition `v |-- (W1, W2)` in `[:V.carrier, V.carrier:]`. -/
noncomputable def decomp {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2) (v : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if hv : v ∈ V.carrier then
    let hex : ∃ t, t ∈ ZFMISC_1.product V.carrier V.carrier ∧
        v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t) ∧
        XTUPLE_0.fst t ∈ W1.carrier ∧ XTUPLE_0.snd t ∈ W2.carrier := by
      rcases (th47 hF hV h1 h2).mp hds.1 v hv with ⟨v1, v2, hv1, hv2, hveq⟩
      refine ⟨TARSKI.pair v1 v2, (ZFMISC_1.def2 _ _ _).mpr ⟨v1, v2, h1.2.1 v1 hv1, h2.2.1 v2 hv2, rfl⟩, ?_⟩
      rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
      exact ⟨hveq, hv1, hv2⟩
    Classical.choose hex
  else
    TARSKI.pair (STRUCT_0.zero V.toZeroStr) (STRUCT_0.zero V.toZeroStr)

theorem decomp_spec {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    decomp hF hV h1 h2 hds v ∈ ZFMISC_1.product V.carrier V.carrier ∧
    v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst (decomp hF hV h1 h2 hds v))
        (XTUPLE_0.snd (decomp hF hV h1 h2 hds v)) ∧
    XTUPLE_0.fst (decomp hF hV h1 h2 hds v) ∈ W1.carrier ∧
    XTUPLE_0.snd (decomp hF hV h1 h2 hds v) ∈ W2.carrier := by
  unfold decomp
  rw [dite_eq_left hv]
  exact Classical.choose_spec (show ∃ t, t ∈ ZFMISC_1.product V.carrier V.carrier ∧
      v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t) ∧
      XTUPLE_0.fst t ∈ W1.carrier ∧ XTUPLE_0.snd t ∈ W2.carrier by
    rcases (th47 hF hV h1 h2).mp hds.1 v hv with ⟨v1, v2, hv1, hv2, hveq⟩
    refine ⟨TARSKI.pair v1 v2, (ZFMISC_1.def2 _ _ _).mpr ⟨v1, v2, h1.2.1 v1 hv1, h2.2.1 v2 hv2, rfl⟩, ?_⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact ⟨hveq, hv1, hv2⟩)

theorem decomp_unique {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2) {v t : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (ht : t ∈ ZFMISC_1.product V.carrier V.carrier)
    (hsum : v = ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t))
    (ht1 : XTUPLE_0.fst t ∈ W1.carrier) (ht2 : XTUPLE_0.snd t ∈ W2.carrier) :
    t = decomp hF hV h1 h2 hds v := by
  have hs := decomp_spec hF hV h1 h2 hds hv
  rcases (ZFMISC_1.def2 _ _ _).mp ht with ⟨a, b, _, _, rfl⟩
  rcases (ZFMISC_1.def2 _ _ _).mp hs.1 with ⟨c, d, _, _, hcd⟩
  rw [XTUPLE_0.fst_pair] at hsum ht1; rw [XTUPLE_0.snd_pair] at hsum ht2
  have h1' := hs.2.1; have hc := hs.2.2.1; have hd := hs.2.2.2
  rw [hcd] at h1' hc hd; rw [XTUPLE_0.fst_pair] at h1' hc; rw [XTUPLE_0.snd_pair] at h1' hd
  rcases th48 hF hV h1 h2 hds ht1 hc ht2 hd hsum h1' with ⟨rfl, rfl⟩
  exact hcd.symm

/-- Mizar `VECTSP_5:50`: `(v |-- (W1, W2))`1 = (v |-- (W2, W1))`2`. -/
theorem th50 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hF hV h1 h2 hds v) =
      XTUPLE_0.snd (decomp hF hV h2 h1 (th41 hF hV h1 h2 hds) v) := by
  have hs1 := decomp_spec hF hV h1 h2 hds hv
  have hs2 := decomp_spec hF hV h2 h1 (th41 hF hV h1 h2 hds) hv
  have heq2 : v = ALGSTR_0.add V.toAddMagma
      (XTUPLE_0.snd (decomp hF hV h2 h1 (th41 hF hV h1 h2 hds) v))
      (XTUPLE_0.fst (decomp hF hV h2 h1 (th41 hF hV h1 h2 hds) v)) :=
    hs2.2.1.trans (v_hab hV _ _ (mem_elem (h2.2.1 _ hs2.2.2.1)) (mem_elem (h1.2.1 _ hs2.2.2.2)))
  exact (th48 hF hV h1 h2 hds hs1.2.2.1 hs2.2.2.2 hs1.2.2.2 hs2.2.2.1 hs1.2.1 heq2).1

/-- Mizar `VECTSP_5:51`: `(v |-- (W1, W2))`2 = (v |-- (W2, W1))`1`. -/
theorem th51 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V)
    (hds : isTheDirectSumOf hF hV h1 h2) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.snd (decomp hF hV h1 h2 hds v) =
      XTUPLE_0.fst (decomp hF hV h2 h1 (th41 hF hV h1 h2 hds) v) :=
  (th50 hF hV h2 h1 (th41 hF hV h1 h2 hds) hv).symm

/-- Mizar `VECTSP_5:52`: uniqueness of `v |-- (W, L)` for a linear complement `L`. -/
theorem th52 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) {v t : TarskiSet.{u}} (hv : v ∈ V.carrier)
    (ht : t ∈ ZFMISC_1.product V.carrier V.carrier)
    (hsum : ALGSTR_0.add V.toAddMagma (XTUPLE_0.fst t) (XTUPLE_0.snd t) = v)
    (ht1 : XTUPLE_0.fst t ∈ W.carrier) (ht2 : XTUPLE_0.snd t ∈ L.carrier) :
    t = decomp hF hV hW hL (th38 hF hV hW hL hlc).2 v :=
  decomp_unique hF hV hW hL (th38 hF hV hW hL hlc).2 hv ht hsum.symm ht1 ht2

/-- Mizar `VECTSP_5:53`: `(v |-- (W, L))`1 + (v |-- (W, L))`2 = v`. -/
theorem th53 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma
      (XTUPLE_0.fst (decomp hF hV hW hL (th38 hF hV hW hL hlc).2 v))
      (XTUPLE_0.snd (decomp hF hV hW hL (th38 hF hV hW hL hlc).2 v)) = v :=
  (decomp_spec hF hV hW hL (th38 hF hV hW hL hlc).2 hv).2.1.symm

/-- Mizar `VECTSP_5:54`: `(v |-- (W, L))`1 ∈ W ∧ (v |-- (W, L))`2 ∈ L`. -/
theorem th54 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hF hV hW hL (th38 hF hV hW hL hlc).2 v) ∈ W.carrier ∧
    XTUPLE_0.snd (decomp hF hV hW hL (th38 hF hV hW hL hlc).2 v) ∈ L.carrier :=
  (decomp_spec hF hV hW hL (th38 hF hV hW hL hlc).2 hv).2.2

/-- Mizar `VECTSP_5:55`: `(v |-- (W, L))`1 = (v |-- (L, W))`2`. -/
theorem th55 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.fst (decomp hF hV hW hL (th38 hF hV hW hL hlc).2 v) =
      XTUPLE_0.snd (decomp hF hV hL hW hlc v) :=
  th50 hF hV hW hL (th38 hF hV hW hL hlc).2 hv

/-- Mizar `VECTSP_5:56`: `(v |-- (W, L))`2 = (v |-- (L, W))`1`. -/
theorem th56 {F : ALGSTR_0.DoubleLoopStr.{u}} {V W L : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (hW : VECTSP_4.isSubspace W V) (hL : VECTSP_4.isSubspace L V)
    (hlc : isLinearCompl hF hV hW hL) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    XTUPLE_0.snd (decomp hF hV hW hL (th38 hF hV hW hL hlc).2 v) =
      XTUPLE_0.fst (decomp hF hV hL hW hlc v) :=
  th51 hF hV hW hL (th38 hF hV hW hL hlc).2 hv

-- ============================================================================
-- Section 3: Lattice of Subspaces (Def7 - Def8 & Th57 - Th62)
-- ============================================================================

theorem SubJoin_ex {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f (Subspaces V) ∧
      ∀ W1 W2, (h1 : VECTSP_4.isSubspace W1 V) → (h2 : VECTSP_4.isSubspace W2 V) →
        BINOP_1.apply2 f W1.carrier W2.carrier = (subAdd hF hV h1 h2).carrier := by
  classical
  let G : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun A1 A2 =>
    if h : A1 ∈ Subspaces V ∧ A2 ∈ Subspaces V then
      let h1 := Subspaces_mem.mp h.1
      let h2 := Subspaces_mem.mp h.2
      (subAdd hF hV (Classical.choose_spec h1).1 (Classical.choose_spec h2).1).carrier
    else
      V.carrier
  have hGmem : ∀ p, p ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) →
      G (XTUPLE_0.fst p) (XTUPLE_0.snd p) ∈ Subspaces V := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨A1, A2, hA1, hA2, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    dsimp only [G]; rw [dite_eq_left ⟨hA1, hA2⟩]
    exact Subspaces_mem.mpr ⟨_, subAdd_isSubspace hF hV _ _, rfl⟩
  have hSne : Subspaces V ≠ (∅ : TarskiSet.{u}) := Subspaces_nonempty hV
  have hPne : ZFMISC_1.product (Subspaces V) (Subspaces V) ≠ (∅ : TarskiSet.{u}) := by
    have hm : TARSKI.pair V.carrier V.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨V.carrier, V.carrier, th36 hV, th36 hV, rfl⟩
    intro h; rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  rcases FUNCT_2.sch_LambdaD (ZFMISC_1.product (Subspaces V) (Subspaces V)) (Subspaces V) hPne hSne (fun p => G (XTUPLE_0.fst p) (XTUPLE_0.snd p)) hGmem with
    ⟨f, hf, hfapp⟩
  refine ⟨f, hf, fun W1 W2 h1 h2 => ?_⟩
  have hW1S : W1.carrier ∈ Subspaces V := Subspaces_mem.mpr ⟨W1, h1, rfl⟩
  have hW2S : W2.carrier ∈ Subspaces V := Subspaces_mem.mpr ⟨W2, h2, rfl⟩
  have hp : TARSKI.pair W1.carrier W2.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨W1.carrier, W2.carrier, hW1S, hW2S, rfl⟩
  unfold BINOP_1.apply2
  rw [hfapp _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  dsimp only [G]; rw [dite_eq_left ⟨hW1S, hW2S⟩]
  have h1' := Classical.choose_spec (Subspaces_mem.mp hW1S)
  have h2' := Classical.choose_spec (Subspaces_mem.mp hW2S)
  have hW1eq : Classical.choose (Subspaces_mem.mp hW1S) = W1 := VECTSP_4.th29 h1'.1 h1 h1'.2
  have hW2eq : Classical.choose (Subspaces_mem.mp hW2S) = W2 := VECTSP_4.th29 h2'.1 h2 h2'.2
  apply TARSKI.extensionality; intro x
  rw [th1 hF hV h1'.1 h2'.1, th1 hF hV h1 h2, hW1eq, hW2eq]

/-- Mizar `VECTSP_5:def 7`: `SubJoin V`, join binary operation on `Subspaces V`. -/
noncomputable def SubJoin {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) : TarskiSet.{u} :=
  Classical.choose (SubJoin_ex hF hV)

theorem SubJoin_isBinOp {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    BINOP_1.isBinOp (SubJoin hF hV) (Subspaces V) :=
  (Classical.choose_spec (SubJoin_ex hF hV)).1

theorem SubJoin_apply {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    BINOP_1.apply2 (SubJoin hF hV) W1.carrier W2.carrier = (subAdd hF hV h1 h2).carrier :=
  (Classical.choose_spec (SubJoin_ex hF hV)).2 W1 W2 h1 h2

theorem SubMeet_ex {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    ∃ f : TarskiSet.{u}, BINOP_1.isBinOp f (Subspaces V) ∧
      ∀ W1 W2, (h1 : VECTSP_4.isSubspace W1 V) → (h2 : VECTSP_4.isSubspace W2 V) →
        BINOP_1.apply2 f W1.carrier W2.carrier = (subMeet hF hV h1 h2).carrier := by
  classical
  let G : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} := fun A1 A2 =>
    if h : A1 ∈ Subspaces V ∧ A2 ∈ Subspaces V then
      let h1 := Subspaces_mem.mp h.1
      let h2 := Subspaces_mem.mp h.2
      (subMeet hF hV (Classical.choose_spec h1).1 (Classical.choose_spec h2).1).carrier
    else
      V.carrier
  have hGmem : ∀ p, p ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) →
      G (XTUPLE_0.fst p) (XTUPLE_0.snd p) ∈ Subspaces V := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨A1, A2, hA1, hA2, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    dsimp only [G]; rw [dite_eq_left ⟨hA1, hA2⟩]
    exact Subspaces_mem.mpr ⟨_, subMeet_isSubspace hF hV _ _, rfl⟩
  have hSne : Subspaces V ≠ (∅ : TarskiSet.{u}) := Subspaces_nonempty hV
  have hPne : ZFMISC_1.product (Subspaces V) (Subspaces V) ≠ (∅ : TarskiSet.{u}) := by
    have hm : TARSKI.pair V.carrier V.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨V.carrier, V.carrier, th36 hV, th36 hV, rfl⟩
    intro h; rw [h] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  rcases FUNCT_2.sch_LambdaD (ZFMISC_1.product (Subspaces V) (Subspaces V)) (Subspaces V) hPne hSne (fun p => G (XTUPLE_0.fst p) (XTUPLE_0.snd p)) hGmem with
    ⟨f, hf, hfapp⟩
  refine ⟨f, hf, fun W1 W2 h1 h2 => ?_⟩
  have hW1S : W1.carrier ∈ Subspaces V := Subspaces_mem.mpr ⟨W1, h1, rfl⟩
  have hW2S : W2.carrier ∈ Subspaces V := Subspaces_mem.mpr ⟨W2, h2, rfl⟩
  have hp : TARSKI.pair W1.carrier W2.carrier ∈ ZFMISC_1.product (Subspaces V) (Subspaces V) :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨W1.carrier, W2.carrier, hW1S, hW2S, rfl⟩
  unfold BINOP_1.apply2
  rw [hfapp _ hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  dsimp only [G]; rw [dite_eq_left ⟨hW1S, hW2S⟩]
  have h1' := Classical.choose_spec (Subspaces_mem.mp hW1S)
  have h2' := Classical.choose_spec (Subspaces_mem.mp hW2S)
  rw [subMeet_carrier, subMeet_carrier, h1'.2, h2'.2]

/-- Mizar `VECTSP_5:def 8`: `SubMeet V`, meet binary operation on `Subspaces V`. -/
noncomputable def SubMeet {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) : TarskiSet.{u} :=
  Classical.choose (SubMeet_ex hF hV)

theorem SubMeet_isBinOp {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    BINOP_1.isBinOp (SubMeet hF hV) (Subspaces V) :=
  (Classical.choose_spec (SubMeet_ex hF hV)).1

theorem SubMeet_apply {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V)
    (h1 : VECTSP_4.isSubspace W1 V) (h2 : VECTSP_4.isSubspace W2 V) :
    BINOP_1.apply2 (SubMeet hF hV) W1.carrier W2.carrier = (subMeet hF hV h1 h2).carrier :=
  (Classical.choose_spec (SubMeet_ex hF hV)).2 W1 W2 h1 h2

/-- `LattStr (# Subspaces(V), SubJoin(V), SubMeet(V) #)`. -/
noncomputable def SubspaceLattice {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) : LATTICES.LattStr.{u} :=
  { carrier := Subspaces V
    L_join := SubJoin hF hV
    hJoin := SubJoin_isBinOp hF hV
    L_meet := SubMeet hF hV
    hMeet := SubMeet_isBinOp hF hV }

/-- Mizar `VECTSP_5:57`: `LattStr (# Subspaces(V), SubJoin(V), SubMeet(V) #)` is a `Lattice`. -/
theorem th57 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    LATTICES.isLattice (SubspaceLattice hF hV) := by
  refine ⟨Subspaces_nonempty hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubJoin hF hV) W1.carrier W2.carrier =
           BINOP_1.apply2 (SubJoin hF hV) W2.carrier W1.carrier
    rw [SubJoin_apply hF hV h1 h2, SubJoin_apply hF hV h2 h1, th5 hF hV h1 h2]
  · intro a b c ha hb hc
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    rcases Subspaces_mem.mp hc with ⟨W3, h3, rfl⟩
    change BINOP_1.apply2 (SubJoin hF hV) W1.carrier (BINOP_1.apply2 (SubJoin hF hV) W2.carrier W3.carrier) =
           BINOP_1.apply2 (SubJoin hF hV) (BINOP_1.apply2 (SubJoin hF hV) W1.carrier W2.carrier) W3.carrier
    rw [SubJoin_apply hF hV h2 h3, SubJoin_apply hF hV h1 (subAdd_isSubspace hF hV h2 h3),
        SubJoin_apply hF hV h1 h2, SubJoin_apply hF hV (subAdd_isSubspace hF hV h1 h2) h3,
        th6 hF hV h1 h2 h3]
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubJoin hF hV) (BINOP_1.apply2 (SubMeet hF hV) W1.carrier W2.carrier) W2.carrier = W2.carrier
    rw [SubMeet_apply hF hV h1 h2, SubJoin_apply hF hV (subMeet_isSubspace hF hV h1 h2) h2,
        th24 hF hV h1 h2]
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubMeet hF hV) W1.carrier W2.carrier =
           BINOP_1.apply2 (SubMeet hF hV) W2.carrier W1.carrier
    rw [SubMeet_apply hF hV h1 h2, SubMeet_apply hF hV h2 h1, subMeet_comm hF hV h1 h2]
  · intro a b c ha hb hc
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    rcases Subspaces_mem.mp hc with ⟨W3, h3, rfl⟩
    change BINOP_1.apply2 (SubMeet hF hV) W1.carrier (BINOP_1.apply2 (SubMeet hF hV) W2.carrier W3.carrier) =
           BINOP_1.apply2 (SubMeet hF hV) (BINOP_1.apply2 (SubMeet hF hV) W1.carrier W2.carrier) W3.carrier
    rw [SubMeet_apply hF hV h2 h3, SubMeet_apply hF hV h1 (subMeet_isSubspace hF hV h2 h3),
        SubMeet_apply hF hV h1 h2, SubMeet_apply hF hV (subMeet_isSubspace hF hV h1 h2) h3,
        th14 hF hV h1 h2 h3]
  · intro a b ha hb
    rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
    rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
    change BINOP_1.apply2 (SubMeet hF hV) W1.carrier (BINOP_1.apply2 (SubJoin hF hV) W1.carrier W2.carrier) = W1.carrier
    rw [SubJoin_apply hF hV h1 h2, SubMeet_apply hF hV h1 (subAdd_isSubspace hF hV h1 h2),
        th25 hF hV h1 h2]

/-- Mizar `VECTSP_5:58`: `SubspaceLattice` is a `0_Lattice` (lower-bounded). -/
theorem th58 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    LATTICES.isLowerBounded (SubspaceLattice hF hV).toMeetSemiLattStr := by
  refine ⟨(VECTSP_4.ZeroSubspace hF hV).carrier,
    Subspaces_mem.mpr ⟨VECTSP_4.ZeroSubspace hF hV, VECTSP_4.ZeroSubspace_isSubspace hF hV, rfl⟩,
    fun a ha => ?_⟩
  rcases Subspaces_mem.mp ha with ⟨W, hW, rfl⟩
  change BINOP_1.apply2 (SubMeet hF hV) (VECTSP_4.ZeroSubspace hF hV).carrier W.carrier =
           (VECTSP_4.ZeroSubspace hF hV).carrier ∧
         BINOP_1.apply2 (SubMeet hF hV) W.carrier (VECTSP_4.ZeroSubspace hF hV).carrier =
           (VECTSP_4.ZeroSubspace hF hV).carrier
  rw [SubMeet_apply hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW,
      SubMeet_apply hF hV hW (VECTSP_4.ZeroSubspace_isSubspace hF hV),
      (th20 hF hV hW).1, (th20 hF hV hW).2]
  exact ⟨rfl, rfl⟩

/-- Mizar `VECTSP_5:59`: `SubspaceLattice` is a `1_Lattice` (upper-bounded). -/
theorem th59 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    LATTICES.isUpperBounded (SubspaceLattice hF hV).toJoinSemiLattStr := by
  refine ⟨V.carrier, th36 hV, fun a ha => ?_⟩
  rcases Subspaces_mem.mp ha with ⟨W, hW, rfl⟩
  change BINOP_1.apply2 (SubJoin hF hV) V.carrier W.carrier = V.carrier ∧
         BINOP_1.apply2 (SubJoin hF hV) W.carrier V.carrier = V.carrier
  rw [SubJoin_apply hF hV (VECTSP_4.th24 hV) hW, SubJoin_apply hF hV hW (VECTSP_4.th24 hV),
      (th11 hF hV hW).1, (th11 hF hV hW).2]
  exact ⟨rfl, rfl⟩

/-- Mizar `VECTSP_5:60`: `SubspaceLattice` is a `01_Lattice` (bounded). -/
theorem th60 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    LATTICES.isBounded (SubspaceLattice hF hV) :=
  ⟨th58 hF hV, th59 hF hV⟩

/-- Mizar `VECTSP_5:61`: `SubspaceLattice` is an `M_Lattice` (modular). -/
theorem th61 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hF : VECTSP_4.isRing F) (hV : VECTSP_1.isVectSp V) :
    LATTICES.isModular (SubspaceLattice hF hV) := by
  intro a b c ha hb hc hac
  rcases Subspaces_mem.mp ha with ⟨W1, h1, rfl⟩
  rcases Subspaces_mem.mp hb with ⟨W2, h2, rfl⟩
  rcases Subspaces_mem.mp hc with ⟨W3, h3, rfl⟩
  change BINOP_1.apply2 (SubJoin hF hV) W1.carrier W3.carrier = W3.carrier at hac
  rw [SubJoin_apply hF hV h1 h3] at hac
  have h13 : VECTSP_4.isSubspace W1 W3 :=
    (th8 hF hV h1 h3).mpr (VECTSP_4.th29 (subAdd_isSubspace hF hV h1 h3) h3 hac)
  change BINOP_1.apply2 (SubJoin hF hV) W1.carrier (BINOP_1.apply2 (SubMeet hF hV) W2.carrier W3.carrier) =
         BINOP_1.apply2 (SubMeet hF hV) (BINOP_1.apply2 (SubJoin hF hV) W1.carrier W2.carrier) W3.carrier
  rw [SubMeet_apply hF hV h2 h3, SubJoin_apply hF hV h1 (subMeet_isSubspace hF hV h2 h3),
      SubJoin_apply hF hV h1 h2, SubMeet_apply hF hV (subAdd_isSubspace hF hV h1 h2) h3,
      th30 hF hV h1 h2 h3 h13]

/-- Mizar `VECTSP_5:62`: for a field `F`, `SubspaceLattice` is a `C_Lattice` (complemented). -/
theorem th62 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hField : VECTSP_1.isField F) (hV : VECTSP_1.isVectSp V) :
    LATTICES.isComplemented (SubspaceLattice (VECTSP_4.isField_isRing hField) hV) := by
  have hF : VECTSP_4.isRing F := VECTSP_4.isField_isRing hField
  intro a ha
  rcases Subspaces_mem.mp ha with ⟨W, hW, rfl⟩
  rcases exists_linear_compl hField hV hW with ⟨L, hL, hlc⟩
  have hBot : LATTICES.Bottom (SubspaceLattice hF hV).toMeetSemiLattStr =
      (VECTSP_4.ZeroSubspace hF hV).carrier := by
    apply (LATTICES.Bottom_unique (th58 hF hV)
      (Subspaces_mem.mpr ⟨VECTSP_4.ZeroSubspace hF hV, VECTSP_4.ZeroSubspace_isSubspace hF hV, rfl⟩)
      (fun x hx => ?_)).symm
    rcases Subspaces_mem.mp hx with ⟨W', hW', rfl⟩
    change BINOP_1.apply2 (SubMeet hF hV) (VECTSP_4.ZeroSubspace hF hV).carrier W'.carrier =
             (VECTSP_4.ZeroSubspace hF hV).carrier ∧
           BINOP_1.apply2 (SubMeet hF hV) W'.carrier (VECTSP_4.ZeroSubspace hF hV).carrier =
             (VECTSP_4.ZeroSubspace hF hV).carrier
    rw [SubMeet_apply hF hV (VECTSP_4.ZeroSubspace_isSubspace hF hV) hW',
        SubMeet_apply hF hV hW' (VECTSP_4.ZeroSubspace_isSubspace hF hV),
        (th20 hF hV hW').1, (th20 hF hV hW').2]
    exact ⟨rfl, rfl⟩
  have hTop : LATTICES.Top (SubspaceLattice hF hV).toJoinSemiLattStr = V.carrier := by
    apply (LATTICES.Top_unique (th59 hF hV) (th36 hV) (fun x hx => ?_)).symm
    rcases Subspaces_mem.mp hx with ⟨W', hW', rfl⟩
    change BINOP_1.apply2 (SubJoin hF hV) V.carrier W'.carrier = V.carrier ∧
           BINOP_1.apply2 (SubJoin hF hV) W'.carrier V.carrier = V.carrier
    rw [SubJoin_apply hF hV (VECTSP_4.th24 hV) hW', SubJoin_apply hF hV hW' (VECTSP_4.th24 hV),
        (th11 hF hV hW').1, (th11 hF hV hW').2]
    exact ⟨rfl, rfl⟩
  refine ⟨L.carrier, Subspaces_mem.mpr ⟨L, hL, rfl⟩, ?_, ?_, ?_, ?_⟩
  · change BINOP_1.apply2 (SubJoin hF hV) L.carrier W.carrier = _
    rw [SubJoin_apply hF hV hL hW, hlc.1, hTop]
  · change BINOP_1.apply2 (SubJoin hF hV) W.carrier L.carrier = _
    rw [SubJoin_apply hF hV hW hL, (th39 hF hV hW hL hlc).1, hTop]
  · change BINOP_1.apply2 (SubMeet hF hV) L.carrier W.carrier = _
    rw [SubMeet_apply hF hV hL hW, hlc.2, hBot]
  · change BINOP_1.apply2 (SubMeet hF hV) W.carrier L.carrier = _
    rw [SubMeet_apply hF hV hW hL, (th40 hF hV hW hL hlc).1, hBot]

end VECTSP_5
