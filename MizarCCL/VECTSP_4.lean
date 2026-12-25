module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.VECTSP_1

/-!
# VECTSP_4 — Subspaces and Cosets of Subspaces in Vector Space

Faithful translation of Mizar MML `VECTSP_4` (Wojciech A. Trybulec).
Covers linearly closed subsets (`Def1`, `th1`–`th7`), subspaces (`Def2`, `th8`–`th34`),
trivial and full subspaces (`Def3`–`Def4`, `th35`–`th41`), and cosets of subspaces
(`Def5`–`Def6`, `th42`–`th82`).
-/

@[expose] public section

namespace VECTSP_4

-- ============================================================================
-- Local Helpers
-- ============================================================================

/-- Ring axioms needed for `VECTSP_4` (matches Mizar's `doubleLoopStr` adjectives). -/
def isRing (F : ALGSTR_0.DoubleLoopStr.{u}) : Prop :=
  F.carrier ≠ ∅ ∧
  RLVECT_1.isAddAssociative F.toAddMagma ∧
  RLVECT_1.isRightZeroed F.toAddLoopStr ∧
  ALGSTR_0.isRightComplementable F.toAddLoopStr ∧
  RLVECT_1.isAbelian F.toAddMagma ∧
  GROUP_1.isAssociative F.toMultMagma ∧
  VECTSP_1.isWellUnital F.toMultLoopStr ∧
  VECTSP_1.isDistributive F

theorem isField_isRing {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) : isRing F :=
  ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1,
   hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1⟩

private theorem mem_elem {M : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ M.carrier) : STRUCT_0.isElement x M :=
  SUBSET_1.isElement_of hx

private theorem elem_mem {M : STRUCT_0.OneSorted.{u}} (hne : M.carrier ≠ ∅)
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x M) : x ∈ M.carrier :=
  SUBSET_1.isElement_mem (fun h => hne (XBOOLE_0.empty_eq h)) hx

theorem zero_mem {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hVne : V.carrier ≠ ∅) : STRUCT_0.zero V.toZeroStr ∈ V.carrier :=
  elem_mem hVne V.zeroF_elem

private theorem zeroF_mem {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅) :
    STRUCT_0.zero F.toZeroStr ∈ F.carrier :=
  elem_mem hFne F.zeroF_elem

private theorem oneF_mem {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅) :
    STRUCT_0.one F.toOneStr ∈ F.carrier :=
  elem_mem hFne F.oneF_elem

private theorem add_mem {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hVne : V.carrier ≠ ∅) {u v : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma u v ∈ V.carrier :=
  elem_mem hVne (ALGSTR_0.add_isElement V.toAddMagma (mem_elem hu) (mem_elem hv))

private theorem neg_mem {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hVne : V.carrier ≠ ∅) (v : TarskiSet.{u}) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ V.carrier :=
  elem_mem hVne (ALGSTR_0.neg_isElement V.toAddLoopStr v)

private theorem sub_mem {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hVne : V.carrier ≠ ∅) {u v : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (_hv : v ∈ V.carrier) :
    ALGSTR_0.sub V.toAddLoopStr u v ∈ V.carrier :=
  add_mem hVne hu (neg_mem hVne v)

private theorem smul_mem {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hFne : F.carrier ≠ ∅) (hVne : V.carrier ≠ ∅) {a v : TarskiSet.{u}}
    (ha : a ∈ F.carrier) (hv : v ∈ V.carrier) :
    VECTSP_1.smul V a v ∈ V.carrier :=
  elem_mem hVne (VECTSP_1.smul_isElement V hFne hVne (mem_elem ha) (mem_elem hv))

private theorem v_add_zero {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma v (STRUCT_0.zero V.toZeroStr) = v :=
  hV.2.2.2.1 v (mem_elem hv)

private theorem v_zero_add {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (STRUCT_0.zero V.toZeroStr) v = v :=
  (hV.2.1 (STRUCT_0.zero V.toZeroStr) v (mem_elem (zero_mem hV.1)) (mem_elem hv)).trans
    (v_add_zero hV hv)

private theorem v_add_comm {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma u v = ALGSTR_0.add V.toAddMagma v u :=
  hV.2.1 u v (mem_elem hu) (mem_elem hv)

private theorem v_add_assoc {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {u v w : TarskiSet.{u}}
    (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) (hw : w ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma u v) w =
      ALGSTR_0.add V.toAddMagma u (ALGSTR_0.add V.toAddMagma v w) :=
  hV.2.2.1 u v w (mem_elem hu) (mem_elem hv) (mem_elem hw)

private theorem v_add_neg {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr v) = STRUCT_0.zero V.toZeroStr :=
  (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hv)).1

private theorem v_neg_add {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr v) v = STRUCT_0.zero V.toZeroStr :=
  (v_add_comm hV (neg_mem hV.1 v) hv).trans (v_add_neg hV hv)

private theorem v_neg_neg {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ALGSTR_0.neg V.toAddLoopStr (ALGSTR_0.neg V.toAddLoopStr v) = v :=
  RLVECT_1.th17 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hv)

private theorem v_add_cancel_left {F : ALGSTR_0.DoubleLoopStr.{u}}
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a u v : TarskiSet.{u}} (ha : a ∈ V.carrier) (hu : u ∈ V.carrier) (hv : v ∈ V.carrier)
    (h : ALGSTR_0.add V.toAddMagma a u = ALGSTR_0.add V.toAddMagma a v) : u = v := by
  have h1 := congrArg (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr a)) h
  rw [← v_add_assoc hV (neg_mem hV.1 a) ha hu, ← v_add_assoc hV (neg_mem hV.1 a) ha hv,
      v_neg_add hV ha, v_zero_add hV hu, v_zero_add hV hv] at h1
  exact h1

private theorem v_th14 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hv : v ∈ V.carrier) :
    VECTSP_1.smul V (STRUCT_0.zero F.toZeroStr) v = STRUCT_0.zero V.toZeroStr ∧
    VECTSP_1.smul V (ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr)) v =
      ALGSTR_0.neg V.toAddLoopStr v ∧
    VECTSP_1.smul V a (STRUCT_0.zero V.toZeroStr) = STRUCT_0.zero V.toZeroStr :=
  VECTSP_1.th14 hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
    hV.2.2.2.2.2.1 hV.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2 (mem_elem ha) (mem_elem hv)

private theorem restrict_isFunction {f : TarskiSet.{u}} (A : TarskiSet.{u})
    (hf : FUNCT_1.isFunction f) : FUNCT_1.isFunction (RELAT_1.restrict f A) :=
  ⟨RELAT_1.restrict_isRelation f A, fun x y1 y2 h1 h2 =>
    hf.2 x y1 y2 ((RELAT_1.def11 f A x y1).mp h1).2 ((RELAT_1.def11 f A x y2).mp h2).2⟩

private theorem restrict_apply {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ RELAT_1.dom f) (hxA : x ∈ A) :
    FUNCT_1.apply (RELAT_1.restrict f A) x = FUNCT_1.apply f x :=
  FUNCT_1.th47 hf.2 ((RELAT_1.th61 (R := f) (X := A)).symm ▸ (XBOOLE_0.def4 _ _ x).mpr ⟨hx, hxA⟩)

theorem restrict_add_binOp {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hVne : V.carrier ≠ ∅) {D : TarskiSet.{u}} (hDsub : D ⊆ V.carrier)
    (hcl : ∀ x y, x ∈ D → y ∈ D → ALGSTR_0.add V.toAddMagma x y ∈ D) :
    BINOP_1.isBinOp (RELAT_1.restrict V.addF (ZFMISC_1.product D D)) D := by
  have hfn := restrict_isFunction (ZFMISC_1.product D D) V.addF_binOp.1.1
  have hdomV : RELAT_1.dom V.addF = ZFMISC_1.product V.carrier V.carrier := V.addF_binOp.2.1 hVne
  have hsubDom : ZFMISC_1.product D D ⊆ RELAT_1.dom V.addF := by
    rw [hdomV]; intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨x, y, hx, hy, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨hDsub x hx, hDsub y hy⟩
  have hdom : RELAT_1.dom (RELAT_1.restrict V.addF (ZFMISC_1.product D D)) =
      ZFMISC_1.product D D := RELAT_1.th62 hsubDom
  have hrel : RELSET_1.isRelationOf (RELAT_1.restrict V.addF (ZFMISC_1.product D D))
      (ZFMISC_1.product D D) D := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, w, rfl⟩
    have hpDD : p ∈ ZFMISC_1.product D D := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨w, hz⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hpDD with ⟨x, y, hx, hy, rfl⟩
    have hw : w = ALGSTR_0.add V.toAddMagma x y := by
      have h1 : w = FUNCT_1.apply (RELAT_1.restrict V.addF (ZFMISC_1.product D D)) (TARSKI.pair x y) :=
        hfn.2 _ w _ hz (FUNCT_1.def2.1 ((RELAT_1.dom_iff _ _).mpr ⟨w, hz⟩))
      rw [h1, restrict_apply V.addF_binOp.1.1 (hsubDom _ hpDD) hpDD]; rfl
    exact ZFMISC_1.th87.mpr ⟨hpDD, hw ▸ hcl x y hx hy⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun hD0 => by
    subst hD0; apply XBOOLE_0.empty_eq; rintro ⟨p, hp⟩
    rcases hfn.1 p hp with ⟨q, _, rfl⟩
    have hq : q ∈ ZFMISC_1.product ∅ ∅ := hdom ▸ (RELAT_1.dom_iff _ q).mpr ⟨_, hp⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hq with ⟨x, _, hx, _, _⟩
    exact (XBOOLE_0.empty_iff x).mp hx⟩

theorem restrict_lmult_func {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    (hVne : V.carrier ≠ ∅) {D : TarskiSet.{u}} (hDsub : D ⊆ V.carrier)
    (hcl : ∀ a v, a ∈ F.carrier → v ∈ D → VECTSP_1.smul V a v ∈ D) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict V.lmult (ZFMISC_1.product F.carrier D))
      (ZFMISC_1.product F.carrier D) D := by
  have hfn := restrict_isFunction (ZFMISC_1.product F.carrier D) V.lmult_func.1.1
  have hdomV : RELAT_1.dom V.lmult = ZFMISC_1.product F.carrier V.carrier := V.lmult_func.2.1 hVne
  have hsubDom : ZFMISC_1.product F.carrier D ⊆ RELAT_1.dom V.lmult := by
    rw [hdomV]; intro p hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, v, ha, hv, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨ha, hDsub v hv⟩
  have hdom : RELAT_1.dom (RELAT_1.restrict V.lmult (ZFMISC_1.product F.carrier D)) =
      ZFMISC_1.product F.carrier D := RELAT_1.th62 hsubDom
  have hrel : RELSET_1.isRelationOf (RELAT_1.restrict V.lmult (ZFMISC_1.product F.carrier D))
      (ZFMISC_1.product F.carrier D) D := by
    intro z hz
    rcases hfn.1 z hz with ⟨p, w, rfl⟩
    have hpFD : p ∈ ZFMISC_1.product F.carrier D := hdom ▸ (RELAT_1.dom_iff _ p).mpr ⟨w, hz⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hpFD with ⟨a, v, ha, hv, rfl⟩
    have hw : w = VECTSP_1.smul V a v := by
      have h1 : w = FUNCT_1.apply (RELAT_1.restrict V.lmult (ZFMISC_1.product F.carrier D)) (TARSKI.pair a v) :=
        hfn.2 _ w _ hz (FUNCT_1.def2.1 ((RELAT_1.dom_iff _ _).mpr ⟨w, hz⟩))
      rw [h1, restrict_apply V.lmult_func.1.1 (hsubDom _ hpFD) hpFD]; rfl
    exact ZFMISC_1.th87.mpr ⟨hpFD, hw ▸ hcl a v ha hv⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom, fun hD0 => by
    subst hD0; apply XBOOLE_0.empty_eq; rintro ⟨p, hp⟩
    rcases hfn.1 p hp with ⟨q, _, rfl⟩
    have hq : q ∈ ZFMISC_1.product F.carrier ∅ := hdom ▸ (RELAT_1.dom_iff _ q).mpr ⟨_, hp⟩
    rcases (ZFMISC_1.def2 _ _ _).mp hq with ⟨_, v, _, hv, _⟩
    exact (XBOOLE_0.empty_iff v).mp hv⟩

-- ============================================================================
-- Section 1: Linearly Closed Subsets (VECTSP_4:Def1, Th1–Th7)
-- ============================================================================

/-- Mizar `VECTSP_4:def 1`: `V1` is linearly closed in `V`. -/
def isLinearlyClosed {F : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} F)
    (V1 : TarskiSet.{u}) : Prop :=
  (∀ v u, v ∈ V.carrier → u ∈ V.carrier → v ∈ V1 → u ∈ V1 →
    ALGSTR_0.add V.toAddMagma v u ∈ V1) ∧
  (∀ a v, a ∈ F.carrier → v ∈ V.carrier → v ∈ V1 → VECTSP_1.smul V a v ∈ V1)

/-- Mizar `VECTSP_4:1` (`Th1`): nonempty linearly closed subset contains `0.V`. -/
theorem th1 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 : TarskiSet.{u}} (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ ∅)
    (hcl : isLinearlyClosed V V1) :
    STRUCT_0.zero V.toZeroStr ∈ V1 := by
  rcases XBOOLE_0.th7 hne with ⟨v, hv1⟩
  have hv := hsub v hv1
  have h0v := hcl.2 (STRUCT_0.zero F.toZeroStr) v (zeroF_mem hF.1) hv hv1
  rwa [(v_th14 hF hV (zeroF_mem hF.1) hv).1] at h0v

/-- Mizar `VECTSP_4:2` (`Th2`): linearly closed subset is closed under negation. -/
theorem th2 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 : TarskiSet.{u}} (hcl : isLinearlyClosed V V1)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) (hv1 : v ∈ V1) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ V1 := by
  have hneg1 : ALGSTR_0.neg F.toAddLoopStr (STRUCT_0.one F.toOneStr) ∈ F.carrier :=
    elem_mem hF.1 (ALGSTR_0.neg_isElement F.toAddLoopStr (STRUCT_0.one F.toOneStr))
  have h := hcl.2 _ v hneg1 hv hv1
  rwa [(v_th14 hF hV (oneF_mem hF.1) hv).2.1] at h

/-- Mizar `VECTSP_4:3`: linearly closed subset is closed under subtraction. -/
theorem th3 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 : TarskiSet.{u}} (hcl : isLinearlyClosed V V1)
    {v u : TarskiSet.{u}} (hv : v ∈ V.carrier) (hu : u ∈ V.carrier)
    (hv1 : v ∈ V1) (hu1 : u ∈ V1) :
    ALGSTR_0.sub V.toAddLoopStr v u ∈ V1 :=
  hcl.1 v (ALGSTR_0.neg V.toAddLoopStr u) hv (neg_mem hV.1 u) hv1 (th2 hF hV hcl hu hu1)

/-- Mizar `VECTSP_4:4` (`Th4`): `{0.V}` is linearly closed. -/
theorem th4 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V) :
    isLinearlyClosed V (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) := by
  constructor
  · intro v u _ _ hv hu
    rw [(TARSKI.def1 _ v).mp hv, (TARSKI.def1 _ u).mp hu, v_add_zero hV (zero_mem hV.1)]
    exact (TARSKI.def1 _ _).mpr rfl
  · intro a v ha _ hv
    rw [(TARSKI.def1 _ v).mp hv, (v_th14 hF hV ha (zero_mem hV.1)).2.2]
    exact (TARSKI.def1 _ _).mpr rfl

/-- Mizar `VECTSP_4:5`: `V.carrier` is linearly closed. -/
theorem th5 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVne : V.carrier ≠ ∅) :
    isLinearlyClosed V V.carrier :=
  ⟨fun _ _ hv hu _ _ => add_mem hVne hv hu, fun _ _ ha hv _ => smul_mem hFne hVne ha hv⟩

/-- Mizar `VECTSP_4:6`: pointwise sum of linearly closed subsets is linearly closed. -/
theorem th6 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 V2 V3 : TarskiSet.{u}}
    (h1 : isLinearlyClosed V V1) (h2 : isLinearlyClosed V V2)
    (h3 : ∀ x, x ∈ V3 ↔ ∃ v u, v ∈ V.carrier ∧ u ∈ V.carrier ∧ v ∈ V1 ∧ u ∈ V2 ∧
      x = ALGSTR_0.add V.toAddMagma v u) :
    isLinearlyClosed V V3 := by
  constructor
  · intro x y _ _ hx hy
    rcases (h3 x).mp hx with ⟨v1, u1, hv1, hu1, hv1m, hu1m, rfl⟩
    rcases (h3 y).mp hy with ⟨v2, u2, hv2, hu2, hv2m, hu2m, rfl⟩
    refine (h3 _).mpr ⟨ALGSTR_0.add V.toAddMagma v1 v2, ALGSTR_0.add V.toAddMagma u1 u2,
      add_mem hV.1 hv1 hv2, add_mem hV.1 hu1 hu2,
      h1.1 v1 v2 hv1 hv2 hv1m hv2m, h2.1 u1 u2 hu1 hu2 hu1m hu2m, ?_⟩
    rw [v_add_assoc hV hv1 hu1 (add_mem hV.1 hv2 hu2),
        ← v_add_assoc hV hu1 hv2 hu2, v_add_comm hV hu1 hv2,
        v_add_assoc hV hv2 hu1 hu2, ← v_add_assoc hV hv1 hv2 (add_mem hV.1 hu1 hu2)]
  · intro a x ha _ hx
    rcases (h3 x).mp hx with ⟨v, u, hv, hu, hvm, hum, rfl⟩
    refine (h3 _).mpr ⟨VECTSP_1.smul V a v, VECTSP_1.smul V a u,
      smul_mem hFne hV.1 ha hv, smul_mem hFne hV.1 ha hu,
      h1.2 a v ha hv hvm, h2.2 a u ha hu hum, ?_⟩
    exact hV.2.2.2.2.2.1 a v u (mem_elem ha) (mem_elem hv) (mem_elem hu)

/-- Mizar `VECTSP_4:7`: intersection of linearly closed subsets is linearly closed. -/
theorem th7 {F : STRUCT_0.OneSorted.{u}} {V : VECTSP_1.VectSpStr.{u} F}
    {V1 V2 : TarskiSet.{u}} (h1 : isLinearlyClosed V V1) (h2 : isLinearlyClosed V V2) :
    isLinearlyClosed V (V1 ∩ V2) :=
  ⟨fun v u hv hu hv12 hu12 => (XBOOLE_0.def4 _ _ _).mpr
    ⟨h1.1 v u hv hu ((XBOOLE_0.def4 _ _ v).mp hv12).1 ((XBOOLE_0.def4 _ _ u).mp hu12).1,
     h2.1 v u hv hu ((XBOOLE_0.def4 _ _ v).mp hv12).2 ((XBOOLE_0.def4 _ _ u).mp hu12).2⟩,
   fun a v ha hv hv12 => (XBOOLE_0.def4 _ _ _).mpr
    ⟨h1.2 a v ha hv ((XBOOLE_0.def4 _ _ v).mp hv12).1,
     h2.2 a v ha hv ((XBOOLE_0.def4 _ _ v).mp hv12).2⟩⟩

-- ============================================================================
-- Section 2: Subspaces (VECTSP_4:Def2, Th8–Th34)
-- ============================================================================

/-- Mizar `VECTSP_4:def 2`: `W` is a subspace of `V`. -/
def isSubspace {F : ALGSTR_0.DoubleLoopStr.{u}} (W V : VECTSP_1.VectSpStr.{u} F.toOneSorted) : Prop :=
  VECTSP_1.isVectSp W ∧
  W.carrier ⊆ V.carrier ∧
  STRUCT_0.zero W.toZeroStr = STRUCT_0.zero V.toZeroStr ∧
  W.addF = RELAT_1.restrict V.addF (ZFMISC_1.product W.carrier W.carrier) ∧
  W.lmult = RELAT_1.restrict V.lmult (ZFMISC_1.product F.carrier W.carrier)

/-- Mizar `VECTSP_4:8`: `x ∈ W1 ∧ W1 is Subspace of W2 → x ∈ W2`. -/
theorem th8 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h : isSubspace W1 W2) {x : TarskiSet.{u}} (hx : x ∈ W1.carrier) : x ∈ W2.carrier :=
  h.2.1 x hx

/-- Mizar `VECTSP_4:9` (`Th9`): `x ∈ W → x ∈ V`. -/
theorem th9 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h : isSubspace W V) {x : TarskiSet.{u}} (hx : x ∈ W.carrier) : x ∈ V.carrier :=
  h.2.1 x hx

/-- Mizar `VECTSP_4:10` (`Th10`): every element of `W` is an element of `V`. -/
theorem th10 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h : isSubspace W V) {w : TarskiSet.{u}} (hw : STRUCT_0.isElement w W.toOneSorted) :
    STRUCT_0.isElement w V.toOneSorted :=
  mem_elem (h.2.1 w (elem_mem h.1.1 hw))

/-- Mizar `VECTSP_4:11`: `0.W = 0.V`. -/
theorem th11 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h : isSubspace W V) : STRUCT_0.zero W.toZeroStr = STRUCT_0.zero V.toZeroStr :=
  h.2.2.1

/-- Mizar `VECTSP_4:12`: `0.W1 = 0.W2`. -/
theorem th12 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    STRUCT_0.zero W1.toZeroStr = STRUCT_0.zero W2.toZeroStr :=
  h1.2.2.1.trans h2.2.2.1.symm

/-- Mizar `VECTSP_4:13` (`Th13`): subspace addition agrees with ambient addition. -/
theorem th13 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hVne : V.carrier ≠ ∅) (hW : isSubspace W V)
    {w1 w2 : TarskiSet.{u}} (hw1 : w1 ∈ W.carrier) (hw2 : w2 ∈ W.carrier) :
    ALGSTR_0.add W.toAddMagma w1 w2 = ALGSTR_0.add V.toAddMagma w1 w2 := by
  change FUNCT_1.apply W.addF (TARSKI.pair w1 w2) = FUNCT_1.apply V.addF (TARSKI.pair w1 w2)
  rw [hW.2.2.2.1]
  exact restrict_apply V.addF_binOp.1.1
    (V.addF_binOp.2.1 hVne ▸ ZFMISC_1.th87.mpr ⟨hW.2.1 w1 hw1, hW.2.1 w2 hw2⟩)
    (ZFMISC_1.th87.mpr ⟨hw1, hw2⟩)

/-- Mizar `VECTSP_4:14` (`Th14`): subspace scalar multiplication agrees with ambient. -/
theorem th14 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hVne : V.carrier ≠ ∅) (hW : isSubspace W V)
    {a w : TarskiSet.{u}} (ha : a ∈ F.carrier) (hw : w ∈ W.carrier) :
    VECTSP_1.smul W a w = VECTSP_1.smul V a w := by
  change FUNCT_1.apply W.lmult (TARSKI.pair a w) = FUNCT_1.apply V.lmult (TARSKI.pair a w)
  rw [hW.2.2.2.2]
  exact restrict_apply V.lmult_func.1.1
    (V.lmult_func.2.1 hVne ▸ ZFMISC_1.th87.mpr ⟨ha, hW.2.1 w hw⟩)
    (ZFMISC_1.th87.mpr ⟨ha, hw⟩)

/-- Mizar `VECTSP_4:15` (`Th15`): subspace negation agrees with ambient negation. -/
theorem th15 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {w : TarskiSet.{u}} (hw : w ∈ W.carrier) :
    ALGSTR_0.neg V.toAddLoopStr w = ALGSTR_0.neg W.toAddLoopStr w := by
  have hnegW : ALGSTR_0.neg W.toAddLoopStr w ∈ W.carrier := neg_mem hW.1.1 w
  have heq : ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V.toAddLoopStr w) =
      ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg W.toAddLoopStr w) := by
    rw [v_add_neg hV (hW.2.1 w hw), ← th13 hV.1 hW hw hnegW, v_add_neg hW.1 hw, hW.2.2.1]
  exact v_add_cancel_left hV (hW.2.1 w hw) (neg_mem hV.1 w) (hW.2.1 _ hnegW) heq

/-- Mizar `VECTSP_4:16` (`Th16`): subspace subtraction agrees with ambient subtraction. -/
theorem th16 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {w1 w2 : TarskiSet.{u}} (hw1 : w1 ∈ W.carrier) (hw2 : w2 ∈ W.carrier) :
    ALGSTR_0.sub W.toAddLoopStr w1 w2 = ALGSTR_0.sub V.toAddLoopStr w1 w2 := by
  change ALGSTR_0.add W.toAddMagma w1 (ALGSTR_0.neg W.toAddLoopStr w2) =
    ALGSTR_0.add V.toAddMagma w1 (ALGSTR_0.neg V.toAddLoopStr w2)
  rw [th13 hV.1 hW hw1 (neg_mem hW.1.1 w2), th15 hV hW hw2]

/-- Mizar `VECTSP_4:17` (`Th17`): `0.V ∈ W`. -/
theorem th17 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hW : isSubspace W V) : STRUCT_0.zero V.toZeroStr ∈ W.carrier :=
  hW.2.2.1 ▸ zero_mem hW.1.1

/-- Mizar `VECTSP_4:18`: `0.W1 ∈ W2`. -/
theorem th18 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    STRUCT_0.zero W1.toZeroStr ∈ W2.carrier :=
  h1.2.2.1.symm ▸ th17 h2

/-- Mizar `VECTSP_4:19`: `0.W ∈ V`. -/
theorem th19 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hW : isSubspace W V) : STRUCT_0.zero W.toZeroStr ∈ V.carrier :=
  hW.2.1 _ (zero_mem hW.1.1)

/-- Mizar `VECTSP_4:20` (`Th20`): `u ∈ W ∧ v ∈ W → u + v ∈ W`. -/
theorem th20 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hVne : V.carrier ≠ ∅) (hW : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ W.carrier) (hv : v ∈ W.carrier) :
    ALGSTR_0.add V.toAddMagma u v ∈ W.carrier :=
  th13 hVne hW hu hv ▸ add_mem hW.1.1 hu hv

/-- Mizar `VECTSP_4:21` (`Th21`): `v ∈ W → a * v ∈ W`. -/
theorem th21 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hVne : V.carrier ≠ ∅) (hW : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hv : v ∈ W.carrier) :
    VECTSP_1.smul V a v ∈ W.carrier :=
  th14 hVne hW ha hv ▸ smul_mem hFne hW.1.1 ha hv

/-- Mizar `VECTSP_4:22` (`Th22`): `v ∈ W → -v ∈ W`. -/
theorem th22 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ W.carrier) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ W.carrier :=
  (th15 hV hW hv).symm ▸ neg_mem hW.1.1 v

/-- Mizar `VECTSP_4:23` (`Th23`): `u ∈ W ∧ v ∈ W → u - v ∈ W`. -/
theorem th23 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ W.carrier) (hv : v ∈ W.carrier) :
    ALGSTR_0.sub V.toAddLoopStr u v ∈ W.carrier :=
  th20 hV.1 hW hu (th22 hV hW hv)

/-- Mizar `VECTSP_4:24` (`Th24`): `V is Subspace of V`. -/
theorem th24 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : isSubspace V V :=
  ⟨hV, fun _ h => h, rfl,
   (RELAT_1.th68 V.addF_binOp.1.1.1 (V.addF_binOp.2.1 hV.1 ▸ fun _ h => h)).symm,
   (RELAT_1.th68 V.lmult_func.1.1.1 (V.lmult_func.2.1 hV.1 ▸ fun _ h => h)).symm⟩

/-- Mizar `VECTSP_4:25` (`Th25`): mutual subspaces are equal. -/
theorem th25 {F : ALGSTR_0.DoubleLoopStr.{u}} {V X : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace V X) (h2 : isSubspace X V) : V = X := by
  have hc : V.carrier = X.carrier := XBOOLE_0.def10.mpr ⟨h1.2.1, h2.2.1⟩
  have hz : V.ZeroF = X.ZeroF := h1.2.2.1
  have ha : V.addF = X.addF := by
    rw [h1.2.2.2.1, hc]
    exact RELAT_1.th68 X.addF_binOp.1.1.1 (X.addF_binOp.2.1 h2.1.1 ▸ fun _ h => h)
  have hl : V.lmult = X.lmult := by
    rw [h1.2.2.2.2, hc]
    exact RELAT_1.th68 X.lmult_func.1.1.1 (X.lmult_func.2.1 h2.1.1 ▸ fun _ h => h)
  rcases V with ⟨⟨⟨⟨c1⟩, a1, _⟩, z1, _⟩, l1, _⟩
  rcases X with ⟨⟨⟨⟨c2⟩, a2, _⟩, z2, _⟩, l2, _⟩
  change c1 = c2 at hc; change a1 = a2 at hz; change z1 = z2 at ha; change l1 = l2 at hl
  subst hc; subst hz; subst ha; subst hl; rfl

/-- Mizar `VECTSP_4:26` (`Th26`): subspace relation is transitive. -/
theorem th26 {F : ALGSTR_0.DoubleLoopStr.{u}} {V X Y : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace V X) (h2 : isSubspace X Y) : isSubspace V Y := by
  refine ⟨h1.1, fun x hx => h2.2.1 x (h1.2.1 x hx), h1.2.2.1.trans h2.2.2.1, ?_, ?_⟩
  · rw [h1.2.2.2.1, h2.2.2.2.1]
    exact RELAT_1.th74 (fun p hp => by
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨h1.2.1 a ha, h1.2.1 b hb⟩)
  · rw [h1.2.2.2.2, h2.2.2.2.2]
    exact RELAT_1.th74 (fun p hp => by
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨ha, h1.2.1 b hb⟩)

/-- Mizar `VECTSP_4:27` (`Th27`): `W1.carrier ⊆ W2.carrier → W1 is Subspace of W2`. -/
theorem th27 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) (hsub : W1.carrier ⊆ W2.carrier) :
    isSubspace W1 W2 := by
  refine ⟨h1.1, hsub, th12 h1 h2, ?_, ?_⟩
  · rw [h1.2.2.2.1, h2.2.2.2.1]
    exact (RELAT_1.th74 (fun p hp => by
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hsub a ha, hsub b hb⟩)).symm
  · rw [h1.2.2.2.2, h2.2.2.2.2]
    exact (RELAT_1.th74 (fun p hp => by
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨ha, hsub b hb⟩)).symm

/-- Mizar `VECTSP_4:28`: pointwise inclusion implies subspace. -/
theorem th28 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    (hsub : ∀ v, v ∈ W1.carrier → v ∈ W2.carrier) : isSubspace W1 W2 :=
  th27 h1 h2 hsub

/-- Mizar `VECTSP_4:29` (`Th29`): equal carriers imply equal subspaces. -/
theorem th29 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) (hc : W1.carrier = W2.carrier) : W1 = W2 :=
  th25 (th27 h1 h2 (hc ▸ fun _ h => h)) (th27 h2 h1 (hc ▸ fun _ h => h))

/-- Mizar `VECTSP_4:30` (`Th30`): pointwise carrier equivalence implies equal subspaces. -/
theorem th30 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    (hiff : ∀ v, v ∈ W1.carrier ↔ v ∈ W2.carrier) : W1 = W2 :=
  th29 h1 h2 (TARSKI.extensionality hiff)

/-- Mizar `VECTSP_4:31`: `W.carrier = V.carrier → W = V`. -/
theorem th31 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V) (hc : W.carrier = V.carrier) : W = V :=
  th29 hW (th24 hV) hc

/-- Mizar `VECTSP_4:32`: `(∀ v ∈ V, v ∈ W) → W = V`. -/
theorem th32 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    (hall : ∀ v, v ∈ V.carrier → v ∈ W.carrier) : W = V :=
  th31 hV hW (XBOOLE_0.def10.mpr ⟨hW.2.1, hall⟩)

/-- Mizar `VECTSP_4:33`: the carrier of a subspace is linearly closed. -/
theorem th33 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVne : V.carrier ≠ ∅)
    (hW : isSubspace W V) : isLinearlyClosed V W.carrier :=
  ⟨fun _ _ _ _ hu hv => th20 hVne hW hu hv, fun _ _ ha _ hv => th21 hFne hVne hW ha hv⟩

/-- Construct a subspace from a nonempty linearly closed subset. -/
noncomputable def mkSubspace {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 : TarskiSet.{u}} (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ ∅)
    (hcl : isLinearlyClosed V V1) : VECTSP_1.VectSpStr.{u} F.toOneSorted :=
  { carrier := V1
    addF := RELAT_1.restrict V.addF (ZFMISC_1.product V1 V1)
    addF_binOp := restrict_add_binOp hV.1 hsub (fun x y hx hy => hcl.1 x y (hsub x hx) (hsub y hy) hx hy)
    ZeroF := STRUCT_0.zero V.toZeroStr
    zeroF_elem := SUBSET_1.isElement_of (th1 hF hV hsub hne hcl)
    lmult := RELAT_1.restrict V.lmult (ZFMISC_1.product F.carrier V1)
    lmult_func := restrict_lmult_func hV.1 hsub (fun a v ha hv => hcl.2 a v ha (hsub v hv) hv) }

theorem mkSubspace_isSubspace {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 : TarskiSet.{u}} (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ ∅)
    (hcl : isLinearlyClosed V V1) :
    isSubspace (mkSubspace hF hV hsub hne hcl) V := by
  let W := mkSubspace hF hV hsub hne hcl
  have haddEq : ∀ x y, x ∈ V1 → y ∈ V1 → ALGSTR_0.add W.toAddMagma x y = ALGSTR_0.add V.toAddMagma x y :=
    fun x y hx hy => restrict_apply V.addF_binOp.1.1
      (V.addF_binOp.2.1 hV.1 ▸ ZFMISC_1.th87.mpr ⟨hsub x hx, hsub y hy⟩)
      (ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  have hsmulEq : ∀ a x, a ∈ F.carrier → x ∈ V1 → VECTSP_1.smul W a x = VECTSP_1.smul V a x :=
    fun a x ha hx => restrict_apply V.lmult_func.1.1
      (V.lmult_func.2.1 hV.1 ▸ ZFMISC_1.th87.mpr ⟨ha, hsub x hx⟩)
      (ZFMISC_1.th87.mpr ⟨ha, hx⟩)
  have h0W : STRUCT_0.zero V.toZeroStr ∈ V1 := th1 hF hV hsub hne hcl
  refine ⟨⟨hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hsub, rfl, rfl, rfl⟩
  · intro x y hx hy
    have hx1 := elem_mem hne hx; have hy1 := elem_mem hne hy
    rw [haddEq x y hx1 hy1, haddEq y x hy1 hx1]
    exact v_add_comm hV (hsub x hx1) (hsub y hy1)
  · intro x y z hx hy hz
    have hx1 := elem_mem hne hx; have hy1 := elem_mem hne hy; have hz1 := elem_mem hne hz
    have hxy := hcl.1 x y (hsub x hx1) (hsub y hy1) hx1 hy1
    have hyz := hcl.1 y z (hsub y hy1) (hsub z hz1) hy1 hz1
    rw [haddEq x y hx1 hy1, haddEq _ z hxy hz1, haddEq y z hy1 hz1, haddEq x _ hx1 hyz]
    exact v_add_assoc hV (hsub x hx1) (hsub y hy1) (hsub z hz1)
  · intro x hx
    have hx1 := elem_mem hne hx
    change ALGSTR_0.add W.toAddMagma x (STRUCT_0.zero V.toZeroStr) = x
    rw [haddEq x _ hx1 h0W]; exact v_add_zero hV (hsub x hx1)
  · intro x hx
    have hx1 := elem_mem hne hx
    have hnx1 : ALGSTR_0.neg V.toAddLoopStr x ∈ V1 := th2 hF hV hcl (hsub x hx1) hx1
    exact ⟨ALGSTR_0.neg V.toAddLoopStr x, mem_elem hnx1,
      (haddEq x _ hx1 hnx1).trans (v_add_neg hV (hsub x hx1))⟩
  · intro a x y ha hx hy
    have haF := elem_mem hF.1 ha; have hx1 := elem_mem hne hx; have hy1 := elem_mem hne hy
    rw [haddEq x y hx1 hy1, hsmulEq a _ haF (hcl.1 x y (hsub x hx1) (hsub y hy1) hx1 hy1),
        hsmulEq a x haF hx1, hsmulEq a y haF hy1,
        haddEq _ _ (hcl.2 a x haF (hsub x hx1) hx1) (hcl.2 a y haF (hsub y hy1) hy1)]
    exact hV.2.2.2.2.2.1 a x y ha (mem_elem (hsub x hx1)) (mem_elem (hsub y hy1))
  · intro a b x ha hb hx
    have haF := elem_mem hF.1 ha; have hbF := elem_mem hF.1 hb; have hx1 := elem_mem hne hx
    have habF : ALGSTR_0.add F.toAddMagma a b ∈ F.carrier :=
      elem_mem hF.1 (ALGSTR_0.add_isElement F.toAddMagma ha hb)
    rw [hsmulEq _ x habF hx1, hsmulEq a x haF hx1, hsmulEq b x hbF hx1,
        haddEq _ _ (hcl.2 a x haF (hsub x hx1) hx1) (hcl.2 b x hbF (hsub x hx1) hx1)]
    exact hV.2.2.2.2.2.2.1 a b x ha hb (mem_elem (hsub x hx1))
  · intro a b x ha hb hx
    have haF := elem_mem hF.1 ha; have hbF := elem_mem hF.1 hb; have hx1 := elem_mem hne hx
    have habF : ALGSTR_0.mul F.toMultMagma a b ∈ F.carrier :=
      elem_mem hF.1 (ALGSTR_0.mul_isElement F.toMultMagma ha hb)
    rw [hsmulEq _ x habF hx1, hsmulEq b x hbF hx1,
        hsmulEq a _ haF (hcl.2 b x hbF (hsub x hx1) hx1)]
    exact hV.2.2.2.2.2.2.2.1 a b x ha hb (mem_elem (hsub x hx1))
  · intro x hx
    have hx1 := elem_mem hne hx
    rw [hsmulEq _ x (oneF_mem hF.1) hx1]
    exact hV.2.2.2.2.2.2.2.2 x (mem_elem (hsub x hx1))

/-- Mizar `VECTSP_4:34` (`Th34`): nonempty linearly closed subset is the carrier of a subspace. -/
theorem th34 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 : TarskiSet.{u}} (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ ∅)
    (hcl : isLinearlyClosed V V1) :
    ∃ W : VECTSP_1.VectSpStr.{u} F.toOneSorted, isSubspace W V ∧ V1 = W.carrier :=
  ⟨mkSubspace hF hV hsub hne hcl, mkSubspace_isSubspace hF hV hsub hne hcl, rfl⟩

-- ============================================================================
-- Section 3: Trivial and Full Subspaces (VECTSP_4:Def3–Def4, Th35–Th41)
-- ============================================================================

/-- Mizar `VECTSP_4:def 3`: `(0).V` — the zero subspace `{0.V}`. -/
noncomputable def ZeroSubspace {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V) :
    VECTSP_1.VectSpStr.{u} F.toOneSorted :=
  mkSubspace hF hV
    (fun x hx => ((TARSKI.def1 _ x).mp hx) ▸ zero_mem hV.1)
    (fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (TARSKI.def1 _ _).mpr rfl))
    (th4 hF hV)

theorem ZeroSubspace_isSubspace {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V) :
    isSubspace (ZeroSubspace hF hV) V :=
  mkSubspace_isSubspace hF hV _ _ _

theorem ZeroSubspace_carrier {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V) :
    (ZeroSubspace hF hV).carrier = TARSKI.singleton (STRUCT_0.zero V.toZeroStr) := rfl

/-- Mizar `VECTSP_4:def 4`: `(Omega).V` — the whole space as a subspace of itself. -/
def OmegaSubspace {F : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} F) :
    VECTSP_1.VectSpStr.{u} F := V

/-- Mizar `VECTSP_4:35`: `x ∈ (0).V ↔ x = 0.V`. -/
theorem th35 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V) {x : TarskiSet.{u}} :
    x ∈ (ZeroSubspace hF hV).carrier ↔ x = STRUCT_0.zero V.toZeroStr :=
  TARSKI.def1 (STRUCT_0.zero V.toZeroStr) x

/-- Mizar `VECTSP_4:36` (`Th36`): `(0).W = (0).V`. -/
theorem th36 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (hW : isSubspace W V) :
    ZeroSubspace hF hW.1 = ZeroSubspace hF hV := by
  have h1 := th26 (ZeroSubspace_isSubspace hF hW.1) hW
  apply th29 h1 (ZeroSubspace_isSubspace hF hV)
  rw [ZeroSubspace_carrier, ZeroSubspace_carrier, hW.2.2.1]

/-- Mizar `VECTSP_4:37` (`Th37`): `(0).W1 = (0).W2`. -/
theorem th37 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    ZeroSubspace hF h1.1 = ZeroSubspace hF h2.1 :=
  (th36 hF hV h1).trans (th36 hF hV h2).symm

/-- Mizar `VECTSP_4:38`: `(0).W is Subspace of V`. -/
theorem th38 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hW : isSubspace W V) :
    isSubspace (ZeroSubspace hF hW.1) V :=
  th26 (ZeroSubspace_isSubspace hF hW.1) hW

/-- Mizar `VECTSP_4:39`: `(0).V is Subspace of W`. -/
theorem th39 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (hW : isSubspace W V) :
    isSubspace (ZeroSubspace hF hV) W :=
  th27 (ZeroSubspace_isSubspace hF hV) hW
    (fun x hx => ((TARSKI.def1 _ x).mp hx) ▸ th17 hW)

/-- Mizar `VECTSP_4:40`: `(0).W1 is Subspace of W2`. -/
theorem th40 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    isSubspace (ZeroSubspace hF h1.1) W2 :=
  th36 hF hV h1 ▸ th39 hF hV h2

/-- Mizar `VECTSP_4:41`: `V is Subspace of (Omega).V`. -/
theorem th41 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) : isSubspace V (OmegaSubspace V) :=
  th24 hV

-- ============================================================================
-- Section 4: Cosets of Subspaces (VECTSP_4:Def5–Def6, Th42–Th82)
-- ============================================================================

/-- Mizar `VECTSP_4:def 5`: `v + W = {v + u | u ∈ W}`. -/
noncomputable def coset {F : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} F)
    (v : TarskiSet.{u}) (W : VECTSP_1.VectSpStr.{u} F) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ u, u ∈ W.carrier ∧ x = ALGSTR_0.add V.toAddMagma v u))

theorem coset_sub {F : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} F)
    (v : TarskiSet.{u}) (W : VECTSP_1.VectSpStr.{u} F) :
    coset V v W ⊆ V.carrier := fun x hx =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ u, u ∈ W.carrier ∧ x = ALGSTR_0.add V.toAddMagma v u)) x).mp hx).1

/-- Mizar `VECTSP_4:def 6`: `C` is a coset of `W` in `V`. -/
def isCoset {F : STRUCT_0.OneSorted.{u}} (V : VECTSP_1.VectSpStr.{u} F)
    (W : VECTSP_1.VectSpStr.{u} F) (C : TarskiSet.{u}) : Prop :=
  ∃ v, v ∈ V.carrier ∧ C = coset V v W

/-- Mizar `VECTSP_4:42` (`Th42`): `x ∈ v + W ↔ ∃ u ∈ W, x = v + u`. -/
theorem th42 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hVne : V.carrier ≠ ∅) (hW : isSubspace W V)
    {v x : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    x ∈ coset V v W ↔ ∃ u, u ∈ W.carrier ∧ x = ALGSTR_0.add V.toAddMagma v u := by
  have hsp := Classical.choose_spec (XBOOLE_0.sch_separation V.carrier
    (fun x => ∃ u, u ∈ W.carrier ∧ x = ALGSTR_0.add V.toAddMagma v u)) x
  exact ⟨fun h => (hsp.mp h).2, fun ⟨u, huW, hx⟩ =>
    hsp.mpr ⟨hx ▸ add_mem hVne hv (hW.2.1 u huW), u, huW, hx⟩⟩

/-- Mizar `VECTSP_4:43` (`Th43`): `0.V ∈ v + W ↔ v ∈ W`. -/
theorem th43 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    STRUCT_0.zero V.toZeroStr ∈ coset V v W ↔ v ∈ W.carrier := by
  rw [th42 hV.1 hW hv]
  constructor
  · rintro ⟨u, huW, h0⟩
    have hv_eq : v = ALGSTR_0.neg V.toAddLoopStr u := by
      have h1 : ALGSTR_0.add V.toAddMagma u v = ALGSTR_0.add V.toAddMagma u (ALGSTR_0.neg V.toAddLoopStr u) := by
        rw [v_add_comm hV (hW.2.1 u huW) hv, ← h0, v_add_neg hV (hW.2.1 u huW)]
      exact v_add_cancel_left hV (hW.2.1 u huW) hv (neg_mem hV.1 u) h1
    exact hv_eq ▸ th22 hV hW huW
  · intro hvW
    exact ⟨ALGSTR_0.neg V.toAddLoopStr v, th22 hV hW hvW, (v_add_neg hV hv).symm⟩

/-- Mizar `VECTSP_4:44` (`Th44`): `v ∈ v + W`. -/
theorem th44 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    v ∈ coset V v W :=
  (th42 hV.1 hW hv).mpr ⟨STRUCT_0.zero V.toZeroStr, th17 hW, (v_add_zero hV hv).symm⟩

/-- Mizar `VECTSP_4:45`: `0.V + W = W.carrier`. -/
theorem th45 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V) :
    coset V (STRUCT_0.zero V.toZeroStr) W = W.carrier := by
  apply TARSKI.extensionality; intro x
  rw [th42 hV.1 hW (zero_mem hV.1)]
  constructor
  · rintro ⟨u, huW, rfl⟩; rwa [v_zero_add hV (hW.2.1 u huW)]
  · intro hxW; exact ⟨x, hxW, (v_zero_add hV (hW.2.1 x hxW)).symm⟩

/-- Mizar `VECTSP_4:46` (`Th46`): `v + (0).V = {v}`. -/
theorem th46 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    coset V v (ZeroSubspace hF hV) = TARSKI.singleton v := by
  apply TARSKI.extensionality; intro x
  rw [th42 hV.1 (ZeroSubspace_isSubspace hF hV) hv, TARSKI.def1]
  constructor
  · rintro ⟨u, hu0, rfl⟩
    rw [(th35 hF hV).mp hu0, v_add_zero hV hv]
  · rintro rfl
    exact ⟨STRUCT_0.zero V.toZeroStr, (th35 hF hV).mpr rfl, (v_add_zero hV hv).symm⟩

/-- Mizar `VECTSP_4:47` (`Th47`): `v + (Omega).V = V.carrier`. -/
theorem th47 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    coset V v (OmegaSubspace V) = V.carrier := by
  apply TARSKI.extensionality; intro x
  unfold OmegaSubspace; rw [th42 hV.1 (th24 hV) hv]
  constructor
  · rintro ⟨u, huV, rfl⟩; exact add_mem hV.1 hv huV
  · intro hxV
    refine ⟨ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr v) x,
      add_mem hV.1 (neg_mem hV.1 v) hxV, ?_⟩
    rw [← v_add_assoc hV hv (neg_mem hV.1 v) hxV, v_add_neg hV hv, v_zero_add hV hxV]

/-- Mizar `VECTSP_4:49`: `v ∈ W ↔ v + W = W.carrier`. -/
theorem th49 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    v ∈ W.carrier ↔ coset V v W = W.carrier := by
  constructor
  · intro hvW
    apply TARSKI.extensionality; intro x
    rw [th42 hV.1 hW hv]
    constructor
    · rintro ⟨u, huW, rfl⟩; exact th20 hV.1 hW hvW huW
    · intro hxW
      refine ⟨ALGSTR_0.sub V.toAddLoopStr x v, th23 hV hW hxW hvW, ?_⟩
      change x = ALGSTR_0.add V.toAddMagma v (ALGSTR_0.add V.toAddMagma x (ALGSTR_0.neg V.toAddLoopStr v))
      rw [v_add_comm hV (hW.2.1 x hxW) (neg_mem hV.1 v),
          ← v_add_assoc hV hv (neg_mem hV.1 v) (hW.2.1 x hxW),
          v_add_neg hV hv, v_zero_add hV (hW.2.1 x hxW)]
  · intro heq; exact heq ▸ th44 hV hW hv

/-- Mizar `VECTSP_4:48` (`Th48`): `0.V ∈ v + W ↔ v + W = W.carrier`. -/
theorem th48 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    STRUCT_0.zero V.toZeroStr ∈ coset V v W ↔ coset V v W = W.carrier :=
  (th43 hV hW hv).trans (th49 hV hW hv)

/-- Mizar `VECTSP_4:50` (`Th50`): `v ∈ W → (a * v) + W = W.carrier`. -/
theorem th50 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hv : v ∈ W.carrier) :
    coset V (VECTSP_1.smul V a v) W = W.carrier :=
  (th49 hV hW (smul_mem hFne hV.1 ha (hW.2.1 v hv))).mp (th21 hFne hV.1 hW ha hv)

/-- Mizar `VECTSP_4:51` (`Th51`): over a field, `a ≠ 0.F ∧ (a * v) + W = W → v ∈ W`. -/
theorem th51 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hv : v ∈ V.carrier)
    (ha0 : a ≠ STRUCT_0.zero F.toZeroStr)
    (heq : coset V (VECTSP_1.smul V a v) W = W.carrier) :
    v ∈ W.carrier := by
  have havW : VECTSP_1.smul V a v ∈ W.carrier :=
    (th49 hV hW (smul_mem hF.1 hV.1 ha hv)).mpr heq
  rcases hF.2.2.2.2.2.2.2.2.2.1 a (mem_elem ha) ha0 with ⟨b, hb, hba⟩
  have hbF := elem_mem hF.1 hb
  have h1 : VECTSP_1.smul V b (VECTSP_1.smul V a v) ∈ W.carrier := th21 hF.1 hV.1 hW hbF havW
  rw [← hV.2.2.2.2.2.2.2.1 b a v hb (mem_elem ha) (mem_elem hv), hba,
      hV.2.2.2.2.2.2.2.2 v (mem_elem hv)] at h1
  exact h1

/-- Mizar `VECTSP_4:52`: `v ∈ W ↔ (-v) + W = W.carrier`. -/
theorem th52 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    v ∈ W.carrier ↔ coset V (ALGSTR_0.neg V.toAddLoopStr v) W = W.carrier := by
  rw [← th49 hV hW (neg_mem hV.1 v)]
  exact ⟨th22 hV hW, fun h => v_neg_neg hV hv ▸ th22 hV hW h⟩

/-- Mizar `VECTSP_4:53` (`Th53`): `u ∈ W ↔ v + W = (v + u) + W`. -/
theorem th53 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v u : TarskiSet.{u}} (hv : v ∈ V.carrier) (hu : u ∈ V.carrier) :
    u ∈ W.carrier ↔ coset V v W = coset V (ALGSTR_0.add V.toAddMagma v u) W := by
  constructor
  · intro huW
    apply TARSKI.extensionality; intro x
    rw [th42 hV.1 hW hv, th42 hV.1 hW (add_mem hV.1 hv hu)]
    constructor
    · rintro ⟨w, hwW, rfl⟩
      refine ⟨ALGSTR_0.sub V.toAddLoopStr w u, th23 hV hW hwW huW, ?_⟩
      change ALGSTR_0.add V.toAddMagma v w =
        ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v u)
          (ALGSTR_0.add V.toAddMagma w (ALGSTR_0.neg V.toAddLoopStr u))
      rw [v_add_assoc hV hv hu (add_mem hV.1 (hW.2.1 w hwW) (neg_mem hV.1 u)),
          v_add_comm hV (hW.2.1 w hwW) (neg_mem hV.1 u),
          ← v_add_assoc hV hu (neg_mem hV.1 u) (hW.2.1 w hwW),
          v_add_neg hV hu, v_zero_add hV (hW.2.1 w hwW)]
    · rintro ⟨w, hwW, rfl⟩
      exact ⟨ALGSTR_0.add V.toAddMagma u w, th20 hV.1 hW huW hwW,
        v_add_assoc hV hv hu (hW.2.1 w hwW)⟩
  · intro heq
    have hvu : ALGSTR_0.add V.toAddMagma v u ∈ coset V v W :=
      heq ▸ th44 hV hW (add_mem hV.1 hv hu)
    rcases (th42 hV.1 hW hv).mp hvu with ⟨w, hwW, h1⟩
    exact (v_add_cancel_left hV hv hu (hW.2.1 w hwW) h1) ▸ hwW

/-- Mizar `VECTSP_4:54`: `u ∈ W ↔ v + W = (v - u) + W`. -/
theorem th54 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v u : TarskiSet.{u}} (hv : v ∈ V.carrier) (hu : u ∈ V.carrier) :
    u ∈ W.carrier ↔ coset V v W = coset V (ALGSTR_0.sub V.toAddLoopStr v u) W := by
  have h1 := th53 hV hW hv (neg_mem hV.1 u)
  exact ⟨fun huW => h1.mp (th22 hV hW huW), fun heq => v_neg_neg hV hu ▸ th22 hV hW (h1.mpr heq)⟩

/-- Mizar `VECTSP_4:55` (`Th55`): `v ∈ u + W ↔ u + W = v + W`. -/
theorem th55 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) :
    v ∈ coset V u W ↔ coset V u W = coset V v W := by
  constructor
  · intro hvC
    rcases (th42 hV.1 hW hu).mp hvC with ⟨w, hwW, rfl⟩
    exact (th53 hV hW hu (hW.2.1 w hwW)).mp hwW
  · intro heq; exact heq ▸ th44 hV hW hv

/-- Mizar `VECTSP_4:56` (`Th56`): `u ∈ v1 + W ∧ u ∈ v2 + W → v1 + W = v2 + W`. -/
theorem th56 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {u v1 v2 : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier)
    (h1 : u ∈ coset V v1 W) (h2 : u ∈ coset V v2 W) :
    coset V v1 W = coset V v2 W :=
  ((th55 hV hW hv1 hu).mp h1).trans ((th55 hV hW hv2 hu).mp h2).symm

/-- Mizar `VECTSP_4:82` (`Lm1`): `(a - b) * v = a * v - b * v`. -/
theorem th82 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {a b v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hb : b ∈ F.carrier) (hv : v ∈ V.carrier) :
    VECTSP_1.smul V (ALGSTR_0.sub F.toAddLoopStr a b) v =
      ALGSTR_0.sub V.toAddLoopStr (VECTSP_1.smul V a v) (VECTSP_1.smul V b v) := by
  have hnbF : ALGSTR_0.neg F.toAddLoopStr b ∈ F.carrier :=
    elem_mem hF.1 (ALGSTR_0.neg_isElement F.toAddLoopStr b)
  change VECTSP_1.smul V (ALGSTR_0.add F.toAddMagma a (ALGSTR_0.neg F.toAddLoopStr b)) v =
    ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V a v) (ALGSTR_0.neg V.toAddLoopStr (VECTSP_1.smul V b v))
  rw [hV.2.2.2.2.2.2.1 a (ALGSTR_0.neg F.toAddLoopStr b) v (mem_elem ha) (mem_elem hnbF) (mem_elem hv)]
  have hnegb : VECTSP_1.smul V (ALGSTR_0.neg F.toAddLoopStr b) v =
      ALGSTR_0.neg V.toAddLoopStr (VECTSP_1.smul V b v) := by
    have hsum : ALGSTR_0.add V.toAddMagma (VECTSP_1.smul V b v)
        (VECTSP_1.smul V (ALGSTR_0.neg F.toAddLoopStr b) v) = STRUCT_0.zero V.toZeroStr := by
      rw [← hV.2.2.2.2.2.2.1 b (ALGSTR_0.neg F.toAddLoopStr b) v (mem_elem hb) (mem_elem hnbF) (mem_elem hv),
          (RLVECT_1.th5 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mem_elem hb)).1,
          (v_th14 hF hV (zeroF_mem hF.1) hv).1]
    exact v_add_cancel_left hV (smul_mem hF.1 hV.1 hb hv)
      (smul_mem hF.1 hV.1 hnbF hv) (neg_mem hV.1 (VECTSP_1.smul V b v))
      (hsum.trans (v_add_neg hV (smul_mem hF.1 hV.1 hb hv)).symm)
  rw [hnegb]

/-- Mizar `VECTSP_4:57`: over a field, `a ≠ 1_F ∧ a * v ∈ v + W → v ∈ W`. -/
theorem th57 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hv : v ∈ V.carrier)
    (ha1 : a ≠ STRUCT_0.one F.toOneStr)
    (hmem : VECTSP_1.smul V a v ∈ coset V v W) :
    v ∈ W.carrier := by
  have hR := isField_isRing hF
  rcases (th42 hV.1 hW hv).mp hmem with ⟨u, huW, heq⟩
  have hsubW : VECTSP_1.smul V (ALGSTR_0.sub F.toAddLoopStr a (STRUCT_0.one F.toOneStr)) v ∈ W.carrier := by
    rw [th82 hR hV ha (oneF_mem hF.1) hv, hV.2.2.2.2.2.2.2.2 v (mem_elem hv), heq]
    have h1 : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v u) v = u := by
      change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v u) (ALGSTR_0.neg V.toAddLoopStr v) = u
      rw [v_add_comm hV hv (hW.2.1 u huW), v_add_assoc hV (hW.2.1 u huW) hv (neg_mem hV.1 v),
          v_add_neg hV hv, v_add_zero hV (hW.2.1 u huW)]
    rw [h1]; exact huW
  have hne0 : ALGSTR_0.sub F.toAddLoopStr a (STRUCT_0.one F.toOneStr) ≠ STRUCT_0.zero F.toZeroStr := by
    intro h0
    have h1 := RLVECT_1.th21 hF.2.1 hF.2.2.1 hF.2.2.2.1 (mem_elem ha) (mem_elem (oneF_mem hF.1))
    exact ha1 (h1 h0)
  have ha1F : ALGSTR_0.sub F.toAddLoopStr a (STRUCT_0.one F.toOneStr) ∈ F.carrier :=
    elem_mem hF.1 (ALGSTR_0.add_isElement F.toAddMagma (mem_elem ha)
      (ALGSTR_0.neg_isElement F.toAddLoopStr (STRUCT_0.one F.toOneStr)))
  exact th51 hF hV hW ha1F hv hne0 ((th49 hV hW (smul_mem hF.1 hV.1 ha1F hv)).mp hsubW)

/-- Mizar `VECTSP_4:58` (`Th58`): `v ∈ W → a * v ∈ v + W`. -/
theorem th58 {F : ALGSTR_0.DoubleLoopStr.{u}} (hFne : F.carrier ≠ ∅)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : a ∈ F.carrier) (hvW : v ∈ W.carrier) :
    VECTSP_1.smul V a v ∈ coset V v W := by
  rw [(th49 hV hW (hW.2.1 v hvW)).mp hvW]
  exact th21 hFne hV.1 hW ha hvW

/-- Mizar `VECTSP_4:59`: `v ∈ W → -v ∈ v + W`. -/
theorem th59 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hvW : v ∈ W.carrier) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ coset V v W := by
  rw [(th49 hV hW (hW.2.1 v hvW)).mp hvW]
  exact th22 hV hW hvW

/-- Mizar `VECTSP_4:60`: `u + v ∈ v + W ↔ u ∈ W`. -/
theorem th60 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma u v ∈ coset V v W ↔ u ∈ W.carrier := by
  rw [th42 hV.1 hW hv]
  constructor
  · rintro ⟨w, hwW, heq⟩
    rw [v_add_comm hV hu hv] at heq
    exact (v_add_cancel_left hV hv hu (hW.2.1 w hwW) heq) ▸ hwW
  · intro huW; exact ⟨u, huW, v_add_comm hV hu hv⟩

/-- Mizar `VECTSP_4:61`: `v - u ∈ v + W ↔ u ∈ W`. -/
theorem th61 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) :
    ALGSTR_0.sub V.toAddLoopStr v u ∈ coset V v W ↔ u ∈ W.carrier := by
  change ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr u) ∈ coset V v W ↔ u ∈ W.carrier
  rw [v_add_comm hV hv (neg_mem hV.1 u), th60 hV hW (neg_mem hV.1 u) hv]
  exact ⟨fun h => v_neg_neg hV hu ▸ th22 hV hW h, th22 hV hW⟩

/-- Mizar `VECTSP_4:62`: `u ∈ v + W ↔ ∃ v1 ∈ W, u = v - v1`. -/
theorem th62 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {u v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    u ∈ coset V v W ↔ ∃ v1, v1 ∈ W.carrier ∧ u = ALGSTR_0.sub V.toAddLoopStr v v1 := by
  rw [th42 hV.1 hW hv]
  constructor
  · rintro ⟨w, hwW, rfl⟩
    refine ⟨ALGSTR_0.neg V.toAddLoopStr w, th22 hV hW hwW, ?_⟩
    change ALGSTR_0.add V.toAddMagma v w =
      ALGSTR_0.add V.toAddMagma v (ALGSTR_0.neg V.toAddLoopStr (ALGSTR_0.neg V.toAddLoopStr w))
    rw [v_neg_neg hV (hW.2.1 w hwW)]
  · rintro ⟨w, hwW, rfl⟩
    exact ⟨ALGSTR_0.neg V.toAddLoopStr w, th22 hV hW hwW, rfl⟩

/-- Mizar `VECTSP_4:63` (`Th63`): `(∃ v ∈ V, v1 ∈ v + W ∧ v2 ∈ v + W) ↔ v1 - v2 ∈ W`. -/
theorem th63 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v1 v2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) :
    (∃ v, v ∈ V.carrier ∧ v1 ∈ coset V v W ∧ v2 ∈ coset V v W) ↔
      ALGSTR_0.sub V.toAddLoopStr v1 v2 ∈ W.carrier := by
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    rcases (th42 hV.1 hW hv).mp h1 with ⟨u1, hu1W, rfl⟩
    rcases (th42 hV.1 hW hv).mp h2 with ⟨u2, hu2W, rfl⟩
    have hdiff : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v u1)
        (ALGSTR_0.add V.toAddMagma v u2) = ALGSTR_0.sub V.toAddLoopStr u1 u2 := by
      change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v u1)
        (ALGSTR_0.neg V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v u2)) =
        ALGSTR_0.add V.toAddMagma u1 (ALGSTR_0.neg V.toAddLoopStr u2)
      rw [RLVECT_1.th31 hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem hv) (mem_elem (hW.2.1 u2 hu2W))]
      change ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma v u1) (ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr v) (ALGSTR_0.neg V.toAddLoopStr u2)) = _
      rw [
          v_add_assoc hV hv (hW.2.1 u1 hu1W) (add_mem hV.1 (neg_mem hV.1 v) (neg_mem hV.1 u2)),
          v_add_comm hV (hW.2.1 u1 hu1W) (add_mem hV.1 (neg_mem hV.1 v) (neg_mem hV.1 u2)),
          ← v_add_assoc hV hv (add_mem hV.1 (neg_mem hV.1 v) (neg_mem hV.1 u2)) (hW.2.1 u1 hu1W),
          ← v_add_assoc hV hv (neg_mem hV.1 v) (neg_mem hV.1 u2),
          v_add_neg hV hv, v_zero_add hV (neg_mem hV.1 u2),
          v_add_comm hV (neg_mem hV.1 u2) (hW.2.1 u1 hu1W)]
    rw [hdiff]; exact th23 hV hW hu1W hu2W
  · intro hsubW
    refine ⟨v2, hv2, ?_, th44 hV hW hv2⟩
    refine (th42 hV.1 hW hv2).mpr ⟨ALGSTR_0.sub V.toAddLoopStr v1 v2, hsubW, ?_⟩
    change v1 = ALGSTR_0.add V.toAddMagma v2 (ALGSTR_0.add V.toAddMagma v1 (ALGSTR_0.neg V.toAddLoopStr v2))
    rw [v_add_comm hV hv1 (neg_mem hV.1 v2), ← v_add_assoc hV hv2 (neg_mem hV.1 v2) hv1,
        v_add_neg hV hv2, v_zero_add hV hv1]

/-- Mizar `VECTSP_4:64` (`Th64`): `v + W = u + W → ∃ v1 ∈ W, v + v1 = u`. -/
theorem th64 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v u : TarskiSet.{u}} (hv : v ∈ V.carrier) (hu : u ∈ V.carrier)
    (heq : coset V v W = coset V u W) :
    ∃ v1, v1 ∈ W.carrier ∧ ALGSTR_0.add V.toAddMagma v v1 = u := by
  have huC : u ∈ coset V v W := heq ▸ th44 hV hW hu
  rcases (th42 hV.1 hW hv).mp huC with ⟨v1, hv1W, h1⟩
  exact ⟨v1, hv1W, h1.symm⟩

/-- Mizar `VECTSP_4:65` (`Th65`): `v + W = u + W → ∃ v1 ∈ W, v - v1 = u`. -/
theorem th65 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v u : TarskiSet.{u}} (hv : v ∈ V.carrier) (hu : u ∈ V.carrier)
    (heq : coset V v W = coset V u W) :
    ∃ v1, v1 ∈ W.carrier ∧ ALGSTR_0.sub V.toAddLoopStr v v1 = u := by
  have huC : u ∈ coset V v W := heq ▸ th44 hV hW hu
  rcases (th62 hV hW hv).mp huC with ⟨v1, hv1W, h1⟩
  exact ⟨v1, hv1W, h1.symm⟩

/-- Mizar `VECTSP_4:66` (`Th66`): `v + W1 = v + W2 ↔ W1 = W2`. -/
theorem th66 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    coset V v W1 = coset V v W2 ↔ W1 = W2 := by
  constructor
  · intro heq
    apply th30 h1 h2; intro x
    constructor
    · intro hx1
      have h : ALGSTR_0.add V.toAddMagma v x ∈ coset V v W2 :=
        heq ▸ (th42 hV.1 h1 hv).mpr ⟨x, hx1, rfl⟩
      rcases (th42 hV.1 h2 hv).mp h with ⟨y, hy2, hxy⟩
      exact (v_add_cancel_left hV hv (h1.2.1 x hx1) (h2.2.1 y hy2) hxy) ▸ hy2
    · intro hx2
      have h : ALGSTR_0.add V.toAddMagma v x ∈ coset V v W1 :=
        heq.symm ▸ (th42 hV.1 h2 hv).mpr ⟨x, hx2, rfl⟩
      rcases (th42 hV.1 h1 hv).mp h with ⟨y, hy1, hxy⟩
      exact (v_add_cancel_left hV hv (h2.2.1 x hx2) (h1.2.1 y hy1) hxy) ▸ hy1
  · rintro rfl; rfl

/-- Mizar `VECTSP_4:67` (`Th67`): `v + W1 = u + W2 → W1 = W2`. -/
theorem th67 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {v u : TarskiSet.{u}} (hv : v ∈ V.carrier) (hu : u ∈ V.carrier)
    (heq : coset V v W1 = coset V u W2) : W1 = W2 := by
  have hv2 : v ∈ coset V u W2 := heq ▸ th44 hV h1 hv
  have h2eq : coset V u W2 = coset V v W2 := (th55 hV h2 hu hv).mp hv2
  exact (th66 hV h1 h2 hv).mp (heq.trans h2eq)

/-- Mizar `VECTSP_4:68`: every vector belongs to some coset of `W`. -/
theorem th68 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    ∃ C, isCoset V W C ∧ v ∈ C :=
  ⟨coset V v W, ⟨v, hv, rfl⟩, th44 hV hW hv⟩

/-- Mizar `VECTSP_4:69`: a coset `C` of `W` is linearly closed iff `C = W.carrier`. -/
theorem th69 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {C : TarskiSet.{u}} (hC : isCoset V W C) :
    isLinearlyClosed V C ↔ C = W.carrier := by
  rcases hC with ⟨v, hv, rfl⟩
  constructor
  · intro hcl
    have hne : coset V v W ≠ ∅ := fun h0 =>
      (XBOOLE_0.empty_iff v).mp (h0 ▸ th44 hV hW hv)
    exact (th48 hV hW hv).mp (th1 hF hV (coset_sub V v W) hne hcl)
  · intro heq; rw [heq]; exact th33 hF.1 hV.1 hW

/-- Mizar `VECTSP_4:70`: equal cosets of `W1` and `W2` imply `W1 = W2`. -/
theorem th70 {F : ALGSTR_0.DoubleLoopStr.{u}} {W1 W2 V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {C1 C2 : TarskiSet.{u}} (hC1 : isCoset V W1 C1) (hC2 : isCoset V W2 C2)
    (heq : C1 = C2) : W1 = W2 := by
  rcases hC1 with ⟨v1, hv1, rfl⟩
  rcases hC2 with ⟨v2, hv2, rfl⟩
  exact th67 hV h1 h2 hv1 hv2 heq

/-- Mizar `VECTSP_4:71`: `{v}` is a coset of `(0).V`. -/
theorem th71 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    isCoset V (ZeroSubspace hF hV) (TARSKI.singleton v) :=
  ⟨v, hv, (th46 hF hV hv).symm⟩

/-- Mizar `VECTSP_4:72`: every coset of `(0).V` is a singleton `{v}`. -/
theorem th72 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : isRing F)
    {V : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hV : VECTSP_1.isVectSp V)
    {V1 : TarskiSet.{u}} (hC : isCoset V (ZeroSubspace hF hV) V1) :
    ∃ v, v ∈ V.carrier ∧ V1 = TARSKI.singleton v := by
  rcases hC with ⟨v, hv, rfl⟩
  exact ⟨v, hv, th46 hF hV hv⟩

/-- Mizar `VECTSP_4:73`: `W.carrier` is a coset of `W`. -/
theorem th73 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V) :
    isCoset V W W.carrier :=
  ⟨STRUCT_0.zero V.toZeroStr, zero_mem hV.1, (th45 hV hW).symm⟩

/-- Mizar `VECTSP_4:74`: `V.carrier` is a coset of `(Omega).V`. -/
theorem th74 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) :
    isCoset V (OmegaSubspace V) V.carrier :=
  ⟨STRUCT_0.zero V.toZeroStr, zero_mem hV.1, (th47 hV (zero_mem hV.1)).symm⟩

/-- Mizar `VECTSP_4:75`: every coset of `(Omega).V` equals `V.carrier`. -/
theorem th75 {F : ALGSTR_0.DoubleLoopStr.{u}} {V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) {V1 : TarskiSet.{u}} (hC : isCoset V (OmegaSubspace V) V1) :
    V1 = V.carrier := by
  rcases hC with ⟨v, hv, rfl⟩; exact th47 hV hv

/-- Mizar `VECTSP_4:76`: `0.V ∈ C ↔ C = W.carrier`. -/
theorem th76 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {C : TarskiSet.{u}} (hC : isCoset V W C) :
    STRUCT_0.zero V.toZeroStr ∈ C ↔ C = W.carrier := by
  rcases hC with ⟨v, hv, rfl⟩; exact th48 hV hW hv

/-- Mizar `VECTSP_4:77` (`Th77`): `u ∈ C ↔ C = u + W`. -/
theorem th77 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {C u : TarskiSet.{u}} (hC : isCoset V W C) (hu : u ∈ V.carrier) :
    u ∈ C ↔ C = coset V u W := by
  rcases hC with ⟨v, hv, rfl⟩; exact th55 hV hW hv hu

/-- Mizar `VECTSP_4:78`: `u ∈ C ∧ v ∈ C → ∃ v1 ∈ W, u + v1 = v`. -/
theorem th78 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {C u v : TarskiSet.{u}} (hC : isCoset V W C)
    (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) (huC : u ∈ C) (hvC : v ∈ C) :
    ∃ v1, v1 ∈ W.carrier ∧ ALGSTR_0.add V.toAddMagma u v1 = v :=
  th64 hV hW hu hv (((th77 hV hW hC hu).mp huC).symm.trans ((th77 hV hW hC hv).mp hvC))

/-- Mizar `VECTSP_4:79`: `u ∈ C ∧ v ∈ C → ∃ v1 ∈ W, u - v1 = v`. -/
theorem th79 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {C u v : TarskiSet.{u}} (hC : isCoset V W C)
    (hu : u ∈ V.carrier) (hv : v ∈ V.carrier) (huC : u ∈ C) (hvC : v ∈ C) :
    ∃ v1, v1 ∈ W.carrier ∧ ALGSTR_0.sub V.toAddLoopStr u v1 = v :=
  th65 hV hW hu hv (((th77 hV hW hC hu).mp huC).symm.trans ((th77 hV hW hC hv).mp hvC))

/-- Mizar `VECTSP_4:80`: `(∃ C : Coset of W, v1 ∈ C ∧ v2 ∈ C) ↔ v1 - v2 ∈ W`. -/
theorem th80 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {v1 v2 : TarskiSet.{u}} (hv1 : v1 ∈ V.carrier) (hv2 : v2 ∈ V.carrier) :
    (∃ C, isCoset V W C ∧ v1 ∈ C ∧ v2 ∈ C) ↔ ALGSTR_0.sub V.toAddLoopStr v1 v2 ∈ W.carrier := by
  rw [← th63 hV hW hv1 hv2]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h1, h2⟩ => ⟨v, hv, h1, h2⟩,
    fun ⟨v, hv, h1, h2⟩ => ⟨coset V v W, ⟨v, hv, rfl⟩, h1, h2⟩⟩

/-- Mizar `VECTSP_4:81`: intersecting cosets of `W` are equal. -/
theorem th81 {F : ALGSTR_0.DoubleLoopStr.{u}} {W V : VECTSP_1.VectSpStr.{u} F.toOneSorted}
    (hV : VECTSP_1.isVectSp V) (hW : isSubspace W V)
    {B C u : TarskiSet.{u}} (hB : isCoset V W B) (hC : isCoset V W C)
    (hu : u ∈ V.carrier) (huB : u ∈ B) (huC : u ∈ C) : B = C :=
  ((th77 hV hW hB hu).mp huB).trans ((th77 hV hW hC hu).mp huC).symm

end VECTSP_4
