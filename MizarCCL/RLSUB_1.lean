/-
Copyright (c) 1989-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1

/-!
# RLSUB_1 — Subspaces and Cosets of Subspaces in Real Linear Space

1–1 translation of Mizar's `RLSUB_1` (`vendor/mml/rlsub_1.miz`,
*Subspaces and Cosets of Subspaces in Real Linear Space*, by Wojciech A. Trybulec).

Defines linearly closed subsets (`isLinearlyClosed`), subspaces (`isSubspace`),
trivial and whole subspaces (`ZeroSubspace`, `OmegaSubspace`), cosets
(`coset`, `isCoset`), and proves all 82 theorems (`th1`–`th82`).
-/

@[expose] public section

namespace RLSUB_1

open RLVECT_1

local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local prefix:75 " -ᶜ " => XCMPLX_0.neg

-- ============================================================================
-- Local helpers
-- ============================================================================

private theorem elem_mem {V : RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {v : TarskiSet.{u}} (hv : VECTOR V v) : v ∈ V.carrier :=
  RLVECT_1.th1 hne hv

private theorem mem_elem {V : RLSStruct.{u}} {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    VECTOR V v :=
  SUBSET_1.isElement_of hv

private theorem zero_isVec (V : RLSStruct.{u}) : VECTOR V (STRUCT_0.zero V.toZeroStr) :=
  STRUCT_0.zero_isElement V.toZeroStr

private theorem zero_mem {V : RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) :
    STRUCT_0.zero V.toZeroStr ∈ V.carrier :=
  elem_mem hne (zero_isVec V)

private theorem add_isVec {V : RLSStruct.{u}} {v u : TarskiSet.{u}}
    (hv : VECTOR V v) (hu : VECTOR V u) :
    VECTOR V (ALGSTR_0.add V.toAddMagma v u) :=
  ALGSTR_0.add_isElement V.toAddMagma hv hu

private theorem neg_isVec (V : RLSStruct.{u}) (v : TarskiSet.{u}) :
    VECTOR V (ALGSTR_0.neg V.toAddLoopStr v) :=
  ALGSTR_0.neg_isElement V.toAddLoopStr v

private theorem sub_isVec {V : RLSStruct.{u}} {v u : TarskiSet.{u}} (hv : VECTOR V v) :
    VECTOR V (ALGSTR_0.sub V.toAddLoopStr v u) :=
  ALGSTR_0.sub_isElement V.toAddLoopStr hv

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  XREAL_0.natural_isReal ORDINAL1.empty_isNatural

private theorem one_eq_num1 : (FUNCT_3.one : TarskiSet.{u}) = CARD_1.num1 := by
  apply TARSKI.extensionality; intro x
  change x ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ↔ x ∈ ((∅ : TarskiSet.{u}) ∪ TARSKI.singleton ∅)
  rw [XBOOLE_0.def3]
  exact ⟨Or.inr, fun h => h.elim (fun h0 => False.elim ((XBOOLE_0.empty_iff x).mp h0)) id⟩

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) := by
  rw [one_eq_num1]
  exact XREAL_0.natural_isReal (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)

private theorem nonempty_exists {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x : TarskiSet.{u}, x ∈ X := by
  apply Classical.byContradiction; intro h
  apply hne
  apply TARSKI.extensionality; intro x
  exact ⟨fun hx => False.elim (h ⟨x, hx⟩), fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩

private theorem restrict_isFunction {f : TarskiSet.{u}} (A : TarskiSet.{u}) (hf : FUNCT_1.isFunction f) :
    FUNCT_1.isFunction (RELAT_1.restrict f A) :=
  ⟨RELAT_1.restrict_isRelation f A, fun x y1 y2 h1 h2 =>
    hf.2 x y1 y2 (RELAT_1.th59 _ h1) (RELAT_1.th59 _ h2)⟩

private theorem restrict_apply {f A x : TarskiSet.{u}} (hf : FUNCT_1.isFunction f)
    (hx : x ∈ A) :
    FUNCT_1.apply (RELAT_1.restrict f A) x = FUNCT_1.apply f x :=
  FUNCT_1.th49 hf.2 hx

-- ============================================================================
-- Linearly closed subsets (Def1 & Th1 - Th7)
-- ============================================================================

/-- Mizar `RLSUB_1:def 1` (`linearly-closed`). -/
def isLinearlyClosed (V : RLSStruct.{u}) (V1 : TarskiSet.{u}) : Prop :=
  (∀ v u : TarskiSet.{u}, v ∈ V1 → u ∈ V1 → ALGSTR_0.add V.toAddMagma v u ∈ V1) ∧
  (∀ a v : TarskiSet.{u}, XREAL_0.isReal a → v ∈ V1 → smul V a v ∈ V1)

/-- Mizar `RLSUB_1:1`: nonempty linearly-closed subset contains `0.V`. -/
theorem th1 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) {V1 : TarskiSet.{u}}
    (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ (∅ : TarskiSet.{u})) (hlc : isLinearlyClosed V V1) :
    STRUCT_0.zero V.toZeroStr ∈ V1 := by
  rcases nonempty_exists hne with ⟨v, hv⟩
  have h0 : smul V (∅ : TarskiSet.{u}) v = STRUCT_0.zero V.toZeroStr :=
    RLVECT_1.th10 hV zero_isReal (mem_elem (hsub v hv)) (Or.inl rfl)
  exact h0 ▸ hlc.2 ∅ v zero_isReal hv

/-- Mizar `RLSUB_1:2`: linearly-closed subset is closed under negation. -/
theorem th2 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) {V1 : TarskiSet.{u}}
    (hsub : V1 ⊆ V.carrier) (hlc : isLinearlyClosed V V1)
    {v : TarskiSet.{u}} (hv : v ∈ V1) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ V1 := by
  rw [RLVECT_1.th16 hV (mem_elem (hsub v hv))]
  exact hlc.2 (-ᶜ FUNCT_3.one) v (XREAL_0.neg_isReal one_isReal) hv

/-- Mizar `RLSUB_1:3`: linearly-closed subset is closed under subtraction. -/
theorem th3 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) {V1 : TarskiSet.{u}}
    (hsub : V1 ⊆ V.carrier) (hlc : isLinearlyClosed V V1)
    {v u : TarskiSet.{u}} (hv : v ∈ V1) (hu : u ∈ V1) :
    ALGSTR_0.sub V.toAddLoopStr v u ∈ V1 :=
  hlc.1 v (ALGSTR_0.neg V.toAddLoopStr u) hv (th2 hV hsub hlc hu)

/-- Mizar `RLSUB_1:4`: `{0.V}` is linearly-closed. -/
theorem th4 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) :
    isLinearlyClosed V (TARSKI.singleton (STRUCT_0.zero V.toZeroStr)) := by
  refine ⟨fun v u hv hu => ?_, fun a v ha hv => ?_⟩
  · rw [(TARSKI.def1 _ _).mp hv, (TARSKI.def1 _ _).mp hu, hV.2.2.2.1 _ (zero_isVec V)]
    exact (TARSKI.def1 _ _).mpr rfl
  · rw [(TARSKI.def1 _ _).mp hv, RLVECT_1.th10 hV ha (zero_isVec V) (Or.inr rfl)]
    exact (TARSKI.def1 _ _).mpr rfl

/-- Mizar `RLSUB_1:5`: the whole carrier of `V` is linearly-closed. -/
theorem th5 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) :
    isLinearlyClosed V V.carrier :=
  ⟨fun _v _u hv hu => elem_mem hV.1 (add_isVec (mem_elem hv) (mem_elem hu)),
   fun _a _v ha hv => elem_mem hV.1 (smul_isElement V ha (mem_elem hv))⟩

/-- Mizar `RLSUB_1:6`: Minkowski sum of two linearly-closed subsets is linearly-closed. -/
theorem th6 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) {V1 V2 V3 : TarskiSet.{u}}
    (h1 : V1 ⊆ V.carrier) (h2 : V2 ⊆ V.carrier)
    (hlc1 : isLinearlyClosed V V1) (hlc2 : isLinearlyClosed V V2)
    (hV3 : ∀ x : TarskiSet.{u}, x ∈ V3 ↔ ∃ v u, v ∈ V1 ∧ u ∈ V2 ∧ x = ALGSTR_0.add V.toAddMagma v u) :
    isLinearlyClosed V V3 := by
  refine ⟨fun x y hx hy => ?_, fun a x ha hx => ?_⟩
  · rcases (hV3 x).mp hx with ⟨v1, u1, hv1, hu1, rfl⟩
    rcases (hV3 y).mp hy with ⟨v2, u2, hv2, hu2, rfl⟩
    refine (hV3 _).mpr ⟨ALGSTR_0.add V.toAddMagma v1 v2, ALGSTR_0.add V.toAddMagma u1 u2,
      hlc1.1 v1 v2 hv1 hv2, hlc2.1 u1 u2 hu1 hu2, ?_⟩
    have hv1e := mem_elem (h1 v1 hv1)
    have hu1e := mem_elem (h2 u1 hu1)
    have hv2e := mem_elem (h1 v2 hv2)
    have hu2e := mem_elem (h2 u2 hu2)
    rw [← hV.2.2.1 _ _ _ (add_isVec hv1e hu1e) hv2e hu2e,
        hV.2.2.1 _ _ _ hv1e hu1e hv2e,
        hV.2.1 u1 v2 hu1e hv2e,
        ← hV.2.2.1 _ _ _ hv1e hv2e hu1e,
        hV.2.2.1 _ _ _ (add_isVec hv1e hv2e) hu1e hu2e]
  · rcases (hV3 x).mp hx with ⟨v, u, hv, hu, rfl⟩
    exact (hV3 _).mpr ⟨smul V a v, smul V a u, hlc1.2 a v ha hv, hlc2.2 a u ha hu,
      hV.2.2.2.2.2.1 a v u ha (mem_elem (h1 v hv)) (mem_elem (h2 u hu))⟩

/-- Mizar `RLSUB_1:7`: intersection of two linearly-closed subsets is linearly-closed. -/
theorem th7 {V : RLSStruct.{u}} {V1 V2 : TarskiSet.{u}}
    (hlc1 : isLinearlyClosed V V1) (hlc2 : isLinearlyClosed V V2) :
    isLinearlyClosed V (V1 ∩ V2) := by
  refine ⟨fun v u hv hu => ?_, fun a v ha hv => ?_⟩
  · rcases (XBOOLE_0.def4 _ _ _).mp hv with ⟨hv1, hv2⟩
    rcases (XBOOLE_0.def4 _ _ _).mp hu with ⟨hu1, hu2⟩
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hlc1.1 v u hv1 hu1, hlc2.1 v u hv2 hu2⟩
  · rcases (XBOOLE_0.def4 _ _ _).mp hv with ⟨hv1, hv2⟩
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hlc1.2 a v ha hv1, hlc2.2 a v ha hv2⟩

-- ============================================================================
-- Subspaces (Def2 & Th8 - Th35)
-- ============================================================================

/-- Mizar `RLSUB_1:def 2` (`Subspace of V`). -/
def isSubspace (W V : RLSStruct.{u}) : Prop :=
  isRealLinearSpace W ∧
  W.carrier ⊆ V.carrier ∧
  W.ZeroF = V.ZeroF ∧
  W.addF = RELAT_1.restrict V.addF (ZFMISC_1.product W.carrier W.carrier) ∧
  W.Mult = RELAT_1.restrict V.Mult (ZFMISC_1.product NUMBERS.REAL W.carrier)

/-- Mizar `RLSUB_1:8`: `x ∈ W1 ∧ W1 is Subspace of W2 → x ∈ W2`. -/
theorem th8 {W1 W2 : RLSStruct.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ W1.carrier) (hsub : isSubspace W1 W2) : x ∈ W2.carrier :=
  hsub.2.1 x hx

/-- Mizar `RLSUB_1:9`: `x ∈ W → x ∈ V`. -/
theorem th9 {V W : RLSStruct.{u}} {x : TarskiSet.{u}}
    (hsub : isSubspace W V) (hx : x ∈ W.carrier) : x ∈ V.carrier :=
  hsub.2.1 x hx

/-- Mizar `RLSUB_1:10`: every vector of a subspace `W` is a vector of `V`. -/
theorem th10 {V W : RLSStruct.{u}} (hsub : isSubspace W V)
    {w : TarskiSet.{u}} (hw : VECTOR W w) : VECTOR V w :=
  mem_elem (hsub.2.1 w (elem_mem hsub.1.1 hw))

/-- Mizar `RLSUB_1:11`: `0.W = 0.V`. -/
theorem th11 {V W : RLSStruct.{u}} (hsub : isSubspace W V) :
    STRUCT_0.zero W.toZeroStr = STRUCT_0.zero V.toZeroStr :=
  hsub.2.2.1

/-- Mizar `RLSUB_1:12`: `0.W1 = 0.W2`. -/
theorem th12 {V W1 W2 : RLSStruct.{u}} (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    STRUCT_0.zero W1.toZeroStr = STRUCT_0.zero W2.toZeroStr :=
  (th11 h1).trans (th11 h2).symm

/-- Mizar `RLSUB_1:13`: addition in `W` coincides with addition in `V`. -/
theorem th13 {V W : RLSStruct.{u}} (hsub : isSubspace W V)
    {w1 w2 : TarskiSet.{u}} (hw1 : VECTOR W w1) (hw2 : VECTOR W w2) :
    ALGSTR_0.add W.toAddMagma w1 w2 = ALGSTR_0.add V.toAddMagma w1 w2 := by
  change FUNCT_1.apply W.addF (TARSKI.pair w1 w2) = FUNCT_1.apply V.addF (TARSKI.pair w1 w2)
  rw [hsub.2.2.2.1]
  have hp : TARSKI.pair w1 w2 ∈ ZFMISC_1.product W.carrier W.carrier :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨w1, w2, elem_mem hsub.1.1 hw1, elem_mem hsub.1.1 hw2, rfl⟩
  exact restrict_apply V.addF_binOp.1.1 hp

/-- Mizar `RLSUB_1:14`: scalar multiplication in `W` coincides with that in `V`. -/
theorem th14 {V W : RLSStruct.{u}} (hsub : isSubspace W V)
    {a w : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hw : VECTOR W w) :
    smul W a w = smul V a w := by
  unfold smul BINOP_1.apply2
  rw [hsub.2.2.2.2]
  have hp : TARSKI.pair a w ∈ ZFMISC_1.product NUMBERS.REAL W.carrier :=
    (ZFMISC_1.def2 _ _ _).mpr ⟨a, w, ha, elem_mem hsub.1.1 hw, rfl⟩
  exact restrict_apply V.Mult_isFunctionOf.1.1 hp

/-- Mizar `RLSUB_1:15`: negation in `W` coincides with negation in `V`. -/
theorem th15 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {w : TarskiSet.{u}} (hw : VECTOR W w) :
    ALGSTR_0.neg V.toAddLoopStr w = ALGSTR_0.neg W.toAddLoopStr w := by
  have hwV := th10 hsub hw
  have hnwW := neg_isVec W w
  have hnwV := th10 hsub hnwW
  have h0 : ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg W.toAddLoopStr w) w = STRUCT_0.zero V.toZeroStr := by
    rw [← th13 hsub hnwW hw, (RLVECT_1.th5 hsub.1.2.2.1 hsub.1.2.2.2.1 hsub.1.2.2.2.2.1 hw).2, th11 hsub]
  exact (RLVECT_1.th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hnwV hwV h0).symm

/-- Mizar `RLSUB_1:16`: subtraction in `W` coincides with subtraction in `V`. -/
theorem th16 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {w1 w2 : TarskiSet.{u}} (hw1 : VECTOR W w1) (hw2 : VECTOR W w2) :
    ALGSTR_0.sub W.toAddLoopStr w1 w2 = ALGSTR_0.sub V.toAddLoopStr w1 w2 := by
  unfold ALGSTR_0.sub
  rw [th13 hsub hw1 (neg_isVec W w2), th15 hV hsub hw2]

/-- Mizar `RLSUB_1:17`: `0.V ∈ W`. -/
theorem th17 {V W : RLSStruct.{u}} (hsub : isSubspace W V) :
    STRUCT_0.zero V.toZeroStr ∈ W.carrier :=
  th11 hsub ▸ zero_mem hsub.1.1

/-- Mizar `RLSUB_1:18`: `0.W1 ∈ W2`. -/
theorem th18 {V W1 W2 : RLSStruct.{u}} (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    STRUCT_0.zero W1.toZeroStr ∈ W2.carrier :=
  (th12 h1 h2).symm ▸ zero_mem h2.1.1

/-- Mizar `RLSUB_1:19`: `0.W ∈ V`. -/
theorem th19 {V W : RLSStruct.{u}} (hsub : isSubspace W V) :
    STRUCT_0.zero W.toZeroStr ∈ V.carrier :=
  th9 hsub (zero_mem hsub.1.1)

/-- Mizar `RLSUB_1:20`: subspace is closed under `V`-addition. -/
theorem th20 {V W : RLSStruct.{u}} (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ W.carrier) (hv : v ∈ W.carrier) :
    ALGSTR_0.add V.toAddMagma u v ∈ W.carrier := by
  rw [← th13 hsub (mem_elem hu) (mem_elem hv)]
  exact elem_mem hsub.1.1 (add_isVec (mem_elem hu) (mem_elem hv))

/-- Mizar `RLSUB_1:21`: subspace is closed under `V`-scalar multiplication. -/
theorem th21 {V W : RLSStruct.{u}} (hsub : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : v ∈ W.carrier) :
    smul V a v ∈ W.carrier := by
  rw [← th14 hsub ha (mem_elem hv)]
  exact elem_mem hsub.1.1 (smul_isElement W ha (mem_elem hv))

/-- Mizar `RLSUB_1:22`: subspace is closed under `V`-negation. -/
theorem th22 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : v ∈ W.carrier) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ W.carrier := by
  rw [th15 hV hsub (mem_elem hv)]
  exact elem_mem hsub.1.1 (neg_isVec W v)

/-- Mizar `RLSUB_1:23`: subspace is closed under `V`-subtraction. -/
theorem th23 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ W.carrier) (hv : v ∈ W.carrier) :
    ALGSTR_0.sub V.toAddLoopStr u v ∈ W.carrier := by
  rw [← th16 hV hsub (mem_elem hu) (mem_elem hv)]
  exact elem_mem hsub.1.1 (sub_isVec (mem_elem hu))

theorem mkSubspace_addF_binOp {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {D : TarskiSet.{u}} (hDsub : D ⊆ V.carrier) (_hDne : D ≠ (∅ : TarskiSet.{u}))
    (hlc : isLinearlyClosed V D) :
    BINOP_1.isBinOp (RELAT_1.restrict V.addF (ZFMISC_1.product D D)) D := by
  have hfun := restrict_isFunction (ZFMISC_1.product D D) V.addF_binOp.1.1
  have hPsub : ZFMISC_1.product D D ⊆ ZFMISC_1.product V.carrier V.carrier :=
    ZFMISC_1.th96 hDsub hDsub
  have hdomV : RELAT_1.dom V.addF = ZFMISC_1.product V.carrier V.carrier :=
    FUNCT_2.functionOf_dom_eq V.addF_binOp hV.1
  have hdom : RELAT_1.dom (RELAT_1.restrict V.addF (ZFMISC_1.product D D)) = ZFMISC_1.product D D := by
    rw [RELAT_1.th61, hdomV]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun h => h.2, fun hx => ⟨hPsub x hx, hx⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.restrict V.addF (ZFMISC_1.product D D)) ⊆ D := by
    intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
    rw [restrict_apply V.addF_binOp.1.1 hp]
    exact hlc.1 a b ha hb
  exact FUNCT_2.functionOf_of hfun hdom hrng

theorem mkSubspace_Mult_fn {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {D : TarskiSet.{u}} (hDsub : D ⊆ V.carrier) (_hDne : D ≠ (∅ : TarskiSet.{u}))
    (hlc : isLinearlyClosed V D) :
    FUNCT_2.isFunctionOf (RELAT_1.restrict V.Mult (ZFMISC_1.product NUMBERS.REAL D))
      (ZFMISC_1.product NUMBERS.REAL D) D := by
  have hfun := restrict_isFunction (ZFMISC_1.product NUMBERS.REAL D) V.Mult_isFunctionOf.1.1
  have hPsub : ZFMISC_1.product NUMBERS.REAL D ⊆ ZFMISC_1.product NUMBERS.REAL V.carrier :=
    ZFMISC_1.th96 (TARSKI.subset_refl NUMBERS.REAL) hDsub
  have hdomV : RELAT_1.dom V.Mult = ZFMISC_1.product NUMBERS.REAL V.carrier :=
    FUNCT_2.functionOf_dom_eq V.Mult_isFunctionOf hV.1
  have hdom : RELAT_1.dom (RELAT_1.restrict V.Mult (ZFMISC_1.product NUMBERS.REAL D)) =
      ZFMISC_1.product NUMBERS.REAL D := by
    rw [RELAT_1.th61, hdomV]
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    exact ⟨fun h => h.2, fun hx => ⟨hPsub x hx, hx⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.restrict V.Mult (ZFMISC_1.product NUMBERS.REAL D)) ⊆ D := by
    intro y hy
    rcases (FUNCT_1.def3 hfun.2).mp hy with ⟨p, hp, rfl⟩
    rw [hdom] at hp
    rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
    rw [restrict_apply V.Mult_isFunctionOf.1.1 hp]
    exact hlc.2 a b ha hb
  exact FUNCT_2.functionOf_of hfun hdom hrng

/-- Construct the subspace of `V` on a nonempty linearly-closed subset `D`. -/
noncomputable def mkSubspace {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {D : TarskiSet.{u}} (hDsub : D ⊆ V.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hlc : isLinearlyClosed V D) : RLSStruct.{u} :=
  { carrier := D
    ZeroF := V.ZeroF
    zeroF_elem := SUBSET_1.isElement_of (th1 hV hDsub hDne hlc)
    addF := RELAT_1.restrict V.addF (ZFMISC_1.product D D)
    addF_binOp := mkSubspace_addF_binOp hV hDsub hDne hlc
    Mult := RELAT_1.restrict V.Mult (ZFMISC_1.product NUMBERS.REAL D)
    Mult_isFunctionOf := mkSubspace_Mult_fn hV hDsub hDne hlc }

/-- Mizar `RLSUB_1:24`: `RLSStruct(# D, 0.V, addF||D, Mult|[:REAL,D:] #)` is a subspace of `V`. -/
theorem th24 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {D : TarskiSet.{u}} (hDsub : D ⊆ V.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hlc : isLinearlyClosed V D) :
    isSubspace (mkSubspace hV hDsub hDne hlc) V := by
  let W := mkSubspace hV hDsub hDne hlc
  have hadd : ∀ v u, VECTOR W v → VECTOR W u →
      ALGSTR_0.add W.toAddMagma v u = ALGSTR_0.add V.toAddMagma v u := by
    intro v u hv hu
    change FUNCT_1.apply (RELAT_1.restrict V.addF (ZFMISC_1.product D D)) (TARSKI.pair v u) =
      FUNCT_1.apply V.addF (TARSKI.pair v u)
    have hp : TARSKI.pair v u ∈ ZFMISC_1.product D D :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨v, u, elem_mem hDne hv, elem_mem hDne hu, rfl⟩
    exact restrict_apply V.addF_binOp.1.1 hp
  have hmul : ∀ a v, XREAL_0.isReal a → VECTOR W v → smul W a v = smul V a v := by
    intro a v ha hv
    unfold smul BINOP_1.apply2
    have hp : TARSKI.pair a v ∈ ZFMISC_1.product NUMBERS.REAL D :=
      (ZFMISC_1.def2 _ _ _).mpr ⟨a, v, ha, elem_mem hDne hv, rfl⟩
    exact restrict_apply V.Mult_isFunctionOf.1.1 hp
  have hVvec : ∀ v, VECTOR W v → VECTOR V v := fun v hv => mem_elem (hDsub v (elem_mem hDne hv))
  refine ⟨⟨hDne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hDsub, rfl, rfl, rfl⟩
  · intro v u hv hu; rw [hadd v u hv hu, hadd u v hu hv]; exact hV.2.1 v u (hVvec v hv) (hVvec u hu)
  · intro u v w hu hv hw
    rw [hadd _ w (add_isVec hu hv) hw, hadd u v hu hv, hadd u _ hu (add_isVec hv hw), hadd v w hv hw]
    exact hV.2.2.1 u v w (hVvec u hu) (hVvec v hv) (hVvec w hw)
  · intro v hv
    rw [hadd v _ hv (zero_isVec W)]
    exact hV.2.2.2.1 v (hVvec v hv)
  · intro v hv
    refine ⟨ALGSTR_0.neg V.toAddLoopStr v, mem_elem (th2 hV hDsub hlc (elem_mem hDne hv)), ?_⟩
    rw [hadd v _ hv (mem_elem (th2 hV hDsub hlc (elem_mem hDne hv)))]
    exact (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (hVvec v hv)).1
  · intro a v w ha hv hw
    rw [hmul a _ ha (add_isVec hv hw), hadd v w hv hw,
        hadd _ _ (smul_isElement W ha hv) (smul_isElement W ha hw), hmul a v ha hv, hmul a w ha hw]
    exact hV.2.2.2.2.2.1 a v w ha (hVvec v hv) (hVvec w hw)
  · intro a b v ha hb hv
    rw [hmul _ v (XREAL_0.add_isReal ha hb) hv,
        hadd _ _ (smul_isElement W ha hv) (smul_isElement W hb hv), hmul a v ha hv, hmul b v hb hv]
    exact hV.2.2.2.2.2.2.1 a b v ha hb (hVvec v hv)
  · intro a b v ha hb hv
    rw [hmul _ v (XREAL_0.mul_isReal ha hb) hv, hmul a _ ha (smul_isElement W hb hv), hmul b v hb hv]
    exact hV.2.2.2.2.2.2.2.1 a b v ha hb (hVvec v hv)
  · intro v hv
    rw [hmul FUNCT_3.one v one_isReal hv]
    exact hV.2.2.2.2.2.2.2.2 v (hVvec v hv)

private theorem restrict_eq_self_of_dom {f A : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = A) :
    RELAT_1.restrict f A = f := by
  have hr := restrict_isFunction A hf
  apply FUNCT_1.th2 hr hf
  · rw [RELAT_1.th61, hdom]
    apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun hx => ⟨hx, hx⟩⟩
  · intro x hx
    have hxA : x ∈ A := by
      rw [RELAT_1.th61] at hx; exact ((XBOOLE_0.def4 _ _ _).mp hx).2
    exact restrict_apply hf hxA

/-- Mizar `RLSUB_1:25`: `V` is a subspace of `V`. -/
theorem th25 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) : isSubspace V V := by
  refine ⟨hV, TARSKI.subset_refl V.carrier, rfl, ?_, ?_⟩
  · exact (restrict_eq_self_of_dom V.addF_binOp.1.1 (FUNCT_2.functionOf_dom_eq V.addF_binOp hV.1)).symm
  · exact (restrict_eq_self_of_dom V.Mult_isFunctionOf.1.1
      (FUNCT_2.functionOf_dom_eq V.Mult_isFunctionOf hV.1)).symm

private theorem rlsStruct_ext {V X : RLSStruct.{u}}
    (hc : V.carrier = X.carrier) (hz : V.ZeroF = X.ZeroF)
    (ha : V.addF = X.addF) (hm : V.Mult = X.Mult) : V = X := by
  cases V with
  | mk toAddLoopStr1 Mult1 hM1 =>
    cases toAddLoopStr1 with
    | mk toZeroStr1 addF1 hA1 =>
      cases toZeroStr1 with
      | mk toOneSorted1 ZeroF1 hZ1 =>
        cases toOneSorted1 with
        | mk carrier1 =>
          cases X with
          | mk toAddLoopStr2 Mult2 hM2 =>
            cases toAddLoopStr2 with
            | mk toZeroStr2 addF2 hA2 =>
              cases toZeroStr2 with
              | mk toOneSorted2 ZeroF2 hZ2 =>
                cases toOneSorted2 with
                | mk carrier2 =>
                  dsimp at hc hz ha hm
                  subst hc; subst hz; subst ha; subst hm; rfl

/-- Mizar `RLSUB_1:26`: antisymmetry of `isSubspace`. -/
theorem th26 {V X : RLSStruct.{u}} (h1 : isSubspace V X) (h2 : isSubspace X V) : V = X := by
  have hc : V.carrier = X.carrier := TARSKI.extensionality fun x => ⟨h1.2.1 x, h2.2.1 x⟩
  have hz : V.ZeroF = X.ZeroF := h1.2.2.1
  have ha : V.addF = X.addF := by
    rw [h1.2.2.2.1, hc]
    exact restrict_eq_self_of_dom X.addF_binOp.1.1 (FUNCT_2.functionOf_dom_eq X.addF_binOp h2.1.1)
  have hm : V.Mult = X.Mult := by
    rw [h1.2.2.2.2, hc]
    exact restrict_eq_self_of_dom X.Mult_isFunctionOf.1.1
      (FUNCT_2.functionOf_dom_eq X.Mult_isFunctionOf h2.1.1)
  exact rlsStruct_ext hc hz ha hm

/-- Mizar `RLSUB_1:27`: transitivity of `isSubspace`. -/
theorem th27 {V X Y : RLSStruct.{u}} (h1 : isSubspace V X) (h2 : isSubspace X Y) :
    isSubspace V Y := by
  refine ⟨h1.1, fun x hx => h2.2.1 x (h1.2.1 x hx), h1.2.2.1.trans h2.2.2.1, ?_, ?_⟩
  · rw [h1.2.2.2.1, h2.2.2.2.1]
    exact RELAT_1.th74 (ZFMISC_1.th96 h1.2.1 h1.2.1)
  · rw [h1.2.2.2.2, h2.2.2.2.2]
    exact RELAT_1.th74 (ZFMISC_1.th96 (TARSKI.subset_refl NUMBERS.REAL) h1.2.1)

/-- Mizar `RLSUB_1:28`: `carrier W1 ⊆ carrier W2 → W1 is Subspace of W2`. -/
theorem th28 {V W1 W2 : RLSStruct.{u}}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) (hsub : W1.carrier ⊆ W2.carrier) :
    isSubspace W1 W2 := by
  refine ⟨h1.1, hsub, th12 h1 h2, ?_, ?_⟩
  · rw [h1.2.2.2.1, h2.2.2.2.1]
    exact (RELAT_1.th74 (ZFMISC_1.th96 hsub hsub)).symm
  · rw [h1.2.2.2.2, h2.2.2.2.2]
    exact (RELAT_1.th74 (ZFMISC_1.th96 (TARSKI.subset_refl NUMBERS.REAL) hsub)).symm

/-- Mizar `RLSUB_1:29`: `(∀ v, v ∈ W1 → v ∈ W2) → W1 is Subspace of W2`. -/
theorem th29 {V W1 W2 : RLSStruct.{u}}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    (h : ∀ v : TarskiSet.{u}, v ∈ W1.carrier → v ∈ W2.carrier) :
    isSubspace W1 W2 :=
  th28 h1 h2 h

/-- Mizar `RLSUB_1:30`: subspaces of `V` with equal carriers are equal. -/
theorem th30 {V W1 W2 : RLSStruct.{u}}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) (hc : W1.carrier = W2.carrier) :
    W1 = W2 :=
  th26 (th28 h1 h2 (hc ▸ TARSKI.subset_refl _)) (th28 h2 h1 (hc.symm ▸ TARSKI.subset_refl _))

/-- Mizar `RLSUB_1:31`: subspaces of `V` with the same members are equal. -/
theorem th31 {V W1 W2 : RLSStruct.{u}}
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    (h : ∀ v : TarskiSet.{u}, v ∈ W1.carrier ↔ v ∈ W2.carrier) :
    W1 = W2 :=
  th30 h1 h2 (TARSKI.extensionality h)

/-- Mizar `RLSUB_1:32`: a subspace with carrier equal to `V` equals `V`. -/
theorem th32 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V)
    (hsub : isSubspace W V) (hc : W.carrier = V.carrier) : W = V :=
  th30 hsub (th25 hV) hc

/-- Mizar `RLSUB_1:33`: a subspace containing every vector of `V` equals `V`. -/
theorem th33 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V)
    (hsub : isSubspace W V) (h : ∀ v : TarskiSet.{u}, v ∈ W.carrier ↔ v ∈ V.carrier) : W = V :=
  th32 hV hsub (TARSKI.extensionality h)

/-- Mizar `RLSUB_1:34`: the carrier of a subspace is linearly-closed. -/
theorem th34 {V W : RLSStruct.{u}} (hsub : isSubspace W V) :
    isLinearlyClosed V W.carrier :=
  ⟨fun _v _u hv hu => th20 hsub hv hu, fun _a _v ha hv => th21 hsub ha hv⟩

/-- Mizar `RLSUB_1:35`: every nonempty linearly-closed subset is the carrier of a subspace. -/
theorem th35 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) {V1 : TarskiSet.{u}}
    (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ (∅ : TarskiSet.{u})) (hlc : isLinearlyClosed V V1) :
    ∃ W : RLSStruct.{u}, isSubspace W V ∧ V1 = W.carrier :=
  ⟨mkSubspace hV hsub hne hlc, th24 hV hsub hne hlc, rfl⟩

-- ============================================================================
-- Zero and Omega Subspaces (Def3, Def4 & Th36 - Th41)
-- ============================================================================

theorem singleton_zero_sub {V : RLSStruct.{u}} (hV : isRealLinearSpace V) :
    TARSKI.singleton (STRUCT_0.zero V.toZeroStr) ⊆ V.carrier :=
  fun _x hx => ((TARSKI.def1 _ _).mp hx) ▸ zero_mem hV.1

theorem singleton_zero_ne (V : RLSStruct.{u}) :
    TARSKI.singleton (STRUCT_0.zero V.toZeroStr) ≠ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff _).mp (h ▸ (TARSKI.def1 _ _).mpr rfl)

/-- Mizar `RLSUB_1:def 3`: the trivial subspace `(0).V`. -/
noncomputable def ZeroSubspace {V : RLSStruct.{u}} (hV : isRealLinearSpace V) : RLSStruct.{u} :=
  mkSubspace hV (singleton_zero_sub hV) (singleton_zero_ne V) (th4 hV)

theorem ZeroSubspace_isSubspace {V : RLSStruct.{u}} (hV : isRealLinearSpace V) :
    isSubspace (ZeroSubspace hV) V :=
  th24 hV (singleton_zero_sub hV) (singleton_zero_ne V) (th4 hV)

theorem ZeroSubspace_carrier {V : RLSStruct.{u}} (hV : isRealLinearSpace V) :
    (ZeroSubspace hV).carrier = TARSKI.singleton (STRUCT_0.zero V.toZeroStr) :=
  rfl

/-- Mizar `RLSUB_1:def 4`: the whole subspace `(Omega).V`. -/
def OmegaSubspace (V : RLSStruct.{u}) : RLSStruct.{u} := V

/-- Mizar `RLSUB_1:36`: `(0).W = (0).V`. -/
theorem th36 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V) :
    ZeroSubspace hsub.1 = ZeroSubspace hV := by
  have h1 : isSubspace (ZeroSubspace hsub.1) V := th27 (ZeroSubspace_isSubspace hsub.1) hsub
  apply th30 h1 (ZeroSubspace_isSubspace hV)
  change TARSKI.singleton (STRUCT_0.zero W.toZeroStr) = TARSKI.singleton (STRUCT_0.zero V.toZeroStr)
  rw [th11 hsub]

/-- Mizar `RLSUB_1:37`: `(0).W1 = (0).W2`. -/
theorem th37 {V W1 W2 : RLSStruct.{u}} (hV : isRealLinearSpace V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    ZeroSubspace h1.1 = ZeroSubspace h2.1 :=
  (th36 hV h1).trans (th36 hV h2).symm

/-- Mizar `RLSUB_1:38`: `(0).W` is a subspace of `V`. -/
theorem th38 {V W : RLSStruct.{u}} (hsub : isSubspace W V) :
    isSubspace (ZeroSubspace hsub.1) V :=
  th27 (ZeroSubspace_isSubspace hsub.1) hsub

/-- Mizar `RLSUB_1:39`: `(0).V` is a subspace of `W`. -/
theorem th39 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V) :
    isSubspace (ZeroSubspace hV) W :=
  th36 hV hsub ▸ ZeroSubspace_isSubspace hsub.1

/-- Mizar `RLSUB_1:40`: `(0).W1` is a subspace of `W2`. -/
theorem th40 {V W1 W2 : RLSStruct.{u}} (hV : isRealLinearSpace V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    isSubspace (ZeroSubspace h1.1) W2 :=
  th37 hV h1 h2 ▸ ZeroSubspace_isSubspace h2.1

/-- Mizar `RLSUB_1:41`: `V` is a subspace of `(Omega).V`. -/
theorem th41 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) :
    isSubspace V (OmegaSubspace V) :=
  th25 hV

-- ============================================================================
-- Cosets (Def5, Def6 & Th42 - Th82)
-- ============================================================================

/-- Mizar `RLSUB_1:def 5`: coset `v + W = {v + u : u ∈ W}`. -/
noncomputable def coset (V : RLSStruct.{u}) (v : TarskiSet.{u}) (W : RLSStruct.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep V.carrier (fun x => ∃ u : TarskiSet.{u}, u ∈ W.carrier ∧ x = ALGSTR_0.add V.toAddMagma v u)

theorem coset_subset (V : RLSStruct.{u}) (v : TarskiSet.{u}) (W : RLSStruct.{u}) :
    coset V v W ⊆ V.carrier :=
  fun _x hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem mem_coset_iff {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v x : TarskiSet.{u}} (hv : VECTOR V v) :
    x ∈ coset V v W ↔ ∃ u : TarskiSet.{u}, u ∈ W.carrier ∧ x = ALGSTR_0.add V.toAddMagma v u := by
  constructor
  · intro hx; exact ((AXIOMS.sep_iff _ _ _).mp hx).2
  · rintro ⟨u, hu, rfl⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨?_, ⟨u, hu, rfl⟩⟩
    exact elem_mem hV.1 (add_isVec hv (mem_elem (hsub.2.1 u hu)))

/-- Mizar `RLSUB_1:def 6` (`Coset of W`). -/
def isCoset (V W : RLSStruct.{u}) (C : TarskiSet.{u}) : Prop :=
  ∃ v : TarskiSet.{u}, VECTOR V v ∧ C = coset V v W

/-- Mizar `RLSUB_1:42`: `0.V ∈ v + W ↔ v ∈ W`. -/
theorem th42 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    STRUCT_0.zero V.toZeroStr ∈ coset V v W ↔ v ∈ W.carrier := by
  rw [mem_coset_iff hV hsub hv]
  constructor
  · rintro ⟨u, hu, h0⟩
    have hvneg : v = ALGSTR_0.neg V.toAddLoopStr u :=
      RLVECT_1.th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv (mem_elem (hsub.2.1 u hu)) h0.symm
    rw [hvneg]; exact th22 hV hsub hu
  · intro hvW
    refine ⟨ALGSTR_0.neg V.toAddLoopStr v, th22 hV hsub hvW, ?_⟩
    exact (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv).1.symm

/-- Mizar `RLSUB_1:43`: `v ∈ v + W`. -/
theorem th43 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    v ∈ coset V v W :=
  (mem_coset_iff hV hsub hv).mpr ⟨STRUCT_0.zero V.toZeroStr, th17 hsub, (hV.2.2.2.1 v hv).symm⟩

/-- Mizar `RLSUB_1:44`: `0.V + W = carrier W`. -/
theorem th44 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V) :
    coset V (STRUCT_0.zero V.toZeroStr) W = W.carrier := by
  apply TARSKI.extensionality; intro x
  rw [mem_coset_iff hV hsub (zero_isVec V)]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [(RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem (hsub.2.1 u hu))).2]
    exact hu
  · intro hx
    exact ⟨x, hx, (RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem (hsub.2.1 x hx))).2.symm⟩

/-- Mizar `RLSUB_1:45`: `v + (0).V = {v}`. -/
theorem th45 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    coset V v (ZeroSubspace hV) = TARSKI.singleton v := by
  apply TARSKI.extensionality; intro x
  rw [mem_coset_iff hV (ZeroSubspace_isSubspace hV) hv, TARSKI.def1]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu0 : u = STRUCT_0.zero V.toZeroStr := (TARSKI.def1 _ _).mp hu
    rw [hu0, hV.2.2.2.1 v hv]
  · intro h; rw [h]
    exact ⟨STRUCT_0.zero V.toZeroStr, (TARSKI.def1 _ _).mpr rfl, (hV.2.2.2.1 v hv).symm⟩

/-- Mizar `RLSUB_1:46`: `v + (Omega).V = carrier V`. -/
theorem th46 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    coset V v (OmegaSubspace V) = V.carrier := by
  unfold OmegaSubspace
  apply TARSKI.extensionality; intro x
  rw [mem_coset_iff hV (th25 hV) hv]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact elem_mem hV.1 (add_isVec hv (mem_elem hu))
  · intro hx
    rcases RLVECT_1.th7 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv (mem_elem hx) with ⟨u, hu, hvu⟩
    exact ⟨u, elem_mem hV.1 hu, hvu.symm⟩

/-- Mizar `RLSUB_1:48`: `v ∈ W ↔ v + W = carrier W`. -/
theorem th48 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    v ∈ W.carrier ↔ coset V v W = W.carrier := by
  constructor
  · intro hvW
    apply TARSKI.extensionality; intro x
    rw [mem_coset_iff hV hsub hv]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact th20 hsub hvW hu
    · intro hx
      refine ⟨ALGSTR_0.sub V.toAddLoopStr x v, th23 hV hsub hx hvW, ?_⟩
      unfold ALGSTR_0.sub
      rw [hV.2.1 x _ (mem_elem (hsub.2.1 x hx)) (neg_isVec V v),
          ← hV.2.2.1 v _ x hv (neg_isVec V v) (mem_elem (hsub.2.1 x hx)),
          (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv).1,
          (RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem (hsub.2.1 x hx))).2]
  · intro heq
    rw [← heq]; exact th43 hV hsub hv

/-- Mizar `RLSUB_1:47`: `0.V ∈ v + W ↔ v + W = carrier W`. -/
theorem th47 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    STRUCT_0.zero V.toZeroStr ∈ coset V v W ↔ coset V v W = W.carrier :=
  (th42 hV hsub hv).trans (th48 hV hsub hv)

/-- Mizar `RLSUB_1:49`: `v ∈ W → (a * v) + W = carrier W`. -/
theorem th49 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) (hvW : v ∈ W.carrier) :
    coset V (smul V a v) W = W.carrier :=
  (th48 hV hsub (smul_isElement V ha hv)).mp (th21 hsub ha hvW)

/-- Mizar `RLSUB_1:50`: `a ≠ 0 ∧ (a * v) + W = carrier W → v ∈ W`. -/
theorem th50 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v)
    (ha0 : a ≠ (∅ : TarskiSet.{u})) (heq : coset V (smul V a v) W = W.carrier) :
    v ∈ W.carrier := by
  have havW : smul V a v ∈ W.carrier := (th48 hV hsub (smul_isElement V ha hv)).mpr heq
  have hinv := XREAL_0.inv_isReal ha
  have h1 : (XCMPLX_0.inv a) *ᶜ a = FUNCT_3.one := by
    rw [XCMPLX_0.mul_comm (XREAL_0.real_isComplex hinv) (XREAL_0.real_isComplex ha)]
    exact (XCMPLX_0.def7 (XREAL_0.real_isComplex ha)).1 ha0
  have hvEq : v = smul V (XCMPLX_0.inv a) (smul V a v) := by
    rw [← hV.2.2.2.2.2.2.2.1 _ _ v hinv ha hv, h1, hV.2.2.2.2.2.2.2.2 v hv]
  rw [hvEq]; exact th21 hsub hinv havW

/-- Mizar `RLSUB_1:51`: `v ∈ W ↔ (-v) + W = carrier W`. -/
theorem th51 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    v ∈ W.carrier ↔ coset V (ALGSTR_0.neg V.toAddLoopStr v) W = W.carrier := by
  rw [← th48 hV hsub (neg_isVec V v)]
  exact ⟨fun hvW => th22 hV hsub hvW,
         fun hnvW => (RLVECT_1.th17 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv) ▸ th22 hV hsub hnvW⟩

/-- Mizar `RLSUB_1:52`: `u ∈ W ↔ v + W = (v + u) + W`. -/
theorem th52 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : VECTOR V u) (hv : VECTOR V v) :
    u ∈ W.carrier ↔ coset V v W = coset V (ALGSTR_0.add V.toAddMagma v u) W := by
  constructor
  · intro huW
    apply TARSKI.extensionality; intro x
    rw [mem_coset_iff hV hsub hv, mem_coset_iff hV hsub (add_isVec hv hu)]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨ALGSTR_0.sub V.toAddLoopStr w u, th23 hV hsub hw huW, ?_⟩
      unfold ALGSTR_0.sub
      rw [hV.2.2.1 v u _ hv hu (add_isVec (mem_elem (hsub.2.1 w hw)) (neg_isVec V u)),
          hV.2.1 w _ (mem_elem (hsub.2.1 w hw)) (neg_isVec V u),
          ← hV.2.2.1 u _ w hu (neg_isVec V u) (mem_elem (hsub.2.1 w hw)),
          (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hu).1,
          (RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem (hsub.2.1 w hw))).2]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨ALGSTR_0.add V.toAddMagma u w, th20 hsub huW hw,
        hV.2.2.1 v u w hv hu (mem_elem (hsub.2.1 w hw))⟩
  · intro heq
    have hvu : ALGSTR_0.add V.toAddMagma v u ∈ coset V v W :=
      heq ▸ th43 hV hsub (add_isVec hv hu)
    rcases (mem_coset_iff hV hsub hv).mp hvu with ⟨w, hw, hEq⟩
    have huw : u = w :=
      RLVECT_1.th8 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hu (mem_elem (hsub.2.1 w hw)) (Or.inl hEq)
    exact huw ▸ hw

/-- Mizar `RLSUB_1:53`: `u ∈ W ↔ v + W = (v - u) + W`. -/
theorem th53 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : VECTOR V u) (hv : VECTOR V v) :
    u ∈ W.carrier ↔ coset V v W = coset V (ALGSTR_0.sub V.toAddLoopStr v u) W := by
  have h1 := th52 hV hsub (neg_isVec V u) hv
  exact ⟨fun huW => h1.mp (th22 hV hsub huW),
         fun heq => (RLVECT_1.th17 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hu) ▸ th22 hV hsub (h1.mpr heq)⟩

/-- Mizar `RLSUB_1:54`: `v ∈ u + W ↔ u + W = v + W`. -/
theorem th54 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : VECTOR V u) (hv : VECTOR V v) :
    v ∈ coset V u W ↔ coset V u W = coset V v W := by
  constructor
  · intro hvC
    rcases (mem_coset_iff hV hsub hu).mp hvC with ⟨w, hw, rfl⟩
    exact (th52 hV hsub (mem_elem (hsub.2.1 w hw)) hu).mp hw
  · intro heq; rw [heq]; exact th43 hV hsub hv

/-- Mizar `RLSUB_1:55`: `v + W = (-v) + W ↔ v ∈ W`. -/
theorem th55 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    coset V v W = coset V (ALGSTR_0.neg V.toAddLoopStr v) W ↔ v ∈ W.carrier := by
  constructor
  · intro heq
    have hvC : v ∈ coset V (ALGSTR_0.neg V.toAddLoopStr v) W := heq ▸ th43 hV hsub hv
    rcases (mem_coset_iff hV hsub (neg_isVec V v)).mp hvC with ⟨w, hw, hEq⟩
    have hwEq : w = ALGSTR_0.add V.toAddMagma v v := by
      have h1 := congrArg (ALGSTR_0.add V.toAddMagma v) hEq
      rw [← hV.2.2.1 v (ALGSTR_0.neg V.toAddLoopStr v) w hv (neg_isVec V v) (mem_elem (hsub.2.1 w hw)),
          (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv).1,
          (RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem (hsub.2.1 w hw))).2] at h1
      exact h1.symm
    have h2 : XREAL_0.isReal (CARD_1.num2 : TarskiSet.{u}) :=
      XREAL_0.natural_isReal (ORDINAL1.succ_isNatural (ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural))
    have h2ne : (CARD_1.num2 : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
      intro h
      have hm : CARD_1.num1 ∈ (∅ : TarskiSet.{u}) := by rw [← h]; exact ORDINAL1.th6 CARD_1.num1
      exact (XBOOLE_0.empty_iff _).mp hm
    have h2v : smul V CARD_1.num2 v = ALGSTR_0.add V.toAddMagma v v := by
      rw [← RLVECT_1.th45 hV.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv hv, RLVECT_1.th60 hV hv]
    exact th50 hV hsub h2 hv h2ne ((th48 hV hsub (smul_isElement V h2 hv)).mp (h2v.symm ▸ hwEq ▸ hw))
  · intro hvW
    rw [(th48 hV hsub hv).mp hvW, (th51 hV hsub hv).mp hvW]

/-- Mizar `RLSUB_1:56`: `u ∈ v1 + W ∧ u ∈ v2 + W → v1 + W = v2 + W`. -/
theorem th56 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v1 v2 : TarskiSet.{u}} (hu : VECTOR V u) (hv1 : VECTOR V v1) (hv2 : VECTOR V v2)
    (h1 : u ∈ coset V v1 W) (h2 : u ∈ coset V v2 W) :
    coset V v1 W = coset V v2 W :=
  ((th54 hV hsub hv1 hu).mp h1).trans ((th54 hV hsub hv2 hu).mp h2).symm

/-- Mizar `RLSUB_1:57`: `u ∈ v + W ∧ u ∈ (-v) + W → v ∈ W`. -/
theorem th57 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : VECTOR V u) (hv : VECTOR V v)
    (h1 : u ∈ coset V v W) (h2 : u ∈ coset V (ALGSTR_0.neg V.toAddLoopStr v) W) :
    v ∈ W.carrier :=
  (th55 hV hsub hv).mp (th56 hV hsub hu hv (neg_isVec V v) h1 h2)

/-- Mizar `RLSUB_1:58`: `a ≠ 1 ∧ a * v ∈ v + W → v ∈ W`. -/
theorem th58 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v)
    (ha1 : a ≠ FUNCT_3.one) (hmem : smul V a v ∈ coset V v W) :
    v ∈ W.carrier := by
  rcases (mem_coset_iff hV hsub hv).mp hmem with ⟨w, hw, hEq⟩
  have ha1ne : a -ᶜ FUNCT_3.one ≠ (∅ : TarskiSet.{u}) :=
    fun h => ha1 (XCMPLX_1.th15 (XREAL_0.real_isComplex ha) (XREAL_0.real_isComplex one_isReal) h)
  have hsubEq : smul V (a -ᶜ FUNCT_3.one) v = w := by
    rw [RLVECT_1.th35 hV ha one_isReal hv, hV.2.2.2.2.2.2.2.2 v hv, hEq]
    unfold ALGSTR_0.sub
    rw [hV.2.1 v w hv (mem_elem (hsub.2.1 w hw)),
        hV.2.2.1 w v _ (mem_elem (hsub.2.1 w hw)) hv (neg_isVec V v),
        (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv).1,
        hV.2.2.2.1 w (mem_elem (hsub.2.1 w hw))]
  exact th50 hV hsub (XREAL_0.sub_isReal ha one_isReal) hv ha1ne
    ((th48 hV hsub (smul_isElement V (XREAL_0.sub_isReal ha one_isReal) hv)).mp (hsubEq.symm ▸ hw))

/-- Mizar `RLSUB_1:59`: `v ∈ W → a * v ∈ v + W`. -/
theorem th59 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : VECTOR V v) (hvW : v ∈ W.carrier) :
    smul V a v ∈ coset V v W := by
  rw [(th48 hV hsub hv).mp hvW]
  exact th21 hsub ha hvW

/-- Mizar `RLSUB_1:60`: `-v ∈ v + W ↔ v ∈ W`. -/
theorem th60 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ coset V v W ↔ v ∈ W.carrier :=
  (th54 hV hsub hv (neg_isVec V v)).trans (th55 hV hsub hv)

/-- Mizar `RLSUB_1:61`: `u + v ∈ v + W ↔ u ∈ W`. -/
theorem th61 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : VECTOR V u) (hv : VECTOR V v) :
    ALGSTR_0.add V.toAddMagma u v ∈ coset V v W ↔ u ∈ W.carrier := by
  rw [hV.2.1 u v hu hv, th54 hV hsub hv (add_isVec hv hu), th52 hV hsub hu hv]

/-- Mizar `RLSUB_1:62`: `v - u ∈ v + W ↔ u ∈ W`. -/
theorem th62 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : VECTOR V u) (hv : VECTOR V v) :
    ALGSTR_0.sub V.toAddLoopStr v u ∈ coset V v W ↔ u ∈ W.carrier := by
  rw [th54 hV hsub hv (sub_isVec hv), th53 hV hsub hu hv]

/-- Mizar `RLSUB_1:63`: `u ∈ v + W ↔ ∃ v1 ∈ W, u = v + v1`. -/
theorem th63 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hv : VECTOR V v) :
    u ∈ coset V v W ↔ ∃ v1 : TarskiSet.{u}, v1 ∈ W.carrier ∧ u = ALGSTR_0.add V.toAddMagma v v1 :=
  mem_coset_iff hV hsub hv

/-- Mizar `RLSUB_1:64`: `u ∈ v + W ↔ ∃ v1 ∈ W, u = v - v1`. -/
theorem th64 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hv : VECTOR V v) :
    u ∈ coset V v W ↔ ∃ v1 : TarskiSet.{u}, v1 ∈ W.carrier ∧ u = ALGSTR_0.sub V.toAddLoopStr v v1 := by
  rw [mem_coset_iff hV hsub hv]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨ALGSTR_0.neg V.toAddLoopStr w, th22 hV hsub hw, ?_⟩
    unfold ALGSTR_0.sub
    rw [RLVECT_1.th17 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (mem_elem (hsub.2.1 w hw))]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨ALGSTR_0.neg V.toAddLoopStr w, th22 hV hsub hw, rfl⟩

/-- Mizar `RLSUB_1:65`: `(∃ v, v1 ∈ v + W ∧ v2 ∈ v + W) ↔ v1 - v2 ∈ W`. -/
theorem th65 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v1 v2 : TarskiSet.{u}} (hv1 : VECTOR V v1) (hv2 : VECTOR V v2) :
    (∃ v : TarskiSet.{u}, VECTOR V v ∧ v1 ∈ coset V v W ∧ v2 ∈ coset V v W) ↔
      ALGSTR_0.sub V.toAddLoopStr v1 v2 ∈ W.carrier := by
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    rcases (mem_coset_iff hV hsub hv).mp h1 with ⟨w1, hw1, rfl⟩
    rcases (mem_coset_iff hV hsub hv).mp h2 with ⟨w2, hw2, rfl⟩
    have hEq : ALGSTR_0.sub V.toAddLoopStr (ALGSTR_0.add V.toAddMagma v w1) (ALGSTR_0.add V.toAddMagma v w2) =
        ALGSTR_0.sub V.toAddLoopStr w1 w2 := by
      rw [RLVECT_1.th27 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
            (add_isVec hv (mem_elem (hsub.2.1 w1 hw1))) hv (mem_elem (hsub.2.1 w2 hw2))]
      unfold ALGSTR_0.sub
      rw [hV.2.2.1 v w1 _ hv (mem_elem (hsub.2.1 w1 hw1)) (neg_isVec V w2),
          hV.2.1 v _ hv (add_isVec (mem_elem (hsub.2.1 w1 hw1)) (neg_isVec V w2)),
          hV.2.2.1 _ v _ (add_isVec (mem_elem (hsub.2.1 w1 hw1)) (neg_isVec V w2)) hv (neg_isVec V v),
          (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv).1,
          hV.2.2.2.1 _ (add_isVec (mem_elem (hsub.2.1 w1 hw1)) (neg_isVec V w2))]
    rw [hEq]; exact th23 hV hsub hw1 hw2
  · intro hsubW
    refine ⟨v2, hv2, ?_, th43 hV hsub hv2⟩
    refine (mem_coset_iff hV hsub hv2).mpr ⟨ALGSTR_0.sub V.toAddLoopStr v1 v2, hsubW, ?_⟩
    unfold ALGSTR_0.sub
    rw [hV.2.1 v1 _ hv1 (neg_isVec V v2),
        ← hV.2.2.1 v2 _ v1 hv2 (neg_isVec V v2) hv1,
        (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv2).1,
        (RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv1).2]

/-- Mizar `RLSUB_1:66`: `v + W = u + W → ∃ v1 ∈ W, v + v1 = u`. -/
theorem th66 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v u : TarskiSet.{u}} (hv : VECTOR V v) (hu : VECTOR V u)
    (heq : coset V v W = coset V u W) :
    ∃ v1 : TarskiSet.{u}, v1 ∈ W.carrier ∧ ALGSTR_0.add V.toAddMagma v v1 = u := by
  have huC : u ∈ coset V v W := heq ▸ th43 hV hsub hu
  rcases (mem_coset_iff hV hsub hv).mp huC with ⟨v1, hv1, hEq⟩
  exact ⟨v1, hv1, hEq.symm⟩

/-- Mizar `RLSUB_1:67`: `v + W = u + W → ∃ v1 ∈ W, v - v1 = u`. -/
theorem th67 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v u : TarskiSet.{u}} (hv : VECTOR V v) (hu : VECTOR V u)
    (heq : coset V v W = coset V u W) :
    ∃ v1 : TarskiSet.{u}, v1 ∈ W.carrier ∧ ALGSTR_0.sub V.toAddLoopStr v v1 = u := by
  have huC : u ∈ coset V v W := heq ▸ th43 hV hsub hu
  rcases (th64 hV hsub hv).mp huC with ⟨v1, hv1, hEq⟩
  exact ⟨v1, hv1, hEq.symm⟩

/-- Mizar `RLSUB_1:68`: `v + W1 = v + W2 ↔ W1 = W2`. -/
theorem th68 {V W1 W2 : RLSStruct.{u}} (hV : isRealLinearSpace V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    coset V v W1 = coset V v W2 ↔ W1 = W2 := by
  constructor
  · intro heq
    apply th31 h1 h2; intro x
    constructor
    · intro hx1
      have hvx : ALGSTR_0.add V.toAddMagma v x ∈ coset V v W2 :=
        heq ▸ (mem_coset_iff hV h1 hv).mpr ⟨x, hx1, rfl⟩
      rcases (mem_coset_iff hV h2 hv).mp hvx with ⟨y, hy2, hEq⟩
      have hxy : x = y :=
        RLVECT_1.th8 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv
          (mem_elem (h1.2.1 x hx1)) (mem_elem (h2.2.1 y hy2)) (Or.inl hEq)
      exact hxy ▸ hy2
    · intro hx2
      have hvx : ALGSTR_0.add V.toAddMagma v x ∈ coset V v W1 :=
        heq.symm ▸ (mem_coset_iff hV h2 hv).mpr ⟨x, hx2, rfl⟩
      rcases (mem_coset_iff hV h1 hv).mp hvx with ⟨y, hy1, hEq⟩
      have hxy : x = y :=
        RLVECT_1.th8 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 hv
          (mem_elem (h2.2.1 x hx2)) (mem_elem (h1.2.1 y hy1)) (Or.inl hEq)
      exact hxy ▸ hy1
  · rintro rfl; rfl

/-- Mizar `RLSUB_1:69`: `v + W1 = u + W2 → W1 = W2`. -/
theorem th69 {V W1 W2 : RLSStruct.{u}} (hV : isRealLinearSpace V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {v u : TarskiSet.{u}} (hv : VECTOR V v) (hu : VECTOR V u)
    (heq : coset V v W1 = coset V u W2) :
    W1 = W2 := by
  have hvC2 : v ∈ coset V u W2 := heq ▸ th43 hV h1 hv
  have h2eq : coset V u W2 = coset V v W2 := (th54 hV h2 hu hv).mp hvC2
  exact (th68 hV h1 h2 hv).mp (heq.trans h2eq)

/-- Mizar `RLSUB_1:70`: a coset `C` of `W` is linearly-closed iff `C = carrier W`. -/
theorem th70 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {C : TarskiSet.{u}} (hC : isCoset V W C) :
    isLinearlyClosed V C ↔ C = W.carrier := by
  rcases hC with ⟨v, hv, rfl⟩
  constructor
  · intro hlc
    have hne : coset V v W ≠ (∅ : TarskiSet.{u}) :=
      fun h => (XBOOLE_0.empty_iff v).mp (h ▸ th43 hV hsub hv)
    exact (th47 hV hsub hv).mp (th1 hV (coset_subset V v W) hne hlc)
  · intro heq; rw [heq]; exact th34 hsub

/-- Mizar `RLSUB_1:71`: equal cosets of subspaces `W1, W2` force `W1 = W2`. -/
theorem th71 {V W1 W2 : RLSStruct.{u}} (hV : isRealLinearSpace V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {C1 C2 : TarskiSet.{u}} (hC1 : isCoset V W1 C1) (hC2 : isCoset V W2 C2)
    (heq : C1 = C2) : W1 = W2 := by
  rcases hC1 with ⟨v, hv, rfl⟩
  rcases hC2 with ⟨u, hu, rfl⟩
  exact th69 hV h1 h2 hv hu heq

/-- Mizar `RLSUB_1:72`: `{v}` is a coset of `(0).V`. -/
theorem th72 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : VECTOR V v) :
    isCoset V (ZeroSubspace hV) (TARSKI.singleton v) :=
  ⟨v, hv, (th45 hV hv).symm⟩

/-- Mizar `RLSUB_1:73`: every coset of `(0).V` is a singleton `{v}`. -/
theorem th73 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {V1 : TarskiSet.{u}} (hC : isCoset V (ZeroSubspace hV) V1) :
    ∃ v : TarskiSet.{u}, VECTOR V v ∧ V1 = TARSKI.singleton v := by
  rcases hC with ⟨v, hv, rfl⟩
  exact ⟨v, hv, th45 hV hv⟩

/-- Mizar `RLSUB_1:74`: `carrier W` is a coset of `W`. -/
theorem th74 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V) :
    isCoset V W W.carrier :=
  ⟨STRUCT_0.zero V.toZeroStr, zero_isVec V, (th44 hV hsub).symm⟩

/-- Mizar `RLSUB_1:75`: `carrier V` is a coset of `(Omega).V`. -/
theorem th75 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) :
    isCoset V (OmegaSubspace V) V.carrier :=
  th74 hV (th25 hV)

/-- Mizar `RLSUB_1:76`: every coset of `(Omega).V` equals `carrier V`. -/
theorem th76 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {V1 : TarskiSet.{u}} (hC : isCoset V (OmegaSubspace V) V1) :
    V1 = V.carrier := by
  rcases hC with ⟨v, hv, rfl⟩
  exact th46 hV hv

/-- Mizar `RLSUB_1:77`: `0.V ∈ C ↔ C = carrier W` for a coset `C` of `W`. -/
theorem th77 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {C : TarskiSet.{u}} (hC : isCoset V W C) :
    STRUCT_0.zero V.toZeroStr ∈ C ↔ C = W.carrier := by
  rcases hC with ⟨v, hv, rfl⟩
  exact th47 hV hsub hv

/-- Mizar `RLSUB_1:78`: `u ∈ C ↔ C = u + W` for a coset `C` of `W`. -/
theorem th78 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {C u : TarskiSet.{u}} (hC : isCoset V W C) (hu : VECTOR V u) :
    u ∈ C ↔ C = coset V u W := by
  rcases hC with ⟨v, hv, rfl⟩
  exact th54 hV hsub hv hu

/-- Mizar `RLSUB_1:79`: `u ∈ C ∧ v ∈ C → ∃ v1 ∈ W, u + v1 = v`. -/
theorem th79 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {C u v : TarskiSet.{u}} (hC : isCoset V W C) (hu : VECTOR V u) (hv : VECTOR V v)
    (huC : u ∈ C) (hvC : v ∈ C) :
    ∃ v1 : TarskiSet.{u}, v1 ∈ W.carrier ∧ ALGSTR_0.add V.toAddMagma u v1 = v := by
  have heq : coset V u W = coset V v W :=
    ((th78 hV hsub hC hu).mp huC).symm.trans ((th78 hV hsub hC hv).mp hvC)
  exact th66 hV hsub hu hv heq

/-- Mizar `RLSUB_1:80`: `u ∈ C ∧ v ∈ C → ∃ v1 ∈ W, u - v1 = v`. -/
theorem th80 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {C u v : TarskiSet.{u}} (hC : isCoset V W C) (hu : VECTOR V u) (hv : VECTOR V v)
    (huC : u ∈ C) (hvC : v ∈ C) :
    ∃ v1 : TarskiSet.{u}, v1 ∈ W.carrier ∧ ALGSTR_0.sub V.toAddLoopStr u v1 = v := by
  have heq : coset V u W = coset V v W :=
    ((th78 hV hsub hC hu).mp huC).symm.trans ((th78 hV hsub hC hv).mp hvC)
  exact th67 hV hsub hu hv heq

/-- Mizar `RLSUB_1:81`: `(∃ C, C is Coset of W ∧ v1 ∈ C ∧ v2 ∈ C) ↔ v1 - v2 ∈ W`. -/
theorem th81 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {v1 v2 : TarskiSet.{u}} (hv1 : VECTOR V v1) (hv2 : VECTOR V v2) :
    (∃ C : TarskiSet.{u}, isCoset V W C ∧ v1 ∈ C ∧ v2 ∈ C) ↔
      ALGSTR_0.sub V.toAddLoopStr v1 v2 ∈ W.carrier := by
  rw [← th65 hV hsub hv1 hv2]
  constructor
  · rintro ⟨C, ⟨v, hv, rfl⟩, h1, h2⟩; exact ⟨v, hv, h1, h2⟩
  · rintro ⟨v, hv, h1, h2⟩; exact ⟨coset V v W, ⟨v, hv, rfl⟩, h1, h2⟩

/-- Mizar `RLSUB_1:82`: two cosets of `W` sharing an element are equal. -/
theorem th82 {V W : RLSStruct.{u}} (hV : isRealLinearSpace V) (hsub : isSubspace W V)
    {B C u : TarskiSet.{u}} (hB : isCoset V W B) (hC : isCoset V W C)
    (hu : VECTOR V u) (huB : u ∈ B) (huC : u ∈ C) :
    B = C :=
  ((th78 hV hsub hB hu).mp huB).trans ((th78 hV hsub hC hu).mp huC).symm

end RLSUB_1
