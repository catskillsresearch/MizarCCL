/-
Copyright (c) 2004-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/rltopsp1.miz.
Authors: Czeslaw Bylinski (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.BINOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CONNSP_2
public import MizarCCL.COMPTS_1
public import MizarCCL.YELLOW_8
public import MizarCCL.YELLOW13
public import MizarCCL.RLVECT_1
public import MizarCCL.RUSUB_4
public import MizarCCL.CONVEX1

@[expose] public section

universe u

namespace RLTOPSP1

open PRE_TOPC RLVECT_1

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div
local prefix:75 "-ᶜ " => XCMPLX_0.neg
local postfix:max "⁻¹ᶜ" => XCMPLX_0.inv

/-! ## Local Helpers -/

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp ORDINAL1.empty_isNatural)
private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro x
    simp only [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · exact False.elim ((XBOOLE_0.empty_iff x).mp h)
      · exact h
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural
private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ ((ORDINAL1.def12 _).mp one_isNatural)
private theorem neg_one_isReal : XREAL_0.isReal (-ᶜ (FUNCT_3.one : TarskiSet.{u})) :=
  XREAL_0.neg_isReal one_isReal
private theorem real_isComplex {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  NUMBERS.th11 _ hx
private theorem real_isExtReal {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  NUMBERS.th31 _ hx
private theorem zero_le_one : (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one :=
  NAT_1.th2 one_isNatural
private theorem zero_ne_one : (∅ : TarskiSet.{u}) ≠ FUNCT_3.one := by
  intro h
  have hmem : (∅ : TarskiSet.{u}) ∈ (FUNCT_3.one : TarskiSet.{u}) :=
    (TARSKI.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr rfl
  rw [← h] at hmem
  exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hmem
private theorem mul_inv_one {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    r *ᶜ r⁻¹ᶜ = FUNCT_3.one := by
  rw [← XCMPLX_1.th215 (real_isComplex hr)]
  exact XCMPLX_1.th106 (real_isComplex hr) hr0
private theorem inv_mul_one {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ ∅) :
    r⁻¹ᶜ *ᶜ r = FUNCT_3.one := by
  rw [XCMPLX_0.mul_comm (real_isComplex (XREAL_0.inv_isReal hr)) (real_isComplex hr)]
  exact mul_inv_one hr hr0

private theorem isElem_of_mem {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    STRUCT_0.isElement x S :=
  Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩

private theorem mem_of_isElem {S : STRUCT_0.OneSorted.{u}} (hne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x S) : x ∈ S.carrier :=
  hx.elim (fun h => absurd (TARSKI.th1 fun z => ⟨fun hz => absurd ⟨z, hz⟩ h.1, fun hz => absurd hz (XBOOLE_0.empty_iff z).mp⟩) hne) (fun h => h.2)

private theorem add_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y ∈ V.carrier :=
  FUNCT_2.th5 V.addF_binOp hne (ZFMISC_1.th87.mpr ⟨hx, hy⟩)

private theorem smul_mem {V : RLSStruct.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {r x : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hx : x ∈ V.carrier) :
    smul V r x ∈ V.carrier :=
  FUNCT_2.th5 V.Mult_isFunctionOf hne (ZFMISC_1.th87.mpr ⟨hr, hx⟩)

private theorem zero_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u})) :
    V.ZeroF ∈ V.carrier :=
  mem_of_isElem hne V.zeroF_elem

private theorem neg_mem {V : ALGSTR_0.AddLoopStr.{u}} (hne : V.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (_hx : x ∈ V.carrier) :
    ALGSTR_0.neg V x ∈ V.carrier :=
  mem_of_isElem hne (ALGSTR_0.neg_isElement V x)

private theorem rls_neg_eq {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.neg V.toAddLoopStr x = smul V (-ᶜ FUNCT_3.one) x :=
  RLVECT_1.th16 hV (isElem_of_mem hx)

private theorem rls_zero_smul {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    smul V (∅ : TarskiSet.{u}) x = V.ZeroF :=
  RLVECT_1.th10 hV zero_isReal (isElem_of_mem hx) (Or.inl rfl)

private theorem rls_smul_zero {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    smul V r V.ZeroF = V.ZeroF :=
  RLVECT_1.th10 hV hr V.zeroF_elem (Or.inr rfl)

private theorem rls_one_smul {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    smul V FUNCT_3.one x = x :=
  hV.2.2.2.2.2.2.2.2 x (isElem_of_mem hx)

private theorem rls_smul_assoc {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {a b x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hx : x ∈ V.carrier) :
    smul V (a *ᶜ b) x = smul V a (smul V b x) :=
  hV.2.2.2.2.2.2.2.1 a b x ha hb (isElem_of_mem hx)

private theorem rls_add_zero {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x V.ZeroF = x :=
  hV.2.2.2.1 x (isElem_of_mem hx)

private theorem rls_zero_add {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma V.ZeroF x = x :=
  (RLVECT_1.th4 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (isElem_of_mem hx)).2

private theorem rls_add_comm {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x y : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x y = ALGSTR_0.add V.toAddMagma y x :=
  hV.2.1 x y (isElem_of_mem hx) (isElem_of_mem hy)

private theorem rls_add_assoc {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x y z : TarskiSet.{u}} (hx : x ∈ V.carrier) (hy : y ∈ V.carrier) (hz : z ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.add V.toAddMagma x y) z =
      ALGSTR_0.add V.toAddMagma x (ALGSTR_0.add V.toAddMagma y z) :=
  hV.2.2.1 x y z (isElem_of_mem hx) (isElem_of_mem hy) (isElem_of_mem hz)

private theorem rls_add_neg {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma x (ALGSTR_0.neg V.toAddLoopStr x) = V.ZeroF :=
  (RLVECT_1.th5 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1 (isElem_of_mem hx)).1

/-! ## Preliminaries (`th1`–`th16`, `lm1`–`lm2`) -/

/-- `RLTOPSP1:1`: `x ∈ M → r * x ∈ r * M`. -/
theorem th1 {X : RLSStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {M x r : TarskiSet.{u}} (hx : x ∈ X.carrier) (hr : XREAL_0.isReal r) (hxM : x ∈ M) :
    smul X r x ∈ CONVEX1.setSmul X r M :=
  (CONVEX1.setSmul_mem hne hr).mpr ⟨x, hx, hxM, rfl⟩

/-- `RLTOPSP1:2` (`Th2`): if `FX` is a cover of `X` and `x ∈ X`, then `∃ W ∈ FX, x ∈ W`. -/
theorem th2 {_T : TopStruct.{u}} {X FX x : TarskiSet.{u}}
    (hcov : SETFAM_1.isCover FX X) (hxX : x ∈ X) :
    ∃ W, x ∈ W ∧ W ∈ FX :=
  (TARSKI.def4 FX x).mp (hcov x hxX)

/-- `RLTOPSP1:3` (`Th3`): `x ∈ M → y ∈ N → x + y ∈ M + N`. -/
theorem th3 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {M N x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier)
    (hxM : x ∈ M) (hyN : y ∈ N) :
    ALGSTR_0.add X.toAddMagma x y ∈ RUSUB_4.setAdd X M N :=
  (RUSUB_4.setAdd_mem hne).mpr ⟨x, y, hx, hy, hxM, hyN, rfl⟩

/-- `RLTOPSP1:Lm1`: `y ∈ M → x + y ∈ x + M`. -/
theorem lm1 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {M x y : TarskiSet.{u}} (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) (hyM : y ∈ M) :
    ALGSTR_0.add X.toAddMagma x y ∈ RUSUB_4.setAddVec X x M :=
  (RUSUB_4.setAddVec_mem hne hx).mpr ⟨y, hy, hyM, rfl⟩

/-- `RLTOPSP1:4` (`Th4`): if `F = {x + N | x ∈ M}`, then `M + N = union F`. -/
theorem th4 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {M N F : TarskiSet.{u}}
    (hF : ∀ A, A ∈ F ↔ ∃ x, x ∈ X.carrier ∧ x ∈ M ∧ A = RUSUB_4.setAddVec X x N) :
    RUSUB_4.setAdd X M N = TARSKI.union F := by
  apply TARSKI.th1; intro z
  rw [RUSUB_4.setAdd_mem hne, TARSKI.def4]
  constructor
  · rintro ⟨x, y, hx, hy, hxM, hyN, rfl⟩
    exact ⟨RUSUB_4.setAddVec X x N, lm1 hne hx hy hyN, (hF _).mpr ⟨x, hx, hxM, rfl⟩⟩
  · rintro ⟨A, hzA, hAF⟩
    obtain ⟨x, hx, hxM, rfl⟩ := (hF A).mp hAF
    obtain ⟨y, hy, hyN, rfl⟩ := (RUSUB_4.setAddVec_mem hne hx).mp hzA
    exact ⟨x, y, hx, hy, hxM, hyN, rfl⟩

/-- `RLTOPSP1:5` (`Th5`): `0.X + M = M`. -/
theorem th5 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hassoc : isAddAssociative X.toAddMagma) (hrz : isRightZeroed X)
    (hrc : ALGSTR_0.isRightComplementable X) {M : TarskiSet.{u}} (hM : M ⊆ X.carrier) :
    RUSUB_4.setAddVec X X.ZeroF M = M := by
  apply TARSKI.th1; intro z
  rw [RUSUB_4.setAddVec_mem hne (zero_mem hne)]
  constructor
  · rintro ⟨u, hu, huM, rfl⟩
    have h0u : ALGSTR_0.add X.toAddMagma X.ZeroF u = u :=
      (RLVECT_1.th4 hassoc hrz hrc (isElem_of_mem hu)).2
    rw [h0u]; exact huM
  · intro hzM
    exact ⟨z, hM z hzM, hzM, ((RLVECT_1.th4 hassoc hrz hrc (isElem_of_mem (hM z hzM))).2 : ALGSTR_0.add X.toAddMagma X.ZeroF z = z).symm⟩

/-- `RLTOPSP1:6` (`Th6`): `(x + y) + M = x + (y + M)`. -/
theorem th6 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hassoc : isAddAssociative X.toAddMagma) {x y M : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hy : y ∈ X.carrier) :
    RUSUB_4.setAddVec X (ALGSTR_0.add X.toAddMagma x y) M =
      RUSUB_4.setAddVec X x (RUSUB_4.setAddVec X y M) := by
  apply TARSKI.th1; intro z
  rw [RUSUB_4.setAddVec_mem hne (add_mem hne hx hy), RUSUB_4.setAddVec_mem hne hx]
  constructor
  · rintro ⟨u, hu, huM, rfl⟩
    exact ⟨ALGSTR_0.add X.toAddMagma y u, add_mem hne hy hu, lm1 hne hy hu huM,
      hassoc x y u (isElem_of_mem hx) (isElem_of_mem hy) (isElem_of_mem hu)⟩
  · rintro ⟨v, _, hv, rfl⟩
    obtain ⟨u, hu, huM, rfl⟩ := (RUSUB_4.setAddVec_mem hne hy).mp hv
    exact ⟨u, hu, huM, (hassoc x y u (isElem_of_mem hx) (isElem_of_mem hy) (isElem_of_mem hu)).symm⟩

/-- `RLTOPSP1:7` (`Th7`): `(x + M) + N = x + (M + N)`. -/
theorem th7 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hassoc : isAddAssociative X.toAddMagma) {x M N : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    RUSUB_4.setAdd X (RUSUB_4.setAddVec X x M) N = RUSUB_4.setAddVec X x (RUSUB_4.setAdd X M N) := by
  apply TARSKI.th1; intro z
  rw [RUSUB_4.setAdd_mem hne, RUSUB_4.setAddVec_mem hne hx]
  constructor
  · rintro ⟨u, v, _, hv, hu, hvN, rfl⟩
    obtain ⟨w, hw, hwM, rfl⟩ := (RUSUB_4.setAddVec_mem hne hx).mp hu
    exact ⟨ALGSTR_0.add X.toAddMagma w v, add_mem hne hw hv, th3 hne hw hv hwM hvN,
      hassoc x w v (isElem_of_mem hx) (isElem_of_mem hw) (isElem_of_mem hv)⟩
  · rintro ⟨u, _, hu, rfl⟩
    obtain ⟨w, v, hw, hv, hwM, hvN, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hu
    exact ⟨ALGSTR_0.add X.toAddMagma x w, v, add_mem hne hx hw, hv, lm1 hne hx hw hwM, hvN,
      (hassoc x w v (isElem_of_mem hx) (isElem_of_mem hw) (isElem_of_mem hv)).symm⟩

/-- `RLTOPSP1:8` (`Th8`): `M ⊆ N → x + M ⊆ x + N`. -/
theorem th8 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {M N x : TarskiSet.{u}} (hx : x ∈ X.carrier) (hMN : M ⊆ N) :
    RUSUB_4.setAddVec X x M ⊆ RUSUB_4.setAddVec X x N := by
  intro z hz
  obtain ⟨u, hu, huM, rfl⟩ := (RUSUB_4.setAddVec_mem hne hx).mp hz
  exact lm1 hne hx hu (hMN u huM)

/-- `RLTOPSP1:9` (`Th9`): `x ∈ M → 0.X ∈ (-x) + M`. -/
theorem th9 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hassoc : isAddAssociative X.toAddMagma) (hrz : isRightZeroed X)
    (hrc : ALGSTR_0.isRightComplementable X) {M x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) (hxM : x ∈ M) :
    X.ZeroF ∈ RUSUB_4.setAddVec X (ALGSTR_0.neg X x) M := by
  have h0 : ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X x) x = X.ZeroF :=
    (RLVECT_1.th5 hassoc hrz hrc (isElem_of_mem hx)).2
  exact h0 ▸ lm1 hne (neg_mem hne hx) hx hxM

/-- `RLTOPSP1:10` (`Th10`): `M ⊆ N → M + V ⊆ N + V`. -/
theorem th10 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {M N V : TarskiSet.{u}} (hMN : M ⊆ N) :
    RUSUB_4.setAdd X M V ⊆ RUSUB_4.setAdd X N V := by
  intro z hz
  obtain ⟨u, v, hu, hv, huM, hvV, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hz
  exact th3 hne hu hv (hMN u huM) hvV

/-- `RLTOPSP1:11` (`Th11`): `V1 ⊆ W1 → V2 ⊆ W2 → V1 + V2 ⊆ W1 + W2`. -/
theorem th11 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {V1 V2 W1 W2 : TarskiSet.{u}} (h1 : V1 ⊆ W1) (h2 : V2 ⊆ W2) :
    RUSUB_4.setAdd X V1 V2 ⊆ RUSUB_4.setAdd X W1 W2 := by
  intro z hz
  obtain ⟨u, v, hu, hv, hu1, hv2, rfl⟩ := (RUSUB_4.setAdd_mem hne).mp hz
  exact th3 hne hu hv (h1 u hu1) (h2 v hv2)

/-- `RLTOPSP1:12` (`Th12`): `0.X ∈ V2 → V1 ⊆ V1 + V2`. -/
theorem th12 {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    (hrz : isRightZeroed X) {V1 V2 : TarskiSet.{u}} (hV1 : V1 ⊆ X.carrier) (h0 : X.ZeroF ∈ V2) :
    V1 ⊆ RUSUB_4.setAdd X V1 V2 := by
  intro u hu
  have huX := hV1 u hu
  exact hrz u (isElem_of_mem huX) ▸ th3 hne huX (zero_mem hne) hu h0

/-- `RLTOPSP1:13` (`Th13`): `r * {0.X} = {0.X}`. -/
theorem th13 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    CONVEX1.setSmul X r (TARSKI.singleton X.ZeroF) = TARSKI.singleton X.ZeroF := by
  apply TARSKI.th1; intro z
  rw [CONVEX1.setSmul_mem hX.1 hr, TARSKI.def1]
  constructor
  · rintro ⟨v, _, hv, rfl⟩
    rw [(TARSKI.def1 _ _).mp hv, rls_smul_zero hX hr]
  · rintro rfl
    exact ⟨X.ZeroF, zero_mem hX.1, (TARSKI.def1 _ _).mpr rfl, (rls_smul_zero hX hr).symm⟩

/-- `RLTOPSP1:14`: if `r ≠ 0` and `0.X ∈ r * M`, then `0.X ∈ M`. -/
theorem th14 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {M r : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u}))
    (h0 : X.ZeroF ∈ CONVEX1.setSmul X r M) : X.ZeroF ∈ M := by
  obtain ⟨v, hv, hvM, hv0⟩ := (CONVEX1.setSmul_mem hX.1 hr).mp h0
  have hveq : v = X.ZeroF := by
    have hinv : XREAL_0.isReal (r⁻¹ᶜ) := XREAL_0.inv_isReal hr
    have h1 : smul X (r⁻¹ᶜ) (smul X r v) = v := by
      rw [← rls_smul_assoc hX hinv hr hv, inv_mul_one hr hr0, rls_one_smul hX hv]
    rw [← hv0, rls_smul_zero hX hinv] at h1; exact h1.symm
  exact hveq ▸ hvM

/-- `RLTOPSP1:15` (`Th15`): for `r ≠ 0`, `(r * M) ∩ (r * N) = r * (M ∩ N)`. -/
theorem th15 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {M N r : TarskiSet.{u}}
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    CONVEX1.setSmul X r M ∩ CONVEX1.setSmul X r N = CONVEX1.setSmul X r (M ∩ N) := by
  have hinv : XREAL_0.isReal (r⁻¹ᶜ) := XREAL_0.inv_isReal hr
  apply TARSKI.th1; intro z
  rw [XBOOLE_0.def4, CONVEX1.setSmul_mem hX.1 hr, CONVEX1.setSmul_mem hX.1 hr, CONVEX1.setSmul_mem hX.1 hr]
  constructor
  · rintro ⟨⟨u, hu, huM, rfl⟩, ⟨v, hv, hvN, huv⟩⟩
    have heq : u = v := by
      have h1 : smul X (r⁻¹ᶜ) (smul X r u) = u := by
        rw [← rls_smul_assoc hX hinv hr hu, inv_mul_one hr hr0, rls_one_smul hX hu]
      have h2 : smul X (r⁻¹ᶜ) (smul X r v) = v := by
        rw [← rls_smul_assoc hX hinv hr hv, inv_mul_one hr hr0, rls_one_smul hX hv]
      rw [← h1, huv, h2]
    exact ⟨u, hu, (XBOOLE_0.def4 _ _ _).mpr ⟨huM, heq ▸ hvN⟩, rfl⟩
  · rintro ⟨u, hu, huMN, rfl⟩
    obtain ⟨huM, huN⟩ := (XBOOLE_0.def4 _ _ _).mp huMN
    exact ⟨⟨u, hu, huM, rfl⟩, ⟨u, hu, huN, rfl⟩⟩

/-- `RLTOPSP1:16`: superset of a neighborhood of `x` is a neighborhood of `x`. -/
theorem th16 {X : TopStruct.{u}} {x A B : TarskiSet.{u}}
    (hA : CONNSP_2.isNeighborhoodOfPoint X x A) (hB : B ⊆ X.carrier) (hAB : A ⊆ B) :
    CONNSP_2.isNeighborhoodOfPoint X x B :=
  ⟨hB, TOPS_1.th19 hAB x hA.2⟩

/-! ## Convexity, `conv`, and Line Segments (`Def1`–`Def3`, `th17`–`th23`) -/

/-- `RLTOPSP1:def 1` (`Def1`): closed-interval characterization of convexity (`0 ≤ r ≤ 1`). -/
theorem def1 {V : RLSStruct.{u}} (hV : isRealLinearSpace V) {M : TarskiSet.{u}} :
    CONVEX1.isConvex V M ↔
      ∀ u v r, u ∈ V.carrier → v ∈ V.carrier → XREAL_0.isReal r →
        (∅ : TarskiSet.{u}) ≤ᵉ r → r ≤ᵉ FUNCT_3.one → u ∈ M → v ∈ M →
        ALGSTR_0.add V.toAddMagma (smul V r u) (smul V (FUNCT_3.one -ᶜ r) v) ∈ M := by
  constructor
  · intro hC u v r hu hv hr hr0 hr1 huM hvM
    by_cases h0 : r = (∅ : TarskiSet.{u})
    · have h10 : (FUNCT_3.one : TarskiSet.{u}) -ᶜ (∅ : TarskiSet.{u}) = FUNCT_3.one := by
        rw [← XCMPLX_1.th14 (real_isComplex one_isReal)]
        exact XCMPLX_1.th18 (real_isComplex one_isReal) (real_isComplex one_isReal)
      rw [h0, rls_zero_smul hV hu, h10, rls_one_smul hV hv, rls_zero_add hV hv]; exact hvM
    · by_cases h1 : r = FUNCT_3.one
      · rw [h1, rls_one_smul hV hu, XCMPLX_1.th14 (real_isComplex one_isReal),
            rls_zero_smul hV hv, rls_add_zero hV hu]; exact huM
      · exact hC u v r hu hv hr ⟨hr0, fun h => h0 h.symm⟩ ⟨hr1, h1⟩ huM hvM
  · intro h u v r hu hv hr hr0 hr1 huM hvM
    exact h u v r hu hv hr hr0.1 hr1.1 huM hvM

/-- `RLTOPSP1:17`: if `M` is convex then `conv(M) = M`. -/
theorem th17 {X : RLSStruct.{u}} {M : TarskiSet.{u}} (hMsub : M ⊆ X.carrier) (hMc : CONVEX1.isConvex X M) :
    CONVEX1.conv X M = M := by
  apply XBOOLE_0.def10.mpr; refine ⟨CONVEX1.th30 hMsub hMc (fun _ h => h), fun x hx => ?_⟩
  have hne : CONVEX1.ConvexFamily X M ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff M).mp (h0 ▸ CONVEX1.ConvexFamily_mem.mpr ⟨hMsub, hMc, fun _ h => h⟩)
  exact (SETFAM_1.def1 hne).mpr fun N hN => (CONVEX1.ConvexFamily_mem.mp hN).2.2 x hx

/-- `RLTOPSP1:18` (`Th18`): `r * conv(M) = conv(r * M)`. -/
theorem th18 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {M r : TarskiSet.{u}}
    (hMsub : M ⊆ X.carrier) (hr : XREAL_0.isReal r) :
    CONVEX1.setSmul X r (CONVEX1.conv X M) = CONVEX1.conv X (CONVEX1.setSmul X r M) := by
  have hconv_sub : CONVEX1.conv X M ⊆ X.carrier := CONVEX1.th30 (fun _ h => h) (fun _ _ _ _ _ _ _ _ _ _ => add_mem hX.1 (smul_mem hX.1 ‹_› ‹_›) (smul_mem hX.1 (XREAL_0.sub_isReal one_isReal ‹_›) ‹_›)) hMsub
  have hM_in_conv : M ⊆ CONVEX1.conv X M := fun x hx => by
    have hne : CONVEX1.ConvexFamily X M ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      (XBOOLE_0.empty_iff X.carrier).mp (h0 ▸ CONVEX1.ConvexFamily_mem.mpr ⟨fun _ h => h, fun _ _ _ _ _ _ _ _ _ _ => add_mem hX.1 (smul_mem hX.1 ‹_› ‹_›) (smul_mem hX.1 (XREAL_0.sub_isReal one_isReal ‹_›) ‹_›), hMsub⟩)
    exact (SETFAM_1.def1 hne).mpr fun N hN => (CONVEX1.ConvexFamily_mem.mp hN).2.2 x hx
  by_cases hr0 : r = (∅ : TarskiSet.{u})
  · rw [hr0]
    by_cases hM0 : M = (∅ : TarskiSet.{u})
    · have hc0 : CONVEX1.conv X (∅ : TarskiSet.{u}) = ∅ :=
        th17 XBOOLE_1.th2 (fun _ _ _ _ _ _ _ _ h => absurd h (XBOOLE_0.empty_iff _).mp)
      rw [hM0, hc0, CONVEX1.th33 hX.1 zero_isReal, hc0]
    · have hne_c : CONVEX1.conv X M ≠ (∅ : TarskiSet.{u}) := fun h0 => by
        obtain ⟨x, hx⟩ := XBOOLE_0.th7 hM0
        exact (XBOOLE_0.empty_iff x).mp (h0 ▸ hM_in_conv x hx)
      rw [CONVEX1.th34 hX hconv_sub hne_c, CONVEX1.th34 hX hMsub hM0]
      have hsing_c : CONVEX1.isConvex X (TARSKI.singleton X.ZeroF) := by
        intro u v t _ _ ht _ _ hu hv
        rw [(TARSKI.def1 _ _).mp hu, (TARSKI.def1 _ _).mp hv, rls_smul_zero hX ht,
            rls_smul_zero hX (XREAL_0.sub_isReal one_isReal ht), rls_add_zero hX (zero_mem hX.1)]
        exact (TARSKI.def1 _ _).mpr rfl
      exact (th17 (fun x hx => (TARSKI.def1 _ _).mp hx ▸ zero_mem hX.1) hsing_c).symm
  · apply XBOOLE_0.def10.mpr; constructor
    · have hinv : XREAL_0.isReal (r⁻¹ᶜ) := XREAL_0.inv_isReal hr
      have hrc : CONVEX1.isConvex X (CONVEX1.setSmul X (r⁻¹ᶜ) (CONVEX1.conv X (CONVEX1.setSmul X r M))) :=
        CONVEX1.th1 hX.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2.2.1 hinv (CONVEX1.conv_isConvex X _)
      have hM_sub_inv : M ⊆ CONVEX1.setSmul X (r⁻¹ᶜ) (CONVEX1.conv X (CONVEX1.setSmul X r M)) := by
        intro x hx
        have hxX := hMsub x hx
        have hrx_in : smul X r x ∈ CONVEX1.conv X (CONVEX1.setSmul X r M) := by
          have hne : CONVEX1.ConvexFamily X (CONVEX1.setSmul X r M) ≠ (∅ : TarskiSet.{u}) := fun h0 =>
            (XBOOLE_0.empty_iff X.carrier).mp (h0 ▸ CONVEX1.ConvexFamily_mem.mpr ⟨fun _ h => h, fun _ _ _ _ _ _ _ _ _ _ => add_mem hX.1 (smul_mem hX.1 ‹_› ‹_›) (smul_mem hX.1 (XREAL_0.sub_isReal one_isReal ‹_›) ‹_›), CONVEX1.setSmul_sub X r M⟩)
          exact (SETFAM_1.def1 hne).mpr fun N hN => (CONVEX1.ConvexFamily_mem.mp hN).2.2 _ (th1 hX.1 hxX hr hx)
        refine (CONVEX1.setSmul_mem hX.1 hinv).mpr ⟨smul X r x, smul_mem hX.1 hr hxX, hrx_in, ?_⟩
        rw [← rls_smul_assoc hX hinv hr hxX, inv_mul_one hr hr0, rls_one_smul hX hxX]
      have hstep := CONVEX1.th30 (CONVEX1.setSmul_sub X _ _) hrc hM_sub_inv
      intro z hz
      obtain ⟨u, hu, huC, rfl⟩ := (CONVEX1.setSmul_mem hX.1 hr).mp hz
      obtain ⟨w, hw, hwC, hu_eq⟩ := (CONVEX1.setSmul_mem hX.1 hinv).mp (hstep u huC)
      have hzw : smul X r u = w := by
        rw [hu_eq, ← rls_smul_assoc hX hr hinv hw, XCMPLX_0.mul_comm (real_isComplex hr) (real_isComplex hinv),
            inv_mul_one hr hr0, rls_one_smul hX hw]
      exact hzw.symm ▸ hwC
    · refine CONVEX1.th30 (CONVEX1.setSmul_sub X r _) (CONVEX1.th1 hX.1 hX.2.2.2.2.2.1 hX.2.2.2.2.2.2.2.1 hr (CONVEX1.conv_isConvex X M)) ?_
      intro z hz
      obtain ⟨u, hu, huM, rfl⟩ := (CONVEX1.setSmul_mem hX.1 hr).mp hz
      exact th1 hX.1 hu hr (hM_in_conv u huM)

/-- `RLTOPSP1:19` (`Th19`): `M1 ⊆ M2 → ConvexFamily M2 ⊆ ConvexFamily M1`. -/
theorem th19 {X : RLSStruct.{u}} {M1 M2 : TarskiSet.{u}} (h12 : M1 ⊆ M2) :
    CONVEX1.ConvexFamily X M2 ⊆ CONVEX1.ConvexFamily X M1 := fun N hN => by
  obtain ⟨hNs, hNc, h2N⟩ := CONVEX1.ConvexFamily_mem.mp hN
  exact CONVEX1.ConvexFamily_mem.mpr ⟨hNs, hNc, XBOOLE_1.th1 h12 h2N⟩

/-- `RLTOPSP1:20` (`Th20`): `M1 ⊆ M2 → conv(M1) ⊆ conv(M2)`. -/
theorem th20 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {M1 M2 : TarskiSet.{u}}
    (hM2 : M2 ⊆ X.carrier) (h12 : M1 ⊆ M2) :
    CONVEX1.conv X M1 ⊆ CONVEX1.conv X M2 := by
  have hne : CONVEX1.ConvexFamily X M2 ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff X.carrier).mp (h0 ▸ CONVEX1.ConvexFamily_mem.mpr ⟨fun _ h => h,
      fun _ _ _ _ _ _ _ _ _ _ => add_mem hX.1 (smul_mem hX.1 ‹_› ‹_›) (smul_mem hX.1 (XREAL_0.sub_isReal one_isReal ‹_›) ‹_›), hM2⟩)
  exact SETFAM_1.th6 hne (th19 h12)

/-- `RLTOPSP1:21`: if `M` is convex, `0 ≤ r ≤ 1`, and `0.X ∈ M`, then `r * M ⊆ M`. -/
theorem th21 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {M r : TarskiSet.{u}}
    (hMc : CONVEX1.isConvex X M) (hr : XREAL_0.isReal r)
    (hr0 : (∅ : TarskiSet.{u}) ≤ᵉ r) (hr1 : r ≤ᵉ FUNCT_3.one) (h0M : X.ZeroF ∈ M) :
    CONVEX1.setSmul X r M ⊆ M := by
  intro z hz
  obtain ⟨u, hu, huM, rfl⟩ := (CONVEX1.setSmul_mem hX.1 hr).mp hz
  have h := (def1 hX).mp hMc u X.ZeroF r hu (zero_mem hX.1) hr hr0 hr1 huM h0M
  rw [rls_smul_zero hX (XREAL_0.sub_isReal one_isReal hr), rls_add_zero hX (smul_mem hX.1 hr hu)] at h
  exact h

/-- `RLTOPSP1:def 2` (`Def2`): closed line segment `LSeg(v, w) = {(1-r)*v + r*w | 0 ≤ r ≤ 1}`. -/
noncomputable def LSeg (X : RLSStruct.{u}) (v w : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep X.carrier (fun z => ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one ∧
    z = ALGSTR_0.add X.toAddMagma (smul X (FUNCT_3.one -ᶜ r) v) (smul X r w))

theorem LSeg_sub (X : RLSStruct.{u}) (v w : TarskiSet.{u}) : LSeg X v w ⊆ X.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

theorem LSeg_mem {X : RLSStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {v w z : TarskiSet.{u}} (hv : v ∈ X.carrier) (hw : w ∈ X.carrier) :
    z ∈ LSeg X v w ↔ ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) ≤ᵉ r ∧ r ≤ᵉ FUNCT_3.one ∧
      z = ALGSTR_0.add X.toAddMagma (smul X (FUNCT_3.one -ᶜ r) v) (smul X r w) := by
  unfold LSeg; rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨r, hr, h0, h1, hz⟩ => ⟨?_, r, hr, h0, h1, hz⟩⟩
  rw [hz]; exact add_mem hne (smul_mem hne (XREAL_0.sub_isReal one_isReal hr) hv) (smul_mem hne hr hw)

/-- `RLTOPSP1:22`: `M` is convex iff `∀ u, w ∈ M, LSeg(u, w) ⊆ M`. -/
theorem th22 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {M : TarskiSet.{u}} :
    CONVEX1.isConvex X M ↔ ∀ u w, u ∈ X.carrier → w ∈ X.carrier → u ∈ M → w ∈ M → LSeg X u w ⊆ M := by
  rw [def1 hX]
  constructor
  · intro h u w hu hw huM hwM z hz
    obtain ⟨r, hr, h0, h1, rfl⟩ := (LSeg_mem hX.1 hu hw).mp hz
    rw [rls_add_comm hX (smul_mem hX.1 (XREAL_0.sub_isReal one_isReal hr) hu) (smul_mem hX.1 hr hw)]
    exact h w u r hw hu hr h0 h1 hwM huM
  · intro h u v r hu hv hr h0 h1 huM hvM
    rw [rls_add_comm hX (smul_mem hX.1 hr hu) (smul_mem hX.1 (XREAL_0.sub_isReal one_isReal hr) hv)]
    exact h v u hv hu hvM huM _ ((LSeg_mem hX.1 hv hu).mpr ⟨r, hr, h0, h1, rfl⟩)

/-- `RLTOPSP1:def 3` (`Def3`): `P is convex-membered`. -/
def isConvexMembered (V : RLSStruct.{u}) (P : TarskiSet.{u}) : Prop :=
  ∀ M, M ∈ P → CONVEX1.isConvex V M

/-- `RLTOPSP1:23`: intersection `meet F` of a convex-membered family is convex. -/
theorem th23 {V : RLSStruct.{u}} {F : TarskiSet.{u}} (hF : isConvexMembered V F) :
    CONVEX1.isConvex V (SETFAM_1.meet F) :=
  CONVEX1.th15 hF

/-! ## Negation, Symmetry, and Circled Sets (`Def4`–`Def7`, `th24`–`th30`) -/

/-- `RLTOPSP1:def 4`: `-A = (-1) * A`. -/
noncomputable def setNeg (X : RLSStruct.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  CONVEX1.setSmul X (-ᶜ FUNCT_3.one) A

theorem setNeg_mem {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {A z : TarskiSet.{u}} :
    z ∈ setNeg X A ↔ ∃ v, v ∈ X.carrier ∧ v ∈ A ∧ z = ALGSTR_0.neg X.toAddLoopStr v := by
  unfold setNeg; rw [CONVEX1.setSmul_mem hX.1 neg_one_isReal]
  exact ⟨fun ⟨v, hv, hvA, hz⟩ => ⟨v, hv, hvA, hz.trans (rls_neg_eq hX hv).symm⟩,
         fun ⟨v, hv, hvA, hz⟩ => ⟨v, hv, hvA, hz.trans (rls_neg_eq hX hv)⟩⟩

/-- `RLTOPSP1:24` (`Th24`): `v + M` meets `N` iff `v ∈ N + (-M)`. -/
theorem th24 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {M N v : TarskiSet.{u}} (hv : v ∈ X.carrier) :
    XBOOLE_0.meets (RUSUB_4.setAddVec X.toAddLoopStr v M) N ↔ v ∈ RUSUB_4.setAdd X.toAddLoopStr N (setNeg X M) := by
  rw [RUSUB_4.setAdd_mem hX.1]
  constructor
  · intro hmeet
    obtain ⟨w, hw⟩ := XBOOLE_0.th7 hmeet
    obtain ⟨hw1, hwN⟩ := (XBOOLE_0.def4 _ _ _).mp hw
    obtain ⟨u, hu, huM, hwu⟩ := (RUSUB_4.setAddVec_mem hX.1 hv).mp hw1
    have hwX : w ∈ X.carrier := hwu ▸ add_mem hX.1 hv hu
    refine ⟨w, ALGSTR_0.neg X.toAddLoopStr u, hwX, neg_mem hX.1 hu, hwN, (setNeg_mem hX).mpr ⟨u, hu, huM, rfl⟩, ?_⟩
    rw [hwu, rls_add_assoc hX hv hu (neg_mem hX.1 hu), rls_add_neg hX hu, rls_add_zero hX hv]
  · rintro ⟨w, z, hw, _, hwN, hzM, hveq⟩
    obtain ⟨u, hu, huM, rfl⟩ := (setNeg_mem hX).mp hzM
    have hwu : w = ALGSTR_0.add X.toAddMagma v u := by
      rw [hveq, rls_add_assoc hX hw (neg_mem hX.1 hu) hu,
          rls_add_comm hX (neg_mem hX.1 hu) hu, rls_add_neg hX hu, rls_add_zero hX hw]
    have hw_in : w ∈ RUSUB_4.setAddVec X.toAddLoopStr v M ∩ N :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨hwu ▸ lm1 hX.1 hv hu huM, hwN⟩
    exact fun h0 => (XBOOLE_0.empty_iff w).mp (h0 ▸ hw_in)

/-- `RLTOPSP1:def 5` (`Def5`): `A is symmetric` iff `A = -A`. -/
def isSymmetric (X : RLSStruct.{u}) (A : TarskiSet.{u}) : Prop :=
  A = setNeg X A

/-- `RLTOPSP1:25` (`Th25`): if `A` is symmetric and `x ∈ A`, then `-x ∈ A`. -/
theorem th25 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {A x : TarskiSet.{u}}
    (hAsym : isSymmetric X A) (hx : x ∈ X.carrier) (hxA : x ∈ A) :
    ALGSTR_0.neg X.toAddLoopStr x ∈ A := by
  rw [hAsym]; exact (setNeg_mem hX).mpr ⟨x, hx, hxA, rfl⟩

/-- `RLTOPSP1:def 6` (`Def6`): `A is circled` iff `∀ r, |r| ≤ 1 → r * A ⊆ A`. -/
def isCircled (X : RLSStruct.{u}) (A : TarskiSet.{u}) : Prop :=
  ∀ r, XREAL_0.isReal r → COMPLEX1.cabs r ≤ᵉ FUNCT_3.one → CONVEX1.setSmul X r A ⊆ A

/-- `RLTOPSP1:26` (`Th26`): `{0.X}` is circled. -/
theorem th26 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) :
    isCircled X (TARSKI.singleton X.ZeroF) := fun r hr _ => by
  rw [th13 hX hr]

/-- `RLTOPSP1:27` (`Th27`): every non-empty circled subset of a `RealLinearSpace` contains `0.X`. -/
theorem th27 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {B : TarskiSet.{u}}
    (hBsub : B ⊆ X.carrier) (hBne : B ≠ (∅ : TarskiSet.{u})) (hBc : isCircled X B) :
    X.ZeroF ∈ B := by
  obtain ⟨x, hxB⟩ := XBOOLE_0.th7 hBne
  have hxX := hBsub x hxB
  have h0le1 : COMPLEX1.cabs (∅ : TarskiSet.{u}) ≤ᵉ FUNCT_3.one := by
    rw [COMPLEX1.th44]; exact zero_le_one
  have h := hBc (∅ : TarskiSet.{u}) zero_isReal h0le1
  exact h X.ZeroF (rls_zero_smul hX hxX ▸ th1 hX.1 hxX zero_isReal hxB)

/-- `RLTOPSP1:28` (`Th28`): if `A` is circled and `|r| = 1`, then `r * A = A`. -/
theorem th28 {X : RLSStruct.{u}} (hX : isRealLinearSpace X) {A r : TarskiSet.{u}}
    (hAsub : A ⊆ X.carrier) (hAc : isCircled X A) (hr : XREAL_0.isReal r)
    (hr1 : COMPLEX1.cabs r = FUNCT_3.one) :
    CONVEX1.setSmul X r A = A := by
  have hr0 : r ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    rw [h0, COMPLEX1.th44] at hr1; exact zero_ne_one hr1
  have hinv : XREAL_0.isReal (r⁻¹ᶜ) := XREAL_0.inv_isReal hr
  have hinv_abs : COMPLEX1.cabs (r⁻¹ᶜ) = FUNCT_3.one := by
    have h1 : (r⁻¹ᶜ : TarskiSet.{u}) = FUNCT_3.one /ᶜ r :=
      (XCMPLX_1.th215 (real_isComplex hr)).symm
    rw [h1, ABSVALUE.th7 hr, hr1]
    exact XCMPLX_1.th60 (real_isComplex one_isReal) zero_ne_one.symm
  apply XBOOLE_0.def10.mpr
  refine ⟨hAc r hr (by rw [hr1]; exact XXREAL_0.le_refl (real_isExtReal one_isReal)), fun x hxA => ?_⟩
  have hxX := hAsub x hxA
  have hinv_in : smul X (r⁻¹ᶜ) x ∈ A :=
    hAc (r⁻¹ᶜ) hinv (by rw [hinv_abs]; exact XXREAL_0.le_refl (real_isExtReal one_isReal)) _ (th1 hX.1 hxX hinv hxA)
  refine (CONVEX1.setSmul_mem hX.1 hr).mpr ⟨smul X (r⁻¹ᶜ) x, smul_mem hX.1 hinv hxX, hinv_in, ?_⟩
  rw [← rls_smul_assoc hX hr hinv hxX, mul_inv_one hr hr0, rls_one_smul hX hxX]

/-- `RLTOPSP1:def 7` (`Def7`): `F is circled-membered`. -/
def isCircledMembered (X : RLSStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ V, V ∈ F → isCircled X V

/-- `RLTOPSP1:29`: union of a circled-membered family is circled. -/
theorem th29 {X : RLSStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {F : TarskiSet.{u}}
    (hF : isCircledMembered X F) : isCircled X (TARSKI.union F) := by
  intro r hr hr1 z hz
  obtain ⟨v, hv, hvU, rfl⟩ := (CONVEX1.setSmul_mem hne hr).mp hz
  obtain ⟨V, hvV, hVF⟩ := (TARSKI.def4 F v).mp hvU
  exact (TARSKI.def4 F _).mpr ⟨V, hF V hVF r hr hr1 _ (th1 hne hv hr hvV), hVF⟩

/-- `RLTOPSP1:30`: intersection `meet F` of a circled-membered family is circled. -/
theorem th30 {X : RLSStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u})) {F : TarskiSet.{u}}
    (hF : isCircledMembered X F) : isCircled X (SETFAM_1.meet F) := by
  intro r hr hr1 z hz
  obtain ⟨v, hv, hvM, rfl⟩ := (CONVEX1.setSmul_mem hne hr).mp hz
  by_cases hFne : F = (∅ : TarskiSet.{u})
  · rw [hFne] at hvM
    obtain ⟨Y, _, hY⟩ := (TARSKI.def4 (∅ : TarskiSet.{u}) v).mp ((SETFAM_1.meet_sep _ _).mp hvM).1
    exact False.elim ((XBOOLE_0.empty_iff Y).mp hY)
  · apply (SETFAM_1.def1 hFne).mpr
    intro V hVF
    exact hF V hVF r hr hr1 _ (th1 hne hv hr ((SETFAM_1.def1 hFne).mp hvM V hVF))


/-! ## Section 2: Real Linear Topological Spaces (RLTopStruct, Def 8–10, Th 31–45) -/

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ FUNCT_3.one :=
  ⟨zero_le_one, zero_ne_one⟩

private theorem setAddVec_sub {X : ALGSTR_0.AddLoopStr.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {x M : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    RUSUB_4.setAddVec X x M ⊆ X.carrier := by
  intro z hz
  obtain ⟨y, hy, _, rfl⟩ := (RUSUB_4.setAddVec_mem hne hx).mp hz
  exact add_mem hne hx hy

private theorem rls_neg_add {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {x : TarskiSet.{u}} (hx : x ∈ V.carrier) :
    ALGSTR_0.add V.toAddMagma (ALGSTR_0.neg V.toAddLoopStr x) x = V.ZeroF := by
  rw [rls_add_comm hV (neg_mem hV.1 hx) hx]
  exact rls_add_neg hV hx

private theorem cl_sub (T : TopStruct.{u}) (A : TarskiSet.{u}) :
    PRE_TOPC.Cl T A ⊆ T.carrier :=
  PRE_TOPC.Cl_isSubset T A

private theorem cl_isClosed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (A : TarskiSet.{u}) :
    PRE_TOPC.isClosed T (PRE_TOPC.Cl T A) :=
  (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T A)).2 hT PRE_TOPC.Cl_idempotent

private theorem sub_cl {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    A ⊆ PRE_TOPC.Cl T A :=
  PRE_TOPC.th18 hA

private theorem le_lt_trans_real {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a ≤ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  ⟨XXREAL_0.th2 (real_isExtReal ha) (real_isExtReal hb) (real_isExtReal hc) hab hbc.1,
   fun hac => hbc.2 (XXREAL_0.th1 (real_isExtReal hb) (real_isExtReal hc) hbc.1 (hac ▸ hab))⟩

private theorem lt_trans_real {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (hab : a <ᵉ b) (hbc : b <ᵉ c) : a <ᵉ c :=
  le_lt_trans_real ha hb hc hab.1 hbc

/-- `RLTOPSP1:struct 1`: `RLTopStruct` extending `RLSStruct` with a topology. -/
structure RLTopStruct extends RLSStruct.{u} where
  topology : TarskiSet.{u}
  topology_family : topology ⊆ ZFMISC_1.bool carrier

/-- Underlying `TopStruct` of an `RLTopStruct`. -/
def RLTopStruct.toTopStruct (X : RLTopStruct.{u}) : TopStruct.{u} :=
  ⟨X.toOneSorted, X.topology, X.topology_family⟩

/-- `RLTOPSP1:def 8` (`Def8`): `X is add-continuous`. -/
def isAddContinuous (X : RLTopStruct.{u}) : Prop :=
  ∀ x1 x2 V, x1 ∈ X.carrier → x2 ∈ X.carrier → V ⊆ X.carrier →
    PRE_TOPC.isOpen X.toTopStruct V → ALGSTR_0.add X.toAddMagma x1 x2 ∈ V →
    ∃ V1 V2, V1 ⊆ X.carrier ∧ V2 ⊆ X.carrier ∧
      PRE_TOPC.isOpen X.toTopStruct V1 ∧ PRE_TOPC.isOpen X.toTopStruct V2 ∧
      x1 ∈ V1 ∧ x2 ∈ V2 ∧ RUSUB_4.setAdd X.toAddLoopStr V1 V2 ⊆ V

/-- `RLTOPSP1:def 9` (`Def9`): `X is Mult-continuous`. -/
def isMultContinuous (X : RLTopStruct.{u}) : Prop :=
  ∀ a x V, XREAL_0.isReal a → x ∈ X.carrier → V ⊆ X.carrier →
    PRE_TOPC.isOpen X.toTopStruct V → smul X.toRLSStruct a x ∈ V →
    ∃ r W, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      W ⊆ X.carrier ∧ PRE_TOPC.isOpen X.toTopStruct W ∧ x ∈ W ∧
      ∀ s, XREAL_0.isReal s → COMPLEX1.cabs (s -ᶜ a) <ᵉ r →
        CONVEX1.setSmul X.toRLSStruct s W ⊆ V

/-- `RLTOPSP1` mode `LinearTopSpace`: add-continuous, Mult-continuous, TopSpace-like RealLinearSpace. -/
def isLinearTopSpace (X : RLTopStruct.{u}) : Prop :=
  isRealLinearSpace X.toRLSStruct ∧
  PRE_TOPC.isTopSpace X.toTopStruct ∧
  isAddContinuous X ∧
  isMultContinuous X

/-- Cluster registration: existence of a `LinearTopSpace` (the trivial one-point space). -/
theorem linearTopSpace_exists : ∃ X : RLTopStruct.{u}, isLinearTopSpace X := by
  let S : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  have h0S : (∅ : TarskiSet.{u}) ∈ S := (TARSKI.def1 _ _).mpr rfl
  have hSne : S ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff _).mp (h ▸ h0S)
  have hS_eq : ∀ x, x ∈ S → x = (∅ : TarskiSet.{u}) := fun x hx => (TARSKI.def1 _ _).mp hx
  obtain ⟨addF, hadd_fun, hadd_dom, hadd_val⟩ :=
    FUNCT_1.sch_Lambda (ZFMISC_1.product S S) (fun _ => (∅ : TarskiSet.{u}))
  have hadd_fn : FUNCT_2.isFunctionOf addF (ZFMISC_1.product S S) S :=
    FUNCT_2.functionOf_of hadd_fun hadd_dom (fun y hy => by
      obtain ⟨p, hp, hpy⟩ := (FUNCT_1.def3 hadd_fun.2).mp hy
      rw [hpy, hadd_val p (hadd_dom ▸ hp)]; exact h0S)
  obtain ⟨multF, hmult_fun, hmult_dom, hmult_val⟩ :=
    FUNCT_1.sch_Lambda (ZFMISC_1.product NUMBERS.REAL S) (fun _ => (∅ : TarskiSet.{u}))
  have hmult_fn : FUNCT_2.isFunctionOf multF (ZFMISC_1.product NUMBERS.REAL S) S :=
    FUNCT_2.functionOf_of hmult_fun hmult_dom (fun y hy => by
      obtain ⟨p, hp, hpy⟩ := (FUNCT_1.def3 hmult_fun.2).mp hy
      rw [hpy, hmult_val p (hmult_dom ▸ hp)]; exact h0S)
  let X : RLTopStruct.{u} :=
    { carrier := S
      ZeroF := (∅ : TarskiSet.{u})
      zeroF_elem := isElem_of_mem h0S
      addF := addF
      addF_binOp := hadd_fn
      Mult := multF
      Mult_isFunctionOf := hmult_fn
      topology := ZFMISC_1.bool S
      topology_family := fun _ h => h }
  have hadd_eq : ∀ x y, x ∈ S → y ∈ S → ALGSTR_0.add X.toAddMagma x y = (∅ : TarskiSet.{u}) := by
    intro x y hx hy
    exact hadd_val (TARSKI.pair x y) (ZFMISC_1.th87.mpr ⟨hx, hy⟩)
  have hsmul_eq : ∀ a x, XREAL_0.isReal a → x ∈ S → smul X.toRLSStruct a x = (∅ : TarskiSet.{u}) := by
    intro a x ha hx
    exact hmult_val (TARSKI.pair a x) (ZFMISC_1.th87.mpr ⟨ha, hx⟩)
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · -- isRealLinearSpace
    refine ⟨hSne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      have hx' := mem_of_isElem hSne hx
      have hy' := mem_of_isElem hSne hy
      rw [hadd_eq x y hx' hy', hadd_eq y x hy' hx']
    · intro x y z hx hy hz
      have hx' := mem_of_isElem hSne hx
      have hy' := mem_of_isElem hSne hy
      have hz' := mem_of_isElem hSne hz
      rw [hadd_eq x y hx' hy', hadd_eq (∅ : TarskiSet.{u}) z h0S hz',
          hadd_eq y z hy' hz', hadd_eq x (∅ : TarskiSet.{u}) hx' h0S]
    · intro x hx
      have hx' := mem_of_isElem hSne hx
      change ALGSTR_0.add X.toAddMagma x (∅ : TarskiSet.{u}) = x
      rw [hadd_eq x (∅ : TarskiSet.{u}) hx' h0S, hS_eq x hx']
    · intro x hx
      have hx' := mem_of_isElem hSne hx
      exact ⟨(∅ : TarskiSet.{u}), isElem_of_mem h0S, hadd_eq x (∅ : TarskiSet.{u}) hx' h0S⟩
    · intro a x y ha hx hy
      have hx' := mem_of_isElem hSne hx
      have hy' := mem_of_isElem hSne hy
      rw [hadd_eq x y hx' hy', hsmul_eq a (∅ : TarskiSet.{u}) ha h0S,
          hsmul_eq a x ha hx', hsmul_eq a y ha hy', hadd_eq (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) h0S h0S]
    · intro a b x ha hb hx
      have hx' := mem_of_isElem hSne hx
      rw [hsmul_eq (a +ᶜ b) x (XREAL_0.add_isReal ha hb) hx',
          hsmul_eq a x ha hx', hsmul_eq b x hb hx', hadd_eq (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) h0S h0S]
    · intro a b x ha hb hx
      have hx' := mem_of_isElem hSne hx
      rw [hsmul_eq (a *ᶜ b) x (XREAL_0.mul_isReal ha hb) hx',
          hsmul_eq b x hb hx', hsmul_eq a (∅ : TarskiSet.{u}) ha h0S]
    · intro x hx
      have hx' := mem_of_isElem hSne hx
      rw [hsmul_eq FUNCT_3.one x one_isReal hx', hS_eq x hx']
  · -- isTopSpace
    refine ⟨(ZFMISC_1.def1 S S).mpr (fun _ h => h), ?_, ?_⟩
    · intro F hF _; apply (ZFMISC_1.def1 S _).mpr; intro z hz
      obtain ⟨A, hzA, hAF⟩ := (TARSKI.def4 F z).mp hz
      exact (ZFMISC_1.def1 S A).mp (hF A hAF) z hzA
    · intro P Q hP _ _ _
      apply (ZFMISC_1.def1 S _).mpr; intro z hz
      exact hP z ((XBOOLE_0.def4 P Q z).mp hz).1
  · -- isAddContinuous
    intro x1 x2 V hx1 hx2 _ _ hsumV
    refine ⟨S, S, fun _ h => h, fun _ h => h,
      (ZFMISC_1.def1 S S).mpr (fun _ h => h), (ZFMISC_1.def1 S S).mpr (fun _ h => h),
      hx1, hx2, fun z hz => ?_⟩
    obtain ⟨u, v, hu, hv, _, _, rfl⟩ := (RUSUB_4.setAdd_mem hSne).mp hz
    rw [hadd_eq u v hu hv, ← hadd_eq x1 x2 hx1 hx2]; exact hsumV
  · -- isMultContinuous
    intro a x V ha hx _ _ hsmulV
    refine ⟨FUNCT_3.one, S, one_isReal, zero_lt_one,
      fun _ h => h, (ZFMISC_1.def1 S S).mpr (fun _ h => h), hx, fun s hs _ z hz => ?_⟩
    obtain ⟨v, hv, _, rfl⟩ := (CONVEX1.setSmul_mem hSne hs).mp hz
    rw [hsmul_eq s v hs hv, ← hsmul_eq a x ha hx]; exact hsmulV

/-- `RLTOPSP1:31` (`Th31`): continuity of addition in neighborhoods. -/
theorem th31 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {x1 x2 V : TarskiSet.{u}} (hx1 : x1 ∈ X.carrier) (hx2 : x2 ∈ X.carrier)
    (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct (ALGSTR_0.add X.toAddMagma x1 x2) V) :
    ∃ V1 V2, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct x1 V1 ∧
      CONNSP_2.isNeighborhoodOfPoint X.toTopStruct x2 V2 ∧
      RUSUB_4.setAdd X.toAddLoopStr V1 V2 ⊆ V := by
  have hIntSub : TOPS_1.Int X.toTopStruct V ⊆ X.carrier :=
    XBOOLE_1.th1 (TOPS_1.th16 hV.1) hV.1
  obtain ⟨V1, V2, hV1s, hV2s, hV1o, hV2o, hx1V1, hx2V2, hsub⟩ :=
    hX.2.2.1 x1 x2 (TOPS_1.Int X.toTopStruct V) hx1 hx2 hIntSub
      (TOPS_1.Int_isOpen hX.2.1 V) hV.2
  refine ⟨V1, V2,
    CONNSP_2.th3 hX.2.1 hV1s hV1o hx1V1,
    CONNSP_2.th3 hX.2.1 hV2s hV2o hx2V2,
    XBOOLE_1.th1 hsub (TOPS_1.th16 hV.1)⟩

/-- `RLTOPSP1:32` (`Th32`): continuity of scalar multiplication in neighborhoods. -/
theorem th32 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {a x V : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hx : x ∈ X.carrier)
    (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct (smul X.toRLSStruct a x) V) :
    ∃ r W, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      CONNSP_2.isNeighborhoodOfPoint X.toTopStruct x W ∧
      ∀ s, XREAL_0.isReal s → COMPLEX1.cabs (s -ᶜ a) <ᵉ r →
        CONVEX1.setSmul X.toRLSStruct s W ⊆ V := by
  have hIntSub : TOPS_1.Int X.toTopStruct V ⊆ X.carrier :=
    XBOOLE_1.th1 (TOPS_1.th16 hV.1) hV.1
  obtain ⟨r, W, hr, hr0, hWs, hWo, hxW, hsub⟩ :=
    hX.2.2.2 a x (TOPS_1.Int X.toTopStruct V) ha hx hIntSub
      (TOPS_1.Int_isOpen hX.2.1 V) hV.2
  exact ⟨r, W, hr, hr0, CONNSP_2.th3 hX.2.1 hWs hWo hxW,
    fun s hs hlt => XBOOLE_1.th1 (hsub s hs hlt) (TOPS_1.th16 hV.1)⟩

/-- `RLTOPSP1:def 10` (`Def10`): translation map `transl(a, X)`. -/
noncomputable def transl (a : TarskiSet.{u}) (X : RLTopStruct.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda X.carrier (fun x => ALGSTR_0.add X.toAddMagma a x))

theorem transl_isFunction (a : TarskiSet.{u}) (X : RLTopStruct.{u}) :
    FUNCT_1.isFunction (transl a X) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda X.carrier (fun x => ALGSTR_0.add X.toAddMagma a x))).1

theorem transl_dom (a : TarskiSet.{u}) (X : RLTopStruct.{u}) :
    RELAT_1.dom (transl a X) = X.carrier :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda X.carrier (fun x => ALGSTR_0.add X.toAddMagma a x))).2.1

/-- `RLTOPSP1:def 10` (`Def10`): `(transl a X).x = a + x`. -/
theorem def10 {a : TarskiSet.{u}} {X : RLTopStruct.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) :
    FUNCT_1.apply (transl a X) x = ALGSTR_0.add X.toAddMagma a x :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda X.carrier (fun x => ALGSTR_0.add X.toAddMagma a x))).2.2 x hx

theorem transl_isFunctionOf {a : TarskiSet.{u}} {X : RLTopStruct.{u}} (ha : a ∈ X.carrier) :
    FUNCT_2.isFunctionOf (transl a X) X.carrier X.carrier := by
  have hfun := transl_isFunction a X
  have hdom := transl_dom a X
  refine FUNCT_2.functionOf_of hfun hdom (fun y hy => ?_)
  obtain ⟨x, hx, hxy⟩ := (FUNCT_1.def3 hfun.2).mp hy
  have hxX : x ∈ X.carrier := hdom ▸ hx
  rw [hxy, def10 hxX]
  exact add_mem (fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ ha)) ha hxX

theorem transl_unique {a : TarskiSet.{u}} {X : RLTopStruct.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier X.carrier)
    (hdom : RELAT_1.dom f = X.carrier)
    (hval : ∀ x, x ∈ X.carrier → FUNCT_1.apply f x = ALGSTR_0.add X.toAddMagma a x) :
    f = transl a X := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have htfun := transl_isFunction a X
  exact FUNCT_1.th2 hfun htfun (hdom.trans (transl_dom a X).symm)
    (fun x hx => by
      have hxX : x ∈ X.carrier := hdom ▸ hx
      rw [hval x hxX, def10 hxX])

/-- `RLTOPSP1:33` (`Th33`): `transl(a, X).:V = a + V`. -/
theorem th33 {X : RLTopStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {a V : TarskiSet.{u}} (ha : a ∈ X.carrier) :
    RELAT_1.image (transl a X) V = RUSUB_4.setAddVec X.toAddLoopStr a V := by
  have hfun := transl_isFunction a X
  have hdom := transl_dom a X
  apply TARSKI.th1; intro z
  rw [FUNCT_1.def6 hfun.2, RUSUB_4.setAddVec_mem hne ha]
  constructor
  · rintro ⟨x, hxdom, hxV, rfl⟩
    have hxX : x ∈ X.carrier := hdom ▸ hxdom
    exact ⟨x, hxX, hxV, def10 hxX⟩
  · rintro ⟨x, hxX, hxV, rfl⟩
    exact ⟨x, hdom.symm ▸ hxX, hxV, (def10 hxX).symm⟩

/-- `RLTOPSP1:34` (`Th34`): `rng transl(a, X) = X.carrier`. -/
theorem th34 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {a : TarskiSet.{u}} (ha : a ∈ X.carrier) :
    RELAT_1.rng (transl a X) = X.carrier := by
  have hfun := transl_isFunction a X
  have hdom := transl_dom a X
  apply TARSKI.th1; intro y
  rw [FUNCT_1.def3 hfun.2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxX : x ∈ X.carrier := hdom ▸ hx
    rw [def10 hxX]; exact add_mem hX.1.1 ha hxX
  · intro hy
    refine ⟨ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) y,
      hdom.symm ▸ add_mem hX.1.1 (neg_mem hX.1.1 ha) hy, ?_⟩
    rw [def10 (add_mem hX.1.1 (neg_mem hX.1.1 ha) hy),
        ← rls_add_assoc hX.1 ha (neg_mem hX.1.1 ha) hy,
        rls_add_neg hX.1 ha, rls_zero_add hX.1 hy]

/-- `RLTOPSP1:Lm8`: `transl(a, X)` is one-to-one. -/
theorem lm8 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {a : TarskiSet.{u}} (ha : a ∈ X.carrier) :
    FUNCT_1.isOneToOne (transl a X) := by
  have hdom := transl_dom a X
  intro x1 x2 hx1 hx2 heq
  have hx1X : x1 ∈ X.carrier := hdom ▸ hx1
  have hx2X : x2 ∈ X.carrier := hdom ▸ hx2
  rw [def10 hx1X, def10 hx2X] at heq
  have hneg := neg_mem hX.1.1 ha
  calc x1 = ALGSTR_0.add X.toAddMagma X.ZeroF x1 := (rls_zero_add hX.1 hx1X).symm
    _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) a) x1 := by
        rw [rls_neg_add hX.1 ha]
    _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) (ALGSTR_0.add X.toAddMagma a x1) :=
        rls_add_assoc hX.1 hneg ha hx1X
    _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) (ALGSTR_0.add X.toAddMagma a x2) := by
        rw [heq]
    _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) a) x2 :=
        (rls_add_assoc hX.1 hneg ha hx2X).symm
    _ = ALGSTR_0.add X.toAddMagma X.ZeroF x2 := by rw [rls_neg_add hX.1 ha]
    _ = x2 := rls_zero_add hX.1 hx2X

/-- `RLTOPSP1:35` (`Th35`): `(transl(a, X))⁻¹ = transl(-a, X)`. -/
theorem th35 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {a : TarskiSet.{u}} (ha : a ∈ X.carrier) :
    FUNCT_1.inv (transl a X) = transl (ALGSTR_0.neg X.toAddLoopStr a) X := by
  have hfun := transl_isFunction a X
  have hinj := lm8 hX ha
  have hinv_fun := FUNCT_1.inv_isFunction hfun hinj
  have h33 := FUNCT_1.th33 hinj
  have hinv_dom : RELAT_1.dom (FUNCT_1.inv (transl a X)) = X.carrier :=
    h33.1.symm.trans (th34 hX ha)
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv (transl a X)) X.carrier X.carrier :=
    FUNCT_2.functionOf_of hinv_fun hinv_dom (by rw [← h33.2, transl_dom])
  apply transl_unique hinv_fn hinv_dom
  intro y hy
  have hneg_a : ALGSTR_0.neg X.toAddLoopStr a ∈ X.carrier := neg_mem hX.1.1 ha
  have hzX : ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) y ∈ X.carrier :=
    add_mem hX.1.1 hneg_a hy
  have hzdom : ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) y ∈ RELAT_1.dom (transl a X) :=
    (transl_dom a X).symm ▸ hzX
  have hval : FUNCT_1.apply (transl a X) (ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) y) = y := by
    rw [def10 hzX, ← rls_add_assoc hX.1 ha hneg_a hy, rls_add_neg hX.1 ha, rls_zero_add hX.1 hy]
  calc FUNCT_1.apply (FUNCT_1.inv (transl a X)) y
      = FUNCT_1.apply (FUNCT_1.inv (transl a X))
          (FUNCT_1.apply (transl a X) (ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) y)) := by
          rw [hval]
    _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr a) y := (FUNCT_1.th34 hfun hinj hzdom).1

/-- `RLTOPSP1:Lm9`: `transl(a, X)` is continuous. -/
theorem lm9 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {a : TarskiSet.{u}} (ha : a ∈ X.carrier) :
    PRE_TOPC.isContinuous X.toTopStruct X.toTopStruct (transl a X) := by
  have hfn := transl_isFunctionOf ha
  have hfun := transl_isFunction a X
  have hdom := transl_dom a X
  refine (TOPS_2.th43 (X := X.toTopStruct) (Y := X.toTopStruct) hfn (fun h => h)).mpr ?_
  intro V hVX hVop
  have hinv_sub : RELAT_1.invimage (transl a X) V ⊆ X.carrier := by
    intro x hx; exact hdom ▸ ((FUNCT_1.def7 hfun.2).mp hx).1
  apply (TOPS_1.th25 hX.2.1 hinv_sub).mpr
  intro x
  constructor
  · intro hx
    have hxX : x ∈ X.carrier := hinv_sub x hx
    have haxV : ALGSTR_0.add X.toAddMagma a x ∈ V := by
      have := ((FUNCT_1.def7 hfun.2).mp hx).2
      rwa [def10 hxX] at this
    obtain ⟨V1, V2, _, hV2s, _, hV2o, haV1, hxV2, hsub⟩ :=
      hX.2.2.1 a x V ha hxX hVX hVop haxV
    refine ⟨V2, hV2s, hV2o, fun y hy => ?_, hxV2⟩
    have hyX : y ∈ X.carrier := hV2s y hy
    refine (FUNCT_1.def7 hfun.2).mpr ⟨hdom.symm ▸ hyX, ?_⟩
    rw [def10 hyX]
    exact hsub _ (th3 hX.1.1 ha hyX haV1 hy)
  · rintro ⟨Q, _, _, hQsub, hxQ⟩
    exact hQsub x hxQ

/-- Cluster registration: `transl(a, X)` is a homeomorphism. -/
theorem transl_isHomeomorphism {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {a : TarskiSet.{u}} (ha : a ∈ X.carrier) :
    TOPS_2.isHomeomorphism X.toTopStruct X.toTopStruct (transl a X) := by
  refine ⟨transl_isFunctionOf ha, transl_dom a X, th34 hX ha, lm8 hX ha, lm9 hX ha, ?_⟩
  rw [th35 hX ha]
  exact lm9 hX (neg_mem hX.1.1 ha)

/-- `RLTOPSP1:Lm10` / Cluster registration: `x + E` is open when `E` is open. -/
theorem setAddVec_isOpen {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {E x : TarskiSet.{u}} (hE : E ⊆ X.carrier) (hEop : PRE_TOPC.isOpen X.toTopStruct E)
    (hx : x ∈ X.carrier) :
    PRE_TOPC.isOpen X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x E) := by
  rw [← th33 hX.1.1 hx]
  have hhomeo := transl_isHomeomorphism hX hx
  have hinv_eq : RELAT_1.image (transl x X) E =
      RELAT_1.invimage (FUNCT_1.inv (transl x X)) E := by
    have hfun := transl_isFunction x X
    have hinj := lm8 hX hx
    rw [TOPS_2.th55 (TOPS_2.th56 hhomeo).1 (FUNCT_1.th40 hfun hinj), FUNCT_1.th43 hfun hinj]
  rw [hinv_eq]
  exact (TOPS_2.th43 (TOPS_2.th56 hhomeo).1 (fun h => h)).mp hhomeo.2.2.2.2.2 E hE hEop

/-- `RLTOPSP1:Lm11` / Cluster registration: `K + E` is open when `E` is open. -/
theorem setAdd_isOpen {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {E K : TarskiSet.{u}} (hE : E ⊆ X.carrier) (hEop : PRE_TOPC.isOpen X.toTopStruct E)
    (hK : K ⊆ X.carrier) :
    PRE_TOPC.isOpen X.toTopStruct (RUSUB_4.setAdd X.toAddLoopStr K E) := by
  let F := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun S => ∃ x, x ∈ K ∧ S = RUSUB_4.setAddVec X.toAddLoopStr x E)
  have hFfam : F ⊆ ZFMISC_1.bool X.carrier := fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
  have hFtop : F ⊆ X.topology := by
    intro S hS
    obtain ⟨x, hxK, rfl⟩ := ((AXIOMS.sep_iff _ _ S).mp hS).2
    exact setAddVec_isOpen hX hE hEop (hK x hxK)
  have heq : RUSUB_4.setAdd X.toAddLoopStr K E = TARSKI.union F := by
    apply TARSKI.th1; intro z
    rw [RUSUB_4.setAdd_mem hX.1.1, TARSKI.def4]
    constructor
    · rintro ⟨x, y, hxX, hyX, hx, hy, rfl⟩
      refine ⟨RUSUB_4.setAddVec X.toAddLoopStr x E,
        (RUSUB_4.setAddVec_mem hX.1.1 hxX).mpr ⟨y, hyX, hy, rfl⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (setAddVec_sub hX.1.1 hxX), x, hx, rfl⟩⟩
    · rintro ⟨S, hzS, hSF⟩
      obtain ⟨x, hxK, rfl⟩ := ((AXIOMS.sep_iff _ _ S).mp hSF).2
      have hxX : x ∈ X.carrier := hK x hxK
      obtain ⟨y, hyX, hyE, rfl⟩ := (RUSUB_4.setAddVec_mem hX.1.1 hxX).mp hzS
      exact ⟨x, y, hxX, hyX, hxK, hyE, rfl⟩
  rw [heq]; exact hX.2.1.2.1 F hFfam hFtop

/-- `RLTOPSP1:Lm12` / Cluster registration: `x + D` is closed when `D` is closed. -/
theorem setAddVec_isClosed {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {D x : TarskiSet.{u}} (hD : D ⊆ X.carrier) (hDcl : PRE_TOPC.isClosed X.toTopStruct D)
    (hx : x ∈ X.carrier) :
    PRE_TOPC.isClosed X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x D) := by
  rw [← th33 hX.1.1 hx]
  have hhomeo := transl_isHomeomorphism hX hx
  exact (((TOPS_2.th58 hhomeo.1).mp hhomeo).2.2.2 D hD).mp hDcl

/-- `RLTOPSP1:36` (`Th36`): `V1 + V2 ⊆ V → Int V1 + Int V2 ⊆ Int V`. -/
theorem th36 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {V1 V2 V : TarskiSet.{u}} (hV1 : V1 ⊆ X.carrier) (hV2 : V2 ⊆ X.carrier) (hV : V ⊆ X.carrier)
    (hsub : RUSUB_4.setAdd X.toAddLoopStr V1 V2 ⊆ V) :
    RUSUB_4.setAdd X.toAddLoopStr (TOPS_1.Int X.toTopStruct V1) (TOPS_1.Int X.toTopStruct V2) ⊆
      TOPS_1.Int X.toTopStruct V := by
  have hI1 : TOPS_1.Int X.toTopStruct V1 ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV1) hV1
  have hI2 : TOPS_1.Int X.toTopStruct V2 ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV2) hV2
  have hIadd_sub : RUSUB_4.setAdd X.toAddLoopStr (TOPS_1.Int X.toTopStruct V1) (TOPS_1.Int X.toTopStruct V2) ⊆ V :=
    XBOOLE_1.th1 (th11 hX.1.1 (TOPS_1.th16 hV1) (TOPS_1.th16 hV2)) hsub
  exact TOPS_1.th24 hX.2.1 (XBOOLE_1.th1 hIadd_sub hV)
    (setAdd_isOpen hX hI2 (TOPS_1.Int_isOpen hX.2.1 V2) hI1) hIadd_sub

/-- `RLTOPSP1:37` (`Th37`): `x + Int V = Int (x + V)`. -/
theorem th37 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {x V : TarskiSet.{u}} (hx : x ∈ X.carrier) (hV : V ⊆ X.carrier) :
    RUSUB_4.setAddVec X.toAddLoopStr x (TOPS_1.Int X.toTopStruct V) =
      TOPS_1.Int X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x V) := by
  have hxV_sub : RUSUB_4.setAddVec X.toAddLoopStr x V ⊆ X.carrier := setAddVec_sub hX.1.1 hx
  have hI_sub : TOPS_1.Int X.toTopStruct V ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV) hV
  apply XBOOLE_0.def10.mpr; constructor
  · exact TOPS_1.th24 hX.2.1 (setAddVec_sub hX.1.1 hx)
      (setAddVec_isOpen hX hI_sub (TOPS_1.Int_isOpen hX.2.1 V) hx)
      (th8 hX.1.1 hx (TOPS_1.th16 hV))
  · have hneg : ALGSTR_0.neg X.toAddLoopStr x ∈ X.carrier := neg_mem hX.1.1 hx
    have hIxV_sub : TOPS_1.Int X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x V) ⊆ X.carrier :=
      XBOOLE_1.th1 (TOPS_1.th16 (GX := X.toTopStruct) hxV_sub) hxV_sub
    have h1 : RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x)
        (TOPS_1.Int X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x V)) ⊆
        TOPS_1.Int X.toTopStruct V := by
      have hsub1 : RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x)
          (TOPS_1.Int X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x V)) ⊆ V := by
        have hstep := th8 hX.1.1 hneg (TOPS_1.th16 (GX := X.toTopStruct) hxV_sub)
        rw [← th6 hX.1.1 hX.1.2.2.1 hneg hx, rls_neg_add hX.1 hx,
            th5 hX.1.1 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 hV] at hstep
        exact hstep
      exact TOPS_1.th24 hX.2.1 (setAddVec_sub hX.1.1 hneg)
        (setAddVec_isOpen hX hIxV_sub (TOPS_1.Int_isOpen hX.2.1 _) hneg) hsub1
    have h2 := th8 hX.1.1 hx h1
    rw [← th6 hX.1.1 hX.1.2.2.1 hx hneg, rls_add_neg hX.1 hx,
        th5 hX.1.1 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 hIxV_sub] at h2
    exact h2

/-- `RLTOPSP1:38` (`Th38`): `x + Cl V = Cl (x + V)`. -/
theorem th38 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {x V : TarskiSet.{u}} (hx : x ∈ X.carrier) (hV : V ⊆ X.carrier) :
    RUSUB_4.setAddVec X.toAddLoopStr x (PRE_TOPC.Cl X.toTopStruct V) =
      PRE_TOPC.Cl X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x V) := by
  have hxV_sub : RUSUB_4.setAddVec X.toAddLoopStr x V ⊆ X.carrier := setAddVec_sub hX.1.1 hx
  have hClV_sub : PRE_TOPC.Cl X.toTopStruct V ⊆ X.carrier := cl_sub X.toTopStruct V
  have hClxV_sub : PRE_TOPC.Cl X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x V) ⊆ X.carrier :=
    cl_sub X.toTopStruct _
  apply XBOOLE_0.def10.mpr; constructor
  · have hneg : ALGSTR_0.neg X.toAddLoopStr x ∈ X.carrier := neg_mem hX.1.1 hx
    have hsub1 : V ⊆ RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x)
        (PRE_TOPC.Cl X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x V)) := by
      have hstep := th8 hX.1.1 hneg (sub_cl (T := X.toTopStruct) hxV_sub)
      rw [← th6 hX.1.1 hX.1.2.2.1 hneg hx, rls_neg_add hX.1 hx,
          th5 hX.1.1 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 hV] at hstep
      exact hstep
    have hcl1 := TOPS_1.th5 (setAddVec_sub hX.1.1 hneg)
      (setAddVec_isClosed hX hClxV_sub (cl_isClosed hX.2.1 _) hneg) hsub1
    have hstep2 := th8 hX.1.1 hx hcl1
    rw [← th6 hX.1.1 hX.1.2.2.1 hx hneg, rls_add_neg hX.1 hx,
        th5 hX.1.1 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 hClxV_sub] at hstep2
    exact hstep2
  · exact TOPS_1.th5 (setAddVec_sub hX.1.1 hx)
      (setAddVec_isClosed hX hClV_sub (cl_isClosed hX.2.1 V) hx)
      (th8 hX.1.1 hx (sub_cl (T := X.toTopStruct) hV))

/-- `RLTOPSP1:39` (`Th39`): if `V` is a neighborhood of `x`, then `v + V` is a neighborhood of `v + x`. -/
theorem th39 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {x v V : TarskiSet.{u}} (hx : x ∈ X.carrier) (hv : v ∈ X.carrier)
    (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct x V) :
    CONNSP_2.isNeighborhoodOfPoint X.toTopStruct (ALGSTR_0.add X.toAddMagma v x)
      (RUSUB_4.setAddVec X.toAddLoopStr v V) := by
  refine ⟨setAddVec_sub hX.1.1 hv, ?_⟩
  rw [← th37 hX hv hV.1]
  exact lm1 hX.1.1 hv hx hV.2

/-- `RLTOPSP1:40` (`Th40`): if `V` is a neighborhood of `x`, then `-x + V` is a neighborhood of `0.X`. -/
theorem th40 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {x V : TarskiSet.{u}} (hx : x ∈ X.carrier)
    (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct x V) :
    CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF
      (RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x) V) := by
  have h := th39 hX hx (neg_mem hX.1.1 hx) hV
  rwa [rls_neg_add hX.1 hx] at h

/-- `RLTOPSP1` mode `local_base of X`: neighborhood basis of `0.X`. -/
def isLocalBase (X : RLTopStruct.{u}) (P : TarskiSet.{u}) : Prop :=
  YELLOW13.isLocalBasis X.toTopStruct X.ZeroF P

/-- `RLTOPSP1:def 11` (`Def11`): `X is locally-convex`. -/
def isLocallyConvex (X : RLTopStruct.{u}) : Prop :=
  ∃ P, isLocalBase X P ∧ isConvexMembered X.toRLSStruct P

/-- `RLTOPSP1:def 12` (`Def12`): `E is bounded`. -/
def isBounded (X : RLTopStruct.{u}) (E : TarskiSet.{u}) : Prop :=
  ∀ V, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V →
    ∃ s, XREAL_0.isReal s ∧ (∅ : TarskiSet.{u}) <ᵉ s ∧
      ∀ t, XREAL_0.isReal t → s <ᵉ t → E ⊆ CONVEX1.setSmul X.toRLSStruct t V

/-- Cluster registration: empty subset is bounded. -/
theorem empty_isBounded (X : RLTopStruct.{u}) : isBounded X (∅ : TarskiSet.{u}) := by
  intro V _
  exact ⟨FUNCT_3.one, one_isReal, zero_lt_one, fun _ _ _ => XBOOLE_1.th2⟩

/-- Cluster registration: bounded subset exists. -/
theorem bounded_exists (X : RLTopStruct.{u}) : ∃ E, E ⊆ X.carrier ∧ isBounded X E :=
  ⟨∅, XBOOLE_1.th2, empty_isBounded X⟩

/-- `RLTOPSP1:41` (`Th41`): union of two bounded sets is bounded. -/
theorem th41 {X : RLTopStruct.{u}} {V1 V2 : TarskiSet.{u}}
    (h1 : isBounded X V1) (h2 : isBounded X V2) :
    isBounded X (V1 ∪ V2) := by
  intro V hV
  obtain ⟨s1, hs1, hs1p, hsub1⟩ := h1 V hV
  obtain ⟨s2, hs2, hs2p, hsub2⟩ := h2 V hV
  by_cases hle : s1 ≤ᵉ s2
  · refine ⟨s2, hs2, hs2p, fun t ht hgt z hz => ?_⟩
    rcases (XBOOLE_0.def3 V1 V2 z).mp hz with hz1 | hz2
    · exact hsub1 t ht (le_lt_trans_real hs1 hs2 ht hle hgt) z hz1
    · exact hsub2 t ht hgt z hz2
  · have hlt : s2 <ᵉ s1 :=
      ⟨(XXREAL_0.le_connected (real_isExtReal hs1) (real_isExtReal hs2)).resolve_left hle,
       fun heq => hle (heq ▸ XXREAL_0.le_refl (real_isExtReal hs2))⟩
    refine ⟨s1, hs1, hs1p, fun t ht hgt z hz => ?_⟩
    rcases (XBOOLE_0.def3 V1 V2 z).mp hz with hz1 | hz2
    · exact hsub1 t ht hgt z hz1
    · exact hsub2 t ht (lt_trans_real hs2 hs1 ht hlt hgt) z hz2

/-- `RLTOPSP1:42` (`Th42`): subset of a bounded set is bounded. -/
theorem th42 {X : RLTopStruct.{u}} {P Q : TarskiSet.{u}}
    (hP : isBounded X P) (hQP : Q ⊆ P) : isBounded X Q := by
  intro V hV
  obtain ⟨s, hs, hsp, hsub⟩ := hP V hV
  exact ⟨s, hs, hsp, fun t ht hgt => XBOOLE_1.th1 hQP (hsub t ht hgt)⟩

/-- `RLTOPSP1:43` (`Th43`): union of a finite family of bounded subsets is bounded. -/
theorem th43 {X : RLTopStruct.{u}} {F : TarskiSet.{u}}
    (hFfin : FINSET_1.isFinite F) (hFb : ∀ P, P ∈ F → isBounded X P) :
    isBounded X (TARSKI.union F) := by
  let Q : TarskiSet.{u} → Prop := fun G => isBounded X (TARSKI.union G)
  have h0 : Q (∅ : TarskiSet.{u}) := by
    have hu : TARSKI.union (∅ : TarskiSet.{u}) = ∅ := by
      apply TARSKI.th1; intro z; rw [TARSKI.def4]
      exact ⟨fun ⟨_, _, h⟩ => False.elim ((XBOOLE_0.empty_iff _).mp h), fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    rw [show Q ∅ = isBounded X (TARSKI.union ∅) from rfl, hu]
    exact empty_isBounded X
  have hs : ∀ x B, x ∈ F → B ⊆ F → Q B → Q (B ∪ TARSKI.singleton x) := by
    intro x B hxF _ hQB
    have hu : TARSKI.union (B ∪ TARSKI.singleton x) = TARSKI.union B ∪ x := by
      apply TARSKI.th1; intro z
      rw [TARSKI.def4, XBOOLE_0.def3, TARSKI.def4]
      constructor
      · rintro ⟨Y, hzY, hY⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hY with hYB | hYx
        · exact Or.inl ⟨Y, hzY, hYB⟩
        · rw [(TARSKI.def1 _ _).mp hYx] at hzY; exact Or.inr hzY
      · rintro (⟨Y, hzY, hYB⟩ | hzx)
        · exact ⟨Y, hzY, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hYB)⟩
        · exact ⟨x, hzx, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))⟩
    rw [show Q (B ∪ TARSKI.singleton x) = isBounded X (TARSKI.union (B ∪ TARSKI.singleton x)) from rfl, hu]
    exact th41 hQB (hFb x hxF)
  exact FINSET_1.sch_Finite Q hFfin h0 hs

/-- `RLTOPSP1:44` (`Th44`): the family of all neighborhoods of `0.X` is a `local_base of X`. -/
theorem th44 {X : RLTopStruct.{u}} :
    isLocalBase X (AXIOMS.sep (ZFMISC_1.bool X.carrier)
      (fun U => CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF U)) := by
  refine ⟨fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1, fun A hA h0Int => ?_⟩
  exact ⟨A, hA, (AXIOMS.sep_iff _ _ A).mpr ⟨(ZFMISC_1.def1 _ _).mpr hA, hA, h0Int⟩, h0Int, fun _ h => h⟩

/-- `RLTOPSP1:45` (`Th45`): translates of a `local_base` form a `basis of X`. -/
theorem th45 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X) {O : TarskiSet.{u}}
    (hO : isLocalBase X O) :
    YELLOW13.isSpaceBasis X.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool X.carrier)
        (fun S => ∃ a U, a ∈ X.carrier ∧ U ∈ O ∧ S = RUSUB_4.setAddVec X.toAddLoopStr a U)) := by
  let P := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun S => ∃ a U, a ∈ X.carrier ∧ U ∈ O ∧ S = RUSUB_4.setAddVec X.toAddLoopStr a U)
  refine ⟨fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1, fun a ha => ?_⟩
  refine ⟨fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1, fun A hA haInt => ?_⟩
  have h0_nhd : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF
      (RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr a) A) :=
    th40 hX ha ⟨hA, haInt⟩
  obtain ⟨U, hUsub, hUO, h0IntU, hUsubA⟩ := hO.2 _ h0_nhd.1 h0_nhd.2
  have haU_sub : RUSUB_4.setAddVec X.toAddLoopStr a U ⊆ X.carrier := setAddVec_sub hX.1.1 ha
  have haU_P : RUSUB_4.setAddVec X.toAddLoopStr a U ∈ P :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr haU_sub, a, U, ha, hUO, rfl⟩
  have haIntU : a ∈ TOPS_1.Int X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr a U) := by
    have hnhd := (th39 hX (zero_mem hX.1.1) ha ⟨hUsub, h0IntU⟩).2
    rwa [rls_add_zero hX.1 ha] at hnhd
  have haU_A : RUSUB_4.setAddVec X.toAddLoopStr a U ⊆ A := by
    have hstep := th8 hX.1.1 ha hUsubA
    rw [← th6 hX.1.1 hX.1.2.2.1 ha (neg_mem hX.1.1 ha), rls_add_neg hX.1 ha,
        th5 hX.1.1 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 hA] at hstep
    exact hstep
  exact ⟨RUSUB_4.setAddVec X.toAddLoopStr a U, haU_sub, haU_P, haIntU, haU_A⟩


/-! ## Section 3: Scalar Multiplication Homeomorphisms and Separation (Def 13, Th 46–60) -/

/-- `RLTOPSP1:def 13` (`Def13`): scalar multiplication map `mlt(r, X)`. -/
noncomputable def mlt (r : TarskiSet.{u}) (X : RLTopStruct.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda X.carrier (fun x => smul X.toRLSStruct r x))

theorem mlt_isFunction (r : TarskiSet.{u}) (X : RLTopStruct.{u}) :
    FUNCT_1.isFunction (mlt r X) :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda X.carrier (fun x => smul X.toRLSStruct r x))).1

theorem mlt_dom (r : TarskiSet.{u}) (X : RLTopStruct.{u}) :
    RELAT_1.dom (mlt r X) = X.carrier :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda X.carrier (fun x => smul X.toRLSStruct r x))).2.1

/-- `RLTOPSP1:def 13` (`Def13`): `(mlt r X).x = r * x`. -/
theorem def13 {r : TarskiSet.{u}} {X : RLTopStruct.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ X.carrier) :
    FUNCT_1.apply (mlt r X) x = smul X.toRLSStruct r x :=
  (Classical.choose_spec (FUNCT_1.sch_Lambda X.carrier (fun x => smul X.toRLSStruct r x))).2.2 x hx

theorem mlt_isFunctionOf {r : TarskiSet.{u}} {X : RLTopStruct.{u}}
    (hne : X.carrier ≠ (∅ : TarskiSet.{u})) (hr : XREAL_0.isReal r) :
    FUNCT_2.isFunctionOf (mlt r X) X.carrier X.carrier := by
  have hfun := mlt_isFunction r X
  have hdom := mlt_dom r X
  refine FUNCT_2.functionOf_of hfun hdom (fun y hy => ?_)
  obtain ⟨x, hx, hxy⟩ := (FUNCT_1.def3 hfun.2).mp hy
  have hxX : x ∈ X.carrier := hdom ▸ hx
  rw [hxy, def13 hxX]
  exact smul_mem hne hr hxX

theorem mlt_unique {r : TarskiSet.{u}} {X : RLTopStruct.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier X.carrier)
    (hdom : RELAT_1.dom f = X.carrier)
    (hval : ∀ x, x ∈ X.carrier → FUNCT_1.apply f x = smul X.toRLSStruct r x) :
    f = mlt r X := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have hmfun := mlt_isFunction r X
  exact FUNCT_1.th2 hfun hmfun (hdom.trans (mlt_dom r X).symm)
    (fun x hx => by
      have hxX : x ∈ X.carrier := hdom ▸ hx
      rw [hval x hxX, def13 hxX])


private theorem inv_ne_zero {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    r⁻¹ᶜ ≠ (∅ : TarskiSet.{u}) :=
  XCMPLX_0.inv_nonzero (real_isComplex hr) hr0

private theorem inv_inv_real {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (_hr0 : r ≠ (∅ : TarskiSet.{u})) :
    (r⁻¹ᶜ)⁻¹ᶜ = r :=
  XCMPLX_0.inv_involutive (real_isComplex hr)

/-- `RLTOPSP1:46` (`Th46`): `mlt(r, X).:V = r * V`. -/
theorem th46 {X : RLTopStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {V r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    RELAT_1.image (mlt r X) V = CONVEX1.setSmul X.toRLSStruct r V := by
  have hfun := mlt_isFunction r X
  have hdom := mlt_dom r X
  apply TARSKI.th1; intro z
  rw [FUNCT_1.def6 hfun.2, CONVEX1.setSmul_mem hne hr]
  constructor
  · rintro ⟨x, hxdom, hxV, rfl⟩
    have hxX : x ∈ X.carrier := hdom ▸ hxdom
    exact ⟨x, hxX, hxV, def13 hxX⟩
  · rintro ⟨x, hxX, hxV, rfl⟩
    exact ⟨x, hdom.symm ▸ hxX, hxV, (def13 hxX).symm⟩

/-- `RLTOPSP1:47` (`Th47`): `r ≠ 0 → rng mlt(r, X) = X.carrier`. -/
theorem th47 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.rng (mlt r X) = X.carrier := by
  have hfun := mlt_isFunction r X
  have hdom := mlt_dom r X
  have hinv := XREAL_0.inv_isReal hr
  apply TARSKI.th1; intro y
  rw [FUNCT_1.def3 hfun.2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxX : x ∈ X.carrier := hdom ▸ hx
    rw [def13 hxX]; exact smul_mem hX.1.1 hr hxX
  · intro hy
    refine ⟨smul X.toRLSStruct (r⁻¹ᶜ) y, hdom.symm ▸ smul_mem hX.1.1 hinv hy, ?_⟩
    rw [def13 (smul_mem hX.1.1 hinv hy), ← rls_smul_assoc hX.1 hr hinv hy,
        mul_inv_one hr hr0, rls_one_smul hX.1 hy]

/-- `RLTOPSP1:Lm13`: `r ≠ 0 → mlt(r, X)` is one-to-one. -/
theorem lm13 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.isOneToOne (mlt r X) := by
  have hdom := mlt_dom r X
  have hinv := XREAL_0.inv_isReal hr
  intro x1 x2 hx1 hx2 heq
  have hx1X : x1 ∈ X.carrier := hdom ▸ hx1
  have hx2X : x2 ∈ X.carrier := hdom ▸ hx2
  rw [def13 hx1X, def13 hx2X] at heq
  calc x1 = smul X.toRLSStruct FUNCT_3.one x1 := (rls_one_smul hX.1 hx1X).symm
    _ = smul X.toRLSStruct (r⁻¹ᶜ *ᶜ r) x1 := by rw [inv_mul_one hr hr0]
    _ = smul X.toRLSStruct (r⁻¹ᶜ) (smul X.toRLSStruct r x1) := rls_smul_assoc hX.1 hinv hr hx1X
    _ = smul X.toRLSStruct (r⁻¹ᶜ) (smul X.toRLSStruct r x2) := by rw [heq]
    _ = smul X.toRLSStruct (r⁻¹ᶜ *ᶜ r) x2 := (rls_smul_assoc hX.1 hinv hr hx2X).symm
    _ = smul X.toRLSStruct FUNCT_3.one x2 := by rw [inv_mul_one hr hr0]
    _ = x2 := rls_one_smul hX.1 hx2X

/-- `RLTOPSP1:48` (`Th48`): `r ≠ 0 → (mlt(r, X))⁻¹ = mlt(r⁻¹, X)`. -/
theorem th48 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    FUNCT_1.inv (mlt r X) = mlt (r⁻¹ᶜ) X := by
  have hfun := mlt_isFunction r X
  have hinj := lm13 hX hr hr0
  have hinv_fun := FUNCT_1.inv_isFunction hfun hinj
  have h33 := FUNCT_1.th33 hinj
  have hinv_dom : RELAT_1.dom (FUNCT_1.inv (mlt r X)) = X.carrier :=
    h33.1.symm.trans (th47 hX hr hr0)
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv (mlt r X)) X.carrier X.carrier :=
    FUNCT_2.functionOf_of hinv_fun hinv_dom (by rw [← h33.2, mlt_dom])
  have hinv := XREAL_0.inv_isReal hr
  apply mlt_unique hinv_fn hinv_dom
  intro y hy
  have hzX : smul X.toRLSStruct (r⁻¹ᶜ) y ∈ X.carrier := smul_mem hX.1.1 hinv hy
  have hzdom : smul X.toRLSStruct (r⁻¹ᶜ) y ∈ RELAT_1.dom (mlt r X) := (mlt_dom r X).symm ▸ hzX
  have hval : FUNCT_1.apply (mlt r X) (smul X.toRLSStruct (r⁻¹ᶜ) y) = y := by
    rw [def13 hzX, ← rls_smul_assoc hX.1 hr hinv hy, mul_inv_one hr hr0, rls_one_smul hX.1 hy]
  calc FUNCT_1.apply (FUNCT_1.inv (mlt r X)) y
      = FUNCT_1.apply (FUNCT_1.inv (mlt r X)) (FUNCT_1.apply (mlt r X) (smul X.toRLSStruct (r⁻¹ᶜ) y)) := by
          rw [hval]
    _ = smul X.toRLSStruct (r⁻¹ᶜ) y := (FUNCT_1.th34 hfun hinj hzdom).1

/-- `RLTOPSP1:Lm14`: `mlt(r, X)` is continuous. -/
theorem lm14 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    PRE_TOPC.isContinuous X.toTopStruct X.toTopStruct (mlt r X) := by
  have hfn := mlt_isFunctionOf hX.1.1 hr
  have hfun := mlt_isFunction r X
  have hdom := mlt_dom r X
  refine (TOPS_2.th43 (X := X.toTopStruct) (Y := X.toTopStruct) hfn (fun h => h)).mpr ?_
  intro V hVX hVop
  have hinv_sub : RELAT_1.invimage (mlt r X) V ⊆ X.carrier := by
    intro x hx; exact hdom ▸ ((FUNCT_1.def7 hfun.2).mp hx).1
  apply (TOPS_1.th25 hX.2.1 hinv_sub).mpr
  intro x
  constructor
  · intro hx
    have hxX : x ∈ X.carrier := hinv_sub x hx
    have hrxV : smul X.toRLSStruct r x ∈ V := by
      have := ((FUNCT_1.def7 hfun.2).mp hx).2
      rwa [def13 hxX] at this
    obtain ⟨eps, W, _, heps0, hWs, hWo, hxW, hsub⟩ :=
      hX.2.2.2 r x V hr hxX hVX hVop hrxV
    have h0 : COMPLEX1.cabs (r -ᶜ r) <ᵉ eps := by
      rw [XCMPLX_1.th14 (real_isComplex hr), COMPLEX1.th44]
      exact heps0
    refine ⟨W, hWs, hWo, fun y hy => ?_, hxW⟩
    have hyX : y ∈ X.carrier := hWs y hy
    refine (FUNCT_1.def7 hfun.2).mpr ⟨hdom.symm ▸ hyX, ?_⟩
    rw [def13 hyX]
    exact hsub r hr h0 _ (th1 hX.1.1 hyX hr hy)
  · rintro ⟨Q, _, _, hQsub, hxQ⟩
    exact hQsub x hxQ

/-- Cluster registration: `r ≠ 0 → mlt(r, X)` is a homeomorphism. -/
theorem mlt_isHomeomorphism {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    TOPS_2.isHomeomorphism X.toTopStruct X.toTopStruct (mlt r X) := by
  refine ⟨mlt_isFunctionOf hX.1.1 hr, mlt_dom r X, th47 hX hr hr0, lm13 hX hr hr0, lm14 hX hr, ?_⟩
  rw [th48 hX hr hr0]
  exact lm14 hX (XREAL_0.inv_isReal hr)

/-- `RLTOPSP1:49` (`Th49`): `V` open, `r ≠ 0 → r * V` open. -/
theorem th49 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {V r : TarskiSet.{u}} (hV : V ⊆ X.carrier) (hVop : PRE_TOPC.isOpen X.toTopStruct V)
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isOpen X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r V) := by
  rw [← th46 hX.1.1 hr]
  have hhomeo := mlt_isHomeomorphism hX hr hr0
  have hfun := mlt_isFunction r X
  have hinj := lm13 hX hr hr0
  have hinv_eq : RELAT_1.image (mlt r X) V = RELAT_1.invimage (FUNCT_1.inv (mlt r X)) V := by
    rw [TOPS_2.th55 (TOPS_2.th56 hhomeo).1 (FUNCT_1.th40 hfun hinj), FUNCT_1.th43 hfun hinj]
  rw [hinv_eq]
  exact (TOPS_2.th43 (TOPS_2.th56 hhomeo).1 (fun h => h)).mp hhomeo.2.2.2.2.2 V hV hVop

/-- `RLTOPSP1:50` (`Th50`): `V` closed, `r ≠ 0 → r * V` closed. -/
theorem th50 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {V r : TarskiSet.{u}} (hV : V ⊆ X.carrier) (hVcl : PRE_TOPC.isClosed X.toTopStruct V)
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isClosed X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r V) := by
  rw [← th46 hX.1.1 hr]
  have hhomeo := mlt_isHomeomorphism hX hr hr0
  exact (((TOPS_2.th58 hhomeo.1).mp hhomeo).2.2.2 V hV).mp hVcl

private theorem setSmul_inv_cancel {X : RLSStruct.{u}} (hX : isRealLinearSpace X)
    {r A : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u}))
    (hA : A ⊆ X.carrier) :
    CONVEX1.setSmul X (r⁻¹ᶜ) (CONVEX1.setSmul X r A) = A := by
  have hinv := XREAL_0.inv_isReal hr
  apply TARSKI.th1; intro z
  rw [CONVEX1.setSmul_mem hX.1 hinv]
  constructor
  · rintro ⟨w, _, hw, rfl⟩
    obtain ⟨x, hxX, hxA, rfl⟩ := (CONVEX1.setSmul_mem hX.1 hr).mp hw
    rw [← rls_smul_assoc hX hinv hr hxX, inv_mul_one hr hr0, rls_one_smul hX hxX]
    exact hxA
  · intro hzA
    have hzX := hA z hzA
    refine ⟨smul X r z, smul_mem hX.1 hr hzX, th1 hX.1 hzX hr hzA, ?_⟩
    rw [← rls_smul_assoc hX hinv hr hzX, inv_mul_one hr hr0, rls_one_smul hX hzX]

private theorem setSmul_cancel_inv {X : RLSStruct.{u}} (hX : isRealLinearSpace X)
    {r A : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u}))
    (hA : A ⊆ X.carrier) :
    CONVEX1.setSmul X r (CONVEX1.setSmul X (r⁻¹ᶜ) A) = A := by
  have hinv := XREAL_0.inv_isReal hr
  have hinv0 : r⁻¹ᶜ ≠ (∅ : TarskiSet.{u}) := inv_ne_zero hr hr0
  have h := setSmul_inv_cancel hX hinv hinv0 hA
  rwa [inv_inv_real hr hr0] at h

private theorem setSmul_mono {X : RLSStruct.{u}} (hne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {r A B : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hAB : A ⊆ B) :
    CONVEX1.setSmul X r A ⊆ CONVEX1.setSmul X r B := by
  intro z hz
  obtain ⟨x, hxX, hxA, rfl⟩ := (CONVEX1.setSmul_mem hne hr).mp hz
  exact th1 hne hxX hr (hAB x hxA)

/-- `RLTOPSP1:51` (`Th51`): `r ≠ 0 → r * Int V = Int (r * V)`. -/
theorem th51 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {V r : TarskiSet.{u}} (hV : V ⊆ X.carrier)
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    CONVEX1.setSmul X.toRLSStruct r (TOPS_1.Int X.toTopStruct V) =
      TOPS_1.Int X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r V) := by
  have hrV_sub : CONVEX1.setSmul X.toRLSStruct r V ⊆ X.carrier := CONVEX1.setSmul_sub _ _ _
  have hIV_sub : TOPS_1.Int X.toTopStruct V ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV) hV
  have hinv := XREAL_0.inv_isReal hr
  have hinv0 : r⁻¹ᶜ ≠ (∅ : TarskiSet.{u}) := inv_ne_zero hr hr0
  apply XBOOLE_0.def10.mpr; constructor
  · exact TOPS_1.th24 hX.2.1 (CONVEX1.setSmul_sub _ _ _)
      (th49 hX hIV_sub (TOPS_1.Int_isOpen hX.2.1 V) hr hr0)
      (setSmul_mono hX.1.1 hr (TOPS_1.th16 hV))
  · have hIrV_sub : TOPS_1.Int X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r V) ⊆ X.carrier :=
      XBOOLE_1.th1 (TOPS_1.th16 (GX := X.toTopStruct) hrV_sub) hrV_sub
    have h1 : CONVEX1.setSmul X.toRLSStruct (r⁻¹ᶜ)
        (TOPS_1.Int X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r V)) ⊆
        TOPS_1.Int X.toTopStruct V := by
      have hsub1 : CONVEX1.setSmul X.toRLSStruct (r⁻¹ᶜ)
          (TOPS_1.Int X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r V)) ⊆ V := by
        have hstep := setSmul_mono hX.1.1 hinv (TOPS_1.th16 (GX := X.toTopStruct) hrV_sub)
        rwa [setSmul_inv_cancel hX.1 hr hr0 hV] at hstep
      exact TOPS_1.th24 hX.2.1 (CONVEX1.setSmul_sub _ _ _)
        (th49 hX hIrV_sub (TOPS_1.Int_isOpen hX.2.1 _) hinv hinv0) hsub1
    have h2 := setSmul_mono hX.1.1 hr h1
    rwa [setSmul_cancel_inv hX.1 hr hr0 hIrV_sub] at h2

/-- `RLTOPSP1:52` (`Th52`): `r ≠ 0 → r * Cl A = Cl (r * A)`. -/
theorem th52 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {A r : TarskiSet.{u}} (hA : A ⊆ X.carrier)
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    CONVEX1.setSmul X.toRLSStruct r (PRE_TOPC.Cl X.toTopStruct A) =
      PRE_TOPC.Cl X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r A) := by
  have hrA_sub : CONVEX1.setSmul X.toRLSStruct r A ⊆ X.carrier := CONVEX1.setSmul_sub _ _ _
  have hClA_sub : PRE_TOPC.Cl X.toTopStruct A ⊆ X.carrier := cl_sub X.toTopStruct A
  have hClrA_sub : PRE_TOPC.Cl X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r A) ⊆ X.carrier :=
    cl_sub X.toTopStruct _
  have hinv := XREAL_0.inv_isReal hr
  have hinv0 : r⁻¹ᶜ ≠ (∅ : TarskiSet.{u}) := inv_ne_zero hr hr0
  apply XBOOLE_0.def10.mpr; constructor
  · have hsub1 : A ⊆ CONVEX1.setSmul X.toRLSStruct (r⁻¹ᶜ)
        (PRE_TOPC.Cl X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r A)) := by
      have hstep := setSmul_mono hX.1.1 hinv (sub_cl (T := X.toTopStruct) hrA_sub)
      rwa [setSmul_inv_cancel hX.1 hr hr0 hA] at hstep
    have hcl1 := TOPS_1.th5 (CONVEX1.setSmul_sub _ _ _)
      (th50 hX hClrA_sub (cl_isClosed hX.2.1 _) hinv hinv0) hsub1
    have h2 := setSmul_mono hX.1.1 hr hcl1
    rwa [setSmul_cancel_inv hX.1 hr hr0 hClrA_sub] at h2
  · exact TOPS_1.th5 (CONVEX1.setSmul_sub _ _ _)
      (th50 hX hClA_sub (cl_isClosed hX.2.1 A) hr hr0)
      (setSmul_mono hX.1.1 hr (sub_cl (T := X.toTopStruct) hA))

/-- `RLTOPSP1:53` (`Th53`): if `X` is `T_1`, then `0 * Cl A = Cl (0 * A)`. -/
theorem th53 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    (hT1 : PRE_TOPC.isT1 X.toTopStruct) {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    CONVEX1.setSmul X.toRLSStruct (∅ : TarskiSet.{u}) (PRE_TOPC.Cl X.toTopStruct A) =
      PRE_TOPC.Cl X.toTopStruct (CONVEX1.setSmul X.toRLSStruct (∅ : TarskiSet.{u}) A) := by
  by_cases hAne : A = (∅ : TarskiSet.{u})
  · subst hAne
    have hcl0 : PRE_TOPC.Cl X.toTopStruct (∅ : TarskiSet.{u}) = ∅ :=
      (PRE_TOPC.th22 XBOOLE_1.th2).1 (PRE_TOPC.emptySubset_isClosed hX.2.1)
    have hsm0 : CONVEX1.setSmul X.toRLSStruct (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) = ∅ := by
      apply TARSKI.th1; intro z; rw [CONVEX1.setSmul_mem hX.1.1 zero_isReal]
      exact ⟨fun ⟨_, _, h, _⟩ => False.elim ((XBOOLE_0.empty_iff _).mp h),
             fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    rw [hcl0, hsm0, hcl0]
  · obtain ⟨a, haA⟩ := XBOOLE_0.th7 hAne
    have hClne : PRE_TOPC.Cl X.toTopStruct A ≠ (∅ : TarskiSet.{u}) :=
      fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ sub_cl (T := X.toTopStruct) hA a haA)
    have h0A : CONVEX1.setSmul X.toRLSStruct (∅ : TarskiSet.{u}) A = TARSKI.singleton X.ZeroF := by
      apply TARSKI.th1; intro z
      rw [CONVEX1.setSmul_mem hX.1.1 zero_isReal, TARSKI.def1]
      constructor
      · rintro ⟨x, hxX, _, rfl⟩; exact rls_zero_smul hX.1 hxX
      · rintro rfl; exact ⟨a, hA a haA, haA, (rls_zero_smul hX.1 (hA a haA)).symm⟩
    have h0Cl : CONVEX1.setSmul X.toRLSStruct (∅ : TarskiSet.{u}) (PRE_TOPC.Cl X.toTopStruct A) =
        TARSKI.singleton X.ZeroF := by
      obtain ⟨b, hbCl⟩ := XBOOLE_0.th7 hClne
      have hbX := cl_sub X.toTopStruct A b hbCl
      apply TARSKI.th1; intro z
      rw [CONVEX1.setSmul_mem hX.1.1 zero_isReal, TARSKI.def1]
      constructor
      · rintro ⟨x, hxX, _, rfl⟩; exact rls_zero_smul hX.1 hxX
      · rintro rfl; exact ⟨b, hbX, hbCl, (rls_zero_smul hX.1 hbX).symm⟩
    have hsing_cl : PRE_TOPC.Cl X.toTopStruct (TARSKI.singleton X.ZeroF) = TARSKI.singleton X.ZeroF :=
      YELLOW_8.th26 hX.2.1 hX.1.1 hT1 (zero_mem hX.1.1)
    rw [h0Cl, h0A, hsing_cl]

/-- `RLTOPSP1:54` (`Th54`): if `V` is a neighborhood of `x` and `r ≠ 0`, then `r * V` is a neighborhood of `r * x`. -/
theorem th54 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {x V r : TarskiSet.{u}} (hx : x ∈ X.carrier)
    (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct x V)
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    CONNSP_2.isNeighborhoodOfPoint X.toTopStruct (smul X.toRLSStruct r x)
      (CONVEX1.setSmul X.toRLSStruct r V) := by
  refine ⟨CONVEX1.setSmul_sub _ _ _, ?_⟩
  rw [← th51 hX hV.1 hr hr0]
  exact th1 hX.1.1 hx hr hV.2

/-- `RLTOPSP1:55` (`Th55`): if `V` is a neighborhood of `0.X` and `r ≠ 0`, then `r * V` is a neighborhood of `0.X`. -/
theorem th55 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {V r : TarskiSet.{u}} (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V)
    (hr : XREAL_0.isReal r) (hr0 : r ≠ (∅ : TarskiSet.{u})) :
    CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF (CONVEX1.setSmul X.toRLSStruct r V) := by
  have h := th54 hX (zero_mem hX.1.1) hV hr hr0
  rwa [rls_smul_zero hX.1 hr] at h

/-- `RLTOPSP1:Lm15` / Cluster registration: `r * V` is bounded when `V` is bounded. -/
theorem setSmul_isBounded {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {V r : TarskiSet.{u}} (hVsub : V ⊆ X.carrier) (hVb : isBounded X V)
    (hr : XREAL_0.isReal r) :
    isBounded X (CONVEX1.setSmul X.toRLSStruct r V) := by
  by_cases hr0 : r = (∅ : TarskiSet.{u})
  · subst hr0
    by_cases hVe : V = (∅ : TarskiSet.{u})
    · subst hVe
      have h0 : CONVEX1.setSmul X.toRLSStruct (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) = ∅ := by
        apply TARSKI.th1; intro z; rw [CONVEX1.setSmul_mem hX.1.1 zero_isReal]
        exact ⟨fun ⟨_, _, h, _⟩ => False.elim ((XBOOLE_0.empty_iff _).mp h),
               fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
      rw [h0]; exact empty_isBounded X
    · intro U hU
      refine ⟨FUNCT_3.one, one_isReal, zero_lt_one, fun t ht hgt z hz => ?_⟩
      have ht0 : t ≠ (∅ : TarskiSet.{u}) := fun h =>
        (lt_trans_real zero_isReal one_isReal ht zero_lt_one hgt).2 h.symm
      have htU : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF
          (CONVEX1.setSmul X.toRLSStruct t U) := th55 hX hU ht ht0
      obtain ⟨v, hvX, _, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 zero_isReal).mp hz
      rw [rls_zero_smul hX.1 hvX]
      exact CONNSP_2.th4 htU
  · intro U hU
    have hinv := XREAL_0.inv_isReal hr
    have hinv0 : r⁻¹ᶜ ≠ (∅ : TarskiSet.{u}) := inv_ne_zero hr hr0
    have hU' := th55 hX hU hinv hinv0
    obtain ⟨s, hs, hsp, hsub⟩ := hVb _ hU'
    refine ⟨s, hs, hsp, fun t ht hgt z hz => ?_⟩
    obtain ⟨v, hvX, hvV, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 hr).mp hz
    have hvt := hsub t ht hgt v hvV
    obtain ⟨w, hwX, hw, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 ht).mp hvt
    obtain ⟨u, huX, huU, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 hinv).mp hw
    have heq : smul X.toRLSStruct r (smul X.toRLSStruct t (smul X.toRLSStruct (r⁻¹ᶜ) u)) =
        smul X.toRLSStruct t u := by
      rw [← rls_smul_assoc hX.1 ht hinv huX, ← rls_smul_assoc hX.1 hr (XREAL_0.mul_isReal ht hinv) huX]
      have hc : r *ᶜ (t *ᶜ r⁻¹ᶜ) = FUNCT_3.one *ᶜ t := by
        rw [XCMPLX_0.mul_comm (real_isComplex ht) (real_isComplex hinv),
            XCMPLX_1.th4 (real_isComplex hr) (real_isComplex hinv) (real_isComplex ht),
            mul_inv_one hr hr0]
      rw [hc, rls_smul_assoc hX.1 one_isReal ht huX, rls_one_smul hX.1 (smul_mem hX.1.1 ht huX)]
    rw [heq]; exact th1 hX.1.1 huX ht huU

/-- `RLTOPSP1:56` (`Th56`): for any neighborhood `W` of `0.X`, there exists an open symmetric neighborhood `U` of `0.X` with `U + U ⊆ W`. -/
theorem th56 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {W : TarskiSet.{u}} (hW : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W) :
    ∃ U, U ⊆ X.carrier ∧ PRE_TOPC.isOpen X.toTopStruct U ∧
      CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF U ∧
      isSymmetric X.toRLSStruct U ∧ RUSUB_4.setAdd X.toAddLoopStr U U ⊆ W := by
  have h00 : ALGSTR_0.add X.toAddMagma X.ZeroF X.ZeroF = X.ZeroF :=
    rls_add_zero hX.1 (zero_mem hX.1.1)
  have hW' : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct (ALGSTR_0.add X.toAddMagma X.ZeroF X.ZeroF) W := by
    rwa [h00]
  obtain ⟨V1, V2, hV1, hV2, hV12⟩ := th31 hX (zero_mem hX.1.1) (zero_mem hX.1.1) hW'
  let P1 := TOPS_1.Int X.toTopStruct V1
  let P2 := TOPS_1.Int X.toTopStruct V2
  have hP1s : P1 ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV1.1) hV1.1
  have hP2s : P2 ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV2.1) hV2.1
  have hP1o : PRE_TOPC.isOpen X.toTopStruct P1 := TOPS_1.Int_isOpen hX.2.1 V1
  have hP2o : PRE_TOPC.isOpen X.toTopStruct P2 := TOPS_1.Int_isOpen hX.2.1 V2
  let P := P1 ∩ P2
  have hPs : P ⊆ X.carrier := fun z hz => hP1s z ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hPo : PRE_TOPC.isOpen X.toTopStruct P := hX.2.1.2.2 P1 P2 hP1s hP2s hP1o hP2o
  have h0P : X.ZeroF ∈ P := (XBOOLE_0.def4 _ _ _).mpr ⟨hV1.2, hV2.2⟩
  have hneg1_ne : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) ≠ (∅ : TarskiSet.{u}) :=
    XCMPLX_0.neg_nonzero (real_isComplex one_isReal) zero_ne_one.symm
  let negP := setNeg X.toRLSStruct P
  have hnegPs : negP ⊆ X.carrier := CONVEX1.setSmul_sub _ _ _
  have hnegPo : PRE_TOPC.isOpen X.toTopStruct negP := th49 hX hPs hPo neg_one_isReal hneg1_ne
  have h0negP : X.ZeroF ∈ negP := by
    rw [setNeg_mem hX.1]
    exact ⟨X.ZeroF, zero_mem hX.1.1, h0P, (RLVECT_1.th12 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1).symm⟩
  let U := P ∩ negP
  have hUs : U ⊆ X.carrier := fun z hz => hPs z ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hUo : PRE_TOPC.isOpen X.toTopStruct U := hX.2.1.2.2 P negP hPs hnegPs hPo hnegPo
  have h0U : X.ZeroF ∈ U := (XBOOLE_0.def4 _ _ _).mpr ⟨h0P, h0negP⟩
  have hUsym : isSymmetric X.toRLSStruct U := by
    apply TARSKI.th1; intro z
    constructor
    · intro hzU
      obtain ⟨hzP, hznegP⟩ := (XBOOLE_0.def4 P negP z).mp hzU
      have hzX := hPs z hzP
      obtain ⟨y, hyX, hyP, hyz⟩ := (setNeg_mem hX.1).mp hznegP
      have hnegz : ALGSTR_0.neg X.toAddLoopStr z = y := by
        rw [hyz]; exact RLVECT_1.th17 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (isElem_of_mem hyX)
      exact (setNeg_mem hX.1).mpr
        ⟨y, hyX, (XBOOLE_0.def4 P negP y).mpr ⟨hyP, (setNeg_mem hX.1).mpr ⟨z, hzX, hzP, hnegz.symm⟩⟩, hyz⟩
    · intro hznegU
      obtain ⟨x, hxX, hxU, rfl⟩ := (setNeg_mem hX.1).mp hznegU
      obtain ⟨hxP, hxnegP⟩ := (XBOOLE_0.def4 P negP x).mp hxU
      obtain ⟨y, hyX, hyP, hyx⟩ := (setNeg_mem hX.1).mp hxnegP
      have hnegx : ALGSTR_0.neg X.toAddLoopStr x = y := by
        rw [hyx]; exact RLVECT_1.th17 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (isElem_of_mem hyX)
      exact (XBOOLE_0.def4 P negP _).mpr ⟨hnegx ▸ hyP, (setNeg_mem hX.1).mpr ⟨x, hxX, hxP, rfl⟩⟩
  have hUU : RUSUB_4.setAdd X.toAddLoopStr U U ⊆ W := by
    intro z hz
    obtain ⟨u, v, huX, hvX, huU, hvU, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hz
    have huV1 : u ∈ V1 := TOPS_1.th16 hV1.1 u ((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp huU).1).1
    have hvV2 : v ∈ V2 := TOPS_1.th16 hV2.1 v ((XBOOLE_0.def4 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp hvU).1).2
    exact hV12 _ (th3 hX.1.1 huX hvX huV1 hvV2)
  exact ⟨U, hUs, hUo, CONNSP_2.th3 hX.2.1 hUs hUo h0U, hUsym, hUU⟩

/-- `RLTOPSP1:57` (`Th57`): separating a compact set `K` and a disjoint closed set `C` by a neighborhood of `0.X`. -/
theorem th57 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {K C : TarskiSet.{u}} (hK : K ⊆ X.carrier) (_hC : C ⊆ X.carrier)
    (hKcomp : COMPTS_1.isCompactSubset X.toTopStruct K)
    (hCcl : PRE_TOPC.isClosed X.toTopStruct C)
    (hmiss : XBOOLE_0.misses K C) :
    ∃ V, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V ∧
      XBOOLE_0.misses (RUSUB_4.setAdd X.toAddLoopStr K V) (RUSUB_4.setAdd X.toAddLoopStr C V) := by
  by_cases hKe : K = (∅ : TarskiSet.{u})
  · subst hKe
    refine ⟨X.carrier, CONNSP_2.th3 hX.2.1 (fun _ h => h) hX.2.1.1 (zero_mem hX.1.1), ?_⟩
    apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun h => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    obtain ⟨u, _, _, _, hu, _, _⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp h.1
    exact False.elim ((XBOOLE_0.empty_iff u).mp hu)
  · -- For each x ∈ K, pick open symmetric neighborhood Vx of 0.X with x + Vx + Vx + Vx disjoint from C
    have hchoice : ∀ x, x ∈ K → ∃ Vx, Vx ⊆ X.carrier ∧ PRE_TOPC.isOpen X.toTopStruct Vx ∧
        X.ZeroF ∈ Vx ∧ isSymmetric X.toRLSStruct Vx ∧
        XBOOLE_0.misses
          (RUSUB_4.setAdd X.toAddLoopStr
            (RUSUB_4.setAdd X.toAddLoopStr (RUSUB_4.setAddVec X.toAddLoopStr x Vx) Vx) Vx) C := by
      intro x hxK
      have hxX := hK x hxK
      let compC := PRE_TOPC.compl X.toOneSorted C
      have hcompCs : compC ⊆ X.carrier := fun z hz => (XBOOLE_0.sdiffSet_iff _ _ _).mp hz |>.1
      have hcompCo : PRE_TOPC.isOpen X.toTopStruct compC := hCcl
      have hxnotC : x ∉ C := fun hxC =>
        (XBOOLE_0.empty_iff x).mp (hmiss ▸ (XBOOLE_0.def4 K C x).mpr ⟨hxK, hxC⟩)
      have hxcompC : x ∈ compC := (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hxX, hxnotC⟩
      have hnhd1 : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF
          (RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x) compC) :=
        th40 hX hxX (CONNSP_2.th3 hX.2.1 hcompCs hcompCo hxcompC)
      obtain ⟨V9, hV9s, _, hV9n, _, hV9sub⟩ := th56 hX hnhd1
      obtain ⟨Vx, hVxs, hVxo, hVxn, hVxsym, hVxsub⟩ := th56 hX hV9n
      refine ⟨Vx, hVxs, hVxo, CONNSP_2.th4 hVxn, hVxsym, ?_⟩
      apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
      refine ⟨fun ⟨hzL, hzC⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
      obtain ⟨a, v3, haX, hv3X, ha, hv3, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hzL
      obtain ⟨b, v2, hbX, hv2X, hb, hv2, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp ha
      obtain ⟨v1, hv1X, hv1, rfl⟩ := (RUSUB_4.setAddVec_mem hX.1.1 hxX).mp hb
      have hv1_V9 : v1 ∈ V9 := by
        have h0v : ALGSTR_0.add X.toAddMagma v1 X.ZeroF ∈ RUSUB_4.setAdd X.toAddLoopStr Vx Vx :=
          th3 hX.1.1 hv1X (zero_mem hX.1.1) hv1 (CONNSP_2.th4 hVxn)
        rw [rls_add_zero hX.1 hv1X] at h0v
        exact hVxsub v1 h0v
      have hv23_V9 : ALGSTR_0.add X.toAddMagma v2 v3 ∈ V9 := hVxsub _ (th3 hX.1.1 hv2X hv3X hv2 hv3)
      have hv123 : ALGSTR_0.add X.toAddMagma v1 (ALGSTR_0.add X.toAddMagma v2 v3) ∈
          RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x) compC :=
        hV9sub _ (th3 hX.1.1 hv1X (add_mem hX.1.1 hv2X hv3X) hv1_V9 hv23_V9)
      obtain ⟨u, huX, hucompC, hvu⟩ := (RUSUB_4.setAddVec_mem hX.1.1 (neg_mem hX.1.1 hxX)).mp hv123
      have hzeq : ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x v1) v2) v3 = u := by
        rw [rls_add_assoc hX.1 (add_mem hX.1.1 hxX hv1X) hv2X hv3X,
            rls_add_assoc hX.1 hxX hv1X (add_mem hX.1.1 hv2X hv3X),
            hvu, ← rls_add_assoc hX.1 hxX (neg_mem hX.1.1 hxX) huX,
            rls_add_neg hX.1 hxX, rls_zero_add hX.1 huX]
      rw [hzeq] at hzC
      exact False.elim (((XBOOLE_0.sdiffSet_iff _ _ _).mp hucompC).2 hzC)
    haveI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let pickVx : TarskiSet.{u} → TarskiSet.{u} := fun x =>
      if h : x ∈ K then Classical.choose (hchoice x h) else X.carrier
    have hpick : ∀ x (hx : x ∈ K), pickVx x ⊆ X.carrier ∧ PRE_TOPC.isOpen X.toTopStruct (pickVx x) ∧
        X.ZeroF ∈ pickVx x ∧ isSymmetric X.toRLSStruct (pickVx x) ∧
        XBOOLE_0.misses
          (RUSUB_4.setAdd X.toAddLoopStr
            (RUSUB_4.setAdd X.toAddLoopStr (RUSUB_4.setAddVec X.toAddLoopStr x (pickVx x)) (pickVx x))
            (pickVx x)) C := by
      intro x hx; simp only [pickVx, dite_eq_left hx]; exact Classical.choose_spec (hchoice x hx)
    let F := AXIOMS.sep (ZFMISC_1.bool X.carrier)
      (fun S => ∃ x, x ∈ K ∧ S = RUSUB_4.setAddVec X.toAddLoopStr x (pickVx x))
    have hFfam : SETFAM_1.isSubsetFamily F X.carrier := fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
    have hFopen : TOPS_2.isOpenFamily X.toTopStruct F := by
      intro S hS
      obtain ⟨x, hxK, rfl⟩ := ((AXIOMS.sep_iff _ _ S).mp hS).2
      have hp := hpick x hxK
      exact setAddVec_isOpen hX hp.1 hp.2.1 (hK x hxK)
    have hFcov : SETFAM_1.isCover F K := by
      intro x hxK
      have hxX := hK x hxK
      have hp := hpick x hxK
      have hxmem : x ∈ RUSUB_4.setAddVec X.toAddLoopStr x (pickVx x) := by
        have h := lm1 hX.1.1 hxX (zero_mem hX.1.1) hp.2.2.1
        rwa [rls_add_zero hX.1 hxX] at h
      exact (TARSKI.def4 F x).mpr ⟨RUSUB_4.setAddVec X.toAddLoopStr x (pickVx x), hxmem,
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (setAddVec_sub hX.1.1 hxX), x, hxK, rfl⟩⟩
    obtain ⟨G, _, hGF, hGcov, hGfin⟩ := hKcomp F hFfam hFcov hFopen
    have hGne : G ≠ (∅ : TarskiSet.{u}) := by
      intro h0
      obtain ⟨x, hxK⟩ := XBOOLE_0.th7 hKe
      obtain ⟨S, _, hSG⟩ := (TARSKI.def4 G x).mp (hGcov x hxK)
      exact (XBOOLE_0.empty_iff S).mp (h0 ▸ hSG)
    -- For each S ∈ G, pick its witnessing xS ∈ K with S = xS + pickVx xS
    have hGwit : ∀ S, S ∈ G → ∃ x, x ∈ K ∧ S = RUSUB_4.setAddVec X.toAddLoopStr x (pickVx x) :=
      fun S hSG => ((AXIOMS.sep_iff _ _ S).mp (hGF S hSG)).2
    let pickX : TarskiSet.{u} → TarskiSet.{u} := fun S =>
      if h : S ∈ G then Classical.choose (hGwit S h) else X.ZeroF
    have hpickX : ∀ S (hS : S ∈ G), pickX S ∈ K ∧
        S = RUSUB_4.setAddVec X.toAddLoopStr (pickX S) (pickVx (pickX S)) := by
      intro S hS; simp only [pickX, dite_eq_left hS]; exact Classical.choose_spec (hGwit S hS)
    -- Take V = ⋂ { pickVx (pickX S) | S ∈ G }
    let V := AXIOMS.sep X.carrier (fun v => ∀ S, S ∈ G → v ∈ pickVx (pickX S))
    have hVs : V ⊆ X.carrier := fun v hv => ((AXIOMS.sep_iff _ _ v).mp hv).1
    have h0V : X.ZeroF ∈ V := (AXIOMS.sep_iff _ _ _).mpr
      ⟨zero_mem hX.1.1, fun S hSG => (hpick (pickX S) (hpickX S hSG).1).2.2.1⟩
    -- V is open by finite induction on G
    have hVopen : PRE_TOPC.isOpen X.toTopStruct V := by
      let Q : TarskiSet.{u} → Prop := fun H =>
        PRE_TOPC.isOpen X.toTopStruct
          (AXIOMS.sep X.carrier (fun v => ∀ S, S ∈ H → v ∈ pickVx (pickX S)))
      have hQ0 : Q (∅ : TarskiSet.{u}) := by
        have heq : AXIOMS.sep X.carrier (fun v => ∀ S, S ∈ (∅ : TarskiSet.{u}) → v ∈ pickVx (pickX S)) =
            X.carrier := by
          apply TARSKI.th1; intro v; rw [AXIOMS.sep_iff]
          exact ⟨fun h => h.1, fun hv => ⟨hv, fun S hS => False.elim ((XBOOLE_0.empty_iff S).mp hS)⟩⟩
        change PRE_TOPC.isOpen X.toTopStruct _
        rw [heq]; exact hX.2.1.1
      have hQs : ∀ S H, S ∈ G → H ⊆ G → Q H → Q (H ∪ TARSKI.singleton S) := by
        intro S H hSG _ hQH
        let A := AXIOMS.sep X.carrier (fun v => ∀ T, T ∈ H → v ∈ pickVx (pickX T))
        let B := pickVx (pickX S)
        have hAs : A ⊆ X.carrier := fun v hv => ((AXIOMS.sep_iff _ _ v).mp hv).1
        have hpS := hpick (pickX S) (hpickX S hSG).1
        have heq : AXIOMS.sep X.carrier (fun v => ∀ T, T ∈ H ∪ TARSKI.singleton S → v ∈ pickVx (pickX T)) =
            A ∩ B := by
          apply TARSKI.th1; intro v
          rw [AXIOMS.sep_iff, XBOOLE_0.def4, AXIOMS.sep_iff]
          constructor
          · rintro ⟨hvX, hall⟩
            exact ⟨⟨hvX, fun T hTH => hall T ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hTH))⟩,
                   hall S ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))⟩
          · rintro ⟨⟨hvX, hallH⟩, hvB⟩
            refine ⟨hvX, fun T hT => ?_⟩
            rcases (XBOOLE_0.def3 _ _ _).mp hT with hTH | hTS
            · exact hallH T hTH
            · rw [(TARSKI.def1 _ _).mp hTS]; exact hvB
        change PRE_TOPC.isOpen X.toTopStruct _
        rw [heq]; exact hX.2.1.2.2 A B hAs hpS.1 hQH hpS.2.1
      exact FINSET_1.sch_Finite Q hGfin hQ0 hQs
    refine ⟨V, CONNSP_2.th3 hX.2.1 hVs hVopen h0V, ?_⟩
    apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hzKV, hzCV⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    obtain ⟨k, v1, hkX, hv1X, hkK, hv1V, hzk⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hzKV
    obtain ⟨c, v2, hcX, hv2X, hcC, hv2V, hzc⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hzCV
    obtain ⟨S, hkS, hSG⟩ := (TARSKI.def4 G k).mp (hGcov k hkK)
    have hxS := hpickX S hSG
    have hxSK := hxS.1
    have hxSX := hK (pickX S) hxSK
    have hpS := hpick (pickX S) hxSK
    rw [hxS.2] at hkS
    obtain ⟨w, hwX, hwVx, hkw⟩ := (RUSUB_4.setAddVec_mem hX.1.1 hxSX).mp hkS
    have hv1Vx : v1 ∈ pickVx (pickX S) := ((AXIOMS.sep_iff _ _ _).mp hv1V).2 S hSG
    have hv2Vx : v2 ∈ pickVx (pickX S) := ((AXIOMS.sep_iff _ _ _).mp hv2V).2 S hSG
    have hnegv2Vx : ALGSTR_0.neg X.toAddLoopStr v2 ∈ pickVx (pickX S) :=
      th25 hX.1 hpS.2.2.2.1 hv2X hv2Vx
    have hnegv2X : ALGSTR_0.neg X.toAddLoopStr v2 ∈ X.carrier := neg_mem hX.1.1 hv2X
    have hceq : c = ALGSTR_0.add X.toAddMagma
        (ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma (pickX S) w) v1)
        (ALGSTR_0.neg X.toAddLoopStr v2) := by
      have h1 : ALGSTR_0.add X.toAddMagma c v2 = ALGSTR_0.add X.toAddMagma k v1 :=
        hzc.symm.trans hzk
      calc c = ALGSTR_0.add X.toAddMagma c X.ZeroF := (rls_add_zero hX.1 hcX).symm
        _ = ALGSTR_0.add X.toAddMagma c (ALGSTR_0.add X.toAddMagma v2 (ALGSTR_0.neg X.toAddLoopStr v2)) := by
            rw [rls_add_neg hX.1 hv2X]
        _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma c v2) (ALGSTR_0.neg X.toAddLoopStr v2) :=
            (rls_add_assoc hX.1 hcX hv2X hnegv2X).symm
        _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma k v1) (ALGSTR_0.neg X.toAddLoopStr v2) := by
            rw [h1]
        _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma (pickX S) w) v1)
              (ALGSTR_0.neg X.toAddLoopStr v2) := by rw [hkw]
    have hcL : c ∈ RUSUB_4.setAdd X.toAddLoopStr
        (RUSUB_4.setAdd X.toAddLoopStr (RUSUB_4.setAddVec X.toAddLoopStr (pickX S) (pickVx (pickX S)))
          (pickVx (pickX S))) (pickVx (pickX S)) := by
      rw [hceq]
      exact th3 hX.1.1 (add_mem hX.1.1 (add_mem hX.1.1 hxSX hwX) hv1X) hnegv2X
        (th3 hX.1.1 (add_mem hX.1.1 hxSX hwX) hv1X (lm1 hX.1.1 hxSX hwX hwVx) hv1Vx) hnegv2Vx
    have hci : c ∈ RUSUB_4.setAdd X.toAddLoopStr
        (RUSUB_4.setAdd X.toAddLoopStr (RUSUB_4.setAddVec X.toAddLoopStr (pickX S) (pickVx (pickX S)))
          (pickVx (pickX S))) (pickVx (pickX S)) ∩ C := (XBOOLE_0.def4 _ _ _).mpr ⟨hcL, hcC⟩
    rw [hpS.2.2.2.2] at hci
    exact False.elim ((XBOOLE_0.empty_iff c).mp hci)

/-- `RLTOPSP1:58` (`Th58`): for any local base `B` and neighborhood `V` of `0.X`, `∃ W ∈ B` neighborhood of `0.X` with `Cl W ⊆ V`. -/
theorem th58 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {B V : TarskiSet.{u}} (hB : isLocalBase X B)
    (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V) :
    ∃ W, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W ∧ W ∈ B ∧
      PRE_TOPC.Cl X.toTopStruct W ⊆ V := by
  let C := PRE_TOPC.compl X.toOneSorted (TOPS_1.Int X.toTopStruct V)
  have hCs : C ⊆ X.carrier := fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hz).1
  have hCcl : PRE_TOPC.isClosed X.toTopStruct C := by
    change PRE_TOPC.isOpen X.toTopStruct (PRE_TOPC.compl X.toOneSorted C)
    have hIntSub : TOPS_1.Int X.toTopStruct V ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV.1) hV.1
    have hcompl : PRE_TOPC.compl X.toOneSorted C = TOPS_1.Int X.toTopStruct V := by
      apply TARSKI.th1; intro z
      simp only [C, PRE_TOPC.compl, XBOOLE_0.sdiffSet_iff]
      exact ⟨fun ⟨hzX, hn⟩ => Classical.byContradiction fun h => hn ⟨hzX, h⟩,
             fun hzI => ⟨hIntSub z hzI, fun ⟨_, hn⟩ => hn hzI⟩⟩
    rw [hcompl]; exact TOPS_1.Int_isOpen hX.2.1 V
  have h0s : TARSKI.singleton X.ZeroF ⊆ X.carrier := fun z hz =>
    (TARSKI.def1 _ _).mp hz ▸ zero_mem hX.1.1
  have h0comp : COMPTS_1.isCompactSubset X.toTopStruct (TARSKI.singleton X.ZeroF) := by
    intro F hFfam hFcov _
    obtain ⟨U, h0U, hUF⟩ := (TARSKI.def4 F X.ZeroF).mp (hFcov X.ZeroF ((TARSKI.def1 _ _).mpr rfl))
    refine ⟨TARSKI.singleton U, fun A hA => (TARSKI.def1 _ _).mp hA ▸ hFfam U hUF,
      fun A hA => (TARSKI.def1 _ _).mp hA ▸ hUF, ?_, ?_⟩
    · intro z hz; rw [(TARSKI.def1 _ _).mp hz]
      exact (TARSKI.def4 _ _).mpr ⟨U, h0U, (TARSKI.def1 _ _).mpr rfl⟩
    · exact FINSET_1.singleton_isFinite U
  have hmiss : XBOOLE_0.misses (TARSKI.singleton X.ZeroF) C := by
    apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hz0, hzC⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    rw [(TARSKI.def1 _ _).mp hz0] at hzC
    exact False.elim (((XBOOLE_0.sdiffSet_iff _ _ _).mp hzC).2 hV.2)
  obtain ⟨P, hP, hPmiss⟩ := th57 hX h0s hCs h0comp hCcl hmiss
  let P' := TOPS_1.Int X.toTopStruct P
  have hP's : P' ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hP.1) hP.1
  have hP'o : PRE_TOPC.isOpen X.toTopStruct P' := TOPS_1.Int_isOpen hX.2.1 P
  have h0P' : X.ZeroF ∈ P' := hP.2
  -- Cl P' misses C
  have hClP'_miss : XBOOLE_0.misses (PRE_TOPC.Cl X.toTopStruct P') C := by
    apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hzCl, hzC⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    have hzX := hCs z hzC
    -- z + P' is an open neighborhood of z, wait: we want z + (-P') or use P' + C?
    -- Actually, z ∈ Cl P' implies every open neighborhood of z meets P'.
    -- Wait: K+P = {0}+P = P, and P misses C+P! So P' misses C+P'.
    -- Better: P' + (-P')? Wait: let's check directly: if z ∈ C, z + P is a neighborhood of z...
    -- Wait: z + P ⊆ C + P, and C + P is disjoint from {0} + P = P!
    -- Even better: z ∈ Cl P' means every open neighborhood of z meets P'.
    -- Since C + P' is open (setAdd_isOpen), and z ∈ C, z + 0 = z ∈ C + P'!
    -- Wait: C + P' is open and contains z, and C + P' ⊆ C + P, which misses {0} + P = P ⊇ P'!
    have hCP'_open : PRE_TOPC.isOpen X.toTopStruct (RUSUB_4.setAdd X.toAddLoopStr C P') :=
      setAdd_isOpen hX hP's hP'o hCs
    have hzCP' : z ∈ RUSUB_4.setAdd X.toAddLoopStr C P' := by
      have h := th3 hX.1.1 hzX (zero_mem hX.1.1) hzC h0P'
      rwa [rls_add_zero hX.1 hzX] at h
    have hCP'_sub : RUSUB_4.setAdd X.toAddLoopStr C P' ⊆ X.carrier := by
      intro w hw
      obtain ⟨a, b, haX, hbX, _, _, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hw
      exact add_mem hX.1.1 haX hbX
    -- By PRE_TOPC.th24 / TOPS_1.th12: z ∈ Cl P' and open U containing z → U meets P'
    have hmeet : ¬ XBOOLE_0.misses P' (RUSUB_4.setAdd X.toAddLoopStr C P') := by
      intro hdisj
      have hcomp_cl : PRE_TOPC.isClosed X.toTopStruct
          (PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAdd X.toAddLoopStr C P')) := by
        change PRE_TOPC.isOpen X.toTopStruct
          (PRE_TOPC.compl X.toOneSorted (PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAdd X.toAddLoopStr C P')))
        have heq : PRE_TOPC.compl X.toOneSorted (PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAdd X.toAddLoopStr C P')) =
            RUSUB_4.setAdd X.toAddLoopStr C P' := by
          apply TARSKI.th1; intro w; simp only [PRE_TOPC.compl, XBOOLE_0.sdiffSet_iff]
          exact ⟨fun ⟨hwX, hn⟩ => Classical.byContradiction fun h => hn ⟨hwX, h⟩,
                 fun hw => ⟨hCP'_sub w hw, fun ⟨_, hn⟩ => hn hw⟩⟩
        rw [heq]; exact hCP'_open
      have hP'sub : P' ⊆ PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAdd X.toAddLoopStr C P') := by
        intro w hwP'
        exact (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hP's w hwP', fun hwCP' =>
          (XBOOLE_0.empty_iff w).mp (hdisj ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hwP', hwCP'⟩)⟩
      have hClsub := TOPS_1.th5 (fun w hw => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hw).1) hcomp_cl hP'sub
      exact ((XBOOLE_0.sdiffSet_iff _ _ _).mp (hClsub z hzCl)).2 hzCP'
    exfalso; apply hmeet
    apply TARSKI.th1; intro w; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hwP', hwCP'⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff w).mp h)⟩
    have hw0P : w ∈ RUSUB_4.setAdd X.toAddLoopStr (TARSKI.singleton X.ZeroF) P := by
      have hwX := hP's w hwP'
      have h := th3 hX.1.1 (zero_mem hX.1.1) hwX ((TARSKI.def1 _ _).mpr rfl) (TOPS_1.th16 hP.1 w hwP')
      rwa [rls_zero_add hX.1 hwX] at h
    have hwCP : w ∈ RUSUB_4.setAdd X.toAddLoopStr C P :=
      th11 hX.1.1 (fun _ h => h) (TOPS_1.th16 hP.1) w hwCP'
    have hwi : w ∈ RUSUB_4.setAdd X.toAddLoopStr (TARSKI.singleton X.ZeroF) P ∩
        RUSUB_4.setAdd X.toAddLoopStr C P := (XBOOLE_0.def4 _ _ _).mpr ⟨hw0P, hwCP⟩
    rw [hPmiss] at hwi; exact False.elim ((XBOOLE_0.empty_iff w).mp hwi)
  have hClP'_sub_V : PRE_TOPC.Cl X.toTopStruct P' ⊆ V := by
    intro z hzCl
    have hzX := cl_sub X.toTopStruct P' z hzCl
    have hznotC : z ∉ C := fun hzC => by
      have hzi : z ∈ PRE_TOPC.Cl X.toTopStruct P' ∩ C := (XBOOLE_0.def4 _ _ _).mpr ⟨hzCl, hzC⟩
      rw [hClP'_miss] at hzi; exact (XBOOLE_0.empty_iff z).mp hzi
    have hzInt : z ∈ TOPS_1.Int X.toTopStruct V :=
      Classical.byContradiction fun h => hznotC ((XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hzX, h⟩)
    exact TOPS_1.th16 hV.1 z hzInt
  obtain ⟨W, hWs, hWB, h0W, hWP'⟩ := hB.2 P' hP's (((TOPS_1.th23 hX.2.1 hP's).1 hP'o).symm ▸ h0P')
  exact ⟨W, ⟨hWs, h0W⟩, hWB, XBOOLE_1.th1 (PRE_TOPC.th19 hWP') hClP'_sub_V⟩

/-- `RLTOPSP1:59` (`Th59`): for any neighborhood `V` of `0.X`, there exists a neighborhood `W` of `0.X` with `Cl W ⊆ V`. -/
theorem th59 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {V : TarskiSet.{u}} (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V) :
    ∃ W, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W ∧
      PRE_TOPC.Cl X.toTopStruct W ⊆ V := by
  obtain ⟨W, hW, _, hCl⟩ := th58 hX th44 hV
  exact ⟨W, hW, hCl⟩

/-- Cluster registration: every `T_1` `LinearTopSpace` is Hausdorff (`T_2`). -/
theorem t2_of_t1 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    (hT1 : PRE_TOPC.isT1 X.toTopStruct) : PRE_TOPC.isT2 X.toTopStruct := by
  intro p q hp hq hpq
  have hpX := mem_of_isElem hX.1.1 hp
  have hqX := mem_of_isElem hX.1.1 hq
  have hps : TARSKI.singleton p ⊆ X.carrier := fun z hz => (TARSKI.def1 _ _).mp hz ▸ hpX
  have hqs : TARSKI.singleton q ⊆ X.carrier := fun z hz => (TARSKI.def1 _ _).mp hz ▸ hqX
  have hpcomp : COMPTS_1.isCompactSubset X.toTopStruct (TARSKI.singleton p) := by
    intro F hFfam hFcov _
    obtain ⟨U, hpU, hUF⟩ := (TARSKI.def4 F p).mp (hFcov p ((TARSKI.def1 _ _).mpr rfl))
    refine ⟨TARSKI.singleton U, fun A hA => (TARSKI.def1 _ _).mp hA ▸ hFfam U hUF,
      fun A hA => (TARSKI.def1 _ _).mp hA ▸ hUF, ?_, FINSET_1.singleton_isFinite U⟩
    intro z hz; rw [(TARSKI.def1 _ _).mp hz]
    exact (TARSKI.def4 _ _).mpr ⟨U, hpU, (TARSKI.def1 _ _).mpr rfl⟩
  have hqcl : PRE_TOPC.isClosed X.toTopStruct (TARSKI.singleton q) :=
    (PRE_TOPC.th22 (T := X.toTopStruct) hqs).2 hX.2.1 (YELLOW_8.th26 hX.2.1 hX.1.1 hT1 hqX)
  have hmiss : XBOOLE_0.misses (TARSKI.singleton p) (TARSKI.singleton q) := by
    apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hzp, hzq⟩ => False.elim (hpq (((TARSKI.def1 _ _).mp hzp).symm.trans ((TARSKI.def1 _ _).mp hzq))),
            fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
  obtain ⟨V, hV, hVmiss⟩ := th57 hX hps hqs hpcomp hqcl hmiss
  let IV := TOPS_1.Int X.toTopStruct V
  have hIVs : IV ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hV.1) hV.1
  have hIVo : PRE_TOPC.isOpen X.toTopStruct IV := TOPS_1.Int_isOpen hX.2.1 V
  let G1 := RUSUB_4.setAddVec X.toAddLoopStr p IV
  let G2 := RUSUB_4.setAddVec X.toAddLoopStr q IV
  refine ⟨G1, G2, setAddVec_sub hX.1.1 hpX, setAddVec_sub hX.1.1 hqX,
    setAddVec_isOpen hX hIVs hIVo hpX, setAddVec_isOpen hX hIVs hIVo hqX, ?_, ?_, ?_⟩
  · have h := lm1 hX.1.1 hpX (zero_mem hX.1.1) hV.2; rwa [rls_add_zero hX.1 hpX] at h
  · have h := lm1 hX.1.1 hqX (zero_mem hX.1.1) hV.2; rwa [rls_add_zero hX.1 hqX] at h
  · apply TARSKI.th1; intro z; rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hz1, hz2⟩ => ?_, fun h => False.elim ((XBOOLE_0.empty_iff z).mp h)⟩
    obtain ⟨v1, hv1X, hv1IV, rfl⟩ := (RUSUB_4.setAddVec_mem hX.1.1 hpX).mp hz1
    obtain ⟨v2, hv2X, hv2IV, hz2eq⟩ := (RUSUB_4.setAddVec_mem hX.1.1 hqX).mp hz2
    have h1 : ALGSTR_0.add X.toAddMagma p v1 ∈ RUSUB_4.setAdd X.toAddLoopStr (TARSKI.singleton p) V :=
      th3 hX.1.1 hpX hv1X ((TARSKI.def1 _ _).mpr rfl) (TOPS_1.th16 hV.1 v1 hv1IV)
    have h2 : ALGSTR_0.add X.toAddMagma p v1 ∈ RUSUB_4.setAdd X.toAddLoopStr (TARSKI.singleton q) V := by
      rw [hz2eq]
      exact th3 hX.1.1 hqX hv2X ((TARSKI.def1 _ _).mpr rfl) (TOPS_1.th16 hV.1 v2 hv2IV)
    have hzi : ALGSTR_0.add X.toAddMagma p v1 ∈
        RUSUB_4.setAdd X.toAddLoopStr (TARSKI.singleton p) V ∩
        RUSUB_4.setAdd X.toAddLoopStr (TARSKI.singleton q) V := (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h2⟩
    rw [hVmiss] at hzi; exact False.elim ((XBOOLE_0.empty_iff _).mp hzi)

/-- `RLTOPSP1:60` (`Th60`): `Cl A = meet { A + V | V is a neighborhood of 0.X }`. -/
theorem th60 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {A : TarskiSet.{u}} (hA : A ⊆ X.carrier) :
    PRE_TOPC.Cl X.toTopStruct A =
      SETFAM_1.meet (AXIOMS.sep (ZFMISC_1.bool X.carrier)
        (fun S => ∃ V, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V ∧
          S = RUSUB_4.setAdd X.toAddLoopStr A V)) := by
  let AV := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun S => ∃ V, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V ∧
      S = RUSUB_4.setAdd X.toAddLoopStr A V)
  have hAVne : AV ≠ (∅ : TarskiSet.{u}) := by
    intro h0
    have hXnhd : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF X.carrier :=
      CONNSP_2.th3 hX.2.1 (fun _ h => h) hX.2.1.1 (zero_mem hX.1.1)
    have hsub : RUSUB_4.setAdd X.toAddLoopStr A X.carrier ⊆ X.carrier := by
      intro z hz; obtain ⟨a, b, haX, hbX, _, _, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hz
      exact add_mem hX.1.1 haX hbX
    have hmem : RUSUB_4.setAdd X.toAddLoopStr A X.carrier ∈ AV :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsub, X.carrier, hXnhd, rfl⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  apply TARSKI.th1; intro x
  rw [SETFAM_1.def1 hAVne]
  constructor
  · intro hxCl S hSAV
    obtain ⟨V, hV, rfl⟩ := ((AXIOMS.sep_iff _ _ S).mp hSAV).2
    have hxX := cl_sub X.toTopStruct A x hxCl
    obtain ⟨U, hUs, hUo, hUn, hUsym, hUsub⟩ := th56 hX hV
    have hxU_open : PRE_TOPC.isOpen X.toTopStruct (RUSUB_4.setAddVec X.toAddLoopStr x U) :=
      setAddVec_isOpen hX hUs hUo hxX
    have hxU_sub : RUSUB_4.setAddVec X.toAddLoopStr x U ⊆ X.carrier := setAddVec_sub hX.1.1 hxX
    have hxxU : x ∈ RUSUB_4.setAddVec X.toAddLoopStr x U := by
      have h := lm1 hX.1.1 hxX (zero_mem hX.1.1) (CONNSP_2.th4 hUn)
      rwa [rls_add_zero hX.1 hxX] at h
    -- x ∈ Cl A implies (x + U) meets A
    have hmeet : ∃ a, a ∈ A ∧ a ∈ RUSUB_4.setAddVec X.toAddLoopStr x U := by
      apply Classical.byContradiction; intro hno
      have hAsub : A ⊆ PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAddVec X.toAddLoopStr x U) := by
        intro a haA
        exact (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hA a haA, fun h => hno ⟨a, haA, h⟩⟩
      have hcompl_cl : PRE_TOPC.isClosed X.toTopStruct
          (PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAddVec X.toAddLoopStr x U)) := by
        change PRE_TOPC.isOpen X.toTopStruct
          (PRE_TOPC.compl X.toOneSorted (PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAddVec X.toAddLoopStr x U)))
        have heq : PRE_TOPC.compl X.toOneSorted (PRE_TOPC.compl X.toOneSorted (RUSUB_4.setAddVec X.toAddLoopStr x U)) =
            RUSUB_4.setAddVec X.toAddLoopStr x U := by
          apply TARSKI.th1; intro w; simp only [PRE_TOPC.compl, XBOOLE_0.sdiffSet_iff]
          exact ⟨fun ⟨hwX, hn⟩ => Classical.byContradiction fun h => hn ⟨hwX, h⟩,
                 fun hw => ⟨hxU_sub w hw, fun ⟨_, hn⟩ => hn hw⟩⟩
        rw [heq]; exact hxU_open
      have hClsub := TOPS_1.th5 (fun w hw => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hw).1) hcompl_cl hAsub
      exact ((XBOOLE_0.sdiffSet_iff _ _ _).mp (hClsub x hxCl)).2 hxxU
    obtain ⟨a, haA, haxU⟩ := hmeet
    have haX := hA a haA
    obtain ⟨u, huX, huU, hax⟩ := (RUSUB_4.setAddVec_mem hX.1.1 hxX).mp haxU
    have hnegu_U : ALGSTR_0.neg X.toAddLoopStr u ∈ U := th25 hX.1 hUsym huX huU
    have hnegu_X : ALGSTR_0.neg X.toAddLoopStr u ∈ X.carrier := neg_mem hX.1.1 huX
    have hnegu_V : ALGSTR_0.neg X.toAddLoopStr u ∈ V := by
      have h := th3 hX.1.1 hnegu_X (zero_mem hX.1.1) hnegu_U (CONNSP_2.th4 hUn)
      rw [rls_add_zero hX.1 hnegu_X] at h
      exact hUsub _ h
    have hxeq : x = ALGSTR_0.add X.toAddMagma a (ALGSTR_0.neg X.toAddLoopStr u) := by
      rw [hax, rls_add_assoc hX.1 hxX huX hnegu_X, rls_add_neg hX.1 huX, rls_add_zero hX.1 hxX]
    rw [hxeq]; exact th3 hX.1.1 haX hnegu_X haA hnegu_V
  · intro hall
    -- First show x ∈ X.carrier
    have hxX : x ∈ X.carrier := by
      have hXnhd : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF X.carrier :=
        CONNSP_2.th3 hX.2.1 (fun _ h => h) hX.2.1.1 (zero_mem hX.1.1)
      have hsub : RUSUB_4.setAdd X.toAddLoopStr A X.carrier ⊆ X.carrier := by
        intro z hz; obtain ⟨a, b, haX, hbX, _, _, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hz
        exact add_mem hX.1.1 haX hbX
      have hmem : RUSUB_4.setAdd X.toAddLoopStr A X.carrier ∈ AV :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsub, X.carrier, hXnhd, rfl⟩
      exact hsub x (hall _ hmem)
    -- Show x ∈ Cl A using PRE_TOPC.def13 / TOPS_1: for any closed F ⊇ A, x ∈ F
    apply Classical.byContradiction; intro hxnotCl
    let U := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X.toTopStruct A)
    have hUs : U ⊆ X.carrier := fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hz).1
    have hUo : PRE_TOPC.isOpen X.toTopStruct U := cl_isClosed hX.2.1 A
    have hxU : x ∈ U := (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hxX, hxnotCl⟩
    have h0nhd : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF
        (RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x) U) :=
      th40 hX hxX (CONNSP_2.th3 hX.2.1 hUs hUo hxU)
    obtain ⟨W, hWs, _, hWn, hWsym, hWsub⟩ := th56 hX h0nhd
    have hAW_sub : RUSUB_4.setAdd X.toAddLoopStr A W ⊆ X.carrier := by
      intro z hz; obtain ⟨a, b, haX, hbX, _, _, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hz
      exact add_mem hX.1.1 haX hbX
    have hxAW : x ∈ RUSUB_4.setAdd X.toAddLoopStr A W :=
      hall _ ((AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hAW_sub, W, hWn, rfl⟩)
    obtain ⟨a, w, haX, hwX, haA, hwW, hxa⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hxAW
    have hnegw_W : ALGSTR_0.neg X.toAddLoopStr w ∈ W := th25 hX.1 hWsym hwX hwW
    have hnegw_X : ALGSTR_0.neg X.toAddLoopStr w ∈ X.carrier := neg_mem hX.1.1 hwX
    have hnegw_in : ALGSTR_0.neg X.toAddLoopStr w ∈
        RUSUB_4.setAddVec X.toAddLoopStr (ALGSTR_0.neg X.toAddLoopStr x) U := by
      have h := th3 hX.1.1 hnegw_X (zero_mem hX.1.1) hnegw_W (CONNSP_2.th4 hWn)
      rw [rls_add_zero hX.1 hnegw_X] at h
      exact hWsub _ h
    obtain ⟨u, huX, huU, hwu⟩ := (RUSUB_4.setAddVec_mem hX.1.1 (neg_mem hX.1.1 hxX)).mp hnegw_in
    have hau : a = u := by
      calc a = ALGSTR_0.add X.toAddMagma a X.ZeroF := (rls_add_zero hX.1 haX).symm
        _ = ALGSTR_0.add X.toAddMagma a (ALGSTR_0.add X.toAddMagma w (ALGSTR_0.neg X.toAddLoopStr w)) := by
            rw [rls_add_neg hX.1 hwX]
        _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma a w) (ALGSTR_0.neg X.toAddLoopStr w) :=
            (rls_add_assoc hX.1 haX hwX hnegw_X).symm
        _ = ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr w) := by rw [hxa]
        _ = ALGSTR_0.add X.toAddMagma x (ALGSTR_0.add X.toAddMagma (ALGSTR_0.neg X.toAddLoopStr x) u) := by
            rw [hwu]
        _ = ALGSTR_0.add X.toAddMagma (ALGSTR_0.add X.toAddMagma x (ALGSTR_0.neg X.toAddLoopStr x)) u :=
            (rls_add_assoc hX.1 hxX (neg_mem hX.1.1 hxX) huX).symm
        _ = ALGSTR_0.add X.toAddMagma X.ZeroF u := by rw [rls_add_neg hX.1 hxX]
        _ = u := rls_zero_add hX.1 huX
    exact ((XBOOLE_0.sdiffSet_iff _ _ _).mp (hau ▸ huU)).2 (sub_cl (T := X.toTopStruct) hA a haA)


/-! ## Section 4: Interior, Closure, Circled/Convex Local Bases, and LSeg Addenda (Th 61–71) -/


private theorem sub_zero_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    a -ᶜ (∅ : TarskiSet.{u}) = a := by
  rw [XCMPLX_0.def8, XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero,
      XCMPLX_0.add_real ha zero_isReal, ARYTM_0.th11 ha zero_isReal rfl]

private theorem one_mul_real {a : TarskiSet.{u}} (ha : XREAL_0.isReal a) :
    FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_real one_isReal ha, ARYTM_0.mul_comm one_isReal ha, ARYTM_0.th19 ha one_isReal rfl]

private theorem two_eq_one_add_one : (XCMPLX_1.two : TarskiSet.{u}) = FUNCT_3.one +ᶜ FUNCT_3.one := by
  have h2n : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
    ORDINAL1.succ_isNatural one_isNatural
  have h2r : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
    NUMBERS.th19 _ ((ORDINAL1.def12 _).mp h2n)
  have h := XCMPLX_1.th11 (real_isComplex one_isReal)
  rw [XCMPLX_0.mul_comm (real_isComplex h2r) (real_isComplex one_isReal), one_mul_real h2r] at h
  exact h


/-- `RLTOPSP1:61` (`Th61`): `Int A + Int B ⊆ Int (A + B)`. -/
theorem th61 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) :
    RUSUB_4.setAdd X.toAddLoopStr (TOPS_1.Int X.toTopStruct A) (TOPS_1.Int X.toTopStruct B) ⊆
      TOPS_1.Int X.toTopStruct (RUSUB_4.setAdd X.toAddLoopStr A B) := by
  have hAB : RUSUB_4.setAdd X.toAddLoopStr A B ⊆ X.carrier := by
    intro z hz; obtain ⟨a, b, haX, hbX, _, _, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hz
    exact add_mem hX.1.1 haX hbX
  exact th36 hX hA hB hAB (fun _ h => h)

/-- `RLTOPSP1:62` (`Th62`): `Cl A + Cl B ⊆ Cl (A + B)`. -/
theorem th62 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {A B : TarskiSet.{u}} (hA : A ⊆ X.carrier) (hB : B ⊆ X.carrier) :
    RUSUB_4.setAdd X.toAddLoopStr (PRE_TOPC.Cl X.toTopStruct A) (PRE_TOPC.Cl X.toTopStruct B) ⊆
      PRE_TOPC.Cl X.toTopStruct (RUSUB_4.setAdd X.toAddLoopStr A B) := by
  intro z hz
  obtain ⟨a, b, haX, hbX, haCl, hbCl, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hz
  have hAB : RUSUB_4.setAdd X.toAddLoopStr A B ⊆ X.carrier := by
    intro w hw; obtain ⟨u, v, huX, hvX, _, _, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hw
    exact add_mem hX.1.1 huX hvX
  apply Classical.byContradiction; intro hnotCl
  let U := PRE_TOPC.compl X.toOneSorted (PRE_TOPC.Cl X.toTopStruct (RUSUB_4.setAdd X.toAddLoopStr A B))
  have hUs : U ⊆ X.carrier := fun w hw => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hw).1
  have hUo : PRE_TOPC.isOpen X.toTopStruct U := cl_isClosed hX.2.1 _
  have habU : ALGSTR_0.add X.toAddMagma a b ∈ U :=
    (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨add_mem hX.1.1 haX hbX, hnotCl⟩
  obtain ⟨W1, W2, hW1, hW2, hW12⟩ := th31 hX haX hbX (CONNSP_2.th3 hX.2.1 hUs hUo habU)
  -- a ∈ Cl A and Int W1 is an open neighborhood of a, so A meets Int W1
  have hmeet_of_cl : ∀ {S G p : TarskiSet.{u}}, S ⊆ X.carrier → p ∈ PRE_TOPC.Cl X.toTopStruct S →
      G ⊆ X.carrier → PRE_TOPC.isOpen X.toTopStruct G → p ∈ G → ∃ x, x ∈ S ∧ x ∈ G := by
    intro S G p hSs hpCl hGs hGo hpG
    apply Classical.byContradiction; intro hno
    have hSsub : S ⊆ PRE_TOPC.compl X.toOneSorted G := fun x hxS =>
      (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨hSs x hxS, fun hxG => hno ⟨x, hxS, hxG⟩⟩
    have hcompl_cl : PRE_TOPC.isClosed X.toTopStruct (PRE_TOPC.compl X.toOneSorted G) := by
      change PRE_TOPC.isOpen X.toTopStruct (PRE_TOPC.compl X.toOneSorted (PRE_TOPC.compl X.toOneSorted G))
      have heq : PRE_TOPC.compl X.toOneSorted (PRE_TOPC.compl X.toOneSorted G) = G := by
        apply TARSKI.th1; intro w; simp only [PRE_TOPC.compl, XBOOLE_0.sdiffSet_iff]
        exact ⟨fun ⟨hwX, hn⟩ => Classical.byContradiction fun h => hn ⟨hwX, h⟩,
               fun hw => ⟨hGs w hw, fun ⟨_, hn⟩ => hn hw⟩⟩
      rw [heq]; exact hGo
    have hClsub := TOPS_1.th5 (fun w hw => ((XBOOLE_0.sdiffSet_iff _ _ _).mp hw).1) hcompl_cl hSsub
    exact ((XBOOLE_0.sdiffSet_iff _ _ _).mp (hClsub p hpCl)).2 hpG
  have hIW1s : TOPS_1.Int X.toTopStruct W1 ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hW1.1) hW1.1
  have hIW2s : TOPS_1.Int X.toTopStruct W2 ⊆ X.carrier := XBOOLE_1.th1 (TOPS_1.th16 hW2.1) hW2.1
  obtain ⟨x, hxA, hxW1⟩ := hmeet_of_cl hA haCl hIW1s (TOPS_1.Int_isOpen hX.2.1 W1) hW1.2
  obtain ⟨y, hyB, hyW2⟩ := hmeet_of_cl hB hbCl hIW2s (TOPS_1.Int_isOpen hX.2.1 W2) hW2.2
  have hxyAB : ALGSTR_0.add X.toAddMagma x y ∈ RUSUB_4.setAdd X.toAddLoopStr A B :=
    th3 hX.1.1 (hA x hxA) (hB y hyB) hxA hyB
  have hxyU : ALGSTR_0.add X.toAddMagma x y ∈ U :=
    hW12 _ (th3 hX.1.1 (hA x hxA) (hB y hyB) (TOPS_1.th16 hW1.1 x hxW1) (TOPS_1.th16 hW2.1 y hyW2))
  exact ((XBOOLE_0.sdiffSet_iff _ _ _).mp hxyU).2 (sub_cl (T := X.toTopStruct) hAB _ hxyAB)

/-- `RLTOPSP1:Lm16` / Cluster registration: `Cl C` is convex when `C` is convex. -/
theorem cl_isConvex {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {C : TarskiSet.{u}} (hC : C ⊆ X.carrier) (hCc : CONVEX1.isConvex X.toRLSStruct C) :
    CONVEX1.isConvex X.toRLSStruct (PRE_TOPC.Cl X.toTopStruct C) := by
  intro u v r huX hvX hr hr0 hr1 huCl hvCl
  have h1mr : XREAL_0.isReal (FUNCT_3.one -ᶜ r) := XREAL_0.sub_isReal one_isReal hr
  have hr_ne : r ≠ (∅ : TarskiSet.{u}) := hr0.2.symm
  have h1mr_ne : (FUNCT_3.one -ᶜ r) ≠ (∅ : TarskiSet.{u}) := fun h =>
    hr1.2 (XCMPLX_1.th15 (real_isComplex one_isReal) (real_isComplex hr) h).symm
  have hCsub : RUSUB_4.setAdd X.toAddLoopStr
      (CONVEX1.setSmul X.toRLSStruct r C) (CONVEX1.setSmul X.toRLSStruct (FUNCT_3.one -ᶜ r) C) ⊆ C := by
    intro w hw
    obtain ⟨a, b, _, _, ha, hb, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hw
    obtain ⟨x, hxX, hxC, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 hr).mp ha
    obtain ⟨y, hyX, hyC, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 h1mr).mp hb
    exact hCc x y r hxX hyX hr hr0 hr1 hxC hyC
  have hru : smul X.toRLSStruct r u ∈ PRE_TOPC.Cl X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r C) := by
    rw [← th52 hX hC hr hr_ne]; exact th1 hX.1.1 huX hr huCl
  have h1v : smul X.toRLSStruct (FUNCT_3.one -ᶜ r) v ∈
      PRE_TOPC.Cl X.toTopStruct (CONVEX1.setSmul X.toRLSStruct (FUNCT_3.one -ᶜ r) C) := by
    rw [← th52 hX hC h1mr h1mr_ne]; exact th1 hX.1.1 hvX h1mr hvCl
  have hsum := th3 hX.1.1 (smul_mem hX.1.1 hr huX) (smul_mem hX.1.1 h1mr hvX) hru h1v
  exact PRE_TOPC.th19 hCsub _ (th62 hX (CONVEX1.setSmul_sub _ _ _) (CONVEX1.setSmul_sub _ _ _) _ hsum)

/-- `RLTOPSP1:Lm17` / Cluster registration: `Int C` is convex when `C` is convex. -/
theorem int_isConvex {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {C : TarskiSet.{u}} (hC : C ⊆ X.carrier) (hCc : CONVEX1.isConvex X.toRLSStruct C) :
    CONVEX1.isConvex X.toRLSStruct (TOPS_1.Int X.toTopStruct C) := by
  intro u v r huX hvX hr hr0 hr1 huI hvI
  have h1mr : XREAL_0.isReal (FUNCT_3.one -ᶜ r) := XREAL_0.sub_isReal one_isReal hr
  have hr_ne : r ≠ (∅ : TarskiSet.{u}) := hr0.2.symm
  have h1mr_ne : (FUNCT_3.one -ᶜ r) ≠ (∅ : TarskiSet.{u}) := fun h =>
    hr1.2 (XCMPLX_1.th15 (real_isComplex one_isReal) (real_isComplex hr) h).symm
  have hCsub : RUSUB_4.setAdd X.toAddLoopStr
      (CONVEX1.setSmul X.toRLSStruct r C) (CONVEX1.setSmul X.toRLSStruct (FUNCT_3.one -ᶜ r) C) ⊆ C := by
    intro w hw
    obtain ⟨a, b, _, _, ha, hb, rfl⟩ := (RUSUB_4.setAdd_mem hX.1.1).mp hw
    obtain ⟨x, hxX, hxC, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 hr).mp ha
    obtain ⟨y, hyX, hyC, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 h1mr).mp hb
    exact hCc x y r hxX hyX hr hr0 hr1 hxC hyC
  have hru : smul X.toRLSStruct r u ∈ TOPS_1.Int X.toTopStruct (CONVEX1.setSmul X.toRLSStruct r C) := by
    rw [← th51 hX hC hr hr_ne]; exact th1 hX.1.1 huX hr huI
  have h1v : smul X.toRLSStruct (FUNCT_3.one -ᶜ r) v ∈
      TOPS_1.Int X.toTopStruct (CONVEX1.setSmul X.toRLSStruct (FUNCT_3.one -ᶜ r) C) := by
    rw [← th51 hX hC h1mr h1mr_ne]; exact th1 hX.1.1 hvX h1mr hvI
  have hsum := th3 hX.1.1 (smul_mem hX.1.1 hr huX) (smul_mem hX.1.1 h1mr hvX) hru h1v
  exact th36 hX (CONVEX1.setSmul_sub _ _ _) (CONVEX1.setSmul_sub _ _ _) hC hCsub _ hsum

/-- `RLTOPSP1:Lm18` / Cluster registration: `Cl B` is circled when `B` is circled. -/
theorem cl_isCircled {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {B : TarskiSet.{u}} (hB : B ⊆ X.carrier) (hBc : isCircled X.toRLSStruct B) :
    isCircled X.toRLSStruct (PRE_TOPC.Cl X.toTopStruct B) := by
  intro r hr hr1 z hz
  by_cases hr0 : r = (∅ : TarskiSet.{u})
  · subst hr0
    by_cases hBe : B = (∅ : TarskiSet.{u})
    · subst hBe
      have hcl0 : PRE_TOPC.Cl X.toTopStruct (∅ : TarskiSet.{u}) = ∅ :=
        (PRE_TOPC.th22 XBOOLE_1.th2).1 (PRE_TOPC.emptySubset_isClosed hX.2.1)
      rw [hcl0] at hz
      obtain ⟨_, _, h, _⟩ := (CONVEX1.setSmul_mem hX.1.1 zero_isReal).mp hz
      exact False.elim ((XBOOLE_0.empty_iff _).mp h)
    · obtain ⟨v, hvX, _, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 zero_isReal).mp hz
      rw [rls_zero_smul hX.1 hvX]
      exact sub_cl (T := X.toTopStruct) hB X.ZeroF (th27 hX.1 hB hBe hBc)
  · rw [th52 hX hB hr hr0] at hz
    exact PRE_TOPC.th19 (hBc r hr hr1) z hz

/-- `RLTOPSP1:63` (`Th63`): if `B` is circled and `0.X ∈ Int B`, then `Int B` is circled. -/
theorem th63 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {B : TarskiSet.{u}} (hB : B ⊆ X.carrier) (hBc : isCircled X.toRLSStruct B)
    (h0Int : X.ZeroF ∈ TOPS_1.Int X.toTopStruct B) :
    isCircled X.toRLSStruct (TOPS_1.Int X.toTopStruct B) := by
  intro r hr hr1 z hz
  by_cases hr0 : r = (∅ : TarskiSet.{u})
  · subst hr0
    obtain ⟨v, hvX, _, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 zero_isReal).mp hz
    rw [rls_zero_smul hX.1 hvX]; exact h0Int
  · rw [th51 hX hB hr hr0] at hz
    exact TOPS_1.th19 (hBc r hr hr1) z hz

/-- `RLTOPSP1:Lm19` / Cluster registration: `Cl E` is bounded when `E` is bounded. -/
theorem cl_isBounded {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {E : TarskiSet.{u}} (_hE : E ⊆ X.carrier) (hEb : isBounded X E) :
    isBounded X (PRE_TOPC.Cl X.toTopStruct E) := by
  intro V hV
  obtain ⟨W, hW, hClW⟩ := th59 hX hV
  obtain ⟨s, hs, hsp, hsub⟩ := hEb W hW
  refine ⟨s, hs, hsp, fun t ht hgt => ?_⟩
  have ht0 : t ≠ (∅ : TarskiSet.{u}) := fun h =>
    (lt_trans_real zero_isReal hs ht hsp hgt).2 h.symm
  have h1 : PRE_TOPC.Cl X.toTopStruct E ⊆
      PRE_TOPC.Cl X.toTopStruct (CONVEX1.setSmul X.toRLSStruct t W) :=
    PRE_TOPC.th19 (hsub t ht hgt)
  rw [← th52 hX hW.1 ht ht0] at h1
  exact XBOOLE_1.th1 h1 (setSmul_mono hX.1.1 ht hClW)

private theorem cabs_mul_le_lt {a b r : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hr : XREAL_0.isReal r)
    (ha1 : COMPLEX1.cabs a ≤ᵉ FUNCT_3.one) (hbr : COMPLEX1.cabs b <ᵉ r) :
    COMPLEX1.cabs (a *ᶜ b) <ᵉ r := by
  rw [COMPLEX1.th65 (real_isComplex ha) (real_isComplex hb)]
  have hb_nn : (∅ : TarskiSet.{u}) ≤ᵉ COMPLEX1.cabs b := COMPLEX1.th46 (real_isComplex hb)
  have hca : XREAL_0.isReal (COMPLEX1.cabs a) := COMPLEX1.cabs_isReal a
  have hcb : XREAL_0.isReal (COMPLEX1.cabs b) := COMPLEX1.cabs_isReal b
  have hle : COMPLEX1.cabs a *ᶜ COMPLEX1.cabs b ≤ᵉ FUNCT_3.one *ᶜ COMPLEX1.cabs b :=
    XREAL_1.th64 hca one_isReal hcb ha1 hb_nn
  rw [one_mul_real hcb] at hle
  exact le_lt_trans_real (XREAL_0.mul_isReal hca hcb) hcb hr hle hbr

/-- `RLTOPSP1:Lm20`: union of `{a * V | |a| < r}` is a circled neighborhood of `0.X` inside `U`. -/
theorem lm20 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {U V r : TarskiSet.{u}}
    (hV : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF V)
    (hr : XREAL_0.isReal r) (hr0 : (∅ : TarskiSet.{u}) <ᵉ r)
    (hsub : ∀ s, XREAL_0.isReal s → COMPLEX1.cabs s <ᵉ r → CONVEX1.setSmul X.toRLSStruct s V ⊆ U) :
    let F := AXIOMS.sep (ZFMISC_1.bool X.carrier)
      (fun S => ∃ a, XREAL_0.isReal a ∧ COMPLEX1.cabs a <ᵉ r ∧ S = CONVEX1.setSmul X.toRLSStruct a V)
    CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF (TARSKI.union F) ∧
      isCircled X.toRLSStruct (TARSKI.union F) ∧ TARSKI.union F ⊆ U := by
  intro F
  have hFsub : TARSKI.union F ⊆ X.carrier := by
    intro z hz
    obtain ⟨S, hzS, hSF⟩ := (TARSKI.def4 F z).mp hz
    exact (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ S).mp hSF).1 z hzS
  have h2_real : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) := by
    rw [two_eq_one_add_one]; exact XREAL_0.add_isReal one_isReal one_isReal
  have h1_lt_2 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ XCMPLX_1.two := by
    rw [two_eq_one_add_one]; exact XREAL_1.th29 one_isReal one_isReal zero_lt_one
  have h0_lt_2 : (∅ : TarskiSet.{u}) <ᵉ XCMPLX_1.two :=
    lt_trans_real zero_isReal one_isReal h2_real zero_lt_one h1_lt_2
  let half_r := r /ᶜ XCMPLX_1.two
  have hhr : XREAL_0.isReal half_r := XREAL_0.div_isReal hr h2_real
  have hhr_pos : (∅ : TarskiSet.{u}) <ᵉ half_r := XREAL_1.th139 hr h2_real hr0 h0_lt_2
  have hhr_ne : half_r ≠ (∅ : TarskiSet.{u}) := hhr_pos.2.symm
  have hhr_lt_r : half_r <ᵉ r := XREAL_1.th216 hr hr0
  have hhr_abs : COMPLEX1.cabs half_r <ᵉ r := by
    rw [COMPLEX1.th43 hhr hhr_pos.1]; exact hhr_lt_r
  have hhrV_in_F : CONVEX1.setSmul X.toRLSStruct half_r V ∈ F :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (CONVEX1.setSmul_sub _ _ _), half_r, hhr, hhr_abs, rfl⟩
  have hhrV_sub : CONVEX1.setSmul X.toRLSStruct half_r V ⊆ TARSKI.union F :=
    fun z hz => (TARSKI.def4 F z).mpr ⟨_, hz, hhrV_in_F⟩
  have hhrV_nhd : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF
      (CONVEX1.setSmul X.toRLSStruct half_r V) := th55 hX hV hhr hhr_ne
  refine ⟨⟨hFsub, TOPS_1.th19 hhrV_sub X.ZeroF hhrV_nhd.2⟩, ?_, ?_⟩
  · -- circled
    intro s hs hs1 z hz
    obtain ⟨w, hwX, hwU, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 hs).mp hz
    obtain ⟨S, hwS, hSF⟩ := (TARSKI.def4 F w).mp hwU
    obtain ⟨a, ha, har, rfl⟩ := ((AXIOMS.sep_iff _ _ S).mp hSF).2
    obtain ⟨v, hvX, hvV, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 ha).mp hwS
    rw [← rls_smul_assoc hX.1 hs ha hvX]
    have hsar : COMPLEX1.cabs (s *ᶜ a) <ᵉ r := cabs_mul_le_lt hs ha hr hs1 har
    have hsaV_F : CONVEX1.setSmul X.toRLSStruct (s *ᶜ a) V ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr
        ⟨(ZFMISC_1.def1 _ _).mpr (CONVEX1.setSmul_sub _ _ _), s *ᶜ a, XREAL_0.mul_isReal hs ha, hsar, rfl⟩
    exact (TARSKI.def4 F _).mpr ⟨_, th1 hX.1.1 hvX (XREAL_0.mul_isReal hs ha) hvV, hsaV_F⟩
  · -- union F ⊆ U
    intro z hz
    obtain ⟨S, hzS, hSF⟩ := (TARSKI.def4 F z).mp hz
    obtain ⟨a, ha, har, rfl⟩ := ((AXIOMS.sep_iff _ _ S).mp hSF).2
    exact hsub a ha har z hzS

/-- `RLTOPSP1:64` (`Th64`): every neighborhood of `0.X` contains a circled neighborhood of `0.X`. -/
theorem th64 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {U : TarskiSet.{u}} (hU : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF U) :
    ∃ W, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W ∧
      isCircled X.toRLSStruct W ∧ W ⊆ U := by
  have h00 : smul X.toRLSStruct (∅ : TarskiSet.{u}) X.ZeroF = X.ZeroF :=
    rls_smul_zero hX.1 zero_isReal
  have hU' : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct (smul X.toRLSStruct (∅ : TarskiSet.{u}) X.ZeroF) U := by
    rwa [h00]
  obtain ⟨r, V, hr, hr0, hV, hsub⟩ := th32 hX zero_isReal (zero_mem hX.1.1) hU'
  have hsub' : ∀ s, XREAL_0.isReal s → COMPLEX1.cabs s <ᵉ r → CONVEX1.setSmul X.toRLSStruct s V ⊆ U := by
    intro s hs hsr
    have hsm0 : s -ᶜ (∅ : TarskiSet.{u}) = s := sub_zero_real hs
    exact hsub s hs (hsm0.symm ▸ hsr)
  have h20 := lm20 hX hV hr hr0 hsub'
  exact ⟨_, h20.1, h20.2.1, h20.2.2⟩

/-- `RLTOPSP1:65` (`Th65`): every convex neighborhood of `0.X` contains a circled convex neighborhood of `0.X`. -/
theorem th65 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X)
    {U : TarskiSet.{u}} (hU : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF U)
    (hUc : CONVEX1.isConvex X.toRLSStruct U) :
    ∃ W, CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W ∧
      isCircled X.toRLSStruct W ∧ CONVEX1.isConvex X.toRLSStruct W ∧ W ⊆ U := by
  -- A = ⋂ { a * U | |a| = 1 } = U ∩ (-U) is circled? Wait: in a real vector space, |a| = 1 iff a = 1 or a = -1!
  -- And for convex U containing 0.X: if x ∈ U ∩ (-U) and |r| ≤ 1, then r * x is a convex combination of x, -x, and 0.X!
  -- Even simpler: let W = U ∩ (-U)!
  -- Check:
  -- 1. U ∩ (-U) ⊆ U.
  -- 2. U is a neighborhood of 0.X and -U = (-1)*U is a neighborhood of 0.X (by th55), so U ∩ (-U) is a neighborhood of 0.X!
  -- 3. U is convex and -U = (-1)*U is convex (by th21), so U ∩ (-U) is convex (by CONVEX1.isConvex_inter)!
  -- 4. U ∩ (-U) is circled: for |r| ≤ 1 and x ∈ U ∩ (-U):
  --    If r = 0: 0 * x = 0.X ∈ U ∩ (-U).
  --    If 0 < r ≤ 1: r * x = r * x + (1 - r) * 0.X ∈ U (since x, 0.X ∈ U and U convex), and similarly -r*x = r*(-x) + (1-r)*0.X ∈ U, so r*x ∈ U ∩ (-U).
  --    If -1 ≤ r < 0: 0 < -r ≤ 1, and r * x = (-r) * (-x) ∈ U ∩ (-U)!
  have hneg1_ne : (-ᶜ (FUNCT_3.one : TarskiSet.{u})) ≠ (∅ : TarskiSet.{u}) :=
    XCMPLX_0.neg_nonzero (real_isComplex one_isReal) zero_ne_one.symm
  let negU := CONVEX1.setSmul X.toRLSStruct (-ᶜ FUNCT_3.one) U
  have hnegU_nhd : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF negU :=
    th55 hX hU neg_one_isReal hneg1_ne
  have hnegU_cvx : CONVEX1.isConvex X.toRLSStruct negU := by
    intro u v r _ _ hr hr0 hr1 hu hv
    obtain ⟨x, hxX, hxU, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 neg_one_isReal).mp hu
    obtain ⟨y, hyX, hyU, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 neg_one_isReal).mp hv
    have h1mr : XREAL_0.isReal (FUNCT_3.one -ᶜ r) := XREAL_0.sub_isReal one_isReal hr
    have hxy := hUc x y r hxX hyX hr hr0 hr1 hxU hyU
    have heq : ALGSTR_0.add X.toAddMagma (smul X.toRLSStruct r (smul X.toRLSStruct (-ᶜ FUNCT_3.one) x))
        (smul X.toRLSStruct (FUNCT_3.one -ᶜ r) (smul X.toRLSStruct (-ᶜ FUNCT_3.one) y)) =
        smul X.toRLSStruct (-ᶜ FUNCT_3.one)
          (ALGSTR_0.add X.toAddMagma (smul X.toRLSStruct r x) (smul X.toRLSStruct (FUNCT_3.one -ᶜ r) y)) := by
      rw [← rls_smul_assoc hX.1 hr neg_one_isReal hxX,
          XCMPLX_0.mul_comm (real_isComplex hr) (real_isComplex neg_one_isReal),
          rls_smul_assoc hX.1 neg_one_isReal hr hxX,
          ← rls_smul_assoc hX.1 h1mr neg_one_isReal hyX,
          XCMPLX_0.mul_comm (real_isComplex h1mr) (real_isComplex neg_one_isReal),
          rls_smul_assoc hX.1 neg_one_isReal h1mr hyX,
          ← hX.1.2.2.2.2.2.1 (-ᶜ FUNCT_3.one) (smul X.toRLSStruct r x) (smul X.toRLSStruct (FUNCT_3.one -ᶜ r) y)
            neg_one_isReal (isElem_of_mem (smul_mem hX.1.1 hr hxX)) (isElem_of_mem (smul_mem hX.1.1 h1mr hyX))]
    rw [heq]
    exact th1 hX.1.1 (add_mem hX.1.1 (smul_mem hX.1.1 hr hxX) (smul_mem hX.1.1 h1mr hyX)) neg_one_isReal hxy
  let W := U ∩ negU
  have hWs : W ⊆ X.carrier := fun z hz => hU.1 z ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hW_nhd : CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W :=
    (CONNSP_2.th2 hX.2.1 hU.1 hnegU_nhd.1).mp ⟨hU, hnegU_nhd⟩
  have hW_cvx : CONVEX1.isConvex X.toRLSStruct W := CONVEX1.isConvex_inter hUc hnegU_cvx
  have h0W : X.ZeroF ∈ W := CONNSP_2.th4 hW_nhd
  have hW_sym : isSymmetric X.toRLSStruct W := by
    apply TARSKI.th1; intro z
    constructor
    · intro hzW
      obtain ⟨hzU, hznegU⟩ := (XBOOLE_0.def4 U negU z).mp hzW
      have hzX := hU.1 z hzU
      obtain ⟨y, hyX, hyU, hyz⟩ := (setNeg_mem hX.1).mp hznegU
      have hnegz : ALGSTR_0.neg X.toAddLoopStr z = y := by
        rw [hyz]; exact RLVECT_1.th17 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (isElem_of_mem hyX)
      exact (setNeg_mem hX.1).mpr
        ⟨y, hyX, (XBOOLE_0.def4 U negU y).mpr ⟨hyU, (setNeg_mem hX.1).mpr ⟨z, hzX, hzU, hnegz.symm⟩⟩, hyz⟩
    · intro hznegW
      obtain ⟨x, hxX, hxW, rfl⟩ := (setNeg_mem hX.1).mp hznegW
      obtain ⟨hxU, hxnegU⟩ := (XBOOLE_0.def4 U negU x).mp hxW
      obtain ⟨y, hyX, hyU, hyx⟩ := (setNeg_mem hX.1).mp hxnegU
      have hnegx : ALGSTR_0.neg X.toAddLoopStr x = y := by
        rw [hyx]; exact RLVECT_1.th17 hX.1.2.2.1 hX.1.2.2.2.1 hX.1.2.2.2.2.1 (isElem_of_mem hyX)
      exact (XBOOLE_0.def4 U negU _).mpr ⟨hnegx ▸ hyU, (setNeg_mem hX.1).mpr ⟨x, hxX, hxU, rfl⟩⟩
  have hW_circ : isCircled X.toRLSStruct W := by
    intro r hr hr1 z hz
    obtain ⟨x, hxX, hxW, rfl⟩ := (CONVEX1.setSmul_mem hX.1.1 hr).mp hz
    have hpos_case : ∀ s, XREAL_0.isReal s → (∅ : TarskiSet.{u}) ≤ᵉ s → s ≤ᵉ FUNCT_3.one →
        ∀ y, y ∈ X.carrier → y ∈ W → smul X.toRLSStruct s y ∈ W := by
      intro s hs hs0 hs1 y hyX hyW
      by_cases hse0 : s = (∅ : TarskiSet.{u})
      · subst hse0; rw [rls_zero_smul hX.1 hyX]; exact h0W
      · by_cases hse1 : s = FUNCT_3.one
        · subst hse1; rw [rls_one_smul hX.1 hyX]; exact hyW
        · have hs_gt0 : (∅ : TarskiSet.{u}) <ᵉ s := ⟨hs0, fun h => hse0 h.symm⟩
          have hs_lt1 : s <ᵉ FUNCT_3.one := ⟨hs1, hse1⟩
          have h1ms : XREAL_0.isReal (FUNCT_3.one -ᶜ s) := XREAL_0.sub_isReal one_isReal hs
          have hcomb : ALGSTR_0.add X.toAddMagma (smul X.toRLSStruct s y)
              (smul X.toRLSStruct (FUNCT_3.one -ᶜ s) X.ZeroF) ∈ W :=
            hW_cvx y X.ZeroF s hyX (zero_mem hX.1.1) hs hs_gt0 hs_lt1 hyW h0W
          rwa [rls_smul_zero hX.1 h1ms, rls_add_zero hX.1 (smul_mem hX.1.1 hs hyX)] at hcomb
    rcases XXREAL_0.le_connected (real_isExtReal zero_isReal) (real_isExtReal hr) with hr0 | hr0
    · have hrle1 : r ≤ᵉ FUNCT_3.one := by rwa [COMPLEX1.th43 hr hr0] at hr1
      exact hpos_case r hr hr0 hrle1 x hxX hxW
    · have hnegr : XREAL_0.isReal (-ᶜ r) := XREAL_0.neg_isReal hr
      have hnegr0 : (∅ : TarskiSet.{u}) ≤ᵉ (-ᶜ r) := by
        by_cases hre0 : r = (∅ : TarskiSet.{u})
        · subst hre0
          rw [XCMPLX_0.neg_real zero_isReal, ARYTM_0.opp_zero]
          exact XXREAL_0.le_refl (real_isExtReal zero_isReal)
        · exact ((XREAL_1.th58 hr).mp ⟨hr0, hre0⟩).1
      have hnegr_le1 : (-ᶜ r) ≤ᵉ FUNCT_3.one := by
        rw [← COMPLEX1.th52 (real_isComplex hr)] at hr1
        rwa [COMPLEX1.th43 hnegr hnegr0] at hr1
      have hnegxW : ALGSTR_0.neg X.toAddLoopStr x ∈ W := th25 hX.1 hW_sym hxX hxW
      have hstep := hpos_case (-ᶜ r) hnegr hnegr0 hnegr_le1 (ALGSTR_0.neg X.toAddLoopStr x) (neg_mem hX.1.1 hxX) hnegxW
      have heq : smul X.toRLSStruct (-ᶜ r) (ALGSTR_0.neg X.toAddLoopStr x) = smul X.toRLSStruct r x := by
        rw [rls_neg_eq hX.1 hxX, ← rls_smul_assoc hX.1 hnegr neg_one_isReal hxX]
        rw [XCMPLX_1.th174 (real_isComplex hr) (real_isComplex neg_one_isReal),
            XCMPLX_0.mul_comm (real_isComplex hr) (real_isComplex neg_one_isReal),
            XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex hr),
            XCMPLX_0.neg_involutive (real_isComplex (XREAL_0.mul_isReal one_isReal hr)),
            one_mul_real hr]
      rwa [heq] at hstep
  exact ⟨W, hW_nhd, hW_circ, hW_cvx, fun z hz => ((XBOOLE_0.def4 U negU z).mp hz).1⟩

/-- `RLTOPSP1:66` (`Th66`): every `LinearTopSpace` has a circled-membered `local_base`. -/
theorem th66 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X) :
    ∃ P, isLocalBase X P ∧ isCircledMembered X.toRLSStruct P := by
  let P := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun W => CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W ∧ isCircled X.toRLSStruct W)
  refine ⟨P, ⟨fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1, fun A hA h0Int => ?_⟩,
    fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.2⟩
  obtain ⟨W, hWnhd, hWc, hWA⟩ := th64 hX ⟨hA, h0Int⟩
  exact ⟨W, hWnhd.1, (AXIOMS.sep_iff _ _ W).mpr ⟨(ZFMISC_1.def1 _ _).mpr hWnhd.1, hWnhd, hWc⟩, hWnhd.2, hWA⟩

/-- `RLTOPSP1:67` (`Th67`): every locally-convex `LinearTopSpace` has a circled-membered and convex-membered `local_base`. -/
theorem th67 {X : RLTopStruct.{u}} (hX : isLinearTopSpace X) (hlc : isLocallyConvex X) :
    ∃ P, isLocalBase X P ∧ isConvexMembered X.toRLSStruct P ∧ isCircledMembered X.toRLSStruct P := by
  obtain ⟨B, hB, hBcvx⟩ := hlc
  let P := AXIOMS.sep (ZFMISC_1.bool X.carrier)
    (fun W => CONNSP_2.isNeighborhoodOfPoint X.toTopStruct X.ZeroF W ∧
      isCircled X.toRLSStruct W ∧ CONVEX1.isConvex X.toRLSStruct W)
  refine ⟨P, ⟨fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1, fun A hA h0Int => ?_⟩,
    fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.2.2,
    fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.2.1⟩
  obtain ⟨U, hUs, hUB, h0U, hUA⟩ := hB.2 A hA h0Int
  obtain ⟨W, hWnhd, hWcirc, hWcvx, hWU⟩ := th65 hX ⟨hUs, h0U⟩ (hBcvx U hUB)
  exact ⟨W, hWnhd.1,
    (AXIOMS.sep_iff _ _ W).mpr ⟨(ZFMISC_1.def1 _ _).mpr hWnhd.1, hWnhd, hWcirc, hWcvx⟩,
    hWnhd.2, XBOOLE_1.th1 hWU hUA⟩

/-! ## Addenda: Line Segments `LSeg` (Th 68–71) -/

/-- `RLTOPSP1:68` (`Th68`): `v ∈ LSeg(v, w)`. -/
theorem th68 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v w : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier) :
    v ∈ LSeg V v w := by
  rw [LSeg_mem hV.1 hv hw]
  refine ⟨(∅ : TarskiSet.{u}), zero_isReal, XXREAL_0.le_refl (real_isExtReal zero_isReal), zero_le_one, ?_⟩
  rw [sub_zero_real one_isReal, rls_one_smul hV hv, rls_zero_smul hV hw, rls_add_zero hV hv]

/-- `RLTOPSP1:69` (`Th69`): `(1 / 2) * (v + w) ∈ LSeg(v, w)`. -/
theorem th69 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v w : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier) :
    smul V (FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)) (ALGSTR_0.add V.toAddMagma v w) ∈ LSeg V v w := by
  have h2r : XREAL_0.isReal (FUNCT_3.one +ᶜ FUNCT_3.one) := XREAL_0.add_isReal one_isReal one_isReal
  have h1_lt_2 : (FUNCT_3.one : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
    XREAL_1.th29 one_isReal one_isReal zero_lt_one
  have h0_lt_2 : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one +ᶜ FUNCT_3.one) :=
    lt_trans_real zero_isReal one_isReal h2r zero_lt_one h1_lt_2
  let half := FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one)
  have hhr : XREAL_0.isReal half := XREAL_0.div_isReal one_isReal h2r
  have hhr0 : (∅ : TarskiSet.{u}) ≤ᵉ half := (XREAL_1.th139 one_isReal h2r zero_lt_one h0_lt_2).1
  have hhr1 : half ≤ᵉ FUNCT_3.one := by
    have h := (XREAL_1.th216 one_isReal zero_lt_one).1
    rwa [two_eq_one_add_one] at h
  have h1mh : FUNCT_3.one -ᶜ half = half := by
    have h2ne : (FUNCT_3.one +ᶜ FUNCT_3.one : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := h0_lt_2.2.symm
    have hsum : half +ᶜ half = FUNCT_3.one := by
      change FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) +ᶜ FUNCT_3.one /ᶜ (FUNCT_3.one +ᶜ FUNCT_3.one) = FUNCT_3.one
      rw [XCMPLX_1.th62 (real_isComplex one_isReal) (real_isComplex one_isReal) (real_isComplex h2r)]
      exact XCMPLX_1.th60 (real_isComplex h2r) h2ne
    rw [← hsum]; exact (XCMPLX_1.th26 (real_isComplex hhr) (real_isComplex hhr)).symm
  rw [LSeg_mem hV.1 hv hw]
  refine ⟨half, hhr, hhr0, hhr1, ?_⟩
  rw [h1mh]
  exact hV.2.2.2.2.2.1 half v w hhr (isElem_of_mem hv) (isElem_of_mem hw)

/-- `RLTOPSP1:70` (`Th70`): `LSeg(v, v) = {v}`. -/
theorem th70 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v : TarskiSet.{u}} (hv : v ∈ V.carrier) :
    LSeg V v v = TARSKI.singleton v := by
  apply TARSKI.th1; intro z
  rw [LSeg_mem hV.1 hv hv, TARSKI.def1]
  constructor
  · rintro ⟨r, hr, _, _, rfl⟩
    rw [← hV.2.2.2.2.2.2.1 (FUNCT_3.one -ᶜ r) r v (XREAL_0.sub_isReal one_isReal hr) hr (isElem_of_mem hv),
        ← XCMPLX_1.th27 (real_isComplex one_isReal) (real_isComplex hr), rls_one_smul hV hv]
  · rintro rfl
    exact (LSeg_mem hV.1 hv hv).mp (th68 hV hv hv)

/-- `RLTOPSP1:71` (`Th71`): `0.V ∈ LSeg(v, w) → ∃ r, v = r * w ∨ w = r * v`. -/
theorem th71 {V : RLSStruct.{u}} (hV : isRealLinearSpace V)
    {v w : TarskiSet.{u}} (hv : v ∈ V.carrier) (hw : w ∈ V.carrier)
    (h0 : V.ZeroF ∈ LSeg V v w) :
    ∃ r, XREAL_0.isReal r ∧ (v = smul V r w ∨ w = smul V r v) := by
  obtain ⟨r, hr, _, _, heq⟩ := (LSeg_mem hV.1 hv hw).mp h0
  have h1mr : XREAL_0.isReal (FUNCT_3.one -ᶜ r) := XREAL_0.sub_isReal one_isReal hr
  by_cases hr0 : r = (∅ : TarskiSet.{u})
  · subst hr0
    rw [sub_zero_real one_isReal, rls_one_smul hV hv, rls_zero_smul hV hw, rls_add_zero hV hv] at heq
    exact ⟨∅, zero_isReal, Or.inl (heq.symm.trans (rls_zero_smul hV hw).symm)⟩
  · -- w = (-(1 - r) / r) * v
    have hinv := XREAL_0.inv_isReal hr
    have hcoeff : XREAL_0.isReal (-ᶜ (FUNCT_3.one -ᶜ r) *ᶜ r⁻¹ᶜ) :=
      XREAL_0.mul_isReal (XREAL_0.neg_isReal h1mr) hinv
    refine ⟨-ᶜ (FUNCT_3.one -ᶜ r) *ᶜ r⁻¹ᶜ, hcoeff, Or.inr ?_⟩
    have hneg_rw : smul V r w = ALGSTR_0.neg V.toAddLoopStr (smul V (FUNCT_3.one -ᶜ r) v) := by
      have hsum : ALGSTR_0.add V.toAddMagma (smul V r w) (smul V (FUNCT_3.one -ᶜ r) v) = V.ZeroF := by
        rw [rls_add_comm hV (smul_mem hV.1 hr hw) (smul_mem hV.1 h1mr hv)]; exact heq.symm
      exact RLVECT_1.th6 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1
        (isElem_of_mem (smul_mem hV.1 hr hw)) (isElem_of_mem (smul_mem hV.1 h1mr hv)) hsum
    have hneg_eq : ALGSTR_0.neg V.toAddLoopStr (smul V (FUNCT_3.one -ᶜ r) v) =
        smul V (-ᶜ (FUNCT_3.one -ᶜ r)) v := by
      rw [rls_neg_eq hV (smul_mem hV.1 h1mr hv), ← rls_smul_assoc hV neg_one_isReal h1mr hv,
          XCMPLX_1.th174 (real_isComplex one_isReal) (real_isComplex h1mr), one_mul_real h1mr]
    calc w = smul V FUNCT_3.one w := (rls_one_smul hV hw).symm
      _ = smul V (r⁻¹ᶜ *ᶜ r) w := by rw [inv_mul_one hr hr0]
      _ = smul V (r⁻¹ᶜ) (smul V r w) := rls_smul_assoc hV hinv hr hw
      _ = smul V (r⁻¹ᶜ) (smul V (-ᶜ (FUNCT_3.one -ᶜ r)) v) := by rw [hneg_rw, hneg_eq]
      _ = smul V (r⁻¹ᶜ *ᶜ (-ᶜ (FUNCT_3.one -ᶜ r))) v := (rls_smul_assoc hV hinv (XREAL_0.neg_isReal h1mr) hv).symm
      _ = smul V (-ᶜ (FUNCT_3.one -ᶜ r) *ᶜ r⁻¹ᶜ) v := by
          rw [XCMPLX_0.mul_comm (real_isComplex hinv) (real_isComplex (XREAL_0.neg_isReal h1mr))]

end RLTOPSP1
