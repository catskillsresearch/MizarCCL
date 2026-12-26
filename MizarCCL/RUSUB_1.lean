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
public import MizarCCL.NUMBERS
public import MizarCCL.XREAL_0
public import MizarCCL.BINOP_1
public import MizarCCL.REALSET1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.BHSP_1

@[expose] public section

/-!
# Mizar RUSUB_1 — Subspaces and Cosets of Subspaces in Real Unitary Space

Faithful translation of Mizar MML article RUSUB_1 (Noboru Endou, Takashi Mitsuishi,
and Yasunari Shidama, 2002).
Covers all definitions (Def1–Def5), registrations, and all 43 active theorems:
- Subspaces of RealUnitarySpace (Def1, Th2–Th3, Th6–Th7, Th9–Th11, Th14–Th22,
  Th24–Th25, Th29).
- Zero subspace (0).V (Def2, Th30–Th31) and full subspace (Omega).V (Def3).
- Cosets v + W and Coset of W (Def4–Def5, Th36–Th37, Th39–Th41, Th43–Th46,
  Th48–Th50, Th52–Th53, Th55, Th57, Th59–Th63, Th72).
-/

namespace RUSUB_1

open TarskiSet
open scoped XBOOLE_0

private theorem real_nonempty : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL := NUMBERS.th19 ∅ ORDINAL1.empty_isNatural
  rw [h] at h0
  exact (XBOOLE_0.empty_iff _).mp h0

/-! ## Subspace definition and scalar restriction (Def1) -/

/-- Mizar RUSUB_1:def 1: W is a Subspace of a RealUnitarySpace V. -/
def isSubspace (W V : BHSP_1.UNITSTR.{u}) : Prop :=
  RLSUB_1.isSubspace W.toRLSStruct V.toRLSStruct ∧
  W.scalar = REALSET1.restrictBinOp V.scalar W.carrier

theorem restrictScalar_isFunctionOf {V : BHSP_1.UNITSTR.{u}} {W : TarskiSet.{u}}
    (hWV : W ⊆ V.carrier) :
    FUNCT_2.isFunctionOf (REALSET1.restrictBinOp V.scalar W)
      (ZFMISC_1.product W W) NUMBERS.REAL := by
  have hfn : FUNCT_1.isFunction (REALSET1.restrictBinOp V.scalar W) :=
    FUNCT_1.restrict_isFunction V.scalar_isFunctionOf.1.1
  have hdomV : RELAT_1.dom V.scalar = ZFMISC_1.product V.carrier V.carrier :=
    V.scalar_isFunctionOf.2.1 real_nonempty
  have hsubWW : ZFMISC_1.product W W ⊆ RELAT_1.dom V.scalar := by
    rw [hdomV]; intro p hp
    rcases (ZFMISC_1.def2 W W p).mp hp with ⟨a, b, ha, hb, rfl⟩
    exact (ZFMISC_1.th87).mpr ⟨hWV a ha, hWV b hb⟩
  have hdom : RELAT_1.dom (REALSET1.restrictBinOp V.scalar W) = ZFMISC_1.product W W := by
    unfold REALSET1.restrictBinOp
    rw [RELAT_1.th61, XBOOLE_0.inter_comm, XBOOLE_1.th28 hsubWW]
  have hrng : RELAT_1.rng (REALSET1.restrictBinOp V.scalar W) ⊆ NUMBERS.REAL := by
    intro y hy
    rcases (RELAT_1.rng_iff _ y).mp hy with ⟨p, hp⟩
    have hpV : TARSKI.pair p y ∈ V.scalar := RELAT_1.th59 _ hp
    exact ((ZFMISC_1.th87).mp (V.scalar_isFunctionOf.1.2 _ hpV)).2
  exact FUNCT_2.functionOf_of hfn hdom hrng

theorem inner_eq_of_subspace {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V)
    {x y : TarskiSet.{u}} (hx : x ∈ W.carrier) (hy : y ∈ W.carrier) :
    BHSP_1.inner W x y = BHSP_1.inner V x y := by
  unfold BHSP_1.inner BINOP_1.apply2
  rw [hsub.2]
  have hp : TARSKI.pair x y ∈ ZFMISC_1.product W.carrier W.carrier :=
    (ZFMISC_1.th87).mpr ⟨hx, hy⟩
  exact FUNCT_1.th49 V.scalar_isFunctionOf.1.1.2 hp

/-- Registration: Every Subspace W of a RealUnitarySpace V is itself a RealUnitarySpace. -/
theorem isSubspace_isRealUnitarySpace {V W : BHSP_1.UNITSTR.{u}}
    (hV : BHSP_1.isRealUnitarySpace V) (hsub : isSubspace W V) :
    BHSP_1.isRealUnitarySpace W := by
  refine ⟨fun x y z a hx hy hz ha => ?_, hsub.1.1⟩
  have hWV : W.carrier ⊆ V.carrier := hsub.1.2.1
  have hxV : x ∈ V.carrier := hWV x hx
  have hyV : y ∈ V.carrier := hWV y hy
  have hzV : z ∈ V.carrier := hWV z hz
  have hadd_eq : ALGSTR_0.add W.toAddMagma x y = ALGSTR_0.add V.toAddMagma x y :=
    RLSUB_1.th13 hsub.1 (SUBSET_1.isElement_of hx) (SUBSET_1.isElement_of hy)
  have hsmul_eq : RLVECT_1.smul W.toRLSStruct a x = RLVECT_1.smul V.toRLSStruct a x :=
    RLSUB_1.th14 hsub.1 ha (SUBSET_1.isElement_of hx)
  have hadd_mem : ALGSTR_0.add W.toAddMagma x y ∈ W.carrier :=
    hadd_eq.symm ▸ RLSUB_1.th20 hsub.1 hx hy
  have hsmul_mem : RLVECT_1.smul W.toRLSStruct a x ∈ W.carrier :=
    hsmul_eq.symm ▸ RLSUB_1.th21 hsub.1 ha hx
  have hzero_eq : W.ZeroF = V.ZeroF := hsub.1.2.2.1
  have ⟨h1, h2, h3, h4, h5⟩ := hV.1 x y z a hxV hyV hzV ha
  rw [inner_eq_of_subspace hsub hx hx, inner_eq_of_subspace hsub hx hy,
      inner_eq_of_subspace hsub hy hx, inner_eq_of_subspace hsub hadd_mem hz,
      inner_eq_of_subspace hsub hx hz, inner_eq_of_subspace hsub hy hz,
      inner_eq_of_subspace hsub hsmul_mem hy, hadd_eq, hsmul_eq, hzero_eq]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Construct a strict Subspace of V from a nonempty linearly-closed subset V1 ⊆ V.carrier. -/
noncomputable def mkSubspace {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {V1 : TarskiSet.{u}} (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ (∅ : TarskiSet.{u}))
    (hlc : RLSUB_1.isLinearlyClosed V.toRLSStruct V1) : BHSP_1.UNITSTR.{u} where
  toRLSStruct := RLSUB_1.mkSubspace hV.2 hsub hne hlc
  scalar := REALSET1.restrictBinOp V.scalar V1
  scalar_isFunctionOf := restrictScalar_isFunctionOf hsub

theorem mkSubspace_isSubspace {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {V1 : TarskiSet.{u}} (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ (∅ : TarskiSet.{u}))
    (hlc : RLSUB_1.isLinearlyClosed V.toRLSStruct V1) :
    isSubspace (mkSubspace hV hsub hne hlc) V ∧
    BHSP_1.isRealUnitarySpace (mkSubspace hV hsub hne hlc) ∧
    (mkSubspace hV hsub hne hlc).carrier = V1 := by
  have hsub_rls : RLSUB_1.isSubspace (mkSubspace hV hsub hne hlc).toRLSStruct V.toRLSStruct :=
    RLSUB_1.th24 hV.2 hsub hne hlc
  have hsubW : isSubspace (mkSubspace hV hsub hne hlc) V := ⟨hsub_rls, rfl⟩
  exact ⟨hsubW, isSubspace_isRealUnitarySpace hV hsubW, rfl⟩

/-! ## Subspace properties (Th2–Th3, Th6–Th7, Th9–Th11, Th14–Th25, Th29) -/

/-- Mizar RUSUB_1:2: x ∈ W → x ∈ V. -/
theorem th2 {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V) {x : TarskiSet.{u}}
    (hx : x ∈ W.carrier) : x ∈ V.carrier :=
  hsub.1.2.1 x hx

/-- Mizar RUSUB_1:3: Every VECTOR of W is a VECTOR of V. -/
theorem th3 {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V) {w : TarskiSet.{u}}
    (hw : RLVECT_1.VECTOR W.toRLSStruct w) : RLVECT_1.VECTOR V.toRLSStruct w :=
  RLSUB_1.th10 hsub.1 hw

/-- Mizar RUSUB_1:6: Addition in W agrees with addition in V. -/
theorem th6 {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V)
    {v u : TarskiSet.{u}} (hv : v ∈ W.carrier) (hu : u ∈ W.carrier) :
    ALGSTR_0.add W.toAddMagma v u = ALGSTR_0.add V.toAddMagma v u :=
  RLSUB_1.th13 hsub.1 (SUBSET_1.isElement_of hv) (SUBSET_1.isElement_of hu)

/-- Mizar RUSUB_1:7: Scalar multiplication in W agrees with V. -/
theorem th7 {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : v ∈ W.carrier) :
    RLVECT_1.smul W.toRLSStruct a v = RLVECT_1.smul V.toRLSStruct a v :=
  RLSUB_1.th14 hsub.1 ha (SUBSET_1.isElement_of hv)

/-- Mizar RUSUB_1:9: Negation in W agrees with V. -/
theorem th9 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v : TarskiSet.{u}} (hv : v ∈ W.carrier) :
    ALGSTR_0.neg W.toAddLoopStr v = ALGSTR_0.neg V.toAddLoopStr v :=
  (RLSUB_1.th15 hV.2 hsub.1 (SUBSET_1.isElement_of hv)).symm

/-- Mizar RUSUB_1:10: Subtraction in W agrees with V. -/
theorem th10 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v u : TarskiSet.{u}} (hv : v ∈ W.carrier) (hu : u ∈ W.carrier) :
    ALGSTR_0.sub W.toAddLoopStr v u = ALGSTR_0.sub V.toAddLoopStr v u :=
  RLSUB_1.th16 hV.2 hsub.1 (SUBSET_1.isElement_of hv) (SUBSET_1.isElement_of hu)

/-- Mizar RUSUB_1:11: 0.V ∈ W. -/
theorem th11 {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V) :
    V.ZeroF ∈ W.carrier :=
  RLSUB_1.th17 hsub.1

/-- Mizar RUSUB_1:14: W is closed under addition. -/
theorem th14 {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V)
    {u v : TarskiSet.{u}} (hu : u ∈ W.carrier) (hv : v ∈ W.carrier) :
    ALGSTR_0.add V.toAddMagma u v ∈ W.carrier :=
  RLSUB_1.th20 hsub.1 hu hv

/-- Mizar RUSUB_1:15: W is closed under scalar multiplication. -/
theorem th15 {V W : BHSP_1.UNITSTR.{u}} (hsub : isSubspace W V)
    {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hv : v ∈ W.carrier) :
    RLVECT_1.smul V.toRLSStruct a v ∈ W.carrier :=
  RLSUB_1.th21 hsub.1 ha hv

/-- Mizar RUSUB_1:16: W is closed under negation. -/
theorem th16 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v : TarskiSet.{u}} (hv : v ∈ W.carrier) :
    ALGSTR_0.neg V.toAddLoopStr v ∈ W.carrier :=
  RLSUB_1.th22 hV.2 hsub.1 hv

/-- Mizar RUSUB_1:17: W is closed under subtraction. -/
theorem th17 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {u v : TarskiSet.{u}} (hu : u ∈ W.carrier) (hv : v ∈ W.carrier) :
    ALGSTR_0.sub V.toAddLoopStr u v ∈ W.carrier :=
  RLSUB_1.th23 hV.2 hsub.1 hu hv

/-- Mizar RUSUB_1:18: Constructing a Subspace from restricted operations. -/
theorem th18 {V W : BHSP_1.UNITSTR.{u}}
    (hWrls : RLVECT_1.isRealLinearSpace W.toRLSStruct)
    (hcarr : W.carrier ⊆ V.carrier) (hzero : W.ZeroF = V.ZeroF)
    (hadd : W.addF = REALSET1.restrictBinOp V.addF W.carrier)
    (hmult : W.Mult = RELAT_1.restrict V.Mult (ZFMISC_1.product NUMBERS.REAL W.carrier))
    (hscal : W.scalar = REALSET1.restrictBinOp V.scalar W.carrier) :
    isSubspace W V :=
  ⟨⟨hWrls, hcarr, hzero, hadd, hmult⟩, hscal⟩

/-- Mizar RUSUB_1:19: V is a Subspace of V. -/
theorem th19 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    isSubspace V V := by
  refine ⟨RLSUB_1.th25 hV.2, ?_⟩
  have hdomV : RELAT_1.dom V.scalar = ZFMISC_1.product V.carrier V.carrier :=
    V.scalar_isFunctionOf.2.1 real_nonempty
  have hfnR : FUNCT_1.isFunction (REALSET1.restrictBinOp V.scalar V.carrier) :=
    FUNCT_1.restrict_isFunction V.scalar_isFunctionOf.1.1
  have hdomR : RELAT_1.dom (REALSET1.restrictBinOp V.scalar V.carrier) =
      ZFMISC_1.product V.carrier V.carrier := by
    unfold REALSET1.restrictBinOp
    rw [RELAT_1.th61, hdomV, XBOOLE_1.th28 (fun _ hx => hx)]
  apply FUNCT_1.th2 V.scalar_isFunctionOf.1.1 hfnR (hdomV.trans hdomR.symm)
  intro p hp
  rw [hdomV] at hp
  exact (FUNCT_1.th49 V.scalar_isFunctionOf.1.1.2 hp).symm

/-- Mizar RUSUB_1:20: Antisymmetry of Subspace (V ≤ X ∧ X ≤ V → V = X). -/
theorem th20 {V X : BHSP_1.UNITSTR.{u}} (h1 : isSubspace V X) (h2 : isSubspace X V) :
    V = X := by
  have hrls : V.toRLSStruct = X.toRLSStruct := RLSUB_1.th26 h1.1 h2.1
  have hscal : V.scalar = X.scalar := by
    have hdomV : RELAT_1.dom V.scalar = ZFMISC_1.product V.carrier V.carrier :=
      V.scalar_isFunctionOf.2.1 real_nonempty
    have hdomX : RELAT_1.dom X.scalar = ZFMISC_1.product X.carrier X.carrier :=
      X.scalar_isFunctionOf.2.1 real_nonempty
    have hcarr : V.carrier = X.carrier := congrArg (fun S => S.carrier) hrls
    apply FUNCT_1.th2 V.scalar_isFunctionOf.1.1 X.scalar_isFunctionOf.1.1
    · rw [hdomV, hdomX, hcarr]
    · intro p hp
      rw [hdomV] at hp
      rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact inner_eq_of_subspace h1 ha hb
  cases V; cases X
  simp only at hrls hscal
  subst hrls; subst hscal; rfl

/-- Mizar RUSUB_1:21: Transitivity of Subspace (V ≤ X ∧ X ≤ Y → V ≤ Y). -/
theorem th21 {V X Y : BHSP_1.UNITSTR.{u}} (h1 : isSubspace V X) (h2 : isSubspace X Y) :
    isSubspace V Y := by
  refine ⟨RLSUB_1.th27 h1.1 h2.1, ?_⟩
  have hsub : ZFMISC_1.product V.carrier V.carrier ⊆ ZFMISC_1.product X.carrier X.carrier := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, ha, hb, rfl⟩
    exact (ZFMISC_1.th87).mpr ⟨h1.1.2.1 a ha, h1.1.2.1 b hb⟩
  rw [h1.2, h2.2]
  unfold REALSET1.restrictBinOp
  exact RELAT_1.th74 hsub

/-- Mizar RUSUB_1:22: If W1, W2 are Subspaces of V with carrier W1 ⊆ carrier W2, then W1 ≤ W2. -/
theorem th22 {V W1 W2 : BHSP_1.UNITSTR.{u}} (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    (hsub : W1.carrier ⊆ W2.carrier) : isSubspace W1 W2 := by
  refine ⟨RLSUB_1.th28 h1.1 h2.1 hsub, ?_⟩
  have hsubP : ZFMISC_1.product W1.carrier W1.carrier ⊆ ZFMISC_1.product W2.carrier W2.carrier := by
    intro p hp
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨a, b, ha, hb, rfl⟩
    exact (ZFMISC_1.th87).mpr ⟨hsub a ha, hsub b hb⟩
  rw [h1.2, h2.2]
  unfold REALSET1.restrictBinOp
  exact (RELAT_1.th74 hsubP).symm

/-- Mizar RUSUB_1:24: Two Subspaces of V with the same carrier are equal. -/
theorem th24 {V W1 W2 : BHSP_1.UNITSTR.{u}} (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    (heq : W1.carrier = W2.carrier) : W1 = W2 :=
  th20 (th22 h1 h2 (fun _ hx => heq ▸ hx)) (th22 h2 h1 (fun _ hx => heq.symm ▸ hx))

/-- Mizar RUSUB_1:25: Two Subspaces of V with the same elements are equal. -/
theorem th25 {V W1 W2 : BHSP_1.UNITSTR.{u}} (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    (hiff : ∀ v, v ∈ V.carrier → (v ∈ W1.carrier ↔ v ∈ W2.carrier)) : W1 = W2 :=
  th24 h1 h2 (TARSKI.extensionality fun v =>
    ⟨fun hv => (hiff v (h1.1.2.1 v hv)).mp hv, fun hv => (hiff v (h2.1.2.1 v hv)).mpr hv⟩)

/-- Mizar RUSUB_1:29: Every nonempty linearly-closed subset V1 ⊆ V is the carrier of a Subspace W. -/
theorem th29 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {V1 : TarskiSet.{u}} (hsub : V1 ⊆ V.carrier) (hne : V1 ≠ (∅ : TarskiSet.{u}))
    (hlc : RLSUB_1.isLinearlyClosed V.toRLSStruct V1) :
    ∃ W : BHSP_1.UNITSTR.{u}, isSubspace W V ∧ BHSP_1.isRealUnitarySpace W ∧ W.carrier = V1 :=
  ⟨mkSubspace hV hsub hne hlc, mkSubspace_isSubspace hV hsub hne hlc⟩

/-! ## Zero Subspace (0).V and Omega Subspace (Omega).V (Def2–Def3, Th30–Th31) -/

/-- Mizar RUSUB_1:def 2: (0).V, the zero subspace of V with carrier {0.V}. -/
noncomputable def ZeroSubspace {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    BHSP_1.UNITSTR.{u} :=
  mkSubspace hV
    (fun x hx => by rw [(TARSKI.def1 _ x).mp hx]; exact RLSUB_1.th17 (RLSUB_1.th25 hV.2))
    (fun h => (XBOOLE_0.empty_iff V.ZeroF).mp (h ▸ (TARSKI.def1 _ _).mpr rfl))
    (RLSUB_1.th4 hV.2)

theorem ZeroSubspace_isSubspace {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V) :
    isSubspace (ZeroSubspace hV) V ∧ BHSP_1.isRealUnitarySpace (ZeroSubspace hV) ∧
    (ZeroSubspace hV).carrier = TARSKI.singleton V.ZeroF :=
  mkSubspace_isSubspace hV _ _ _

/-- Mizar RUSUB_1:def 3: (Omega).V = V, the full subspace of V. -/
def OmegaSubspace (V : BHSP_1.UNITSTR.{u}) : BHSP_1.UNITSTR.{u} := V

/-- Mizar RUSUB_1:30: For any Subspace W of V, (0).W = (0).V. -/
theorem th30 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW : BHSP_1.isRealUnitarySpace W) (hsub : isSubspace W V) :
    ZeroSubspace hW = ZeroSubspace hV := by
  have h0W := ZeroSubspace_isSubspace hW
  have h0V := ZeroSubspace_isSubspace hV
  have h0W_V : isSubspace (ZeroSubspace hW) V := th21 h0W.1 hsub
  apply th24 h0W_V h0V.1
  rw [h0W.2.2, h0V.2.2, hsub.1.2.2.1]

/-- Mizar RUSUB_1:31: For any two Subspaces W1, W2 of V, (0).W1 = (0).W2. -/
theorem th31 {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hW1 : BHSP_1.isRealUnitarySpace W1) (hW2 : BHSP_1.isRealUnitarySpace W2)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V) :
    ZeroSubspace hW1 = ZeroSubspace hW2 :=
  (th30 hV hW1 h1).trans (th30 hV hW2 h2).symm

/-! ## Cosets of Subspaces (Def4–Def5, Th36–Th72) -/

/-- Mizar RUSUB_1:def 4: Coset v + W = {v + u : u ∈ W}. -/
noncomputable def coset (V : BHSP_1.UNITSTR.{u}) (v : TarskiSet.{u}) (W : BHSP_1.UNITSTR.{u}) :
    TarskiSet.{u} :=
  RLSUB_1.coset V.toRLSStruct v W.toRLSStruct

/-- Mizar RUSUB_1:def 5: C is a Coset of W in V iff ∃ v ∈ V, C = v + W. -/
def isCoset (V W : BHSP_1.UNITSTR.{u}) (C : TarskiSet.{u}) : Prop :=
  RLSUB_1.isCoset V.toRLSStruct W.toRLSStruct C

/-- Mizar RUSUB_1:36: 0.V ∈ v + W ↔ v ∈ W. -/
theorem th36 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    V.ZeroF ∈ coset V v W ↔ v ∈ W.carrier :=
  RLSUB_1.th42 hV.2 hsub.1 hv

/-- Mizar RUSUB_1:37: v ∈ v + W. -/
theorem th37 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    v ∈ coset V v W :=
  RLSUB_1.th43 hV.2 hsub.1 hv

/-- Mizar RUSUB_1:39: v + (0).V = {v}. -/
theorem th39 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    coset V v (ZeroSubspace hV) = TARSKI.singleton v :=
  RLSUB_1.th45 hV.2 hv

/-- Mizar RUSUB_1:40: v + (Omega).V = carrier V. -/
theorem th40 {V : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    coset V v (OmegaSubspace V) = V.carrier :=
  RLSUB_1.th46 hV.2 hv

/-- Mizar RUSUB_1:41: 0.V ∈ v + W ↔ v + W = carrier W. -/
theorem th41 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    V.ZeroF ∈ coset V v W ↔ coset V v W = W.carrier :=
  RLSUB_1.th47 hV.2 hsub.1 hv

/-- Mizar RUSUB_1:43: v ∈ W → (a * v) + W = carrier W. -/
theorem th43 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hv : RLVECT_1.VECTOR V.toRLSStruct v) (hvW : v ∈ W.carrier) :
    coset V (RLVECT_1.smul V.toRLSStruct a v) W = W.carrier :=
  RLSUB_1.th49 hV.2 hsub.1 ha hv hvW

/-- Mizar RUSUB_1:44: a ≠ 0 ∧ (a * v) + W = carrier W → v ∈ W. -/
theorem th44 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hv : RLVECT_1.VECTOR V.toRLSStruct v) (ha0 : a ≠ (∅ : TarskiSet.{u}))
    (heq : coset V (RLVECT_1.smul V.toRLSStruct a v) W = W.carrier) :
    v ∈ W.carrier :=
  RLSUB_1.th50 hV.2 hsub.1 ha hv ha0 heq

/-- Mizar RUSUB_1:45: v ∈ W ↔ (-v) + W = carrier W. -/
theorem th45 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    v ∈ W.carrier ↔ coset V (ALGSTR_0.neg V.toAddLoopStr v) W = W.carrier :=
  RLSUB_1.th51 hV.2 hsub.1 hv

/-- Mizar RUSUB_1:46: u ∈ W ↔ v + W = (v + u) + W. -/
theorem th46 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {u v : TarskiSet.{u}}
    (hu : RLVECT_1.VECTOR V.toRLSStruct u) (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    u ∈ W.carrier ↔ coset V v W = coset V (ALGSTR_0.add V.toAddMagma v u) W :=
  RLSUB_1.th52 hV.2 hsub.1 hu hv

/-- Mizar RUSUB_1:48: v ∈ u + W ↔ u + W = v + W. -/
theorem th48 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {u v : TarskiSet.{u}}
    (hu : RLVECT_1.VECTOR V.toRLSStruct u) (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    v ∈ coset V u W ↔ coset V u W = coset V v W :=
  RLSUB_1.th54 hV.2 hsub.1 hu hv

/-- Mizar RUSUB_1:49: v + W = (-v) + W ↔ v ∈ W. -/
theorem th49 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    coset V v W = coset V (ALGSTR_0.neg V.toAddLoopStr v) W ↔ v ∈ W.carrier :=
  RLSUB_1.th55 hV.2 hsub.1 hv

/-- Mizar RUSUB_1:50: u ∈ v1 + W ∧ u ∈ v2 + W → v1 + W = v2 + W. -/
theorem th50 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {u v1 v2 : TarskiSet.{u}}
    (hu : RLVECT_1.VECTOR V.toRLSStruct u) (hv1 : RLVECT_1.VECTOR V.toRLSStruct v1)
    (hv2 : RLVECT_1.VECTOR V.toRLSStruct v2)
    (h1 : u ∈ coset V v1 W) (h2 : u ∈ coset V v2 W) :
    coset V v1 W = coset V v2 W :=
  RLSUB_1.th56 hV.2 hsub.1 hu hv1 hv2 h1 h2

/-- Mizar RUSUB_1:52: a ≠ 1 ∧ a * v ∈ v + W → v ∈ W. -/
theorem th52 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hv : RLVECT_1.VECTOR V.toRLSStruct v) (ha1 : a ≠ FUNCT_3.one)
    (hmem : RLVECT_1.smul V.toRLSStruct a v ∈ coset V v W) :
    v ∈ W.carrier :=
  RLSUB_1.th58 hV.2 hsub.1 ha hv ha1 hmem

/-- Mizar RUSUB_1:53: v ∈ W → a * v ∈ v + W. -/
theorem th53 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {a v : TarskiSet.{u}} (ha : XREAL_0.isReal a)
    (hv : RLVECT_1.VECTOR V.toRLSStruct v) (hvW : v ∈ W.carrier) :
    RLVECT_1.smul V.toRLSStruct a v ∈ coset V v W :=
  RLSUB_1.th59 hV.2 hsub.1 ha hv hvW

/-- Mizar RUSUB_1:55: u + v ∈ v + W ↔ u ∈ W. -/
theorem th55 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {u v : TarskiSet.{u}}
    (hu : RLVECT_1.VECTOR V.toRLSStruct u) (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    ALGSTR_0.add V.toAddMagma u v ∈ coset V v W ↔ u ∈ W.carrier :=
  RLSUB_1.th61 hV.2 hsub.1 hu hv

/-- Mizar RUSUB_1:57: u ∈ v + W ↔ ∃ v1 ∈ W, u = v + v1. -/
theorem th57 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {u v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    u ∈ coset V v W ↔ ∃ v1, v1 ∈ W.carrier ∧ u = ALGSTR_0.add V.toAddMagma v v1 :=
  RLSUB_1.th63 hV.2 hsub.1 hv

/-- Mizar RUSUB_1:59: (∃ v ∈ V, v1 ∈ v + W ∧ v2 ∈ v + W) ↔ v1 - v2 ∈ W. -/
theorem th59 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v1 v2 : TarskiSet.{u}}
    (hv1 : RLVECT_1.VECTOR V.toRLSStruct v1) (hv2 : RLVECT_1.VECTOR V.toRLSStruct v2) :
    (∃ v, RLVECT_1.VECTOR V.toRLSStruct v ∧ v1 ∈ coset V v W ∧ v2 ∈ coset V v W) ↔
      ALGSTR_0.sub V.toAddLoopStr v1 v2 ∈ W.carrier :=
  RLSUB_1.th65 hV.2 hsub.1 hv1 hv2

/-- Mizar RUSUB_1:60: v + W = u + W → ∃ v1 ∈ W, v + v1 = u. -/
theorem th60 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v u : TarskiSet.{u}}
    (hv : RLVECT_1.VECTOR V.toRLSStruct v) (hu : RLVECT_1.VECTOR V.toRLSStruct u)
    (heq : coset V v W = coset V u W) :
    ∃ v1, v1 ∈ W.carrier ∧ ALGSTR_0.add V.toAddMagma v v1 = u :=
  RLSUB_1.th66 hV.2 hsub.1 hv hu heq

/-- Mizar RUSUB_1:61: v + W = u + W → ∃ v1 ∈ W, v - v1 = u. -/
theorem th61 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {v u : TarskiSet.{u}}
    (hv : RLVECT_1.VECTOR V.toRLSStruct v) (hu : RLVECT_1.VECTOR V.toRLSStruct u)
    (heq : coset V v W = coset V u W) :
    ∃ v1, v1 ∈ W.carrier ∧ ALGSTR_0.sub V.toAddLoopStr v v1 = u :=
  RLSUB_1.th67 hV.2 hsub.1 hv hu heq

/-- Mizar RUSUB_1:62: v + W1 = v + W2 ↔ W1 = W2. -/
theorem th62 {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {v : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v) :
    coset V v W1 = coset V v W2 ↔ W1 = W2 := by
  constructor
  · intro heq
    have hrls : W1.toRLSStruct = W2.toRLSStruct := (RLSUB_1.th68 hV.2 h1.1 h2.1 hv).mp heq
    exact th24 h1 h2 (congrArg (fun S => S.carrier) hrls)
  · rintro rfl; rfl

/-- Mizar RUSUB_1:63: v + W1 = u + W2 → W1 = W2. -/
theorem th63 {V W1 W2 : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (h1 : isSubspace W1 V) (h2 : isSubspace W2 V)
    {v u : TarskiSet.{u}} (hv : RLVECT_1.VECTOR V.toRLSStruct v)
    (hu : RLVECT_1.VECTOR V.toRLSStruct u) (heq : coset V v W1 = coset V u W2) :
    W1 = W2 := by
  have hrls : W1.toRLSStruct = W2.toRLSStruct := RLSUB_1.th69 hV.2 h1.1 h2.1 hv hu heq
  exact th24 h1 h2 (congrArg (fun S => S.carrier) hrls)

/-- Mizar RUSUB_1:72: For Coset C of W and u ∈ V, u ∈ C ↔ C = u + W. -/
theorem th72 {V W : BHSP_1.UNITSTR.{u}} (hV : BHSP_1.isRealUnitarySpace V)
    (hsub : isSubspace W V) {C u : TarskiSet.{u}}
    (hC : isCoset V W C) (hu : RLVECT_1.VECTOR V.toRLSStruct u) :
    u ∈ C ↔ C = coset V u W :=
  RLSUB_1.th78 hV.2 hsub.1 hC hu

end RUSUB_1

