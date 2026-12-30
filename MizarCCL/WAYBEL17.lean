module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.NAT_1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CANTOR_1
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_8
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_9
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.CANTOR_1
public import MizarCCL.YELLOW_8
public import MizarCCL.WAYBEL10
public import MizarCCL.WAYBEL11

/-!
# WAYBEL17: Scott-Continuous Functions

Faithful Lean 4 translation of Mizar's `WAYBEL17` (`vendor/mml/waybel17.miz`,
by Adam Grabowski, 1998).
-/

@[expose] public section

namespace WAYBEL17

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0 WAYBEL_9 WAYBEL11

private theorem fun_apply_mem {f A B x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hBne : B ≠ (∅ : TarskiSet.{u})) (hx : x ∈ A) :
    FUNCT_1.apply f x ∈ B := by
  have hf_fun := FUNCT_2.functionOf_isFunction hf
  have hxdom : x ∈ RELAT_1.dom f := hf.2.1 hBne ▸ hx
  have hpair : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.th1 hf_fun.2).mpr ⟨hxdom, rfl⟩
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hpair)).2

private theorem invimage_sub_dom {f A B P : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) :
    RELAT_1.invimage f P ⊆ A := by
  intro x hx
  obtain ⟨y, hxy, _⟩ := (RELAT_1.def14 f P x).mp hx
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).1

private theorem mem_invimage_iff {f A B P x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hBne : B ≠ (∅ : TarskiSet.{u})) :
    x ∈ RELAT_1.invimage f P ↔ x ∈ A ∧ FUNCT_1.apply f x ∈ P := by
  have hf_fun := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = A := hf.2.1 hBne
  constructor
  · intro hx
    obtain ⟨y, hxy, hyP⟩ := (RELAT_1.def14 f P x).mp hx
    have ⟨hxdom, hyEq⟩ := (FUNCT_1.th1 hf_fun.2).mp hxy
    exact ⟨hdom ▸ hxdom, hyEq ▸ hyP⟩
  · rintro ⟨hxA, hfxP⟩
    refine (RELAT_1.def14 f P x).mpr ⟨FUNCT_1.apply f x, ?_, hfxP⟩
    exact (FUNCT_1.th1 hf_fun.2).mpr ⟨hdom ▸ hxA, rfl⟩

private theorem mem_image_iff {f A B X y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A B) (hBne : B ≠ (∅ : TarskiSet.{u})) (hXA : X ⊆ A) :
    y ∈ RELAT_1.image f X ↔ ∃ x, x ∈ X ∧ y = FUNCT_1.apply f x := by
  have hf_fun := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = A := hf.2.1 hBne
  constructor
  · intro hy
    obtain ⟨x, hxy, hxX⟩ := (RELAT_1.def13 f X y).mp hy
    exact ⟨x, hxX, ((FUNCT_1.th1 hf_fun.2).mp hxy).2⟩
  · rintro ⟨x, hxX, rfl⟩
    exact (RELAT_1.def13 f X _).mpr ⟨x, (FUNCT_1.th1 hf_fun.2).mpr ⟨hdom ▸ hXA x hxX, rfl⟩, hxX⟩

-- =========================================================================
-- Section 1: Preliminaries (Def1, Schemes, Th1–Th4, Lm1–Lm4, Clusters)
-- =========================================================================

/-- Helper predicate: `i` is an even natural number in `ORDINAL1.omega`. -/
noncomputable def natOrd : Nat → TarskiSet.{u}
  | 0 => ∅
  | n + 1 => ORDINAL1.succ (natOrd n)

def isEvenNat (i : TarskiSet.{u}) : Prop :=
  ∃ n : Nat, i = natOrd (2 * n)

/-- `WAYBEL17:def 1` (`Def1`) — alternating sequence `(a, b),... : NAT → S`. -/
noncomputable def altSeq (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  PBOOLE.msLambda ORDINAL1.omega (fun i => if isEvenNat i then a else b)

theorem def1 {a b i : TarskiSet.{u}} (hi : i ∈ ORDINAL1.omega) :
    (isEvenNat i → FUNCT_1.apply (altSeq a b) i = a) ∧
    (¬ isEvenNat i → FUNCT_1.apply (altSeq a b) i = b) := by
  classical
  unfold altSeq
  rw [PBOOLE.msLambda_apply _ hi]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

theorem altSeq_isFunctionOf {S a b : TarskiSet.{u}} (ha : a ∈ S) (hb : b ∈ S) :
    FUNCT_2.isFunctionOf (altSeq a b) ORDINAL1.omega S := by
  classical
  have hm := PBOOLE.msLambda_isManySortedSet ORDINAL1.omega (fun i => if isEvenNat i then a else b)
  refine ⟨⟨hm.1, fun p hp => ?_⟩, fun _ => hm.2, fun h0 => False.elim ((XBOOLE_0.empty_iff a).mp (h0 ▸ ha))⟩
  obtain ⟨x, y, rfl⟩ := hm.1.1 p hp
  have ⟨hxdom, hyEq⟩ := (FUNCT_1.th1 hm.1.2).mp hp
  have hx : x ∈ ORDINAL1.omega := hm.2 ▸ hxdom
  refine ZFMISC_1.th87.mpr ⟨hx, ?_⟩
  rw [hyEq, PBOOLE.msLambda_apply _ hx]
  by_cases h : isEvenNat x
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

/-- `WAYBEL17:sch 1` (`FuncFraenkelS`) — image of a Fraenkel set under a function `f`. -/
theorem sch_FuncFraenkelS {B C : TopRelStr.{u}} {A : TarskiSet.{u} → TarskiSet.{u}}
    {f : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hf : FUNCT_1.isFunction f) (hdom : C.carrier ⊆ RELAT_1.dom f)
    (hA : ∀ x, x ∈ B.carrier → P x → A x ∈ C.carrier) :
    RELAT_1.image f (AXIOMS.sep C.carrier (fun y => ∃ x, x ∈ B.carrier ∧ P x ∧ y = A x)) =
      AXIOMS.sep (RELAT_1.rng f) (fun z => ∃ x, x ∈ B.carrier ∧ P x ∧ z = FUNCT_1.apply f (A x)) := by
  apply TARSKI.th1; intro z
  rw [AXIOMS.sep_iff]
  constructor
  · intro hz
    obtain ⟨y, hyz, hyS⟩ := (RELAT_1.def13 f _ z).mp hz
    obtain ⟨_, x, hxB, hPx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hyS
    have ⟨_, hfz⟩ := (FUNCT_1.th1 hf.2).mp hyz
    exact ⟨(RELAT_1.rng_iff f z).mpr ⟨A x, hyz⟩, x, hxB, hPx, hfz⟩
  · rintro ⟨_, x, hxB, hPx, rfl⟩
    have hAxC : A x ∈ C.carrier := hA x hxB hPx
    exact (RELAT_1.def13 f _ _).mpr ⟨A x, (FUNCT_1.th1 hf.2).mpr ⟨hdom _ hAxC, rfl⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hAxC, x, hxB, hPx, rfl⟩⟩

/-- `WAYBEL17:sch 2` (`FuncFraenkelSL`) — lattice variant of `FuncFraenkelS`. -/
theorem sch_FuncFraenkelSL {B C : RelStr.{u}} {A : TarskiSet.{u} → TarskiSet.{u}}
    {f : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hf : FUNCT_1.isFunction f) (hdom : C.carrier ⊆ RELAT_1.dom f)
    (hA : ∀ x, x ∈ B.carrier → P x → A x ∈ C.carrier) :
    RELAT_1.image f (AXIOMS.sep C.carrier (fun y => ∃ x, x ∈ B.carrier ∧ P x ∧ y = A x)) =
      AXIOMS.sep (RELAT_1.rng f) (fun z => ∃ x, x ∈ B.carrier ∧ P x ∧ z = FUNCT_1.apply f (A x)) := by
  apply TARSKI.th1; intro z
  rw [AXIOMS.sep_iff]
  constructor
  · intro hz
    obtain ⟨y, hyz, hyS⟩ := (RELAT_1.def13 f _ z).mp hz
    obtain ⟨_, x, hxB, hPx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hyS
    have ⟨_, hfz⟩ := (FUNCT_1.th1 hf.2).mp hyz
    exact ⟨(RELAT_1.rng_iff f z).mpr ⟨A x, hyz⟩, x, hxB, hPx, hfz⟩
  · rintro ⟨_, x, hxB, hPx, rfl⟩
    have hAxC : A x ∈ C.carrier := hA x hxB hPx
    exact (RELAT_1.def13 f _ _).mpr ⟨A x, (FUNCT_1.th1 hf.2).mpr ⟨hdom _ hAxC, rfl⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hAxC, x, hxB, hPx, rfl⟩⟩

/-- `WAYBEL17:1` (`Th1`) — preimage of a lower set under a monotone map is lower. -/
theorem th1 {S T : RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f P : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f) (hlow : WAYBEL_0.isLower T P) :
    WAYBEL_0.isLower S (RELAT_1.invimage f P) := by
  intro x y hx hy hxP hyx
  have hfxP : FUNCT_1.apply f x ∈ P := ((mem_invimage_iff hf hTne).mp hxP).2
  have hfy_le : ORDERS_2.le T (FUNCT_1.apply f y) (FUNCT_1.apply f x) := hmon y x hy hx hyx
  exact (mem_invimage_iff hf hTne).mpr ⟨hy, hlow _ _ (fun_apply_mem hf hTne hx) (fun_apply_mem hf hTne hy) hfxP hfy_le⟩

/-- `WAYBEL17:2` (unlabeled `Th2`) — preimage of an upper set under a monotone map is upper. -/
theorem th2 {S T : RelStr.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f P : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f) (hup : WAYBEL_0.isUpper T P) :
    WAYBEL_0.isUpper S (RELAT_1.invimage f P) := by
  intro x y hx hy hxP hxy
  have hfxP : FUNCT_1.apply f x ∈ P := ((mem_invimage_iff hf hTne).mp hxP).2
  have hfx_le : ORDERS_2.le T (FUNCT_1.apply f x) (FUNCT_1.apply f y) := hmon x y hx hy hxy
  exact (mem_invimage_iff hf hTne).mpr ⟨hy, hup _ _ (fun_apply_mem hf hTne hx) (fun_apply_mem hf hTne hy) hfxP hfx_le⟩

/-- `WAYBEL17:Lm1` — in an up-complete lattice `T`, `downarrow x` is directly closed. -/
theorem lm1 {T : RelStr.{u}} (hP : ORDERS_2.isPoset T) (hup : WAYBEL_0.isUpComplete T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    WAYBEL11.isClosedUnderDirectedSups T (WAYBEL_0.downarrowPt T x) :=
  (WAYBEL11.th8 hP hup hx).2

/-- `WAYBEL17:Lm2` — in an up-complete Scott TopLattice `T`, `Cl {x} = downarrow x`. -/
theorem lm2 {T : TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : WAYBEL11.isScott T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.Cl T.toTopStruct (TARSKI.singleton x) = WAYBEL_0.downarrowPt T.toRelStr x :=
  WAYBEL11.th9 hP hup hSc hx

/-- `WAYBEL17:Lm3` — in an up-complete Scott TopLattice `T`, `downarrow x` is closed. -/
theorem lm3 {T : TopRelStr.{u}} (hP : ORDERS_2.isPoset T.toRelStr)
    (hup : WAYBEL_0.isUpComplete T.toRelStr) (hSc : WAYBEL11.isScott T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr x) :=
  WAYBEL11.th11 hP hup hSc hx

/-- `WAYBEL17:3` (`Th3`) — a directed-sups-preserving function between reflexive antisymmetric
`RelStr`s is monotone. -/
theorem th3 {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving S T f) :
    ORDERS_3.isMonotone S T f := by
  intro x y hx hy hxy
  let D := TARSKI.upair x y
  have hDsub : D ⊆ S.carrier := fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy)
  have hDne : D ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff x).mp (h0 ▸ (TARSKI.def2 x y x).mpr (Or.inl rfl))
  have hDdir : WAYBEL_0.isDirected S D := fun a b _ _ ha hb => by
    refine ⟨y, hy, (TARSKI.def2 x y y).mpr (Or.inr rfl), ?_, ?_⟩
    · rcases (TARSKI.def2 x y a).mp ha with rfl | rfl
      · exact hxy
      · exact hSr _ hy
    · rcases (TARSKI.def2 x y b).mp hb with rfl | rfl
      · exact hxy
      · exact hSr _ hy
  have hDsup : YELLOW_0.exSupOf D S :=
    ⟨y, hy, fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hxy) (fun h => h ▸ hSr y hy),
      fun b _ hge => hge y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
      fun a' ha' hge' hle' => hSa a' y ha' hy (hle' y hy (fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hxy) (fun h => h ▸ hSr y hy)))
        (hge' y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  have hsup_eq : YELLOW_0.sup D S = y :=
    ((YELLOW_0.def9 hDsup).2.2.2 y hy (fun z _ hz => ((TARSKI.def2 x y z).mp hz).elim (fun h => h ▸ hxy) (fun h => h ▸ hSr y hy))
      (fun b _ hge => hge y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))).symm
  have ⟨hexImg, hsupImg⟩ := hdsp D hDsub hDne hDdir hDsup
  rw [hsup_eq] at hsupImg
  have hfx_in : FUNCT_1.apply f x ∈ RELAT_1.image f D :=
    (mem_image_iff hf hTne hDsub).mpr ⟨x, (TARSKI.def2 x y x).mpr (Or.inl rfl), rfl⟩
  rw [← hsupImg]
  exact (YELLOW_0.def9 hexImg).2.1 _ (fun_apply_mem hf hTne hx) hfx_in

/-- Cluster registration: `directed-sups-preserving → monotone`. -/
theorem directedSupsPreserving_isMonotone {S T : RelStr.{u}}
    (hSr : ORDERS_2.isReflexive S) (hSa : ORDERS_2.isAntisymmetric S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving S T f) :
    ORDERS_3.isMonotone S T f :=
  th3 hSr hSa hTne hf hdsp

/-- `WAYBEL17:4` (`Th4`) — a continuous function between up-complete Scott TopLattices is monotone. -/
theorem th4 {S T : TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f) :
    ORDERS_3.isMonotone S.toRelStr T.toRelStr f := by
  intro x y hx hy hxy
  have hfy : FUNCT_1.apply f y ∈ T.carrier := fun_apply_mem hf hTne hy
  have hfx : FUNCT_1.apply f x ∈ T.carrier := fun_apply_mem hf hTne hx
  have hcl : PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply f y)) :=
    lm3 hTP hTup hTSc hfy
  have hpre_cl : PRE_TOPC.isClosed S.toTopStruct
      (RELAT_1.invimage f (WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply f y))) :=
    hcont _ (WAYBEL_0.downarrow_sub T.toRelStr _) hcl
  have hlow := ((WAYBEL11.th7 hSP hSup hSSc (invimage_sub_dom hf)).mp hpre_cl).1
  have hy_in : y ∈ RELAT_1.invimage f (WAYBEL_0.downarrowPt T.toRelStr (FUNCT_1.apply f y)) :=
    (mem_invimage_iff hf hTne).mpr ⟨hy, (WAYBEL_0.th17 hfy hfy).mpr (hTP.1 _ hfy)⟩
  have hx_in := hlow y x hy hx hy_in hxy
  exact (WAYBEL_0.th17 hfy hfx).mp ((mem_invimage_iff hf hTne).mp hx_in).2

/-- Cluster registration: `continuous → monotone` for up-complete Scott TopLattices. -/
theorem continuous_isMonotone {S T : TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f) :
    ORDERS_3.isMonotone S.toRelStr T.toRelStr f :=
  th4 hSP hSup hSSc hTP hTup hTSc hTne hf hcont

/-- `WAYBEL17:Lm4` — a directed-sups-preserving function between up-complete Scott posets is continuous. -/
theorem lm4 {S T : TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f := by
  have hmon := th3 hSP.1 hSP.2.2 hTne hf hdsp
  intro P hPT hPcl
  have ⟨hPlow, hPdir⟩ := (WAYBEL11.th7 hTP hTup hTSc hPT).mp hPcl
  apply (WAYBEL11.th7 hSP hSup hSSc (invimage_sub_dom hf)).mpr
  constructor
  · exact th1 (S := S.toRelStr) (T := T.toRelStr) hTne hf hmon hPlow
  · intro D hDS hDne hDdir hDP
    have hDsup := (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup D hDS hDne hDdir
    have hsupS : YELLOW_0.sup D S.toRelStr ∈ S.carrier := (YELLOW_0.def9 hDsup).1
    have ⟨_, hsupImg⟩ := hdsp D hDS hDne hDdir hDsup
    have hfD_sub : RELAT_1.image f D ⊆ P := fun y hy => by
      obtain ⟨x, hxD, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy
      exact ((mem_invimage_iff hf hTne).mp (hDP x hxD)).2
    have hfD_T : RELAT_1.image f D ⊆ T.carrier := fun y hy => hPT y (hfD_sub y hy)
    have hfD_ne : RELAT_1.image f D ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
      have hm : FUNCT_1.apply f d ∈ RELAT_1.image f D := (mem_image_iff hf hTne hDS).mpr ⟨d, hdD, rfl⟩
      intro h0; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    have hfD_dir : WAYBEL_0.isDirected T.toRelStr (RELAT_1.image f D) := by
      intro y1 y2 _ _ hy1 hy2
      obtain ⟨x1, hx1, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy1
      obtain ⟨x2, hx2, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy2
      obtain ⟨z, hzS, hzD, hx1z, hx2z⟩ := hDdir x1 x2 (hDS x1 hx1) (hDS x2 hx2) hx1 hx2
      exact ⟨FUNCT_1.apply f z, fun_apply_mem hf hTne hzS,
        (mem_image_iff hf hTne hDS).mpr ⟨z, hzD, rfl⟩,
        hmon x1 z (hDS x1 hx1) hzS hx1z, hmon x2 z (hDS x2 hx2) hzS hx2z⟩
    have hmem : YELLOW_0.sup (RELAT_1.image f D) T.toRelStr ∈ P :=
      hPdir (RELAT_1.image f D) hfD_T hfD_ne hfD_dir hfD_sub
    exact (mem_invimage_iff hf hTne).mpr ⟨hsupS, hsupImg ▸ hmem⟩

-- =========================================================================
-- Section 2: Poset of Continuous Maps (Clusters, Def2 SCMaps)
-- =========================================================================

/-- Cluster registration: `T |^ S` (`YELLOW_1.powerRelStr S T`) is complete for a complete lattice `T`. -/
theorem powerRelStr_complete {S : TarskiSet.{u}} {T : RelStr.{u}}
    (_hSne : S ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T) :
    LATTICE3.isCompletePoset (YELLOW_1.powerRelStr S T) := by
  intro X
  let g := PBOOLE.msLambda S (fun s =>
    YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ X ∧ f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ y = FUNCT_1.apply f s)) T)
  have hg_mem : g ∈ (YELLOW_1.powerRelStr S T).carrier := by
    have hm := PBOOLE.msLambda_isManySortedSet S (fun s =>
      YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ f, f ∈ X ∧ f ∈ (YELLOW_1.powerRelStr S T).carrier ∧ y = FUNCT_1.apply f s)) T)
    have hg_fo : FUNCT_2.isFunctionOf g S T.carrier := by
      refine ⟨⟨hm.1, fun p hp => ?_⟩, fun _ => hm.2, fun h0 => False.elim (hTne h0)⟩
      obtain ⟨s, y, rfl⟩ := hm.1.1 p hp
      have ⟨hsdom, hyEq⟩ := (FUNCT_1.th1 hm.1.2).mp hp
      have hs : s ∈ S := hm.2 ▸ hsdom
      refine ZFMISC_1.th87.mpr ⟨hs, ?_⟩
      rw [hyEq, PBOOLE.msLambda_apply _ hs]
      exact (YELLOW_0.def9 (YELLOW_0.th17 hTC hTP.2.2 _).1).1
    exact (YELLOW_1.th28 S T) ▸ FUNCT_2.th8 hg_fo (fun h => False.elim (hTne h))
  have hge : LATTICE3.isSetLEThan (YELLOW_1.powerRelStr S T) X g := by
    intro f hfP hfX
    refine (YELLOW_1.powerRelStr_le_iff hfP hg_mem).mpr fun s hs => ?_
    have hf_fo : FUNCT_2.isFunctionOf f S T.carrier :=
      FUNCT_2.th66 ((YELLOW_1.th28 S T).symm ▸ hfP)
    have hfs : FUNCT_1.apply f s ∈ T.carrier := fun_apply_mem hf_fo hTne hs
    show ORDERS_2.le T (FUNCT_1.apply f s) (FUNCT_1.apply g s)
    dsimp only [g]; rw [PBOOLE.msLambda_apply _ hs]
    exact (YELLOW_0.def9 (YELLOW_0.th17 hTC hTP.2.2 _).1).2.1 _ hfs
      ((AXIOMS.sep_iff _ _ _).mpr ⟨hfs, f, hfX, hfP, rfl⟩)
  have hleast : ∀ b, b ∈ (YELLOW_1.powerRelStr S T).carrier →
      LATTICE3.isSetLEThan (YELLOW_1.powerRelStr S T) X b →
      ORDERS_2.le (YELLOW_1.powerRelStr S T) g b := by
    intro b hbP hbge
    refine (YELLOW_1.powerRelStr_le_iff hg_mem hbP).mpr fun s hs => ?_
    have hb_fo : FUNCT_2.isFunctionOf b S T.carrier :=
      FUNCT_2.th66 ((YELLOW_1.th28 S T).symm ▸ hbP)
    have hbs : FUNCT_1.apply b s ∈ T.carrier := fun_apply_mem hb_fo hTne hs
    dsimp only [g]; rw [PBOOLE.msLambda_apply _ hs]
    refine (YELLOW_0.def9 (YELLOW_0.th17 hTC hTP.2.2 _).1).2.2.1 _ hbs fun y _ hyS => ?_
    obtain ⟨_, f, hfX, hfP, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hyS
    exact (YELLOW_1.powerRelStr_le_iff hfP hbP).mp (hbge f hfP hfX) s hs
  exact ⟨g, hg_mem, hge, hleast⟩

/-- `WAYBEL17:def 2` (`Def2`) — `SCMaps(S, T)`, the full subposet of `MonMaps(S, T)`
consisting of Scott-continuous maps `S → T`. -/
noncomputable def SCMaps (S T : TopRelStr.{u}) : RelStr.{u} where
  carrier := AXIOMS.sep (YELLOW_1.MonMaps S.toRelStr T.toRelStr).carrier
    (fun f => PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f)
  InternalRel := (YELLOW_1.MonMaps S.toRelStr T.toRelStr).InternalRel ∩
    ZFMISC_1.product
      (AXIOMS.sep (YELLOW_1.MonMaps S.toRelStr T.toRelStr).carrier
        (fun f => PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f))
      (AXIOMS.sep (YELLOW_1.MonMaps S.toRelStr T.toRelStr).carrier
        (fun f => PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f))
  internalRel_rel := fun _ hp => ((XBOOLE_0.def4 _ _ _).mp hp).2

theorem def2 {S T : TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    f ∈ (SCMaps S T).carrier ↔ PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f := by
  unfold SCMaps; dsimp only
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · intro hcont
    exact ⟨(WAYBEL10.th9 S.toRelStr (show ¬ STRUCT_0.isEmpty T.toRelStr.toOneSorted from hTne) f).mpr ⟨hf, th4 hSP hSup hSSc hTP hTup hTSc hTne hf hcont⟩, hcont⟩

/-- Cluster registration: `SCMaps(S, T)` is non-empty for non-empty up-complete Scott TopLattices. -/
theorem SCMaps_nonempty {S T : TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    (SCMaps S T).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨t0, ht0⟩ := XBOOLE_0.th7 hTne
  let f := FUNCOP_1.mapsTo S.carrier t0
  have hf : FUNCT_2.isFunctionOf f S.carrier T.carrier :=
    FUNCOP_1.mapsTo_isFunctionOf_element hTne (Or.inr ⟨fun h => h ⟨_, ht0⟩, ht0⟩)
  have hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f := by
    apply lm4 hSP hSup hSSc hTP hTup hTSc hTne hf
    intro D hDS hDne _ hDsup
    have himg : RELAT_1.image f D = TARSKI.singleton t0 := by
      apply TARSKI.th1; intro y; rw [TARSKI.def1, mem_image_iff hf hTne hDS]
      constructor
      · rintro ⟨x, hxD, rfl⟩; exact FUNCOP_1.th7 (hDS x hxD)
      · rintro rfl; obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
        exact ⟨d, hdD, (FUNCOP_1.th7 (hDS d hdD)).symm⟩
    rw [himg]
    exact ⟨(YELLOW_0.th38 hTP.1 hTP.2.2 ht0).1,
      ((YELLOW_0.th39 hTP.1 hTP.2.2 ht0).1).trans (FUNCOP_1.th7 (YELLOW_0.def9 hDsup).1).symm⟩
  have hmem := (def2 hSP hSup hSSc hTP hTup hTSc hTne hf).mpr hcont
  intro h0; rw [h0] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem

-- =========================================================================
-- Section 3: Some Special Nets (Def3–Def4, Th5–Th10, Lm5–Lm6, Clusters)
-- =========================================================================

private theorem natOrd_isOrdinal (n : Nat) :
    ORDINAL1.isOrdinal (natOrd.{u} n) := by
  induction n with
  | zero => exact ORDINAL1.empty_isOrdinal
  | succ k ih => exact ORDINAL1.th17 ih

private theorem natOrd_lt_of_lt {m n : Nat} (h : m < n) :
    natOrd.{u} m ∈ natOrd.{u} n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m h)
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (ih hlt))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))

private theorem natOrd_inj {m n : Nat} (h : natOrd.{u} m = natOrd.{u} n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have hmem := natOrd_lt_of_lt.{u} hlt
    rw [h] at hmem
    exact False.elim (ORDINAL1.th5 hmem (fun _ hx => hx))
  · exact heq
  · have hmem := natOrd_lt_of_lt.{u} hgt
    rw [← h] at hmem
    exact False.elim (ORDINAL1.th5 hmem (fun _ hx => hx))

private theorem mem_natOrd_iff {n : Nat} {x : TarskiSet.{u}} :
    x ∈ natOrd.{u} n ↔ ∃ k : Nat, k < n ∧ x = natOrd.{u} k := by
  induction n with
  | zero =>
    constructor
    · intro hx; exact False.elim ((XBOOLE_0.empty_iff _).mp hx)
    · rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    constructor
    · intro hx
      rcases (XBOOLE_0.def3 _ _ _).mp hx with h1 | h2
      · obtain ⟨k, hk, rfl⟩ := ih.mp h1
        exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, (TARSKI.def1 _ _).mp h2⟩
    · rintro ⟨k, hk, rfl⟩
      exact natOrd_lt_of_lt hk

private theorem succIterate_eq_natOrd (n : Nat) :
    ORDINAL1.succIterate n (∅ : TarskiSet.{u}) = natOrd.{u} (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => change ORDINAL1.succ (ORDINAL1.succIterate k ∅) = ORDINAL1.succ (natOrd (k + 1)); rw [ih]

private theorem mem_omega_iff_natOrd {i : TarskiSet.{u}} :
    i ∈ (ORDINAL1.omega : TarskiSet.{u}) ↔ ∃ n : Nat, i = natOrd.{u} n := by
  constructor
  · intro hi
    let W := ORDINAL1.omegaChain (∅ : TarskiSet.{u})
    let A := TARSKI.union W
    have hWord : ∀ a, a ∈ W → ORDINAL1.isOrdinal a := fun a ha => by
      obtain ⟨n, rfl⟩ := (ORDINAL1.mem_omegaChain _ a).mp ha
      exact ORDINAL1.succIterate_ordinal n ORDINAL1.empty_isOrdinal
    have hAord : ORDINAL1.isOrdinal A := ORDINAL1.th23 hWord
    have h0in : (∅ : TarskiSet.{u}) ∈ A :=
      (TARSKI.def4 W _).mpr ⟨ORDINAL1.succ ∅, ORDINAL1.th6 _, (ORDINAL1.mem_omegaChain _ _).mpr ⟨0, rfl⟩⟩
    have hAlim : ORDINAL1.isLimitOrdinal A := by
      rw [ORDINAL1.th28 hAord]
      intro a ha
      obtain ⟨z, haz, hzW⟩ := (TARSKI.def4 W a).mp ha
      obtain ⟨n, rfl⟩ := (ORDINAL1.mem_omegaChain _ z).mp hzW
      rw [succIterate_eq_natOrd] at haz
      obtain ⟨k, hk, rfl⟩ := mem_natOrd_iff.mp haz
      refine (TARSKI.def4 W _).mpr ⟨ORDINAL1.succIterate (n + 1) ∅, ?_, (ORDINAL1.mem_omegaChain _ _).mpr ⟨n + 1, rfl⟩⟩
      rw [succIterate_eq_natOrd]
      exact natOrd_lt_of_lt (Nat.succ_lt_succ hk)
    have hiA : i ∈ A := ORDINAL1.def11.2.2.2 A hAord h0in hAlim i hi
    obtain ⟨z, hiz, hzW⟩ := (TARSKI.def4 W i).mp hiA
    obtain ⟨n, rfl⟩ := (ORDINAL1.mem_omegaChain _ z).mp hzW
    rw [succIterate_eq_natOrd] at hiz
    obtain ⟨k, _, rfl⟩ := mem_natOrd_iff.mp hiz
    exact ⟨k, rfl⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact ORDINAL1.def11.2.1
    | succ k ih => exact ORDINAL1.succ_isNatural ih

/-- `WAYBEL17:def 3` (`Def3`) — the alternating net `Net-Str (a, b)` over `S`. -/
noncomputable def NetStrPair {S : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) : WAYBEL_0.NetStr S.toOneSorted where
  carrier := ORDINAL1.omega
  InternalRel := AXIOMS.sep (ZFMISC_1.product ORDINAL1.omega ORDINAL1.omega)
    (fun p => ∃ i j, p = TARSKI.pair i j ∧ i ⊆ j)
  internalRel_rel := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
  mapping := altSeq a b
  mapping_fn := altSeq_isFunctionOf ha hb

theorem NetStrPair_le_iff {S : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) {i j : TarskiSet.{u}}
    (hi : i ∈ ORDINAL1.omega) (hj : j ∈ ORDINAL1.omega) :
    ORDERS_2.le (NetStrPair ha hb).toRelStr i j ↔ i ⊆ j := by
  change TARSKI.pair i j ∈ AXIOMS.sep _ _ ↔ i ⊆ j
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, i', j', heq, hsub⟩
    rcases XTUPLE_0.th1 heq with ⟨rfl, rfl⟩
    exact hsub
  · intro hsub
    exact ⟨ZFMISC_1.th87.mpr ⟨hi, hj⟩, i, j, rfl, hsub⟩

/-- Cluster registration: `Net-Str (a, b)` is non-empty, reflexive, transitive, directed, antisymmetric. -/
theorem NetStrPair_cluster {S : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) :
    (NetStrPair ha hb).carrier ≠ (∅ : TarskiSet.{u}) ∧
    ORDERS_2.isPoset (NetStrPair ha hb).toRelStr ∧
    WAYBEL_0.isDirectedRelStr (NetStrPair ha hb).toRelStr := by
  have hne : (NetStrPair ha hb).carrier ≠ (∅ : TarskiSet.{u}) := by
    intro h0; have h0' : (∅ : TarskiSet.{u}) ∈ (NetStrPair ha hb).carrier := ORDINAL1.def11.2.1; rw [h0] at h0'; exact (XBOOLE_0.empty_iff _).mp h0'
  have href : ORDERS_2.isReflexive (NetStrPair ha hb).toRelStr := fun x hx =>
    (NetStrPair_le_iff ha hb hx hx).mpr (fun _ h => h)
  have htr : ORDERS_2.isTransitive (NetStrPair ha hb).toRelStr := fun x y z hx hy hz hxy hyz =>
    (NetStrPair_le_iff ha hb hx hz).mpr (fun w hw =>
      (NetStrPair_le_iff ha hb hy hz).mp hyz w ((NetStrPair_le_iff ha hb hx hy).mp hxy w hw))
  have hant : ORDERS_2.isAntisymmetric (NetStrPair ha hb).toRelStr := fun x y hx hy hxy hyx =>
    XBOOLE_0.def10.mpr ⟨(NetStrPair_le_iff ha hb hx hy).mp hxy, (NetStrPair_le_iff ha hb hy hx).mp hyx⟩
  have hdir : WAYBEL_0.isDirectedRelStr (NetStrPair ha hb).toRelStr := by
    intro x y hx hy _ _
    have hxo := ORDINAL1.natural_isOrdinal hx
    have hyo := ORDINAL1.natural_isOrdinal hy
    rcases ORDINAL1.th16 hxo hyo with hxy | hyx
    · exact ⟨y, hy, hy, (NetStrPair_le_iff ha hb hx hy).mpr hxy, href y hy⟩
    · exact ⟨x, hx, hx, href x hx, (NetStrPair_le_iff ha hb hy hx).mpr (hxo.1 y hyx)⟩
  exact ⟨hne, ⟨href, htr, hant⟩, hdir⟩

/-- `WAYBEL17:5` (`Th5`) — every value of `Net-Str (a, b)` is `a` or `b`. -/
theorem th5 {S : RelStr.{u}} {a b i : TarskiSet.{u}}
    (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) (hi : i ∈ (NetStrPair ha hb).carrier) :
    WAYBEL_0.netApply (NetStrPair ha hb) i = a ∨ WAYBEL_0.netApply (NetStrPair ha hb) i = b := by
  by_cases he : isEvenNat i
  · exact Or.inl ((def1 hi).1 he)
  · exact Or.inr ((def1 hi).2 he)

/-- `WAYBEL17:6` (`Th6`) — consecutive values of `Net-Str (a, b)` alternate between `a` and `b`. -/
theorem th6 {S : RelStr.{u}} {a b i : TarskiSet.{u}}
    (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) (hi : i ∈ ORDINAL1.omega) :
    (isEvenNat i → WAYBEL_0.netApply (NetStrPair ha hb) i = a ∧
      WAYBEL_0.netApply (NetStrPair ha hb) (ORDINAL1.succ i) = b) ∧
    (¬ isEvenNat i → WAYBEL_0.netApply (NetStrPair ha hb) i = b ∧
      WAYBEL_0.netApply (NetStrPair ha hb) (ORDINAL1.succ i) = a) := by
  have his : ORDINAL1.succ i ∈ ORDINAL1.omega := ORDINAL1.succ_isNatural hi
  obtain ⟨m, rfl⟩ := mem_omega_iff_natOrd.mp hi
  have hsucc_eq : ORDINAL1.succ (natOrd.{u} m) = natOrd.{u} (m + 1) := rfl
  constructor
  · intro hev
    refine ⟨(def1 hi).1 hev, (def1 his).2 ?_⟩
    rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := hev
    have h1 : m = 2 * k := natOrd_inj hk
    have h2 : m + 1 = 2 * n := natOrd_inj (hsucc_eq.symm.trans hn)
    omega
  · intro hodd
    refine ⟨(def1 hi).2 hodd, (def1 his).1 ?_⟩
    have hm_odd : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exact False.elim (hodd ⟨m / 2, by congr 1; omega⟩)
      · exact h1
    exact ⟨m / 2 + 1, by rw [hsucc_eq]; congr 1; omega⟩

/-- Helper: every tail set of `Net-Str (a, b)` is `{a, b}`. -/
private theorem tailSet_NetStrPair {S : RelStr.{u}} {a b j : TarskiSet.{u}}
    (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) (hj : j ∈ ORDINAL1.omega) :
    WAYBEL11.tailSet (NetStrPair ha hb) j = TARSKI.upair a b := by
  apply TARSKI.th1; intro z
  unfold WAYBEL11.tailSet
  rw [AXIOMS.sep_iff, TARSKI.def2]
  constructor
  · rintro ⟨_, i, hi, _, rfl⟩
    exact th5 ha hb hi
  · intro hz
    have hjs : ORDINAL1.succ j ∈ ORDINAL1.omega := ORDINAL1.succ_isNatural hj
    have hle_j : ORDERS_2.le (NetStrPair ha hb).toRelStr j j :=
      (NetStrPair_le_iff ha hb hj hj).mpr (fun _ h => h)
    have hle_js : ORDERS_2.le (NetStrPair ha hb).toRelStr j (ORDINAL1.succ j) :=
      (NetStrPair_le_iff ha hb hj hjs).mpr (fun w hw => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hw))
    by_cases hev : isEvenNat j
    · rcases hz with rfl | rfl
      · exact ⟨ha, j, hj, hle_j, ((th6 ha hb hj).1 hev).1⟩
      · exact ⟨hb, ORDINAL1.succ j, hjs, hle_js, ((th6 ha hb hj).1 hev).2⟩
    · rcases hz with rfl | rfl
      · exact ⟨ha, ORDINAL1.succ j, hjs, hle_js, ((th6 ha hb hj).2 hev).2⟩
      · exact ⟨hb, j, hj, hle_j, ((th6 ha hb hj).2 hev).1⟩

/-- `WAYBEL17:7` (`Th7`) — in a `with_infima` poset `S`, `lim_inf (Net-Str (a, b)) = a ⊓ b`. -/
theorem th7 {S : RelStr.{u}} (hP : ORDERS_2.isPoset S) (hI : LATTICE3.withInfima S)
    {a b : TarskiSet.{u}} (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) :
    WAYBEL11.limInf (NetStrPair ha hb) = LATTICE3.posetMeet S a b := by
  have hm := LATTICE3.posetMeet_spec hI ha hb
  have hinf_upair : YELLOW_0.inf (TARSKI.upair a b) S = LATTICE3.posetMeet S a b :=
    YELLOW_0.th40 hP.2.2 hI ha hb
  have hti : WAYBEL11.tailInfs (NetStrPair ha hb) = TARSKI.singleton (LATTICE3.posetMeet S a b) := by
    apply TARSKI.th1; intro y
    unfold WAYBEL11.tailInfs
    rw [AXIOMS.sep_iff, TARSKI.def1]
    constructor
    · rintro ⟨_, j, hj, rfl⟩
      rw [tailSet_NetStrPair ha hb hj, hinf_upair]
    · rintro rfl
      refine ⟨hm.1, (∅ : TarskiSet.{u}), ORDINAL1.def11.2.1, ?_⟩
      rw [tailSet_NetStrPair ha hb ORDINAL1.def11.2.1, hinf_upair]
  unfold WAYBEL11.limInf
  rw [hti]
  exact (YELLOW_0.th39 hP.1 hP.2.2 hm.1).1

/-- `WAYBEL17:Lm5` — if `a ≤ b`, then `lim_inf (Net-Str (a, b)) = a`. -/
theorem lm5 {S : RelStr.{u}} (hP : ORDERS_2.isPoset S) (hI : LATTICE3.withInfima S)
    {a b : TarskiSet.{u}} (ha : a ∈ S.carrier) (hb : b ∈ S.carrier) (hab : ORDERS_2.le S a b) :
    WAYBEL11.limInf (NetStrPair ha hb) = a := by
  rw [th7 hP hI ha hb]
  have hm := LATTICE3.posetMeet_spec hI ha hb
  exact hP.2.2 _ a hm.1 ha hm.2.1 (hm.2.2.2 a ha (hP.1 a ha) hab)

/-- `WAYBEL17:8` (`Th8`) — `lim_inf (f * Net-Str (a, b)) = f.a ⊓ f.b`. -/
theorem th8 {S T : RelStr.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTI : LATTICE3.withInfima T)
    {a b f : TarskiSet.{u}} (ha : a ∈ S.carrier) (hb : b ∈ S.carrier)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    WAYBEL11.limInf (WAYBEL_9.compNet hSne hTne hf (NetStrPair ha hb)) =
      LATTICE3.posetMeet T (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
  have hfa : FUNCT_1.apply f a ∈ T.carrier := fun_apply_mem hf hTne ha
  have hfb : FUNCT_1.apply f b ∈ T.carrier := fun_apply_mem hf hTne hb
  have hcomp_eq : WAYBEL_9.compNet hSne hTne hf (NetStrPair ha hb) =
      NetStrPair (S := T) hfa hfb := by
    have hmap : RELAT_1.comp (altSeq a b) f = altSeq (FUNCT_1.apply f a) (FUNCT_1.apply f b) := by
      have h1 : FUNCT_1.isFunction (RELAT_1.comp (altSeq a b) f) :=
        FUNCT_1.comp_isFunction (FUNCT_2.functionOf_isFunction (altSeq_isFunctionOf ha hb))
          (FUNCT_2.functionOf_isFunction hf)
      have h2 : FUNCT_1.isFunction (altSeq (FUNCT_1.apply f a) (FUNCT_1.apply f b)) :=
        FUNCT_2.functionOf_isFunction (altSeq_isFunctionOf hfa hfb)
      have hdom1 : RELAT_1.dom (RELAT_1.comp (altSeq a b) f) = ORDINAL1.omega :=
        (WAYBEL_9.compNet hSne hTne hf (NetStrPair ha hb)).mapping_fn.2.1 hTne
      have hdom2 : RELAT_1.dom (altSeq (FUNCT_1.apply f a) (FUNCT_1.apply f b)) = ORDINAL1.omega :=
        (altSeq_isFunctionOf hfa hfb).2.1 hTne
      refine FUNCT_1.th2 h1 h2 (hdom1.trans hdom2.symm) fun i hi => ?_
      have hiO : i ∈ ORDINAL1.omega := hdom1 ▸ hi
      rw [FUNCT_1.th12 (FUNCT_2.functionOf_isFunction (altSeq_isFunctionOf ha hb)).2
        (FUNCT_2.functionOf_isFunction hf).2 hi]
      by_cases hev : isEvenNat i
      · rw [(def1 hiO).1 hev, (def1 hiO).1 hev]
      · rw [(def1 hiO).2 hev, (def1 hiO).2 hev]
    unfold WAYBEL_9.compNet NetStrPair
    simp only [hmap]
  rw [hcomp_eq]
  exact th7 hTP hTI hfa hfb

/-- `WAYBEL17:def 4` (`Def4`) — the canonical net `Net-Str D` associated with a subset `D ⊆ S`. -/
noncomputable def NetStrSubset {S : RelStr.{u}} {D : TarskiSet.{u}}
    (hDS : D ⊆ S.carrier) : WAYBEL_0.NetStr S.toOneSorted where
  carrier := D
  InternalRel := S.InternalRel ∩ ZFMISC_1.product D D
  internalRel_rel := fun _ hp => ((XBOOLE_0.def4 _ _ _).mp hp).2
  mapping := RELAT_1.id D
  mapping_fn := by
    have hid_fun : FUNCT_1.isFunction (RELAT_1.id D) := FUNCT_1.id_isFunction D
    refine ⟨⟨hid_fun, fun p hp => ?_⟩, fun _ => RELAT_1.th45.1, fun h0 => ?_⟩
    · obtain ⟨x, y, rfl⟩ := hid_fun.1 p hp
      have ⟨hxD, hxy⟩ := (RELAT_1.def10 D x y).mp hp
      exact ZFMISC_1.th87.mpr ⟨hxD, hxy ▸ hDS x hxD⟩
    · apply TARSKI.th1; intro p; constructor
      · intro hp; obtain ⟨x, y, rfl⟩ := hid_fun.1 p hp; have ⟨hxD, _⟩ := (RELAT_1.def10 D x y).mp hp; exact False.elim ((XBOOLE_0.empty_iff _).mp (h0 ▸ hDS x hxD))
      · intro hp; exact False.elim ((XBOOLE_0.empty_iff _).mp hp)

theorem NetStrSubset_le_iff {S : RelStr.{u}} {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier)
    {x y : TarskiSet.{u}} (hx : x ∈ D) (hy : y ∈ D) :
    ORDERS_2.le (NetStrSubset hDS).toRelStr x y ↔ ORDERS_2.le S x y := by
  change TARSKI.pair x y ∈ S.InternalRel ∩ ZFMISC_1.product D D ↔ ORDERS_2.le S x y
  rw [XBOOLE_0.def4]
  exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨hx, hy⟩⟩⟩

theorem NetStrSubset_apply {S : RelStr.{u}} {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier)
    {x : TarskiSet.{u}} (hx : x ∈ D) :
    WAYBEL_0.netApply (NetStrSubset hDS) x = x :=
  FUNCT_1.th18 hx

/-- `WAYBEL17:9` (`Th9`) — `(Net-Str D).mapping = (id S.carrier)|D`. -/
theorem th9 {S : RelStr.{u}} {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier) :
    (NetStrSubset hDS).mapping = RELAT_1.restrict (RELAT_1.id S.carrier) D := by
  apply TARSKI.th1; intro p
  change p ∈ RELAT_1.id D ↔ p ∈ RELAT_1.restrict (RELAT_1.id S.carrier) D
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := (FUNCT_1.id_isFunction D).1 p hp
    have ⟨hxD, hxy⟩ := (RELAT_1.def10 D x y).mp hp
    exact (RELAT_1.def11 (RELAT_1.id S.carrier) D x y).mpr
      ⟨hxD, (RELAT_1.def10 S.carrier x y).mpr ⟨hDS x hxD, hxy⟩⟩
  · intro hp
    obtain ⟨x, y, rfl⟩ := (RELAT_1.restrict_isRelation (RELAT_1.id S.carrier) D) p hp
    have ⟨hxD, hpS⟩ := (RELAT_1.def11 (RELAT_1.id S.carrier) D x y).mp hp
    have ⟨_, hxy⟩ := (RELAT_1.def10 S.carrier x y).mp hpS
    exact (RELAT_1.def10 D x y).mpr ⟨hxD, hxy⟩

/-- Cluster registrations: for a non-empty directed subset `D` of a reflexive (transitive) `RelStr`,
`Net-Str D` is non-empty, directed, reflexive, (transitive), and monotone. -/
theorem NetStrSubset_clusters {S : RelStr.{u}} (hSr : ORDERS_2.isReflexive S)
    {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected S D) :
    (NetStrSubset hDS).carrier ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isDirectedRelStr (NetStrSubset hDS).toRelStr ∧
    ORDERS_2.isReflexive (NetStrSubset hDS).toRelStr ∧
    WAYBEL_0.isMonotoneNet (NetStrSubset hDS) := by
  refine ⟨hDne, fun x y hx hy _ _ => ?_, fun x hx => (NetStrSubset_le_iff hDS hx hx).mpr (hSr x (hDS x hx)),
    fun x y hx hy hxy => ?_⟩
  · obtain ⟨z, _, hzD, hxz, hyz⟩ := hDdir x y (hDS x hx) (hDS y hy) hx hy
    exact ⟨z, hzD, hzD, (NetStrSubset_le_iff hDS hx hzD).mpr hxz, (NetStrSubset_le_iff hDS hy hzD).mpr hyz⟩
  · change ORDERS_2.le S (WAYBEL_0.netApply (NetStrSubset hDS) x) (WAYBEL_0.netApply (NetStrSubset hDS) y)
    rw [NetStrSubset_apply hDS hx, NetStrSubset_apply hDS hy]
    exact (NetStrSubset_le_iff hDS hx hy).mp hxy

theorem NetStrSubset_transitive {S : RelStr.{u}} (hSt : ORDERS_2.isTransitive S)
    {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier) :
    ORDERS_2.isTransitive (NetStrSubset hDS).toRelStr :=
  fun x y z hx hy hz hxy hyz =>
    (NetStrSubset_le_iff hDS hx hz).mpr
      (hSt x y z (hDS x hx) (hDS y hy) (hDS z hz)
        ((NetStrSubset_le_iff hDS hx hy).mp hxy)
        ((NetStrSubset_le_iff hDS hy hz).mp hyz))

/-- `WAYBEL17:Lm6` — for a monotone reflexive net `N` in an up-complete lattice `R`,
`lim_inf N = sup (rng N.mapping) R`. -/
theorem lm6 {R : RelStr.{u}} (hP : ORDERS_2.isPoset R) (_hup : WAYBEL_0.isUpComplete R)
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr R.toOneSorted}
    (_hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hNref : ORDERS_2.isReflexive N.toRelStr)
    (_hNdir : WAYBEL_0.isDirectedRelStr N.toRelStr)
    (hNmon : WAYBEL_0.isMonotoneNet N) :
    WAYBEL11.limInf N = YELLOW_0.sup (RELAT_1.rng N.mapping) R := by
  have hinf_eq : ∀ j, j ∈ N.carrier →
      YELLOW_0.inf (WAYBEL11.tailSet N j) R = WAYBEL_0.netApply N j := by
    intro j hj
    have hNj : WAYBEL_0.netApply N j ∈ R.carrier := WAYBEL_0.netApply_mem hRne N hj
    have hmem : WAYBEL_0.netApply N j ∈ WAYBEL11.tailSet N j :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hNj, j, hj, hNref j hj, rfl⟩
    have hle : LATTICE3.isLEThan R (WAYBEL_0.netApply N j) (WAYBEL11.tailSet N j) := by
      intro z _ hz
      obtain ⟨_, i, hi, hji, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact hNmon j i hj hi hji
    have hex : YELLOW_0.exInfOf (WAYBEL11.tailSet N j) R :=
      ⟨WAYBEL_0.netApply N j, hNj, hle, fun b _ hb => hb _ hNj hmem,
        fun a' ha' hle' hgr' => hP.2.2 a' _ ha' hNj (hle' _ hNj hmem) (hgr' _ hNj hle)⟩
    exact ((YELLOW_0.def10 hex).2.2.2 _ hNj hle (fun b _ hb => hb _ hNj hmem)).symm
  have hti : WAYBEL11.tailInfs N = RELAT_1.rng N.mapping := by
    apply TARSKI.th1; intro y
    unfold WAYBEL11.tailInfs
    rw [AXIOMS.sep_iff, RELAT_1.rng_iff]
    have hNf := FUNCT_2.functionOf_isFunction N.mapping_fn
    have hdom : RELAT_1.dom N.mapping = N.carrier := N.mapping_fn.2.1 hRne
    constructor
    · rintro ⟨_, j, hj, rfl⟩
      rw [hinf_eq j hj]
      exact ⟨j, (FUNCT_1.th1 hNf.2).mpr ⟨hdom ▸ hj, rfl⟩⟩
    · rintro ⟨j, hjy⟩
      have ⟨hjdom, hyEq⟩ := (FUNCT_1.th1 hNf.2).mp hjy
      have hj : j ∈ N.carrier := hdom ▸ hjdom
      have hyR : y ∈ R.carrier := hyEq ▸ WAYBEL_0.netApply_mem hRne N hj
      refine ⟨hyR, j, hj, ?_⟩
      rw [hinf_eq j hj]; exact hyEq
  unfold WAYBEL11.limInf
  rw [hti]

/-- `WAYBEL17:10` (`Th10`) — for a non-empty directed subset `D` of an up-complete lattice `S`,
`lim_inf (Net-Str D) = sup D`. -/
theorem th10 {S : RelStr.{u}} (hP : ORDERS_2.isPoset S) (hup : WAYBEL_0.isUpComplete S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected S D) :
    WAYBEL11.limInf (NetStrSubset hDS) = YELLOW_0.sup D S := by
  have hc := NetStrSubset_clusters hP.1 hDS hDne hDdir
  rw [lm6 hP hup hSne hc.1 hc.2.2.1 hc.2.1 hc.2.2.2]
  have hrng : RELAT_1.rng (NetStrSubset hDS).mapping = D := RELAT_1.th45.2
  rw [hrng]

-- =========================================================================
-- Section 4: Monotone Maps & lim_inf (Th11–Th20, Sch3, Lm7–Lm9, Cluster)
-- =========================================================================

/-- `WAYBEL17:11` (`Th11`) — if `f.(lim_inf N) ≤ lim_inf (f * N)` for every net `N` of `S`,
then `f` is monotone. -/
theorem th11 {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSI : LATTICE3.withInfima S)
    (hTP : ORDERS_2.isPoset T) (hTI : LATTICE3.withInfima T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hlim : ∀ N : WAYBEL_0.NetStr S.toOneSorted,
      WAYBEL_0.isNet N →
      ORDERS_2.le T (FUNCT_1.apply f (WAYBEL11.limInf N))
        (WAYBEL11.limInf (WAYBEL_9.compNet hSne hTne hf N))) :
    ORDERS_3.isMonotone S T f := by
  intro a b ha hb hab
  let N := NetStrPair ha hb
  have hNc := NetStrPair_cluster ha hb
  have hNet : WAYBEL_0.isNet N := ⟨hNc.2.1.2.1, hNc.2.2, hNc.1⟩
  have h1 := hlim N hNet
  rw [lm5 hSP hSI ha hb hab, th8 hSne hTne hTP hTI ha hb hf] at h1
  have hfa := fun_apply_mem hf hTne ha
  have hfb := fun_apply_mem hf hTne hb
  have hm := LATTICE3.posetMeet_spec hTI hfa hfb
  exact hTP.2.1 _ _ _ hfa hm.1 hfb h1 hm.2.2.1

/-- `WAYBEL17:sch 3` (`NetFraenkelS`) — Fraenkel image scheme with equal carriers. -/
theorem sch_NetFraenkelS {B B1 C : TopRelStr.{u}} {A : TarskiSet.{u} → TarskiSet.{u}}
    {f : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hf : FUNCT_1.isFunction f) (hdom : C.carrier ⊆ RELAT_1.dom f)
    (hB : B.carrier = B1.carrier)
    (hA : ∀ x, x ∈ B.carrier → P x → A x ∈ C.carrier) :
    RELAT_1.image f (AXIOMS.sep C.carrier (fun y => ∃ x, x ∈ B.carrier ∧ P x ∧ y = A x)) =
      AXIOMS.sep (RELAT_1.rng f) (fun z => ∃ x, x ∈ B1.carrier ∧ P x ∧ z = FUNCT_1.apply f (A x)) := by
  rw [sch_FuncFraenkelS hf hdom hA, hB]

/-- `WAYBEL17:12` (`Th12`) — if `f : S → T` is directed-sups-preserving between continuous
lower-bounded lattices, then `f.x = sup { f.w | w ≪ x }`. -/
theorem th12 {S T : RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hScont : WAYBEL_3.isContinuous S)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving S T f)
    {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    FUNCT_1.apply f x =
      YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w x ∧ y = FUNCT_1.apply f w)) T := by
  have hwb := hScont.1 x hx
  have hsub : WAYBEL_3.waybelow S x ⊆ S.carrier := WAYBEL_3.waybelow_sub S x
  have hex := (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hScont.2.1 _ hsub hwb.1 hwb.2
  have ⟨_, hsupImg⟩ := hdsp _ hsub hwb.1 hwb.2 hex
  have himg : RELAT_1.image f (WAYBEL_3.waybelow S x) =
      AXIOMS.sep T.carrier (fun y => ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w x ∧ y = FUNCT_1.apply f w) := by
    apply TARSKI.th1; intro y
    rw [mem_image_iff hf hTne hsub, AXIOMS.sep_iff]
    constructor
    · rintro ⟨w, hwW, rfl⟩
      have hwS := hsub w hwW
      exact ⟨fun_apply_mem hf hTne hwS, w, hwS, (WAYBEL_3.th7 hwS).mp hwW, rfl⟩
    · rintro ⟨_, w, hwS, hwx, rfl⟩
      exact ⟨w, (WAYBEL_3.th7 hwS).mpr hwx, rfl⟩
  rw [← himg, hsupImg, ← hScont.2.2 x hx]

/-- `WAYBEL17:13` (`Th13`) — if `f.x = sup { f.w | w ≪ x }` for all `x ∈ S` (with `T`
up-complete and `S` continuous), then `f` is monotone. -/
theorem th13 {S T : RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hrep : ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w x ∧ y = FUNCT_1.apply f w)) T) :
    ORDERS_3.isMonotone S T f := by
  intro x y hx hy hxy
  rw [hrep x hx, hrep y hy]
  have hexX := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun y => ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w x ∧ y = FUNCT_1.apply f w))).1
  have hexY := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z => ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w y ∧ z = FUNCT_1.apply f w))).1
  refine (YELLOW_0.def9 hexX).2.2.1 _ (YELLOW_0.def9 hexY).1 fun z hz hzX => ?_
  obtain ⟨_, w, hwS, hwx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hzX
  have hwy : WAYBEL_3.isWayBelow S w y := WAYBEL_3.th2 hSP.2.1 hwS hwS hx hy (hSP.1 w hwS) hwx hxy
  exact (YELLOW_0.def9 hexY).2.1 _ (fun_apply_mem hf hTne hwS)
    ((AXIOMS.sep_iff _ _ _).mpr ⟨fun_apply_mem hf hTne hwS, w, hwS, hwy, rfl⟩)

/-- `WAYBEL17:14` (`Th14`) — if `f.x = sup { f.w | w ≪ x }` for all `x ∈ S`, then
`y ≪ f.x ↔ ∃ w ≪ x, y ≪ f.w`. -/
theorem th14 {S T : RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hScont : WAYBEL_3.isContinuous S)
    (hTL : WAYBEL_0.isLATTICE T) (hTC : LATTICE3.isCompletePoset T) (hTcont : WAYBEL_3.isContinuous T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hrep : ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y => ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w x ∧ y = FUNCT_1.apply f w)) T)
    {x y : TarskiSet.{u}} (hx : x ∈ S.carrier) (hy : y ∈ T.carrier) :
    WAYBEL_3.isWayBelow T y (FUNCT_1.apply f x) ↔
      ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w x ∧ WAYBEL_3.isWayBelow T y (FUNCT_1.apply f w) := by
  have hTP := hTL.2.2
  have hmon := th13 hTne hSP hTP hTC hf hrep
  constructor
  · intro hyfx
    have hfx : FUNCT_1.apply f x ∈ T.carrier := fun_apply_mem hf hTne hx
    obtain ⟨z, hzT, hyz, hzfx⟩ := WAYBEL_4.th52 hTL hTC hTcont hy hfx hyfx
    let D := AXIOMS.sep T.carrier (fun v => ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S w x ∧ v = FUNCT_1.apply f w)
    have hDsub : D ⊆ T.carrier := fun _ hv => ((AXIOMS.sep_iff _ _ _).mp hv).1
    have hwb := hScont.1 x hx
    have hDne : D ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨w0, hw0⟩ := XBOOLE_0.th7 hwb.1
      have hw0S := WAYBEL_3.waybelow_sub S x w0 hw0
      have hm : FUNCT_1.apply f w0 ∈ D :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨fun_apply_mem hf hTne hw0S, w0, hw0S, (WAYBEL_3.th7 hw0S).mp hw0, rfl⟩
      intro h0; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
    have hDdir : WAYBEL_0.isDirected T D := by
      intro v1 v2 _ _ hv1 hv2
      obtain ⟨_, w1, hw1S, hw1x, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hv1
      obtain ⟨_, w2, hw2S, hw2x, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hv2
      obtain ⟨w3, hw3S, hw3W, hw13, hw23⟩ := hwb.2 w1 w2 hw1S hw2S ((WAYBEL_3.th7 hw1S).mpr hw1x) ((WAYBEL_3.th7 hw2S).mpr hw2x)
      exact ⟨FUNCT_1.apply f w3, fun_apply_mem hf hTne hw3S,
        (AXIOMS.sep_iff _ _ _).mpr ⟨fun_apply_mem hf hTne hw3S, w3, hw3S, (WAYBEL_3.th7 hw3S).mp hw3W, rfl⟩,
        hmon w1 w3 hw1S hw3S hw13, hmon w2 w3 hw2S hw3S hw23⟩
    have hz_le : ORDERS_2.le T (FUNCT_1.apply f x) (YELLOW_0.sup D T) := by rw [← hrep x hx]; exact hTP.1 _ hfx
    obtain ⟨v, hvT, hvD, hzv⟩ := hzfx D hDsub hDne hDdir hz_le
    obtain ⟨_, w, hwS, hwx, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hvD
    exact ⟨w, hwS, hwx, WAYBEL_3.th2 hTP.2.1 hy hy hzT hvT (hTP.1 y hy) hyz hzv⟩
  · rintro ⟨w, hwS, hwx, hyfw⟩
    have hwx_le : ORDERS_2.le S w x := WAYBEL_3.th1 hSP.1 hSP.2.2 hx hwx
    exact WAYBEL_3.th2 hTP.2.1 hy hy (fun_apply_mem hf hTne hwS) (fun_apply_mem hf hTne hx)
      (hTP.1 y hy) hyfw (hmon w x hwS hx hwx_le)

/-- `WAYBEL17:15` (`Th15`) — for a monotone function `f : S → T`, `sup (f.:D) ≤ f.(sup D)`. -/
theorem th15 {S T : RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {D f : TarskiSet.{u}} (hDS : D ⊆ S.carrier)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f)
    (hexS : YELLOW_0.exSupOf D S) (hexT : YELLOW_0.exSupOf (RELAT_1.image f D) T) :
    ORDERS_2.le T (YELLOW_0.sup (RELAT_1.image f D) T) (FUNCT_1.apply f (YELLOW_0.sup D S)) := by
  have hsupS : YELLOW_0.sup D S ∈ S.carrier := (YELLOW_0.def9 hexS).1
  refine (YELLOW_0.def9 hexT).2.2.1 _ (fun_apply_mem hf hTne hsupS) fun y _ hy => ?_
  obtain ⟨x, hxD, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy
  exact hmon x _ (hDS x hxD) hsupS ((YELLOW_0.def9 hexS).2.1 x (hDS x hxD) hxD)

/-- `WAYBEL17:16` (`Th16`) — directed-subset variant of `Th15`. -/
theorem th16 {S T : RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTup : WAYBEL_0.isUpComplete T)
    {D f : TarskiSet.{u}} (hDS : D ⊆ S.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected S D)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f) :
    ORDERS_2.le T (YELLOW_0.sup (RELAT_1.image f D) T) (FUNCT_1.apply f (YELLOW_0.sup D S)) := by
  have hexS := (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup D hDS hDne hDdir
  have hfD_sub : RELAT_1.image f D ⊆ T.carrier := fun y hy => by
    obtain ⟨x, hxD, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy
    exact fun_apply_mem hf hTne (hDS x hxD)
  have hfD_ne : RELAT_1.image f D ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    have hm : FUNCT_1.apply f d ∈ RELAT_1.image f D := (mem_image_iff hf hTne hDS).mpr ⟨d, hdD, rfl⟩
    intro h0; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hfD_dir : WAYBEL_0.isDirected T (RELAT_1.image f D) := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨x1, hx1, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy1
    obtain ⟨x2, hx2, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy2
    obtain ⟨z, hzS, hzD, hx1z, hx2z⟩ := hDdir x1 x2 (hDS x1 hx1) (hDS x2 hx2) hx1 hx2
    exact ⟨FUNCT_1.apply f z, fun_apply_mem hf hTne hzS,
      (mem_image_iff hf hTne hDS).mpr ⟨z, hzD, rfl⟩,
      hmon x1 z (hDS x1 hx1) hzS hx1z, hmon x2 z (hDS x2 hx2) hzS hx2z⟩
  have hexT := (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ hfD_sub hfD_ne hfD_dir
  exact th15 hTne hDS hf hmon hexS hexT

/-- `WAYBEL17:17` (unlabeled `Th17`) — dual of `Th15`: for monotone `f`, `f.(inf D) ≤ inf (f.:D)`. -/
theorem th17 {S T : RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {D f : TarskiSet.{u}} (hDS : D ⊆ S.carrier)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f)
    (hexS : YELLOW_0.exInfOf D S) (hexT : YELLOW_0.exInfOf (RELAT_1.image f D) T) :
    ORDERS_2.le T (FUNCT_1.apply f (YELLOW_0.inf D S)) (YELLOW_0.inf (RELAT_1.image f D) T) := by
  have hinfS : YELLOW_0.inf D S ∈ S.carrier := (YELLOW_0.def10 hexS).1
  refine (YELLOW_0.def10 hexT).2.2.1 _ (fun_apply_mem hf hTne hinfS) fun y _ hy => ?_
  obtain ⟨x, hxD, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy
  exact hmon _ x hinfS (hDS x hxD) ((YELLOW_0.def10 hexS).2.1 x (hDS x hxD) hxD)

/-- `WAYBEL17:Lm7` — complete-lattice special case of `Th17`. -/
theorem lm7 {S T : RelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSC : LATTICE3.isCompletePoset S)
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {D f : TarskiSet.{u}} (hDS : D ⊆ S.carrier)
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f) :
    ORDERS_2.le T (FUNCT_1.apply f (YELLOW_0.inf D S)) (YELLOW_0.inf (RELAT_1.image f D) T) :=
  th17 hTne hDS hf hmon (YELLOW_0.th17 hSC hSP.2.2 D).2 (YELLOW_0.th17 hTC hTP.2.2 _).2

/-- `WAYBEL17:18` (`Th18`) — if `f` is monotone and `N` is a monotone net, then `f * N` is monotone. -/
theorem th18 {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f)
    {N : WAYBEL_0.NetStr S.toOneSorted} (hNmon : WAYBEL_0.isMonotoneNet N) :
    WAYBEL_0.isMonotoneNet (WAYBEL_9.compNet hSne hTne hf N) := by
  intro i j hi hj hij
  have hNf := FUNCT_2.functionOf_isFunction N.mapping_fn
  have hff := FUNCT_2.functionOf_isFunction hf
  have hdomC : RELAT_1.dom (WAYBEL_9.compNet hSne hTne hf N).mapping = N.carrier :=
    (WAYBEL_9.compNet hSne hTne hf N).mapping_fn.2.1 hTne
  show ORDERS_2.le T (FUNCT_1.apply (RELAT_1.comp N.mapping f) i) (FUNCT_1.apply (RELAT_1.comp N.mapping f) j)
  rw [FUNCT_1.th12 hNf.2 hff.2 (hdomC.symm ▸ hi), FUNCT_1.th12 hNf.2 hff.2 (hdomC.symm ▸ hj)]
  exact hmon _ _ (WAYBEL_0.netApply_mem hSne N hi) (WAYBEL_0.netApply_mem hSne N hj) (hNmon i j hi hj hij)

/-- Cluster registration: `f * N` is monotone when `f` and `N` are monotone. -/
theorem compNet_monotone {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f)
    {N : WAYBEL_0.NetStr S.toOneSorted} (hNmon : WAYBEL_0.isMonotoneNet N) :
    WAYBEL_0.isMonotoneNet (WAYBEL_9.compNet hSne hTne hf N) :=
  th18 hSne hTne hf hmon hNmon

/-- `WAYBEL17:19` (unlabeled `Th19`) — if `f.(lim_inf N) ≤ lim_inf (f * N)` for all nets `N`,
then `sup (f.:D) = f.(sup D)` for every non-empty directed `D`. -/
theorem th19 {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSI : LATTICE3.withInfima S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTI : LATTICE3.withInfima T) (hTup : WAYBEL_0.isUpComplete T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hlim : ∀ N : WAYBEL_0.NetStr S.toOneSorted,
      WAYBEL_0.isNet N →
      ORDERS_2.le T (FUNCT_1.apply f (WAYBEL11.limInf N))
        (WAYBEL11.limInf (WAYBEL_9.compNet hSne hTne hf N)))
    {D : TarskiSet.{u}} (hDS : D ⊆ S.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected S D) :
    YELLOW_0.sup (RELAT_1.image f D) T = FUNCT_1.apply f (YELLOW_0.sup D S) := by
  have hmon := th11 hSne hTne hSP hSI hTP hTI hf hlim
  have hle1 := th16 hTne hSP hSup hTP hTup hDS hDne hDdir hf hmon
  let N := NetStrSubset hDS
  have hNc := NetStrSubset_clusters hSP.1 hDS hDne hDdir
  have hNet : WAYBEL_0.isNet N := ⟨NetStrSubset_transitive hSP.2.1 hDS, hNc.2.1, hNc.1⟩
  have hle2 := hlim N hNet
  rw [th10 hSP hSup hSne hDS hDne hDdir] at hle2
  have hCmon := th18 hSne hTne hf hmon hNc.2.2.2
  rw [lm6 hTP hTup hTne hNc.1 hNc.2.2.1 hNc.2.1 hCmon] at hle2
  have hrng : RELAT_1.rng (WAYBEL_9.compNet hSne hTne hf N).mapping = RELAT_1.image f D := by
    apply TARSKI.th1; intro y
    rw [RELAT_1.rng_iff, mem_image_iff hf hTne hDS]
    have hNf := FUNCT_2.functionOf_isFunction N.mapping_fn
    have hff := FUNCT_2.functionOf_isFunction hf
    have hCf := FUNCT_2.functionOf_isFunction (WAYBEL_9.compNet hSne hTne hf N).mapping_fn
    have hdomC : RELAT_1.dom (WAYBEL_9.compNet hSne hTne hf N).mapping = D :=
      (WAYBEL_9.compNet hSne hTne hf N).mapping_fn.2.1 hTne
    constructor
    · rintro ⟨d, hdy⟩
      have ⟨hddom, hyEq⟩ := (FUNCT_1.th1 hCf.2).mp hdy
      have hdD : d ∈ D := hdomC ▸ hddom
      refine ⟨d, hdD, ?_⟩
      have hNd : FUNCT_1.apply N.mapping d = d := FUNCT_1.th18 hdD
      rw [hyEq]; change FUNCT_1.apply (RELAT_1.comp N.mapping f) d = FUNCT_1.apply f d
      rw [FUNCT_1.th12 hNf.2 hff.2 hddom, hNd]
    · rintro ⟨d, hdD, rfl⟩
      have hNd : FUNCT_1.apply N.mapping d = d := FUNCT_1.th18 hdD
      refine ⟨d, (FUNCT_1.th1 hCf.2).mpr ⟨hdomC ▸ hdD, ?_⟩⟩
      change FUNCT_1.apply f d = FUNCT_1.apply (RELAT_1.comp N.mapping f) d
      rw [FUNCT_1.th12 hNf.2 hff.2 (hdomC ▸ hdD), hNd]
  rw [hrng] at hle2
  have hexS := (WAYBEL_0.th75 hSP.1 hSP.2.2).mp hSup D hDS hDne hDdir
  have hsupS_mem := fun_apply_mem hf hTne (YELLOW_0.def9 hexS).1
  have hfD_sub : RELAT_1.image f D ⊆ T.carrier := fun y hy => by
    obtain ⟨x, hxD, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy
    exact fun_apply_mem hf hTne (hDS x hxD)
  have hfD_ne : RELAT_1.image f D ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    have hm : FUNCT_1.apply f d ∈ RELAT_1.image f D := (mem_image_iff hf hTne hDS).mpr ⟨d, hdD, rfl⟩
    intro h0; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hfD_dir : WAYBEL_0.isDirected T (RELAT_1.image f D) := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨x1, hx1, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy1
    obtain ⟨x2, hx2, rfl⟩ := (mem_image_iff hf hTne hDS).mp hy2
    obtain ⟨z, hzS, hzD, hx1z, hx2z⟩ := hDdir x1 x2 (hDS x1 hx1) (hDS x2 hx2) hx1 hx2
    exact ⟨FUNCT_1.apply f z, fun_apply_mem hf hTne hzS,
      (mem_image_iff hf hTne hDS).mpr ⟨z, hzD, rfl⟩,
      hmon x1 z (hDS x1 hx1) hzS hx1z, hmon x2 z (hDS x2 hx2) hzS hx2z⟩
  have hexT := (WAYBEL_0.th75 hTP.1 hTP.2.2).mp hTup _ hfD_sub hfD_ne hfD_dir
  exact hTP.2.2 _ _ (YELLOW_0.def9 hexT).1 hsupS_mem hle1 hle2

/-- `WAYBEL17:Lm8` — if `f.(lim_inf N) ≤ lim_inf (f * N)` for all nets `N`, then `f` is
directed-sups-preserving. -/
theorem lm8 {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSI : LATTICE3.withInfima S) (hSup : WAYBEL_0.isUpComplete S)
    (hTP : ORDERS_2.isPoset T) (hTI : LATTICE3.withInfima T) (hTC : LATTICE3.isCompletePoset T)
    (hTup : WAYBEL_0.isUpComplete T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hlim : ∀ N : WAYBEL_0.NetStr S.toOneSorted,
      WAYBEL_0.isNet N →
      ORDERS_2.le T (FUNCT_1.apply f (WAYBEL11.limInf N))
        (WAYBEL11.limInf (WAYBEL_9.compNet hSne hTne hf N))) :
    WAYBEL_0.isDirectedSupsPreserving S T f := by
  intro D hDS hDne hDdir _
  exact ⟨(YELLOW_0.th17 hTC hTP.2.2 _).1,
    th19 hSne hTne hSP hSI hSup hTP hTI hTup hf hlim hDS hDne hDdir⟩

/-- `WAYBEL17:20` (`Th20`) — for monotone `f` between complete lattices,
`f.(inf { N.k | k ≥ j }) ≤ inf { (f*N).l | l ≥ j }`. -/
theorem th20 {S T : RelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSC : LATTICE3.isCompletePoset S)
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f)
    {N : WAYBEL_0.NetStr S.toOneSorted} {j : TarskiSet.{u}} :
    ORDERS_2.le T (FUNCT_1.apply f (YELLOW_0.inf (WAYBEL11.tailSet N j) S))
      (YELLOW_0.inf (WAYBEL11.tailSet (WAYBEL_9.compNet hSne hTne hf N) j) T) := by
  have hsub : WAYBEL11.tailSet N j ⊆ S.carrier := fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
  have himg : RELAT_1.image f (WAYBEL11.tailSet N j) =
      WAYBEL11.tailSet (WAYBEL_9.compNet hSne hTne hf N) j := by
    apply TARSKI.th1; intro y
    rw [mem_image_iff hf hTne hsub]
    unfold WAYBEL11.tailSet
    rw [AXIOMS.sep_iff]
    have hNf := FUNCT_2.functionOf_isFunction N.mapping_fn
    have hff := FUNCT_2.functionOf_isFunction hf
    have hdomC : RELAT_1.dom (WAYBEL_9.compNet hSne hTne hf N).mapping = N.carrier :=
      (WAYBEL_9.compNet hSne hTne hf N).mapping_fn.2.1 hTne
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzS, i, hi, hji, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      refine ⟨fun_apply_mem hf hTne hzS, i, hi, hji, ?_⟩
      change FUNCT_1.apply (RELAT_1.comp N.mapping f) i = _
      exact FUNCT_1.th12 hNf.2 hff.2 (hdomC.symm ▸ hi)
    · rintro ⟨_, i, hi, hji, rfl⟩
      refine ⟨FUNCT_1.apply N.mapping i,
        (AXIOMS.sep_iff _ _ _).mpr ⟨WAYBEL_0.netApply_mem hSne N hi, i, hi, hji, rfl⟩, ?_⟩
      change FUNCT_1.apply (RELAT_1.comp N.mapping f) i = _
      exact FUNCT_1.th12 hNf.2 hff.2 (hdomC.symm ▸ hi)
  rw [← himg]
  exact lm7 hTne hSP hSC hTP hTC hsub hf hmon

/-- `WAYBEL17:Lm9` — a continuous function between complete Scott TopLattices satisfies
`f.(lim_inf N) ≤ lim_inf (f * N)` for every net `N`. -/
theorem lm9 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f)
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hNet : WAYBEL_0.isNet N) :
    ORDERS_2.le T.toRelStr (FUNCT_1.apply f (WAYBEL11.limInf (R := S.toRelStr) N))
      (WAYBEL11.limInf (R := T.toRelStr) (WAYBEL_9.compNet (S := S.toRelStr.toOneSorted) (T := T.toRelStr.toOneSorted) hSne hTne hf N)) := by
  have hmon := th4 hSP hSup hSSc hTP hTup hTSc hTne hf hcont
  let M : WAYBEL_0.NetStr T.toRelStr.toOneSorted := WAYBEL_9.compNet (S := S.toRelStr.toOneSorted) (T := T.toRelStr.toOneSorted) hSne hTne hf N
  have hlimM : WAYBEL11.limInf M ∈ T.toRelStr.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th17 hTC hTP.2.2 (WAYBEL11.tailInfs M)).1).1
  have hcl : PRE_TOPC.isClosed T.toTopStruct (WAYBEL_0.downarrowPt T.toRelStr (WAYBEL11.limInf M)) :=
    lm3 hTP hTup hTSc hlimM
  have hpre_cl := hcont _ (WAYBEL_0.downarrow_sub T.toRelStr _) hcl
  have hpre_sub : RELAT_1.invimage f (WAYBEL_0.downarrowPt T.toRelStr (WAYBEL11.limInf M)) ⊆ S.toRelStr.carrier :=
    invimage_sub_dom hf
  have hdir_cl := ((WAYBEL11.th7 hSP hSup hSSc hpre_sub).mp hpre_cl).2
  have hti_sub : WAYBEL11.tailInfs N ⊆ S.carrier := fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1
  have hti_ne : WAYBEL11.tailInfs N ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨j0, hj0⟩ := XBOOLE_0.th7 hNet.2.2
    have hm : YELLOW_0.inf (WAYBEL11.tailSet N j0) S.toRelStr ∈ WAYBEL11.tailInfs N :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 (YELLOW_0.th17 hSC hSP.2.2 (WAYBEL11.tailSet N j0)).2).1, j0, hj0, rfl⟩
    intro h0; rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm
  have hti_dir : WAYBEL_0.isDirected S.toRelStr (WAYBEL11.tailInfs N) := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨_, j1, hj1, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy1
    obtain ⟨_, j2, hj2, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy2
    obtain ⟨j3, hj3, _, hj13, hj23⟩ := hNet.2.1 j1 j2 hj1 hj2 hj1 hj2
    have h13 : WAYBEL11.tailSet N j3 ⊆ WAYBEL11.tailSet N j1 := fun z hz => by
      obtain ⟨hzS, i, hi, hj3i, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hzS, i, hi, hNet.1 j1 j3 i hj1 hj3 hi hj13 hj3i, rfl⟩
    have h23 : WAYBEL11.tailSet N j3 ⊆ WAYBEL11.tailSet N j2 := fun z hz => by
      obtain ⟨hzS, i, hi, hj3i, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hzS, i, hi, hNet.1 j2 j3 i hj2 hj3 hi hj23 hj3i, rfl⟩
    have hex1 := (YELLOW_0.th17 hSC hSP.2.2 (WAYBEL11.tailSet N j1)).2
    have hex2 := (YELLOW_0.th17 hSC hSP.2.2 (WAYBEL11.tailSet N j2)).2
    have hex3 := (YELLOW_0.th17 hSC hSP.2.2 (WAYBEL11.tailSet N j3)).2
    refine ⟨YELLOW_0.inf (WAYBEL11.tailSet N j3) S.toRelStr, (YELLOW_0.def10 hex3).1,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 hex3).1, j3, hj3, rfl⟩, ?_, ?_⟩
    · exact (YELLOW_0.def10 hex3).2.2.1 _ (YELLOW_0.def10 hex1).1 fun z hz hz3 =>
        (YELLOW_0.def10 hex1).2.1 z hz (h13 z hz3)
    · exact (YELLOW_0.def10 hex3).2.2.1 _ (YELLOW_0.def10 hex2).1 fun z hz hz3 =>
        (YELLOW_0.def10 hex2).2.1 z hz (h23 z hz3)
  have hti_in : WAYBEL11.tailInfs N ⊆ RELAT_1.invimage f (WAYBEL_0.downarrowPt T.toRelStr (WAYBEL11.limInf M)) := by
    intro y hy
    obtain ⟨hyS, j, hj, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hy
    refine (mem_invimage_iff hf hTne).mpr ⟨hyS, (WAYBEL_0.th17 hlimM (fun_apply_mem hf hTne hyS)).mpr ?_⟩
    have h20 := th20 hSne hTne hSP hSC hTP hTC hf hmon (N := N) (j := j)
    have hMj_mem : YELLOW_0.inf (WAYBEL11.tailSet M j) T.toRelStr ∈ WAYBEL11.tailInfs M :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 (YELLOW_0.th17 hTC hTP.2.2 _).2).1, j, hj, rfl⟩
    have hMj_le : ORDERS_2.le T.toRelStr (YELLOW_0.inf (WAYBEL11.tailSet M j) T.toRelStr) (WAYBEL11.limInf M) :=
      (YELLOW_0.def9 (YELLOW_0.th17 hTC hTP.2.2 _).1).2.1 _
        (YELLOW_0.def10 (YELLOW_0.th17 hTC hTP.2.2 _).2).1 hMj_mem
    exact hTP.2.1 _ _ _ (fun_apply_mem hf hTne hyS)
      (YELLOW_0.def10 (YELLOW_0.th17 hTC hTP.2.2 _).2).1 hlimM h20 hMj_le
  have hsup_in := hdir_cl (WAYBEL11.tailInfs N) hti_sub hti_ne hti_dir hti_in
  have hlimN : WAYBEL11.limInf N ∈ S.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hSC hSP.2.2 _).1).1
  exact (WAYBEL_0.th17 hlimM (fun_apply_mem hf hTne hlimN)).mp ((mem_invimage_iff hf hTne).mp hsup_in).2


/-! ## Scott-Open Basis and Characterization of Continuous Functions (Lm10–Lm19, Th21–Th29) -/

/-- `WAYBEL17:Lm10` — in a continuous Scott TopLattice, if `p ∈ S` and `S` is open,
then there exists `u ≪ p` with `u ∈ S`. -/
theorem lm10 {L : TopRelStr.{u}}
    (_hP : ORDERS_2.isPoset L.toRelStr) (hcont : WAYBEL_3.isContinuous L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    {p S : TarskiSet.{u}} (hp : p ∈ L.carrier) (hSL : S ⊆ L.carrier)
    (hSop : PRE_TOPC.isOpen L.toTopStruct S) (hpS : p ∈ S) :
    ∃ u, u ∈ L.carrier ∧ WAYBEL_3.isWayBelow L.toRelStr u p ∧ u ∈ S := by
  have hwb := hcont.1 p hp
  have hinacc :=
    ((hSc S hSL).mp hSop).1
  have hsup : YELLOW_0.sup (WAYBEL_3.waybelow L.toRelStr p) L.toRelStr = p :=
    (hcont.2.2 p hp).symm
  have hmeet := hinacc (WAYBEL_3.waybelow L.toRelStr p) (WAYBEL_3.waybelow_sub L.toRelStr p)
    hwb.1 hwb.2 (hsup.symm ▸ hpS)
  obtain ⟨u, hu⟩ := XBOOLE_0.th7 hmeet
  have ⟨huW, huS⟩ := (XBOOLE_0.def4 _ _ u).mp hu
  have huL := WAYBEL_3.waybelow_sub L.toRelStr p u huW
  exact ⟨u, huL, (WAYBEL_3.th7 huL).mp huW, huS⟩

/-- `WAYBEL17:Lm11` — in a continuous complete Scott TopLattice, `wayabove x` is open. -/
theorem lm11 {L : TopRelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L.toRelStr) (hC : LATTICE3.isCompletePoset L.toRelStr)
    (hcont : WAYBEL_3.isContinuous L.toRelStr) (hSc : WAYBEL11.isScott L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    PRE_TOPC.isOpen L.toTopStruct (WAYBEL_3.wayabove L.toRelStr x) := by
  have hP := hL.2.2
  refine (hSc _ (WAYBEL_3.wayabove_sub L.toRelStr x)).mpr ⟨?_, (WAYBEL_3.reg_waybelow_lower_wayabove_upper hP.1 hP.2.1 hx).2⟩
  intro D hDL hDne hDdir hsupW
  have hsupL : YELLOW_0.sup D L.toRelStr ∈ L.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 D).1).1
  have hx_sup : WAYBEL_3.isWayBelow L.toRelStr x (YELLOW_0.sup D L.toRelStr) :=
    (WAYBEL_3.th8 hsupL).mp hsupW
  obtain ⟨z, hzL, hxz, hz_sup⟩ := WAYBEL_4.th52 hL hC hcont hx hsupL hx_sup
  obtain ⟨d, hdL, hdD, hzd⟩ := hz_sup D hDL hDne hDdir (hP.1 _ hsupL)
  have hxd : WAYBEL_3.isWayBelow L.toRelStr x d :=
    WAYBEL_3.th2 hP.2.1 hx hx hzL hdL (hP.1 x hx) hxz hzd
  intro h0
  have hm : d ∈ D ∩ WAYBEL_3.wayabove L.toRelStr x :=
    (XBOOLE_0.def4 _ _ d).mpr ⟨hdD, (WAYBEL_3.th8 hdL).mpr hxd⟩
  rw [h0] at hm; exact (XBOOLE_0.empty_iff _).mp hm

/-- `WAYBEL17:Lm12` — `{ wayabove q | q ≪ p }` is a neighborhood basis at `p`. -/
theorem lm12 {L : TopRelStr.{u}}
    (hL : WAYBEL_0.isLATTICE L.toRelStr) (hC : LATTICE3.isCompletePoset L.toRelStr)
    (hcont : WAYBEL_3.isContinuous L.toRelStr) (hSc : WAYBEL11.isScott L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    YELLOW_8.isBasisAt L.toTopStruct p
      (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun e => ∃ q, q ∈ L.carrier ∧ WAYBEL_3.isWayBelow L.toRelStr q p ∧ e = WAYBEL_3.wayabove L.toRelStr q)) := by
  have hP := hL.2.2
  let X := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun e => ∃ q, q ∈ L.carrier ∧ WAYBEL_3.isWayBelow L.toRelStr q p ∧ e = WAYBEL_3.wayabove L.toRelStr q)
  have hXsub : X ⊆ ZFMISC_1.bool L.carrier := fun _ he => ((AXIOMS.sep_iff _ _ _).mp he).1
  have hXop : TOPS_2.isOpenFamily L.toTopStruct X := by
    intro e he
    obtain ⟨_, q, hqL, _, rfl⟩ := (AXIOMS.sep_iff _ _ e).mp he
    exact lm11 hL hC hcont hSc hqL
  have hpInt : p ∈ SETFAM_1.Intersect L.carrier X := by
    by_cases hXne : X = (∅ : TarskiSet.{u})
    · rw [hXne, SETFAM_1.def9_empty L.carrier]; exact hp
    · rw [SETFAM_1.def9 hXne, SETFAM_1.def1 hXne]
      intro e he
      obtain ⟨_, q, _, hqp, rfl⟩ := (AXIOMS.sep_iff _ _ e).mp he
      exact (WAYBEL_3.th8 hp).mpr hqp
  refine ⟨hXsub, hXop, hpInt, fun S hSL hSop hpS => ?_⟩
  obtain ⟨u, huL, hup, huS⟩ := lm10 hP hcont hSc hp hSL hSop hpS
  have hSup : WAYBEL_0.isUpper L.toRelStr S := ((hSc S hSL).mp hSop).2
  refine ⟨WAYBEL_3.wayabove L.toRelStr u,
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (WAYBEL_3.wayabove_sub L.toRelStr u), u, huL, hup, rfl⟩,
    fun z hz => ?_⟩
  have hzL := WAYBEL_3.wayabove_sub L.toRelStr u z hz
  have huz : ORDERS_2.le L.toRelStr u z :=
    WAYBEL_3.th1 hP.1 hP.2.2 hzL ((WAYBEL_3.th8 hzL).mp hz)
  exact hSup u z huL hzL huS huz

/-- `WAYBEL17:Lm13` — `{ wayabove x | x ∈ T }` is a basis of `T`. -/
theorem lm13 {T : TopRelStr.{u}}
    (hL : WAYBEL_0.isLATTICE T.toRelStr) (hC : LATTICE3.isCompletePoset T.toRelStr)
    (hcont : WAYBEL_3.isContinuous T.toRelStr) (hSc : WAYBEL11.isScott T) :
    CANTOR_1.isBasis T.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool T.carrier)
        (fun e => ∃ x, x ∈ T.carrier ∧ e = WAYBEL_3.wayabove T.toRelStr x)) := by
  let B := AXIOMS.sep (ZFMISC_1.bool T.carrier)
    (fun e => ∃ x, x ∈ T.carrier ∧ e = WAYBEL_3.wayabove T.toRelStr x)
  refine YELLOW_8.th14 (fun e he => ?_) (fun p hp => ?_)
  · obtain ⟨_, x, hxT, rfl⟩ := (AXIOMS.sep_iff _ _ e).mp he
    exact lm11 hL hC hcont hSc hxT
  · refine ⟨AXIOMS.sep (ZFMISC_1.bool T.carrier)
      (fun e => ∃ q, q ∈ T.carrier ∧ WAYBEL_3.isWayBelow T.toRelStr q p ∧ e = WAYBEL_3.wayabove T.toRelStr q),
      lm12 hL hC hcont hSc hp, fun e he => ?_⟩
    obtain ⟨heb, q, hqT, _, rfl⟩ := (AXIOMS.sep_iff _ _ e).mp he
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨heb, q, hqT, rfl⟩

/-- `WAYBEL17:Lm14` — `Int S = union { wayabove x | wayabove x ⊆ S }`. -/
theorem lm14 {T : TopRelStr.{u}}
    (hTop : PRE_TOPC.isTopSpace T.toTopStruct)
    (hL : WAYBEL_0.isLATTICE T.toRelStr) (hC : LATTICE3.isCompletePoset T.toRelStr)
    (hcont : WAYBEL_3.isContinuous T.toRelStr) (hSc : WAYBEL11.isScott T)
    {S : TarskiSet.{u}} (hST : S ⊆ T.carrier) :
    TOPS_1.Int T.toTopStruct S =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool T.carrier)
        (fun e => ∃ x, x ∈ T.carrier ∧ WAYBEL_3.wayabove T.toRelStr x ⊆ S ∧ e = WAYBEL_3.wayabove T.toRelStr x)) := by
  have hB := lm13 hL hC hcont hSc
  rw [YELLOW_8.th11 hTop hB hST]
  congr 1
  apply TARSKI.th1; intro G
  simp only [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hGb, ⟨_, x, hxT, rfl⟩, hGS⟩
    exact ⟨hGb, x, hxT, hGS, rfl⟩
  · rintro ⟨hGb, x, hxT, hxS, rfl⟩
    exact ⟨hGb, ⟨hGb, x, hxT, rfl⟩, hxS⟩

/-- `WAYBEL17:Lm15` — if `∀ x y, y ≪ f.x ↔ ∃ w ≪ x, y ≪ f.w`, then `f` is continuous. -/
theorem lm15 {S T : TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hScont : WAYBEL_3.isContinuous S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTcont : WAYBEL_3.isContinuous T.toRelStr)
    (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hwb : ∀ x y, x ∈ S.carrier → y ∈ T.carrier →
      (WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f x) ↔
        ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧
          WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f w))) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f := by
  have hSP := hSL.2.2
  refine (TOPS_2.th43 hf (fun h0 => False.elim (hTne h0))).mpr fun U hUT hUop => ?_
  have hfU_sub : RELAT_1.invimage f U ⊆ S.carrier := invimage_sub_dom hf
  have hInt_eq : TOPS_1.Int S.toTopStruct (RELAT_1.invimage f U) = RELAT_1.invimage f U := by
    apply TARSKI.th1; intro x; constructor
    · intro hx; exact TOPS_1.th16 hfU_sub x hx
    · intro hx
      have hxS : x ∈ S.carrier := hfU_sub x hx
      have hfxU : FUNCT_1.apply f x ∈ U := ((mem_invimage_iff hf hTne).mp hx).2
      have hfxT : FUNCT_1.apply f x ∈ T.carrier := fun_apply_mem hf hTne hxS
      obtain ⟨y, hyT, hyfx, hyU⟩ := lm10 hTP hTcont hTSc hfxT hUT hUop hfxU
      obtain ⟨w, hwS, hwx, hyfw⟩ := (hwb x y hxS hyT).mp hyfx
      have hw_sub : WAYBEL_3.wayabove S.toRelStr w ⊆ RELAT_1.invimage f U := by
        intro z hz
        have hzS := WAYBEL_3.wayabove_sub S.toRelStr w z hz
        have hwz : WAYBEL_3.isWayBelow S.toRelStr w z := (WAYBEL_3.th8 hzS).mp hz
        have hyfz : WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f z) :=
          (hwb z y hzS hyT).mpr ⟨w, hwS, hwz, hyfw⟩
        have hfzT := fun_apply_mem hf hTne hzS
        have hy_le : ORDERS_2.le T.toRelStr y (FUNCT_1.apply f z) :=
          WAYBEL_3.th1 hTP.1 hTP.2.2 hfzT hyfz
        have hUup : WAYBEL_0.isUpper T.toRelStr U := ((hTSc U hUT).mp hUop).2
        exact (mem_invimage_iff hf hTne).mpr ⟨hzS, hUup y _ hyT hfzT hyU hy_le⟩
      rw [lm14 hSTop hSL hSC hScont hSSc hfU_sub]
      refine (TARSKI.def4 _ x).mpr ⟨WAYBEL_3.wayabove S.toRelStr w, (WAYBEL_3.th8 hxS).mpr hwx, ?_⟩
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨(ZFMISC_1.def1 _ _).mpr (WAYBEL_3.wayabove_sub S.toRelStr w), w, hwS, hw_sub, rfl⟩
  rw [← hInt_eq]
  exact TOPS_1.Int_isOpen hSTop (RELAT_1.invimage f U)

/-- `WAYBEL17:21` (Proposition 2.1, (1) ⇔ (2)) — for complete Scott TopLattices,
`f` is continuous iff `∀ N, f.(lim_inf N) ≤ lim_inf (f * N)`. -/
theorem th21 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSI : LATTICE3.withInfima S.toRelStr)
    (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTI : LATTICE3.withInfima T.toRelStr)
    (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      ∀ N : WAYBEL_0.NetStr S.toRelStr.toOneSorted, WAYBEL_0.isNet N →
        ORDERS_2.le T.toRelStr (FUNCT_1.apply f (WAYBEL11.limInf (R := S.toRelStr) N))
          (WAYBEL11.limInf (R := T.toRelStr)
            (WAYBEL_9.compNet (S := S.toRelStr.toOneSorted) (T := T.toRelStr.toOneSorted) hSne hTne hf N)) := by
  constructor
  · intro hcont N hNet
    exact lm9 hSne hTne hSP hSC hSup hSSc hTP hTC hTup hTSc hf hcont hNet
  · intro hlim
    have hdir : WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f :=
      fun D hDS hDne hDdir _ =>
        ⟨(YELLOW_0.th17 hTC hTP.2.2 _).1, th19 hSne hTne hSP hSI hSup hTP hTI hTup hf hlim hDS hDne hDdir⟩
    exact lm4 hSP hSup hSSc hTP hTup hTSc hTne hf hdir

/-- `WAYBEL17:22` (`Th22`, Proposition 2.1, (1) ⇔ (3)) — for complete Scott TopLattices,
`f` is continuous iff `f` is directed-sups-preserving. -/
theorem th22 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSI : LATTICE3.withInfima S.toRelStr)
    (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTI : LATTICE3.withInfima T.toRelStr)
    (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f := by
  constructor
  · intro hcont D hDS hDne hDdir _
    exact ⟨(YELLOW_0.th17 hTC hTP.2.2 _).1,
      th19 hSne hTne hSP hSI hSup hTP hTI hTup hf
        (fun N hNet => lm9 hSne hTne hSP hSC hSup hSSc hTP hTC hTup hTSc hf hcont hNet) hDS hDne hDdir⟩
  · intro hdir
    exact lm4 hSP hSup hSSc hTP hTup hTSc hTne hf hdir

/-- Registration cluster: `continuous → directed-sups-preserving` for complete Scott TopLattices. -/
theorem continuous_isDirectedSupsPreserving {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSI : LATTICE3.withInfima S.toRelStr)
    (hSup : WAYBEL_0.isUpComplete S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTI : LATTICE3.withInfima T.toRelStr)
    (hTup : WAYBEL_0.isUpComplete T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f) :
    WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f :=
  (th22 hSne hTne hSP hSC hSI hSup hSSc hTP hTC hTI hTup hTSc hf).mp hcont

/-- Registration cluster: `directed-sups-preserving → continuous` for complete Scott TopLattices. -/
theorem directedSupsPreserving_isContinuous {S T : TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr)
    (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr)
    (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hdir : WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f :=
  lm4 hSP hSup hSSc hTP hTup hTSc hTne hf hdir

/-- `WAYBEL17:Lm16` — if `f.x = sup { f.w | w ≪ x }` for all `x`, then `f` is directed-sups-preserving. -/
theorem lm16 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hScont : WAYBEL_3.isContinuous S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTcont : WAYBEL_3.isContinuous T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hrep : ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
          ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧ y = FUNCT_1.apply f w)) T.toRelStr) :
    WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f := by
  have hwb : ∀ x y, x ∈ S.carrier → y ∈ T.carrier →
      (WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f x) ↔
        ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧
          WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f w)) :=
    fun x y hx hy => th14 hTne hSL.2.2 hScont hTL hTC hTcont hf hrep hx hy
  have hcont := lm15 hTne hSTop hSL hSC hScont hSSc hTL.2.2 hTcont hTSc hf hwb
  exact continuous_isDirectedSupsPreserving hSne hTne hSL.2.2 hSC hSL.1 hScont.2.1 hSSc
    hTL.2.2 hTC hTL.1 hTcont.2.1 hTSc hf hcont

/-- `WAYBEL17:23` (`Th23`, Proposition 2.1, (1) ⇔ (4)) — for continuous complete Scott TopLattices,
`f` is continuous iff `∀ x y, y ≪ f.x ↔ ∃ w ≪ x, y ≪ f.w`. -/
theorem th23 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hScont : WAYBEL_3.isContinuous S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTcont : WAYBEL_3.isContinuous T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      ∀ x y, x ∈ S.carrier → y ∈ T.carrier →
        (WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f x) ↔
          ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧
            WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f w)) := by
  constructor
  · intro hcont x y hx hy
    have hdir := continuous_isDirectedSupsPreserving hSne hTne hSL.2.2 hSC hSL.1 hScont.2.1 hSSc
      hTL.2.2 hTC hTL.1 hTcont.2.1 hTSc hf hcont
    have hrep : ∀ a, a ∈ S.carrier →
        FUNCT_1.apply f a =
          YELLOW_0.sup (AXIOMS.sep T.carrier (fun z =>
            ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w a ∧ z = FUNCT_1.apply f w)) T.toRelStr :=
      fun a ha => th12 hTne hSL.2.2 hScont hf hdir ha
    exact th14 hTne hSL.2.2 hScont hTL hTC hTcont hf hrep hx hy
  · intro hwb
    exact lm15 hTne hSTop hSL hSC hScont hSSc hTL.2.2 hTcont hTSc hf hwb

/-- `WAYBEL17:24` (`Th24`, Proposition 2.1, (1) ⇔ (5)) — for continuous complete Scott TopLattices,
`f` is continuous iff `∀ x, f.x = sup { f.w | w ≪ x }`. -/
theorem th24 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hScont : WAYBEL_3.isContinuous S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTcont : WAYBEL_3.isContinuous T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      ∀ x, x ∈ S.carrier →
        FUNCT_1.apply f x =
          YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
            ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧ y = FUNCT_1.apply f w)) T.toRelStr := by
  constructor
  · intro hcont x hx
    have hdir := continuous_isDirectedSupsPreserving hSne hTne hSL.2.2 hSC hSL.1 hScont.2.1 hSSc
      hTL.2.2 hTC hTL.1 hTcont.2.1 hTSc hf hcont
    exact th12 hTne hSL.2.2 hScont hf hdir hx
  · intro hrep
    have hdir := lm16 hSne hTne hSTop hSL hSC hScont hSSc hTL hTC hTcont hTSc hf hrep
    exact lm4 hSL.2.2 hScont.2.1 hSSc hTL.2.2 hTcont.2.1 hTSc hTne hf hdir

/-- `WAYBEL17:Lm17` — algebraic characterization forward direction ((4) → (6)). -/
theorem lm17 {S T : TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSalg : WAYBEL_8.isAlgebraic S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (_hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTalg : WAYBEL_8.isAlgebraic T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hwb : ∀ x y, x ∈ S.carrier → y ∈ T.carrier →
      (WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f x) ↔
        ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧
          WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f w))) :
    ∀ x k, x ∈ S.carrier → k ∈ (WAYBEL_8.CompactSublatt T.toRelStr).carrier →
      (ORDERS_2.le T.toRelStr k (FUNCT_1.apply f x) ↔
        ∃ j, j ∈ (WAYBEL_8.CompactSublatt S.toRelStr).carrier ∧
          ORDERS_2.le S.toRelStr j x ∧ ORDERS_2.le T.toRelStr k (FUNCT_1.apply f j)) := by
  have hScont : WAYBEL_3.isContinuous S.toRelStr := ((WAYBEL_8.th7 hSL).mp hSalg).1
  have hTcont : WAYBEL_3.isContinuous T.toRelStr := ((WAYBEL_8.th7 hTL).mp hTalg).1
  have hcont := lm15 hTne hSTop hSL hSC hScont hSSc hTL.2.2 hTcont hTSc hf hwb
  have hmon := th4 hSL.2.2 hScont.2.1 hSSc hTL.2.2 hTcont.2.1 hTSc hTne hf hcont
  intro x k hx hk
  have ⟨hkT, hkc⟩ := WAYBEL_8.mem_CompactSublatt.mp hk
  have hfxT := fun_apply_mem hf hTne hx
  constructor
  · intro hkfx
    have hkwb : WAYBEL_3.isWayBelow T.toRelStr k (FUNCT_1.apply f x) :=
      WAYBEL_3.th2 hTL.2.2.2.1 hkT hkT hkT hfxT (hTL.2.2.1 k hkT) hkc hkfx
    obtain ⟨w, hwS, hwx, hkw⟩ := (hwb x k hx hkT).mp hkwb
    have hcb := hSalg.1 x hx
    have hx_le : ORDERS_2.le S.toRelStr x (YELLOW_0.sup (WAYBEL_8.compactbelow S.toRelStr x) S.toRelStr) :=
      (hSalg.2.2 x hx) ▸ hSL.2.2.1 x hx
    have hcb_sub : WAYBEL_8.compactbelow S.toRelStr x ⊆ S.carrier := fun _ hu => ((AXIOMS.sep_iff _ _ _).mp hu).1
    obtain ⟨j, hjS, hjcb, hwj⟩ := hwx (WAYBEL_8.compactbelow S.toRelStr x) hcb_sub hcb.1 hcb.2 hx_le
    have ⟨hjx, hjc⟩ := (WAYBEL_8.th4 hjS).mp hjcb
    have hkj : ORDERS_2.le T.toRelStr k (FUNCT_1.apply f j) :=
      hTL.2.2.2.1 k (FUNCT_1.apply f w) (FUNCT_1.apply f j) hkT (fun_apply_mem hf hTne hwS) (fun_apply_mem hf hTne hjS)
        (WAYBEL_3.th1 hTL.2.2.1 hTL.2.2.2.2 (fun_apply_mem hf hTne hwS) hkw)
        (hmon w j hwS hjS hwj)
    exact ⟨j, WAYBEL_8.mem_CompactSublatt.mpr ⟨hjS, hjc⟩, hjx, hkj⟩
  · rintro ⟨j, hj, hjx, hkfj⟩
    have hjS := (WAYBEL_8.mem_CompactSublatt.mp hj).1
    exact hTL.2.2.2.1 k (FUNCT_1.apply f j) (FUNCT_1.apply f x) hkT (fun_apply_mem hf hTne hjS) hfxT
      hkfj (hmon j x hjS hx hjx)

/-- `WAYBEL17:Lm18` — algebraic characterization backward direction ((6) → (4)). -/
theorem lm18 {S T : TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSL : WAYBEL_0.isLATTICE S.toRelStr)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTalg : WAYBEL_8.isAlgebraic T.toRelStr)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcomp : ∀ x k, x ∈ S.carrier → k ∈ (WAYBEL_8.CompactSublatt T.toRelStr).carrier →
      (ORDERS_2.le T.toRelStr k (FUNCT_1.apply f x) ↔
        ∃ j, j ∈ (WAYBEL_8.CompactSublatt S.toRelStr).carrier ∧
          ORDERS_2.le S.toRelStr j x ∧ ORDERS_2.le T.toRelStr k (FUNCT_1.apply f j))) :
    ∀ x y, x ∈ S.carrier → y ∈ T.carrier →
      (WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f x) ↔
        ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧
          WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f w)) := by
  have hSP := hSL.2.2
  have hTP := hTL.2.2
  intro x y hx hy
  have hfxT := fun_apply_mem hf hTne hx
  constructor
  · intro hyfx
    have hcb := hTalg.1 (FUNCT_1.apply f x) hfxT
    have hfx_le : ORDERS_2.le T.toRelStr (FUNCT_1.apply f x)
        (YELLOW_0.sup (WAYBEL_8.compactbelow T.toRelStr (FUNCT_1.apply f x)) T.toRelStr) :=
      (hTalg.2.2 _ hfxT) ▸ hTP.1 _ hfxT
    have hcb_sub : WAYBEL_8.compactbelow T.toRelStr (FUNCT_1.apply f x) ⊆ T.carrier :=
      fun _ hu => ((AXIOMS.sep_iff _ _ _).mp hu).1
    obtain ⟨k, hkT, hkcb, hyk⟩ := hyfx _ hcb_sub hcb.1 hcb.2 hfx_le
    have ⟨hkfx, hkc⟩ := (WAYBEL_8.th4 hkT).mp hkcb
    have hkC := WAYBEL_8.mem_CompactSublatt.mpr ⟨hkT, hkc⟩
    obtain ⟨j, hjC, hjx, hkfj⟩ := (hcomp x k hx hkC).mp hkfx
    have ⟨hjS, hjc⟩ := WAYBEL_8.mem_CompactSublatt.mp hjC
    have hj_wb_x : WAYBEL_3.isWayBelow S.toRelStr j x :=
      WAYBEL_8.th1 hSP hjS hx hjC (hSP.1 j hjS) hjx
    have hy_wb_fj : WAYBEL_3.isWayBelow T.toRelStr y (FUNCT_1.apply f j) :=
      WAYBEL_8.th1 hTP hy (fun_apply_mem hf hTne hjS) hkC hyk hkfj
    exact ⟨j, hjS, hj_wb_x, hy_wb_fj⟩
  · rintro ⟨w, hwS, hwx, hyfw⟩
    have hfwT := fun_apply_mem hf hTne hwS
    have hcb := hTalg.1 (FUNCT_1.apply f w) hfwT
    have hfw_le : ORDERS_2.le T.toRelStr (FUNCT_1.apply f w)
        (YELLOW_0.sup (WAYBEL_8.compactbelow T.toRelStr (FUNCT_1.apply f w)) T.toRelStr) :=
      (hTalg.2.2 _ hfwT) ▸ hTP.1 _ hfwT
    have hcb_sub : WAYBEL_8.compactbelow T.toRelStr (FUNCT_1.apply f w) ⊆ T.carrier :=
      fun _ hu => ((AXIOMS.sep_iff _ _ _).mp hu).1
    obtain ⟨k, hkT, hkcb, hyk⟩ := hyfw _ hcb_sub hcb.1 hcb.2 hfw_le
    have ⟨hkfw, hkc⟩ := (WAYBEL_8.th4 hkT).mp hkcb
    have hkC := WAYBEL_8.mem_CompactSublatt.mpr ⟨hkT, hkc⟩
    obtain ⟨j, hjC, hjw, hkfj⟩ := (hcomp w k hwS hkC).mp hkfw
    have hjS := (WAYBEL_8.mem_CompactSublatt.mp hjC).1
    have hjx : ORDERS_2.le S.toRelStr j x :=
      hSP.2.1 j w x hjS hwS hx hjw (WAYBEL_3.th1 hSP.1 hSP.2.2 hx hwx)
    have hkfx : ORDERS_2.le T.toRelStr k (FUNCT_1.apply f x) :=
      (hcomp x k hx hkC).mpr ⟨j, hjC, hjx, hkfj⟩
    exact WAYBEL_8.th1 hTP hy hfxT hkC hyk hkfx

/-- `WAYBEL17:Lm19` — algebraic supremum representation ((5) → (7)). -/
theorem lm19 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSalg : WAYBEL_8.isAlgebraic S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTalg : WAYBEL_8.isAlgebraic T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hrep : ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
          ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧ y = FUNCT_1.apply f w)) T.toRelStr) :
    ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
          ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S.toRelStr w x ∧ WAYBEL_3.isCompact S.toRelStr w ∧
            y = FUNCT_1.apply f w)) T.toRelStr := by
  have hScont : WAYBEL_3.isContinuous S.toRelStr := ((WAYBEL_8.th7 hSL).mp hSalg).1
  have hTcont : WAYBEL_3.isContinuous T.toRelStr := ((WAYBEL_8.th7 hTL).mp hTalg).1
  have hdir := lm16 hSne hTne hSTop hSL hSC hScont hSSc hTL hTC hTcont hTSc hf hrep
  intro x hx
  have hcb := hSalg.1 x hx
  have hcb_sub : WAYBEL_8.compactbelow S.toRelStr x ⊆ S.carrier := fun _ hu => ((AXIOMS.sep_iff _ _ _).mp hu).1
  have hpres := hdir (WAYBEL_8.compactbelow S.toRelStr x) hcb_sub hcb.1 hcb.2
  have hexS : YELLOW_0.exSupOf (WAYBEL_8.compactbelow S.toRelStr x) S.toRelStr :=
    (YELLOW_0.th17 hSC hSL.2.2.2.2 _).1
  have hEq := (hpres hexS).2
  have hxEq : x = YELLOW_0.sup (WAYBEL_8.compactbelow S.toRelStr x) S.toRelStr := hSalg.2.2 x hx
  calc FUNCT_1.apply f x
      = FUNCT_1.apply f (YELLOW_0.sup (WAYBEL_8.compactbelow S.toRelStr x) S.toRelStr) := by rw [← hxEq]
    _ = YELLOW_0.sup (RELAT_1.image f (WAYBEL_8.compactbelow S.toRelStr x)) T.toRelStr := hEq.symm
    _ = _ := by
      congr 1
      apply TARSKI.th1; intro y
      rw [mem_image_iff hf hTne hcb_sub, AXIOMS.sep_iff]
      constructor
      · rintro ⟨w, hwcb, rfl⟩
        have hwS := hcb_sub w hwcb
        have ⟨hwx, hwc⟩ := (WAYBEL_8.th4 hwS).mp hwcb
        exact ⟨fun_apply_mem hf hTne hwS, w, hwS, hwx, hwc, rfl⟩
      · rintro ⟨_, w, hwS, hwx, hwc, rfl⟩
        exact ⟨w, (WAYBEL_8.th4 hwS).mpr ⟨hwx, hwc⟩, rfl⟩

/-- `WAYBEL17:25` (`Th25`) — a function represented by suprema over compact-below elements is monotone. -/
theorem th25 {S T : RelStr.{u}}
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T)
    {f : TarskiSet.{u}} (_hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hrep : ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
          ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S w x ∧ WAYBEL_3.isCompact S w ∧ y = FUNCT_1.apply f w)) T) :
    ORDERS_3.isMonotone S T f := by
  intro x y hx hy hxy
  rw [hrep x hx, hrep y hy]
  have hsub : AXIOMS.sep T.carrier (fun z =>
        ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S w x ∧ WAYBEL_3.isCompact S w ∧ z = FUNCT_1.apply f w) ⊆
      AXIOMS.sep T.carrier (fun z =>
        ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S w y ∧ WAYBEL_3.isCompact S w ∧ z = FUNCT_1.apply f w) := by
    intro z hz
    obtain ⟨hzT, w, hwS, hwx, hwc, rfl⟩ := (AXIOMS.sep_iff _ _ z).mp hz
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hzT, w, hwS, hSP.2.1 w x y hwS hx hy hwx hxy, hwc, rfl⟩
  have hexX := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z =>
    ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S w x ∧ WAYBEL_3.isCompact S w ∧ z = FUNCT_1.apply f w))).1
  have hexY := (YELLOW_0.th17 hTC hTP.2.2 (AXIOMS.sep T.carrier (fun z =>
    ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S w y ∧ WAYBEL_3.isCompact S w ∧ z = FUNCT_1.apply f w))).1
  exact YELLOW_0.th34 hsub hexX hexY

/-- `WAYBEL17:26` (`Th26`) — compact-below supremum representation implies way-below supremum representation. -/
theorem th26 {S T : TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hTP : ORDERS_2.isPoset T.toRelStr)
    (hTC : LATTICE3.isCompletePoset T.toRelStr)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hrep : ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
          ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S.toRelStr w x ∧ WAYBEL_3.isCompact S.toRelStr w ∧
            y = FUNCT_1.apply f w)) T.toRelStr) :
    ∀ x, x ∈ S.carrier →
      FUNCT_1.apply f x =
        YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
          ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧ y = FUNCT_1.apply f w)) T.toRelStr := by
  have hmon := th25 hTne hSP hTP hTC hf hrep
  intro x hx
  let FW := AXIOMS.sep T.carrier (fun y =>
    ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S.toRelStr w x ∧ WAYBEL_3.isCompact S.toRelStr w ∧ y = FUNCT_1.apply f w)
  let FX := AXIOMS.sep T.carrier (fun y =>
    ∃ w, w ∈ S.carrier ∧ WAYBEL_3.isWayBelow S.toRelStr w x ∧ y = FUNCT_1.apply f w)
  have hFW_sub : FW ⊆ FX := by
    intro a ha
    obtain ⟨haT, w, hwS, hwx, hwc, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp ha
    have hwb : WAYBEL_3.isWayBelow S.toRelStr w x :=
      WAYBEL_3.th2 hSP.2.1 hwS hwS hwS hx (hSP.1 w hwS) hwc hwx
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨haT, w, hwS, hwb, rfl⟩
  have hfxT := fun_apply_mem hf hTne hx
  have hexFX := (YELLOW_0.th17 hTC hTP.2.2 FX).1
  have hexFW := (YELLOW_0.th17 hTC hTP.2.2 FW).1
  have hle1 : ORDERS_2.le T.toRelStr (YELLOW_0.sup FX T.toRelStr) (FUNCT_1.apply f x) :=
    (YELLOW_0.def9 hexFX).2.2.1 _ hfxT fun b _ hbFX => by
      obtain ⟨_, w, hwS, hwx, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hbFX
      exact hmon w x hwS hx (WAYBEL_3.th1 hSP.1 hSP.2.2 hx hwx)
  have hle2 : ORDERS_2.le T.toRelStr (FUNCT_1.apply f x) (YELLOW_0.sup FX T.toRelStr) := by
    rw [hrep x hx]
    exact YELLOW_0.th34 hFW_sub hexFW hexFX
  exact hTP.2.2 _ _ hfxT (YELLOW_0.def9 hexFX).1 hle2 hle1

/-- `WAYBEL17:27` (Proposition 2.1, (1) ⇔ (6)) — for algebraic complete Scott TopLattices,
`f` is continuous iff `∀ x, ∀ k ∈ CompactSublatt T, k ≤ f.x ↔ ∃ j ∈ CompactSublatt S, j ≤ x ∧ k ≤ f.j`. -/
theorem th27 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSalg : WAYBEL_8.isAlgebraic S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTalg : WAYBEL_8.isAlgebraic T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      ∀ x k, x ∈ S.carrier → k ∈ (WAYBEL_8.CompactSublatt T.toRelStr).carrier →
        (ORDERS_2.le T.toRelStr k (FUNCT_1.apply f x) ↔
          ∃ j, j ∈ (WAYBEL_8.CompactSublatt S.toRelStr).carrier ∧
            ORDERS_2.le S.toRelStr j x ∧ ORDERS_2.le T.toRelStr k (FUNCT_1.apply f j)) := by
  have hScont : WAYBEL_3.isContinuous S.toRelStr := ((WAYBEL_8.th7 hSL).mp hSalg).1
  have hTcont : WAYBEL_3.isContinuous T.toRelStr := ((WAYBEL_8.th7 hTL).mp hTalg).1
  constructor
  · intro hcont
    have hwb := (th23 hSne hTne hSTop hSL hSC hScont hSSc hTL hTC hTcont hTSc hf).mp hcont
    exact lm17 hTne hSTop hSL hSC hSalg hSSc hTL hTC hTalg hTSc hf hwb
  · intro hcomp
    have hwb := lm18 hTne hSL hTL hTalg hf hcomp
    exact (th23 hSne hTne hSTop hSL hSC hScont hSSc hTL hTC hTcont hTSc hf).mpr hwb

/-- `WAYBEL17:28` (Proposition 2.1, (1) ⇔ (7)) — for algebraic complete Scott TopLattices,
`f` is continuous iff `∀ x, f.x = sup { f.w | w ≤ x ∧ w is compact }`. -/
theorem th28 {S T : TopRelStr.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSTop : PRE_TOPC.isTopSpace S.toTopStruct)
    (hSL : WAYBEL_0.isLATTICE S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSalg : WAYBEL_8.isAlgebraic S.toRelStr) (hSSc : WAYBEL11.isScott S)
    (hTL : WAYBEL_0.isLATTICE T.toRelStr) (hTC : LATTICE3.isCompletePoset T.toRelStr)
    (hTalg : WAYBEL_8.isAlgebraic T.toRelStr) (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f ↔
      ∀ x, x ∈ S.carrier →
        FUNCT_1.apply f x =
          YELLOW_0.sup (AXIOMS.sep T.carrier (fun y =>
            ∃ w, w ∈ S.carrier ∧ ORDERS_2.le S.toRelStr w x ∧ WAYBEL_3.isCompact S.toRelStr w ∧
              y = FUNCT_1.apply f w)) T.toRelStr := by
  have hScont : WAYBEL_3.isContinuous S.toRelStr := ((WAYBEL_8.th7 hSL).mp hSalg).1
  have hTcont : WAYBEL_3.isContinuous T.toRelStr := ((WAYBEL_8.th7 hTL).mp hTalg).1
  constructor
  · intro hcont
    have hrep := (th24 hSne hTne hSTop hSL hSC hScont hSSc hTL hTC hTcont hTSc hf).mp hcont
    exact lm19 hSne hTne hSTop hSL hSC hSalg hSSc hTL hTC hTalg hTSc hf hrep
  · intro hrep
    have hrep2 := th26 hTne hSL.2.2 hTL.2.2 hTC hf hrep
    exact (th24 hSne hTne hSTop hSL hSC hScont hSSc hTL hTC hTcont hTSc hf).mpr hrep2

/-- `WAYBEL17:29` — every directed-sups-preserving function between up-complete Scott posets is continuous. -/
theorem th29 {S T : TopRelStr.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSup : WAYBEL_0.isUpComplete S.toRelStr)
    (hSSc : WAYBEL11.isScott S)
    (hTP : ORDERS_2.isPoset T.toRelStr) (hTup : WAYBEL_0.isUpComplete T.toRelStr)
    (hTSc : WAYBEL11.isScott T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hdir : WAYBEL_0.isDirectedSupsPreserving S.toRelStr T.toRelStr f) :
    PRE_TOPC.isContinuous S.toTopStruct T.toTopStruct f :=
  lm4 hSP hSup hSSc hTP hTup hTSc hTne hf hdir

end WAYBEL17
