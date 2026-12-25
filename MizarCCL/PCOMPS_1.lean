module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.ORDINAL1
public import MizarCCL.NUMBERS
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.NAT_1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.METRIC_1

/-!
# MizarCCL.PCOMPS_1 — Paracompact and Metrizable Spaces

Formalization of Mizar MML article PCOMPS_1 (Leszek Borys, 1991):
locally finite families of subsets, closure families clf FX, closure of unions
of locally finite families, paracompact topological spaces (compact implies
paracompact; Hausdorff paracompact implies regular and normal), open sets
induced by a metric (Family_open_set, TopSpaceMetr, Hausdorffness), and
metrizable topological spaces (is_metric_of, SpaceMetr, metrizable).
-/

@[expose] public section

namespace PCOMPS_1

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem one_isNatural : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun he => False.elim ((XBOOLE_0.empty_iff x).mp he)) id⟩
  rw [h]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem zero_isReal : XREAL_0.isReal (∅ : TarskiSet.{u}) :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

private theorem one_isReal : XREAL_0.isReal (FUNCT_3.one : TarskiSet.{u}) :=
  NUMBERS.th19 _ one_isNatural

private theorem two_isNatural : ORDINAL1.isNatural (XCMPLX_1.two : TarskiSet.{u}) :=
  ORDINAL1.succ_isNatural one_isNatural

private theorem two_isReal : XREAL_0.isReal (XCMPLX_1.two : TarskiSet.{u}) :=
  NUMBERS.th19 _ two_isNatural

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one := by
  refine ⟨NAT_1.th2 one_isNatural, fun h => ?_⟩
  have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem zero_lt_two : XXREAL_0.lt (∅ : TarskiSet.{u}) XCMPLX_1.two := by
  refine ⟨NAT_1.th2 two_isNatural, fun h => ?_⟩
  have hm : FUNCT_3.one ∈ XCMPLX_1.two := by
    change FUNCT_3.one ∈ ORDINAL1.succ FUNCT_3.one
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  rw [← h] at hm
  exact (XBOOLE_0.empty_iff _).mp hm

private theorem lt_of_lt_of_le_real {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.lt a b) (h2 : XXREAL_0.le b c) : XXREAL_0.lt a c := by
  refine ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h1.1 h2, ?_⟩
  intro heq
  subst heq
  exact h1.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) h1.1 h2)

private theorem lt_of_le_of_lt_real {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h1 : XXREAL_0.le a b) (h2 : XXREAL_0.lt b c) : XXREAL_0.lt a c := by
  refine ⟨XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hc) h1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h2.2 (XXREAL_0.th1 (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal ha) h2.1 h1)

private theorem real_le_total {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) :
    XXREAL_0.le a b ∨ XXREAL_0.le b a :=
  XXREAL_0.le_connected (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb)

private theorem ne_empty_to_not_isEmpty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X :=
  fun hE => hE (XBOOLE_0.th7 hX)

private theorem mem_of_isPoint {T : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u})) (hx : PRE_TOPC.isPoint x T) : x ∈ T.carrier :=
  (SUBSET_1.isElement_iff_mem (ne_empty_to_not_isEmpty hT)).mp hx

private theorem Cl_empty {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.Cl T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hsub : (∅ : TarskiSet.{u}) ⊆ T.carrier := fun _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx)
  have hcl : PRE_TOPC.isClosed T (∅ : TarskiSet.{u}) := by
    unfold PRE_TOPC.isClosed PRE_TOPC.compl
    have hdiff : XBOOLE_0.sdiffSet (STRUCT_0.wholeSubset T.toOneSorted) (∅ : TarskiSet.{u}) = T.carrier := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.sdiffSet_iff]
      exact ⟨fun h => h.1, fun hx => ⟨hx, fun h => (XBOOLE_0.empty_iff x).mp h⟩⟩
    rw [hdiff]; exact hT.1
  exact (PRE_TOPC.th22 hsub).1 hcl

private theorem Cl_isClosed {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} :
    PRE_TOPC.isClosed T (PRE_TOPC.Cl T A) :=
  (PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset T A)).2 hT PRE_TOPC.Cl_idempotent

private theorem open_union_family {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {F : TarskiSet.{u}} (hFfam : SETFAM_1.isSubsetFamily F T.carrier) (hFop : TOPS_2.isOpenFamily T F) :
    PRE_TOPC.isOpen T (TARSKI.union F) :=
  hT.2.1 F hFfam (fun A hA => hFop A hA)

private theorem union_subset_carrier {X F : TarskiSet.{u}} (hF : SETFAM_1.isSubsetFamily F X) :
    TARSKI.union F ⊆ X := by
  intro x hx
  rcases (TARSKI.def4 F x).mp hx with ⟨A, hxA, hAF⟩
  exact ((ZFMISC_1.def1 X A).mp (hF A hAF)) x hxA

private theorem meets_iff {A B : TarskiSet.{u}} :
    ¬ XBOOLE_0.misses A B ↔ ∃ x, x ∈ A ∧ x ∈ B := by
  constructor
  · intro h
    have hne : A ∩ B ≠ (∅ : TarskiSet.{u}) := h
    rcases XBOOLE_0.th7 hne with ⟨x, hx⟩
    exact ⟨x, (XBOOLE_0.def4 A B x).mp hx⟩
  · rintro ⟨x, hxA, hxB⟩ hmiss
    have hm : x ∈ A ∩ B := (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩
    rw [hmiss] at hm
    exact (XBOOLE_0.empty_iff x).mp hm

private theorem Cl_meets_open_iff {T : PRE_TOPC.TopStruct.{u}}
    {V W : TarskiSet.{u}} (hV : V ⊆ T.carrier) (hW : W ⊆ T.carrier) (hWop : PRE_TOPC.isOpen T W) :
    ¬ XBOOLE_0.misses (PRE_TOPC.Cl T V) W ↔ ¬ XBOOLE_0.misses V W := by
  constructor
  · intro h
    rcases meets_iff.mp h with ⟨x, hxCl, hxW⟩
    have hxT : PRE_TOPC.isPoint x T.toOneSorted := SUBSET_1.isElement_of (hW x hxW)
    exact ((PRE_TOPC.th24 hxT).mp hxCl).2 W hW hWop hxW
  · intro h
    rcases meets_iff.mp h with ⟨x, hxV, hxW⟩
    exact meets_iff.mpr ⟨x, PRE_TOPC.th18 hV x hxV, hxW⟩

-- ============================================================================
-- 1TopSp and Preliminary Theorems (Th1..Th7)
-- ============================================================================

/-- Discrete topological space 1TopSp a = TopStruct(# a, bool a #). -/
noncomputable def oneTopSp (a : TarskiSet.{u}) : PRE_TOPC.TopStruct.{u} where
  carrier := a
  topology := ZFMISC_1.bool a
  topology_family := TARSKI.subset_refl (ZFMISC_1.bool a)

theorem oneTopSp_isTopSpace (a : TarskiSet.{u}) : PRE_TOPC.isTopSpace (oneTopSp a) := by
  refine ⟨(ZFMISC_1.def1 a a).mpr (TARSKI.subset_refl a), ?_, ?_⟩
  · intro F hF _
    exact (ZFMISC_1.def1 a _).mpr (union_subset_carrier hF)
  · intro P Q hP _ _ _
    exact (ZFMISC_1.def1 a _).mpr (fun x hx => hP x ((XBOOLE_0.def4 P Q x).mp hx).1)

/-- Mizar PCOMPS_1:1: r ≤ p → Ball(x, r) ⊆ Ball(x, p). -/
theorem th1 {PM : METRIC_1.MetrStruct.{u}} {x r p : TarskiSet.{u}}
    (hx : STRUCT_0.isElement x PM.toOneSorted)
    (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p) (hrp : XXREAL_0.le r p) :
    METRIC_1.Ball PM x r ⊆ METRIC_1.Ball PM x p := by
  intro y hy
  have hyM : y ∈ PM.carrier := METRIC_1.Ball_sub PM x r y hy
  have hye : STRUCT_0.isElement y PM.toOneSorted := SUBSET_1.isElement_of hyM
  have ⟨hne, hlt⟩ := (METRIC_1.th11 hx hye).mp hy
  have hdReal : XREAL_0.isReal (METRIC_1.dist PM x y) := METRIC_1.dist_isReal hx hye
  exact (METRIC_1.th11 hx hye).mpr ⟨hne, lt_of_lt_of_le_real hdReal hr hp hlt hrp⟩

/-- Mizar PCOMPS_1:2: Cl(A) ≠ ∅ ↔ A ≠ ∅. -/
theorem th2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.Cl T A ≠ (∅ : TarskiSet.{u}) ↔ A ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro hCl hA0
    rw [hA0, Cl_empty hT] at hCl
    exact hCl rfl
  · intro hAne hCl0
    rcases XBOOLE_0.th7 hAne with ⟨x, hx⟩
    have hxCl : x ∈ PRE_TOPC.Cl T A := PRE_TOPC.th18 hA x hx
    rw [hCl0] at hxCl
    exact (XBOOLE_0.empty_iff x).mp hxCl

/-- Mizar PCOMPS_1:3: FX is Cover of T → ∀ x ∈ T, ∃ W ∈ FX, x ∈ W. -/
theorem th3 {T : PRE_TOPC.TopStruct.{u}} {FX : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hcov : SETFAM_1.isCover FX T.carrier) :
    ∀ x, PRE_TOPC.isPoint x T.toOneSorted → ∃ W, x ∈ W ∧ W ∈ FX := by
  intro x hx
  have hxT : x ∈ T.carrier := mem_of_isPoint hTne hx
  rcases (TARSKI.def4 FX x).mp (hcov x hxT) with ⟨W, hxW, hWFX⟩
  exact ⟨W, hxW, hWFX⟩

/-- Mizar PCOMPS_1:4: the topology of 1TopSp a = bool a. -/
theorem th4 (a : TarskiSet.{u}) : (oneTopSp a).topology = ZFMISC_1.bool a := rfl

/-- Mizar PCOMPS_1:5: the carrier of 1TopSp a = a. -/
theorem th5 (a : TarskiSet.{u}) : (oneTopSp a).carrier = a := rfl

/-- Mizar PCOMPS_1:6: 1TopSp {a} is compact. -/
theorem th6 (a : TarskiSet.{u}) : COMPTS_1.isCompact (oneTopSp (TARSKI.singleton a)) :=
  COMPTS_1.th18 (FINSET_1.singleton_isFinite a)

/-- Mizar PCOMPS_1:7: T is T_2 → {x} is closed. -/
theorem th7 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T)
    {x : TarskiSet.{u}} (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    PRE_TOPC.isClosed T (TARSKI.singleton x) := by
  have hxT : x ∈ T.carrier := mem_of_isPoint hTne hx
  have hxsub : TARSKI.singleton x ⊆ T.carrier := fun y hy => ((TARSKI.def1 x y).mp hy) ▸ hxT
  -- Show T.carrier \ {x} is open by covering it with open sets disjoint from {x}
  let F := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun G => PRE_TOPC.isOpen T G ∧ x ∉ G)
  have hFfam : SETFAM_1.isSubsetFamily F T.carrier := fun G hG => ((AXIOMS.sep_iff _ _ G).mp hG).1
  have hFop : TOPS_2.isOpenFamily T F := fun G hG => ((AXIOMS.sep_iff _ _ G).mp hG).2.1
  have hUeq : TARSKI.union F = PRE_TOPC.compl T.toOneSorted (TARSKI.singleton x) := by
    apply TARSKI.extensionality; intro y
    rw [TARSKI.def4, PRE_TOPC.compl, XBOOLE_0.sdiffSet_iff, TARSKI.def1]
    constructor
    · rintro ⟨G, hyG, hGF⟩
      have ⟨hGsub, _, hxG⟩ := (AXIOMS.sep_iff _ _ G).mp hGF
      exact ⟨((ZFMISC_1.def1 T.carrier G).mp hGsub) y hyG, fun h => hxG (h ▸ hyG)⟩
    · rintro ⟨hyT, hyx⟩
      rcases hT2 x y hx (SUBSET_1.isElement_of hyT) (fun h => hyx h.symm) with
        ⟨G1, G2, _, hG2sub, _, hG2op, hxG1, hyG2, hmiss⟩
      have hxnotG2 : x ∉ G2 := fun hxG2 =>
        meets_iff.mpr ⟨x, hxG1, hxG2⟩ hmiss
      exact ⟨G2, hyG2, (AXIOMS.sep_iff _ _ G2).mpr ⟨(ZFMISC_1.def1 T.carrier G2).mpr hG2sub, hG2op, hxnotG2⟩⟩
  unfold PRE_TOPC.isClosed
  rw [← hUeq]
  exact open_union_family hT hFfam hFop

-- ============================================================================
-- Locally Finite Families and Closure Families (Def1..Def2, Th8..Th21, Sch1)
-- ============================================================================

/-- Helper: {V ∈ FX | V meets W}. -/
noncomputable def meetingSubfamily (FX W : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep FX (fun V => ¬ XBOOLE_0.misses V W)

/-- Mizar PCOMPS_1:def 1: FX is locally_finite in T. -/
def isLocallyFinite (T : PRE_TOPC.TopStruct.{u}) (FX : TarskiSet.{u}) : Prop :=
  ∀ x, PRE_TOPC.isPoint x T.toOneSorted →
    ∃ W, W ⊆ T.carrier ∧ x ∈ W ∧ PRE_TOPC.isOpen T W ∧ FINSET_1.isFinite (meetingSubfamily FX W)

/-- Mizar PCOMPS_1:8: {V ∈ FX | V meets W} ⊆ FX. -/
theorem th8 (FX W : TarskiSet.{u}) : meetingSubfamily FX W ⊆ FX :=
  fun V hV => ((AXIOMS.sep_iff _ _ V).mp hV).1

/-- Mizar PCOMPS_1:9: FX ⊆ GX ∧ GX locally_finite → FX locally_finite. -/
theorem th9 {T : PRE_TOPC.TopStruct.{u}} {FX GX : TarskiSet.{u}}
    (hsub : FX ⊆ GX) (hlf : isLocallyFinite T GX) : isLocallyFinite T FX := by
  intro x hx
  rcases hlf x hx with ⟨W, hWsub, hxW, hWop, hfin⟩
  refine ⟨W, hWsub, hxW, hWop, FINSET_1.subset_isFinite ?_ hfin⟩
  intro V hV
  have ⟨hVFX, hVm⟩ := (AXIOMS.sep_iff _ _ V).mp hV
  exact (AXIOMS.sep_iff _ _ V).mpr ⟨hsub V hVFX, hVm⟩

/-- Mizar PCOMPS_1:10: FX is finite → FX is locally_finite. -/
theorem th10 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {FX : TarskiSet.{u}} (hfin : FINSET_1.isFinite FX) :
    isLocallyFinite T FX := by
  intro x hx
  exact ⟨T.carrier, TARSKI.subset_refl T.carrier, mem_of_isPoint hTne hx, hT.1,
    FINSET_1.subset_isFinite (th8 FX T.carrier) hfin⟩

/-- Mizar PCOMPS_1:def 2: clf FX = {Cl W | W ∈ FX}. -/
noncomputable def clf (T : PRE_TOPC.TopStruct.{u}) (FX : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun Z => ∃ W, W ⊆ T.carrier ∧ Z = PRE_TOPC.Cl T W ∧ W ∈ FX)

theorem clf_isSubsetFamily (T : PRE_TOPC.TopStruct.{u}) (FX : TarskiSet.{u}) :
    SETFAM_1.isSubsetFamily (clf T FX) T.carrier :=
  fun Z hZ => ((AXIOMS.sep_iff _ _ Z).mp hZ).1

theorem mem_clf_iff {T : PRE_TOPC.TopStruct.{u}} {FX Z : TarskiSet.{u}} :
    Z ∈ clf T FX ↔ ∃ W, W ⊆ T.carrier ∧ Z = PRE_TOPC.Cl T W ∧ W ∈ FX := by
  unfold clf; rw [AXIOMS.sep_iff]
  refine ⟨fun h => h.2, fun ⟨W, hWsub, hZeq, hWFX⟩ => ⟨?_, W, hWsub, hZeq, hWFX⟩⟩
  rw [hZeq]
  exact (ZFMISC_1.def1 T.carrier _).mpr (PRE_TOPC.Cl_isSubset T W)

/-- Mizar PCOMPS_1:11: clf FX is closed. -/
theorem th11 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {FX : TarskiSet.{u}} :
    TOPS_2.isClosedFamily T (clf T FX) := by
  intro Z hZ
  rcases ((AXIOMS.sep_iff _ _ Z).mp hZ).2 with ⟨W, _, rfl, _⟩
  exact Cl_isClosed hT

/-- Mizar PCOMPS_1:12: FX = ∅ → clf FX = ∅. -/
theorem th12 {T : PRE_TOPC.TopStruct.{u}} :
    clf T (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro Z
  unfold clf; rw [AXIOMS.sep_iff]
  refine ⟨fun ⟨_, _, _, _, h⟩ => False.elim ((XBOOLE_0.empty_iff _).mp h),
          fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩

/-- Mizar PCOMPS_1:13: FX = {V} → clf FX = {Cl V}. -/
theorem th13 {T : PRE_TOPC.TopStruct.{u}} {V : TarskiSet.{u}} (hV : V ⊆ T.carrier) :
    clf T (TARSKI.singleton V) = TARSKI.singleton (PRE_TOPC.Cl T V) := by
  apply TARSKI.extensionality; intro Z
  have hfam : SETFAM_1.isSubsetFamily (TARSKI.singleton V) T.carrier := by
    intro W hW; rw [(TARSKI.def1 V W).mp hW]; exact (ZFMISC_1.def1 T.carrier V).mpr hV
  rw [mem_clf_iff, TARSKI.def1]
  constructor
  · rintro ⟨W, _, hZeq, hW⟩
    rw [(TARSKI.def1 V W).mp hW] at hZeq; exact hZeq
  · rintro rfl
    exact ⟨V, hV, rfl, (TARSKI.def1 V V).mpr rfl⟩

/-- Mizar PCOMPS_1:14: FX ⊆ GX → clf FX ⊆ clf GX. -/
theorem th14 {T : PRE_TOPC.TopStruct.{u}} {FX GX : TarskiSet.{u}} (hsub : FX ⊆ GX) :
    clf T FX ⊆ clf T GX := by
  intro Z hZ
  rcases (AXIOMS.sep_iff _ _ Z).mp hZ with ⟨hZbool, W, hWsub, hZeq, hWFX⟩
  exact (AXIOMS.sep_iff _ _ Z).mpr ⟨hZbool, W, hWsub, hZeq, hsub W hWFX⟩

/-- Mizar PCOMPS_1:15: clf (FX ∪ GX) = clf FX ∪ clf GX. -/
theorem th15 {T : PRE_TOPC.TopStruct.{u}} {FX GX : TarskiSet.{u}} :
    clf T (FX ∪ GX) = clf T FX ∪ clf T GX := by
  apply TARSKI.extensionality; intro Z
  unfold clf; rw [XBOOLE_0.def3, AXIOMS.sep_iff, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hZb, W, hWsub, hZeq, hWu⟩
    rcases (XBOOLE_0.def3 FX GX W).mp hWu with hW | hW
    · exact Or.inl ⟨hZb, W, hWsub, hZeq, hW⟩
    · exact Or.inr ⟨hZb, W, hWsub, hZeq, hW⟩
  · rintro (⟨hZb, W, hWsub, hZeq, hW⟩ | ⟨hZb, W, hWsub, hZeq, hW⟩)
    · exact ⟨hZb, W, hWsub, hZeq, (XBOOLE_0.def3 FX GX W).mpr (Or.inl hW)⟩
    · exact ⟨hZb, W, hWsub, hZeq, (XBOOLE_0.def3 FX GX W).mpr (Or.inr hW)⟩

/-- Mizar PCOMPS_1:16: FX finite → Cl (union FX) = union (clf FX). -/
theorem th16 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {FX : TarskiSet.{u}}
    (hFX : SETFAM_1.isSubsetFamily FX T.carrier) (hfin : FINSET_1.isFinite FX) :
    PRE_TOPC.Cl T (TARSKI.union FX) = TARSKI.union (clf T FX) := by
  let P : TarskiSet.{u} → Prop := fun B =>
    SETFAM_1.isSubsetFamily B T.carrier → PRE_TOPC.Cl T (TARSKI.union B) = TARSKI.union (clf T B)
  have hbase : P (∅ : TarskiSet.{u}) := fun _ => by
    rw [ZFMISC_1.th2, Cl_empty hT, th12, ZFMISC_1.th2]
  have hstep : ∀ x B, x ∈ FX → B ⊆ FX → P B → P (B ∪ TARSKI.singleton x) := by
    intro x B hxFX hBsub hPB hBu
    have hBfam : SETFAM_1.isSubsetFamily B T.carrier := fun y hy => hFX y (hBsub y hy)
    have hxsub : x ⊆ T.carrier := (ZFMISC_1.def1 T.carrier x).mp (hFX x hxFX)
    rw [ZFMISC_1.th78, ZFMISC_1.th25, PRE_TOPC.th20 hT, hPB hBfam, th15, th13 hxsub, ZFMISC_1.th78, ZFMISC_1.th25]
  exact FINSET_1.sch_Finite P hfin hbase hstep hFX

/-- Mizar PCOMPS_1:17: FX is_finer_than clf FX. -/
theorem th17 {T : PRE_TOPC.TopStruct.{u}} {FX : TarskiSet.{u}}
    (hFX : SETFAM_1.isSubsetFamily FX T.carrier) :
    SETFAM_1.isFiner FX (clf T FX) := by
  intro W hW
  have hWsub : W ⊆ T.carrier := (ZFMISC_1.def1 T.carrier W).mp (hFX W hW)
  exact ⟨PRE_TOPC.Cl T W, (mem_clf_iff).mpr ⟨W, hWsub, rfl, hW⟩, PRE_TOPC.th18 hWsub⟩

/-- Mizar PCOMPS_1:sch 1 (Lambda1top): Function of X, Y sending Z ∈ X to F(Z) ∈ Y. -/
theorem sch_Lambda1top {_T : PRE_TOPC.TopStruct.{u}} {X Y : TarskiSet.{u}}
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ Z, Z ∈ X → F Z ∈ Y) :
    ∃ f, FUNCT_1.isFunction f ∧ RELAT_1.dom f = X ∧ RELAT_1.rng f ⊆ Y ∧
      ∀ Z, Z ∈ X → FUNCT_1.apply f Z = F Z := by
  rcases FUNCT_1.sch_Lambda X F with ⟨f, hfn, hdom, happ⟩
  refine ⟨f, hfn, hdom, fun y hy => ?_, happ⟩
  rcases (FUNCT_1.def3 hfn.2).mp hy with ⟨Z, hZd, rfl⟩
  rw [hdom] at hZd
  rw [happ Z hZd]
  exact hF Z hZd

/-- Mizar PCOMPS_1:18: FX is locally_finite → clf FX is locally_finite. -/
theorem th18 {T : PRE_TOPC.TopStruct.{u}} (_hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {FX : TarskiSet.{u}} (_hFX : SETFAM_1.isSubsetFamily FX T.carrier)
    (hlf : isLocallyFinite T FX) : isLocallyFinite T (clf T FX) := by
  intro x hx
  rcases hlf x hx with ⟨W, hWsub, hxW, hWop, hfin⟩
  refine ⟨W, hWsub, hxW, hWop, ?_⟩
  let M := meetingSubfamily FX W
  rcases FUNCT_1.sch_Lambda M (fun V => PRE_TOPC.Cl T V) with ⟨g, hgfn, hgdom, hgapp⟩
  have hsub : meetingSubfamily (clf T FX) W ⊆ RELAT_1.image g M := by
    intro Z hZ
    have ⟨hZclf, hZm⟩ := (AXIOMS.sep_iff _ _ Z).mp hZ
    rcases (mem_clf_iff).mp hZclf with ⟨V, hVsub, rfl, hVFX⟩
    have hVm : ¬ XBOOLE_0.misses V W := (Cl_meets_open_iff hVsub hWsub hWop).mp hZm
    have hVM : V ∈ M := (AXIOMS.sep_iff _ _ V).mpr ⟨hVFX, hVm⟩
    have hVd : V ∈ RELAT_1.dom g := hgdom.symm ▸ hVM
    exact (FUNCT_1.def6 hgfn.2).mpr ⟨V, hVd, hVM, (hgapp V hVM).symm⟩
  exact FINSET_1.subset_isFinite hsub (FINSET_1.th5 hgfn hfin)

/-- Mizar PCOMPS_1:19: union FX ⊆ union (clf FX). -/
theorem th19 {T : PRE_TOPC.TopStruct.{u}} {FX : TarskiSet.{u}}
    (hFX : SETFAM_1.isSubsetFamily FX T.carrier) :
    TARSKI.union FX ⊆ TARSKI.union (clf T FX) :=
  SETFAM_1.th13 (th17 hFX)

/-- Mizar PCOMPS_1:20: FX is locally_finite → Cl (union FX) = union (clf FX). -/
theorem th20 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {FX : TarskiSet.{u}}
    (hFX : SETFAM_1.isSubsetFamily FX T.carrier) (hlf : isLocallyFinite T FX) :
    PRE_TOPC.Cl T (TARSKI.union FX) = TARSKI.union (clf T FX) := by
  apply TARSKI.extensionality; intro x
  constructor
  · intro hxCl
    have hxT : x ∈ T.carrier := PRE_TOPC.Cl_isSubset T (TARSKI.union FX) x hxCl
    have hxp : PRE_TOPC.isPoint x T.toOneSorted := SUBSET_1.isElement_of hxT
    rcases hlf x hxp with ⟨W, hWsub, hxW, hWop, hfin⟩
    let GX := meetingSubfamily FX W
    let HX := FX \ GX
    have hFXeq : FX = GX ∪ HX := by
      apply TARSKI.extensionality; intro V
      dsimp only [HX]; rw [XBOOLE_0.def3, XBOOLE_0.def5]
      exact ⟨fun hV => Classical.byCases (fun h => Or.inl h) (fun h => Or.inr ⟨hV, h⟩),
             fun h => h.elim (fun hG => th8 FX W V hG) (fun hH => hH.1)⟩
    have huEq : TARSKI.union FX = TARSKI.union GX ∪ TARSKI.union HX := by
      rw [hFXeq, ZFMISC_1.th78]
    rw [huEq, PRE_TOPC.th20 hT, XBOOLE_0.def3] at hxCl
    rcases hxCl with hxG | hxH
    · have hGfam : SETFAM_1.isSubsetFamily GX T.carrier := fun V hV => hFX V (th8 FX W V hV)
      rw [th16 hT hGfam hfin] at hxG
      exact ZFMISC_1.th77 (th14 (th8 FX W)) x hxG
    · exfalso
      have hmeet := ((PRE_TOPC.th24 hxp).mp hxH).2 W hWsub hWop hxW
      rcases meets_iff.mp hmeet with ⟨y, hyuH, hyW⟩
      rcases (TARSKI.def4 HX y).mp hyuH with ⟨V, hyV, hVH⟩
      have ⟨hVFX, hVnotG⟩ := (XBOOLE_0.def5 FX GX V).mp hVH
      exact hVnotG ((AXIOMS.sep_iff _ _ V).mpr ⟨hVFX, meets_iff.mpr ⟨y, hyV, hyW⟩⟩)
  · intro hx
    rcases (TARSKI.def4 (clf T FX) x).mp hx with ⟨Z, hxZ, hZclf⟩
    rcases (mem_clf_iff).mp hZclf with ⟨W, _, rfl, hWFX⟩
    exact PRE_TOPC.th19 (ZFMISC_1.th74 hWFX) x hxZ

/-- Mizar PCOMPS_1:21: FX locally_finite ∧ FX closed → union FX is closed. -/
theorem th21 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {FX : TarskiSet.{u}}
    (hFX : SETFAM_1.isSubsetFamily FX T.carrier)
    (hlf : isLocallyFinite T FX) (hcl : TOPS_2.isClosedFamily T FX) :
    PRE_TOPC.isClosed T (TARSKI.union FX) := by
  have hclfEq : clf T FX = FX := by
    apply TARSKI.extensionality; intro Z
    rw [mem_clf_iff]
    constructor
    · rintro ⟨W, hWsub, rfl, hWFX⟩
      rw [(PRE_TOPC.th22 hWsub).1 (hcl W hWFX)]
      exact hWFX
    · intro hZFX
      have hZsub : Z ⊆ T.carrier := (ZFMISC_1.def1 T.carrier Z).mp (hFX Z hZFX)
      exact ⟨Z, hZsub, ((PRE_TOPC.th22 hZsub).1 (hcl Z hZFX)).symm, hZFX⟩
  have hCle : PRE_TOPC.Cl T (TARSKI.union FX) = TARSKI.union FX := by
    rw [th20 hT hTne hFX hlf, hclfEq]
  exact (PRE_TOPC.th22 (union_subset_carrier hFX)).2 hT hCle

-- ============================================================================
-- Paracompact Spaces (Def3, Th22..Th25, Registration)
-- ============================================================================

/-- Mizar PCOMPS_1:def 3: T is paracompact. -/
def isParacompact (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ FX, SETFAM_1.isSubsetFamily FX T.carrier →
    SETFAM_1.isCover FX T.carrier → TOPS_2.isOpenFamily T FX →
    ∃ GX, SETFAM_1.isSubsetFamily GX T.carrier ∧ TOPS_2.isOpenFamily T GX ∧
      SETFAM_1.isCover GX T.carrier ∧ SETFAM_1.isFiner GX FX ∧ isLocallyFinite T GX

/-- Mizar PCOMPS_1:22: T is compact → T is paracompact. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hcomp : COMPTS_1.isCompact T) :
    isParacompact T := by
  intro FX hFXfam hFXcov hFXop
  rcases hcomp FX hFXfam hFXcov hFXop with ⟨GX, hGXfam, hGXsub, hGXcov, hGXfin⟩
  refine ⟨GX, hGXfam, fun A hAG => hFXop A (hGXsub A hAG), hGXcov, ?_, th10 hT hTne hGXfin⟩
  intro A hAG
  exact ⟨A, hGXsub A hAG, TARSKI.subset_refl A⟩

/-- Mizar PCOMPS_1 registration 1: existence of a paracompact non empty TopSpace. -/
theorem paracompact_nonempty_TopSpace_exists :
    ∃ T : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace T ∧ T.carrier ≠ (∅ : TarskiSet.{u}) ∧ isParacompact T := by
  let T := oneTopSp (TARSKI.singleton (∅ : TarskiSet.{u}))
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ T.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    rw [h0] at hm
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp hm
  exact ⟨T, oneTopSp_isTopSpace _, hTne, th22 (oneTopSp_isTopSpace _) hTne (th6 ∅)⟩

/-- Mizar PCOMPS_1:23: paracompact separation of a set A from a closed set B. -/
theorem th23 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hpara : isParacompact T)
    {A B : TarskiSet.{u}} (hA : A ⊆ T.carrier) (hB : B ⊆ T.carrier) (hBcl : PRE_TOPC.isClosed T B)
    (hsep : ∀ x, x ∈ B → ∃ V W, V ⊆ T.carrier ∧ W ⊆ T.carrier ∧ PRE_TOPC.isOpen T V ∧
      PRE_TOPC.isOpen T W ∧ A ⊆ V ∧ x ∈ W ∧ XBOOLE_0.misses V W) :
    ∃ Y Z, Y ⊆ T.carrier ∧ Z ⊆ T.carrier ∧ PRE_TOPC.isOpen T Y ∧ PRE_TOPC.isOpen T Z ∧
      A ⊆ Y ∧ B ⊆ Z ∧ XBOOLE_0.misses Y Z := by
  let Bc := PRE_TOPC.compl T.toOneSorted B
  have hBcsub : Bc ⊆ T.carrier := fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
  have hBcop : PRE_TOPC.isOpen T Bc := hBcl
  -- Open cover FX = {W open | ∃ V open, A ⊆ V ∧ V misses W} ∪ {Bc}
  let FX := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun W =>
    PRE_TOPC.isOpen T W ∧ (W = Bc ∨ ∃ V, V ⊆ T.carrier ∧ PRE_TOPC.isOpen T V ∧ A ⊆ V ∧ XBOOLE_0.misses V W))
  have hFXfam : SETFAM_1.isSubsetFamily FX T.carrier := fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1
  have hFXop : TOPS_2.isOpenFamily T FX := fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.1
  have hFXcov : SETFAM_1.isCover FX T.carrier := by
    intro x hxT
    by_cases hxB : x ∈ B
    · rcases hsep x hxB with ⟨V, W, hVsub, hWsub, hVop, hWop, hAV, hxW, hmiss⟩
      have hWFX : W ∈ FX := (AXIOMS.sep_iff _ _ W).mpr
        ⟨(ZFMISC_1.def1 T.carrier W).mpr hWsub, hWop, Or.inr ⟨V, hVsub, hVop, hAV, hmiss⟩⟩
      exact (TARSKI.def4 FX x).mpr ⟨W, hxW, hWFX⟩
    · have hxBc : x ∈ Bc := (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hxT, hxB⟩
      have hBcFX : Bc ∈ FX := (AXIOMS.sep_iff _ _ Bc).mpr
        ⟨(ZFMISC_1.def1 T.carrier Bc).mpr hBcsub, hBcop, Or.inl rfl⟩
      exact (TARSKI.def4 FX x).mpr ⟨Bc, hxBc, hBcFX⟩
  rcases hpara FX hFXfam hFXcov hFXop with ⟨GX, hGXfam, hGXop, hGXcov, hfiner, hGXlf⟩
  -- Take HX = {G ∈ GX | G meets B}
  let HX := meetingSubfamily GX B
  have hHXsub : HX ⊆ GX := th8 GX B
  have hHXfam : SETFAM_1.isSubsetFamily HX T.carrier := fun G hG => hGXfam G (hHXsub G hG)
  have hHXop : TOPS_2.isOpenFamily T HX := fun G hGH => hGXop G (hHXsub G hGH)
  have hHXlf : isLocallyFinite T HX := th9 hHXsub hGXlf
  let Z := TARSKI.union HX
  have hZsub : Z ⊆ T.carrier := union_subset_carrier hHXfam
  have hZop : PRE_TOPC.isOpen T Z := open_union_family hT hHXfam hHXop
  have hBZ : B ⊆ Z := by
    intro x hxB
    rcases (TARSKI.def4 GX x).mp (hGXcov x (hB x hxB)) with ⟨G, hxG, hGGX⟩
    have hGHX : G ∈ HX := (AXIOMS.sep_iff _ _ G).mpr ⟨hGGX, meets_iff.mpr ⟨x, hxG, hxB⟩⟩
    exact (TARSKI.def4 HX x).mpr ⟨G, hxG, hGHX⟩
  let ClZ := PRE_TOPC.Cl T Z
  let Y := PRE_TOPC.compl T.toOneSorted ClZ
  have hYsub : Y ⊆ T.carrier := fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
  have hYop : PRE_TOPC.isOpen T Y := Cl_isClosed hT
  have hAY : A ⊆ Y := by
    intro a haA
    refine (XBOOLE_0.sdiffSet_iff _ _ a).mpr ⟨hA a haA, fun haCl => ?_⟩
    dsimp only [ClZ, Z] at haCl; rw [th20 hT hTne hHXfam hHXlf] at haCl
    rcases (TARSKI.def4 (clf T HX) a).mp haCl with ⟨C, haC, hCclf⟩
    rcases (mem_clf_iff).mp hCclf with ⟨G, hGsub, rfl, hGHX⟩
    have ⟨hGGX, hGmB⟩ := (AXIOMS.sep_iff _ _ G).mp hGHX
    rcases hfiner G hGGX with ⟨W, hWFX, hGW⟩
    rcases ((AXIOMS.sep_iff _ _ W).mp hWFX).2.2 with rfl | ⟨V, hVsub, hVop, hAV, hVmissW⟩
    · -- G ⊆ Bc contradicts G meets B
      rcases meets_iff.mp hGmB with ⟨b, hbG, hbB⟩
      exact ((XBOOLE_0.sdiffSet_iff _ _ b).mp (hGW b hbG)).2 hbB
    · -- Cl G ⊆ Cl W and V misses W → V misses Cl W, contradicting a ∈ V ∩ Cl G
      have haClW : a ∈ PRE_TOPC.Cl T W := PRE_TOPC.th19 hGW a haC
      have hWsub : W ⊆ T.carrier := (ZFMISC_1.def1 T.carrier W).mp (hFXfam W hWFX)
      have hmeetCl : ¬ XBOOLE_0.misses (PRE_TOPC.Cl T W) V := meets_iff.mpr ⟨a, haClW, hAV a haA⟩
      have hmeetW : ¬ XBOOLE_0.misses W V := (Cl_meets_open_iff hWsub hVsub hVop).mp hmeetCl
      rcases meets_iff.mp hmeetW with ⟨u, huW, huV⟩
      exact meets_iff.mpr ⟨u, huV, huW⟩ hVmissW
  have hmissYZ : XBOOLE_0.misses Y Z := by
    apply TARSKI.extensionality; intro x
    dsimp only [Y, PRE_TOPC.compl]; rw [XBOOLE_0.def4, XBOOLE_0.sdiffSet_iff]
    exact ⟨fun ⟨⟨_, hxnotCl⟩, hxZ⟩ => False.elim (hxnotCl (PRE_TOPC.th18 hZsub x hxZ)),
           fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
  exact ⟨Y, Z, hYsub, hZsub, hYop, hZop, hAY, hBZ, hmissYZ⟩

/-- Mizar PCOMPS_1:24: T is T_2 ∧ T is paracompact → T is regular. -/
theorem th24 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T) (hpara : isParacompact T) :
    PRE_TOPC.isRegular T := by
  intro p F hp hFsub hFcl hpc
  have hpT : p ∈ T.carrier := mem_of_isPoint hTne hp
  have hpnotF : p ∉ F := ((XBOOLE_0.sdiffSet_iff _ _ p).mp hpc).2
  have hpsub : TARSKI.singleton p ⊆ T.carrier := fun x hx => ((TARSKI.def1 p x).mp hx) ▸ hpT
  have hsep : ∀ x, x ∈ F → ∃ V W, V ⊆ T.carrier ∧ W ⊆ T.carrier ∧ PRE_TOPC.isOpen T V ∧
      PRE_TOPC.isOpen T W ∧ TARSKI.singleton p ⊆ V ∧ x ∈ W ∧ XBOOLE_0.misses V W := by
    intro x hxF
    have hne : p ≠ x := fun h => hpnotF (h ▸ hxF)
    rcases hT2 p x hp (SUBSET_1.isElement_of (hFsub x hxF)) hne with
      ⟨V, W, hVsub, hWsub, hVop, hWop, hpV, hxW, hmiss⟩
    exact ⟨V, W, hVsub, hWsub, hVop, hWop, fun y hy => ((TARSKI.def1 p y).mp hy) ▸ hpV, hxW, hmiss⟩
  rcases th23 hT hTne hpara hpsub hFsub hFcl hsep with
    ⟨Y, Z, hYsub, hZsub, hYop, hZop, hpY, hFZ, hmiss⟩
  exact ⟨Y, Z, hYsub, hZsub, hYop, hZop, hpY p ((TARSKI.def1 p p).mpr rfl), hFZ, hmiss⟩

/-- Mizar PCOMPS_1:25: T is T_2 ∧ T is paracompact → T is normal. -/
theorem th25 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T) (hpara : isParacompact T) :
    PRE_TOPC.isNormal T := by
  have hreg : PRE_TOPC.isRegular T := th24 hT hTne hT2 hpara
  intro F1 F2 hF1sub hF2sub hF1cl hF2cl hmiss
  have hsep : ∀ x, x ∈ F2 → ∃ V W, V ⊆ T.carrier ∧ W ⊆ T.carrier ∧ PRE_TOPC.isOpen T V ∧
      PRE_TOPC.isOpen T W ∧ F1 ⊆ V ∧ x ∈ W ∧ XBOOLE_0.misses V W := by
    intro x hxF2
    have hxnotF1 : x ∉ F1 := fun hxF1 => meets_iff.mpr ⟨x, hxF1, hxF2⟩ hmiss
    have hxc : x ∈ PRE_TOPC.compl T.toOneSorted F1 :=
      (XBOOLE_0.sdiffSet_iff _ _ x).mpr ⟨hF2sub x hxF2, hxnotF1⟩
    rcases hreg x F1 (SUBSET_1.isElement_of (hF2sub x hxF2)) hF1sub hF1cl hxc with
      ⟨W, V, hWsub, hVsub, hWop, hVop, hxW, hF1V, hmissWV⟩
    exact ⟨V, W, hVsub, hWsub, hVop, hWop, hF1V, hxW, by unfold XBOOLE_0.misses; rw [XBOOLE_0.inter_comm]; exact hmissWV⟩
  exact th23 hT hTne hpara hF1sub hF2sub hF2cl hsep

-- ============================================================================
-- Metric Topology: Family_open_set, TopSpaceMetr, Metrizable (Def4..Def8, Th26..Th36)
-- ============================================================================

/-- Mizar PCOMPS_1:def 4: Family_open_set(PM). -/
noncomputable def Family_open_set (PM : METRIC_1.MetrStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool PM.carrier) (fun V =>
    ∀ x, x ∈ V → ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧ METRIC_1.Ball PM x r ⊆ V)

theorem Family_open_set_isSubsetFamily (PM : METRIC_1.MetrStruct.{u}) :
    SETFAM_1.isSubsetFamily (Family_open_set PM) PM.carrier :=
  fun V hV => ((AXIOMS.sep_iff _ _ V).mp hV).1

theorem mem_Family_open_set_iff {PM : METRIC_1.MetrStruct.{u}} {V : TarskiSet.{u}}
    (hV : V ⊆ PM.carrier) :
    V ∈ Family_open_set PM ↔
      ∀ x, x ∈ V → ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧ METRIC_1.Ball PM x r ⊆ V := by
  unfold Family_open_set; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 PM.carrier V).mpr hV, h⟩⟩

/-- Mizar PCOMPS_1:26: ∀ x, ∃ r > 0, Ball(x, r) ⊆ PM.carrier. -/
theorem th26 (PM : METRIC_1.MetrStruct.{u}) (x : TarskiSet.{u}) :
    ∃ r, XREAL_0.isReal r ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) r ∧ METRIC_1.Ball PM x r ⊆ PM.carrier :=
  ⟨FUNCT_3.one, one_isReal, zero_lt_one, METRIC_1.Ball_sub PM x FUNCT_3.one⟩

/-- Mizar PCOMPS_1:27: PM triangle ∧ y ∈ Ball(x, r) → ∃ p > 0, Ball(y, p) ⊆ Ball(x, r). -/
theorem th27 {PM : METRIC_1.MetrStruct.{u}} (htri : METRIC_1.isTriangle PM)
    {x y r : TarskiSet.{u}} (hx : STRUCT_0.isElement x PM.toOneSorted)
    (hr : XREAL_0.isReal r) (hy : y ∈ METRIC_1.Ball PM x r) :
    ∃ p, XREAL_0.isReal p ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) p ∧ METRIC_1.Ball PM y p ⊆ METRIC_1.Ball PM x r := by
  have hyM : y ∈ PM.carrier := METRIC_1.Ball_sub PM x r y hy
  have hye : STRUCT_0.isElement y PM.toOneSorted := SUBSET_1.isElement_of hyM
  have ⟨hne, hdxy⟩ := (METRIC_1.th11 hx hye).mp hy
  have hdxyR : XREAL_0.isReal (METRIC_1.dist PM x y) := METRIC_1.dist_isReal hx hye
  let p := XCMPLX_0.sub r (METRIC_1.dist PM x y)
  have hpR : XREAL_0.isReal p := XREAL_0.sub_isReal hr hdxyR
  have hpPos : XXREAL_0.lt (∅ : TarskiSet.{u}) p := XREAL_1.th50 hdxyR hr hdxy
  refine ⟨p, hpR, hpPos, fun z hz => ?_⟩
  have hzM : z ∈ PM.carrier := METRIC_1.Ball_sub PM y p z hz
  have hze : STRUCT_0.isElement z PM.toOneSorted := SUBSET_1.isElement_of hzM
  have ⟨_, hdyz⟩ := (METRIC_1.th11 hye hze).mp hz
  have hdyzR : XREAL_0.isReal (METRIC_1.dist PM y z) := METRIC_1.dist_isReal hye hze
  have hdxzR : XREAL_0.isReal (METRIC_1.dist PM x z) := METRIC_1.dist_isReal hx hze
  have htri_le : XXREAL_0.le (METRIC_1.dist PM x z) (XCMPLX_0.add (METRIC_1.dist PM x y) (METRIC_1.dist PM y z)) :=
    htri x y z hx hye hze
  have hsum_lt : XXREAL_0.lt (XCMPLX_0.add (METRIC_1.dist PM x y) (METRIC_1.dist PM y z)) r := by
    have h1 := XREAL_1.th8 hdyzR hpR hdxyR hdxyR hdyz (XXREAL_0.le_refl (XXREAL_0.real_isExtReal hdxyR))
    have h2 : XCMPLX_0.add p (METRIC_1.dist PM x y) = r := by
      dsimp only [p]
      exact (XCMPLX_1.th27 (XCMPLX_0.real_isComplex hr) (XCMPLX_0.real_isComplex hdxyR)).symm
    rw [h2] at h1
    rw [XCMPLX_0.add_comm (XCMPLX_0.real_isComplex hdxyR) (XCMPLX_0.real_isComplex hdyzR)]
    exact h1
  have hsumR : XREAL_0.isReal (XCMPLX_0.add (METRIC_1.dist PM x y) (METRIC_1.dist PM y z)) :=
    XREAL_0.add_isReal hdxyR hdyzR
  exact (METRIC_1.th11 hx hze).mpr ⟨hne, lt_of_le_of_lt_real hdxzR hsumR hr htri_le hsum_lt⟩

/-- Mizar PCOMPS_1:28: PM triangle ∧ y ∈ Ball(x, r) ∩ Ball(z, p) → ∃ q > 0, Ball(y, q) ⊆ Ball(x, r) ∧ Ball(y, q) ⊆ Ball(z, p). -/
theorem th28 {PM : METRIC_1.MetrStruct.{u}} (htri : METRIC_1.isTriangle PM)
    {x y z r p : TarskiSet.{u}} (hx : STRUCT_0.isElement x PM.toOneSorted)
    (hz : STRUCT_0.isElement z PM.toOneSorted) (hr : XREAL_0.isReal r) (hp : XREAL_0.isReal p)
    (hy : y ∈ METRIC_1.Ball PM x r ∩ METRIC_1.Ball PM z p) :
    ∃ q, XREAL_0.isReal q ∧ XXREAL_0.lt (∅ : TarskiSet.{u}) q ∧
      METRIC_1.Ball PM y q ⊆ METRIC_1.Ball PM x r ∧ METRIC_1.Ball PM y q ⊆ METRIC_1.Ball PM z p := by
  have ⟨hy1, hy2⟩ := (XBOOLE_0.def4 _ _ y).mp hy
  have hye : STRUCT_0.isElement y PM.toOneSorted := SUBSET_1.isElement_of (METRIC_1.Ball_sub PM x r y hy1)
  rcases th27 htri hx hr hy1 with ⟨q1, hq1R, hq1pos, hsub1⟩
  rcases th27 htri hz hp hy2 with ⟨q2, hq2R, hq2pos, hsub2⟩
  rcases real_le_total hq1R hq2R with hle | hle
  · exact ⟨q1, hq1R, hq1pos, hsub1, fun w hw => hsub2 w (th1 hye hq1R hq2R hle w hw)⟩
  · exact ⟨q2, hq2R, hq2pos, fun w hw => hsub1 w (th1 hye hq2R hq1R hle w hw), hsub2⟩

/-- Mizar PCOMPS_1:29: PM triangle → Ball(x, r) ∈ Family_open_set(PM). -/
theorem th29 {PM : METRIC_1.MetrStruct.{u}} (htri : METRIC_1.isTriangle PM)
    {x r : TarskiSet.{u}} (hx : STRUCT_0.isElement x PM.toOneSorted) (hr : XREAL_0.isReal r) :
    METRIC_1.Ball PM x r ∈ Family_open_set PM := by
  rw [mem_Family_open_set_iff (METRIC_1.Ball_sub PM x r)]
  intro y hy
  exact th27 htri hx hr hy

/-- Mizar PCOMPS_1:30: the carrier of PM ∈ Family_open_set(PM). -/
theorem th30 (PM : METRIC_1.MetrStruct.{u}) : PM.carrier ∈ Family_open_set PM := by
  rw [mem_Family_open_set_iff (TARSKI.subset_refl PM.carrier)]
  intro x _
  exact th26 PM x

/-- Mizar PCOMPS_1:31: V, W ∈ Family_open_set(PM) → V ∩ W ∈ Family_open_set(PM). -/
theorem th31 {PM : METRIC_1.MetrStruct.{u}} {V W : TarskiSet.{u}}
    (hV : V ∈ Family_open_set PM) (hW : W ∈ Family_open_set PM) :
    V ∩ W ∈ Family_open_set PM := by
  have hVsub : V ⊆ PM.carrier := (ZFMISC_1.def1 PM.carrier V).mp (Family_open_set_isSubsetFamily PM V hV)
  have hWsub : W ⊆ PM.carrier := (ZFMISC_1.def1 PM.carrier W).mp (Family_open_set_isSubsetFamily PM W hW)
  have hVWsub : V ∩ W ⊆ PM.carrier := fun x hx => hVsub x ((XBOOLE_0.def4 V W x).mp hx).1
  rw [mem_Family_open_set_iff hVWsub]
  intro x hx
  have ⟨hxV, hxW⟩ := (XBOOLE_0.def4 V W x).mp hx
  have hxe : STRUCT_0.isElement x PM.toOneSorted := SUBSET_1.isElement_of (hVsub x hxV)
  rcases (mem_Family_open_set_iff hVsub).mp hV x hxV with ⟨r1, hr1R, hr1pos, hsub1⟩
  rcases (mem_Family_open_set_iff hWsub).mp hW x hxW with ⟨r2, hr2R, hr2pos, hsub2⟩
  rcases real_le_total hr1R hr2R with hle | hle
  · exact ⟨r1, hr1R, hr1pos, fun y hy => (XBOOLE_0.def4 V W y).mpr ⟨hsub1 y hy, hsub2 y (th1 hxe hr1R hr2R hle y hy)⟩⟩
  · exact ⟨r2, hr2R, hr2pos, fun y hy => (XBOOLE_0.def4 V W y).mpr ⟨hsub1 y (th1 hxe hr2R hr1R hle y hy), hsub2 y hy⟩⟩

/-- Mizar PCOMPS_1:32: A ⊆ Family_open_set(PM) → union A ∈ Family_open_set(PM). -/
theorem th32 {PM : METRIC_1.MetrStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ Family_open_set PM) :
    TARSKI.union A ∈ Family_open_set PM := by
  have hAfam : SETFAM_1.isSubsetFamily A PM.carrier := fun V hV => Family_open_set_isSubsetFamily PM V (hA V hV)
  rw [mem_Family_open_set_iff (union_subset_carrier hAfam)]
  intro x hx
  rcases (TARSKI.def4 A x).mp hx with ⟨V, hxV, hVA⟩
  have hVsub : V ⊆ PM.carrier := (ZFMISC_1.def1 PM.carrier V).mp (hAfam V hVA)
  rcases (mem_Family_open_set_iff hVsub).mp (hA V hVA) x hxV with ⟨r, hrR, hrpos, hsub⟩
  exact ⟨r, hrR, hrpos, fun y hy => (TARSKI.def4 A y).mpr ⟨V, hsub y hy, hVA⟩⟩

/-- Mizar PCOMPS_1:def 5: TopSpaceMetr PM = TopStruct(# carrier PM, Family_open_set PM #). -/
noncomputable def TopSpaceMetr (PM : METRIC_1.MetrStruct.{u}) : PRE_TOPC.TopStruct.{u} where
  carrier := PM.carrier
  topology := Family_open_set PM
  topology_family := Family_open_set_isSubsetFamily PM

/-- Mizar PCOMPS_1:33 & registration 2: TopSpaceMetr PM is a TopSpace. -/
theorem th33 (PM : METRIC_1.MetrStruct.{u}) : PRE_TOPC.isTopSpace (TopSpaceMetr PM) :=
  ⟨th30 PM, fun _ _ hA => th32 hA, fun _ _ _ _ hV hW => th31 hV hW⟩

/-- Mizar PCOMPS_1 registration 3: for non empty PM, TopSpaceMetr PM is non empty. -/
theorem TopSpaceMetr_nonempty {PM : METRIC_1.MetrStruct.{u}} (hPM : PM.carrier ≠ (∅ : TarskiSet.{u})) :
    (TopSpaceMetr PM).carrier ≠ (∅ : TarskiSet.{u}) :=
  hPM

/-- Mizar PCOMPS_1:34: for non empty MetrSpace PM, TopSpaceMetr PM is T_2. -/
theorem th34 {PM : METRIC_1.MetrStruct.{u}} (hPMne : PM.carrier ≠ (∅ : TarskiSet.{u}))
    (hPM : METRIC_1.isMetrSpace PM) : PRE_TOPC.isT2 (TopSpaceMetr PM) := by
  intro p q hp hq hpq
  have hdR : XREAL_0.isReal (METRIC_1.dist PM p q) := METRIC_1.dist_isReal hp hq
  have hd_ge0 : XXREAL_0.le (∅ : TarskiSet.{u}) (METRIC_1.dist PM p q) :=
    METRIC_1.th5 hPM.2.2.1 hPM.2.2.2 hPM.1 hp hq
  have hd_ne0 : METRIC_1.dist PM p q ≠ (∅ : TarskiSet.{u}) := fun h0 => hpq (hPM.2.1 p q hp hq h0)
  have hd_pos : XXREAL_0.lt (∅ : TarskiSet.{u}) (METRIC_1.dist PM p q) := ⟨hd_ge0, fun h => hd_ne0 h.symm⟩
  let r := XCMPLX_0.div (METRIC_1.dist PM p q) XCMPLX_1.two
  have hrR : XREAL_0.isReal r := XREAL_0.div_isReal hdR two_isReal
  have hrPos : XXREAL_0.lt (∅ : TarskiSet.{u}) r := XREAL_1.th139 hdR two_isReal hd_pos zero_lt_two
  have hpBall : p ∈ METRIC_1.Ball PM p r := by
    rw [METRIC_1.th11 hp hp]
    exact ⟨hPMne, by change XXREAL_0.lt (BINOP_1.apply2 PM.distance p p) r; rw [hPM.1 p hp]; exact hrPos⟩
  have hqBall : q ∈ METRIC_1.Ball PM q r := by
    rw [METRIC_1.th11 hq hq]
    exact ⟨hPMne, by change XXREAL_0.lt (BINOP_1.apply2 PM.distance q q) r; rw [hPM.1 q hq]; exact hrPos⟩
  have hmiss : XBOOLE_0.misses (METRIC_1.Ball PM p r) (METRIC_1.Ball PM q r) := by
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4]
    refine ⟨fun ⟨hxp, hxq⟩ => False.elim ?_, fun hx => False.elim ((XBOOLE_0.empty_iff x).mp hx)⟩
    have hxe : STRUCT_0.isElement x PM.toOneSorted := SUBSET_1.isElement_of (METRIC_1.Ball_sub PM p r x hxp)
    have ⟨_, hpx⟩ := (METRIC_1.th11 hp hxe).mp hxp
    have ⟨_, hqx⟩ := (METRIC_1.th11 hq hxe).mp hxq
    have hpxR : XREAL_0.isReal (METRIC_1.dist PM p x) := METRIC_1.dist_isReal hp hxe
    have hqxR : XREAL_0.isReal (METRIC_1.dist PM q x) := METRIC_1.dist_isReal hq hxe
    have hxqR : XREAL_0.isReal (METRIC_1.dist PM x q) := METRIC_1.dist_isReal hxe hq
    have hxq_lt : XXREAL_0.lt (METRIC_1.dist PM x q) r := by unfold METRIC_1.dist; rw [hPM.2.2.1 x q hxe hq]; exact hqx
    have hsum_lt : XXREAL_0.lt (XCMPLX_0.add (METRIC_1.dist PM p x) (METRIC_1.dist PM x q)) (XCMPLX_0.add r r) :=
      XREAL_1.th8 hpxR hrR hxqR hrR hpx hxq_lt.1
    have h2r : XCMPLX_0.add r r = METRIC_1.dist PM p q := by
      dsimp only [r]
      exact XCMPLX_1.th65 (XCMPLX_0.real_isComplex hdR)
    rw [h2r] at hsum_lt
    have htri : XXREAL_0.le (METRIC_1.dist PM p q) (XCMPLX_0.add (METRIC_1.dist PM p x) (METRIC_1.dist PM x q)) :=
      hPM.2.2.2 p x q hp hxe hq
    have hlt_self : XXREAL_0.lt (METRIC_1.dist PM p q) (METRIC_1.dist PM p q) :=
      lt_of_le_of_lt_real hdR (XREAL_0.add_isReal hpxR hxqR) hdR htri hsum_lt
    exact hlt_self.2 rfl
  exact ⟨METRIC_1.Ball PM p r, METRIC_1.Ball PM q r,
    METRIC_1.Ball_sub PM p r, METRIC_1.Ball_sub PM q r,
    th29 hPM.2.2.2 hp hrR, th29 hPM.2.2.2 hq hrR, hpBall, hqBall, hmiss⟩

/-- Mizar PCOMPS_1 registration 4: existence of a T_2 non empty TopSpace. -/
theorem T2_nonempty_TopSpace_exists :
    ∃ T : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace T ∧ T.carrier ≠ (∅ : TarskiSet.{u}) ∧ PRE_TOPC.isT2 T := by
  have htriv := METRIC_1.trivialMetrSpace_isMetrSpace.{u, u}
  exact ⟨TopSpaceMetr METRIC_1.trivialMetrSpace.{u}, th33 _, htriv.1, th34 htriv.1 htriv.2⟩

/-- Mizar PCOMPS_1:def 6: f is_metric_of D. -/
def isMetricOf (f D : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f (ZFMISC_1.product D D) NUMBERS.REAL ∧
  ∀ a b c, STRUCT_0.isElement a (STRUCT_0.OneSorted.mk D) →
    STRUCT_0.isElement b (STRUCT_0.OneSorted.mk D) →
    STRUCT_0.isElement c (STRUCT_0.OneSorted.mk D) →
    (BINOP_1.apply2 f a b = (∅ : TarskiSet.{u}) ↔ a = b) ∧
    BINOP_1.apply2 f a b = BINOP_1.apply2 f b a ∧
    XXREAL_0.le (BINOP_1.apply2 f a c) (XCMPLX_0.add (BINOP_1.apply2 f a b) (BINOP_1.apply2 f b c))

/-- Mizar PCOMPS_1:35: f is_metric_of D ↔ MetrStruct(# D, f #) is MetrSpace. -/
theorem th35 {D f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D D) NUMBERS.REAL) :
    isMetricOf f D ↔ METRIC_1.isMetrSpace (METRIC_1.MetrStruct.mk (STRUCT_0.OneSorted.mk D) f hf) := by
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨fun a ha => ((hall a a a ha ha ha).1).mpr rfl,
            fun a b ha hb h0 => ((hall a b a ha hb ha).1).mp h0,
            fun a b ha hb => (hall a b a ha hb ha).2.1,
            fun a b c ha hb hc => (hall a b c ha hb hc).2.2⟩
  · rintro ⟨hrefl, hdisc, hsym, htri⟩
    refine ⟨hf, fun a b c ha hb hc => ⟨⟨fun h0 => hdisc a b ha hb h0, fun h => h ▸ hrefl a ha⟩,
      hsym a b ha hb, htri a b c ha hb hc⟩⟩

/-- Mizar PCOMPS_1:def 7: SpaceMetr(D, f). -/
noncomputable def SpaceMetr (D f : TarskiSet.{u})
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.product D D) NUMBERS.REAL) : METRIC_1.MetrStruct.{u} where
  toOneSorted := ⟨D⟩
  distance := f
  distance_isFunctionOf := hf

theorem SpaceMetr_isMetrSpace {D f : TarskiSet.{u}} (h : isMetricOf f D) :
    METRIC_1.isMetrSpace (SpaceMetr D f h.1) :=
  (th35 h.1).mp h

/-- Mizar PCOMPS_1:def 8: T is metrizable. -/
def isMetrizable (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∃ f, ∃ hf : isMetricOf f T.carrier, Family_open_set (SpaceMetr T.carrier f hf.1) = T.topology

/-- Mizar PCOMPS_1 registration 5: existence of a metrizable non empty TopSpace. -/
theorem metrizable_nonempty_TopSpace_exists :
    ∃ T : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace T ∧ T.carrier ≠ (∅ : TarskiSet.{u}) ∧ isMetrizable T := by
  let PM := METRIC_1.trivialMetrSpace.{u}
  have htriv := METRIC_1.trivialMetrSpace_isMetrSpace.{u, u}
  have hM : isMetricOf PM.distance PM.carrier :=
    (th35 PM.distance_isFunctionOf).mpr htriv.2
  refine ⟨TopSpaceMetr PM, th33 PM, htriv.1, PM.distance, hM, rfl⟩

/-- Mizar PCOMPS_1:36: D ≠ ∅ ∧ f is_metric_of D → SpaceMetr(D, f) is non empty. -/
theorem th36 {D f : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u})) (h : isMetricOf f D) :
    (SpaceMetr D f h.1).carrier ≠ (∅ : TarskiSet.{u}) :=
  hD

end PCOMPS_1

end
