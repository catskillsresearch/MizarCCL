module

public import MizarCCL.HEINE
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.ABSVALUE
public import MizarCCL.TSEP_1
public import MizarCCL.TMAP_1
public import MizarCCL.CONNSP_1
public import MizarCCL.SEQ_4

/-!
# Mizar TREAL_1 — The Brouwer Fixed Point Theorem for Intervals

Translation of Mizar MML article TREAL_1 (Toshihiko Watanabe).
-/

@[expose] public section

namespace TREAL_1

local infix:50 " ≤ᵉ " => XXREAL_0.le
local infix:50 " <ᵉ " => XXREAL_0.lt
local infixl:65 " +ᶜ " => XCMPLX_0.add
local infixl:65 " -ᶜ " => XCMPLX_0.sub
local infixl:70 " *ᶜ " => XCMPLX_0.mul
local infixl:70 " /ᶜ " => XCMPLX_0.div

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem not_empty_of_nonempty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun he => h (XBOOLE_0.empty_eq he)

private theorem mem_elem {S : STRUCT_0.OneSorted.{u}} {a : TarskiSet.{u}}
    (hne : S.carrier ≠ (∅ : TarskiSet.{u})) (ha : a ∈ S.carrier) : STRUCT_0.isElement a S :=
  (SUBSET_1.isElement_iff_mem (not_empty_of_nonempty hne)).mpr ha

private theorem REAL_ne : (NUMBERS.REAL : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty ∅ (h ▸ RFUNCT_3.zero_isReal)

private theorem realC {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XCMPLX_0.isComplex x :=
  XCMPLX_0.real_isComplex hx

private theorem realE {x : TarskiSet.{u}} (hx : XREAL_0.isReal x) : XXREAL_0.isExtReal x :=
  XXREAL_0.real_isExtReal hx

private theorem mem_closedInt_iff {a b x : TarskiSet.{u}} (hx : XREAL_0.isReal x) :
    x ∈ XXREAL_1.closedInt a b ↔ a ≤ᵉ x ∧ x ≤ᵉ b :=
  XXREAL_1.th1 (realE hx)

private theorem closedInt_subset_closedInt {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hac : a ≤ᵉ c) (hdb : d ≤ᵉ b) :
    XXREAL_1.closedInt c d ⊆ XXREAL_1.closedInt a b := by
  intro x hx
  have hxR : XREAL_0.isReal x := RCOMP_1.closedInt_subset_REAL hc hd x hx
  rcases (mem_closedInt_iff hxR).mp hx with ⟨hcx, hxd⟩
  exact (mem_closedInt_iff hxR).mpr
    ⟨XXREAL_0.th2 (realE ha) (realE hc) (realE hxR) hac hcx,
     XXREAL_0.th2 (realE hxR) (realE hd) (realE hb) hxd hdb⟩

private theorem closedInt_mem_left {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hab : a ≤ᵉ b) :
    a ∈ XXREAL_1.closedInt a b :=
  (mem_closedInt_iff ha).mpr ⟨XXREAL_0.le_refl (realE ha), hab⟩

private theorem closedInt_mem_right {a b : TarskiSet.{u}} (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b) :
    b ∈ XXREAL_1.closedInt a b :=
  (mem_closedInt_iff hb).mpr ⟨hab, XXREAL_0.le_refl (realE hb)⟩

private theorem sub_pos_of_lt {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (hxy : x <ᵉ y) : (∅ : TarskiSet.{u}) <ᵉ y -ᶜ x :=
  XREAL_1.th50 hx hy hxy

private theorem ball_in_RealSpace {x r y : TarskiSet.{u}} (hx : XREAL_0.isReal x)
    (hy : y ∈ METRIC_1.Ball METRIC_1.RealSpace x r) :
    XREAL_0.isReal y ∧ COMPLEX1.cabs (x -ᶜ y) <ᵉ r := by
  have hyR : y ∈ NUMBERS.REAL := by
    have hsub : METRIC_1.Ball METRIC_1.RealSpace.{u} x r ⊆ METRIC_1.RealSpace.{u}.carrier :=
      fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    exact hsub y hy
  have hdist : METRIC_1.dist METRIC_1.RealSpace.{u} x y <ᵉ r :=
    ((METRIC_1.th11 (mem_elem REAL_ne hx) (mem_elem REAL_ne hyR)).mp hy).2
  refine ⟨hyR, ?_⟩
  rw [← TOPMETR.th11 hx hyR rfl rfl]
  exact hdist

private theorem add_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a +ᶜ ∅ = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.add_mkComplex hr hs RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal,
      ARYTM_0.th11 hr RFUNCT_3.zero_isReal rfl, ARYTM_0.th11 hs RFUNCT_3.zero_isReal rfl]

private theorem add_lt_add_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a <ᵉ b) : a +ᶜ c <ᵉ b +ᶜ c :=
  ⟨(XREAL_1.th6 ha hb hc).mp h.1, fun heq => h.2 (XCMPLX_1.th2 (realC ha) (realC hb) (realC hc) heq)⟩

private theorem sub_lt_sub_right {a b c : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hc : XREAL_0.isReal c)
    (h : a <ᵉ b) : a -ᶜ c <ᵉ b -ᶜ c :=
  ⟨(XREAL_1.th9 ha hb hc).mp h.1, fun heq => h.2 (by
    have h1 := congrArg (fun z => z +ᶜ c) heq
    rw [← XCMPLX_1.th27 (realC ha) (realC hc), ← XCMPLX_1.th27 (realC hb) (realC hc)] at h1
    exact h1)⟩

private theorem abs_sub_lt_imp_lt_left {x y r : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hr : XREAL_0.isReal r)
    (h : COMPLEX1.cabs (x -ᶜ y) <ᵉ r) : y <ᵉ x +ᶜ r := by
  have hsubR : XREAL_0.isReal (x -ᶜ y) := XREAL_0.sub_isReal hx hy
  have hneg : XCMPLX_0.neg r <ᵉ x -ᶜ y := ((SEQ_2.th1 hr hsubR).mpr h).1
  have hlt1 : XCMPLX_0.neg r +ᶜ y <ᵉ (x -ᶜ y) +ᶜ y :=
    add_lt_add_right (XREAL_0.neg_isReal hr) hsubR hy hneg
  rw [← XCMPLX_1.th27 (realC hx) (realC hy)] at hlt1
  have hlt2 : (XCMPLX_0.neg r +ᶜ y) +ᶜ r <ᵉ x +ᶜ r :=
    add_lt_add_right (XREAL_0.add_isReal (XREAL_0.neg_isReal hr) hy) hx hr hlt1
  have hsimp : (XCMPLX_0.neg r +ᶜ y) +ᶜ r = y := by
    rw [XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (realC hr)) (realC hy),
        ← XCMPLX_1.th1 (realC hy) (XCMPLX_0.neg_isComplex (realC hr)) (realC hr),
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (realC hr)) (realC hr)]
    have h0 : r +ᶜ XCMPLX_0.neg r = (∅ : TarskiSet.{u}) := XCMPLX_1.th14 (realC hr)
    rw [h0]
    exact add_zero_c (realC hy)
  rw [hsimp] at hlt2
  exact hlt2

private theorem abs_sub_lt_imp_lt_right {x y r : TarskiSet.{u}}
    (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y) (hr : XREAL_0.isReal r)
    (h : COMPLEX1.cabs (x -ᶜ y) <ᵉ r) : x -ᶜ r <ᵉ y := by
  have hsubR : XREAL_0.isReal (x -ᶜ y) := XREAL_0.sub_isReal hx hy
  have hpos : x -ᶜ y <ᵉ r := ((SEQ_2.th1 hr hsubR).mpr h).2
  have hlt1 : (x -ᶜ y) +ᶜ y <ᵉ r +ᶜ y :=
    add_lt_add_right hsubR hr hy hpos
  rw [← XCMPLX_1.th27 (realC hx) (realC hy)] at hlt1
  have hlt2 : x -ᶜ r <ᵉ (r +ᶜ y) -ᶜ r :=
    sub_lt_sub_right hx (XREAL_0.add_isReal hr hy) hr hlt1
  have hsimp : (r +ᶜ y) -ᶜ r = y := by
    rw [XCMPLX_0.add_comm (realC hr) (realC hy)]
    exact (XCMPLX_1.th26 (realC hy) (realC hr)).symm
  rw [hsimp] at hlt2
  exact hlt2

private theorem not_le_of_lt {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (h : x <ᵉ y) : ¬ y ≤ᵉ x :=
  fun hyx => h.2 (XXREAL_0.th1 (realE hx) (realE hy) h.1 hyx)

/-! ## Section 1: Properties of Topological Intervals (Lm1–Lm2, Th1–Th6, Def1–Def2) -/

/-- Mizar TREAL_1:Lm1: every element of [.a, b.] is a real number. -/
theorem lm1 {a b x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hx : x ∈ XXREAL_1.closedInt a b) : XREAL_0.isReal x :=
  RCOMP_1.closedInt_subset_REAL ha hb x hx

/-- Mizar TREAL_1:Lm2: every point of Closed-Interval-TSpace(a, b) is a real number. -/
theorem lm2 {a b x : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) (hx : x ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier) :
    XREAL_0.isReal x :=
  lm1 ha hb hx

/-- Mizar TREAL_1:1 (Th1): every closed interval [.a, b.] is closed in R^1. -/
theorem th1 {a b A : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (_hA : A ⊆ TOPMETR.R1.{u}.carrier) (hEq : A = XXREAL_1.closedInt a b) :
    PRE_TOPC.isClosed TOPMETR.R1 A := by
  have hcomp_sub : PRE_TOPC.compl TOPMETR.R1.{u}.toOneSorted A ⊆ METRIC_1.RealSpace.{u}.carrier :=
    fun x hx => ((XBOOLE_0.sdiffSet_iff _ _ x).mp hx).1
  show PRE_TOPC.isOpen TOPMETR.R1 (PRE_TOPC.compl TOPMETR.R1.{u}.toOneSorted A)
  refine (TOPMETR.th15 hcomp_sub).mpr ?_
  intro x hx
  rcases (XBOOLE_0.sdiffSet_iff _ _ x).mp hx with ⟨hxR, hxnotA⟩
  rw [hEq] at hxnotA
  by_cases hax : a ≤ᵉ x
  · have hbx : b <ᵉ x := by
      rcases XXREAL_0.le_connected (realE hxR) (realE hb) with hxb | hbx
      · exact absurd ((mem_closedInt_iff hxR).mpr ⟨hax, hxb⟩) hxnotA
      · exact ⟨hbx, fun heq => hxnotA ((mem_closedInt_iff hxR).mpr
          ⟨hax, heq ▸ XXREAL_0.le_refl (realE hb)⟩)⟩
    refine ⟨x -ᶜ b, XREAL_0.sub_isReal hxR hb, sub_pos_of_lt hb hxR hbx, ?_⟩
    intro y hy
    rcases ball_in_RealSpace hxR hy with ⟨hyR, habs⟩
    have hby : b <ᵉ y := by
      have h1 := abs_sub_lt_imp_lt_right hxR hyR (XREAL_0.sub_isReal hxR hb) habs
      have h2 : x -ᶜ (x -ᶜ b) = b := XCMPLX_1.th18 (realC hxR) (realC hb)
      rw [h2] at h1; exact h1
    refine (XBOOLE_0.sdiffSet_iff _ _ y).mpr ⟨hyR, fun hyA => ?_⟩
    rw [hEq] at hyA
    exact not_le_of_lt hb hyR hby ((mem_closedInt_iff hyR).mp hyA).2
  · have hxa : x <ᵉ a := by
      rcases XXREAL_0.le_connected (realE hxR) (realE ha) with hle | hle
      · exact ⟨hle, fun heq => hax (heq ▸ XXREAL_0.le_refl (realE hxR))⟩
      · exact absurd hle hax
    refine ⟨a -ᶜ x, XREAL_0.sub_isReal ha hxR, sub_pos_of_lt hxR ha hxa, ?_⟩
    intro y hy
    rcases ball_in_RealSpace hxR hy with ⟨hyR, habs⟩
    have hya : y <ᵉ a := by
      have h1 := abs_sub_lt_imp_lt_left hxR hyR (XREAL_0.sub_isReal ha hxR) habs
      have h2 : x +ᶜ (a -ᶜ x) = a := by
        rw [XCMPLX_0.add_comm (realC hxR) (XCMPLX_0.sub_isComplex (realC ha) (realC hxR))]
        exact (XCMPLX_1.th27 (realC ha) (realC hxR)).symm
      rw [h2] at h1; exact h1
    refine (XBOOLE_0.sdiffSet_iff _ _ y).mpr ⟨hyR, fun hyA => ?_⟩
    rw [hEq] at hyA
    exact not_le_of_lt hyR ha hya ((mem_closedInt_iff hyR).mp hyA).1

/-- Mizar TREAL_1:2 (Th2): Closed-Interval-TSpace(a, b) is a closed subspace of R^1. -/
theorem th2 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b) :
    BORSUK_1.isClosedSubSpace TOPMETR.R1 (TOPMETR.ClosedIntervalTSpace a b ha hb hab) := by
  have hsubA : XXREAL_1.closedInt a b ⊆ TOPMETR.R1.{u}.carrier :=
    RCOMP_1.closedInt_subset_REAL ha hb
  refine ⟨?_, th1 ha hb hsubA rfl⟩
  rw [TOPMETR.th19 ha hb hab]
  exact PRE_TOPC.restrictTop_isSubSpace hsubA

/-- Mizar TREAL_1:3: if a ≤ c ≤ d ≤ b then Closed-Interval-TSpace(c,d) is a closed subspace of Closed-Interval-TSpace(a,b). -/
theorem th3 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hac : a ≤ᵉ c) (hdb : d ≤ᵉ b) (hcd : c ≤ᵉ d) :
    BORSUK_1.isClosedSubSpace
      (TOPMETR.ClosedIntervalTSpace a b ha hb
        (XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hc) (XXREAL_0.real_isExtReal hb) hac
          (XXREAL_0.th2 (XXREAL_0.real_isExtReal hc) (XXREAL_0.real_isExtReal hd) (XXREAL_0.real_isExtReal hb) hcd hdb)))
      (TOPMETR.ClosedIntervalTSpace c d hc hd hcd) := by
  have hab : a ≤ᵉ b := XXREAL_0.th2 (realE ha) (realE hc) (realE hb) hac
    (XXREAL_0.th2 (realE hc) (realE hd) (realE hb) hcd hdb)
  have hsub_ab : PRE_TOPC.isSubSpace (TOPMETR.ClosedIntervalTSpace a b ha hb hab) TOPMETR.R1 :=
    (th2 ha hb hab).1
  have hsub_cd : PRE_TOPC.isSubSpace (TOPMETR.ClosedIntervalTSpace c d hc hd hcd) TOPMETR.R1 :=
    (th2 hc hd hcd).1
  have hcd_sub_ab : XXREAL_1.closedInt c d ⊆ XXREAL_1.closedInt a b :=
    closedInt_subset_closedInt ha hb hc hd hac hdb
  have hsub : PRE_TOPC.isSubSpace (TOPMETR.ClosedIntervalTSpace c d hc hd hcd)
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab) :=
    (TSEP_1.th4 hsub_cd hsub_ab).mp hcd_sub_ab
  refine ⟨hsub, ?_⟩
  have hclR1 : PRE_TOPC.isClosed TOPMETR.R1 (XXREAL_1.closedInt c d) :=
    th1 hc hd (RCOMP_1.closedInt_subset_REAL hc hd) rfl
  exact (PRE_TOPC.th13 hsub_ab hcd_sub_ab).mpr
    ⟨XXREAL_1.closedInt c d, RCOMP_1.closedInt_subset_REAL hc hd, hclR1,
      XBOOLE_1.th28 hcd_sub_ab⟩

/-- Mizar TREAL_1:4: union and meet of overlapping closed interval subspaces. -/
theorem th4 {a b c d : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hc : XREAL_0.isReal c) (hd : XREAL_0.isReal d)
    (hac : a ≤ᵉ c) (hbd : b ≤ᵉ d) (hcb : c ≤ᵉ b) :
    TOPMETR.ClosedIntervalTSpace a d ha hd
      (XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hd)
        (XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hc) (XXREAL_0.real_isExtReal hb) hac hcb) hbd) =
      TSEP_1.subspaceUnion TOPMETR.R1
        (TOPMETR.ClosedIntervalTSpace a b ha hb
          (XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hc) (XXREAL_0.real_isExtReal hb) hac hcb))
        (TOPMETR.ClosedIntervalTSpace c d hc hd
          (XXREAL_0.th2 (XXREAL_0.real_isExtReal hc) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hd) hcb hbd)) ∧
    TOPMETR.ClosedIntervalTSpace c b hc hb hcb =
      TSEP_1.subspaceMeet TOPMETR.R1
        (TOPMETR.ClosedIntervalTSpace a b ha hb
          (XXREAL_0.th2 (XXREAL_0.real_isExtReal ha) (XXREAL_0.real_isExtReal hc) (XXREAL_0.real_isExtReal hb) hac hcb))
        (TOPMETR.ClosedIntervalTSpace c d hc hd
          (XXREAL_0.th2 (XXREAL_0.real_isExtReal hc) (XXREAL_0.real_isExtReal hb) (XXREAL_0.real_isExtReal hd) hcb hbd)) := by
  have hab : a ≤ᵉ b := XXREAL_0.th2 (realE ha) (realE hc) (realE hb) hac hcb
  have hcd : c ≤ᵉ d := XXREAL_0.th2 (realE hc) (realE hb) (realE hd) hcb hbd
  have had : a ≤ᵉ d := XXREAL_0.th2 (realE ha) (realE hb) (realE hd) hab hbd
  have hunion : XXREAL_1.closedInt a d = XXREAL_1.closedInt a b ∪ XXREAL_1.closedInt c d := by
    apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
    constructor
    · intro hx
      have hxR := lm1 ha hd hx
      rcases (mem_closedInt_iff hxR).mp hx with ⟨hax, hxd⟩
      rcases XXREAL_0.le_connected (realE hxR) (realE hb) with hxb | hbx
      · exact Or.inl ((mem_closedInt_iff hxR).mpr ⟨hax, hxb⟩)
      · exact Or.inr ((mem_closedInt_iff hxR).mpr
          ⟨XXREAL_0.th2 (realE hc) (realE hb) (realE hxR) hcb hbx, hxd⟩)
    · rintro (hx | hx)
      · exact closedInt_subset_closedInt ha hd ha hb (XXREAL_0.le_refl (realE ha)) hbd x hx
      · exact closedInt_subset_closedInt ha hd hc hd hac (XXREAL_0.le_refl (realE hd)) x hx
  have hmeet : XXREAL_1.closedInt c b = XXREAL_1.closedInt a b ∩ XXREAL_1.closedInt c d := by
    apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4]
    constructor
    · intro hx
      exact ⟨closedInt_subset_closedInt ha hb hc hb hac (XXREAL_0.le_refl (realE hb)) x hx,
             closedInt_subset_closedInt hc hd hc hb (XXREAL_0.le_refl (realE hc)) hbd x hx⟩
    · rintro ⟨hx1, hx2⟩
      have hxR := lm1 ha hb hx1
      exact (mem_closedInt_iff hxR).mpr
        ⟨((mem_closedInt_iff hxR).mp hx2).1, ((mem_closedInt_iff hxR).mp hx1).2⟩
  constructor
  · rw [TOPMETR.th19 ha hd had]
    unfold TSEP_1.subspaceUnion
    rw [TOPMETR.th18 ha hb hab, TOPMETR.th18 hc hd hcd, hunion]
  · rw [TOPMETR.th19 hc hb hcb]
    unfold TSEP_1.subspaceMeet
    rw [TOPMETR.th18 ha hb hab, TOPMETR.th18 hc hd hcd, hmeet]

/-- Mizar TREAL_1:def 1: left endpoint (#)(a, b) = a of Closed-Interval-TSpace(a, b). -/
noncomputable def leftEnd (a _b : TarskiSet.{u}) : TarskiSet.{u} := a

/-- Coherence of Def1: (#)(a, b) ∈ |Closed-Interval-TSpace(a, b)|. -/
theorem leftEnd_mem {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) :
    leftEnd a b ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier :=
  closedInt_mem_left ha hab

/-- Mizar TREAL_1:def 2: right endpoint (a, b)(#) = b of Closed-Interval-TSpace(a, b). -/
noncomputable def rightEnd (_a b : TarskiSet.{u}) : TarskiSet.{u} := b

/-- Coherence of Def2: (a, b)(#) ∈ |Closed-Interval-TSpace(a, b)|. -/
theorem rightEnd_mem {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hab : a ≤ᵉ b) :
    rightEnd a b ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier :=
  closedInt_mem_right hb hab

/-- Mizar TREAL_1:5: 0[01] = (#)(0, 1) and 1[01] = (0, 1)(#). -/
theorem th5 :
    BORSUK_1.zero01.{u} = leftEnd (∅ : TarskiSet.{u}) (FUNCT_3.one : TarskiSet.{u}) ∧
    BORSUK_1.one01.{u} = rightEnd (∅ : TarskiSet.{u}) (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨rfl, rfl⟩

/-- Mizar TREAL_1:6: endpoint equalities for a ≤ b ≤ c. -/
theorem th6 {a b c : TarskiSet.{u}} (_hab : a ≤ᵉ b) (_hbc : b ≤ᵉ c) :
    leftEnd a b = leftEnd a c ∧ rightEnd b c = rightEnd a c :=
  ⟨rfl, rfl⟩


/-! ## Section 2: Homeomorphisms Between Closed Intervals (Def3–Def4, Th7–Th18) -/


private theorem mul_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ ∅ = ∅ := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  rw [XCMPLX_0.lm1, XCMPLX_0.mul_mkComplex hr hs RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal,
      ARYTM_0.th12 hr RFUNCT_3.zero_isReal rfl, ARYTM_0.th12 hs RFUNCT_3.zero_isReal rfl,
      ARYTM_0.opp_zero, ARYTM_0.th11 RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal rfl]

private theorem zero_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ *ᶜ a = ∅ := by
  rw [XCMPLX_0.mul_comm (realC RFUNCT_3.zero_isReal) ha, mul_zero_c ha]

private theorem mul_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a *ᶜ FUNCT_3.one = a := by
  obtain ⟨r, s, hr, hs, rfl⟩ := ARYTM_0.th9 ha
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ARYTM_0.mkComplex FUNCT_3.one ∅ :=
    ((ARYTM_0.def5 FUNCT_3.one ∅).1 rfl).symm
  rw [h1, XCMPLX_0.mul_mkComplex hr hs RFUNCT_3.one_isReal RFUNCT_3.zero_isReal,
      ARYTM_0.th19 hr RFUNCT_3.one_isReal rfl,
      ARYTM_0.th12 hs RFUNCT_3.zero_isReal rfl, ARYTM_0.opp_zero,
      ARYTM_0.th11 hr RFUNCT_3.zero_isReal rfl,
      ARYTM_0.th12 hr RFUNCT_3.zero_isReal rfl,
      ARYTM_0.th19 hs RFUNCT_3.one_isReal rfl,
      ARYTM_0.add_comm RFUNCT_3.zero_isReal hs, ARYTM_0.th11 hs RFUNCT_3.zero_isReal rfl]

private theorem one_mul_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : FUNCT_3.one *ᶜ a = a := by
  rw [XCMPLX_0.mul_comm (realC RFUNCT_3.one_isReal) ha, mul_one_c ha]

private theorem zero_add_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : ∅ +ᶜ a = a := by
  rw [XCMPLX_0.add_comm (realC RFUNCT_3.zero_isReal) ha, add_zero_c ha]

private theorem sub_zero_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a -ᶜ ∅ = a := by
  change a +ᶜ XCMPLX_0.neg ∅ = a
  have h0 : XCMPLX_0.neg (∅ : TarskiSet.{u}) = ∅ := by
    have := XCMPLX_1.th14 (realC RFUNCT_3.zero_isReal)
    change (∅ : TarskiSet.{u}) +ᶜ XCMPLX_0.neg ∅ = ∅ at this
    rw [zero_add_c (XCMPLX_0.neg_isComplex (realC RFUNCT_3.zero_isReal))] at this
    exact this
  rw [h0, add_zero_c ha]

private theorem div_one_c {a : TarskiSet.{u}} (ha : XCMPLX_0.isComplex a) : a /ᶜ FUNCT_3.one = a := by
  have h1ne : (FUNCT_3.one : TarskiSet.{u}) ≠ ∅ := by
    intro h
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
      rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
    rw [h] at hmem; exact not_mem_empty ∅ hmem
  have := XCMPLX_1.th87 ha (realC RFUNCT_3.one_isReal) h1ne
  rw [mul_one_c (XCMPLX_0.div_isComplex ha (realC RFUNCT_3.one_isReal))] at this
  exact this

/-- Construct a function graph from a domain D and a Lean function F. -/
noncomputable def mkGraph (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda D F)

private theorem mkGraph_spec (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (mkGraph D F) ∧ RELAT_1.dom (mkGraph D F) = D ∧
    ∀ x, x ∈ D → FUNCT_1.apply (mkGraph D F) x = F x :=
  Classical.choose_spec (FUNCT_1.sch_Lambda D F)

private theorem mkGraph_isFunction (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (mkGraph D F) :=
  (mkGraph_spec D F).1

private theorem mkGraph_dom (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    RELAT_1.dom (mkGraph D F) = D :=
  (mkGraph_spec D F).2.1

private theorem mkGraph_apply (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u})
    {x : TarskiSet.{u}} (hx : x ∈ D) :
    FUNCT_1.apply (mkGraph D F) x = F x :=
  (mkGraph_spec D F).2.2 x hx

private theorem mkGraph_isFunctionOf {D C : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hmap : ∀ x, x ∈ D → F x ∈ C) :
    FUNCT_2.isFunctionOf (mkGraph D F) D C := by
  refine FUNCT_2.functionOf_of (mkGraph_isFunction D F) (mkGraph_dom D F) ?_
  intro y hy
  rcases (FUNCT_1.def3 (mkGraph_isFunction D F).2).mp hy with ⟨x, hxdom, rfl⟩
  rw [mkGraph_dom] at hxdom
  rw [mkGraph_apply D F hxdom]
  exact hmap x hxdom

/-- Helper: restriction of a continuous map R^1 → R^1 to subspaces X, Y of R^1 is continuous. -/
private theorem affine_subspace_continuous {X Y : PRE_TOPC.TopStruct.{u}}
    (hX : PRE_TOPC.isSubSpace X TOPMETR.R1) (hY : PRE_TOPC.isSubSpace Y TOPMETR.R1)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {f a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b)
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hval : ∀ x, x ∈ X.carrier → FUNCT_1.apply f x = a *ᶜ x +ᶜ b) :
    PRE_TOPC.isContinuous X Y f := by
  let g := mkGraph NUMBERS.REAL (fun x => a *ᶜ x +ᶜ b)
  have hg_fn : FUNCT_2.isFunctionOf g TOPMETR.R1.{u}.carrier TOPMETR.R1.{u}.carrier :=
    mkGraph_isFunctionOf fun x hx => XREAL_0.add_isReal (XREAL_0.mul_isReal ha hx) hb
  have hg_cont : PRE_TOPC.isContinuous TOPMETR.R1 TOPMETR.R1 g :=
    TOPMETR.th21 ha hb hg_fn (fun x hx => mkGraph_apply NUMBERS.REAL _ hx)
  intro P hPY hPcl
  rcases (PRE_TOPC.th13 hY hPY).mp hPcl with ⟨Q, hQR, hQcl, hPQ⟩
  have hgQcl : PRE_TOPC.isClosed TOPMETR.R1 (RELAT_1.invimage g Q) := hg_cont Q hQR hQcl
  have hinv_sub : RELAT_1.invimage f P ⊆ X.carrier := by
    intro x hx
    rcases (FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hf).2).mp hx with ⟨hxdom, _⟩
    rw [FUNCT_2.functionOf_dom_eq hf hYne] at hxdom; exact hxdom
  refine (PRE_TOPC.th13 hX hinv_sub).mpr ⟨RELAT_1.invimage g Q, ?_, hgQcl, ?_⟩
  · intro x hx
    rcases (FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hg_fn).2).mp hx with ⟨hxdom, _⟩
    rw [FUNCT_2.functionOf_dom_eq hg_fn REAL_ne] at hxdom; exact hxdom
  · apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4]
    have hffun := FUNCT_2.functionOf_isFunction hf
    have hgfun := FUNCT_2.functionOf_isFunction hg_fn
    constructor
    · rintro ⟨hxg, hxX⟩
      rcases (FUNCT_1.def7 hgfun.2).mp hxg with ⟨_, hgxQ⟩
      have hxR : x ∈ NUMBERS.REAL := hX.1 x hxX
      have hgx_eq : FUNCT_1.apply g x = FUNCT_1.apply f x := by
        rw [mkGraph_apply NUMBERS.REAL _ hxR, hval x hxX]
      rw [hgx_eq] at hgxQ
      have hfxY : FUNCT_1.apply f x ∈ Y.carrier := FUNCT_2.th5 hf hYne hxX
      have hfxP : FUNCT_1.apply f x ∈ P := by
        rw [← hPQ]; exact (XBOOLE_0.def4 Q Y.carrier _).mpr ⟨hgxQ, hfxY⟩
      refine (FUNCT_1.def7 hffun.2).mpr ⟨?_, hfxP⟩
      rw [FUNCT_2.functionOf_dom_eq hf hYne]; exact hxX
    · intro hxf
      rcases (FUNCT_1.def7 hffun.2).mp hxf with ⟨hxdom, hfxP⟩
      rw [FUNCT_2.functionOf_dom_eq hf hYne] at hxdom
      have hxR : x ∈ NUMBERS.REAL := hX.1 x hxdom
      rw [← hPQ] at hfxP
      have hfxQ : FUNCT_1.apply f x ∈ Q := ((XBOOLE_0.def4 Q Y.carrier _).mp hfxP).1
      have hgxQ : FUNCT_1.apply g x ∈ Q := by
        rw [mkGraph_apply NUMBERS.REAL _ hxR, ← hval x hxdom]; exact hfxQ
      refine ⟨(FUNCT_1.def7 hgfun.2).mpr ⟨?_, hgxQ⟩, hxdom⟩
      rw [FUNCT_2.functionOf_dom_eq hg_fn REAL_ne]; exact hxR

/-- Mizar TREAL_1:def 3: L[01](t1, t2) on [.0, 1.], sending s ↦ (1 - s)*t1 + s*t2. -/
noncomputable def L01 (t1 t2 : TarskiSet.{u}) : TarskiSet.{u} :=
  mkGraph (XXREAL_1.closedInt (∅ : TarskiSet.{u}) FUNCT_3.one)
    (fun s => ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ t1 +ᶜ s *ᶜ t2)

/-- Value of L[01](t1, t2) at s ∈ [.0, 1.]. -/
theorem L01_apply {t1 t2 s : TarskiSet.{u}}
    (hs : s ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier) :
    FUNCT_1.apply (L01 t1 t2) s = ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ t1 +ᶜ s *ᶜ t2 :=
  mkGraph_apply _ _ hs

/-- Coherence of Def3: L[01](t1, t2) is a Function of Closed-Interval-TSpace(0,1), Closed-Interval-TSpace(a,b). -/
theorem L01_isFunctionOf {a b t1 t2 : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier) :
    FUNCT_2.isFunctionOf (L01 t1 t2)
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier := by
  have ht1R := lm2 ha hb hab ht1
  have ht2R := lm2 ha hb hab ht2
  rcases (mem_closedInt_iff ht1R).mp ht1 with ⟨hat1, ht1b⟩
  rcases (mem_closedInt_iff ht2R).mp ht2 with ⟨hat2, ht2b⟩
  refine mkGraph_isFunctionOf fun s hs => ?_
  have hsR := lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 hs
  rcases (mem_closedInt_iff hsR).mp hs with ⟨h0s, hs1⟩
  have h1sR : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) := XREAL_0.sub_isReal RFUNCT_3.one_isReal hsR
  have h0_1s : (∅ : TarskiSet.{u}) ≤ᵉ (FUNCT_3.one : TarskiSet.{u}) -ᶜ s := XREAL_1.th48 hsR RFUNCT_3.one_isReal hs1
  have hvalR : XREAL_0.isReal (((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ t1 +ᶜ s *ᶜ t2) :=
    XREAL_0.add_isReal (XREAL_0.mul_isReal h1sR ht1R) (XREAL_0.mul_isReal hsR ht2R)
  have hsum_eq : ∀ u, XREAL_0.isReal u → ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ u +ᶜ s *ᶜ u = u := by
    intro u hu
    have hdist : ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s +ᶜ s) *ᶜ u =
        ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ u +ᶜ s *ᶜ u := by
      have h := XCMPLX_1.th8 (realC hu) (realC h1sR) (realC hsR)
      rw [XCMPLX_0.mul_comm (realC hu) (XCMPLX_0.add_isComplex (realC h1sR) (realC hsR)),
          XCMPLX_0.mul_comm (realC hu) (realC h1sR),
          XCMPLX_0.mul_comm (realC hu) (realC hsR)] at h
      exact h
    rw [← hdist]
    rw [← XCMPLX_1.th27 (realC RFUNCT_3.one_isReal) (realC hsR), one_mul_c (realC hu)]
  refine (mem_closedInt_iff hvalR).mpr ⟨?_, ?_⟩
  · have h1 : ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ a ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ t1 := by
      have := XREAL_1.th64 ha ht1R h1sR hat1 h0_1s
      rwa [XCMPLX_0.mul_comm (realC ha) (realC h1sR), XCMPLX_0.mul_comm (realC ht1R) (realC h1sR)] at this
    have h2 : s *ᶜ a ≤ᵉ s *ᶜ t2 := by
      have := XREAL_1.th64 ha ht2R hsR hat2 h0s
      rwa [XCMPLX_0.mul_comm (realC ha) (realC hsR), XCMPLX_0.mul_comm (realC ht2R) (realC hsR)] at this
    have h3 := XREAL_1.th7 (XREAL_0.mul_isReal h1sR ha) (XREAL_0.mul_isReal h1sR ht1R)
      (XREAL_0.mul_isReal hsR ha) (XREAL_0.mul_isReal hsR ht2R) h1 h2
    rw [hsum_eq a ha] at h3; exact h3
  · have h1 : ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ t1 ≤ᵉ ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ b := by
      have := XREAL_1.th64 ht1R hb h1sR ht1b h0_1s
      rwa [XCMPLX_0.mul_comm (realC ht1R) (realC h1sR), XCMPLX_0.mul_comm (realC hb) (realC h1sR)] at this
    have h2 : s *ᶜ t2 ≤ᵉ s *ᶜ b := by
      have := XREAL_1.th64 ht2R hb hsR ht2b h0s
      rwa [XCMPLX_0.mul_comm (realC ht2R) (realC hsR), XCMPLX_0.mul_comm (realC hb) (realC hsR)] at this
    have h3 := XREAL_1.th7 (XREAL_0.mul_isReal h1sR ht1R) (XREAL_0.mul_isReal h1sR hb)
      (XREAL_0.mul_isReal hsR ht2R) (XREAL_0.mul_isReal hsR hb) h1 h2
    rw [hsum_eq b hb] at h3; exact h3

private theorem L01_affine_eq {t1 t2 s : TarskiSet.{u}}
    (ht1 : XREAL_0.isReal t1) (ht2 : XREAL_0.isReal t2) (hs : XREAL_0.isReal s) :
    ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ t1 +ᶜ s *ᶜ t2 = (t2 -ᶜ t1) *ᶜ s +ᶜ t1 := by
  have ht1C := realC ht1; have ht2C := realC ht2; have hsC := realC hs; have h1C := realC RFUNCT_3.one_isReal
  have h1 : ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ t1 = t1 -ᶜ (s *ᶜ t1) := by
    rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex h1C hsC) ht1C,
        XCMPLX_1.th40 ht1C h1C hsC, mul_one_c ht1C, XCMPLX_0.mul_comm ht1C hsC]
  have h2 : (t2 -ᶜ t1) *ᶜ s = s *ᶜ t2 -ᶜ s *ᶜ t1 := by
    rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex ht2C ht1C) hsC,
        XCMPLX_1.th40 hsC ht2C ht1C]
  rw [h1, h2]
  have hst1C := XCMPLX_0.mul_isComplex hsC ht1C
  have hst2C := XCMPLX_0.mul_isComplex hsC ht2C
  change (t1 +ᶜ XCMPLX_0.neg (s *ᶜ t1)) +ᶜ s *ᶜ t2 = (s *ᶜ t2 +ᶜ XCMPLX_0.neg (s *ᶜ t1)) +ᶜ t1
  have hnst1 := XCMPLX_0.neg_isComplex hst1C
  rw [XCMPLX_0.add_comm ht1C hnst1,
      ← XCMPLX_1.th1 hnst1 ht1C hst2C,
      XCMPLX_0.add_comm ht1C hst2C,
      XCMPLX_1.th1 hnst1 hst2C ht1C,
      XCMPLX_0.add_comm hnst1 hst2C]

/-- Mizar TREAL_1:7 (Th7): L[01](t1, t2).s = (t2 - t1)*s + t1. -/
theorem th7 {a b t1 t2 s : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier)
    (hs : s ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier) :
    FUNCT_1.apply (L01 t1 t2) s = (t2 -ᶜ t1) *ᶜ s +ᶜ t1 := by
  rw [L01_apply hs]
  exact L01_affine_eq (lm2 ha hb hab ht1) (lm2 ha hb hab ht2) (lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 hs)

/-- Mizar TREAL_1:8 (Th8): L[01](t1, t2) is continuous. -/
theorem th8 {a b t1 t2 : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier) :
    PRE_TOPC.isContinuous
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab)
      (L01 t1 t2) :=
  affine_subspace_continuous
    (th2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).1
    (th2 ha hb hab).1
    (TOPMETR.closedInt_ne_empty ha hab)
    (XREAL_0.sub_isReal (lm2 ha hb hab ht2) (lm2 ha hb hab ht1))
    (lm2 ha hb hab ht1)
    (L01_isFunctionOf ha hb hab ht1 ht2)
    (fun _s hs => th7 ha hb hab ht1 ht2 hs)

/-- Mizar TREAL_1:9: L[01](t1, t2).(#)(0,1) = t1 and L[01](t1, t2).(0,1)(#) = t2. -/
theorem th9 {a b t1 t2 : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier) :
    FUNCT_1.apply (L01 t1 t2) (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) = t1 ∧
    FUNCT_1.apply (L01 t1 t2) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) = t2 := by
  have ht1C := realC (lm2 ha hb hab ht1)
  have ht2C := realC (lm2 ha hb hab ht2)
  constructor
  · rw [L01_apply (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)]
    change ((FUNCT_3.one : TarskiSet.{u}) -ᶜ ∅) *ᶜ t1 +ᶜ ∅ *ᶜ t2 = t1
    rw [sub_zero_c (realC RFUNCT_3.one_isReal), one_mul_c ht1C, zero_mul_c ht2C, add_zero_c ht1C]
  · rw [L01_apply (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)]
    change ((FUNCT_3.one : TarskiSet.{u}) -ᶜ FUNCT_3.one) *ᶜ t1 +ᶜ FUNCT_3.one *ᶜ t2 = t2
    rw [XCMPLX_1.th14 (realC RFUNCT_3.one_isReal), zero_mul_c ht1C, one_mul_c ht2C, zero_add_c ht2C]

/-- Mizar TREAL_1:10: L[01]((#)(0,1), (0,1)(#)) = id Closed-Interval-TSpace(0, 1). -/
theorem th10 :
    L01 (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) =
      RELAT_1.id (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier := by
  refine (FUNCT_1.th17 (mkGraph_isFunction _ _)).mpr ⟨mkGraph_dom _ _, fun s hs => ?_⟩
  have hs' : s ∈ XXREAL_1.closedInt (∅ : TarskiSet.{u}) FUNCT_3.one := hs
  rw [mkGraph_apply _ _ hs']
  have hsC := realC (lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 hs)
  change ((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ ∅ +ᶜ s *ᶜ FUNCT_3.one = s
  rw [mul_zero_c (XCMPLX_0.sub_isComplex (realC RFUNCT_3.one_isReal) hsC), mul_one_c hsC, zero_add_c hsC]

/-- Mizar TREAL_1:def 4: P[01](a, b, t1, t2) on [.a, b.], sending s ↦ ((b - s)*t1 + (s - a)*t2) / (b - a). -/
noncomputable def P01 (a b t1 t2 : TarskiSet.{u}) : TarskiSet.{u} :=
  mkGraph (XXREAL_1.closedInt a b)
    (fun s => ((b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2) /ᶜ (b -ᶜ a))

/-- Value of P[01](a, b, t1, t2) at s ∈ [.a, b.]. -/
theorem P01_apply {a b t1 t2 s : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b)
    (hs : s ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier) :
    FUNCT_1.apply (P01 a b t1 t2) s = ((b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2) /ᶜ (b -ᶜ a) :=
  mkGraph_apply _ _ hs

/-- Coherence of Def4: P[01](a, b, t1, t2) is a Function of Closed-Interval-TSpace(a,b), Closed-Interval-TSpace(0,1). -/
theorem P01_isFunctionOf {a b t1 t2 : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier) :
    FUNCT_2.isFunctionOf (P01 a b t1 t2)
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1).carrier
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier := by
  have ht1R := lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht1
  have ht2R := lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht2
  rcases (mem_closedInt_iff ht1R).mp ht1 with ⟨h0t1, ht1_1⟩
  rcases (mem_closedInt_iff ht2R).mp ht2 with ⟨h0t2, ht2_1⟩
  have hbaR : XREAL_0.isReal (b -ᶜ a) := XREAL_0.sub_isReal hb ha
  have hba_pos : (∅ : TarskiSet.{u}) <ᵉ b -ᶜ a := sub_pos_of_lt ha hb hab
  have hba_ne : b -ᶜ a ≠ ∅ := fun h => hba_pos.2 h.symm
  refine mkGraph_isFunctionOf fun s hs => ?_
  have hsR := lm2 ha hb hab.1 hs
  rcases (mem_closedInt_iff hsR).mp hs with ⟨has, hsb⟩
  have hbsR : XREAL_0.isReal (b -ᶜ s) := XREAL_0.sub_isReal hb hsR
  have hsaR : XREAL_0.isReal (s -ᶜ a) := XREAL_0.sub_isReal hsR ha
  have h0_bs : (∅ : TarskiSet.{u}) ≤ᵉ b -ᶜ s := XREAL_1.th48 hsR hb hsb
  have h0_sa : (∅ : TarskiSet.{u}) ≤ᵉ s -ᶜ a := XREAL_1.th48 ha hsR has
  have hnumR : XREAL_0.isReal ((b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2) :=
    XREAL_0.add_isReal (XREAL_0.mul_isReal hbsR ht1R) (XREAL_0.mul_isReal hsaR ht2R)
  have hvalR : XREAL_0.isReal (((b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2) /ᶜ (b -ᶜ a)) :=
    XREAL_0.div_isReal hnumR hbaR
  have hsum_ba : (b -ᶜ s) +ᶜ (s -ᶜ a) = b -ᶜ a := by
    change (b -ᶜ s) +ᶜ (s +ᶜ XCMPLX_0.neg a) = b +ᶜ XCMPLX_0.neg a
    rw [XCMPLX_1.th1 (realC hbsR) (realC hsR) (XCMPLX_0.neg_isComplex (realC ha)),
        ← XCMPLX_1.th27 (realC hb) (realC hsR)]
  refine (mem_closedInt_iff hvalR).mpr ⟨?_, ?_⟩
  · have h1 : (∅ : TarskiSet.{u}) ≤ᵉ (b -ᶜ s) *ᶜ t1 := XREAL_1.th127 hbsR ht1R h0_bs h0t1
    have h2 : (∅ : TarskiSet.{u}) ≤ᵉ (s -ᶜ a) *ᶜ t2 := XREAL_1.th127 hsaR ht2R h0_sa h0t2
    have h3 : (∅ : TarskiSet.{u}) ≤ᵉ (b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2 := by
      have := XREAL_1.th7 RFUNCT_3.zero_isReal (XREAL_0.mul_isReal hbsR ht1R) RFUNCT_3.zero_isReal (XREAL_0.mul_isReal hsaR ht2R) h1 h2
      rw [add_zero_c (realC RFUNCT_3.zero_isReal)] at this; exact this
    exact XREAL_1.th136 hnumR hbaR h3 hba_pos.1
  · have h1 : (b -ᶜ s) *ᶜ t1 ≤ᵉ b -ᶜ s := by
      have := XREAL_1.th64 ht1R RFUNCT_3.one_isReal hbsR ht1_1 h0_bs
      rwa [XCMPLX_0.mul_comm (realC ht1R) (realC hbsR), one_mul_c (realC hbsR)] at this
    have h2 : (s -ᶜ a) *ᶜ t2 ≤ᵉ s -ᶜ a := by
      have := XREAL_1.th64 ht2R RFUNCT_3.one_isReal hsaR ht2_1 h0_sa
      rwa [XCMPLX_0.mul_comm (realC ht2R) (realC hsaR), one_mul_c (realC hsaR)] at this
    have h3 : (b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2 ≤ᵉ b -ᶜ a := by
      have := XREAL_1.th7 (XREAL_0.mul_isReal hbsR ht1R) hbsR (XREAL_0.mul_isReal hsaR ht2R) hsaR h1 h2
      rw [hsum_ba] at this; exact this
    have h4 := XREAL_1.th72 hbaR hnumR hbaR hba_pos.1 h3
    rw [XCMPLX_1.th60 (realC hbaR) hba_ne] at h4
    exact h4

private theorem P01_affine_eq {a b t1 t2 s : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b)
    (ht1 : XREAL_0.isReal t1) (ht2 : XREAL_0.isReal t2) (hs : XREAL_0.isReal s) :
    ((b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2) /ᶜ (b -ᶜ a) =
      ((t2 -ᶜ t1) /ᶜ (b -ᶜ a)) *ᶜ s +ᶜ (b *ᶜ t1 -ᶜ a *ᶜ t2) /ᶜ (b -ᶜ a) := by
  have haC := realC ha; have hbC := realC hb; have hsC := realC hs
  have ht1C := realC ht1; have ht2C := realC ht2
  have hbaC := XCMPLX_0.sub_isComplex hbC haC
  have hba_ne : b -ᶜ a ≠ ∅ := fun h => (sub_pos_of_lt ha hb hab).2 h.symm
  have hnum : (b -ᶜ s) *ᶜ t1 +ᶜ (s -ᶜ a) *ᶜ t2 = (t2 -ᶜ t1) *ᶜ s +ᶜ (b *ᶜ t1 -ᶜ a *ᶜ t2) := by
    have h1 : (b -ᶜ s) *ᶜ t1 = b *ᶜ t1 -ᶜ s *ᶜ t1 := by
      rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex hbC hsC) ht1C,
          XCMPLX_1.th40 ht1C hbC hsC, XCMPLX_0.mul_comm ht1C hbC, XCMPLX_0.mul_comm ht1C hsC]
    have h2 : (s -ᶜ a) *ᶜ t2 = s *ᶜ t2 -ᶜ a *ᶜ t2 := by
      rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex hsC haC) ht2C,
          XCMPLX_1.th40 ht2C hsC haC, XCMPLX_0.mul_comm ht2C hsC, XCMPLX_0.mul_comm ht2C haC]
    have h3 : (t2 -ᶜ t1) *ᶜ s = s *ᶜ t2 -ᶜ s *ᶜ t1 := by
      rw [XCMPLX_0.mul_comm (XCMPLX_0.sub_isComplex ht2C ht1C) hsC,
          XCMPLX_1.th40 hsC ht2C ht1C]
    rw [h1, h2, h3]
    have hbt1C := XCMPLX_0.mul_isComplex hbC ht1C
    have hst1C := XCMPLX_0.mul_isComplex hsC ht1C
    have hst2C := XCMPLX_0.mul_isComplex hsC ht2C
    have hat2C := XCMPLX_0.mul_isComplex haC ht2C
    -- (bt1 - st1) + (st2 - at2) = (st2 - st1) + (bt1 - at2)
    have sub_comm : ∀ x y z w, XCMPLX_0.isComplex x → XCMPLX_0.isComplex y →
        XCMPLX_0.isComplex z → XCMPLX_0.isComplex w →
        (x -ᶜ y) +ᶜ (z -ᶜ w) = (z -ᶜ y) +ᶜ (x -ᶜ w) := by
      intro x y z w hx hy hz hw
      change (x +ᶜ XCMPLX_0.neg y) +ᶜ (z +ᶜ XCMPLX_0.neg w) =
             (z +ᶜ XCMPLX_0.neg y) +ᶜ (x +ᶜ XCMPLX_0.neg w)
      have hny := XCMPLX_0.neg_isComplex hy; have hnw := XCMPLX_0.neg_isComplex hw
      rw [XCMPLX_1.th1 (XCMPLX_0.add_isComplex hx hny) hz hnw,
          ← XCMPLX_1.th1 hx hny hz,
          XCMPLX_0.add_comm hny hz,
          XCMPLX_1.th1 hx hz hny,
          XCMPLX_0.add_comm hx hz,
          ← XCMPLX_1.th1 hz hx hny,
          XCMPLX_0.add_comm hx hny,
          XCMPLX_1.th1 hz hny hx,
          ← XCMPLX_1.th1 (XCMPLX_0.add_isComplex hz hny) hx hnw]
    exact sub_comm _ _ _ _ hbt1C hst1C hst2C hat2C
  rw [hnum, ← XCMPLX_1.th62 (XCMPLX_0.mul_isComplex (XCMPLX_0.sub_isComplex ht2C ht1C) hsC)
    (XCMPLX_0.sub_isComplex (XCMPLX_0.mul_isComplex hbC ht1C) (XCMPLX_0.mul_isComplex haC ht2C)) hbaC]
  have h74 : ((t2 -ᶜ t1) *ᶜ s) /ᶜ (b -ᶜ a) = ((t2 -ᶜ t1) /ᶜ (b -ᶜ a)) *ᶜ s := by
    have h := XCMPLX_1.th74 hsC (XCMPLX_0.sub_isComplex ht2C ht1C) hbaC
    rw [XCMPLX_0.mul_comm hsC (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex ht2C ht1C) hbaC),
        XCMPLX_0.mul_comm hsC (XCMPLX_0.sub_isComplex ht2C ht1C)] at h
    exact h.symm
  rw [h74]

/-- Mizar TREAL_1:11 (Th11): P[01](a,b,t1,t2).s = ((t2-t1)/(b-a))*s + (b*t1-a*t2)/(b-a). -/
theorem th11 {a b t1 t2 s : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier)
    (hs : s ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1).carrier) :
    FUNCT_1.apply (P01 a b t1 t2) s =
      ((t2 -ᶜ t1) /ᶜ (b -ᶜ a)) *ᶜ s +ᶜ (b *ᶜ t1 -ᶜ a *ᶜ t2) /ᶜ (b -ᶜ a) := by
  rw [P01_apply ha hb hab.1 hs]
  exact P01_affine_eq ha hb hab (lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht1)
    (lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht2) (lm2 ha hb hab.1 hs)

/-- Mizar TREAL_1:12 (Th12): P[01](a, b, t1, t2) is continuous. -/
theorem th12 {a b t1 t2 : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier) :
    PRE_TOPC.isContinuous
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1)
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (P01 a b t1 t2) := by
  have ht1R := lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht1
  have ht2R := lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht2
  exact affine_subspace_continuous
    (th2 ha hb hab.1).1
    (th2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).1
    (TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8)
    (XREAL_0.div_isReal (XREAL_0.sub_isReal ht2R ht1R) (XREAL_0.sub_isReal hb ha))
    (XREAL_0.div_isReal (XREAL_0.sub_isReal (XREAL_0.mul_isReal hb ht1R) (XREAL_0.mul_isReal ha ht2R))
      (XREAL_0.sub_isReal hb ha))
    (P01_isFunctionOf ha hb hab ht1 ht2)
    (fun s hs => th11 ha hb hab ht1 ht2 hs)

/-- Mizar TREAL_1:13: P[01](a,b,t1,t2).(#)(a,b) = t1 and P[01](a,b,t1,t2).(a,b)(#) = t2. -/
theorem th13 {a b t1 t2 : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b)
    (ht1 : t1 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier)
    (ht2 : t2 ∈ (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier) :
    FUNCT_1.apply (P01 a b t1 t2) (leftEnd a b) = t1 ∧
    FUNCT_1.apply (P01 a b t1 t2) (rightEnd a b) = t2 := by
  have haC := realC ha; have hbC := realC hb
  have ht1C := realC (lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht1)
  have ht2C := realC (lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 ht2)
  have hbaC := XCMPLX_0.sub_isComplex hbC haC
  have hba_ne : b -ᶜ a ≠ ∅ := fun h => (sub_pos_of_lt ha hb hab).2 h.symm
  constructor
  · rw [P01_apply ha hb hab.1 (leftEnd_mem ha hb hab.1)]
    change ((b -ᶜ a) *ᶜ t1 +ᶜ (a -ᶜ a) *ᶜ t2) /ᶜ (b -ᶜ a) = t1
    rw [XCMPLX_1.th14 haC, zero_mul_c ht2C, add_zero_c (XCMPLX_0.mul_isComplex hbaC ht1C),
        XCMPLX_0.mul_comm hbaC ht1C, ← XCMPLX_1.th89 ht1C hbaC hba_ne]
  · rw [P01_apply ha hb hab.1 (rightEnd_mem ha hb hab.1)]
    change ((b -ᶜ b) *ᶜ t1 +ᶜ (b -ᶜ a) *ᶜ t2) /ᶜ (b -ᶜ a) = t2
    rw [XCMPLX_1.th14 hbC, zero_mul_c ht1C, zero_add_c (XCMPLX_0.mul_isComplex hbaC ht2C),
        XCMPLX_0.mul_comm hbaC ht2C, ← XCMPLX_1.th89 ht2C hbaC hba_ne]

/-- Mizar TREAL_1:14: P[01](0, 1, (#)(0,1), (0,1)(#)) = id Closed-Interval-TSpace(0, 1). -/
theorem th14 :
    P01 (∅ : TarskiSet.{u}) FUNCT_3.one (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) =
      RELAT_1.id (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier := by
  refine (FUNCT_1.th17 (mkGraph_isFunction _ _)).mpr ⟨mkGraph_dom _ _, fun s hs => ?_⟩
  have hs' : s ∈ XXREAL_1.closedInt (∅ : TarskiSet.{u}) FUNCT_3.one := hs
  rw [mkGraph_apply _ _ hs']
  have hsC := realC (lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 hs)
  change (((FUNCT_3.one : TarskiSet.{u}) -ᶜ s) *ᶜ ∅ +ᶜ (s -ᶜ ∅) *ᶜ FUNCT_3.one) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) -ᶜ ∅) = s
  rw [mul_zero_c (XCMPLX_0.sub_isComplex (realC RFUNCT_3.one_isReal) hsC),
      sub_zero_c hsC, sub_zero_c (realC RFUNCT_3.one_isReal), mul_one_c hsC, zero_add_c hsC, div_one_c hsC]

/-- Helper: composition of two functions equals id when pointwise composition is identity. -/
private theorem comp_eq_id {X Y f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y X)
    (hXne : X ≠ (∅ : TarskiSet.{u})) (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hpt : ∀ x, x ∈ X → FUNCT_1.apply g (FUNCT_1.apply f x) = x) :
    RELAT_1.comp f g = RELAT_1.id X := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  have hdomf : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hYne
  have hdomg : RELAT_1.dom g = Y := FUNCT_2.functionOf_dom_eq hg hXne
  have hdomc : RELAT_1.dom (RELAT_1.comp f g) = X := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hffun.2, hdomf, hdomg]
    exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 hf hYne hx⟩⟩
  refine (FUNCT_1.th17 (FUNCT_1.comp_isFunction hffun hgfun)).mpr ⟨hdomc, fun x hx => ?_⟩
  rw [FUNCT_1.th12 hffun.2 hgfun.2 (hdomc.symm ▸ hx)]
  exact hpt x hx

/-- Helper: continuous mutual inverses are homeomorphisms and each other's FUNCT_1.inv. -/
private theorem mutual_inv_homeomorphism {X Y : PRE_TOPC.TopStruct.{u}} {f g : TarskiSet.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier X.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f)
    (hgc : PRE_TOPC.isContinuous Y X g)
    (hfg : RELAT_1.comp f g = RELAT_1.id X.carrier)
    (hgf : RELAT_1.comp g f = RELAT_1.id Y.carrier) :
    TOPS_2.isHomeomorphism X Y f ∧ FUNCT_1.inv f = g ∧
    TOPS_2.isHomeomorphism Y X g ∧ FUNCT_1.inv g = f := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  have hdomf : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hYne
  have hdomg : RELAT_1.dom g = Y.carrier := FUNCT_2.functionOf_dom_eq hg hXne
  have hfg_spec := (FUNCT_1.th17 (FUNCT_1.comp_isFunction hffun hgfun)).mp hfg
  have hgf_spec := (FUNCT_1.th17 (FUNCT_1.comp_isFunction hgfun hffun)).mp hgf
  have hinjf : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    rw [hdomf] at hx1 hx2
    have h1 : FUNCT_1.apply (RELAT_1.comp f g) x1 = x1 := hfg_spec.2 x1 hx1
    have h2 : FUNCT_1.apply (RELAT_1.comp f g) x2 = x2 := hfg_spec.2 x2 hx2
    rw [FUNCT_1.th12 hffun.2 hgfun.2 (hfg_spec.1.symm ▸ hx1)] at h1
    rw [FUNCT_1.th12 hffun.2 hgfun.2 (hfg_spec.1.symm ▸ hx2)] at h2
    rw [← h1, ← h2, heq]
  have hrngf : RELAT_1.rng f = Y.carrier := by
    apply TARSKI.extensionality; intro y
    constructor
    · intro hy
      rcases (FUNCT_1.def3 hffun.2).mp hy with ⟨x, hxdom, rfl⟩
      rw [hdomf] at hxdom
      exact FUNCT_2.th5 hf hYne hxdom
    · intro hy
      have h1 : FUNCT_1.apply (RELAT_1.comp g f) y = y := hgf_spec.2 y hy
      rw [FUNCT_1.th12 hgfun.2 hffun.2 (hgf_spec.1.symm ▸ hy)] at h1
      have hgy : FUNCT_1.apply g y ∈ RELAT_1.dom f := by rw [hdomf]; exact FUNCT_2.th5 hg hXne hy
      rw [← h1]
      exact (FUNCT_1.def3 hffun.2).mpr ⟨FUNCT_1.apply g y, hgy, rfl⟩
  have hinvf : FUNCT_1.inv f = g := by
    have h33 := FUNCT_1.th33 hinjf
    refine FUNCT_1.th2 (FUNCT_1.inv_isFunction hffun hinjf) hgfun (by rw [← h33.1, hrngf, hdomg]) ?_
    intro y hy
    rw [← h33.1, hrngf] at hy
    have hgy : FUNCT_1.apply g y ∈ X.carrier := FUNCT_2.th5 hg hXne hy
    have hfg_y : FUNCT_1.apply f (FUNCT_1.apply g y) = y := by
      have := FUNCT_1.th12 hgfun.2 hffun.2 (hgf_spec.1.symm ▸ hy)
      rw [hgf_spec.2 y hy] at this; exact this.symm
    have hinv_eq := FUNCT_1.th34 hffun hinjf (hdomf.symm ▸ hgy)
    rw [hfg_y] at hinv_eq; exact hinv_eq.1
  have hhomf : TOPS_2.isHomeomorphism X Y f :=
    ⟨hf, hdomf, hrngf, hinjf, hfc, hinvf.symm ▸ hgc⟩
  have hhomg : TOPS_2.isHomeomorphism Y X g := hinvf ▸ TOPS_2.th56 hhomf
  have hinvg : FUNCT_1.inv g = f := by rw [← hinvf]; exact FUNCT_1.th43 hffun hinjf
  exact ⟨hhomf, hinvf, hhomg, hinvg⟩

/-- Mizar TREAL_1:15 (Th15): L[01]((#)(a,b), (a,b)(#)) and P[01](a,b, (#)(0,1), (0,1)(#)) are mutual inverses. -/
theorem th15 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b) :
    RELAT_1.id (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1).carrier =
      RELAT_1.comp (P01 a b (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one))
        (L01 (leftEnd a b) (rightEnd a b)) ∧
    RELAT_1.id (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier =
      RELAT_1.comp (L01 (leftEnd a b) (rightEnd a b))
        (P01 a b (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one)) := by
  have hLfn := L01_isFunctionOf ha hb hab.1 (leftEnd_mem ha hb hab.1) (rightEnd_mem ha hb hab.1)
  have hPfn := P01_isFunctionOf ha hb hab (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
    (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hI0ne := TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8
  have hIabne := TOPMETR.closedInt_ne_empty ha hab.1
  have haC := realC ha; have hbC := realC hb
  have hbaC := XCMPLX_0.sub_isComplex hbC haC
  have hba_ne : b -ᶜ a ≠ ∅ := fun h => (sub_pos_of_lt ha hb hab).2 h.symm
  constructor
  · symm
    refine comp_eq_id hPfn hLfn hIabne hI0ne fun s hs => ?_
    have hsR := lm2 ha hb hab.1 hs
    have hsC := realC hsR
    have hPs_mem := FUNCT_2.th5 hPfn hI0ne hs
    rw [th7 ha hb hab.1 (leftEnd_mem ha hb hab.1) (rightEnd_mem ha hb hab.1) hPs_mem]
    rw [P01_apply ha hb hab.1 hs]
    change (b -ᶜ a) *ᶜ (((b -ᶜ s) *ᶜ ∅ +ᶜ (s -ᶜ a) *ᶜ FUNCT_3.one) /ᶜ (b -ᶜ a)) +ᶜ a = s
    rw [mul_zero_c (XCMPLX_0.sub_isComplex hbC hsC), mul_one_c (XCMPLX_0.sub_isComplex hsC haC),
        zero_add_c (XCMPLX_0.sub_isComplex hsC haC),
        XCMPLX_0.mul_comm hbaC (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex hsC haC) hbaC),
        XCMPLX_1.th87 (XCMPLX_0.sub_isComplex hsC haC) hbaC hba_ne,
        ← XCMPLX_1.th27 hsC haC]
  · symm
    refine comp_eq_id hLfn hPfn hI0ne hIabne fun s hs => ?_
    have hsR := lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 hs
    have hsC := realC hsR
    have hLs_mem := FUNCT_2.th5 hLfn hIabne hs
    rw [P01_apply ha hb hab.1 hLs_mem]
    rw [th7 ha hb hab.1 (leftEnd_mem ha hb hab.1) (rightEnd_mem ha hb hab.1) hs]
    change ((b -ᶜ ((b -ᶜ a) *ᶜ s +ᶜ a)) *ᶜ ∅ +ᶜ (((b -ᶜ a) *ᶜ s +ᶜ a) -ᶜ a) *ᶜ FUNCT_3.one) /ᶜ (b -ᶜ a) = s
    rw [mul_zero_c (XCMPLX_0.sub_isComplex hbC (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex hbaC hsC) haC)),
        ← XCMPLX_1.th26 (XCMPLX_0.mul_isComplex hbaC hsC) haC,
        mul_one_c (XCMPLX_0.mul_isComplex hbaC hsC),
        zero_add_c (XCMPLX_0.mul_isComplex hbaC hsC),
        XCMPLX_0.mul_comm hbaC hsC,
        ← XCMPLX_1.th89 hsC hbaC hba_ne]

/-- Mizar TREAL_1:16 (Th16): L[01]((a,b)(#), (#)(a,b)) and P[01](a,b, (0,1)(#), (#)(0,1)) are mutual inverses. -/
theorem th16 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b) :
    RELAT_1.id (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1).carrier =
      RELAT_1.comp (P01 a b (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one))
        (L01 (rightEnd a b) (leftEnd a b)) ∧
    RELAT_1.id (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8).carrier =
      RELAT_1.comp (L01 (rightEnd a b) (leftEnd a b))
        (P01 a b (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one)) := by
  have hLfn := L01_isFunctionOf ha hb hab.1 (rightEnd_mem ha hb hab.1) (leftEnd_mem ha hb hab.1)
  have hPfn := P01_isFunctionOf ha hb hab (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
    (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
  have hI0ne := TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8
  have hIabne := TOPMETR.closedInt_ne_empty ha hab.1
  have haC := realC ha; have hbC := realC hb
  have hbaC := XCMPLX_0.sub_isComplex hbC haC
  have habC := XCMPLX_0.sub_isComplex haC hbC
  have hba_ne : b -ᶜ a ≠ ∅ := fun h => (sub_pos_of_lt ha hb hab).2 h.symm
  constructor
  · symm
    refine comp_eq_id hPfn hLfn hIabne hI0ne fun s hs => ?_
    have hsR := lm2 ha hb hab.1 hs
    have hsC := realC hsR
    have hPs_mem := FUNCT_2.th5 hPfn hI0ne hs
    rw [th7 ha hb hab.1 (rightEnd_mem ha hb hab.1) (leftEnd_mem ha hb hab.1) hPs_mem]
    rw [P01_apply ha hb hab.1 hs]
    change (a -ᶜ b) *ᶜ (((b -ᶜ s) *ᶜ FUNCT_3.one +ᶜ (s -ᶜ a) *ᶜ ∅) /ᶜ (b -ᶜ a)) +ᶜ b = s
    rw [mul_one_c (XCMPLX_0.sub_isComplex hbC hsC), mul_zero_c (XCMPLX_0.sub_isComplex hsC haC),
        add_zero_c (XCMPLX_0.sub_isComplex hbC hsC)]
    have hab_neg : a -ᶜ b = XCMPLX_0.neg (b -ᶜ a) := (XCMPLX_1.th142 hbC haC).symm
    rw [hab_neg,
        XCMPLX_1.th174 hbaC (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex hbC hsC) hbaC),
        XCMPLX_0.mul_comm hbaC (XCMPLX_0.div_isComplex (XCMPLX_0.sub_isComplex hbC hsC) hbaC),
        XCMPLX_1.th87 (XCMPLX_0.sub_isComplex hbC hsC) hbaC hba_ne,
        XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.sub_isComplex hbC hsC)) hbC]
    exact XCMPLX_1.th18 hbC hsC
  · symm
    refine comp_eq_id hLfn hPfn hI0ne hIabne fun s hs => ?_
    have hsR := lm2 RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 hs
    have hsC := realC hsR
    have hLs_mem := FUNCT_2.th5 hLfn hIabne hs
    rw [P01_apply ha hb hab.1 hLs_mem]
    rw [th7 ha hb hab.1 (rightEnd_mem ha hb hab.1) (leftEnd_mem ha hb hab.1) hs]
    change ((b -ᶜ ((a -ᶜ b) *ᶜ s +ᶜ b)) *ᶜ FUNCT_3.one +ᶜ (((a -ᶜ b) *ᶜ s +ᶜ b) -ᶜ a) *ᶜ ∅) /ᶜ (b -ᶜ a) = s
    rw [mul_zero_c (XCMPLX_0.sub_isComplex (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex habC hsC) hbC) haC),
        add_zero_c (XCMPLX_0.mul_isComplex (XCMPLX_0.sub_isComplex hbC (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex habC hsC) hbC)) (realC RFUNCT_3.one_isReal)),
        mul_one_c (XCMPLX_0.sub_isComplex hbC (XCMPLX_0.add_isComplex (XCMPLX_0.mul_isComplex habC hsC) hbC))]
    have hnum : b -ᶜ ((a -ᶜ b) *ᶜ s +ᶜ b) = (b -ᶜ a) *ᶜ s := by
      have hab_neg : a -ᶜ b = XCMPLX_0.neg (b -ᶜ a) := (XCMPLX_1.th142 hbC haC).symm
      rw [hab_neg, XCMPLX_1.th174 hbaC hsC,
          XCMPLX_0.add_comm (XCMPLX_0.neg_isComplex (XCMPLX_0.mul_isComplex hbaC hsC)) hbC]
      exact XCMPLX_1.th18 hbC (XCMPLX_0.mul_isComplex hbaC hsC)
    rw [hnum, XCMPLX_0.mul_comm hbaC hsC, ← XCMPLX_1.th89 hsC hbaC hba_ne]

/-- Mizar TREAL_1:17 (Th17): L[01]((#)(a,b), (a,b)(#)) and P[01](a,b, (#)(0,1), (0,1)(#)) are inverse homeomorphisms. -/
theorem th17 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b) :
    TOPS_2.isHomeomorphism
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1)
      (L01 (leftEnd a b) (rightEnd a b)) ∧
    FUNCT_1.inv (L01 (leftEnd a b) (rightEnd a b)) =
      P01 a b (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) ∧
    TOPS_2.isHomeomorphism
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1)
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (P01 a b (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one)) ∧
    FUNCT_1.inv (P01 a b (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one)) =
      L01 (leftEnd a b) (rightEnd a b) := by
  have h15 := th15 ha hb hab
  exact mutual_inv_homeomorphism
    (TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8)
    (TOPMETR.closedInt_ne_empty ha hab.1)
    (L01_isFunctionOf ha hb hab.1 (leftEnd_mem ha hb hab.1) (rightEnd_mem ha hb hab.1))
    (P01_isFunctionOf ha hb hab (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8) (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8))
    (th8 ha hb hab.1 (leftEnd_mem ha hb hab.1) (rightEnd_mem ha hb hab.1))
    (th12 ha hb hab (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8) (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8))
    h15.2.symm h15.1.symm

/-- Mizar TREAL_1:18: L[01]((a,b)(#), (#)(a,b)) and P[01](a,b, (0,1)(#), (#)(0,1)) are inverse homeomorphisms. -/
theorem th18 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a <ᵉ b) :
    TOPS_2.isHomeomorphism
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1)
      (L01 (rightEnd a b) (leftEnd a b)) ∧
    FUNCT_1.inv (L01 (rightEnd a b) (leftEnd a b)) =
      P01 a b (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) ∧
    TOPS_2.isHomeomorphism
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab.1)
      (TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
      (P01 a b (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one)) ∧
    FUNCT_1.inv (P01 a b (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one)) =
      L01 (rightEnd a b) (leftEnd a b) := by
  have h16 := th16 ha hb hab
  exact mutual_inv_homeomorphism
    (TOPMETR.closedInt_ne_empty RFUNCT_3.zero_isReal XREAL_0.lm8)
    (TOPMETR.closedInt_ne_empty ha hab.1)
    (L01_isFunctionOf ha hb hab.1 (rightEnd_mem ha hb hab.1) (leftEnd_mem ha hb hab.1))
    (P01_isFunctionOf ha hb hab (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8) (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8))
    (th8 ha hb hab.1 (rightEnd_mem ha hb hab.1) (leftEnd_mem ha hb hab.1))
    (th12 ha hb hab (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8) (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8))
    h16.2.symm h16.1.symm


/-! ## Section 3: Connectedness of Intervals and the Brouwer Fixed Point Theorem (Th19–Th24) -/

private theorem two_isReal : XREAL_0.isReal ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.add_isReal RFUNCT_3.one_isReal RFUNCT_3.one_isReal

private theorem zero_lt_one : (∅ : TarskiSet.{u}) <ᵉ (FUNCT_3.one : TarskiSet.{u}) :=
  ⟨XREAL_0.lm8, fun h => by
    have hmem : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := by
      rw [ORDINAL3.th15]; exact (TARSKI.def1 _ _).mpr rfl
    rw [← h] at hmem; exact not_mem_empty ∅ hmem⟩

private theorem zero_lt_two : (∅ : TarskiSet.{u}) <ᵉ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_0.lm14 RFUNCT_3.one_isReal RFUNCT_3.one_isReal XREAL_0.lm8 zero_lt_one

private theorem half_pos {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    (∅ : TarskiSet.{u}) <ᵉ r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) :=
  XREAL_1.th139 hr two_isReal hpos zero_lt_two

private theorem half_add_half {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) :
    r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) +ᶜ
      r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) = r := by
  let two := (FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one
  have htwo_ne : two ≠ ∅ := fun h => zero_lt_two.2 h.symm
  have hhalfC := realC (XREAL_0.div_isReal hr two_isReal)
  have h1 := XCMPLX_1.th87 (realC hr) (realC two_isReal) htwo_ne
  have hdist := XCMPLX_1.th8 hhalfC (realC RFUNCT_3.one_isReal) (realC RFUNCT_3.one_isReal)
  rw [mul_one_c hhalfC] at hdist
  exact hdist.symm.trans h1

private theorem half_lt {r : TarskiSet.{u}} (hr : XREAL_0.isReal r) (hpos : (∅ : TarskiSet.{u}) <ᵉ r) :
    r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one) <ᵉ r := by
  have hhR := XREAL_0.div_isReal hr two_isReal
  have hhpos := half_pos hr hpos
  have h := XREAL_1.th29 hhR hhR hhpos
  rwa [half_add_half hr] at h

private theorem open_in_I01_has_ball {U x : TarskiSet.{u}}
    (hUsub : U ⊆ BORSUK_1.I01.{u}.carrier) (hUop : PRE_TOPC.isOpen BORSUK_1.I01 U)
    (hxU : x ∈ U) :
    ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ y, y ∈ BORSUK_1.I01.{u}.carrier → COMPLEX1.cabs (x -ᶜ y) <ᵉ r → y ∈ U := by
  have hI01_eq : BORSUK_1.I01.{u} =
      TOPMETR.ClosedIntervalTSpace (∅ : TarskiSet.{u}) FUNCT_3.one RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8 :=
    TOPMETR.th20.symm
  have hsubR1 : PRE_TOPC.isSubSpace BORSUK_1.I01.{u} TOPMETR.R1 := TOPMETR.I01_isSubSpace_R1
  rcases (hsubR1.2 U hUsub).mp hUop with ⟨Q, hQR, hQop, hUQ⟩
  have hxQ : x ∈ Q := ((XBOOLE_0.def4 Q BORSUK_1.I01.{u}.carrier x).mp (hUQ.symm ▸ hxU)).1
  have hxR : XREAL_0.isReal x := hsubR1.1 x (hUsub x hxU)
  rcases (TOPMETR.th15 hQR).mp hQop x hxQ with ⟨r, hr, hrpos, hball⟩
  refine ⟨r, hr, hrpos, fun y hyI habs => ?_⟩
  have hyR : XREAL_0.isReal y := hsubR1.1 y hyI
  have hdist : METRIC_1.dist METRIC_1.RealSpace.{u} x y <ᵉ r := by
    rw [TOPMETR.th11 hxR hyR rfl rfl]; exact habs
  have hyBall : y ∈ METRIC_1.Ball METRIC_1.RealSpace.{u} x r :=
    (METRIC_1.th11 (mem_elem REAL_ne hxR) (mem_elem REAL_ne hyR)).mpr ⟨REAL_ne, hdist⟩
  rw [hUQ]
  exact (XBOOLE_0.def4 Q BORSUK_1.I01.{u}.carrier y).mpr ⟨hball y hyBall, hyI⟩

private theorem open_in_I01_of_ball {U : TarskiSet.{u}}
    (hUsub : U ⊆ BORSUK_1.I01.{u}.carrier)
    (hball : ∀ x, x ∈ U → ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
      ∀ y, y ∈ BORSUK_1.I01.{u}.carrier → COMPLEX1.cabs (x -ᶜ y) <ᵉ r → y ∈ U) :
    PRE_TOPC.isOpen BORSUK_1.I01 U := by
  have hsubR1 : PRE_TOPC.isSubSpace BORSUK_1.I01.{u} TOPMETR.R1 := TOPMETR.I01_isSubSpace_R1
  let Q := AXIOMS.sep NUMBERS.REAL (fun z => ∃ x, x ∈ U ∧ ∃ r, XREAL_0.isReal r ∧ (∅ : TarskiSet.{u}) <ᵉ r ∧
    (∀ y, y ∈ BORSUK_1.I01.{u}.carrier → COMPLEX1.cabs (x -ᶜ y) <ᵉ r → y ∈ U) ∧
    COMPLEX1.cabs (x -ᶜ z) <ᵉ r)
  have hQR : Q ⊆ METRIC_1.RealSpace.{u}.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hQop : PRE_TOPC.isOpen TOPMETR.R1 Q := by
    refine (TOPMETR.th15 hQR).mpr fun z hz => ?_
    rcases (AXIOMS.sep_iff _ _ z).mp hz with ⟨hzR, x, hxU, r, hr, _hrpos, hUball, hxz⟩
    have hxR : XREAL_0.isReal x := hsubR1.1 x (hUsub x hxU)
    have hxzR : XREAL_0.isReal (COMPLEX1.cabs (x -ᶜ z)) := COMPLEX1.cabs_isReal _
    let d := r -ᶜ COMPLEX1.cabs (x -ᶜ z)
    have hdR : XREAL_0.isReal d := XREAL_0.sub_isReal hr hxzR
    have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := sub_pos_of_lt hxzR hr hxz
    refine ⟨d, hdR, hdpos, fun w hw => ?_⟩
    rcases ball_in_RealSpace hzR hw with ⟨hwR, hzw⟩
    refine (AXIOMS.sep_iff _ _ w).mpr ⟨hwR, x, hxU, r, hr, _hrpos, hUball, ?_⟩
    have htri : COMPLEX1.cabs (x -ᶜ w) ≤ᵉ COMPLEX1.cabs (x -ᶜ z) +ᶜ COMPLEX1.cabs (z -ᶜ w) := by
      have heq : x -ᶜ w = (x -ᶜ z) +ᶜ (z -ᶜ w) := by
        change x +ᶜ XCMPLX_0.neg w = (x -ᶜ z) +ᶜ (z +ᶜ XCMPLX_0.neg w)
        rw [XCMPLX_1.th1 (XCMPLX_0.sub_isComplex (realC hxR) (realC hzR)) (realC hzR) (XCMPLX_0.neg_isComplex (realC hwR)),
            ← XCMPLX_1.th27 (realC hxR) (realC hzR)]
      rw [heq]
      exact COMPLEX1.th56 (XCMPLX_0.sub_isComplex (realC hxR) (realC hzR))
        (XCMPLX_0.sub_isComplex (realC hzR) (realC hwR))
    have hsum : COMPLEX1.cabs (x -ᶜ z) +ᶜ COMPLEX1.cabs (z -ᶜ w) <ᵉ r := by
      have h1 := add_lt_add_right (COMPLEX1.cabs_isReal (z -ᶜ w)) hdR hxzR hzw
      rw [XCMPLX_0.add_comm (realC (COMPLEX1.cabs_isReal (z -ᶜ w))) (realC hxzR),
          ← XCMPLX_1.th27 (realC hr) (realC hxzR)] at h1
      exact h1
    exact ⟨XXREAL_0.th2 (realE (COMPLEX1.cabs_isReal (x -ᶜ w)))
      (realE (XREAL_0.add_isReal hxzR (COMPLEX1.cabs_isReal (z -ᶜ w)))) (realE hr) htri hsum.1,
      fun heq => hsum.2 (XXREAL_0.th1 (realE (XREAL_0.add_isReal hxzR (COMPLEX1.cabs_isReal (z -ᶜ w))))
        (realE hr) hsum.1 (heq ▸ htri))⟩
  refine (hsubR1.2 U hUsub).mpr ⟨Q, hQR, hQop, ?_⟩
  apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def4]
  constructor
  · intro hxU
    have hxI := hUsub x hxU
    have hxR := hsubR1.1 x hxI
    rcases hball x hxU with ⟨r, hr, hrpos, hUball⟩
    refine ⟨(AXIOMS.sep_iff _ _ x).mpr ⟨hxR, x, hxU, r, hr, hrpos, hUball, ?_⟩, hxI⟩
    rw [XCMPLX_1.th14 (realC hxR), COMPLEX1.th44]
    exact hrpos
  · rintro ⟨hxQ, hxI⟩
    rcases (AXIOMS.sep_iff _ _ x).mp hxQ with ⟨_, y, _hyU, r, _hr, _hrpos, hUball, hyx⟩
    exact hUball x hxI hyx

private theorem abs_sub_of_ge {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (h : y ≤ᵉ x) : COMPLEX1.cabs (x -ᶜ y) = x -ᶜ y :=
  COMPLEX1.th43 (XREAL_0.sub_isReal hx hy) (XREAL_1.th48 hy hx h)

private theorem abs_sub_of_le {x y : TarskiSet.{u}} (hx : XREAL_0.isReal x) (hy : XREAL_0.isReal y)
    (h : x ≤ᵉ y) : COMPLEX1.cabs (x -ᶜ y) = y -ᶜ x := by
  have heq : x -ᶜ y = XCMPLX_0.neg (y -ᶜ x) := (XCMPLX_1.th142 (realC hy) (realC hx)).symm
  rw [heq, COMPLEX1.th52 (XCMPLX_0.sub_isComplex (realC hy) (realC hx))]
  exact abs_sub_of_ge hy hx h

/-- Mizar TREAL_1:19 (Th19): I[01] is connected. -/
theorem th19 : CONNSP_1.isConnectedSpace BORSUK_1.I01.{u} := by
  refine (CONNSP_1.th10 BORSUK_1.I01_isTopSpace).mpr ?_
  intro A B hA hB hpart hAne hBne hAcl hBcl hdisj
  have hsubR1 : PRE_TOPC.isSubSpace BORSUK_1.I01.{u} TOPMETR.R1 := TOPMETR.I01_isSubSpace_R1
  -- WLOG 0 ∈ A (prove a helper for any partition with 0 ∈ A)
  have hmain : ∀ U V, U ⊆ BORSUK_1.I01.{u}.carrier → V ⊆ BORSUK_1.I01.{u}.carrier →
      BORSUK_1.I01.{u}.carrier = U ∪ V → V ≠ ∅ →
      PRE_TOPC.isClosed BORSUK_1.I01 U → PRE_TOPC.isClosed BORSUK_1.I01 V →
      XBOOLE_0.misses U V → (∅ : TarskiSet.{u}) ∈ U → False := by
    intro U V hU hV hUV hVne hUcl hVcl hUVdisj h0U
    have hUeq : U = PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted V := by
      apply TARSKI.extensionality; intro x; unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [XBOOLE_0.sdiffSet_iff]
      constructor
      · intro hxU
        refine ⟨hU x hxU, fun hxV => not_mem_empty x (hUVdisj ▸ (XBOOLE_0.def4 U V x).mpr ⟨hxU, hxV⟩)⟩
      · rintro ⟨hxI, hxnotV⟩
        rw [hUV] at hxI
        rcases (XBOOLE_0.def3 U V x).mp hxI with hxU | hxV
        · exact hxU
        · exact absurd hxV hxnotV
    have hVeq : V = PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted U := by
      apply TARSKI.extensionality; intro x; unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [XBOOLE_0.sdiffSet_iff]
      constructor
      · intro hxV
        refine ⟨hV x hxV, fun hxU => not_mem_empty x (hUVdisj ▸ (XBOOLE_0.def4 U V x).mpr ⟨hxU, hxV⟩)⟩
      · rintro ⟨hxI, hxnotU⟩
        rw [hUV] at hxI
        rcases (XBOOLE_0.def3 U V x).mp hxI with hxU | hxV
        · exact absurd hxU hxnotU
        · exact hxV
    have hUop : PRE_TOPC.isOpen BORSUK_1.I01 U := by rw [hUeq]; exact hVcl
    have hVop : PRE_TOPC.isOpen BORSUK_1.I01 V := by rw [hVeq]; exact hUcl
    let S := AXIOMS.sep BORSUK_1.I01.{u}.carrier (fun x => XXREAL_1.closedInt (∅ : TarskiSet.{u}) x ⊆ U)
    have hSsubI : S ⊆ BORSUK_1.I01.{u}.carrier := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
    have hSreal : MEMBERED.isRealMembered S := fun x hx => hsubR1.1 x (hSsubI x hx)
    have h0S : (∅ : TarskiSet.{u}) ∈ S := by
      refine (AXIOMS.sep_iff _ _ ∅).mpr ⟨BORSUK_1.zero01_mem_I01, fun y hy => ?_⟩
      have hyR := lm1 RFUNCT_3.zero_isReal RFUNCT_3.zero_isReal hy
      rcases (mem_closedInt_iff hyR).mp hy with ⟨h0y, hy0⟩
      have hy_eq : y = ∅ := XXREAL_0.th1 (realE hyR) (realE RFUNCT_3.zero_isReal) hy0 h0y
      rw [hy_eq]; exact h0U
    have hSne : S ≠ ∅ := fun h => not_mem_empty ∅ (h ▸ h0S)
    have hSba : XXREAL_2.isBoundedAbove S :=
      ⟨FUNCT_3.one, RFUNCT_3.one_isReal, ⟨realE RFUNCT_3.one_isReal, fun x hx =>
        ((mem_closedInt_iff (hSreal x hx)).mp (hSsubI x hx)).2⟩⟩
    let c := XXREAL_2.sup S
    have hcR : XREAL_0.isReal c := XXREAL_2.sup_isReal hSreal hSne hSba
    have h0c : (∅ : TarskiSet.{u}) ≤ᵉ c := XXREAL_2.th4 (fun x hx => realE (hSreal x hx)) h0S
    have hc1 : c ≤ᵉ FUNCT_3.one := by
      have hub : XXREAL_2.isUpperBound S FUNCT_3.one :=
        ⟨realE RFUNCT_3.one_isReal, fun x hx => ((mem_closedInt_iff (hSreal x hx)).mp (hSsubI x hx)).2⟩
      exact (XXREAL_2.def3_spec (fun x hx => realE (hSreal x hx))).2 FUNCT_3.one hub
    have hcI : c ∈ BORSUK_1.I01.{u}.carrier := (mem_closedInt_iff hcR).mpr ⟨h0c, hc1⟩
    have hcUV : c ∈ U ∨ c ∈ V := (XBOOLE_0.def3 U V c).mp (hUV ▸ hcI)
    rcases hcUV with hcU | hcV
    · -- Case c ∈ U: show [0, c] ⊆ U, then if c = 1 then V = ∅ else extend past c
      have h0cU : XXREAL_1.closedInt (∅ : TarskiSet.{u}) c ⊆ U := by
        intro x hx
        have hxR := lm1 RFUNCT_3.zero_isReal hcR hx
        rcases (mem_closedInt_iff hxR).mp hx with ⟨h0x, hxc⟩
        by_cases hxeq : x = c
        · rw [hxeq]; exact hcU
        · have hxltc : x <ᵉ c := ⟨hxc, hxeq⟩
          have hdR := XREAL_0.sub_isReal hcR hxR
          have hdpos := sub_pos_of_lt hxR hcR hxltc
          rcases SEQ_4.sup_approx hSreal hSne hSba (c -ᶜ x) hdR hdpos with ⟨s, hsS, hlt⟩
          have hsR := hSreal s hsS
          have hsimp : c -ᶜ (c -ᶜ x) = x := XCMPLX_1.th18 (realC hcR) (realC hxR)
          rw [hsimp] at hlt
          have h0sU : XXREAL_1.closedInt (∅ : TarskiSet.{u}) s ⊆ U := ((AXIOMS.sep_iff _ _ s).mp hsS).2
          exact h0sU x ((mem_closedInt_iff hxR).mpr ⟨h0x, hlt.1⟩)
      by_cases hc_eq1 : c = FUNCT_3.one
      · rw [hc_eq1] at h0cU
        -- [.0, 1.] ⊆ U, so V = ∅
        apply hVne
        apply XBOOLE_0.empty_eq
        rintro ⟨v, hvV⟩
        exact not_mem_empty v (hUVdisj ▸ (XBOOLE_0.def4 U V v).mpr ⟨h0cU v (hV v hvV), hvV⟩)
      · have hclt1 : c <ᵉ FUNCT_3.one := ⟨hc1, hc_eq1⟩
        rcases open_in_I01_has_ball hU hUop hcU with ⟨r, hr, hrpos, hUball⟩
        let d1 := r /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
        let d2 := (FUNCT_3.one : TarskiSet.{u}) -ᶜ c
        have hd1R : XREAL_0.isReal d1 := XREAL_0.div_isReal hr two_isReal
        have hd1pos : (∅ : TarskiSet.{u}) <ᵉ d1 := half_pos hr hrpos
        have hd1lt : d1 <ᵉ r := half_lt hr hrpos
        have hd2R : XREAL_0.isReal d2 := XREAL_0.sub_isReal RFUNCT_3.one_isReal hcR
        have hd2pos : (∅ : TarskiSet.{u}) <ᵉ d2 := sub_pos_of_lt hcR RFUNCT_3.one_isReal hclt1
        let d := @ite _ (d1 ≤ᵉ d2) (Classical.propDecidable _) d1 d2
        have hdR : XREAL_0.isReal d := by
          show XREAL_0.isReal (@ite _ (d1 ≤ᵉ d2) (Classical.propDecidable _) d1 d2)
          split <;> assumption
        have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := by
          show (∅ : TarskiSet.{u}) <ᵉ (@ite _ (d1 ≤ᵉ d2) (Classical.propDecidable _) d1 d2)
          split <;> assumption
        have hd_le_d1 : d ≤ᵉ d1 := by
          show (@ite _ (d1 ≤ᵉ d2) (Classical.propDecidable _) d1 d2) ≤ᵉ d1
          split
          · exact XXREAL_0.le_refl (realE hd1R)
          · rename_i h
            rcases XXREAL_0.le_connected (realE hd1R) (realE hd2R) with h' | h'
            · exact absurd h' h
            · exact h'
        have hd_le_d2 : d ≤ᵉ d2 := by
          show (@ite _ (d1 ≤ᵉ d2) (Classical.propDecidable _) d1 d2) ≤ᵉ d2
          split
          · assumption
          · exact XXREAL_0.le_refl (realE hd2R)
        let e := c +ᶜ d
        have heR : XREAL_0.isReal e := XREAL_0.add_isReal hcR hdR
        have hcle : c <ᵉ e := XREAL_1.th29 hdR hcR hdpos
        have h0e : (∅ : TarskiSet.{u}) ≤ᵉ e := XXREAL_0.th2 (realE RFUNCT_3.zero_isReal) (realE hcR) (realE heR) h0c hcle.1
        have he1 : e ≤ᵉ FUNCT_3.one := by
          have h1 := (XREAL_1.th6 hdR hd2R hcR).mp hd_le_d2
          rw [XCMPLX_0.add_comm (realC hdR) (realC hcR),
              ← XCMPLX_1.th27 (realC RFUNCT_3.one_isReal) (realC hcR)] at h1
          exact h1
        have heI : e ∈ BORSUK_1.I01.{u}.carrier := (mem_closedInt_iff heR).mpr ⟨h0e, he1⟩
        have heS : e ∈ S := by
          refine (AXIOMS.sep_iff _ _ e).mpr ⟨heI, fun y hy => ?_⟩
          have hyR := lm1 RFUNCT_3.zero_isReal heR hy
          rcases (mem_closedInt_iff hyR).mp hy with ⟨h0y, hye⟩
          rcases XXREAL_0.le_connected (realE hyR) (realE hcR) with hyc | hcy
          · exact h0cU y ((mem_closedInt_iff hyR).mpr ⟨h0y, hyc⟩)
          · have hy1 : y ≤ᵉ FUNCT_3.one := XXREAL_0.th2 (realE hyR) (realE heR) (realE RFUNCT_3.one_isReal) hye he1
            have hyI : y ∈ BORSUK_1.I01.{u}.carrier := (mem_closedInt_iff hyR).mpr ⟨h0y, hy1⟩
            have habs : COMPLEX1.cabs (c -ᶜ y) <ᵉ r := by
              rw [abs_sub_of_le hcR hyR hcy]
              have hyc_le_d : y -ᶜ c ≤ᵉ d := by
                have h1 : y -ᶜ c ≤ᵉ (c +ᶜ d) -ᶜ c := (XREAL_1.th9 hyR heR hcR).mp hye
                rw [XCMPLX_0.add_comm (realC hcR) (realC hdR),
                    ← XCMPLX_1.th26 (realC hdR) (realC hcR)] at h1
                exact h1
              have hyc_le_d1 : y -ᶜ c ≤ᵉ d1 :=
                XXREAL_0.th2 (realE (XREAL_0.sub_isReal hyR hcR)) (realE hdR) (realE hd1R) hyc_le_d hd_le_d1
              exact ⟨XXREAL_0.th2 (realE (XREAL_0.sub_isReal hyR hcR)) (realE hd1R) (realE hr) hyc_le_d1 hd1lt.1,
                fun heq => hd1lt.2 (XXREAL_0.th1 (realE hd1R) (realE hr) hd1lt.1 (heq ▸ hyc_le_d1))⟩
            exact hUball y hyI habs
        have hec : e ≤ᵉ c := XXREAL_2.th4 (fun x hx => realE (hSreal x hx)) heS
        exact not_le_of_lt hcR heR hcle hec
    · -- Case c ∈ V: V is open, so some s ∈ S lies in B(c, r) ∩ I[01] ⊆ V, contradiction!
      rcases open_in_I01_has_ball hV hVop hcV with ⟨r, hr, hrpos, hVball⟩
      rcases SEQ_4.sup_approx hSreal hSne hSba r hr hrpos with ⟨s, hsS, hlt⟩
      have hsI := hSsubI s hsS
      have hsR := hSreal s hsS
      have hsc : s ≤ᵉ c := XXREAL_2.th4 (fun x hx => realE (hSreal x hx)) hsS
      have habs : COMPLEX1.cabs (c -ᶜ s) <ᵉ r := by
        rw [abs_sub_of_ge hcR hsR hsc]
        -- c - r < s → c - s < r
        have h1 := add_lt_add_right (XREAL_0.sub_isReal hcR hr) hsR hr hlt
        rw [← XCMPLX_1.th27 (realC hcR) (realC hr)] at h1
        have h2 := sub_lt_sub_right hcR (XREAL_0.add_isReal hsR hr) hsR h1
        have h3 : (s +ᶜ r) -ᶜ s = r := by
          rw [XCMPLX_0.add_comm (realC hsR) (realC hr)]
          exact (XCMPLX_1.th26 (realC hr) (realC hsR)).symm
        rw [h3] at h2
        exact h2
      have hsV : s ∈ V := hVball s hsI habs
      have hsU : s ∈ U := ((AXIOMS.sep_iff _ _ s).mp hsS).2 s
        ((mem_closedInt_iff hsR).mpr ⟨((mem_closedInt_iff hsR).mp hsI).1, XXREAL_0.le_refl (realE hsR)⟩)
      exact not_mem_empty s (hUVdisj ▸ (XBOOLE_0.def4 U V s).mpr ⟨hsU, hsV⟩)
  -- Split on whether 0 ∈ A or 0 ∈ B
  rcases (XBOOLE_0.def3 A B ∅).mp (hpart ▸ BORSUK_1.zero01_mem_I01) with h0A | h0B
  · exact hmain A B hA hB hpart hBne hAcl hBcl hdisj h0A
  · exact hmain B A hB hA (by rw [XBOOLE_0.union_comm]; exact hpart) hAne hBcl hAcl
      (by rw [XBOOLE_0.misses, XBOOLE_0.inter_comm]; exact hdisj) h0B

/-- Mizar TREAL_1:20: Closed-Interval-TSpace(a, b) is connected for a ≤ b. -/
theorem th20 {a b : TarskiSet.{u}} (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b) :
    CONNSP_1.isConnectedSpace (TOPMETR.ClosedIntervalTSpace a b ha hb hab) := by
  have hIabTop : PRE_TOPC.isTopSpace (TOPMETR.ClosedIntervalTSpace a b ha hb hab) :=
    PCOMPS_1.th33 _
  by_cases heq : a = b
  · refine (CONNSP_1.th10 hIabTop).mpr ?_
    intro A B hA hB _hpart hAne hBne _hAcl _hBcl hdisj
    have hsing : ∀ x, x ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier → x = a := by
      intro x hx
      have hxR := lm2 ha hb hab hx
      rcases (mem_closedInt_iff hxR).mp hx with ⟨hax, hxb⟩
      rw [← heq] at hxb
      exact XXREAL_0.th1 (realE hxR) (realE ha) hxb hax
    have hexA : ∃ x, x ∈ A := Classical.byContradiction fun h =>
      hAne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)
    have hexB : ∃ y, y ∈ B := Classical.byContradiction fun h =>
      hBne (XBOOLE_0.empty_eq fun ⟨y, hy⟩ => h ⟨y, hy⟩)
    rcases hexA with ⟨x, hxA⟩
    rcases hexB with ⟨y, hyB⟩
    have hx_eq : x = a := hsing x (hA x hxA)
    have hy_eq : y = a := hsing y (hB y hyB)
    rw [hx_eq] at hxA; rw [hy_eq] at hyB
    exact not_mem_empty a (hdisj ▸ (XBOOLE_0.def4 A B a).mpr ⟨hxA, hyB⟩)
  · have hlt : a <ᵉ b := ⟨hab, heq⟩
    have hI0 := TOPMETR.th20.{u}
    have hLfn := L01_isFunctionOf ha hb hab (leftEnd_mem ha hb hab) (rightEnd_mem ha hb hab)
    have hLcont := th8 ha hb hab (leftEnd_mem ha hb hab) (rightEnd_mem ha hb hab)
    have hLhom := (th17 ha hb hlt).1
    have hLrng : RELAT_1.rng (L01 (leftEnd a b) (rightEnd a b)) =
        (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier := hLhom.2.2.1
    have hLdom : RELAT_1.dom (L01 (leftEnd a b) (rightEnd a b)) = BORSUK_1.I01.{u}.carrier := by
      rw [← hI0]; exact hLhom.2.1
    have hLfun := FUNCT_2.functionOf_isFunction hLfn
    refine (CONNSP_1.th10 hIabTop).mpr ?_
    intro A B hA hB hpart hAne hBne hAcl hBcl hdisj
    let A' := RELAT_1.invimage (L01 (leftEnd a b) (rightEnd a b)) A
    let B' := RELAT_1.invimage (L01 (leftEnd a b) (rightEnd a b)) B
    have hA'sub : A' ⊆ BORSUK_1.I01.{u}.carrier := by
      intro x hx
      rw [← hLdom]; exact ((FUNCT_1.def7 hLfun.2).mp hx).1
    have hB'sub : B' ⊆ BORSUK_1.I01.{u}.carrier := by
      intro x hx
      rw [← hLdom]; exact ((FUNCT_1.def7 hLfun.2).mp hx).1
    have hpart' : BORSUK_1.I01.{u}.carrier = A' ∪ B' := by
      apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
      constructor
      · intro hxI
        have hxdom : x ∈ RELAT_1.dom (L01 (leftEnd a b) (rightEnd a b)) := hLdom.symm ▸ hxI
        have hfx : FUNCT_1.apply (L01 (leftEnd a b) (rightEnd a b)) x ∈
            (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier :=
          FUNCT_2.th5 hLfn (TOPMETR.closedInt_ne_empty ha hab) (hI0 ▸ hxI)
        rw [hpart] at hfx
        rcases (XBOOLE_0.def3 A B _).mp hfx with h | h
        · exact Or.inl ((FUNCT_1.def7 hLfun.2).mpr ⟨hxdom, h⟩)
        · exact Or.inr ((FUNCT_1.def7 hLfun.2).mpr ⟨hxdom, h⟩)
      · rintro (h | h)
        · exact hA'sub x h
        · exact hB'sub x h
    have hA'ne : A' ≠ ∅ := by
      intro h0
      apply hAne; apply XBOOLE_0.empty_eq; rintro ⟨y, hyA⟩
      have hyrng : y ∈ RELAT_1.rng (L01 (leftEnd a b) (rightEnd a b)) := hLrng.symm ▸ hA y hyA
      rcases (FUNCT_1.def3 hLfun.2).mp hyrng with ⟨x, hxdom, rfl⟩
      exact not_mem_empty x (h0 ▸ (FUNCT_1.def7 hLfun.2).mpr ⟨hxdom, hyA⟩)
    have hB'ne : B' ≠ ∅ := by
      intro h0
      apply hBne; apply XBOOLE_0.empty_eq; rintro ⟨y, hyB⟩
      have hyrng : y ∈ RELAT_1.rng (L01 (leftEnd a b) (rightEnd a b)) := hLrng.symm ▸ hB y hyB
      rcases (FUNCT_1.def3 hLfun.2).mp hyrng with ⟨x, hxdom, rfl⟩
      exact not_mem_empty x (h0 ▸ (FUNCT_1.def7 hLfun.2).mpr ⟨hxdom, hyB⟩)
    have hA'cl : PRE_TOPC.isClosed BORSUK_1.I01 A' := hI0 ▸ hLcont A hA hAcl
    have hB'cl : PRE_TOPC.isClosed BORSUK_1.I01 B' := hI0 ▸ hLcont B hB hBcl
    have hdisj' : XBOOLE_0.misses A' B' := by
      apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
      rcases (XBOOLE_0.def4 A' B' x).mp hx with ⟨hxA', hxB'⟩
      have h1 := ((FUNCT_1.def7 hLfun.2).mp hxA').2
      have h2 := ((FUNCT_1.def7 hLfun.2).mp hxB').2
      exact not_mem_empty _ (hdisj ▸ (XBOOLE_0.def4 A B _).mpr ⟨h1, h2⟩)
    exact ((CONNSP_1.th10 BORSUK_1.I01_isTopSpace).mp th19) A' B' hA'sub hB'sub hpart' hA'ne hB'ne hA'cl hB'cl hdisj'

/-- Helper: continuity of f : I01 → I01 at a point in ε-δ form. -/
private theorem cont_I01_eps_delta {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier)
    (hcont : PRE_TOPC.isContinuous BORSUK_1.I01 BORSUK_1.I01 f)
    {x eps : TarskiSet.{u}} (hxI : x ∈ BORSUK_1.I01.{u}.carrier)
    (heps : XREAL_0.isReal eps) (hepspos : (∅ : TarskiSet.{u}) <ᵉ eps) :
    ∃ delta, XREAL_0.isReal delta ∧ (∅ : TarskiSet.{u}) <ᵉ delta ∧
      ∀ y, y ∈ BORSUK_1.I01.{u}.carrier → COMPLEX1.cabs (x -ᶜ y) <ᵉ delta →
        COMPLEX1.cabs (FUNCT_1.apply f x -ᶜ FUNCT_1.apply f y) <ᵉ eps := by
  have hsubR1 : PRE_TOPC.isSubSpace BORSUK_1.I01.{u} TOPMETR.R1 := TOPMETR.I01_isSubSpace_R1
  have hfxI : FUNCT_1.apply f x ∈ BORSUK_1.I01.{u}.carrier := FUNCT_2.th5 hf BORSUK_1.I01_nonempty hxI
  have hfxR : XREAL_0.isReal (FUNCT_1.apply f x) := hsubR1.1 _ hfxI
  let B := METRIC_1.Ball METRIC_1.RealSpace.{u} (FUNCT_1.apply f x) eps
  have hBsubR : B ⊆ TOPMETR.R1.{u}.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hBopR : PRE_TOPC.isOpen TOPMETR.R1 B :=
    TOPMETR.th14 METRIC_1.RealSpace_isMetrSpace.{u}.2.2.2.2 hfxR heps
  let V := B ∩ BORSUK_1.I01.{u}.carrier
  have hVsub : V ⊆ BORSUK_1.I01.{u}.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
  have hVop : PRE_TOPC.isOpen BORSUK_1.I01 V := (hsubR1.2 V hVsub).mpr ⟨B, hBsubR, hBopR, rfl⟩
  have hUop : PRE_TOPC.isOpen BORSUK_1.I01 (RELAT_1.invimage f V) := by
    have hVcl : PRE_TOPC.isClosed BORSUK_1.I01 (PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted V) :=
      (TOPS_1.th4 hVsub).mp hVop
    have hinv_cl := hcont (PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted V)
      (fun z hz => ((XBOOLE_0.sdiffSet_iff _ _ z).mp hz).1) hVcl
    have hffun := FUNCT_2.functionOf_isFunction hf
    have hdomf := FUNCT_2.functionOf_dom_eq hf BORSUK_1.I01_nonempty
    have heq : RELAT_1.invimage f V =
        PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted (RELAT_1.invimage f (PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted V)) := by
      apply TARSKI.extensionality; intro y
      unfold PRE_TOPC.compl STRUCT_0.wholeSubset
      rw [XBOOLE_0.sdiffSet_iff, FUNCT_1.def7 hffun.2, FUNCT_1.def7 hffun.2, hdomf]
      constructor
      · rintro ⟨hyI, hfyV⟩
        refine ⟨hyI, fun h => ((XBOOLE_0.sdiffSet_iff _ _ _).mp h.2).2 hfyV⟩
      · rintro ⟨hyI, hnot⟩
        refine ⟨hyI, ?_⟩
        exact Classical.byContradiction fun hnotV =>
          hnot ⟨hyI, (XBOOLE_0.sdiffSet_iff _ _ _).mpr ⟨FUNCT_2.th5 hf BORSUK_1.I01_nonempty hyI, hnotV⟩⟩
    rw [heq]; exact hinv_cl
  have hUsub : RELAT_1.invimage f V ⊆ BORSUK_1.I01.{u}.carrier := by
    intro y hy
    have hffun := FUNCT_2.functionOf_isFunction hf
    rw [← FUNCT_2.functionOf_dom_eq hf BORSUK_1.I01_nonempty]
    exact ((FUNCT_1.def7 hffun.2).mp hy).1
  have hxU : x ∈ RELAT_1.invimage f V := by
    have hffun := FUNCT_2.functionOf_isFunction hf
    refine (FUNCT_1.def7 hffun.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hf BORSUK_1.I01_nonempty).symm ▸ hxI, ?_⟩
    refine (XBOOLE_0.def4 B BORSUK_1.I01.{u}.carrier _).mpr ⟨?_, hfxI⟩
    exact TBSP_1.th11 METRIC_1.RealSpace_isMetrSpace.{u}.2.1 hfxR hepspos
  rcases open_in_I01_has_ball hUsub hUop hxU with ⟨delta, hdelta, hdeltapos, hball⟩
  refine ⟨delta, hdelta, hdeltapos, fun y hyI hxy => ?_⟩
  have hyU := hball y hyI hxy
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hfyV := ((FUNCT_1.def7 hffun.2).mp hyU).2
  have hfyB := ((XBOOLE_0.def4 B BORSUK_1.I01.{u}.carrier _).mp hfyV).1
  exact (ball_in_RealSpace hfxR hfyB).2

/-- Mizar TREAL_1:21 (Th21): Brouwer Fixed Point Theorem for I[01]. -/
theorem th21 {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier)
    (hcont : PRE_TOPC.isContinuous BORSUK_1.I01 BORSUK_1.I01 f) :
    ∃ x, x ∈ BORSUK_1.I01.{u}.carrier ∧ FUNCT_1.apply f x = x := by
  apply Classical.byContradiction; intro hnofix
  have hne : ∀ x, x ∈ BORSUK_1.I01.{u}.carrier → FUNCT_1.apply f x ≠ x :=
    fun x hx h => hnofix ⟨x, hx, h⟩
  have hsubR1 : PRE_TOPC.isSubSpace BORSUK_1.I01.{u} TOPMETR.R1 := TOPMETR.I01_isSubSpace_R1
  let A := AXIOMS.sep BORSUK_1.I01.{u}.carrier (fun x => FUNCT_1.apply f x <ᵉ x)
  let B := AXIOMS.sep BORSUK_1.I01.{u}.carrier (fun x => x <ᵉ FUNCT_1.apply f x)
  have hAsub : A ⊆ BORSUK_1.I01.{u}.carrier := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hBsub : B ⊆ BORSUK_1.I01.{u}.carrier := fun x hx => ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hpart : BORSUK_1.I01.{u}.carrier = A ∪ B := by
    apply TARSKI.extensionality; intro x; rw [XBOOLE_0.def3]
    constructor
    · intro hxI
      have hxR := hsubR1.1 x hxI
      have hfxR := hsubR1.1 _ (FUNCT_2.th5 hf BORSUK_1.I01_nonempty hxI)
      rcases XXREAL_0.le_connected (realE hfxR) (realE hxR) with hle | hle
      · exact Or.inl ((AXIOMS.sep_iff _ _ x).mpr ⟨hxI, ⟨hle, hne x hxI⟩⟩)
      · exact Or.inr ((AXIOMS.sep_iff _ _ x).mpr ⟨hxI, ⟨hle, fun h => hne x hxI h.symm⟩⟩)
    · rintro (h | h)
      · exact hAsub x h
      · exact hBsub x h
  have hdisj : XBOOLE_0.misses A B := by
    apply XBOOLE_0.empty_eq; rintro ⟨x, hx⟩
    rcases (XBOOLE_0.def4 A B x).mp hx with ⟨hxA, hxB⟩
    have hxI := ((AXIOMS.sep_iff _ _ x).mp hxA).1
    have hxR := hsubR1.1 x hxI
    have hfxR := hsubR1.1 _ (FUNCT_2.th5 hf BORSUK_1.I01_nonempty hxI)
    exact not_le_of_lt hfxR hxR ((AXIOMS.sep_iff _ _ x).mp hxA).2 ((AXIOMS.sep_iff _ _ x).mp hxB).2.1
  have hAne : A ≠ ∅ := by
    intro h0
    have h1I := BORSUK_1.one01_mem_I01.{u}
    have hf1I := FUNCT_2.th5 hf BORSUK_1.I01_nonempty h1I
    have hf1R := hsubR1.1 _ hf1I
    have h1A : BORSUK_1.one01.{u} ∈ A :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨h1I, ⟨((mem_closedInt_iff hf1R).mp hf1I).2, hne _ h1I⟩⟩
    exact not_mem_empty _ (h0 ▸ h1A)
  have hBne : B ≠ ∅ := by
    intro h0
    have h0I := BORSUK_1.zero01_mem_I01.{u}
    have hf0I := FUNCT_2.th5 hf BORSUK_1.I01_nonempty h0I
    have hf0R := hsubR1.1 _ hf0I
    have h0B : BORSUK_1.zero01.{u} ∈ B :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨h0I, ⟨((mem_closedInt_iff hf0R).mp hf0I).1, fun h => hne _ h0I h.symm⟩⟩
    exact not_mem_empty _ (h0 ▸ h0B)
  have hAop : PRE_TOPC.isOpen BORSUK_1.I01 A := by
    refine open_in_I01_of_ball hAsub fun x hxA => ?_
    rcases (AXIOMS.sep_iff _ _ x).mp hxA with ⟨hxI, hfxx⟩
    have hxR := hsubR1.1 x hxI
    have hfxR := hsubR1.1 _ (FUNCT_2.th5 hf BORSUK_1.I01_nonempty hxI)
    let eps := (x -ᶜ FUNCT_1.apply f x) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
    have hdiffR := XREAL_0.sub_isReal hxR hfxR
    have hdiffpos := sub_pos_of_lt hfxR hxR hfxx
    have hepsR := XREAL_0.div_isReal hdiffR two_isReal
    have hepspos := half_pos hdiffR hdiffpos
    rcases cont_I01_eps_delta hf hcont hxI hepsR hepspos with ⟨d0, hd0R, hd0pos, hball⟩
    let d := @ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps
    have hdR : XREAL_0.isReal d := by
      show XREAL_0.isReal (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps)
      split <;> assumption
    have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := by
      show (∅ : TarskiSet.{u}) <ᵉ (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps)
      split <;> assumption
    have hd_d0 : d ≤ᵉ d0 := by
      show (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps) ≤ᵉ d0
      split
      · exact XXREAL_0.le_refl (realE hd0R)
      · rename_i h
        rcases XXREAL_0.le_connected (realE hd0R) (realE hepsR) with h' | h'
        · exact absurd h' h
        · exact h'
    have hd_eps : d ≤ᵉ eps := by
      show (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps) ≤ᵉ eps
      split
      · assumption
      · exact XXREAL_0.le_refl (realE hepsR)
    refine ⟨d, hdR, hdpos, fun y hyI hxy => ?_⟩
    have hyR := hsubR1.1 y hyI
    have hfyR := hsubR1.1 _ (FUNCT_2.th5 hf BORSUK_1.I01_nonempty hyI)
    have hxy_d0 : COMPLEX1.cabs (x -ᶜ y) <ᵉ d0 :=
      ⟨XXREAL_0.th2 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) (realE hd0R) hxy.1 hd_d0,
       fun h => hxy.2 (XXREAL_0.th1 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) hxy.1 (h ▸ hd_d0))⟩
    have hxy_eps : COMPLEX1.cabs (x -ᶜ y) <ᵉ eps :=
      ⟨XXREAL_0.th2 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) (realE hepsR) hxy.1 hd_eps,
       fun h => hxy.2 (XXREAL_0.th1 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) hxy.1 (h ▸ hd_eps))⟩
    have hfxy : COMPLEX1.cabs (FUNCT_1.apply f x -ᶜ FUNCT_1.apply f y) <ᵉ eps := hball y hyI hxy_d0
    have h1 : FUNCT_1.apply f y <ᵉ FUNCT_1.apply f x +ᶜ eps := abs_sub_lt_imp_lt_left hfxR hfyR hepsR hfxy
    have h2 : x -ᶜ eps <ᵉ y := abs_sub_lt_imp_lt_right hxR hyR hepsR hxy_eps
    have hmid : FUNCT_1.apply f x +ᶜ eps = x -ᶜ eps := by
      have hsum : FUNCT_1.apply f x +ᶜ (eps +ᶜ eps) = x := by
        rw [half_add_half hdiffR, XCMPLX_0.add_comm (realC hfxR) (realC hdiffR)]
        exact (XCMPLX_1.th27 (realC hxR) (realC hfxR)).symm
      have h3 := congrArg (fun z => z -ᶜ eps) hsum
      rw [XCMPLX_1.th1 (realC hfxR) (realC hepsR) (realC hepsR),
          ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex (realC hfxR) (realC hepsR)) (realC hepsR)] at h3
      exact h3
    rw [hmid] at h1
    refine (AXIOMS.sep_iff _ _ y).mpr ⟨hyI, ?_⟩
    exact ⟨XXREAL_0.th2 (realE hfyR) (realE (XREAL_0.sub_isReal hxR hepsR)) (realE hyR) h1.1 h2.1,
      fun heq => h2.2 (XXREAL_0.th1 (realE (XREAL_0.sub_isReal hxR hepsR)) (realE hyR) h2.1 (heq ▸ h1.1))⟩
  have hBop : PRE_TOPC.isOpen BORSUK_1.I01 B := by
    refine open_in_I01_of_ball hBsub fun x hxB => ?_
    rcases (AXIOMS.sep_iff _ _ x).mp hxB with ⟨hxI, hxfx⟩
    have hxR := hsubR1.1 x hxI
    have hfxR := hsubR1.1 _ (FUNCT_2.th5 hf BORSUK_1.I01_nonempty hxI)
    let eps := (FUNCT_1.apply f x -ᶜ x) /ᶜ ((FUNCT_3.one : TarskiSet.{u}) +ᶜ FUNCT_3.one)
    have hdiffR := XREAL_0.sub_isReal hfxR hxR
    have hdiffpos := sub_pos_of_lt hxR hfxR hxfx
    have hepsR := XREAL_0.div_isReal hdiffR two_isReal
    have hepspos := half_pos hdiffR hdiffpos
    rcases cont_I01_eps_delta hf hcont hxI hepsR hepspos with ⟨d0, hd0R, hd0pos, hball⟩
    let d := @ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps
    have hdR : XREAL_0.isReal d := by
      show XREAL_0.isReal (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps)
      split <;> assumption
    have hdpos : (∅ : TarskiSet.{u}) <ᵉ d := by
      show (∅ : TarskiSet.{u}) <ᵉ (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps)
      split <;> assumption
    have hd_d0 : d ≤ᵉ d0 := by
      show (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps) ≤ᵉ d0
      split
      · exact XXREAL_0.le_refl (realE hd0R)
      · rename_i h
        rcases XXREAL_0.le_connected (realE hd0R) (realE hepsR) with h' | h'
        · exact absurd h' h
        · exact h'
    have hd_eps : d ≤ᵉ eps := by
      show (@ite _ (d0 ≤ᵉ eps) (Classical.propDecidable _) d0 eps) ≤ᵉ eps
      split
      · assumption
      · exact XXREAL_0.le_refl (realE hepsR)
    refine ⟨d, hdR, hdpos, fun y hyI hxy => ?_⟩
    have hyR := hsubR1.1 y hyI
    have hfyR := hsubR1.1 _ (FUNCT_2.th5 hf BORSUK_1.I01_nonempty hyI)
    have hxy_d0 : COMPLEX1.cabs (x -ᶜ y) <ᵉ d0 :=
      ⟨XXREAL_0.th2 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) (realE hd0R) hxy.1 hd_d0,
       fun h => hxy.2 (XXREAL_0.th1 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) hxy.1 (h ▸ hd_d0))⟩
    have hxy_eps : COMPLEX1.cabs (x -ᶜ y) <ᵉ eps :=
      ⟨XXREAL_0.th2 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) (realE hepsR) hxy.1 hd_eps,
       fun h => hxy.2 (XXREAL_0.th1 (realE (COMPLEX1.cabs_isReal _)) (realE hdR) hxy.1 (h ▸ hd_eps))⟩
    have hfxy : COMPLEX1.cabs (FUNCT_1.apply f x -ᶜ FUNCT_1.apply f y) <ᵉ eps := hball y hyI hxy_d0
    have h1 : y <ᵉ x +ᶜ eps := abs_sub_lt_imp_lt_left hxR hyR hepsR hxy_eps
    have h2 : FUNCT_1.apply f x -ᶜ eps <ᵉ FUNCT_1.apply f y := abs_sub_lt_imp_lt_right hfxR hfyR hepsR hfxy
    have hmid : x +ᶜ eps = FUNCT_1.apply f x -ᶜ eps := by
      have hsum : x +ᶜ (eps +ᶜ eps) = FUNCT_1.apply f x := by
        rw [half_add_half hdiffR, XCMPLX_0.add_comm (realC hxR) (realC hdiffR)]
        exact (XCMPLX_1.th27 (realC hfxR) (realC hxR)).symm
      have h3 := congrArg (fun z => z -ᶜ eps) hsum
      rw [XCMPLX_1.th1 (realC hxR) (realC hepsR) (realC hepsR),
          ← XCMPLX_1.th26 (XCMPLX_0.add_isComplex (realC hxR) (realC hepsR)) (realC hepsR)] at h3
      exact h3
    rw [hmid] at h1
    refine (AXIOMS.sep_iff _ _ y).mpr ⟨hyI, ?_⟩
    exact ⟨XXREAL_0.th2 (realE hyR) (realE (XREAL_0.sub_isReal hfxR hepsR)) (realE hfyR) h1.1 h2.1,
      fun heq => h2.2 (XXREAL_0.th1 (realE (XREAL_0.sub_isReal hfxR hepsR)) (realE hfyR) h2.1 (heq ▸ h1.1))⟩
  have hAcl : PRE_TOPC.isClosed BORSUK_1.I01 A := by
    show PRE_TOPC.isOpen BORSUK_1.I01 (PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted A)
    have hcompl : PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted A = B := by
      apply TARSKI.extensionality; intro x; unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [XBOOLE_0.sdiffSet_iff]
      constructor
      · rintro ⟨hxI, hxnotA⟩
        rcases (XBOOLE_0.def3 A B x).mp (hpart ▸ hxI) with hxA | hxB
        · exact absurd hxA hxnotA
        · exact hxB
      · intro hxB
        exact ⟨hBsub x hxB, fun hxA => not_mem_empty x (hdisj ▸ (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩)⟩
    rw [hcompl]; exact hBop
  have hBcl : PRE_TOPC.isClosed BORSUK_1.I01 B := by
    show PRE_TOPC.isOpen BORSUK_1.I01 (PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted B)
    have hcompl : PRE_TOPC.compl BORSUK_1.I01.{u}.toOneSorted B = A := by
      apply TARSKI.extensionality; intro x; unfold PRE_TOPC.compl STRUCT_0.wholeSubset; rw [XBOOLE_0.sdiffSet_iff]
      constructor
      · rintro ⟨hxI, hxnotB⟩
        rcases (XBOOLE_0.def3 A B x).mp (hpart ▸ hxI) with hxA | hxB
        · exact hxA
        · exact absurd hxB hxnotB
      · intro hxA
        exact ⟨hAsub x hxA, fun hxB => not_mem_empty x (hdisj ▸ (XBOOLE_0.def4 A B x).mpr ⟨hxA, hxB⟩)⟩
    rw [hcompl]; exact hAop
  exact ((CONNSP_1.th10 BORSUK_1.I01_isTopSpace).mp th19) A B hAsub hBsub hpart hAne hBne hAcl hBcl hdisj

/-- Mizar TREAL_1:22 (Th22): Brouwer Fixed Point Theorem for Closed-Interval-TSpace(a, b). -/
theorem th22 {a b f : TarskiSet.{u}}
    (ha : XREAL_0.isReal a) (hb : XREAL_0.isReal b) (hab : a ≤ᵉ b)
    (hf : FUNCT_2.isFunctionOf f
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier)
    (hcont : PRE_TOPC.isContinuous
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab)
      (TOPMETR.ClosedIntervalTSpace a b ha hb hab) f) :
    ∃ x, x ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier ∧ FUNCT_1.apply f x = x := by
  by_cases heq : a = b
  · refine ⟨a, closedInt_mem_left ha hab, ?_⟩
    have hfa := FUNCT_2.th5 hf (TOPMETR.closedInt_ne_empty ha hab) (closedInt_mem_left ha hab)
    have hfaR := lm2 ha hb hab hfa
    rcases (mem_closedInt_iff hfaR).mp hfa with ⟨h1, h2⟩
    rw [← heq] at h2
    exact XXREAL_0.th1 (realE hfaR) (realE ha) h2 h1
  · have hlt : a <ᵉ b := ⟨hab, heq⟩
    have hI0 := TOPMETR.th20.{u}
    let L := L01 (leftEnd a b) (rightEnd a b)
    let P := P01 a b (leftEnd (∅ : TarskiSet.{u}) FUNCT_3.one) (rightEnd (∅ : TarskiSet.{u}) FUNCT_3.one)
    have hLfn : FUNCT_2.isFunctionOf L BORSUK_1.I01.{u}.carrier
        (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier :=
      hI0 ▸ L01_isFunctionOf ha hb hab (leftEnd_mem ha hb hab) (rightEnd_mem ha hb hab)
    have hPfn : FUNCT_2.isFunctionOf P (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier
        BORSUK_1.I01.{u}.carrier :=
      hI0 ▸ P01_isFunctionOf ha hb hlt (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
        (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
    have hLcont : PRE_TOPC.isContinuous BORSUK_1.I01 (TOPMETR.ClosedIntervalTSpace a b ha hb hab) L :=
      hI0 ▸ th8 ha hb hab (leftEnd_mem ha hb hab) (rightEnd_mem ha hb hab)
    have hPcont : PRE_TOPC.isContinuous (TOPMETR.ClosedIntervalTSpace a b ha hb hab) BORSUK_1.I01 P :=
      hI0 ▸ th12 ha hb hlt (leftEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
        (rightEnd_mem RFUNCT_3.zero_isReal RFUNCT_3.one_isReal XREAL_0.lm8)
    have hIabne := TOPMETR.closedInt_ne_empty ha hab
    let g := RELAT_1.comp (RELAT_1.comp L f) P
    have hLf_fn : FUNCT_2.isFunctionOf (RELAT_1.comp L f) BORSUK_1.I01.{u}.carrier
        (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier := by
      have hLfun := FUNCT_2.functionOf_isFunction hLfn
      have hffun := FUNCT_2.functionOf_isFunction hf
      refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hLfun hffun) ?_ ?_
      · apply TARSKI.extensionality; intro z
        rw [FUNCT_1.th11 hLfun.2, FUNCT_2.functionOf_dom_eq hLfn hIabne, FUNCT_2.functionOf_dom_eq hf hIabne]
        exact ⟨fun h => h.1, fun hz => ⟨hz, FUNCT_2.th5 hLfn hIabne hz⟩⟩
      · intro y hy
        rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hLfun hffun).2).mp hy with ⟨z, hzdom, rfl⟩
        rw [FUNCT_1.th12 hLfun.2 hffun.2 hzdom]
        have hzI : z ∈ BORSUK_1.I01.{u}.carrier := by
          rw [← FUNCT_2.functionOf_dom_eq hLfn hIabne]
          exact ((FUNCT_1.th11 hLfun.2).mp hzdom).1
        exact FUNCT_2.th5 hf hIabne (FUNCT_2.th5 hLfn hIabne hzI)
    have hg_fn : FUNCT_2.isFunctionOf g BORSUK_1.I01.{u}.carrier BORSUK_1.I01.{u}.carrier := by
      have hLffun := FUNCT_2.functionOf_isFunction hLf_fn
      have hPfun := FUNCT_2.functionOf_isFunction hPfn
      refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hLffun hPfun) ?_ ?_
      · apply TARSKI.extensionality; intro z
        rw [FUNCT_1.th11 hLffun.2, FUNCT_2.functionOf_dom_eq hLf_fn hIabne, FUNCT_2.functionOf_dom_eq hPfn BORSUK_1.I01_nonempty]
        exact ⟨fun h => h.1, fun hz => ⟨hz, FUNCT_2.th5 hLf_fn hIabne hz⟩⟩
      · intro y hy
        rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hLffun hPfun).2).mp hy with ⟨z, hzdom, rfl⟩
        rw [FUNCT_1.th12 hLffun.2 hPfun.2 hzdom]
        have hzI : z ∈ BORSUK_1.I01.{u}.carrier := by
          rw [← FUNCT_2.functionOf_dom_eq hLf_fn hIabne]
          exact ((FUNCT_1.th11 hLffun.2).mp hzdom).1
        exact FUNCT_2.th5 hPfn BORSUK_1.I01_nonempty (FUNCT_2.th5 hLf_fn hIabne hzI)
    have hLf_cont : PRE_TOPC.isContinuous BORSUK_1.I01 (TOPMETR.ClosedIntervalTSpace a b ha hb hab)
        (RELAT_1.comp L f) := by
      intro Q hQ hQcl
      rw [RELAT_1.th146]
      have hinvsub : RELAT_1.invimage f Q ⊆ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier := by
        intro z hz
        rw [← FUNCT_2.functionOf_dom_eq hf hIabne]
        exact ((FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hf).2).mp hz).1
      exact hLcont (RELAT_1.invimage f Q) hinvsub (hcont Q hQ hQcl)
    have hg_cont : PRE_TOPC.isContinuous BORSUK_1.I01 BORSUK_1.I01 g := by
      intro Q hQ hQcl
      rw [RELAT_1.th146]
      have hinvsub : RELAT_1.invimage P Q ⊆ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier := by
        intro z hz
        rw [← FUNCT_2.functionOf_dom_eq hPfn BORSUK_1.I01_nonempty]
        exact ((FUNCT_1.def7 (FUNCT_2.functionOf_isFunction hPfn).2).mp hz).1
      exact hLf_cont (RELAT_1.invimage P Q) hinvsub (hPcont Q hQ hQcl)
    rcases th21 hg_fn hg_cont with ⟨t, htI, hgt⟩
    let x := FUNCT_1.apply L t
    have hxIab : x ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier := FUNCT_2.th5 hLfn hIabne htI
    refine ⟨x, hxIab, ?_⟩
    have hLfun := FUNCT_2.functionOf_isFunction hLfn
    have hffun := FUNCT_2.functionOf_isFunction hf
    have hPfun := FUNCT_2.functionOf_isFunction hPfn
    have hLffun := FUNCT_2.functionOf_isFunction hLf_fn
    have ht_dom_Lf : t ∈ RELAT_1.dom (RELAT_1.comp L f) := by
      rw [FUNCT_2.functionOf_dom_eq hLf_fn hIabne]; exact htI
    have ht_dom_g : t ∈ RELAT_1.dom g := by
      rw [FUNCT_2.functionOf_dom_eq hg_fn BORSUK_1.I01_nonempty]; exact htI
    have hgt_eval : FUNCT_1.apply P (FUNCT_1.apply f x) = t := by
      have h1 := FUNCT_1.th12 hLffun.2 hPfun.2 ht_dom_g
      have h2 := FUNCT_1.th12 hLfun.2 hffun.2 ht_dom_Lf
      rw [h2] at h1
      exact h1.symm.trans hgt
    have hfxIab : FUNCT_1.apply f x ∈ (TOPMETR.ClosedIntervalTSpace a b ha hb hab).carrier :=
      FUNCT_2.th5 hf hIabne hxIab
    have hPL_id := (th15 ha hb hlt).1.symm
    have hPL_spec := (FUNCT_1.th17 (FUNCT_1.comp_isFunction hPfun hLfun)).mp hPL_id
    have hfx_dom : FUNCT_1.apply f x ∈ RELAT_1.dom (RELAT_1.comp P L) := hPL_spec.1.symm ▸ hfxIab
    have hLPfx : FUNCT_1.apply L (FUNCT_1.apply P (FUNCT_1.apply f x)) = FUNCT_1.apply f x := by
      rw [← FUNCT_1.th12 hPfun.2 hLfun.2 hfx_dom]
      exact hPL_spec.2 _ hfxIab
    rw [hgt_eval] at hLPfx
    exact hLPfx.symm

/-- Mizar TREAL_1:24: fixed point for continuous f : X → Y (subspaces of R^1) with f.:[.a,b.] ⊆ [.a,b.]. -/
theorem th24 {X Y : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hXsub : PRE_TOPC.isSubSpace X TOPMETR.R1) (hYsub : PRE_TOPC.isSubSpace Y TOPMETR.R1)
    (_hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hcont : PRE_TOPC.isContinuous X Y f)
    (hex : ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ a ≤ᵉ b ∧
      XXREAL_1.closedInt a b ⊆ X.carrier ∧
      RELAT_1.image f (XXREAL_1.closedInt a b) ⊆ XXREAL_1.closedInt a b) :
    ∃ x, x ∈ X.carrier ∧ FUNCT_1.apply f x = x := by
  rcases hex with ⟨a, b, ha, hb, hab, habX, himg⟩
  let Iab := TOPMETR.ClosedIntervalTSpace a b ha hb hab
  have hIab_sub_X : PRE_TOPC.isSubSpace Iab X := (TSEP_1.th4 (th2 ha hb hab).1 hXsub).mp habX
  let g := mkGraph Iab.carrier (fun x => FUNCT_1.apply f x)
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hdomf := FUNCT_2.functionOf_dom_eq hf hYne
  have hmap : ∀ x, x ∈ Iab.carrier → FUNCT_1.apply f x ∈ Iab.carrier := by
    intro x hx
    apply himg
    refine (FUNCT_1.def6 hffun.2).mpr ⟨x, hdomf.symm ▸ habX x hx, hx, rfl⟩
  have hg_fn : FUNCT_2.isFunctionOf g Iab.carrier Iab.carrier := mkGraph_isFunctionOf hmap
  have hg_cont : PRE_TOPC.isContinuous Iab Iab g := by
    intro P hP hPcl
    rcases (PRE_TOPC.th13 (th2 ha hb hab).1 hP).mp hPcl with ⟨Q, hQR, hQcl, hPQ⟩
    have hQY_sub : Q ∩ Y.carrier ⊆ Y.carrier := fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).2
    have hQY_cl : PRE_TOPC.isClosed Y (Q ∩ Y.carrier) :=
      (PRE_TOPC.th13 hYsub hQY_sub).mpr ⟨Q, hQR, hQcl, rfl⟩
    have hfinv_cl : PRE_TOPC.isClosed X (RELAT_1.invimage f (Q ∩ Y.carrier)) :=
      hcont (Q ∩ Y.carrier) hQY_sub hQY_cl
    have hfinv_sub : RELAT_1.invimage f (Q ∩ Y.carrier) ⊆ X.carrier := by
      intro z hz; rw [← hdomf]; exact ((FUNCT_1.def7 hffun.2).mp hz).1
    have hgfun := FUNCT_2.functionOf_isFunction hg_fn
    have hdomg := FUNCT_2.functionOf_dom_eq hg_fn (TOPMETR.closedInt_ne_empty ha hab)
    have hginv_sub : RELAT_1.invimage g P ⊆ Iab.carrier := by
      intro z hz; rw [← hdomg]; exact ((FUNCT_1.def7 hgfun.2).mp hz).1
    refine (PRE_TOPC.th13 hIab_sub_X hginv_sub).mpr ⟨RELAT_1.invimage f (Q ∩ Y.carrier), hfinv_sub, hfinv_cl, ?_⟩
    apply TARSKI.extensionality; intro x
    rw [XBOOLE_0.def4, FUNCT_1.def7 hffun.2, FUNCT_1.def7 hgfun.2, hdomf, hdomg]
    constructor
    · rintro ⟨⟨_hxX, hfxQY⟩, hxI⟩
      have hfxQ := ((XBOOLE_0.def4 Q Y.carrier _).mp hfxQY).1
      refine ⟨hxI, ?_⟩
      rw [mkGraph_apply Iab.carrier _ hxI, ← hPQ]
      exact (XBOOLE_0.def4 Q Iab.carrier _).mpr ⟨hfxQ, hmap x hxI⟩
    · rintro ⟨hxI, hgxP⟩
      rw [mkGraph_apply Iab.carrier _ hxI, ← hPQ] at hgxP
      have hfxQ := ((XBOOLE_0.def4 Q Iab.carrier _).mp hgxP).1
      have hxX := habX x hxI
      exact ⟨⟨hxX, (XBOOLE_0.def4 Q Y.carrier _).mpr ⟨hfxQ, FUNCT_2.th5 hf hYne hxX⟩⟩, hxI⟩
  rcases th22 ha hb hab hg_fn hg_cont with ⟨x, hxI, hgx⟩
  rw [mkGraph_apply Iab.carrier _ hxI] at hgx
  exact ⟨x, habX x hxI, hgx⟩

/-- Mizar TREAL_1:23 (Th23): fixed point for continuous f : X → Y (subspaces of R^1) with [.a,b.] ⊆ |X|, |Y| and f.:[.a,b.] ⊆ [.a,b.]. -/
theorem th23 {X Y : PRE_TOPC.TopStruct.{u}} {f : TarskiSet.{u}}
    (hXsub : PRE_TOPC.isSubSpace X TOPMETR.R1) (hYsub : PRE_TOPC.isSubSpace Y TOPMETR.R1)
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hcont : PRE_TOPC.isContinuous X Y f)
    (hex : ∃ a b, XREAL_0.isReal a ∧ XREAL_0.isReal b ∧ a ≤ᵉ b ∧
      XXREAL_1.closedInt a b ⊆ X.carrier ∧
      XXREAL_1.closedInt a b ⊆ Y.carrier ∧
      RELAT_1.image f (XXREAL_1.closedInt a b) ⊆ XXREAL_1.closedInt a b) :
    ∃ x, x ∈ X.carrier ∧ FUNCT_1.apply f x = x := by
  rcases hex with ⟨a, b, ha, hb, hab, habX, _habY, himg⟩
  exact th24 hXsub hYsub hXne hYne hf hcont ⟨a, b, ha, hb, hab, habX, himg⟩

end TREAL_1
