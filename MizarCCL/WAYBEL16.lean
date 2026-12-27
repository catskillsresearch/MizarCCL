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
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_4
public import MizarCCL.YELLOW_7
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_6
public import MizarCCL.WAYBEL_7
public import MizarCCL.WAYBEL_8

/-!
# WAYBEL16: Completely-Irreducible Elements

Faithful Lean 4 translation of Mizar's `WAYBEL16` (`vendor/mml/waybel16.miz`,
by Robert Milewski, 1998).
-/

@[expose] public section

namespace WAYBEL16

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0

-- =========================================================================
-- Section 1: Preliminaries (Th1–Th8)
-- =========================================================================

/-- `WAYBEL16:1` (`Th1`) — in a sup-semilattice `L`, `inf (uparrow x ∩ uparrow y) = x ⊔ y`. -/
theorem th1 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ WAYBEL_0.uparrowPt L y) L = LATTICE3.posetJoin L x y := by
  have hxy := LATTICE3.posetJoin_spec hS hx hy
  have hmem : LATTICE3.posetJoin L x y ∈ WAYBEL_0.uparrowPt L x ∩ WAYBEL_0.uparrowPt L y :=
    (XBOOLE_0.def4 _ _ _).mpr
      ⟨(WAYBEL_0.th18 hx hxy.1).mpr hxy.2.1, (WAYBEL_0.th18 hy hxy.1).mpr hxy.2.2.1⟩
  have hle : LATTICE3.isLEThan L (LATTICE3.posetJoin L x y)
      (WAYBEL_0.uparrowPt L x ∩ WAYBEL_0.uparrowPt L y) := fun z hz hzmem => by
    have ⟨hzx, hzy⟩ := (XBOOLE_0.def4 _ _ _).mp hzmem
    exact hxy.2.2.2 z hz ((WAYBEL_0.th18 hx hz).mp hzx) ((WAYBEL_0.th18 hy hz).mp hzy)
  have hex : YELLOW_0.exInfOf (WAYBEL_0.uparrowPt L x ∩ WAYBEL_0.uparrowPt L y) L :=
    ⟨LATTICE3.posetJoin L x y, hxy.1, hle, fun b hb hble => hble _ hxy.1 hmem,
      fun a' ha' hle' hgr' => hP.2.2 _ _ ha' hxy.1 (hle' _ hxy.1 hmem) (hgr' _ hxy.1 hle)⟩
  exact (YELLOW_0.def10 hex).2.2.2 _ hxy.1 hle (fun b hb hble => hble _ hxy.1 hmem) |>.symm

/-- `WAYBEL16:2` (unlabeled `Th2`) — in a semilattice `L`, `sup (downarrow x ∩ downarrow y) = x ⊓ y`. -/
theorem th2 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.sup (WAYBEL_0.downarrowPt L x ∩ WAYBEL_0.downarrowPt L y) L = LATTICE3.posetMeet L x y := by
  have hxy := LATTICE3.posetMeet_spec hI hx hy
  have hmem : LATTICE3.posetMeet L x y ∈ WAYBEL_0.downarrowPt L x ∩ WAYBEL_0.downarrowPt L y :=
    (XBOOLE_0.def4 _ _ _).mpr
      ⟨(WAYBEL_0.th17 hx hxy.1).mpr hxy.2.1, (WAYBEL_0.th17 hy hxy.1).mpr hxy.2.2.1⟩
  have hge : LATTICE3.isSetLEThan L (WAYBEL_0.downarrowPt L x ∩ WAYBEL_0.downarrowPt L y)
      (LATTICE3.posetMeet L x y) := fun z hz hzmem => by
    have ⟨hzx, hzy⟩ := (XBOOLE_0.def4 _ _ _).mp hzmem
    exact hxy.2.2.2 z hz ((WAYBEL_0.th17 hx hz).mp hzx) ((WAYBEL_0.th17 hy hz).mp hzy)
  have hex : YELLOW_0.exSupOf (WAYBEL_0.downarrowPt L x ∩ WAYBEL_0.downarrowPt L y) L :=
    ⟨LATTICE3.posetMeet L x y, hxy.1, hge, fun b hb hbge => hbge _ hxy.1 hmem,
      fun a' ha' hge' hle' => hP.2.2 _ _ ha' hxy.1 (hle' _ hxy.1 hge) (hge' _ hxy.1 hmem)⟩
  exact (YELLOW_0.def9 hex).2.2.2 _ hxy.1 hge (fun b hb hbge => hbge _ hxy.1 hmem) |>.symm

/-- `WAYBEL16:3` (`Th3`) — if `x` is maximal in `L \ uparrow y`, then
`(uparrow x) \ {x} = uparrow x ∩ uparrow y`. -/
theorem th3 {L : RelStr.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (_hy : y ∈ L.carrier)
    (hmax : WAYBEL_4.isMaximalIn L (L.carrier \ WAYBEL_0.uparrowPt L y) x) :
    WAYBEL_0.uparrowPt L x \ TARSKI.singleton x =
      WAYBEL_0.uparrowPt L x ∩ WAYBEL_0.uparrowPt L y := by
  have hx_not_upy : x ∉ WAYBEL_0.uparrowPt L y := ((XBOOLE_0.def5 _ _ _).mp hmax.1).2
  apply TARSKI.th1
  intro z
  rw [XBOOLE_0.def5, XBOOLE_0.def4, TARSKI.def1]
  constructor
  · rintro ⟨hzx, hzne⟩
    refine ⟨hzx, ?_⟩
    have hzL : z ∈ L.carrier := WAYBEL_0.uparrow_sub L _ z hzx
    have hxz : ORDERS_2.le L x z := (WAYBEL_0.th18 hx hzL).mp hzx
    exact Classical.byContradiction fun hnot =>
      hmax.2 ⟨z, (XBOOLE_0.def5 _ _ _).mpr ⟨hzL, hnot⟩, hzne, hxz⟩
  · rintro ⟨hzx, hzy⟩
    refine ⟨hzx, fun hEq => hx_not_upy (hEq ▸ hzy)⟩

/-- `WAYBEL16:4` (unlabeled `Th4`) — dual of `Th3`: if `x` is minimal in `L \ downarrow y`,
then `(downarrow x) \ {x} = downarrow x ∩ downarrow y`. -/
theorem th4 {L : RelStr.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (_hy : y ∈ L.carrier)
    (hmin : WAYBEL_4.isMinimalIn L (L.carrier \ WAYBEL_0.downarrowPt L y) x) :
    WAYBEL_0.downarrowPt L x \ TARSKI.singleton x =
      WAYBEL_0.downarrowPt L x ∩ WAYBEL_0.downarrowPt L y := by
  have hx_not_dny : x ∉ WAYBEL_0.downarrowPt L y := ((XBOOLE_0.def5 _ _ _).mp hmin.1).2
  apply TARSKI.th1
  intro z
  rw [XBOOLE_0.def5, XBOOLE_0.def4, TARSKI.def1]
  constructor
  · rintro ⟨hzx, hzne⟩
    refine ⟨hzx, ?_⟩
    have hzL : z ∈ L.carrier := WAYBEL_0.downarrow_sub L _ z hzx
    have hzx_le : ORDERS_2.le L z x := (WAYBEL_0.th17 hx hzL).mp hzx
    exact Classical.byContradiction fun hnot =>
      hmin.2 ⟨z, (XBOOLE_0.def5 _ _ _).mpr ⟨hzL, hnot⟩, hzne, hzx_le⟩
  · rintro ⟨hzx, hzy⟩
    refine ⟨hzx, fun hEq => hx_not_dny (hEq ▸ hzy)⟩

/-- `WAYBEL16:5` (`Th5`) — in a `with_suprema` poset `L`, `X ⊔_L Y = X ⊓_{L opp} Y`. -/
theorem th5 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    (X Y : TarskiSet.{u}) :
    YELLOW_4.subsetJoin L X Y = YELLOW_4.subsetMeet (YELLOW_7.opp L) X Y := by
  have hIopp : LATTICE3.withInfima (YELLOW_7.opp L) := (YELLOW_7.reg_withSuprema_opp L).mp hS
  apply TARSKI.th1
  intro z
  rw [YELLOW_4.mem_subsetJoin_iff hS, YELLOW_4.mem_subsetMeet_iff hIopp]
  constructor
  · rintro ⟨x, y, hx, hy, hxX, hyY, rfl⟩
    exact ⟨x, y, hx, hy, hxX, hyY, YELLOW_7.th23 hP hS hx hy⟩
  · rintro ⟨x, y, hx, hy, hxX, hyY, rfl⟩
    exact ⟨x, y, hx, hy, hxX, hyY, (YELLOW_7.th23 hP hS hx hy).symm⟩

/-- `WAYBEL16:6` (unlabeled `Th6`) — in a `with_infima` poset `L`, `X ⊓_L Y = X ⊔_{L opp} Y`. -/
theorem th6 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    (X Y : TarskiSet.{u}) :
    YELLOW_4.subsetMeet L X Y = YELLOW_4.subsetJoin (YELLOW_7.opp L) X Y := by
  have hSopp : LATTICE3.withSuprema (YELLOW_7.opp L) := (YELLOW_7.th16 L).mp hI
  apply TARSKI.th1
  intro z
  rw [YELLOW_4.mem_subsetMeet_iff hI, YELLOW_4.mem_subsetJoin_iff hSopp]
  constructor
  · rintro ⟨x, y, hx, hy, hxX, hyY, rfl⟩
    exact ⟨x, y, hx, hy, hxX, hyY, YELLOW_7.th21 hP hI hx hy⟩
  · rintro ⟨x, y, hx, hy, hxX, hyY, rfl⟩
    exact ⟨x, y, hx, hy, hxX, hyY, (YELLOW_7.th21 hP hI hx hy).symm⟩

/-- `WAYBEL16:7` (`Th7`) — `Filt L = Ids (L opp)`. -/
theorem th7 (L : RelStr.{u}) :
    WAYBEL_0.Filt L = WAYBEL_0.Ids (YELLOW_7.opp L) := by
  apply TARSKI.th1
  intro F
  unfold WAYBEL_0.Filt WAYBEL_0.Ids
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  change (F ∈ ZFMISC_1.bool L.carrier ∧ WAYBEL_0.isFilter L F) ↔
    (F ∈ ZFMISC_1.bool L.carrier ∧ WAYBEL_0.isIdeal (YELLOW_7.opp L) F)
  constructor
  · rintro ⟨hFb, hsub, hne, hup, hfilt⟩
    exact ⟨hFb, hsub, hne, (YELLOW_7.th29 (L := L)).mpr hup, (YELLOW_7.th27 (L := L)).mpr hfilt⟩
  · rintro ⟨hFb, hsub, hne, hlo, hdir⟩
    exact ⟨hFb, hsub, hne, (YELLOW_7.th29 (L := L)).mp hlo, (YELLOW_7.th27 (L := L)).mp hdir⟩

/-- `WAYBEL16:8` (unlabeled `Th8`) — `Ids L = Filt (L opp)`. -/
theorem th8 (L : RelStr.{u}) :
    WAYBEL_0.Ids L = WAYBEL_0.Filt (YELLOW_7.opp L) := by
  rw [th7 (YELLOW_7.opp L), YELLOW_7.opp_opp]

-- =========================================================================
-- Section 2: Free Generation Set (Def1–Def2, Th9–Th18, Clusters)
-- =========================================================================

/-- `WAYBEL16:def 1` (`Def1`) — mode `CLHomomorphism of S, T`: a function from `S` to `T`
that is both `directed-sups-preserving` and `infs-preserving`. -/
def isCLHomomorphism (S T : RelStr.{u}) (h : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf h S.carrier T.carrier ∧
  WAYBEL_0.isDirectedSupsPreserving S T h ∧
  WAYBEL_0.isInfsPreserving S T h

/-- Existence for `Def1`: for complete non-empty posets `S, T`, the constant function
`S → Top T` is a `CLHomomorphism of S, T`. -/
theorem exists_CLHomomorphism {S T : RelStr.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTP : ORDERS_2.isPoset T) (hTC : LATTICE3.isCompletePoset T) :
    ∃ h, isCLHomomorphism S T h := by
  have hTub : YELLOW_0.isUpperBounded T := by
    obtain ⟨t, ht, hge, _⟩ := hTC T.carrier
    exact ⟨t, ht, hge⟩
  have htop : YELLOW_0.Top T ∈ T.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hTub hTP.2.2).1).1
  let f := FUNCOP_1.mapsTo S.carrier (YELLOW_0.Top T)
  have hf_fo : FUNCT_2.isFunctionOf f S.carrier T.carrier :=
    FUNCOP_1.mapsTo_isFunctionOf_element hTne (Or.inr ⟨fun h => h ⟨_, htop⟩, htop⟩)
  have hf_fun := FUNCT_2.functionOf_isFunction hf_fo
  have hf_dom : RELAT_1.dom f = S.carrier := hf_fo.2.1 hTne
  have hf_img_nonempty : ∀ X, X ⊆ S.carrier → X ≠ (∅ : TarskiSet.{u}) →
      RELAT_1.image f X = TARSKI.singleton (YELLOW_0.Top T) := by
    intro X hXS hXne
    apply TARSKI.th1; intro y
    rw [TARSKI.def1]
    constructor
    · intro hy
      obtain ⟨x, hxy, hxX⟩ := (RELAT_1.def13 f X y).mp hy
      have hfx : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf_fun.2).mp hxy).2
      rw [hfx, FUNCOP_1.th7 (hXS x hxX)]
    · rintro rfl
      obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
      refine (RELAT_1.def13 f X (YELLOW_0.Top T)).mpr ⟨x, ?_, hxX⟩
      rw [← FUNCOP_1.th7 (hXS x hxX) (z := YELLOW_0.Top T)]
      exact (FUNCT_1.th1 hf_fun.2).mpr ⟨hf_dom ▸ hXS x hxX, rfl⟩
  have hdir : WAYBEL_0.isDirectedSupsPreserving S T f := by
    intro X hXS hXne _ hsup
    rw [hf_img_nonempty X hXS hXne]
    have hsup_s : YELLOW_0.exSupOf (TARSKI.singleton (YELLOW_0.Top T)) T :=
      (YELLOW_0.th38 hTP.1 hTP.2.2 htop).1
    refine ⟨hsup_s, ?_⟩
    rw [(YELLOW_0.th39 hTP.1 hTP.2.2 htop).1]
    have hsup_mem : YELLOW_0.sup X S ∈ S.carrier := (YELLOW_0.def9 hsup).1
    exact (FUNCOP_1.th7 hsup_mem).symm
  have hinf : WAYBEL_0.isInfsPreserving S T f := by
    intro X hXS hinfX
    by_cases hXne : X = (∅ : TarskiSet.{u})
    · subst hXne
      have himg0 : RELAT_1.image f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1; intro z; constructor
        · intro hz; obtain ⟨x, _, hx⟩ := (RELAT_1.def13 f (∅ : TarskiSet.{u}) z).mp hz; exact False.elim ((XBOOLE_0.empty_iff _).mp hx)
        · intro hz; exact False.elim ((XBOOLE_0.empty_iff _).mp hz)
      rw [himg0]
      have hinf_e : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) T := (YELLOW_0.th43 hTub hTP.2.2).1
      refine ⟨hinf_e, ?_⟩
      have hinf_mem : YELLOW_0.inf (∅ : TarskiSet.{u}) S ∈ S.carrier := (YELLOW_0.def10 hinfX).1
      rw [FUNCOP_1.th7 hinf_mem]
      rfl
    · rw [hf_img_nonempty X hXS hXne]
      have hinf_s : YELLOW_0.exInfOf (TARSKI.singleton (YELLOW_0.Top T)) T :=
        (YELLOW_0.th38 hTP.1 hTP.2.2 htop).2
      refine ⟨hinf_s, ?_⟩
      rw [(YELLOW_0.th39 hTP.1 hTP.2.2 htop).2]
      have hinf_mem : YELLOW_0.inf X S ∈ S.carrier := (YELLOW_0.def10 hinfX).1
      exact (FUNCOP_1.th7 hinf_mem).symm
  exact ⟨f, hf_fo, hdir, hinf⟩

/-- `WAYBEL16:def 2` (`Def2`) — predicate `A is_FG_set` (free generation set). -/
def isFGSet (S : RelStr.{u}) (A : TarskiSet.{u}) : Prop :=
  ∀ T : RelStr.{u},
    T.carrier ≠ (∅ : TarskiSet.{u}) → ORDERS_2.isPoset T → LATTICE3.isCompletePoset T →
    WAYBEL_3.isContinuous T →
    ∀ f, FUNCT_2.isFunctionOf f A T.carrier →
      ∃ h, isCLHomomorphism S T h ∧ RELAT_1.restrict h A = f ∧
        ∀ h', isCLHomomorphism S T h' → RELAT_1.restrict h' A = f → h' = h

/-- Cluster registration: for an upper-bounded non-empty poset `L`, `Filt L` is non-empty. -/
theorem Filt_nonempty {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hub : YELLOW_0.isUpperBounded L) :
    WAYBEL_0.Filt L ≠ (∅ : TarskiSet.{u}) := by
  have htop : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hub hP.2.2).1).1
  have hmem : WAYBEL_0.uparrowPt L (YELLOW_0.Top L) ∈ WAYBEL_0.Filt L := by
    unfold WAYBEL_0.Filt
    rw [AXIOMS.sep_iff, ZFMISC_1.def1]
    exact ⟨WAYBEL_0.uparrow_sub L _,
      WAYBEL_0.uparrow_sub L _,
      (WAYBEL_0.uparrowPt_nonempty_filtered hP.1 htop).1,
      WAYBEL_0.uparrow_isUpper hP.2.1 _,
      (WAYBEL_0.uparrowPt_nonempty_filtered hP.1 htop).2⟩
  intro h0; rw [h0] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem

/-- `WAYBEL16:9` (`Th9`) — if `Y` is a non-empty subset of `InclPoset (Filt (BoolePoset X))`,
then `meet Y` is a filter of `BoolePoset X`. -/
theorem th9 {X Y : TarskiSet.{u}}
    (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hY : Y ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier) :
    WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) (SETFAM_1.meet Y) := by
  have hYsub : Y ⊆ WAYBEL_0.Filt (YELLOW_1.BoolePoset X) := hY
  have hfilt : ∀ F, F ∈ Y → WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F := fun F hFY =>
    ((AXIOMS.sep_iff _ _ _).mp (hYsub F hFY)).2
  have hX_in_all : ∀ F, F ∈ Y → X ∈ F := fun F hFY => by
    have hF := hfilt F hFY
    obtain ⟨z, hzF⟩ := XBOOLE_0.th7 hF.2.1
    have hFb : F ⊆ (YELLOW_1.BoolePoset X).carrier := hF.1
    have hzX : z ⊆ X := (ZFMISC_1.def1 _ _).mp (hFb z hzF)
    have hXmem : X ∈ (YELLOW_1.BoolePoset X).carrier := (ZFMISC_1.def1 _ _).mpr (fun _ h => h)
    exact hF.2.2.1 z X (hFb z hzF) hXmem hzF ((YELLOW_1.th2 (hFb z hzF) hXmem).mpr hzX)
  have hne : SETFAM_1.meet Y ≠ (∅ : TarskiSet.{u}) := by
    have hXm : X ∈ SETFAM_1.meet Y := (SETFAM_1.def1 hYne).mpr hX_in_all
    intro h0; rw [h0] at hXm; exact (XBOOLE_0.empty_iff _).mp hXm
  have hup : WAYBEL_0.isUpper (YELLOW_1.BoolePoset X) (SETFAM_1.meet Y) := by
    intro x y hx hy hxM hxy
    refine (SETFAM_1.def1 hYne).mpr fun F hFY => ?_
    have hxF : x ∈ F := (SETFAM_1.def1 hYne).mp hxM F hFY
    exact (hfilt F hFY).2.2.1 x y hx hy hxF hxy
  have hfi : WAYBEL_0.isFiltered (YELLOW_1.BoolePoset X) (SETFAM_1.meet Y) := by
    intro x y hx hy hxM hyM
    have hxy_sub : x ∩ y ⊆ X := fun w hw => ((ZFMISC_1.def1 _ _).mp hx) w ((XBOOLE_0.def4 _ _ _).mp hw).1
    have hxy_mem : x ∩ y ∈ (YELLOW_1.BoolePoset X).carrier := (ZFMISC_1.def1 _ _).mpr hxy_sub
    refine ⟨x ∩ y, hxy_mem, (SETFAM_1.def1 hYne).mpr fun F hFY => ?_,
      (YELLOW_1.th2 hxy_mem hx).mpr (fun w hw => ((XBOOLE_0.def4 _ _ _).mp hw).1),
      (YELLOW_1.th2 hxy_mem hy).mpr (fun w hw => ((XBOOLE_0.def4 _ _ _).mp hw).2)⟩
    have hxF : x ∈ F := (SETFAM_1.def1 hYne).mp hxM F hFY
    have hyF : y ∈ F := (SETFAM_1.def1 hYne).mp hyM F hFY
    obtain ⟨z, hzL, hzF, hzx, hzy⟩ := (hfilt F hFY).2.2.2 x y hx hy hxF hyF
    have hz_sub : z ⊆ x ∩ y := fun w hw =>
      (XBOOLE_0.def4 _ _ _).mpr ⟨(YELLOW_1.th2 hzL hx).mp hzx w hw, (YELLOW_1.th2 hzL hy).mp hzy w hw⟩
    exact (hfilt F hFY).2.2.1 z (x ∩ y) hzL hxy_mem hzF ((YELLOW_1.th2 hzL hxy_mem).mpr hz_sub)
  have hsub : SETFAM_1.meet Y ⊆ (YELLOW_1.BoolePoset X).carrier := by
    obtain ⟨F0, hF0⟩ := XBOOLE_0.th7 hYne
    intro z hz
    exact (hfilt F0 hF0).1 z ((SETFAM_1.def1 hYne).mp hz F0 hF0)
  exact ⟨hsub, hne, hup, hfi⟩

/-- `WAYBEL16:10` (unlabeled `Th10`) — in `InclPoset (Filt (BoolePoset X))`, every non-empty
subset `Y` has an infimum equal to `meet Y`. -/
theorem th10 {X Y : TarskiSet.{u}}
    (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hY : Y ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier) :
    YELLOW_0.exInfOf Y (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) ∧
    YELLOW_0.inf Y (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) = SETFAM_1.meet Y := by
  let L := YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have hM_sub : SETFAM_1.meet Y ⊆ (YELLOW_1.BoolePoset X).carrier := by
    obtain ⟨F0, hF0⟩ := XBOOLE_0.th7 hYne
    intro z hz
    have hF0b : F0 ⊆ (YELLOW_1.BoolePoset X).carrier :=
      (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp (hY F0 hF0)).1
    exact hF0b z ((SETFAM_1.def1 hYne).mp hz F0 hF0)
  have hM_mem : SETFAM_1.meet Y ∈ L.carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hM_sub, th9 hYne hY⟩
  have hle : LATTICE3.isLEThan L (SETFAM_1.meet Y) Y := fun F hFL hFY =>
    (YELLOW_1.InclPoset_le).mpr ⟨hM_mem, hFL, SETFAM_1.th3 hFY⟩
  have hgr : ∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b Y → ORDERS_2.le L b (SETFAM_1.meet Y) := by
    intro b hbL hbY
    refine (YELLOW_1.InclPoset_le).mpr ⟨hbL, hM_mem, fun z hzb => ?_⟩
    exact (SETFAM_1.def1 hYne).mpr fun F hFY =>
      ((YELLOW_1.InclPoset_le).mp (hbY F (hY F hFY) hFY)).2.2 z hzb
  have hP := YELLOW_1.InclPoset_poset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have hex : YELLOW_0.exInfOf Y L :=
    ⟨SETFAM_1.meet Y, hM_mem, hle, hgr,
      fun a' ha' hle' hgr' => hP.2.2 _ _ ha' hM_mem (hgr a' ha' hle') (hgr' _ hM_mem hle)⟩
  exact ⟨hex, ((YELLOW_0.def10 hex).2.2.2 _ hM_mem hle hgr).symm⟩

/-- `WAYBEL16:11` (`Th11`) — `bool X` is a filter of `BoolePoset X`. -/
theorem th11 (X : TarskiSet.{u}) :
    WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) (ZFMISC_1.bool X) := by
  have hne : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := by
    have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 _ _).mpr (fun _ hw => False.elim ((XBOOLE_0.empty_iff _).mp hw))
    intro h; rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0
  refine ⟨fun _ h => h, hne, fun x y _ hy _ _ => hy, fun x y hx hy _ _ => ?_⟩
  have hxy : x ∩ y ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 _ _).mpr (fun w hw => ((ZFMISC_1.def1 _ _).mp hx) w ((XBOOLE_0.def4 _ _ _).mp hw).1)
  exact ⟨x ∩ y, hxy, hxy, (YELLOW_1.th2 hxy hx).mpr (fun w hw => ((XBOOLE_0.def4 _ _ _).mp hw).1),
    (YELLOW_1.th2 hxy hy).mpr (fun w hw => ((XBOOLE_0.def4 _ _ _).mp hw).2)⟩

/-- `WAYBEL16:12` (`Th12`) — `{X}` is a filter of `BoolePoset X`. -/
theorem th12 (X : TarskiSet.{u}) :
    WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) (TARSKI.singleton X) := by
  have hne : TARSKI.singleton X ≠ (∅ : TarskiSet.{u}) := by
    have h0 : X ∈ TARSKI.singleton X := (TARSKI.def1 _ _).mpr rfl
    intro h; rw [h] at h0; exact (XBOOLE_0.empty_iff _).mp h0
  refine ⟨fun z hz => by rw [(TARSKI.def1 X z).mp hz]; exact (ZFMISC_1.def1 _ _).mpr (fun _ h => h),
    hne, fun x y _ hy hxS hxy => ?_, fun x y _ _ hxS hyS => ?_⟩
  · rw [(TARSKI.def1 X x).mp hxS] at hxy
    have hXy : X ⊆ y := (YELLOW_1.th2 ((ZFMISC_1.def1 _ _).mpr (fun _ h => h)) hy).mp hxy
    have hyX : y ⊆ X := (ZFMISC_1.def1 _ _).mp hy
    exact (TARSKI.def1 X y).mpr (XBOOLE_0.def10.mpr ⟨hyX, hXy⟩)
  · rw [(TARSKI.def1 X x).mp hxS, (TARSKI.def1 X y).mp hyS]
    have hX : X ∈ (YELLOW_1.BoolePoset X).carrier := (ZFMISC_1.def1 _ _).mpr (fun _ h => h)
    exact ⟨X, hX, (TARSKI.def1 _ _).mpr rfl, (YELLOW_1.th2 hX hX).mpr (fun _ h => h),
      (YELLOW_1.th2 hX hX).mpr (fun _ h => h)⟩

/-- `WAYBEL16:13` (unlabeled `Th13`) — `InclPoset (Filt (BoolePoset X))` is upper-bounded. -/
theorem th13 (X : TarskiSet.{u}) :
    YELLOW_0.isUpperBounded (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) := by
  let L := YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have htop : ZFMISC_1.bool X ∈ L.carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => h), th11 X⟩
  refine ⟨ZFMISC_1.bool X, htop, fun F hFL _ => ?_⟩
  have hFsub : F ⊆ ZFMISC_1.bool X := (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp hFL).1
  exact (YELLOW_1.InclPoset_le).mpr ⟨hFL, htop, hFsub⟩

/-- `WAYBEL16:14` (unlabeled `Th14`) — `InclPoset (Filt (BoolePoset X))` is lower-bounded. -/
theorem th14 (X : TarskiSet.{u}) :
    YELLOW_0.isLowerBounded (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) := by
  let L := YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have hbot : TARSKI.singleton X ∈ L.carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun z hz => by
      rw [(TARSKI.def1 X z).mp hz]; exact (ZFMISC_1.def1 _ _).mpr (fun _ h => h)), th12 X⟩
  refine ⟨TARSKI.singleton X, hbot, fun F hFL _ => ?_⟩
  refine (YELLOW_1.InclPoset_le).mpr ⟨hbot, hFL, fun z hz => ?_⟩
  rw [(TARSKI.def1 X z).mp hz]
  have hF := ((AXIOMS.sep_iff _ _ _).mp hFL).2
  have hFb : F ⊆ ZFMISC_1.bool X := (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp hFL).1
  obtain ⟨w, hwF⟩ := XBOOLE_0.th7 hF.2.1
  have hXmem : X ∈ (YELLOW_1.BoolePoset X).carrier := (ZFMISC_1.def1 _ _).mpr (fun _ h => h)
  exact hF.2.2.1 w X (hFb w hwF) hXmem hwF ((YELLOW_1.th2 (hFb w hwF) hXmem).mpr ((ZFMISC_1.def1 _ _).mp (hFb w hwF)))

/-- `WAYBEL16:15` (unlabeled `Th15`) — `Top (InclPoset (Filt (BoolePoset X))) = bool X`. -/
theorem th15 (X : TarskiSet.{u}) :
    YELLOW_0.Top (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) = ZFMISC_1.bool X := by
  let L := YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have hP := YELLOW_1.InclPoset_poset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have htop : ZFMISC_1.bool X ∈ L.carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => h), th11 X⟩
  have hle : LATTICE3.isLEThan L (ZFMISC_1.bool X) (∅ : TarskiSet.{u}) :=
    fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)
  have hgr : ∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b (∅ : TarskiSet.{u}) → ORDERS_2.le L b (ZFMISC_1.bool X) :=
    fun b hbL _ => (YELLOW_1.InclPoset_le).mpr ⟨hbL, htop, (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp hbL).1⟩
  exact ((YELLOW_0.def10 (YELLOW_0.th43 (th13 X) hP.2.2).1).2.2.2 _ htop hle hgr).symm

/-- `WAYBEL16:16` (unlabeled `Th16`) — `Bottom (InclPoset (Filt (BoolePoset X))) = {X}`. -/
theorem th16 (X : TarskiSet.{u}) :
    YELLOW_0.Bottom (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) = TARSKI.singleton X := by
  let L := YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have hP := YELLOW_1.InclPoset_poset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))
  have hbot : TARSKI.singleton X ∈ L.carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun z hz => by
      rw [(TARSKI.def1 X z).mp hz]; exact (ZFMISC_1.def1 _ _).mpr (fun _ h => h)), th12 X⟩
  have hge : LATTICE3.isSetLEThan L (∅ : TarskiSet.{u}) (TARSKI.singleton X) :=
    fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)
  have hle : ∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L (∅ : TarskiSet.{u}) b → ORDERS_2.le L (TARSKI.singleton X) b := by
    intro b hbL _
    refine (YELLOW_1.InclPoset_le).mpr ⟨hbot, hbL, fun z hz => ?_⟩
    rw [(TARSKI.def1 X z).mp hz]
    have hF := ((AXIOMS.sep_iff _ _ _).mp hbL).2
    have hFb : b ⊆ ZFMISC_1.bool X := (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp hbL).1
    obtain ⟨w, hwF⟩ := XBOOLE_0.th7 hF.2.1
    have hXmem : X ∈ (YELLOW_1.BoolePoset X).carrier := (ZFMISC_1.def1 _ _).mpr (fun _ h => h)
    exact hF.2.2.1 w X (hFb w hwF) hXmem hwF ((YELLOW_1.th2 (hFb w hwF) hXmem).mpr ((ZFMISC_1.def1 _ _).mp (hFb w hwF)))
  exact ((YELLOW_0.def9 (YELLOW_0.th42 (th14 X) hP.2.2).1).2.2.2 _ hbot hge hle).symm

/-- `WAYBEL16:17` (unlabeled `Th17`) — in `InclPoset X`, if `Y` is a non-empty subset with
a supremum, then `union Y ⊆ sup Y`. -/
theorem th17 {X Y : TarskiSet.{u}}
    (hY : Y ⊆ (YELLOW_1.InclPoset X).carrier)
    (hex : YELLOW_0.exSupOf Y (YELLOW_1.InclPoset X)) :
    TARSKI.union Y ⊆ YELLOW_0.sup Y (YELLOW_1.InclPoset X) := by
  intro z hz
  obtain ⟨A, hzA, hAY⟩ := (TARSKI.def4 Y z).mp hz
  have hle : ORDERS_2.le (YELLOW_1.InclPoset X) A (YELLOW_0.sup Y (YELLOW_1.InclPoset X)) :=
    (YELLOW_0.def9 hex).2.1 A (hY A hAY) hAY
  exact ((YELLOW_1.InclPoset_le).mp hle).2.2 z hzA

/-- `WAYBEL16:18` (`Th18`) — for an upper-bounded semilattice `L`,
`InclPoset (Filt L)` is complete. -/
theorem th18 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    (hub : YELLOW_0.isUpperBounded L) :
    LATTICE3.isCompletePoset (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) := by
  have hLne : ¬ STRUCT_0.isEmpty (YELLOW_1.InclPoset (WAYBEL_0.Filt L)).toOneSorted :=
    Filt_nonempty hP hub
  apply YELLOW_2.th25 hLne
  intro X
  apply (YELLOW_2.th26 hLne _ X).1
  intro A hA
  by_cases hAne : A = (∅ : TarskiSet.{u})
  · subst hAne
    have hP_F := YELLOW_1.InclPoset_poset (WAYBEL_0.Filt L)
    have hL_in_F : L.carrier ∈ WAYBEL_0.Filt L := by
      unfold WAYBEL_0.Filt
      rw [AXIOMS.sep_iff, ZFMISC_1.def1]
      have hneL : L.carrier ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨t, ht, _⟩ := hub
        intro h0; rw [h0] at ht; exact (XBOOLE_0.empty_iff _).mp ht
      refine ⟨fun _ h => h, fun _ h => h, hneL, fun _ _ _ hy _ _ => hy, fun x y hx hy _ _ => ?_⟩
      have hm := LATTICE3.posetMeet_spec hI hx hy
      exact ⟨LATTICE3.posetMeet L x y, hm.1, hm.1, hm.2.1, hm.2.2.1⟩
    have hub_F : YELLOW_0.isUpperBounded (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) :=
      ⟨L.carrier, hL_in_F, fun F hFL _ =>
        (YELLOW_1.InclPoset_le).mpr ⟨hFL, hL_in_F, (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp hFL).1⟩⟩
    exact (YELLOW_0.th43 hub_F hP_F.2.2).1
  · have hfilt : ∀ F, F ∈ A → WAYBEL_0.isFilter L F := fun F hFA =>
      ((AXIOMS.sep_iff _ _ _).mp (hA F hFA)).2
    have htop : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hub hP.2.2).1).1
    have htop_in : ∀ F, F ∈ A → YELLOW_0.Top L ∈ F := fun F hFA => by
      have hF := hfilt F hFA
      obtain ⟨z, hzF⟩ := XBOOLE_0.th7 hF.2.1
      exact hF.2.2.1 z (YELLOW_0.Top L) (hF.1 z hzF) htop hzF (YELLOW_0.th45 hub hP.2.2 (hF.1 z hzF))
    have hM_sub : SETFAM_1.meet A ⊆ L.carrier := by
      obtain ⟨F0, hF0⟩ := XBOOLE_0.th7 hAne
      intro z hz
      have hF0b : F0 ⊆ L.carrier := (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp (hA F0 hF0)).1
      exact hF0b z ((SETFAM_1.def1 hAne).mp hz F0 hF0)
    have hM_filt : WAYBEL_0.isFilter L (SETFAM_1.meet A) := by
      have hneM : SETFAM_1.meet A ≠ (∅ : TarskiSet.{u}) := by
        have htM : YELLOW_0.Top L ∈ SETFAM_1.meet A := (SETFAM_1.def1 hAne).mpr htop_in
        intro h0; rw [h0] at htM; exact (XBOOLE_0.empty_iff _).mp htM
      refine ⟨hM_sub, hneM, fun x y hx hy hxM hxy =>
        (SETFAM_1.def1 hAne).mpr fun F hFA =>
          (hfilt F hFA).2.2.1 x y hx hy ((SETFAM_1.def1 hAne).mp hxM F hFA) hxy,
        fun x y hx hy hxM hyM => ?_⟩
      have hm := LATTICE3.posetMeet_spec hI hx hy
      refine ⟨LATTICE3.posetMeet L x y, hm.1, (SETFAM_1.def1 hAne).mpr fun F hFA => ?_, hm.2.1, hm.2.2.1⟩
      have hxF := (SETFAM_1.def1 hAne).mp hxM F hFA
      have hyF := (SETFAM_1.def1 hAne).mp hyM F hFA
      obtain ⟨z, hzL, hzF, hzx, hzy⟩ := (hfilt F hFA).2.2.2 x y hx hy hxF hyF
      exact (hfilt F hFA).2.2.1 z _ hzL hm.1 hzF (hm.2.2.2 z hzL hzx hzy)
    have hM_mem : SETFAM_1.meet A ∈ (YELLOW_1.InclPoset (WAYBEL_0.Filt L)).carrier :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hM_sub, hM_filt⟩
    have hle : LATTICE3.isLEThan (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) (SETFAM_1.meet A) A :=
      fun F hFL hFA => (YELLOW_1.InclPoset_le).mpr ⟨hM_mem, hFL, SETFAM_1.th3 hFA⟩
    have hgr : ∀ b, b ∈ (YELLOW_1.InclPoset (WAYBEL_0.Filt L)).carrier →
        LATTICE3.isLEThan (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) b A →
        ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) b (SETFAM_1.meet A) := fun b hbL hbA =>
      (YELLOW_1.InclPoset_le).mpr ⟨hbL, hM_mem, fun z hzb =>
        (SETFAM_1.def1 hAne).mpr fun F hFA =>
          ((YELLOW_1.InclPoset_le).mp (hbA F (hA F hFA) hFA)).2.2 z hzb⟩
    have hP_F := YELLOW_1.InclPoset_poset (WAYBEL_0.Filt L)
    exact ⟨SETFAM_1.meet A, hM_mem, hle, hgr,
      fun a' ha' hle' hgr' => hP_F.2.2 _ _ ha' hM_mem (hgr a' ha' hle') (hgr' _ hM_mem hle)⟩

/-- Cluster registration: for an upper-bounded semilattice `L`, `InclPoset (Filt L)` is complete. -/
theorem InclPoset_Filt_complete {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    (hub : YELLOW_0.isUpperBounded L) :
    LATTICE3.isCompletePoset (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) :=
  th18 hP hI hub

-- =========================================================================
-- Section 3: Completely-Irreducible Elements (Def3–Def4, Th19–Th36)
-- =========================================================================

/-- Helper: `ex_min_of X L` (existence of a minimum element of `X` in `L`). -/
def exMinOf (X : TarskiSet.{u}) (L : RelStr.{u}) : Prop :=
  ∃ m, m ∈ X ∧ m ∈ L.carrier ∧ LATTICE3.isLEThan L m X

/-- `WAYBEL16:def 3` (`Def3`) — attribute `p is completely-irreducible`:
`(uparrow p) \ {p}` has a minimum element in `L`. -/
def isCompletelyIrreducible (L : RelStr.{u}) (p : TarskiSet.{u}) : Prop :=
  exMinOf (WAYBEL_0.uparrowPt L p \ TARSKI.singleton p) L

/-- Helper: if `exMinOf X L` in an antisymmetric `L`, then `exInfOf X L` and `inf X L ∈ X`. -/
private theorem exMinOf_exInfOf {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    {X : TarskiSet.{u}} (hmin : exMinOf X L) :
    YELLOW_0.exInfOf X L ∧ YELLOW_0.inf X L ∈ X := by
  obtain ⟨m, hmX, hmL, hle⟩ := hmin
  have hex : YELLOW_0.exInfOf X L :=
    ⟨m, hmL, hle, fun b hb hble => hble m hmL hmX,
      fun a' ha' hle' hgr' => ha a' m ha' hmL (hle' m hmL hmX) (hgr' m hmL hle)⟩
  have heq : YELLOW_0.inf X L = m :=
    ((YELLOW_0.def10 hex).2.2.2 m hmL hle (fun b hb hble => hble m hmL hmX)).symm
  exact ⟨hex, heq ▸ hmX⟩

/-- `WAYBEL16:19` (`Th19`) — if `p` is completely-irreducible (in an antisymmetric `L`),
then `inf ((uparrow p) \ {p}) ≠ p`. -/
theorem th19 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    {p : TarskiSet.{u}} (hci : isCompletelyIrreducible L p) :
    YELLOW_0.inf (WAYBEL_0.uparrowPt L p \ TARSKI.singleton p) L ≠ p := by
  have hmem := (exMinOf_exInfOf ha hci).2
  intro hEq
  rw [hEq] at hmem
  exact ((XBOOLE_0.def5 _ _ _).mp hmem).2 ((TARSKI.def1 p p).mpr rfl)

/-- `WAYBEL16:def 4` (`Def4`) — `Irr L`, the set of completely-irreducible elements of `L`. -/
noncomputable def Irr (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun x => isCompletelyIrreducible L x)

theorem def4 (L : RelStr.{u}) (x : TarskiSet.{u}) :
    x ∈ Irr L ↔ x ∈ L.carrier ∧ isCompletelyIrreducible L x :=
  AXIOMS.sep_iff L.carrier _ x

theorem Irr_sub (L : RelStr.{u}) : Irr L ⊆ L.carrier :=
  fun x hx => ((def4 L x).mp hx).1

/-- `WAYBEL16:20` (`Th20`, Theorem 4.19 (i)) — in a poset `L`, `p` is completely-irreducible
iff there exists `q ∈ L` with `p < q`, `∀ s, p < s → q ≤ s`, and `uparrow p = {p} ∪ uparrow q`. -/
theorem th20 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    isCompletelyIrreducible L p ↔
      ∃ q, q ∈ L.carrier ∧ ORDERS_2.lt L p q ∧
        (∀ s, s ∈ L.carrier → ORDERS_2.lt L p s → ORDERS_2.le L q s) ∧
        WAYBEL_0.uparrowPt L p = TARSKI.singleton p ∪ WAYBEL_0.uparrowPt L q := by
  constructor
  · rintro ⟨q, hqX, hqL, hqle⟩
    have ⟨hqup, hqne⟩ := (XBOOLE_0.def5 _ _ _).mp hqX
    have hpq : ORDERS_2.lt L p q :=
      ⟨(WAYBEL_0.th18 hp hqL).mp hqup, fun hEq => hqne ((TARSKI.def1 p q).mpr hEq.symm)⟩
    have hleast : ∀ s, s ∈ L.carrier → ORDERS_2.lt L p s → ORDERS_2.le L q s := fun s hs hps =>
      hqle s hs ((XBOOLE_0.def5 _ _ _).mpr ⟨(WAYBEL_0.th18 hp hs).mpr hps.1,
        fun h => hps.2 ((TARSKI.def1 p s).mp h).symm⟩)
    have hup : WAYBEL_0.uparrowPt L p = TARSKI.singleton p ∪ WAYBEL_0.uparrowPt L q := by
      apply TARSKI.th1; intro z
      rw [XBOOLE_0.def3, TARSKI.def1]
      constructor
      · intro hzp
        have hzL : z ∈ L.carrier := WAYBEL_0.uparrow_sub L _ z hzp
        by_cases hEq : z = p
        · exact Or.inl hEq
        · exact Or.inr ((WAYBEL_0.th18 hqL hzL).mpr (hleast z hzL ⟨(WAYBEL_0.th18 hp hzL).mp hzp, Ne.symm hEq⟩))
      · rintro (rfl | hzq)
        · exact (WAYBEL_0.th18 hp hp).mpr (hP.1 _ hp)
        · have hzL : z ∈ L.carrier := WAYBEL_0.uparrow_sub L _ z hzq
          exact (WAYBEL_0.th18 hp hzL).mpr (hP.2.1 p q z hp hqL hzL hpq.1 ((WAYBEL_0.th18 hqL hzL).mp hzq))
    exact ⟨q, hqL, hpq, hleast, hup⟩
  · rintro ⟨q, hqL, hpq, hleast, _⟩
    refine ⟨q, (XBOOLE_0.def5 _ _ _).mpr ⟨(WAYBEL_0.th18 hp hqL).mpr hpq.1,
      fun h => hpq.2 ((TARSKI.def1 p q).mp h).symm⟩, hqL, fun s hs hsX => ?_⟩
    have ⟨hsup, hsne⟩ := (XBOOLE_0.def5 _ _ _).mp hsX
    exact hleast s hs ⟨(WAYBEL_0.th18 hp hs).mp hsup, fun h => hsne ((TARSKI.def1 p s).mpr h.symm)⟩

/-- `WAYBEL16:21` (`Th21`, Theorem 4.19 (ii)) — in an upper-bounded poset `L`,
`Top L ∉ Irr L`. -/
theorem th21 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hub : YELLOW_0.isUpperBounded L) :
    YELLOW_0.Top L ∉ Irr L := by
  intro hmem
  have ⟨htop, hci⟩ := (def4 L _).mp hmem
  obtain ⟨q, hqL, hlt, _, _⟩ := (th20 hP htop).mp hci
  exact hlt.2 (hP.2.2 _ _ htop hqL hlt.1 (YELLOW_0.th45 hub hP.2.2 hqL))

/-- `WAYBEL16:22` (`Th22`, Theorem 4.19 (iii)) — in a semilattice `L`, `Irr L ⊆ IRR L`. -/
theorem th22 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L) :
    Irr L ⊆ WAYBEL_6.IRR L := by
  intro p hp
  have ⟨hpL, hci⟩ := (def4 L p).mp hp
  obtain ⟨q, hqL, hpq, hleast, _⟩ := (th20 hP hpL).mp hci
  refine (WAYBEL_6.mem_IRR L p).mpr ⟨hpL, fun x y hx hy heq => ?_⟩
  have hm := LATTICE3.posetMeet_spec hI hx hy
  have hpx : ORDERS_2.le L p x := heq ▸ hm.2.1
  have hpy : ORDERS_2.le L p y := heq ▸ hm.2.2.1
  exact Classical.byContradiction fun hnot => by
    have hnx : p ≠ x := fun h => hnot (Or.inl h.symm)
    have hny : p ≠ y := fun h => hnot (Or.inr h.symm)
    have hqx : ORDERS_2.le L q x := hleast x hx ⟨hpx, hnx⟩
    have hqy : ORDERS_2.le L q y := hleast y hy ⟨hpy, hny⟩
    have hqp : ORDERS_2.le L q p := heq ▸ hm.2.2.2 q hqL hqx hqy
    exact hpq.2 (hP.2.2 p q hpL hqL hpq.1 hqp)

/-- `WAYBEL16:23` (`Th23`) — in a semilattice `L`, every completely-irreducible element is irreducible. -/
theorem th23 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) (hci : isCompletelyIrreducible L x) :
    WAYBEL_6.isIrreducible L x :=
  ((WAYBEL_6.mem_IRR L x).mp (th22 hP hI x ((def4 L x).mpr ⟨hx, hci⟩))).2

/-- `WAYBEL16:24` (`Th24`) — in a poset `L`, if `x` is completely-irreducible, `exInfOf X L`,
and `x = inf X L`, then `x ∈ X`. -/
theorem th24 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {x X : TarskiSet.{u}} (hx : x ∈ L.carrier) (_hX : X ⊆ L.carrier)
    (hci : isCompletelyIrreducible L x) (hex : YELLOW_0.exInfOf X L)
    (heq : x = YELLOW_0.inf X L) :
    x ∈ X := by
  obtain ⟨q, hqL, hxq, hleast, _⟩ := (th20 hP hx).mp hci
  exact Classical.byContradiction fun hxnot => by
    have hqle : LATTICE3.isLEThan L q X := fun s hs hsX => by
      have hxs : ORDERS_2.le L x s := heq ▸ (YELLOW_0.def10 hex).2.1 s hs hsX
      have hne : x ≠ s := fun h => hxnot (h ▸ hsX)
      exact hleast s hs ⟨hxs, hne⟩
    have hqx : ORDERS_2.le L q x := heq ▸ (YELLOW_0.def10 hex).2.2.1 q hqL hqle
    exact hxq.2 (hP.2.2 x q hx hqL hxq.1 hqx)

/-- `WAYBEL16:25` (`Th25`, Remark 4.20) — in a poset `L`, every order-generating subset `X`
contains `Irr L`. -/
theorem th25 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hog : WAYBEL_6.isOrderGenerating L X) :
    Irr L ⊆ X := by
  intro x hx
  have ⟨hxL, hci⟩ := (def4 L x).mp hx
  have ⟨hex, heq⟩ := hog x hxL
  have hsub : WAYBEL_0.uparrowPt L x ∩ X ⊆ L.carrier :=
    fun z hz => hX z ((XBOOLE_0.def4 _ _ _).mp hz).2
  have hmem := th24 hP hxL hsub hci hex heq
  exact ((XBOOLE_0.def4 _ _ _).mp hmem).2

/-- `WAYBEL16:26` (`Th26`, Proposition 4.21 (i)) — in a complete lattice `L`, if `p` is maximal
in `L \ uparrow k` for some `k ∈ L`, then `p` is completely-irreducible. -/
theorem th26 {L : RelStr.{u}} (_hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {p k : TarskiSet.{u}} (hp : p ∈ L.carrier) (hk : k ∈ L.carrier)
    (hmax : WAYBEL_4.isMaximalIn L (L.carrier \ WAYBEL_0.uparrowPt L k) p) :
    isCompletelyIrreducible L p := by
  have heq : WAYBEL_0.uparrowPt L p \ TARSKI.singleton p =
      WAYBEL_0.uparrowPt L p ∩ WAYBEL_0.uparrowPt L k := th3 hp hk hmax
  have hj := LATTICE3.posetJoin_spec hS hp hk
  unfold isCompletelyIrreducible
  rw [heq]
  refine ⟨LATTICE3.posetJoin L p k,
    (XBOOLE_0.def4 _ _ _).mpr ⟨(WAYBEL_0.th18 hp hj.1).mpr hj.2.1, (WAYBEL_0.th18 hk hj.1).mpr hj.2.2.1⟩,
    hj.1, fun z hz hzmem => ?_⟩
  have ⟨hzp, hzk⟩ := (XBOOLE_0.def4 _ _ _).mp hzmem
  exact hj.2.2.2 z hz ((WAYBEL_0.th18 hp hz).mp hzp) ((WAYBEL_0.th18 hk hz).mp hzk)

/-- `WAYBEL16:27` (`Th27`) — if `p < q` is a cover (`∀ s, p < s → q ≤ s`) and `¬ u ≤ p`,
then `p ⊔ u = q ⊔ u`. -/
theorem th27 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {p q u : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hu : u ∈ L.carrier)
    (hpq : ORDERS_2.lt L p q)
    (hcov : ∀ s, s ∈ L.carrier → ORDERS_2.lt L p s → ORDERS_2.le L q s)
    (hnu : ¬ ORDERS_2.le L u p) :
    LATTICE3.posetJoin L p u = LATTICE3.posetJoin L q u := by
  have hpu := LATTICE3.posetJoin_spec hS hp hu
  have hqu := LATTICE3.posetJoin_spec hS hq hu
  have hne : p ≠ LATTICE3.posetJoin L p u := fun h => hnu (h ▸ hpu.2.2.1)
  have hqle : ORDERS_2.le L q (LATTICE3.posetJoin L p u) := hcov _ hpu.1 ⟨hpu.2.1, hne⟩
  have h1 : ORDERS_2.le L (LATTICE3.posetJoin L q u) (LATTICE3.posetJoin L p u) :=
    hqu.2.2.2 _ hpu.1 hqle hpu.2.2.1
  have h2 : ORDERS_2.le L (LATTICE3.posetJoin L p u) (LATTICE3.posetJoin L q u) :=
    hpu.2.2.2 _ hqu.1 (hP.2.1 p q _ hp hq hqu.1 hpq.1 hqu.2.1) hqu.2.2.1
  exact hP.2.2 _ _ hpu.1 hqu.1 h2 h1

/-- `WAYBEL16:28` (`Th28`) — in a distributive lattice `L`, if `p < q` is a cover and
`¬ u ≤ p`, then `¬ (u ⊓ q ≤ p)`. -/
theorem th28 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hdist : WAYBEL_1.isDistributive L)
    {p q u : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hu : u ∈ L.carrier)
    (hpq : ORDERS_2.lt L p q)
    (hcov : ∀ s, s ∈ L.carrier → ORDERS_2.lt L p s → ORDERS_2.le L q s)
    (hnu : ¬ ORDERS_2.le L u p) :
    ¬ ORDERS_2.le L (LATTICE3.posetMeet L u q) p := by
  have hP := hL.2.2
  have hm := LATTICE3.posetMeet_spec hL.1 hu hq
  have hj := LATTICE3.posetJoin_spec hL.2.1 hp hu
  have hqu := LATTICE3.posetJoin_spec hL.2.1 hq hu
  intro hle
  have h1 : LATTICE3.posetJoin L p (LATTICE3.posetMeet L u q) = p :=
    ((YELLOW_0.th24 hP.2.2 hP.1 hL.2.1 hp hm.1).mpr hle).symm
  have h2 : LATTICE3.posetJoin L p (LATTICE3.posetMeet L u q) =
      LATTICE3.posetMeet L (LATTICE3.posetJoin L p u) (LATTICE3.posetJoin L p q) :=
    (WAYBEL_1.th5 hL).mp hdist p u q hp hu hq
  have hpq_j : LATTICE3.posetJoin L p q = q := by
    have hqp := LATTICE3.posetJoin_spec hL.2.1 hp hq
    exact hP.2.2 _ q hqp.1 hq (hqp.2.2.2 q hq hpq.1 (hP.1 q hq)) hqp.2.2.1
  have hpu_eq : LATTICE3.posetJoin L p u = LATTICE3.posetJoin L q u :=
    th27 hP hL.2.1 hp hq hu hpq hcov hnu
  have hmq : LATTICE3.posetMeet L (LATTICE3.posetJoin L q u) q = q := by
    have hmm := LATTICE3.posetMeet_spec hL.1 hqu.1 hq
    exact hP.2.2 _ q hmm.1 hq hmm.2.2.1 (hmm.2.2.2 q hq hqu.2.1 (hP.1 q hq))
  rw [hpu_eq, hpq_j, hmq] at h2
  exact hpq.2 (h1.symm.trans h2)

/-- `WAYBEL16:29` (`Th29`) — in a distributive complete lattice `L` with `L opp`
meet-continuous, if `p` is completely-irreducible, then `L \ downarrow p` is an open filter of `L`. -/
theorem th29 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hdist : WAYBEL_1.isDistributive L)
    (hmc : WAYBEL_2.isMeetContinuous (YELLOW_7.opp L))
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hci : isCompletelyIrreducible L p) :
    WAYBEL_0.isFilter L (L.carrier \ WAYBEL_0.downarrowPt L p) ∧
    WAYBEL_6.isOpen L (L.carrier \ WAYBEL_0.downarrowPt L p) := by
  have hP := hL.2.2
  have hub : YELLOW_0.isUpperBounded L := by
    obtain ⟨t, ht, hge, _⟩ := hC L.carrier
    exact ⟨t, ht, hge⟩
  obtain ⟨q, hqL, hpq, hcov, _⟩ := (th20 hP hp).mp hci
  have hpr : WAYBEL_6.isPrime L p := (WAYBEL_6.th27 hL hdist hp).mpr (th23 hP hL.1 hp hci)
  have hneTop : p ≠ YELLOW_0.Top L := fun hEq =>
    th21 hP hub (hEq ▸ (def4 L p).mpr ⟨hp, hci⟩)
  have hVfilt : WAYBEL_0.isFilter L (L.carrier \ WAYBEL_0.downarrowPt L p) :=
    (WAYBEL_6.th26 hL hub hp hneTop).mp hpr
  let V := L.carrier \ WAYBEL_0.downarrowPt L p
  let F := AXIOMS.sep L.carrier (fun z => ORDERS_2.le L z q ∧ ¬ ORDERS_2.le L z p)
  have hFsub : F ⊆ L.carrier := fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
  have hqF : q ∈ F := (AXIOMS.sep_iff _ _ _).mpr ⟨hqL, hP.1 q hqL, fun h => hpq.2 (hP.2.2 p q hp hqL hpq.1 h)⟩
  have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hqF)
  have hFfilt : WAYBEL_0.isFiltered L F := by
    intro x y hx hy hxF hyF
    have ⟨_, hxq, hnxp⟩ := (AXIOMS.sep_iff _ _ _).mp hxF
    have ⟨_, hyq, hnyp⟩ := (AXIOMS.sep_iff _ _ _).mp hyF
    have hm := LATTICE3.posetMeet_spec hL.1 hx hy
    have hmq : ORDERS_2.le L (LATTICE3.posetMeet L x y) q :=
      hP.2.1 _ x q hm.1 hx hqL hm.2.1 hxq
    have hnmp : ¬ ORDERS_2.le L (LATTICE3.posetMeet L x y) p := fun hle =>
      (hpr x y hx hy hle).elim hnxp hnyp
    exact ⟨LATTICE3.posetMeet L x y, hm.1, (AXIOMS.sep_iff _ _ _).mpr ⟨hm.1, hmq, hnmp⟩, hm.2.1, hm.2.2.1⟩
  let y := YELLOW_0.inf F L
  have hexF := (YELLOW_0.th17 hC hP.2.2 F).2
  have hyL : y ∈ L.carrier := (YELLOW_0.def10 hexF).1
  have hyleF : LATTICE3.isLEThan L y F := (YELLOW_0.def10 hexF).2.1
  have hnyp : ¬ ORDERS_2.le L y p := by
    intro hyp
    have hFdir_opp : WAYBEL_0.isDirected (YELLOW_7.opp L) F := (YELLOW_7.th27 (L := L)).mpr hFfilt
    have hsupF_opp : YELLOW_0.sup F (YELLOW_7.opp L) = y :=
      (YELLOW_7.th13 (Or.inl hexF)).symm
    have hmc_eq := hmc.2 p F hp hFsub hFne hFdir_opp
    rw [hsupF_opp] at hmc_eq
    have hmeet_opp : LATTICE3.posetMeet (YELLOW_7.opp L) p y = LATTICE3.posetJoin L p y :=
      (YELLOW_7.th23 hP hL.2.1 hp hyL).symm
    rw [hmeet_opp] at hmc_eq
    have hpy_eq : LATTICE3.posetJoin L p y = p :=
      ((YELLOW_0.th24 hP.2.2 hP.1 hL.2.1 hp hyL).mpr hyp).symm
    rw [hpy_eq] at hmc_eq
    have hset_eq : YELLOW_4.subsetMeet (YELLOW_7.opp L) (TARSKI.singleton p) F =
        YELLOW_4.subsetJoin L (TARSKI.singleton p) F := (th5 hP hL.2.1 (TARSKI.singleton p) F).symm
    rw [hset_eq] at hmc_eq
    have hq_le_set : LATTICE3.isLEThan L q (YELLOW_4.subsetJoin L (TARSKI.singleton p) F) := by
      intro w hw hwmem
      obtain ⟨a, b, ha, hb, haS, hbF, rfl⟩ := (YELLOW_4.mem_subsetJoin_iff hL.2.1).mp hwmem
      rw [(TARSKI.def1 p a).mp haS]
      have ⟨_, hbq, hnbp⟩ := (AXIOMS.sep_iff _ _ _).mp hbF
      have hpb := LATTICE3.posetJoin_spec hL.2.1 hp hb
      have hne : p ≠ LATTICE3.posetJoin L p b := fun h => hnbp (h ▸ hpb.2.2.1)
      exact hcov _ hpb.1 ⟨hpb.2.1, hne⟩
    have hexJ := (YELLOW_0.th17 hC hP.2.2 (YELLOW_4.subsetJoin L (TARSKI.singleton p) F)).2
    have hinf_eq : YELLOW_0.inf (YELLOW_4.subsetJoin L (TARSKI.singleton p) F) L = p := by
      exact (YELLOW_7.th13 (Or.inl hexJ)).trans hmc_eq.symm
    have hqp : ORDERS_2.le L q p := hinf_eq ▸ (YELLOW_0.def10 hexJ).2.2.1 q hqL hq_le_set
    exact hpq.2 (hP.2.2 p q hp hqL hpq.1 hqp)
  have hyV : y ∈ V := (XBOOLE_0.def5 _ _ _).mpr ⟨hyL, fun h => hnyp ((WAYBEL_0.th17 hp hyL).mp h)⟩
  have hy_comp : WAYBEL_3.isCompact L y := by
    intro D hDL hDne hDdir hyD
    have hDnot_sub : ∃ d, d ∈ D ∧ ¬ ORDERS_2.le L d p := by
      apply Classical.byContradiction; intro hno
      have hDle : LATTICE3.isSetLEThan L D p := fun d _ hdD =>
        Classical.byContradiction fun hndp => hno ⟨d, hdD, hndp⟩
      have hexD := (YELLOW_0.th17 hC hP.2.2 D).1
      have hsupD_le : ORDERS_2.le L (YELLOW_0.sup D L) p := (YELLOW_0.def9 hexD).2.2.1 p hp hDle
      exact hnyp (hP.2.1 y (YELLOW_0.sup D L) p hyL (YELLOW_0.def9 hexD).1 hp hyD hsupD_le)
    obtain ⟨d, hdD, hndp⟩ := hDnot_sub
    have hdL : d ∈ L.carrier := hDL d hdD
    have hm := LATTICE3.posetMeet_spec hL.1 hdL hqL
    have hdmF : LATTICE3.posetMeet L d q ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hm.1, hm.2.2.1, th28 hL hdist hp hqL hdL hpq hcov hndp⟩
    exact ⟨d, hdL, hdD, hP.2.1 y _ d hyL hm.1 hdL (hyleF _ hm.1 hdmF) hm.2.1⟩
  refine ⟨hVfilt, fun x hx hxV => ?_⟩
  have hnxp : ¬ ORDERS_2.le L x p := fun h => ((XBOOLE_0.def5 _ _ _).mp hxV).2 ((WAYBEL_0.th17 hp hx).mpr h)
  have hm := LATTICE3.posetMeet_spec hL.1 hx hqL
  have hxmF : LATTICE3.posetMeet L x q ∈ F :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨hm.1, hm.2.2.1, th28 hL hdist hp hqL hx hpq hcov hnxp⟩
  have hyx : ORDERS_2.le L y x := hP.2.1 y _ x hyL hm.1 hx (hyleF _ hm.1 hxmF) hm.2.1
  exact ⟨y, hyL, hyV, WAYBEL_3.th2 hP.2.1 hyL hyL hyL hx (hP.1 y hyL) hy_comp hyx⟩

/-- `WAYBEL16:30` (unlabeled `Th30`, Proposition 4.21 (ii)) — in a distributive complete lattice `L`
with `L opp` meet-continuous, if `p` is completely-irreducible, then there exists `k ∈ CompactSublatt L`
such that `p` is maximal in `L \ uparrow k`. -/
theorem th30 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hdist : WAYBEL_1.isDistributive L)
    (hmc : WAYBEL_2.isMeetContinuous (YELLOW_7.opp L))
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hci : isCompletelyIrreducible L p) :
    ∃ k, k ∈ (WAYBEL_8.CompactSublatt L).carrier ∧
      WAYBEL_4.isMaximalIn L (L.carrier \ WAYBEL_0.uparrowPt L k) p := by
  have hP := hL.2.2
  have ⟨hVfilt, hVopen⟩ := th29 hL hC hdist hmc hp hci
  let V := L.carrier \ WAYBEL_0.downarrowPt L p
  let k := YELLOW_0.inf V L
  have hexV := (YELLOW_0.th17 hC hP.2.2 V).2
  have hkL : k ∈ L.carrier := (YELLOW_0.def10 hexV).1
  have hkleV : LATTICE3.isLEThan L k V := (YELLOW_0.def10 hexV).2.1
  have hVdir_opp : WAYBEL_0.isDirected (YELLOW_7.opp L) V := (YELLOW_7.th27 (L := L)).mpr hVfilt.2.2.2
  have hmc_eq := hmc.2 p V hp hVfilt.1 hVfilt.2.1 hVdir_opp
  have hsupV_opp : YELLOW_0.sup V (YELLOW_7.opp L) = k := (YELLOW_7.th13 (Or.inl hexV)).symm
  rw [hsupV_opp, (YELLOW_7.th23 hP hL.2.1 hp hkL).symm,
      (th5 hP hL.2.1 (TARSKI.singleton p) V).symm] at hmc_eq
  have hexJ := (YELLOW_0.th17 hC hP.2.2 (YELLOW_4.subsetJoin L (TARSKI.singleton p) V)).2
  have hpk_eq : LATTICE3.posetJoin L p k = YELLOW_0.inf (YELLOW_4.subsetJoin L (TARSKI.singleton p) V) L :=
    hmc_eq.trans (YELLOW_7.th13 (Or.inl hexJ)).symm
  have hJsub : YELLOW_4.subsetJoin L (TARSKI.singleton p) V ⊆ WAYBEL_0.uparrowPt L p \ TARSKI.singleton p := by
    intro z hz
    obtain ⟨a, v, _, hv, haS, hvV, rfl⟩ := (YELLOW_4.mem_subsetJoin_iff hL.2.1).mp hz
    rw [(TARSKI.def1 p a).mp haS]
    have hj := LATTICE3.posetJoin_spec hL.2.1 hp hv
    have hnvp : ¬ ORDERS_2.le L v p := fun h => ((XBOOLE_0.def5 _ _ _).mp hvV).2 ((WAYBEL_0.th17 hp hv).mpr h)
    refine (XBOOLE_0.def5 _ _ _).mpr ⟨(WAYBEL_0.th18 hp hj.1).mpr hj.2.1, fun hEq => ?_⟩
    exact hnvp ((TARSKI.def1 p _).mp hEq ▸ hj.2.2.1)
  have hexU := (YELLOW_0.th17 hC hP.2.2 (WAYBEL_0.uparrowPt L p \ TARSKI.singleton p)).2
  have hinf_le : ORDERS_2.le L (YELLOW_0.inf (WAYBEL_0.uparrowPt L p \ TARSKI.singleton p) L)
      (LATTICE3.posetJoin L p k) := by
    rw [hpk_eq]
    exact (YELLOW_0.def10 hexJ).2.2.1 _ (YELLOW_0.def10 hexU).1
      (fun w hw hwJ => (YELLOW_0.def10 hexU).2.1 w hw (hJsub w hwJ))
  have hp_lt_inf : ORDERS_2.lt L p (YELLOW_0.inf (WAYBEL_0.uparrowPt L p \ TARSKI.singleton p) L) := by
    refine ⟨(YELLOW_0.def10 hexU).2.2.1 p hp (fun b hb hbU =>
      (WAYBEL_0.th18 hp hb).mp ((XBOOLE_0.def5 _ _ _).mp hbU).1),
      Ne.symm (th19 hP.2.2 hci)⟩
  have hnkp : ¬ ORDERS_2.le L k p := by
    intro hkp
    have hpkp : LATTICE3.posetJoin L p k = p := ((YELLOW_0.th24 hP.2.2 hP.1 hL.2.1 hp hkL).mpr hkp).symm
    rw [hpkp] at hinf_le
    exact hp_lt_inf.2 (hP.2.2 p _ hp (YELLOW_0.def10 hexU).1 hp_lt_inf.1 hinf_le)
  have hupk_eq : WAYBEL_0.uparrowPt L k = V := by
    apply TARSKI.th1; intro x
    constructor
    · intro hxk
      have hxL := WAYBEL_0.uparrow_sub L _ x hxk
      have hkx := (WAYBEL_0.th18 hkL hxL).mp hxk
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨hxL, fun hxp => hnkp (hP.2.1 k x p hkL hxL hp hkx ((WAYBEL_0.th17 hp hxL).mp hxp))⟩
    · intro hxV
      have hxL := ((XBOOLE_0.def5 _ _ _).mp hxV).1
      exact (WAYBEL_0.th18 hkL hxL).mpr (hkleV x hxL hxV)
  have hk_comp : WAYBEL_3.isCompact L k :=
    (WAYBEL_8.th2 hP hC hkL).mp (hupk_eq ▸ hVopen)
  refine ⟨k, WAYBEL_8.mem_CompactSublatt.mpr ⟨hkL, hk_comp⟩, ?_⟩
  refine (WAYBEL_4.th55).mpr ⟨(XBOOLE_0.def5 _ _ _).mpr ⟨hp, fun hpk => hnkp ((WAYBEL_0.th18 hkL hp).mp hpk)⟩, ?_⟩
  rintro ⟨y, hyL, hyC, hpy⟩
  have hynot : y ∉ WAYBEL_0.uparrowPt L k := ((XBOOLE_0.def5 _ _ _).mp hyC).2
  rw [hupk_eq] at hynot
  have hyp : ORDERS_2.le L y p := by
    apply Classical.byContradiction; intro hnyp
    exact hynot ((XBOOLE_0.def5 _ _ _).mpr ⟨hyL, fun h => hnyp ((WAYBEL_0.th17 hp hyL).mp h)⟩)
  exact hpy.2 (hP.2.2 p y hp hyL hpy.1 hyp)

/-- `WAYBEL16:31` (`Th31`, Theorem 4.22) — in a lower-bounded algebraic complete lattice `L`,
if `¬ y ≤ x`, then there exists a completely-irreducible `p ∈ L` with `x ≤ p` and `¬ y ≤ p`. -/
theorem th31 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (halg : WAYBEL_8.isAlgebraic L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hnyx : ¬ ORDERS_2.le L y x) :
    ∃ p, p ∈ L.carrier ∧ isCompletelyIrreducible L p ∧ ORDERS_2.le L x p ∧ ¬ ORDERS_2.le L y p := by
  have hP := hL.2.2
  have ⟨hcont, hinterp⟩ := (WAYBEL_8.th7 hL).mp halg
  have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
  obtain ⟨k1, hk1L, hk1y, hnk1x⟩ :=
    (WAYBEL_3.th24 hS hcont.2.1 hcont.1).mp hcont.2.2 y x hy hx hnyx
  obtain ⟨k, hkC, hk1k, hky⟩ := hinterp k1 y hk1L hy hk1y
  have ⟨hkL, hkcomp⟩ := WAYBEL_8.mem_CompactSublatt.mp hkC
  have hnkx : ¬ ORDERS_2.le L k x := fun hkx => hnk1x (hP.2.1 k1 k x hk1L hkL hx hk1k hkx)
  have hxnot : x ∉ WAYBEL_0.uparrowPt L k := fun h => hnkx ((WAYBEL_0.th18 hkL hx).mp h)
  have hupk_open : WAYBEL_6.isOpen L (WAYBEL_0.uparrowPt L k) :=
    (WAYBEL_8.th2 hP hC hkL).mpr hkcomp
  obtain ⟨p, hpL, hxp, hpmax⟩ :=
    WAYBEL_6.th9 hL hC (WAYBEL_0.uparrow_sub L _) (WAYBEL_0.uparrow_isUpper hP.2.1 _) hupk_open hx hxnot
  refine ⟨p, hpL, th26 hP hL.2.1 hpL hkL hpmax, hxp, fun hyp => ?_⟩
  have hpnot : p ∉ WAYBEL_0.uparrowPt L k := ((XBOOLE_0.def5 _ _ _).mp hpmax.1).2
  exact hpnot ((WAYBEL_0.th18 hkL hpL).mpr (hP.2.1 k y p hkL hy hpL hky hyp))

/-- `WAYBEL16:32` (`Th32`, Theorem 4.23 (i)) — in a lower-bounded algebraic complete lattice `L`,
`Irr L` is order-generating, and every order-generating subset `X` contains `Irr L`. -/
theorem th32 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (halg : WAYBEL_8.isAlgebraic L) :
    WAYBEL_6.isOrderGenerating L (Irr L) ∧
    ∀ X, X ⊆ L.carrier → WAYBEL_6.isOrderGenerating L X → Irr L ⊆ X := by
  have hP := hL.2.2
  refine ⟨fun x hx => ?_, fun X hX hog => th25 hP hX hog⟩
  have hex := (YELLOW_0.th17 hC hP.2.2 (WAYBEL_0.uparrowPt L x ∩ Irr L)).2
  refine ⟨hex, ?_⟩
  let y := YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ Irr L) L
  have hyL : y ∈ L.carrier := (YELLOW_0.def10 hex).1
  have hxy : ORDERS_2.le L x y :=
    (YELLOW_0.def10 hex).2.2.1 x hx (fun z hz hzmem =>
      (WAYBEL_0.th18 hx hz).mp ((XBOOLE_0.def4 _ _ _).mp hzmem).1)
  have hyx : ORDERS_2.le L y x := Classical.byContradiction fun hnyx => by
    obtain ⟨p, hpL, hpci, hxp, hnyp⟩ := th31 hL hC halg hx hyL hnyx
    have hp_mem : p ∈ WAYBEL_0.uparrowPt L x ∩ Irr L :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨(WAYBEL_0.th18 hx hpL).mpr hxp, (def4 L p).mpr ⟨hpL, hpci⟩⟩
    exact hnyp ((YELLOW_0.def10 hex).2.1 p hpL hp_mem)
  exact hP.2.2 x y hx hyL hxy hyx

/-- `WAYBEL16:33` (unlabeled `Th33`, Theorem 4.23 (ii)) — in a lower-bounded algebraic complete
lattice `L`, every `s ∈ L` satisfies `s = inf (uparrow s ∩ Irr L)`. -/
theorem th33 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (halg : WAYBEL_8.isAlgebraic L) {s : TarskiSet.{u}} (hs : s ∈ L.carrier) :
    s = YELLOW_0.inf (WAYBEL_0.uparrowPt L s ∩ Irr L) L :=
  ((th32 hL hC halg).1 s hs).2

/-- `WAYBEL16:34` (`Th34`) — in a complete poset `L`, if `p` is completely-irreducible and
`p = inf X L`, then `p ∈ X`. -/
theorem th34 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {X p : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hp : p ∈ L.carrier)
    (hci : isCompletelyIrreducible L p) (heq : p = YELLOW_0.inf X L) :
    p ∈ X :=
  th24 hP hp hX hci (YELLOW_0.th17 hC hP.2.2 X).2 heq

/-- `WAYBEL16:35` (`Th35`) — in a complete algebraic lattice `L`, every completely-irreducible
element `p` equals the infimum of `{ x ∈ uparrow p | ∃ k ∈ CompactSublatt L, x is_maximal_in L \ uparrow k }`. -/
theorem th35 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (halg : WAYBEL_8.isAlgebraic L) {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    p = YELLOW_0.inf
      (AXIOMS.sep L.carrier (fun x => x ∈ WAYBEL_0.uparrowPt L p ∧
        ∃ k, k ∈ (WAYBEL_8.CompactSublatt L).carrier ∧
          WAYBEL_4.isMaximalIn L (L.carrier \ WAYBEL_0.uparrowPt L k) x)) L := by
  have hP := hL.2.2
  have ⟨hcont, hinterp⟩ := (WAYBEL_8.th7 hL).mp halg
  have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
  let A := AXIOMS.sep L.carrier (fun x => x ∈ WAYBEL_0.uparrowPt L p ∧
    ∃ k, k ∈ (WAYBEL_8.CompactSublatt L).carrier ∧
      WAYBEL_4.isMaximalIn L (L.carrier \ WAYBEL_0.uparrowPt L k) x)
  have hex := (YELLOW_0.th17 hC hP.2.2 A).2
  let y := YELLOW_0.inf A L
  have hyL : y ∈ L.carrier := (YELLOW_0.def10 hex).1
  have hpy : ORDERS_2.le L p y :=
    (YELLOW_0.def10 hex).2.2.1 p hp (fun x hx hxA =>
      (WAYBEL_0.th18 hp hx).mp ((AXIOMS.sep_iff _ _ _).mp hxA).2.1)
  have hyp : ORDERS_2.le L y p := Classical.byContradiction fun hnyp => by
    obtain ⟨k1, hk1L, hk1y, hnk1p⟩ :=
      (WAYBEL_3.th24 hS hcont.2.1 hcont.1).mp hcont.2.2 y p hyL hp hnyp
    obtain ⟨k, hkC, hk1k, hky⟩ := hinterp k1 y hk1L hyL hk1y
    have ⟨hkL, hkcomp⟩ := WAYBEL_8.mem_CompactSublatt.mp hkC
    have hnkp : ¬ ORDERS_2.le L k p := fun hkp => hnk1p (hP.2.1 k1 k p hk1L hkL hp hk1k hkp)
    have hpnot : p ∉ WAYBEL_0.uparrowPt L k := fun h => hnkp ((WAYBEL_0.th18 hkL hp).mp h)
    have hupk_open : WAYBEL_6.isOpen L (WAYBEL_0.uparrowPt L k) :=
      (WAYBEL_8.th2 hP hC hkL).mpr hkcomp
    obtain ⟨x, hxL, hpx, hxmax⟩ :=
      WAYBEL_6.th9 hL hC (WAYBEL_0.uparrow_sub L _) (WAYBEL_0.uparrow_isUpper hP.2.1 _) hupk_open hp hpnot
    have hxA : x ∈ A := (AXIOMS.sep_iff _ _ _).mpr ⟨hxL, (WAYBEL_0.th18 hp hxL).mpr hpx, k, hkC, hxmax⟩
    have hyx : ORDERS_2.le L y x := (YELLOW_0.def10 hex).2.1 x hxL hxA
    have hkx : ORDERS_2.le L k x := hP.2.1 k y x hkL hyL hxL hky hyx
    exact ((XBOOLE_0.def5 _ _ _).mp hxmax.1).2 ((WAYBEL_0.th18 hkL hxL).mpr hkx)
  exact hP.2.2 p y hp hyL hpy hyp

/-- `WAYBEL16:36` (unlabeled `Th36`, Corollary 4.24) — in a complete algebraic lattice `L`,
`p` is completely-irreducible iff there exists `k ∈ CompactSublatt L` such that
`p` is maximal in `L \ uparrow k`. -/
theorem th36 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (halg : WAYBEL_8.isAlgebraic L) {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    (∃ k, k ∈ (WAYBEL_8.CompactSublatt L).carrier ∧
      WAYBEL_4.isMaximalIn L (L.carrier \ WAYBEL_0.uparrowPt L k) p) ↔
    isCompletelyIrreducible L p := by
  constructor
  · rintro ⟨k, hkC, hmax⟩
    exact th26 hL.2.2 hL.2.1 hp (WAYBEL_8.mem_CompactSublatt.mp hkC).1 hmax
  · intro hci
    let A := AXIOMS.sep L.carrier (fun x => x ∈ WAYBEL_0.uparrowPt L p ∧
      ∃ k, k ∈ (WAYBEL_8.CompactSublatt L).carrier ∧
        WAYBEL_4.isMaximalIn L (L.carrier \ WAYBEL_0.uparrowPt L k) x)
    have hAsub : A ⊆ L.carrier := fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
    have hpA : p ∈ A := th34 hL.2.2 hC hAsub hp hci (th35 hL hC halg hp)
    exact ((AXIOMS.sep_iff _ _ _).mp hpA).2.2

end WAYBEL16
