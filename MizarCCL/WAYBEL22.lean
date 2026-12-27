module

public import MizarCCL.WAYBEL20
public import MizarCCL.WAYBEL16
public import MizarCCL.WAYBEL13
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_5
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_7
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_0
public import MizarCCL.LATTICE3
public import MizarCCL.ORDERS_3
public import MizarCCL.ORDERS_2
public import MizarCCL.CARD_3
public import MizarCCL.CARD_1
public import MizarCCL.WELLORD2
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_1
public import MizarCCL.RELAT_1
public import MizarCCL.SETFAM_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XBOOLE_1
public import MizarCCL.XBOOLE_0
public import MizarCCL.SUBSET_1
public import MizarCCL.TARSKI
public import MizarCCL.AXIOMS

/-!
# WAYBEL22: Representation Theorem for Free Continuous Lattices

1-to-1 Lean 4 translation of Mizar MML article `WAYBEL22`
(Piotr Rudnicki, 1998, *Representation Theorem for Free Continuous Lattices*).

Contains:
- Lemmas `lm1`–`lm2` (inf/sup of unions)
- Theorems `th1`–`th6` (directed sups of filters, composition & identity `CLHomomorphism`s,
  `InclPoset (Filt L)` as a `CLSubFrame` of `BoolePoset L.carrier`)
- Cluster registrations: `InclPoset (Filt L)` is continuous; elements of `InclPoset (Filt L)` are non-empty
- Definition `def1` (`isFreeGenSetOf`) and theorems `th7`–`th8`
- Definition `def2` (`FixedUltraFilters`) and theorems `th9`–`th11`
- Definition `def3` (`extensionToHom`), theorems `th12`–`th13`, cluster registrations
  (`directed-sups-preserving` and `infs-preserving` via the complete distributive law `WAYBEL_5.lm8`),
  and theorems `th14`–`th18` (including the Representation Theorem for Free Continuous Lattices).
-/

@[expose] public section

namespace WAYBEL22

open AXIOMS
open ORDERS_2

-- =========================================================================
-- Local helpers
-- =========================================================================

private theorem binter_eq_right {A B : TarskiSet.{u}} (h : A ⊆ B) : B ∩ A = A := by
  apply TARSKI.extensionality; intro x
  rw [XBOOLE_0.def4]
  exact ⟨fun hx => hx.2, fun hx => ⟨h x hx, hx⟩⟩

private theorem mem_Filt_iff {L : RelStr.{u}} {F : TarskiSet.{u}} :
    F ∈ WAYBEL_0.Filt L ↔ F ⊆ L.carrier ∧ WAYBEL_0.isFilter L F := by
  unfold WAYBEL_0.Filt
  rw [AXIOMS.sep_iff, ZFMISC_1.def1 _ _]

private theorem isPoset_opp {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) :
    ORDERS_2.isPoset (YELLOW_7.opp L) :=
  ⟨(YELLOW_7.th4 L).mp hP.1, (YELLOW_7.th6 L).mp hP.2.1, (YELLOW_7.th5 L).mp hP.2.2⟩

private theorem isLowerBounded_opp {L : RelStr.{u}} (hub : YELLOW_0.isUpperBounded L) :
    YELLOW_0.isLowerBounded (YELLOW_7.opp L) := by
  obtain ⟨t, ht, hge⟩ := hub
  exact ⟨t, ht, fun x hx _ => (YELLOW_7.th1).mpr (hge x hx hx)⟩

private theorem inf_empty_eq_Top {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L) :
    YELLOW_0.inf (∅ : TarskiSet.{u}) L = YELLOW_0.Top L := by
  have hub : YELLOW_0.isUpperBounded L := by
    obtain ⟨t, ht, hge, _⟩ := hc L.carrier
    exact ⟨t, ht, hge⟩
  have htop_ex := YELLOW_0.th43 hub hP.2.2
  have htop_mem : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 htop_ex.1).1
  have hinf_ex := (YELLOW_0.th17 hc hP.2.2 (∅ : TarskiSet.{u})).2
  have hinf_mem : YELLOW_0.inf (∅ : TarskiSet.{u}) L ∈ L.carrier := (YELLOW_0.def10 hinf_ex).1
  have hle1 : ORDERS_2.le L (YELLOW_0.inf (∅ : TarskiSet.{u}) L) (YELLOW_0.Top L) :=
    (YELLOW_0.def10 htop_ex.1).2.2.1 _ hinf_mem (fun x _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx))
  have hle2 : ORDERS_2.le L (YELLOW_0.Top L) (YELLOW_0.inf (∅ : TarskiSet.{u}) L) :=
    (YELLOW_0.def10 hinf_ex).2.2.1 _ htop_mem (fun x _ hx => False.elim ((XBOOLE_0.empty_iff _).mp hx))
  exact hP.2.2 _ _ hinf_mem htop_mem hle1 hle2

private theorem le_Top {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    ORDERS_2.le L x (YELLOW_0.Top L) := by
  have hub : YELLOW_0.isUpperBounded L := by
    obtain ⟨t, ht, hge, _⟩ := hc L.carrier
    exact ⟨t, ht, hge⟩
  have htop_ex := YELLOW_0.th43 hub hP.2.2
  exact (YELLOW_0.def10 htop_ex.1).2.2.1 x hx (fun _ _ h => False.elim ((XBOOLE_0.empty_iff _).mp h))

private theorem complete_withInfima {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) :
    LATTICE3.withInfima L := by
  refine ⟨hLne, fun x y hx hy => ?_⟩
  obtain ⟨z, hz, hlb, hgr⟩ := (YELLOW_0.th17 hc ha (TARSKI.upair x y)).2
  exact ⟨z, hz, hlb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hlb y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
    fun w hw hwx hwy => hgr.1 w hw (fun u _ hu => by
      rcases (TARSKI.def2 x y u).mp hu with rfl | rfl
      · exact hwx
      · exact hwy)⟩

private theorem complete_withSuprema {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) :
    LATTICE3.withSuprema L := by
  refine ⟨hLne, fun x y hx hy => ?_⟩
  obtain ⟨z, hz, hub, hle⟩ := (YELLOW_0.th17 hc ha (TARSKI.upair x y)).1
  exact ⟨z, hz, hub x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hub y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
    fun w hw hxw hyw => hle.1 w hw (fun u _ hu => by
      rcases (TARSKI.def2 x y u).mp hu with rfl | rfl
      · exact hxw
      · exact hyw)⟩

private theorem complete_isUpperBounded {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) :
    YELLOW_0.isUpperBounded L := by
  obtain ⟨t, ht, hge, _⟩ := hc L.carrier
  exact ⟨t, ht, hge⟩

private theorem comp_isFunctionOf {f g X Y Z : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hg : FUNCT_2.isFunctionOf g Y Z)
    (hYne : Y ≠ (∅ : TarskiSet.{u})) (hZne : Z ≠ (∅ : TarskiSet.{u})) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) X Z := by
  have hff := FUNCT_2.functionOf_isFunction hf
  have hgf := FUNCT_2.functionOf_isFunction hg
  have hdomf : RELAT_1.dom f = X := FUNCT_2.functionOf_dom_eq hf hYne
  have hdomg : RELAT_1.dom g = Y := FUNCT_2.functionOf_dom_eq hg hZne
  have hrngf : RELAT_1.rng f ⊆ Y := FUNCT_2.functionOf_rng_sub hf
  have hrngg : RELAT_1.rng g ⊆ Z := FUNCT_2.functionOf_rng_sub hg
  apply FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hff hgf)
  · apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hff.2, hdomf, hdomg]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hrngf _ ((FUNCT_1.def3 hff.2).mpr ⟨x, hdomf ▸ hx, rfl⟩)⟩⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_1.comp_isFunction hff hgf).2).mp hz
    have ⟨hxf, hfg⟩ := (FUNCT_1.th11 hff.2).mp hx
    rw [FUNCT_1.th13 hff.2 hgf.2 hxf]
    exact hrngg _ ((FUNCT_1.def3 hgf.2).mpr ⟨FUNCT_1.apply f x, hfg, rfl⟩)

-- =========================================================================
-- Section 1: Lemmas Lm1–Lm2 (inf/sup of unions in complete lattices)
-- =========================================================================

/-- `WAYBEL22:Lm1`: In a complete poset `L`, for `X ⊆ bool L.carrier`,
`inf (union X) L = inf { inf Y L | Y ∈ X } L`. -/
theorem lm1 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    {X : TarskiSet.{u}} (hX : X ⊆ ZFMISC_1.bool L.carrier) :
    YELLOW_0.inf (TARSKI.union X) L =
      YELLOW_0.inf (AXIOMS.sep L.carrier (fun z => ∃ Y, Y ∈ X ∧ z = YELLOW_0.inf Y L)) L := by
  have h := YELLOW_3.sch_InfofInfs hc hP (fun Y => Y ∈ X)
  have hF : AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun Y => Y ∈ X) = X := by
    apply TARSKI.extensionality; intro Y
    rw [AXIOMS.sep_iff]
    exact ⟨fun h => h.2, fun hY => ⟨hX Y hY, hY⟩⟩
  rw [hF] at h
  exact h.symm

/-- `WAYBEL22:Lm2`: In a complete poset `L`, for `X ⊆ bool L.carrier`,
`sup (union X) L = sup { sup Y L | Y ∈ X } L`. -/
theorem lm2 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    {X : TarskiSet.{u}} (hX : X ⊆ ZFMISC_1.bool L.carrier) :
    YELLOW_0.sup (TARSKI.union X) L =
      YELLOW_0.sup (AXIOMS.sep L.carrier (fun z => ∃ Y, Y ∈ X ∧ z = YELLOW_0.sup Y L)) L := by
  have h := YELLOW_3.sch_SupofSups hc hP (fun Y => Y ∈ X)
  have hF : AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun Y => Y ∈ X) = X := by
    apply TARSKI.extensionality; intro Y
    rw [AXIOMS.sep_iff]
    exact ⟨fun h => h.2, fun hY => ⟨hX Y hY, hY⟩⟩
  rw [hF] at h
  exact h.symm

-- =========================================================================
-- Section 2: Filters, CLHomomorphisms, and CLSubFrame (Th1–Th6, Clusters)
-- =========================================================================

/-- Helper: `InclPoset (Filt L)` equals `InclPoset (Ids (opp L))`. -/
private theorem inclPoset_Filt_eq_Ids_opp (L : RelStr.{u}) :
    YELLOW_1.InclPoset (WAYBEL_0.Filt L) = YELLOW_1.InclPoset (WAYBEL_0.Ids (YELLOW_7.opp L)) := by
  rw [WAYBEL16.th7]

/-- `WAYBEL22:1` (`Th1`): For a non-empty upper-bounded poset `L` with infima,
the supremum of a non-empty directed subset `F` of `InclPoset (Filt L)` is `union F`. -/
theorem th1 {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLinf : LATTICE3.withInfima L) (hLub : YELLOW_0.isUpperBounded L)
    {F : TarskiSet.{u}} (hFsub : F ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Filt L)).carrier)
    (hFne : F ≠ (∅ : TarskiSet.{u}))
    (hFdir : WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) F) :
    YELLOW_0.sup F (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) = TARSKI.union F := by
  have hopp_ne : ¬ STRUCT_0.isEmpty (YELLOW_7.opp L).toOneSorted := hLne
  have hopp_P : ORDERS_2.isPoset (YELLOW_7.opp L) := isPoset_opp hLP
  have hopp_sup : LATTICE3.withSuprema (YELLOW_7.opp L) := (YELLOW_7.th16 L).mp hLinf
  have hopp_lb : YELLOW_0.isLowerBounded (YELLOW_7.opp L) := isLowerBounded_opp hLub
  rw [inclPoset_Filt_eq_Ids_opp] at hFsub hFdir ⊢
  exact WAYBEL13.th9 hopp_ne hopp_P hopp_sup hopp_lb hFsub hFne hFdir

/-- `WAYBEL22:2` (`Th2`): The composition of two `CLHomomorphism`s is a `CLHomomorphism`. -/
theorem th2 {S T U : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hUne : U.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : WAYBEL16.isCLHomomorphism S T f) (hg : WAYBEL16.isCLHomomorphism T U g) :
    WAYBEL16.isCLHomomorphism S U (RELAT_1.comp f g) := by
  have hcomp_fo : FUNCT_2.isFunctionOf (RELAT_1.comp f g) S.carrier U.carrier :=
    comp_isFunctionOf hf.1 hg.1 hTne hUne
  have h_dsp : WAYBEL_0.isDirectedSupsPreserving S U (RELAT_1.comp f g) :=
    WAYBEL20.th28 hTne hUne hSP.1 hSP.2.2 hf.1 hg.1 hf.2.1 hg.2.1
  have h_infs : WAYBEL_0.isInfsPreserving S U (RELAT_1.comp f g) :=
    WAYBEL20.th25 hTne hUne hf.1 hg.1 hf.2.2 hg.2.2
  exact ⟨hcomp_fo, h_dsp, h_infs⟩

/-- `WAYBEL22:3` (`Th3`): `id L.carrier` is `infs-preserving`. -/
theorem th3 {L : RelStr.{u}} :
    WAYBEL_0.isInfsPreserving L L (RELAT_1.id L.carrier) := by
  intro X hX hex
  have hid_eq : RELAT_1.image (RELAT_1.id L.carrier) X = X := FUNCT_1.th92 hX
  rw [hid_eq]
  refine ⟨hex, ?_⟩
  have hinf_mem : YELLOW_0.inf X L ∈ L.carrier := (YELLOW_0.def10 hex).1
  exact (FUNCT_1.th18 hinf_mem).symm

/-- `WAYBEL22:4` (`Th4`): `id L.carrier` is `directed-sups-preserving`. -/
theorem th4 {L : RelStr.{u}} :
    WAYBEL_0.isDirectedSupsPreserving L L (RELAT_1.id L.carrier) := by
  intro X hX _ _ hex
  have hid_eq : RELAT_1.image (RELAT_1.id L.carrier) X = X := FUNCT_1.th92 hX
  rw [hid_eq]
  refine ⟨hex, ?_⟩
  have hsup_mem : YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 hex).1
  exact (FUNCT_1.th18 hsup_mem).symm

/-- `WAYBEL22:5` (`Th5`): `id L.carrier` is a `CLHomomorphism` from `L` to `L`. -/
theorem th5 {L : RelStr.{u}} :
    WAYBEL16.isCLHomomorphism L L (RELAT_1.id L.carrier) :=
  ⟨FUNCT_2.functionOf_of (FUNCT_1.id_isFunction L.carrier) (RELAT_1.th45.1) (fun _ h => by rwa [RELAT_1.th45.2] at h), th4, th3⟩

/-- `WAYBEL22:6` (`Th6`): For a non-empty upper-bounded poset `L` with infima,
`InclPoset (Filt L)` is a `CLSubFrame` of `BoolePoset L.carrier`. -/
theorem th6 {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLinf : LATTICE3.withInfima L) (hLub : YELLOW_0.isUpperBounded L) :
    WAYBEL_5.isCLSubFrame (YELLOW_1.BoolePoset L.carrier) (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) := by
  let S := YELLOW_1.InclPoset (WAYBEL_0.Filt L)
  let B := YELLOW_1.BoolePoset L.carrier
  have hB_car : B.carrier = ZFMISC_1.bool L.carrier := YELLOW_1.BoolePoset_carrier L.carrier
  have hsub_car : S.carrier ⊆ B.carrier := by
    intro F hF
    rw [hB_car, ZFMISC_1.def1 _ _]
    exact (mem_Filt_iff.mp hF).1
  have hsub_rel : YELLOW_0.isSubRelStr B S := by
    refine ⟨hsub_car, ?_⟩
    intro p hp
    obtain ⟨x, y, rfl⟩ := WELLORD2.RelIncl_isRelation _ p hp
    obtain ⟨hx, hy, hxy⟩ := (WELLORD2.RelIncl_char _ x y).mp hp
    exact (YELLOW_1.th2 (hsub_car x hx) (hsub_car y hy)).mpr hxy
  have hfull : YELLOW_0.isFull B S := by
    apply TARSKI.extensionality; intro p
    unfold WELLORD1.restrict2
    rw [XBOOLE_0.def4]
    constructor
    · intro hp
      obtain ⟨x, y, rfl⟩ := WELLORD2.RelIncl_isRelation _ p hp
      obtain ⟨hx, hy, hxy⟩ := (WELLORD2.RelIncl_char _ x y).mp hp
      exact ⟨(YELLOW_1.th2 (hsub_car x hx) (hsub_car y hy)).mpr hxy, (ZFMISC_1.th87).mpr ⟨hx, hy⟩⟩
    · rintro ⟨hpB, hpC⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpC
      have hxy : x ⊆ y := (YELLOW_1.th2 (hsub_car x hx) (hsub_car y hy)).mp hpB
      exact (YELLOW_1.InclPoset_le).mpr ⟨hx, hy, hxy⟩
  have hL_in_S : L.carrier ∈ S.carrier := mem_Filt_iff.mpr ⟨fun _ h => h, ⟨fun _ h => h, hLne,
    fun _ _ _ hb _ _ => hb,
    fun a b ha hb _ _ => by
      obtain ⟨c, hc, hca, hcb, _⟩ := hLinf.2 a b ha hb
      exact ⟨c, hc, hc, hca, hcb⟩⟩⟩
  have hS_ne : ¬ STRUCT_0.isEmpty S.toOneSorted := by
    intro hemp
    have := hL_in_S
    rw [hemp] at this
    exact (XBOOLE_0.empty_iff _).mp this
  have hS_P : ORDERS_2.isPoset S := YELLOW_1.InclPoset_poset _
  have hS_C : LATTICE3.isCompletePoset S := WAYBEL16.InclPoset_Filt_complete hLP hLinf hLub
  have hB_P : ORDERS_2.isPoset B := (YELLOW_1.BoolePoset_nonempty_poset L.carrier).2
  have hB_C : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete L.carrier
  have hdir_sups : WAYBEL_0.isDirectedSupsInheriting B S := by
    intro X hX hXdir hXne _
    have hX_B : X ⊆ B.carrier := fun F hF => hsub_car F (hX F hF)
    have hsupB : YELLOW_0.sup X B = TARSKI.union X := YELLOW_1.th21 hX_B
    have hsupS : YELLOW_0.sup X S = TARSKI.union X := th1 hLne hLP hLinf hLub hX hXne hXdir
    rw [hsupB, ← hsupS]
    exact (YELLOW_0.def9 (YELLOW_0.th17 hS_C hS_P.2.2 X).1).1
  have hinfs : YELLOW_0.isInfsInheriting B S := by
    intro X hX _
    have hX_B : X ⊆ B.carrier := fun F hF => hsub_car F (hX F hF)
    by_cases hXne : X = (∅ : TarskiSet.{u})
    · subst hXne
      have hinfB : YELLOW_0.inf (∅ : TarskiSet.{u}) B = L.carrier := by
        rw [inf_empty_eq_Top hB_C hB_P, YELLOW_1.th19 L.carrier]
      rw [hinfB]
      exact hL_in_S
    · have hinfB : YELLOW_0.inf X B = SETFAM_1.meet X := YELLOW_1.th20 hXne hX_B
      rw [hinfB]
      -- meet X is a filter of L since X is a non-empty family of filters of L
      obtain ⟨F0, hF0⟩ := XBOOLE_0.th7 hXne
      have hMsub : SETFAM_1.meet X ⊆ L.carrier := fun x hx =>
        (mem_Filt_iff.mp (hX F0 hF0)).1 x ((SETFAM_1.def1 hXne).mp hx F0 hF0)
      have hMne : SETFAM_1.meet X ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨t, ht, hge⟩ := hLub
        intro hemp
        have ht_in : t ∈ SETFAM_1.meet X := (SETFAM_1.def1 hXne).mpr fun F hF => by
          have hFf := (mem_Filt_iff.mp (hX F hF)).2
          obtain ⟨y, hy⟩ := XBOOLE_0.th7 hFf.2.1
          have hyL := hFf.1 y hy
          exact hFf.2.2.1 y t hyL ht hy (hge y hyL hyL)
        rw [hemp] at ht_in; exact (XBOOLE_0.empty_iff _).mp ht_in
      refine mem_Filt_iff.mpr ⟨hMsub, ⟨hMsub, hMne, ?_, ?_⟩⟩
      · intro a b ha hb haM hab
        exact (SETFAM_1.def1 hXne).mpr fun F hF =>
          (mem_Filt_iff.mp (hX F hF)).2.2.2.1 a b ha hb ((SETFAM_1.def1 hXne).mp haM F hF) hab
      · intro a b ha hb haM hbM
        obtain ⟨c, hc, hca, hcb, hmax⟩ := hLinf.2 a b ha hb
        refine ⟨c, hc, (SETFAM_1.def1 hXne).mpr fun F hF => ?_, hca, hcb⟩
        have hFf := (mem_Filt_iff.mp (hX F hF)).2
        obtain ⟨d, hd, hdF, hda, hdb⟩ := hFf.2.2.2 a b ha hb
          ((SETFAM_1.def1 hXne).mp haM F hF) ((SETFAM_1.def1 hXne).mp hbM F hF)
        exact hFf.2.2.1 d c hd hc hdF (hmax d hd hda hdb)
  exact ⟨hsub_rel, hfull, hS_ne, hinfs, hdir_sups⟩

/-- Cluster registration: for a non-empty upper-bounded poset `L` with infima,
`InclPoset (Filt L)` is continuous. -/
theorem reg_InclPoset_Filt_continuous {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLinf : LATTICE3.withInfima L) (hLub : YELLOW_0.isUpperBounded L) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) := by
  let B := YELLOW_1.BoolePoset L.carrier
  have hBne : ¬ STRUCT_0.isEmpty B.toOneSorted := (YELLOW_1.BoolePoset_nonempty_poset L.carrier).1
  have hBP : ORDERS_2.isPoset B := (YELLOW_1.BoolePoset_nonempty_poset L.carrier).2
  have hBC : LATTICE3.isCompletePoset B := YELLOW_1.BoolePoset_complete L.carrier
  have hBLat : WAYBEL_0.isLATTICE B :=
    ⟨complete_withInfima hBne hBC hBP.2.2, complete_withSuprema hBne hBC hBP.2.2, hBP⟩
  have hBalg : WAYBEL_8.isAlgebraic B := WAYBEL_8.th31 L.carrier
  have hBcont : WAYBEL_3.isContinuous B := ((WAYBEL_8.th7 hBLat).mp hBalg).1
  have hsub : WAYBEL_5.isCLSubFrame B (YELLOW_1.InclPoset (WAYBEL_0.Filt L)) :=
    th6 hLne hLP hLinf hLub
  exact (WAYBEL_5.thm27_ii hBne hBLat hBC hBcont hsub).2.2

/-- Cluster registration: every element of `InclPoset (Filt L)` is non-empty. -/
theorem reg_InclPoset_Filt_elem_nonempty {L : RelStr.{u}}
    {F : TarskiSet.{u}} (hF : F ∈ (YELLOW_1.InclPoset (WAYBEL_0.Filt L)).carrier) :
    F ≠ (∅ : TarskiSet.{u}) :=
  (mem_Filt_iff.mp hF).2.2.1

-- =========================================================================
-- Section 3: Free Generating Sets (Def1, Th7–Th8)
-- =========================================================================

/-- `WAYBEL22:def 1` (`Def1`): `A is_FreeGen_set_of S` means that for every continuous
complete non-empty poset `T` and every function `f : A → T.carrier`, there exists a unique
`CLHomomorphism h : S → T` whose restriction to `A` equals `f`. -/
def isFreeGenSetOf (S : RelStr.{u}) (A : TarskiSet.{u}) : Prop :=
  ∀ T : RelStr.{u},
    T.carrier ≠ (∅ : TarskiSet.{u}) → ORDERS_2.isPoset T →
    LATTICE3.isCompletePoset T → WAYBEL_3.isContinuous T →
    ∀ f : TarskiSet.{u}, FUNCT_2.isFunctionOf f A T.carrier →
      ∃ h : TarskiSet.{u},
        WAYBEL16.isCLHomomorphism S T h ∧
        RELAT_1.restrict h A = f ∧
        ∀ h' : TarskiSet.{u},
          WAYBEL16.isCLHomomorphism S T h' → RELAT_1.restrict h' A = f → h' = h

/-- `WAYBEL22:7` (`Th7`): Every free generating set of a continuous complete non-empty poset `S`
is a subset of `S.carrier`. -/
theorem th7 {S : RelStr.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSC : LATTICE3.isCompletePoset S) (hScont : WAYBEL_3.isContinuous S)
    {A : TarskiSet.{u}} (hA : isFreeGenSetOf S A) :
    A ⊆ S.carrier := by
  obtain ⟨s0, hs0⟩ := XBOOLE_0.th7 hSne
  let f := FUNCOP_1.mapsTo A s0
  have hf : FUNCT_2.isFunctionOf f A S.carrier :=
    FUNCOP_1.mapsTo_isFunctionOf_element hSne (Or.inr ⟨fun h => h ⟨s0, hs0⟩, hs0⟩)
  obtain ⟨h, hh, hres, _⟩ := hA S hSne hSP hSC hScont f hf
  have hdom_f : RELAT_1.dom f = A := FUNCT_2.functionOf_dom_eq hf hSne
  have hdom_h : RELAT_1.dom h = S.carrier := FUNCT_2.functionOf_dom_eq hh.1 hSne
  intro x hx
  have hx1 : x ∈ RELAT_1.dom (RELAT_1.restrict h A) := by rw [hres, hdom_f]; exact hx
  have hx2 : x ∈ RELAT_1.dom h ∩ A := by rwa [RELAT_1.th61] at hx1
  rw [← hdom_h]
  exact ((XBOOLE_0.def4 _ _ _).mp hx2).1

/-- `WAYBEL22:8` (`Th8`): If `A is_FreeGen_set_of S` and `h' : S → S` is a `CLHomomorphism`
with `h' | A = id A`, then `h' = id S.carrier`. -/
theorem th8 {S : RelStr.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hSP : ORDERS_2.isPoset S) (hSC : LATTICE3.isCompletePoset S) (hScont : WAYBEL_3.isContinuous S)
    {A : TarskiSet.{u}} (hA : isFreeGenSetOf S A)
    {h' : TarskiSet.{u}} (hh' : WAYBEL16.isCLHomomorphism S S h')
    (hres : RELAT_1.restrict h' A = RELAT_1.id A) :
    h' = RELAT_1.id S.carrier := by
  have hAsub : A ⊆ S.carrier := th7 hSne hSP hSC hScont hA
  have hid_res : RELAT_1.restrict (RELAT_1.id S.carrier) A = RELAT_1.id A := by
    apply FUNCT_1.th2
    · exact FUNCT_1.restrict_isFunction (FUNCT_1.id_isFunction S.carrier)
    · exact FUNCT_1.id_isFunction A
    · rw [RELAT_1.th61, RELAT_1.th45.1, RELAT_1.th45.1, binter_eq_right hAsub]
    · intro x hx
      rw [RELAT_1.th61, RELAT_1.th45.1, binter_eq_right hAsub] at hx
      rw [FUNCT_1.th49 (FUNCT_1.id_isFunction S.carrier).2 hx, FUNCT_1.th18 (hAsub x hx), FUNCT_1.th18 hx]
  have hf : FUNCT_2.isFunctionOf (RELAT_1.id A) A S.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction A) (RELAT_1.th45.1) (by rw [RELAT_1.th45.2]; exact hAsub)
  obtain ⟨h, _, _, huniq⟩ := hA S hSne hSP hSC hScont (RELAT_1.id A) hf
  rw [huniq h' hh' hres, ← huniq (RELAT_1.id S.carrier) th5 hid_res]

-- =========================================================================
-- Section 4: Fixed Ultrafilters (Def2, Th9–Th11)
-- =========================================================================

/-- `WAYBEL22:def 2` (`Def2`): `FixedUltraFilters X` is the family of principal filters
`uparrow {z}` in `BoolePoset X` for `z ∈ X`. -/
noncomputable def FixedUltraFilters (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (YELLOW_1.BoolePoset X).carrier)
    (fun F => ∃ z, z ∈ X ∧ F = WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z))

/-- Membership characterization of `FixedUltraFilters X`. -/
theorem mem_FixedUltraFilters {X F : TarskiSet.{u}} :
    F ∈ FixedUltraFilters X ↔
      ∃ z, z ∈ X ∧ F = WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z) := by
  unfold FixedUltraFilters
  rw [AXIOMS.sep_iff, ZFMISC_1.def1 _ _]
  constructor
  · exact fun h => h.2
  · rintro ⟨z, hz, rfl⟩
    exact ⟨WAYBEL_0.uparrow_sub _ _, z, hz, rfl⟩

/-- Helper: membership in `uparrowPt {z}` inside `BoolePoset X`. -/
private theorem mem_uparrowPt_singleton_BoolePoset {X z Y : TarskiSet.{u}} (hz : z ∈ X) :
    Y ∈ WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z) ↔ Y ⊆ X ∧ z ∈ Y := by
  have hzsub : TARSKI.singleton z ⊆ X := fun w hw => by
    rw [(TARSKI.def1 z w).mp hw]; exact hz
  have hz_mem : TARSKI.singleton z ∈ (YELLOW_1.BoolePoset X).carrier :=
    (ZFMISC_1.def1 _ _).mpr hzsub
  constructor
  · intro hY
    have hY_mem : Y ∈ (YELLOW_1.BoolePoset X).carrier := WAYBEL_0.uparrow_sub _ _ Y hY
    have hYX : Y ⊆ X := (ZFMISC_1.def1 _ _).mp hY_mem
    have hle : ORDERS_2.le (YELLOW_1.BoolePoset X) (TARSKI.singleton z) Y :=
      (WAYBEL_0.th18 hz_mem hY_mem).mp hY
    have hsub : TARSKI.singleton z ⊆ Y := (YELLOW_1.th2 hz_mem hY_mem).mp hle
    exact ⟨hYX, hsub z ((TARSKI.def1 z z).mpr rfl)⟩
  · rintro ⟨hYX, hzY⟩
    have hY_mem : Y ∈ (YELLOW_1.BoolePoset X).carrier := (ZFMISC_1.def1 _ _).mpr hYX
    refine (WAYBEL_0.th18 hz_mem hY_mem).mpr ((YELLOW_1.th2 hz_mem hY_mem).mpr (fun w hw => ?_))
    rw [(TARSKI.def1 z w).mp hw]; exact hzY

/-- `WAYBEL22:9` (`Th9`): `FixedUltraFilters X ⊆ Filt (BoolePoset X)`. -/
theorem th9 (X : TarskiSet.{u}) :
    FixedUltraFilters X ⊆ WAYBEL_0.Filt (YELLOW_1.BoolePoset X) := by
  intro F hF
  obtain ⟨z, hz, rfl⟩ := mem_FixedUltraFilters.mp hF
  have hzsub : TARSKI.singleton z ⊆ X := fun w hw => by rw [(TARSKI.def1 z w).mp hw]; exact hz
  have hz_mem : TARSKI.singleton z ∈ (YELLOW_1.BoolePoset X).carrier :=
    (ZFMISC_1.def1 _ _).mpr hzsub
  have hBP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  refine mem_Filt_iff.mpr ⟨WAYBEL_0.uparrow_sub _ _, ⟨WAYBEL_0.uparrow_sub _ _, ?_, ?_, ?_⟩⟩
  · intro hemp
    have hmem : TARSKI.singleton z ∈ WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z) :=
      (WAYBEL_0.th18 hz_mem hz_mem).mpr (hBP.1 _ hz_mem)
    rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  · intro a b ha hb haU hab
    have hza : ORDERS_2.le (YELLOW_1.BoolePoset X) (TARSKI.singleton z) a :=
      (WAYBEL_0.th18 hz_mem ha).mp haU
    exact (WAYBEL_0.th18 hz_mem hb).mpr (hBP.2.1 _ _ _ hz_mem ha hb hza hab)
  · intro a b ha hb haU hbU
    exact ⟨TARSKI.singleton z, hz_mem,
      (WAYBEL_0.th18 hz_mem hz_mem).mpr (hBP.1 _ hz_mem),
      (WAYBEL_0.th18 hz_mem ha).mp haU, (WAYBEL_0.th18 hz_mem hb).mp hbU⟩

/-- `WAYBEL22:10` (`Th10`): `card (FixedUltraFilters X) = card X`. -/
theorem th10 (X : TarskiSet.{u}) :
    CARD_1.card (FixedUltraFilters X) = CARD_1.card X := by
  let f := PBOOLE.msLambda X (fun z => WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z))
  have hf_fun : FUNCT_1.isFunction f := (PBOOLE.msLambda_isManySortedSet _ _).1
  have hf_dom : RELAT_1.dom f = X := (PBOOLE.msLambda_isManySortedSet _ _).2
  have hf_rng : RELAT_1.rng f = FixedUltraFilters X := by
    apply TARSKI.extensionality; intro y
    rw [FUNCT_1.def3 hf_fun.2, mem_FixedUltraFilters]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hf_dom] at hz
      exact ⟨z, hz, PBOOLE.msLambda_apply _ hz⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hf_dom ▸ hz, (PBOOLE.msLambda_apply (fun z => WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z)) hz).symm⟩
  have hf_inj : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    rw [hf_dom] at hx1 hx2
    rw [PBOOLE.msLambda_apply _ hx1, PBOOLE.msLambda_apply _ hx2] at heq
    have h1 : TARSKI.singleton x1 ∈ WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton x1) :=
      (mem_uparrowPt_singleton_BoolePoset hx1).mpr
        ⟨fun w hw => by rw [(TARSKI.def1 x1 w).mp hw]; exact hx1, (TARSKI.def1 x1 x1).mpr rfl⟩
    rw [heq] at h1
    have hx2_in : x2 ∈ TARSKI.singleton x1 := ((mem_uparrowPt_singleton_BoolePoset hx2).mp h1).2
    exact ((TARSKI.def1 x1 x2).mp hx2_in).symm
  have hequip : TARSKI.are_equipotent X (FixedUltraFilters X) :=
    (WELLORD2.are_equipotent_fun X (FixedUltraFilters X)).mpr ⟨f, hf_fun, hf_inj, hf_dom, hf_rng⟩
  exact ((CARD_1.th5 X (FixedUltraFilters X)).mp hequip).symm

/-- Helper: for `Y ⊆ X`, the set `{ uparrow {z} | z ∈ Y }` in `InclPoset (Filt (BoolePoset X))`. -/
noncomputable def ufImage (X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FixedUltraFilters X)
    (fun F => ∃ z, z ∈ Y ∧ F = WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z))

private theorem mem_ufImage {X Y F : TarskiSet.{u}} (hYX : Y ⊆ X) :
    F ∈ ufImage X Y ↔
      ∃ z, z ∈ Y ∧ F = WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z) := by
  unfold ufImage
  rw [AXIOMS.sep_iff, mem_FixedUltraFilters]
  constructor
  · exact fun h => h.2
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hYX z hz, rfl⟩, z, hz, rfl⟩

/-- Helper: `inf (ufImage X Y) (InclPoset (Filt (BoolePoset X))) = uparrowPt Y` in `BoolePoset X`. -/
private theorem inf_ufImage_eq {X Y : TarskiSet.{u}} (hYX : Y ⊆ X) :
    YELLOW_0.inf (ufImage X Y) (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) =
      WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) Y := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have huf_sub : ufImage X Y ⊆ IP.carrier := fun F hF =>
    th9 X F ((AXIOMS.sep_iff _ _ F).mp hF).1
  have hY_mem : Y ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hYX
  by_cases hYne : Y = (∅ : TarskiSet.{u})
  · subst hYne
    have huf_emp : ufImage X (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro F
      rw [mem_ufImage hYX]
      exact ⟨fun ⟨_, hz, _⟩ => False.elim ((XBOOLE_0.empty_iff _).mp hz), fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    rw [huf_emp, inf_empty_eq_Top hIPC hIPP, WAYBEL16.th15 X]
    apply TARSKI.extensionality; intro Z
    constructor
    · intro hZ
      have hZ_mem : Z ∈ BP.carrier := hZ
      exact (WAYBEL_0.th18 hY_mem hZ_mem).mpr
        ((YELLOW_1.th2 hY_mem hZ_mem).mpr (fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)))
    · intro hZ
      exact WAYBEL_0.uparrow_sub _ _ Z hZ
  · have huf_ne : ufImage X Y ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨z, hz⟩ := XBOOLE_0.th7 hYne
      intro hemp
      have hmem : WAYBEL_0.uparrowPt BP (TARSKI.singleton z) ∈ ufImage X Y :=
        (mem_ufImage hYX).mpr ⟨z, hz, rfl⟩
      rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
    rw [(WAYBEL16.th10 huf_ne huf_sub).2]
    apply TARSKI.extensionality; intro Z
    rw [SETFAM_1.def1 huf_ne]
    constructor
    · intro hall
      obtain ⟨z0, hz0⟩ := XBOOLE_0.th7 hYne
      have h0 := hall _ ((mem_ufImage hYX).mpr ⟨z0, hz0, rfl⟩)
      have hZX : Z ⊆ X := ((mem_uparrowPt_singleton_BoolePoset (hYX z0 hz0)).mp h0).1
      have hZ_mem : Z ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hZX
      refine (WAYBEL_0.th18 hY_mem hZ_mem).mpr ((YELLOW_1.th2 hY_mem hZ_mem).mpr (fun z hz => ?_))
      have hFz := hall _ ((mem_ufImage hYX).mpr ⟨z, hz, rfl⟩)
      exact ((mem_uparrowPt_singleton_BoolePoset (hYX z hz)).mp hFz).2
    · intro hZ F hF
      obtain ⟨z, hz, rfl⟩ := (mem_ufImage hYX).mp hF
      have hZ_mem : Z ∈ BP.carrier := WAYBEL_0.uparrow_sub _ _ Z hZ
      have hZX : Z ⊆ X := (ZFMISC_1.def1 _ _).mp hZ_mem
      have hYZ : Y ⊆ Z := (YELLOW_1.th2 hY_mem hZ_mem).mp ((WAYBEL_0.th18 hY_mem hZ_mem).mp hZ)
      exact (mem_uparrowPt_singleton_BoolePoset (hYX z hz)).mpr ⟨hZX, hYZ z hz⟩

/-- `WAYBEL22:11` (`Th11`): Every filter `F` of `BoolePoset X` is the supremum in
`InclPoset (Filt (BoolePoset X))` of `{ inf { uparrow {z} | z ∈ Y } | Y ∈ F }`. -/
theorem th11 {X F : TarskiSet.{u}}
    (hF : F ∈ (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier) :
    F = YELLOW_0.sup
      (AXIOMS.sep (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier
        (fun w => ∃ Y, Y ⊆ X ∧ Y ∈ F ∧
          w = YELLOW_0.inf (ufImage X Y)
            (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X)))))
      (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  let A := AXIOMS.sep IP.carrier
    (fun w => ∃ Y, Y ⊆ X ∧ Y ∈ F ∧ w = YELLOW_0.inf (ufImage X Y) IP)
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have hF_filt := mem_Filt_iff.mp hF
  have hF_sub_bool : F ⊆ ZFMISC_1.bool X := hF_filt.1
  have hA_sub : A ⊆ IP.carrier := fun w hw => ((AXIOMS.sep_iff _ _ w).mp hw).1
  have hF_ub : LATTICE3.isSetLEThan IP A F := by
    intro w hw hwA
    obtain ⟨_, Y, hYX, hYF, rfl⟩ := (AXIOMS.sep_iff _ _ w).mp hwA
    have hY_mem : Y ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hYX
    refine YELLOW_1.InclPoset_le.mpr ⟨hw, hF, ?_⟩
    rw [inf_ufImage_eq hYX]
    intro Z hZ
    have hZ_mem : Z ∈ BP.carrier := WAYBEL_0.uparrow_sub _ _ Z hZ
    exact hF_filt.2.2.2.1 Y Z hY_mem hZ_mem hYF ((WAYBEL_0.th18 hY_mem hZ_mem).mp hZ)
  have hsup_ex := (YELLOW_0.th17 hIPC hIPP.2.2 A).1
  have hsup_mem : YELLOW_0.sup A IP ∈ IP.carrier := (YELLOW_0.def9 hsup_ex).1
  have hsup_le_F : ORDERS_2.le IP (YELLOW_0.sup A IP) F :=
    (YELLOW_0.def9 hsup_ex).2.2.1 F hF hF_ub
  have hF_le_sup : ORDERS_2.le IP F (YELLOW_0.sup A IP) := by
    refine YELLOW_1.InclPoset_le.mpr ⟨hF, hsup_mem, ?_⟩
    have hunion_sub : TARSKI.union A ⊆ YELLOW_0.sup A IP := WAYBEL16.th17 hA_sub hsup_ex
    intro Y hYF
    have hYX : Y ⊆ X := (ZFMISC_1.def1 _ _).mp (hF_sub_bool Y hYF)
    have hY_mem : Y ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hYX
    have hY_in_up : Y ∈ WAYBEL_0.uparrowPt BP Y := (WAYBEL_0.th18 hY_mem hY_mem).mpr (hBPP.1 Y hY_mem)
    have hup_eq : WAYBEL_0.uparrowPt BP Y = YELLOW_0.inf (ufImage X Y) IP := (inf_ufImage_eq hYX).symm
    have hup_mem : YELLOW_0.inf (ufImage X Y) IP ∈ IP.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th17 hIPC hIPP.2.2 (ufImage X Y)).2).1
    have hup_in_A : YELLOW_0.inf (ufImage X Y) IP ∈ A :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hup_mem, Y, hYX, hYF, rfl⟩
    apply hunion_sub
    rw [TARSKI.def4]
    exact ⟨YELLOW_0.inf (ufImage X Y) IP, hup_eq ▸ hY_in_up, hup_in_A⟩
  exact hIPP.2.2 F (YELLOW_0.sup A IP) hF hsup_mem hF_le_sup hsup_le_F

-- =========================================================================
-- Section 5: Extension to Homomorphism (Def3, Th12–Th16, Clusters)
-- =========================================================================

/-- Helper: the inner set `{ f.(uparrow {z}) | z ∈ Y }` in `L`. -/
noncomputable def extInner (X : TarskiSet.{u}) (L : RelStr.{u}) (f Y : TarskiSet.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep L.carrier
    (fun v => ∃ z, z ∈ Y ∧ v = FUNCT_1.apply f (WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) (TARSKI.singleton z)))

/-- Helper: the outer set `{ inf (extInner X L f Y) L | Y ⊆ X ∧ Y ∈ Fi }` in `L`. -/
noncomputable def extOuter (X : TarskiSet.{u}) (L : RelStr.{u}) (f Fi : TarskiSet.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep L.carrier
    (fun w => ∃ Y, Y ⊆ X ∧ Y ∈ Fi ∧ w = YELLOW_0.inf (extInner X L f Y) L)

/-- `WAYBEL22:def 3` (`Def3`): `extensionToHom X L f` (`f-extension_to_hom`) is the
function from `InclPoset (Filt (BoolePoset X))` to `L` mapping each filter `Fi` to
`sup { inf { f.(uparrow {z}) | z ∈ Y } | Y ⊆ X ∧ Y ∈ Fi }`. -/
noncomputable def extensionToHom (X : TarskiSet.{u}) (L : RelStr.{u}) (f : TarskiSet.{u}) :
    TarskiSet.{u} :=
  PBOOLE.msLambda (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier
    (fun Fi => YELLOW_0.sup (extOuter X L f Fi) L)

/-- `extensionToHom` is a function from `InclPoset (Filt (BoolePoset X))` to `L`. -/
theorem extensionToHom_isFunctionOf {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L) (f : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (extensionToHom X L f)
      (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier L.carrier := by
  apply FUNCT_2.functionOf_of (PBOOLE.msLambda_isManySortedSet _ _).1
    (PBOOLE.msLambda_isManySortedSet _ _).2
  intro y hy
  obtain ⟨Fi, hFi, rfl⟩ := (FUNCT_1.def3 (PBOOLE.msLambda_isManySortedSet _ _).1.2).mp hy
  rw [(PBOOLE.msLambda_isManySortedSet _ _).2] at hFi
  rw [PBOOLE.msLambda_apply _ hFi]
  exact (YELLOW_0.def9 (YELLOW_0.th17 hLC hLP.2.2 _).1).1

/-- Application equation for `extensionToHom`. -/
theorem extensionToHom_apply {X : TarskiSet.{u}} {L : RelStr.{u}} {f Fi : TarskiSet.{u}}
    (hFi : Fi ∈ (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier) :
    FUNCT_1.apply (extensionToHom X L f) Fi = YELLOW_0.sup (extOuter X L f Fi) L :=
  PBOOLE.msLambda_apply _ hFi

/-- `WAYBEL22:12` (`Th12`): `f-extension_to_hom` is monotone. -/
theorem th12 {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L) (f : TarskiSet.{u}) :
    ORDERS_3.isMonotone (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) L
      (extensionToHom X L f) := by
  intro F1 F2 hF1 hF2 hle
  have hsub : F1 ⊆ F2 := (YELLOW_1.InclPoset_le.mp hle).2.2
  rw [extensionToHom_apply hF1, extensionToHom_apply hF2]
  have hout_sub : extOuter X L f F1 ⊆ extOuter X L f F2 := by
    intro w hw
    obtain ⟨hwL, Y, hYX, hYF1, rfl⟩ := (AXIOMS.sep_iff _ _ w).mp hw
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hwL, Y, hYX, hsub Y hYF1, rfl⟩
  exact YELLOW_0.th34 hout_sub (YELLOW_0.th17 hLC hLP.2.2 _).1 (YELLOW_0.th17 hLC hLP.2.2 _).1

/-- `WAYBEL22:13` (`Th13`): `(f-extension_to_hom).(Top (InclPoset (Filt (BoolePoset X)))) = Top L`. -/
theorem th13 {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L) (f : TarskiSet.{u}) :
    FUNCT_1.apply (extensionToHom X L f)
      (YELLOW_0.Top (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X)))) =
      YELLOW_0.Top L := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have htop_mem : YELLOW_0.Top IP ∈ IP.carrier :=
    (YELLOW_0.def10 (YELLOW_0.th43 (complete_isUpperBounded hIPC) hIPP.2.2).1).1
  have htop_eq : YELLOW_0.Top IP = ZFMISC_1.bool X := WAYBEL16.th15 X
  rw [extensionToHom_apply htop_mem]
  have htopL_mem : YELLOW_0.Top L ∈ L.carrier :=
    (YELLOW_0.def10 (YELLOW_0.th43 (complete_isUpperBounded hLC) hLP.2.2).1).1
  have hemp_in : (∅ : TarskiSet.{u}) ∈ YELLOW_0.Top IP := by
    rw [htop_eq, ZFMISC_1.def1 _ _]; exact fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h)
  have hinner_emp : extInner X L f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro v
    rw [extInner, AXIOMS.sep_iff]
    exact ⟨fun ⟨_, _, hz, _⟩ => False.elim ((XBOOLE_0.empty_iff _).mp hz), fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
  have htopL_in_outer : YELLOW_0.Top L ∈ extOuter X L f (YELLOW_0.Top IP) := by
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨htopL_mem, (∅ : TarskiSet.{u}),
      fun _ h => False.elim ((XBOOLE_0.empty_iff _).mp h), hemp_in, ?_⟩
    rw [hinner_emp, inf_empty_eq_Top hLC hLP]
  have hsup_ex := (YELLOW_0.th17 hLC hLP.2.2 (extOuter X L f (YELLOW_0.Top IP))).1
  have hsup_mem : YELLOW_0.sup (extOuter X L f (YELLOW_0.Top IP)) L ∈ L.carrier := (YELLOW_0.def9 hsup_ex).1
  have hle1 : ORDERS_2.le L (YELLOW_0.sup (extOuter X L f (YELLOW_0.Top IP)) L) (YELLOW_0.Top L) :=
    le_Top hLC hLP hsup_mem
  have hle2 : ORDERS_2.le L (YELLOW_0.Top L) (YELLOW_0.sup (extOuter X L f (YELLOW_0.Top IP)) L) :=
    (YELLOW_0.def9 hsup_ex).2.1 _ htopL_mem htopL_in_outer
  exact hLP.2.2 _ _ hsup_mem htopL_mem hle1 hle2

/-- Cluster registration: `f-extension_to_hom` is `directed-sups-preserving`. -/
theorem reg_extensionToHom_dsp {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L) (f : TarskiSet.{u}) :
    WAYBEL_0.isDirectedSupsPreserving
      (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) L (extensionToHom X L f) := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  let F := extensionToHom X L f
  have hBPne : BP.carrier ≠ (∅ : TarskiSet.{u}) := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have hF_fo : FUNCT_2.isFunctionOf F IP.carrier L.carrier := extensionToHom_isFunctionOf hLP hLC f
  have hF_fun : FUNCT_1.isFunction F := FUNCT_2.functionOf_isFunction hF_fo
  have hF_dom : RELAT_1.dom F = IP.carrier := FUNCT_2.functionOf_dom_eq hF_fo hLne
  have hF_rng : RELAT_1.rng F ⊆ L.carrier := FUNCT_2.functionOf_rng_sub hF_fo
  intro A hA hAne hAdir _
  refine ⟨(YELLOW_0.th17 hLC hLP.2.2 _).1, ?_⟩
  have hsupA_mem : YELLOW_0.sup A IP ∈ IP.carrier :=
    (YELLOW_0.def9 (YELLOW_0.th17 hIPC hIPP.2.2 A).1).1
  have hsupA_eq : YELLOW_0.sup A IP = TARSKI.union A := th1 hBPne hBPP hBPinf hBPub hA hAne hAdir
  have hFsup_eq : FUNCT_1.apply F (YELLOW_0.sup A IP) =
      YELLOW_0.sup (extOuter X L f (TARSKI.union A)) L := by
    rw [extensionToHom_apply hsupA_mem, hsupA_eq]
  let Xfam := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun S => ∃ Fi, Fi ∈ A ∧ S = extOuter X L f Fi)
  have hXfam_sub : Xfam ⊆ ZFMISC_1.bool L.carrier :=
    fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
  have hunion_eq : TARSKI.union Xfam = extOuter X L f (TARSKI.union A) := by
    apply TARSKI.extensionality; intro w
    rw [TARSKI.def4, extOuter, AXIOMS.sep_iff]
    constructor
    · rintro ⟨S, hwS, hSX⟩
      obtain ⟨_, Fi, hFiA, rfl⟩ := (AXIOMS.sep_iff _ _ S).mp hSX
      obtain ⟨hwL, Y, hYX, hYFi, rfl⟩ := (AXIOMS.sep_iff _ _ w).mp hwS
      exact ⟨hwL, Y, hYX, (TARSKI.def4 A Y).mpr ⟨Fi, hYFi, hFiA⟩, rfl⟩
    · rintro ⟨hwL, Y, hYX, hYU, rfl⟩
      obtain ⟨Fi, hYFi, hFiA⟩ := (TARSKI.def4 A Y).mp hYU
      have hS_bool : extOuter X L f Fi ∈ ZFMISC_1.bool L.carrier :=
        (ZFMISC_1.def1 _ _).mpr (fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1)
      exact ⟨extOuter X L f Fi, (AXIOMS.sep_iff _ _ _).mpr ⟨hwL, Y, hYX, hYFi, rfl⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hS_bool, Fi, hFiA, rfl⟩⟩
  have himg_eq : RELAT_1.image F A =
      AXIOMS.sep L.carrier (fun z => ∃ S, S ∈ Xfam ∧ z = YELLOW_0.sup S L) := by
    apply TARSKI.extensionality; intro z
    rw [FUNCT_1.def6 hF_fun.2, AXIOMS.sep_iff]
    constructor
    · rintro ⟨Fi, hFi_dom, hFiA, rfl⟩
      have hFi_IP : Fi ∈ IP.carrier := hA Fi hFiA
      have hzL : FUNCT_1.apply F Fi ∈ L.carrier :=
        hF_rng _ ((FUNCT_1.def3 hF_fun.2).mpr ⟨Fi, hFi_dom, rfl⟩)
      have hS_bool : extOuter X L f Fi ∈ ZFMISC_1.bool L.carrier :=
        (ZFMISC_1.def1 _ _).mpr (fun w hw => ((AXIOMS.sep_iff _ _ w).mp hw).1)
      exact ⟨hzL, extOuter X L f Fi, (AXIOMS.sep_iff _ _ _).mpr ⟨hS_bool, Fi, hFiA, rfl⟩,
        extensionToHom_apply hFi_IP⟩
    · rintro ⟨_, S, hSX, rfl⟩
      obtain ⟨_, Fi, hFiA, rfl⟩ := (AXIOMS.sep_iff _ _ S).mp hSX
      have hFi_IP : Fi ∈ IP.carrier := hA Fi hFiA
      exact ⟨Fi, hF_dom ▸ hFi_IP, hFiA, (extensionToHom_apply hFi_IP).symm⟩
  rw [himg_eq, hFsup_eq, ← hunion_eq]
  exact (lm2 hLC hLP hXfam_sub).symm

/-- Helper: if `L` is a continuous complete non-empty poset and `A ⊆ InclPoset (Filt (BoolePoset X))`
is non-empty, then `(f-extension_to_hom).(inf A) = inf (f-extension_to_hom '' A)` via
the complete distributive law `WAYBEL_5.lm8`. -/
private theorem extensionToHom_preserves_nonempty_inf {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hLP : ORDERS_2.isPoset L)
    (hLC : LATTICE3.isCompletePoset L) (hLcont : WAYBEL_3.isContinuous L)
    {f : TarskiSet.{u}}
    {A : TarskiSet.{u}}
    (hA : A ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))).carrier)
    (hAne : A ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.inf (RELAT_1.image (extensionToHom X L f) A) L =
      FUNCT_1.apply (extensionToHom X L f)
        (YELLOW_0.inf A (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X)))) := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  let F := extensionToHom X L f
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have hF_fo : FUNCT_2.isFunctionOf F IP.carrier L.carrier := extensionToHom_isFunctionOf hLP hLC f
  have hF_fun : FUNCT_1.isFunction F := FUNCT_2.functionOf_isFunction hF_fo
  have hF_dom : RELAT_1.dom F = IP.carrier := FUNCT_2.functionOf_dom_eq hF_fo hLne
  have hinfA_mem : YELLOW_0.inf A IP ∈ IP.carrier :=
    (YELLOW_0.def10 (YELLOW_0.th17 hIPC hIPP.2.2 A).2).1
  have hinfA_eq : YELLOW_0.inf A IP = SETFAM_1.meet A := (WAYBEL16.th10 hAne hA).2
  -- Build K = id A : j ∈ A ↦ j
  let K := RELAT_1.id A
  have hK_fun : FUNCT_1.isFunction K := FUNCT_1.id_isFunction A
  have hK_dom : RELAT_1.dom K = A := RELAT_1.th45.1
  have hK_ne : ∀ j, j ∈ A → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u}) := fun j hj => by
    rw [FUNCT_1.th18 hj]
    exact reg_InclPoset_Filt_elem_nonempty (hA j hj)
  -- Build FF : DoubleIndexedSet of K, L.carrier
  let FF := PBOOLE.msLambda A (fun j =>
    PBOOLE.msLambda j (fun Y => YELLOW_0.inf (extInner X L f Y) L))
  have hFF_dis : WAYBEL_5.isDoubleIndexedSet A L.carrier K FF := by
    refine ⟨PBOOLE.msLambda_isManySortedSet _ _, ?_⟩
    intro j hj
    rw [FUNCOP_1.th7 hj, PBOOLE.msLambda_apply _ hj, FUNCT_1.th18 hj]
    apply FUNCT_2.functionOf_of (PBOOLE.msLambda_isManySortedSet _ _).1
      (PBOOLE.msLambda_isManySortedSet _ _).2
    intro y hy
    obtain ⟨Y, hYj, rfl⟩ := (FUNCT_1.def3 (PBOOLE.msLambda_isManySortedSet _ _).1.2).mp hy
    rw [(PBOOLE.msLambda_isManySortedSet _ _).2] at hYj
    rw [PBOOLE.msLambda_apply _ hYj]
    exact (YELLOW_0.def10 (YELLOW_0.th17 hLC hLP.2.2 _).2).1
  have hFF_rng : ∀ j, j ∈ A → RELAT_1.rng (FUNCT_1.apply FF j) = extOuter X L f j := by
    intro j hj
    rw [PBOOLE.msLambda_apply _ hj]
    have hj_sub : j ⊆ ZFMISC_1.bool X := (mem_Filt_iff.mp (hA j hj)).1
    apply TARSKI.extensionality; intro w
    rw [FUNCT_1.def3 (PBOOLE.msLambda_isManySortedSet _ _).1.2, extOuter, AXIOMS.sep_iff]
    constructor
    · rintro ⟨Y, hYj, rfl⟩
      rw [(PBOOLE.msLambda_isManySortedSet _ _).2] at hYj
      rw [PBOOLE.msLambda_apply _ hYj]
      exact ⟨(YELLOW_0.def10 (YELLOW_0.th17 hLC hLP.2.2 _).2).1,
        Y, (ZFMISC_1.def1 _ _).mp (hj_sub Y hYj), hYj, rfl⟩
    · rintro ⟨_, Y, _, hYj, rfl⟩
      exact ⟨Y, (PBOOLE.msLambda_isManySortedSet _ _).2.symm ▸ hYj, (PBOOLE.msLambda_apply (fun Y => YELLOW_0.inf (extInner X L f Y) L) hYj).symm⟩
  have hFF_dir : ∀ j, j ∈ A → WAYBEL_0.isDirected L (RELAT_1.rng (FUNCT_1.apply FF j)) := by
    intro j hj
    rw [hFF_rng j hj]
    have hj_filt := (mem_Filt_iff.mp (hA j hj)).2
    intro a b _ _ ha hb
    obtain ⟨_, Y1, hY1X, hY1j, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp ha
    obtain ⟨_, Y2, hY2X, hY2j, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hb
    have hY1_BP : Y1 ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hY1X
    have hY2_BP : Y2 ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hY2X
    obtain ⟨Y3, hY3_BP, hY3j, hle1, hle2⟩ := hj_filt.2.2.2 Y1 Y2 hY1_BP hY2_BP hY1j hY2j
    have hY3X : Y3 ⊆ X := (ZFMISC_1.def1 _ _).mp hY3_BP
    have hY3_sub1 : Y3 ⊆ Y1 := (YELLOW_1.th2 hY3_BP hY1_BP).mp hle1
    have hY3_sub2 : Y3 ⊆ Y2 := (YELLOW_1.th2 hY3_BP hY2_BP).mp hle2
    have hc_mem : YELLOW_0.inf (extInner X L f Y3) L ∈ L.carrier :=
      (YELLOW_0.def10 (YELLOW_0.th17 hLC hLP.2.2 _).2).1
    refine ⟨YELLOW_0.inf (extInner X L f Y3) L, hc_mem,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hc_mem, Y3, hY3X, hY3j, rfl⟩, ?_, ?_⟩
    · exact YELLOW_0.th35 (fun v hv => by
        obtain ⟨hvL, z, hz3, rfl⟩ := (AXIOMS.sep_iff _ _ v).mp hv
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hvL, z, hY3_sub1 z hz3, rfl⟩)
        (YELLOW_0.th17 hLC hLP.2.2 _).2 (YELLOW_0.th17 hLC hLP.2.2 _).2
    · exact YELLOW_0.th35 (fun v hv => by
        obtain ⟨hvL, z, hz3, rfl⟩ := (AXIOMS.sep_iff _ _ v).mp hv
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hvL, z, hY3_sub2 z hz3, rfl⟩)
        (YELLOW_0.th17 hLC hLP.2.2 _).2 (YELLOW_0.th17 hLC hLP.2.2 _).2
  -- Complete distributive law WAYBEL_5.lm8!
  have hdist : YELLOW_0.inf (RELAT_1.rng (WAYBEL_5.Sups FF L)) L =
      YELLOW_0.sup (RELAT_1.rng (WAYBEL_5.Infs (FUNCT_6.Frege FF) L)) L :=
    WAYBEL_5.lm8 hLne hLC hLP hLcont hFF_dis hK_ne hFF_dir
  have hlhs : RELAT_1.rng (WAYBEL_5.Sups FF L) = RELAT_1.image F A := by
    apply TARSKI.extensionality; intro y
    rw [(WAYBEL_5.th14 hFF_dis y).1, FUNCT_1.def6 hF_fun.2]
    constructor
    · rintro ⟨j, hjA, rfl⟩
      rw [hFF_rng j hjA]
      exact ⟨j, hF_dom ▸ hA j hjA, hjA, (extensionToHom_apply (hA j hjA)).symm⟩
    · rintro ⟨j, _, hjA, rfl⟩
      exact ⟨j, hjA, by rw [extensionToHom_apply (hA j hjA), hFF_rng j hjA]⟩
  rw [← hlhs, hdist, extensionToHom_apply hinfA_mem]
  have hFF_fun : FUNCT_1.isFunction FF := hFF_dis.1.1
  have hFF_dom : RELAT_1.dom FF = A := hFF_dis.1.2
  have hFF_fy : FUNCOP_1.isFunctionYielding FF := WAYBEL_5.doubleIndexed_fy hFF_dis
  have hdoms_eq : FUNCT_6.doms FF = K := by
    apply FUNCT_1.th2
    · exact FUNCT_6.doms_isFunction FF
    · exact hK_fun
    · rw [FUNCT_6.th59 hFF_fun hFF_fy, hFF_dom, hK_dom]
    · intro j hj
      rw [FUNCT_6.th59 hFF_fun hFF_fy, hFF_dom] at hj
      have h22 := FUNCT_6.th22 hFF_fun (hFF_fy j (hFF_dom ▸ hj)) (hFF_dom ▸ hj) rfl
      rw [h22.2.1, PBOOLE.msLambda_apply _ hj, (PBOOLE.msLambda_isManySortedSet _ _).2, FUNCT_1.th18 hj]
  have hFrege_inf : ∀ g, g ∈ RELAT_1.dom (FUNCT_6.Frege FF) →
      YELLOW_0.inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege FF) g)) L =
        YELLOW_0.inf (extInner X L f (TARSKI.union (RELAT_1.rng g))) L ∧
      TARSKI.union (RELAT_1.rng g) ⊆ X ∧
      TARSKI.union (RELAT_1.rng g) ∈ YELLOW_0.inf A IP := by
    intro g hg
    have hg_prod : g ∈ CARD_3.product K := by
      rw [← hdoms_eq]; exact (FUNCT_6.def7 FF).1 ▸ hg
    obtain ⟨_, hg_fun, rfl, hg_dom0, hg_app0⟩ := (CARD_3.def5 hK_fun g).mp hg_prod
    have hg_dom : RELAT_1.dom g = A := by rw [hg_dom0, hK_dom]
    have hg_app : ∀ j, j ∈ A → FUNCT_1.apply g j ∈ j := fun j hj => by
      have h1 := hg_app0 j (hK_dom ▸ hj)
      rwa [FUNCT_1.th18 hj] at h1
    have hU_sub_X : TARSKI.union (RELAT_1.rng g) ⊆ X := by
      intro z hz
      obtain ⟨Y, hzY, hYg⟩ := (TARSKI.def4 _ z).mp hz
      obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hg_fun.2).mp hYg
      rw [hg_dom] at hj
      have hj_sub : j ⊆ ZFMISC_1.bool X := (mem_Filt_iff.mp (hA j hj)).1
      exact (ZFMISC_1.def1 _ _).mp (hj_sub _ (hg_app j hj)) z hzY
    have hU_in_inf : TARSKI.union (RELAT_1.rng g) ∈ YELLOW_0.inf A IP := by
      rw [hinfA_eq, SETFAM_1.def1 hAne]
      intro j hj
      have hgj : FUNCT_1.apply g j ∈ j := hg_app j hj
      have hj_filt := mem_Filt_iff.mp (hA j hj)
      have hgj_BP : FUNCT_1.apply g j ∈ BP.carrier := hj_filt.1 _ hgj
      have hU_BP : TARSKI.union (RELAT_1.rng g) ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hU_sub_X
      have hsub : FUNCT_1.apply g j ⊆ TARSKI.union (RELAT_1.rng g) := fun z hz =>
        (TARSKI.def4 _ z).mpr ⟨FUNCT_1.apply g j, hz,
          (FUNCT_1.def3 hg_fun.2).mpr ⟨j, hg_dom ▸ hj, rfl⟩⟩
      exact hj_filt.2.2.2.1 _ _ hgj_BP hU_BP hgj ((YELLOW_1.th2 hgj_BP hU_BP).mpr hsub)
    let Yfam := AXIOMS.sep (ZFMISC_1.bool L.carrier)
      (fun S => ∃ j, j ∈ A ∧ S = extInner X L f (FUNCT_1.apply g j))
    have hYfam_sub : Yfam ⊆ ZFMISC_1.bool L.carrier :=
      fun S hS => ((AXIOMS.sep_iff _ _ S).mp hS).1
    have hunion_Yfam : TARSKI.union Yfam = extInner X L f (TARSKI.union (RELAT_1.rng g)) := by
      apply TARSKI.extensionality; intro v
      rw [TARSKI.def4, extInner, AXIOMS.sep_iff]
      constructor
      · rintro ⟨S, hvS, hSY⟩
        obtain ⟨_, j, hjA, rfl⟩ := (AXIOMS.sep_iff _ _ S).mp hSY
        obtain ⟨hvL, z, hzg, rfl⟩ := (AXIOMS.sep_iff _ _ v).mp hvS
        exact ⟨hvL, z, (TARSKI.def4 _ z).mpr
          ⟨FUNCT_1.apply g j, hzg, (FUNCT_1.def3 hg_fun.2).mpr ⟨j, hg_dom ▸ hjA, rfl⟩⟩, rfl⟩
      · rintro ⟨hvL, z, hzU, rfl⟩
        obtain ⟨Y, hzY, hYg⟩ := (TARSKI.def4 _ z).mp hzU
        obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hg_fun.2).mp hYg
        rw [hg_dom] at hj
        have hS_bool : extInner X L f (FUNCT_1.apply g j) ∈ ZFMISC_1.bool L.carrier :=
          (ZFMISC_1.def1 _ _).mpr (fun w hw => ((AXIOMS.sep_iff _ _ w).mp hw).1)
        exact ⟨extInner X L f (FUNCT_1.apply g j),
          (AXIOMS.sep_iff _ _ _).mpr ⟨hvL, z, hzY, rfl⟩,
          (AXIOMS.sep_iff _ _ _).mpr ⟨hS_bool, j, hj, rfl⟩⟩
    have hrng_eq : RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege FF) g) =
        AXIOMS.sep L.carrier (fun z => ∃ S, S ∈ Yfam ∧ z = YELLOW_0.inf S L) := by
      have h8 := WAYBEL_5.th8 hFF_fun hFF_fy hg_fun hg
      have hFg_fun : FUNCT_1.isFunction (FUNCT_1.apply (FUNCT_6.Frege FF) g) := by
        obtain ⟨h, hhfun, heq, _, _⟩ := (FUNCT_6.def7 FF).2 g hg_fun ((FUNCT_6.def7 FF).1 ▸ hg)
        rw [heq]; exact hhfun
      have hFg_dom : RELAT_1.dom (FUNCT_1.apply (FUNCT_6.Frege FF) g) = A := by
        rw [← h8.2, hFF_dom]
      apply TARSKI.extensionality; intro w
      rw [FUNCT_1.def3 hFg_fun.2, AXIOMS.sep_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [hFg_dom] at hj
        have h9 := WAYBEL_5.th9 hFF_fun hFF_fy hg_fun hg (hFF_dom ▸ hj)
        rw [h9.2.1, PBOOLE.msLambda_apply _ hj, PBOOLE.msLambda_apply _ (hg_app j hj)]
        have hS_bool : extInner X L f (FUNCT_1.apply g j) ∈ ZFMISC_1.bool L.carrier :=
          (ZFMISC_1.def1 _ _).mpr (fun u hu => ((AXIOMS.sep_iff _ _ u).mp hu).1)
        exact ⟨(YELLOW_0.def10 (YELLOW_0.th17 hLC hLP.2.2 _).2).1,
          extInner X L f (FUNCT_1.apply g j),
          (AXIOMS.sep_iff _ _ _).mpr ⟨hS_bool, j, hj, rfl⟩, rfl⟩
      · rintro ⟨_, S, hSY, rfl⟩
        obtain ⟨_, j, hjA, rfl⟩ := (AXIOMS.sep_iff _ _ S).mp hSY
        have h9 := WAYBEL_5.th9 hFF_fun hFF_fy hg_fun hg (hFF_dom ▸ hjA)
        refine ⟨j, hFg_dom ▸ hjA, ?_⟩
        rw [h9.2.1, PBOOLE.msLambda_apply _ hjA, PBOOLE.msLambda_apply _ (hg_app j hjA)]
    refine ⟨?_, hU_sub_X, hU_in_inf⟩
    rw [hrng_eq, ← lm1 hLC hLP hYfam_sub, hunion_Yfam]
  have hsets_eq : RELAT_1.rng (WAYBEL_5.Infs (FUNCT_6.Frege FF) L) =
      extOuter X L f (YELLOW_0.inf A IP) := by
    apply TARSKI.extensionality; intro w
    rw [(WAYBEL_5.th13 (F := FUNCT_6.Frege FF) (L := L)).2, extOuter, AXIOMS.sep_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨heq, hUX, hUinf⟩ := hFrege_inf g hg
      rw [heq]
      exact ⟨(YELLOW_0.def10 (YELLOW_0.th17 hLC hLP.2.2 _).2).1,
        TARSKI.union (RELAT_1.rng g), hUX, hUinf, rfl⟩
    · rintro ⟨_, Y, hYX, hYinf, rfl⟩
      let g := FUNCOP_1.mapsTo A Y
      have hg_fun : FUNCT_1.isFunction g := FUNCOP_1.mapsTo_isFunction A Y
      have hg_dom : RELAT_1.dom g = A := (FUNCOP_1.th13 A Y).1
      have hg_prod : g ∈ CARD_3.product K := by
        rw [CARD_3.th9 hK_fun hg_fun]
        refine ⟨by rw [hg_dom, hK_dom], fun j hj => ?_⟩
        rw [hK_dom] at hj
        rw [FUNCOP_1.th7 hj, FUNCT_1.th18 hj]
        exact (SETFAM_1.def1 hAne).mp (hinfA_eq ▸ hYinf) j hj
      have hg_domF : g ∈ RELAT_1.dom (FUNCT_6.Frege FF) := by
        rw [(FUNCT_6.def7 FF).1, hdoms_eq]; exact hg_prod
      have hUg : TARSKI.union (RELAT_1.rng g) = Y := by
        rw [FUNCOP_1.th8 hAne]
        exact ZFMISC_1.th25
      refine ⟨g, hg_domF, ?_⟩
      rw [(hFrege_inf g hg_domF).1, hUg]
  rw [hsets_eq]

/-- Cluster registration: for a continuous complete non-empty poset `L` and
`f : FixedUltraFilters X → L`, `f-extension_to_hom` is `infs-preserving`. -/
theorem reg_extensionToHom_infs {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hLP : ORDERS_2.isPoset L)
    (hLC : LATTICE3.isCompletePoset L) (hLcont : WAYBEL_3.isContinuous L)
    (f : TarskiSet.{u}) :
    WAYBEL_0.isInfsPreserving
      (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) L (extensionToHom X L f) := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  intro A hA _
  refine ⟨(YELLOW_0.th17 hLC hLP.2.2 _).2, ?_⟩
  by_cases hAne : A = (∅ : TarskiSet.{u})
  · subst hAne
    have himg_emp : RELAT_1.image (extensionToHom X L f) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro y
      rw [RELAT_1.def13]
      exact ⟨fun ⟨_, _, h⟩ => False.elim ((XBOOLE_0.empty_iff _).mp h),
        fun h => False.elim ((XBOOLE_0.empty_iff _).mp h)⟩
    rw [himg_emp, inf_empty_eq_Top hLC hLP, inf_empty_eq_Top hIPC hIPP, th13 hLP hLC f]
  · exact extensionToHom_preserves_nonempty_inf hLne hLP hLC hLcont hA hAne

/-- `WAYBEL22:14` (`Th14`): `f-extension_to_hom | FixedUltraFilters X = f`. -/
theorem th14 {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f (FixedUltraFilters X) L.carrier) :
    RELAT_1.restrict (extensionToHom X L f) (FixedUltraFilters X) = f := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  let F := extensionToHom X L f
  have hF_fo : FUNCT_2.isFunctionOf F IP.carrier L.carrier := extensionToHom_isFunctionOf hLP hLC f
  have hF_fun : FUNCT_1.isFunction F := FUNCT_2.functionOf_isFunction hF_fo
  have hF_dom : RELAT_1.dom F = IP.carrier := FUNCT_2.functionOf_dom_eq hF_fo hLne
  have hf_fun : FUNCT_1.isFunction f := FUNCT_2.functionOf_isFunction hf
  have hf_dom : RELAT_1.dom f = FixedUltraFilters X := FUNCT_2.functionOf_dom_eq hf hLne
  have hf_rng : RELAT_1.rng f ⊆ L.carrier := FUNCT_2.functionOf_rng_sub hf
  have hFUF_sub : FixedUltraFilters X ⊆ IP.carrier := th9 X
  apply FUNCT_1.th2
  · exact FUNCT_1.restrict_isFunction hF_fun
  · exact hf_fun
  · rw [RELAT_1.th61, hF_dom, hf_dom, binter_eq_right hFUF_sub]
  · intro xf hxf
    rw [RELAT_1.th61, hF_dom, binter_eq_right hFUF_sub] at hxf
    rw [FUNCT_1.th49 hF_fun.2 hxf, extensionToHom_apply (hFUF_sub xf hxf)]
    obtain ⟨y, hyX, rfl⟩ := mem_FixedUltraFilters.mp hxf
    let fxf := FUNCT_1.apply f (WAYBEL_0.uparrowPt BP (TARSKI.singleton y))
    have hfxf_mem : fxf ∈ L.carrier :=
      hf_rng _ ((FUNCT_1.def3 hf_fun.2).mpr ⟨_, hf_dom ▸ hxf, rfl⟩)
    have hub : LATTICE3.isSetLEThan L (extOuter X L f (WAYBEL_0.uparrowPt BP (TARSKI.singleton y))) fxf := by
      intro b _ hb
      obtain ⟨_, Y, _, hY_up, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hb
      have hyY : y ∈ Y := ((mem_uparrowPt_singleton_BoolePoset hyX).mp hY_up).2
      have hfxf_in : fxf ∈ extInner X L f Y :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hfxf_mem, y, hyY, rfl⟩
      exact (YELLOW_0.def10 (YELLOW_0.th17 hLC hLP.2.2 _).2).2.1 fxf hfxf_mem hfxf_in
    have hmem : fxf ∈ extOuter X L f (WAYBEL_0.uparrowPt BP (TARSKI.singleton y)) := by
      have hysub : TARSKI.singleton y ⊆ X := fun w hw => by rw [(TARSKI.def1 y w).mp hw]; exact hyX
      have hy_up : TARSKI.singleton y ∈ WAYBEL_0.uparrowPt BP (TARSKI.singleton y) :=
        (mem_uparrowPt_singleton_BoolePoset hyX).mpr ⟨hysub, (TARSKI.def1 y y).mpr rfl⟩
      have hinner_eq : extInner X L f (TARSKI.singleton y) = TARSKI.singleton fxf := by
        apply TARSKI.extensionality; intro p
        rw [extInner, AXIOMS.sep_iff, TARSKI.def1]
        constructor
        · rintro ⟨_, z, hz, rfl⟩
          rw [(TARSKI.def1 y z).mp hz]
        · rintro rfl
          exact ⟨hfxf_mem, y, (TARSKI.def1 y y).mpr rfl, rfl⟩
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨hfxf_mem, TARSKI.singleton y, hysub, hy_up, ?_⟩
      rw [hinner_eq, (YELLOW_0.th39 hLP.1 hLP.2.2 hfxf_mem).2]
    have hsup_ex := (YELLOW_0.th17 hLC hLP.2.2 (extOuter X L f (WAYBEL_0.uparrowPt BP (TARSKI.singleton y)))).1
    have hsup_mem : YELLOW_0.sup (extOuter X L f (WAYBEL_0.uparrowPt BP (TARSKI.singleton y))) L ∈ L.carrier :=
      (YELLOW_0.def9 hsup_ex).1
    have hle1 : ORDERS_2.le L
        (YELLOW_0.sup (extOuter X L f (WAYBEL_0.uparrowPt BP (TARSKI.singleton y))) L) fxf :=
      (YELLOW_0.def9 hsup_ex).2.2.1 fxf hfxf_mem hub
    have hle2 : ORDERS_2.le L
        fxf (YELLOW_0.sup (extOuter X L f (WAYBEL_0.uparrowPt BP (TARSKI.singleton y))) L) :=
      (YELLOW_0.def9 hsup_ex).2.1 fxf hfxf_mem hmem
    exact hLP.2.2 _ _ hsup_mem hfxf_mem hle1 hle2

/-- `WAYBEL22:15` (`Th15`): Uniqueness of the `CLHomomorphism` extending `f`:
if `h : InclPoset (Filt (BoolePoset X)) → L` is a `CLHomomorphism` with
`h | FixedUltraFilters X = f`, then `h = f-extension_to_hom`. -/
theorem th15 {X : TarskiSet.{u}} {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L)
    {f : TarskiSet.{u}}
    {h : TarskiSet.{u}}
    (hh : WAYBEL16.isCLHomomorphism
      (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) L h)
    (hres : RELAT_1.restrict h (FixedUltraFilters X) = f) :
    h = extensionToHom X L f := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have hh_fun : FUNCT_1.isFunction h := FUNCT_2.functionOf_isFunction hh.1
  have hh_dom : RELAT_1.dom h = IP.carrier := FUNCT_2.functionOf_dom_eq hh.1 hLne
  have hh_rng : RELAT_1.rng h ⊆ L.carrier := FUNCT_2.functionOf_rng_sub hh.1
  have hF_fo : FUNCT_2.isFunctionOf (extensionToHom X L f) IP.carrier L.carrier :=
    extensionToHom_isFunctionOf hLP hLC f
  have hF_fun : FUNCT_1.isFunction (extensionToHom X L f) := FUNCT_2.functionOf_isFunction hF_fo
  have hF_dom : RELAT_1.dom (extensionToHom X L f) = IP.carrier := FUNCT_2.functionOf_dom_eq hF_fo hLne
  apply FUNCT_1.th2 hh_fun hF_fun
  · rw [hh_dom, hF_dom]
  · intro Fi hFi_dom
    have hFi : Fi ∈ IP.carrier := hh_dom ▸ hFi_dom
    rw [extensionToHom_apply hFi]
    let A := AXIOMS.sep IP.carrier
      (fun w => ∃ Y, Y ⊆ X ∧ Y ∈ Fi ∧ w = YELLOW_0.inf (ufImage X Y) IP)
    have hA_sub : A ⊆ IP.carrier := fun w hw => ((AXIOMS.sep_iff _ _ w).mp hw).1
    have hFi_filt := mem_Filt_iff.mp hFi
    have hA_ne : A ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨Y0, hY0⟩ := XBOOLE_0.th7 hFi_filt.2.2.1
      have hY0X : Y0 ⊆ X := (ZFMISC_1.def1 _ _).mp (hFi_filt.1 Y0 hY0)
      intro hemp
      have hmem : YELLOW_0.inf (ufImage X Y0) IP ∈ A :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 (YELLOW_0.th17 hIPC hIPP.2.2 _).2).1, Y0, hY0X, hY0, rfl⟩
      rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
    have hA_dir : WAYBEL_0.isDirected IP A := by
      intro w1 w2 _ _ hw1 hw2
      obtain ⟨_, Y1, hY1X, hY1Fi, rfl⟩ := (AXIOMS.sep_iff _ _ w1).mp hw1
      obtain ⟨_, Y2, hY2X, hY2Fi, rfl⟩ := (AXIOMS.sep_iff _ _ w2).mp hw2
      have hY1_BP : Y1 ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hY1X
      have hY2_BP : Y2 ∈ BP.carrier := (ZFMISC_1.def1 _ _).mpr hY2X
      obtain ⟨Y3, hY3_BP, hY3Fi, hle1, hle2⟩ := hFi_filt.2.2.2.2 Y1 Y2 hY1_BP hY2_BP hY1Fi hY2Fi
      have hY3X : Y3 ⊆ X := (ZFMISC_1.def1 _ _).mp hY3_BP
      have hY3_sub1 : Y3 ⊆ Y1 := (YELLOW_1.th2 hY3_BP hY1_BP).mp hle1
      have hY3_sub2 : Y3 ⊆ Y2 := (YELLOW_1.th2 hY3_BP hY2_BP).mp hle2
      have hw3_mem : YELLOW_0.inf (ufImage X Y3) IP ∈ IP.carrier :=
        (YELLOW_0.def10 (YELLOW_0.th17 hIPC hIPP.2.2 _).2).1
      refine ⟨YELLOW_0.inf (ufImage X Y3) IP, hw3_mem,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hw3_mem, Y3, hY3X, hY3Fi, rfl⟩, ?_, ?_⟩
      · exact YELLOW_0.th35 (fun G hG => by
          obtain ⟨z, hz3, rfl⟩ := (mem_ufImage hY3X).mp hG
          exact (mem_ufImage hY1X).mpr ⟨z, hY3_sub1 z hz3, rfl⟩)
          (YELLOW_0.th17 hIPC hIPP.2.2 _).2 (YELLOW_0.th17 hIPC hIPP.2.2 _).2
      · exact YELLOW_0.th35 (fun G hG => by
          obtain ⟨z, hz3, rfl⟩ := (mem_ufImage hY3X).mp hG
          exact (mem_ufImage hY2X).mpr ⟨z, hY3_sub2 z hz3, rfl⟩)
          (YELLOW_0.th17 hIPC hIPP.2.2 _).2 (YELLOW_0.th17 hIPC hIPP.2.2 _).2
    have hsup_pres := hh.2.1 A hA_sub hA_ne hA_dir (YELLOW_0.th17 hIPC hIPP.2.2 A).1
    have hFi_eq : Fi = YELLOW_0.sup A IP := th11 hFi
    rw [hFi_eq, ← hsup_pres.2]
    have himg_uf : ∀ Y, Y ⊆ X → RELAT_1.image h (ufImage X Y) = extInner X L f Y := fun Y hYX => by
      apply TARSKI.extensionality; intro v
      rw [FUNCT_1.def6 hh_fun.2, extInner, AXIOMS.sep_iff]
      constructor
      · rintro ⟨G, hG_dom, hGuf, rfl⟩
        obtain ⟨z, hzY, rfl⟩ := (mem_ufImage hYX).mp hGuf
        have hG_FUF : WAYBEL_0.uparrowPt BP (TARSKI.singleton z) ∈ FixedUltraFilters X :=
          mem_FixedUltraFilters.mpr ⟨z, hYX z hzY, rfl⟩
        have hvL : FUNCT_1.apply h (WAYBEL_0.uparrowPt BP (TARSKI.singleton z)) ∈ L.carrier :=
          hh_rng _ ((FUNCT_1.def3 hh_fun.2).mpr ⟨_, hG_dom, rfl⟩)
        exact ⟨hvL, z, hzY, by rw [← hres, FUNCT_1.th49 hh_fun.2 hG_FUF]⟩
      · rintro ⟨_, z, hzY, rfl⟩
        have hG_FUF : WAYBEL_0.uparrowPt BP (TARSKI.singleton z) ∈ FixedUltraFilters X :=
          mem_FixedUltraFilters.mpr ⟨z, hYX z hzY, rfl⟩
        refine ⟨WAYBEL_0.uparrowPt BP (TARSKI.singleton z),
          hh_dom ▸ th9 X _ hG_FUF, (mem_ufImage hYX).mpr ⟨z, hzY, rfl⟩, ?_⟩
        rw [← hres, FUNCT_1.th49 hh_fun.2 hG_FUF]
    have himgA : RELAT_1.image h A = extOuter X L f Fi := by
      apply TARSKI.extensionality; intro w
      rw [FUNCT_1.def6 hh_fun.2, extOuter, AXIOMS.sep_iff]
      constructor
      · rintro ⟨a, _, haA, rfl⟩
        obtain ⟨_, Y, hYX, hYFi, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp haA
        have huf_sub : ufImage X Y ⊆ IP.carrier := fun G hG =>
          th9 X G ((AXIOMS.sep_iff _ _ G).mp hG).1
        have hinf_pres := hh.2.2 (ufImage X Y) huf_sub (YELLOW_0.th17 hIPC hIPP.2.2 _).2
        rw [← hinf_pres.2, himg_uf Y hYX]
        exact ⟨(YELLOW_0.def10 (YELLOW_0.th17 hLC hLP.2.2 _).2).1, Y, hYX, hYFi, rfl⟩
      · rintro ⟨_, Y, hYX, hYFi, rfl⟩
        have huf_sub : ufImage X Y ⊆ IP.carrier := fun G hG =>
          th9 X G ((AXIOMS.sep_iff _ _ G).mp hG).1
        have ha_mem : YELLOW_0.inf (ufImage X Y) IP ∈ IP.carrier :=
          (YELLOW_0.def10 (YELLOW_0.th17 hIPC hIPP.2.2 _).2).1
        have hinf_pres := hh.2.2 (ufImage X Y) huf_sub (YELLOW_0.th17 hIPC hIPP.2.2 _).2
        refine ⟨YELLOW_0.inf (ufImage X Y) IP, hh_dom ▸ ha_mem,
          (AXIOMS.sep_iff _ _ _).mpr ⟨ha_mem, Y, hYX, hYFi, rfl⟩, ?_⟩
        rw [← hinf_pres.2, himg_uf Y hYX]
    rw [himgA, ← hFi_eq]

/-- `WAYBEL22:16` (`Th16`): `FixedUltraFilters X` is a free generating set of
`InclPoset (Filt (BoolePoset X))`. -/
theorem th16 (X : TarskiSet.{u}) :
    isFreeGenSetOf (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X)))
      (FixedUltraFilters X) := by
  intro T hTne hTP hTC hTcont f hf
  refine ⟨extensionToHom X T f, ?_, th14 hTne hTP hTC hf,
    fun h' hh' hres => th15 hTne hTP hTC hh' hres⟩
  exact ⟨extensionToHom_isFunctionOf hTP hTC f,
    reg_extensionToHom_dsp hTne hTP hTC f,
    reg_extensionToHom_infs hTne hTP hTC hTcont f⟩

-- =========================================================================
-- Section 6: Representation Theorem for Free Continuous Lattices (Th17–Th18)
-- =========================================================================

/-- Helper: an infs-preserving function between complete posets is monotone. -/
private theorem infsPreserving_isMonotone {S T : RelStr.{u}}
    (hSP : ORDERS_2.isPoset S) (hSC : LATTICE3.isCompletePoset S)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {h : TarskiSet.{u}} (hfo : FUNCT_2.isFunctionOf h S.carrier T.carrier)
    (hinfs : WAYBEL_0.isInfsPreserving S T h) :
    ORDERS_3.isMonotone S T h := by
  have hfun := FUNCT_2.functionOf_isFunction hfo
  have hdom : RELAT_1.dom h = S.carrier := FUNCT_2.functionOf_dom_eq hfo hTne
  have hrng : RELAT_1.rng h ⊆ T.carrier := FUNCT_2.functionOf_rng_sub hfo
  intro x y hx hy hxy
  have hsub : TARSKI.upair x y ⊆ S.carrier := fun u hu =>
    (TARSKI.def2 x y u).mp hu |>.elim (· ▸ hx) (· ▸ hy)
  have hex : YELLOW_0.exInfOf (TARSKI.upair x y) S := (YELLOW_0.th17 hSC hSP.2.2 _).2
  have hinf_eq : YELLOW_0.inf (TARSKI.upair x y) S = x := by
    have hmem : YELLOW_0.inf (TARSKI.upair x y) S ∈ S.carrier := (YELLOW_0.def10 hex).1
    have hle1 : ORDERS_2.le S (YELLOW_0.inf (TARSKI.upair x y) S) x :=
      (YELLOW_0.def10 hex).2.1 x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl))
    have hle2 : ORDERS_2.le S x (YELLOW_0.inf (TARSKI.upair x y) S) :=
      (YELLOW_0.def10 hex).2.2.1 x hx (fun u _ hu => by
        rcases (TARSKI.def2 x y u).mp hu with rfl | rfl
        · exact hSP.1 _ hx
        · exact hxy)
    exact hSP.2.2 _ _ hmem hx hle1 hle2
  have hpres := hinfs (TARSKI.upair x y) hsub hex
  rw [hinf_eq] at hpres
  have hhy_in : FUNCT_1.apply h y ∈ RELAT_1.image h (TARSKI.upair x y) :=
    (FUNCT_1.def6 hfun.2).mpr ⟨y, hdom ▸ hy, (TARSKI.def2 x y y).mpr (Or.inr rfl), rfl⟩
  have hhy_T : FUNCT_1.apply h y ∈ T.carrier :=
    hrng _ ((FUNCT_1.def3 hfun.2).mpr ⟨y, hdom ▸ hy, rfl⟩)
  rw [← hpres.2]
  exact (YELLOW_0.def10 hpres.1).2.1 _ hhy_T hhy_in

/-- `WAYBEL22:17` (`Th17`): If `F is_FreeGen_set_of L`, `G is_FreeGen_set_of M`, and
`card F = card G`, then `L` and `M` are isomorphic. -/
theorem th17 {L M : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hLP : ORDERS_2.isPoset L)
    (hLC : LATTICE3.isCompletePoset L) (hLcont : WAYBEL_3.isContinuous L)
    (hMne : M.carrier ≠ (∅ : TarskiSet.{u})) (hMP : ORDERS_2.isPoset M)
    (hMC : LATTICE3.isCompletePoset M) (hMcont : WAYBEL_3.isContinuous M)
    {F G : TarskiSet.{u}}
    (hF : isFreeGenSetOf L F) (hG : isFreeGenSetOf M G)
    (hcard : CARD_1.card F = CARD_1.card G) :
    WAYBEL_1.areIsomorphic L M := by
  have hFsub : F ⊆ L.carrier := th7 hLne hLP hLC hLcont hF
  have hGsub : G ⊆ M.carrier := th7 hMne hMP hMC hMcont hG
  obtain ⟨f, hf_fun, hf_inj, hf_dom, hf_rng⟩ := (WELLORD2.are_equipotent_fun F G).mp ((CARD_1.th5 F G).mpr hcard)
  have hf_fo : FUNCT_2.isFunctionOf f F M.carrier :=
    FUNCT_2.functionOf_of hf_fun hf_dom (fun y hy => hGsub y (hf_rng ▸ hy))
  obtain ⟨hf_ext, hhf_ext, hhf_res, _⟩ := hF M hMne hMP hMC hMcont f hf_fo
  have hhf_fun := FUNCT_2.functionOf_isFunction hhf_ext.1
  have hhf_dom : RELAT_1.dom hf_ext = L.carrier := FUNCT_2.functionOf_dom_eq hhf_ext.1 hMne
  have hhf_rng : RELAT_1.rng hf_ext ⊆ M.carrier := FUNCT_2.functionOf_rng_sub hhf_ext.1
  -- Inverse bijection f⁻¹ : G → F ⊆ L.carrier
  let g := FUNCT_1.inv f
  have hg_fun : FUNCT_1.isFunction g := FUNCT_1.inv_isFunction hf_fun hf_inj
  have hg_dom : RELAT_1.dom g = G := (FUNCT_1.th33 hf_inj).1.symm.trans hf_rng
  have hg_rng : RELAT_1.rng g = F := (FUNCT_1.th33 hf_inj).2.symm.trans hf_dom
  have hg_fo : FUNCT_2.isFunctionOf g G L.carrier :=
    FUNCT_2.functionOf_of hg_fun hg_dom (fun x hx => hFsub x (hg_rng ▸ hx))
  obtain ⟨hg_ext, hhg_ext, hhg_res, _⟩ := hG L hLne hLP hLC hLcont g hg_fo
  have hhg_fun := FUNCT_2.functionOf_isFunction hhg_ext.1
  have hhg_dom : RELAT_1.dom hg_ext = M.carrier := FUNCT_2.functionOf_dom_eq hhg_ext.1 hLne
  have hhg_rng : RELAT_1.rng hg_ext ⊆ L.carrier := FUNCT_2.functionOf_rng_sub hhg_ext.1
  -- (hf_ext * hg_ext) | F = id F → hf_ext * hg_ext = id L.carrier
  have hcomp1 : WAYBEL16.isCLHomomorphism L L (RELAT_1.comp hf_ext hg_ext) :=
    th2 hLP hMne hLne hhf_ext hhg_ext
  have hcomp1_fun := FUNCT_2.functionOf_isFunction hcomp1.1
  have hcomp1_dom : RELAT_1.dom (RELAT_1.comp hf_ext hg_ext) = L.carrier :=
    FUNCT_2.functionOf_dom_eq hcomp1.1 hLne
  have hcomp1_res : RELAT_1.restrict (RELAT_1.comp hf_ext hg_ext) F = RELAT_1.id F := by
    apply FUNCT_1.th2
    · exact FUNCT_1.restrict_isFunction hcomp1_fun
    · exact FUNCT_1.id_isFunction F
    · rw [RELAT_1.th61, hcomp1_dom, RELAT_1.th45.1, binter_eq_right hFsub]
    · intro x hx
      rw [RELAT_1.th61, hcomp1_dom, binter_eq_right hFsub] at hx
      rw [FUNCT_1.th49 hcomp1_fun.2 hx, FUNCT_1.th18 hx]
      have hx_dom : x ∈ RELAT_1.dom hf_ext := hhf_dom ▸ hFsub x hx
      rw [FUNCT_1.th13 hhf_fun.2 hhg_fun.2 hx_dom]
      have hfx : FUNCT_1.apply hf_ext x = FUNCT_1.apply f x := by
        rw [← hhf_res, FUNCT_1.th49 hhf_fun.2 hx]
      rw [hfx]
      have hfx_G : FUNCT_1.apply f x ∈ G := by
        rw [← hf_rng]; exact (FUNCT_1.def3 hf_fun.2).mpr ⟨x, hf_dom ▸ hx, rfl⟩
      have hgfx : FUNCT_1.apply hg_ext (FUNCT_1.apply f x) = FUNCT_1.apply g (FUNCT_1.apply f x) := by
        rw [← hhg_res, FUNCT_1.th49 hhg_fun.2 hfx_G]
      rw [hgfx]
      exact (FUNCT_1.th34 hf_fun hf_inj (hf_dom ▸ hx)).1
  have hcomp1_id : RELAT_1.comp hf_ext hg_ext = RELAT_1.id L.carrier :=
    th8 hLne hLP hLC hLcont hF hcomp1 hcomp1_res
  -- (hg_ext * hf_ext) | G = id G → hg_ext * hf_ext = id M.carrier
  have hcomp2 : WAYBEL16.isCLHomomorphism M M (RELAT_1.comp hg_ext hf_ext) :=
    th2 hMP hLne hMne hhg_ext hhf_ext
  have hcomp2_fun := FUNCT_2.functionOf_isFunction hcomp2.1
  have hcomp2_dom : RELAT_1.dom (RELAT_1.comp hg_ext hf_ext) = M.carrier :=
    FUNCT_2.functionOf_dom_eq hcomp2.1 hMne
  have hcomp2_res : RELAT_1.restrict (RELAT_1.comp hg_ext hf_ext) G = RELAT_1.id G := by
    apply FUNCT_1.th2
    · exact FUNCT_1.restrict_isFunction hcomp2_fun
    · exact FUNCT_1.id_isFunction G
    · rw [RELAT_1.th61, hcomp2_dom, RELAT_1.th45.1, binter_eq_right hGsub]
    · intro y hy
      rw [RELAT_1.th61, hcomp2_dom, binter_eq_right hGsub] at hy
      rw [FUNCT_1.th49 hcomp2_fun.2 hy, FUNCT_1.th18 hy]
      have hy_dom : y ∈ RELAT_1.dom hg_ext := hhg_dom ▸ hGsub y hy
      rw [FUNCT_1.th13 hhg_fun.2 hhf_fun.2 hy_dom]
      have hgy : FUNCT_1.apply hg_ext y = FUNCT_1.apply g y := by
        rw [← hhg_res, FUNCT_1.th49 hhg_fun.2 hy]
      rw [hgy]
      have hgy_F : FUNCT_1.apply g y ∈ F := by
        rw [← hg_rng]; exact (FUNCT_1.def3 hg_fun.2).mpr ⟨y, hg_dom ▸ hy, rfl⟩
      have hfgy : FUNCT_1.apply hf_ext (FUNCT_1.apply g y) = FUNCT_1.apply f (FUNCT_1.apply g y) := by
        rw [← hhf_res, FUNCT_1.th49 hhf_fun.2 hgy_F]
      rw [hfgy]
      exact (FUNCT_1.th35 hf_fun hf_inj (hf_rng ▸ hy)).1
  have hcomp2_id : RELAT_1.comp hg_ext hf_ext = RELAT_1.id M.carrier :=
    th8 hMne hMP hMC hMcont hG hcomp2 hcomp2_res
  -- Both hf_ext and hg_ext are monotone
  have hhf_mono : ORDERS_3.isMonotone L M hf_ext :=
    infsPreserving_isMonotone hLP hLC hMne hhf_ext.1 hhf_ext.2.2
  have hhg_mono : ORDERS_3.isMonotone M L hg_ext :=
    infsPreserving_isMonotone hMP hMC hLne hhg_ext.1 hhg_ext.2.2
  -- Show WAYBEL_0.isIsomorphic L M hf_ext via WAYBEL_0.th66
  refine ⟨hf_ext, hhf_ext.1, (WAYBEL_0.th66 hLne hMne hhf_ext.1).mpr ⟨?_, ?_, ?_⟩⟩
  · -- one-to-one
    intro x1 x2 hx1 hx2 heq
    have h1 : FUNCT_1.apply (RELAT_1.comp hf_ext hg_ext) x1 = x1 := by
      rw [hcomp1_id, FUNCT_1.th18 (hhf_dom ▸ hx1)]
    have h2 : FUNCT_1.apply (RELAT_1.comp hf_ext hg_ext) x2 = x2 := by
      rw [hcomp1_id, FUNCT_1.th18 (hhf_dom ▸ hx2)]
    rw [← h1, ← h2, FUNCT_1.th13 hhf_fun.2 hhg_fun.2 hx1, FUNCT_1.th13 hhf_fun.2 hhg_fun.2 hx2, heq]
  · -- rng hf_ext = M.carrier
    apply TARSKI.extensionality; intro y
    constructor
    · exact fun hy => hhf_rng y hy
    · intro hyM
      have hy_dom : y ∈ RELAT_1.dom hg_ext := hhg_dom ▸ hyM
      have hgy_L : FUNCT_1.apply hg_ext y ∈ L.carrier :=
        hhg_rng _ ((FUNCT_1.def3 hhg_fun.2).mpr ⟨y, hy_dom, rfl⟩)
      have hfg : FUNCT_1.apply hf_ext (FUNCT_1.apply hg_ext y) = y := by
        rw [← FUNCT_1.th13 hhg_fun.2 hhf_fun.2 hy_dom, hcomp2_id, FUNCT_1.th18 hyM]
      exact (FUNCT_1.def3 hhf_fun.2).mpr ⟨FUNCT_1.apply hg_ext y, hhf_dom ▸ hgy_L, hfg.symm⟩
  · -- x ≤ y ↔ hf_ext.x ≤ hf_ext.y
    intro x1 x2 hx1 hx2
    constructor
    · exact fun hle => hhf_mono x1 x2 hx1 hx2 hle
    · intro hle
      have h1 : FUNCT_1.apply hg_ext (FUNCT_1.apply hf_ext x1) = x1 := by
        rw [← FUNCT_1.th13 hhf_fun.2 hhg_fun.2 (hhf_dom ▸ hx1), hcomp1_id, FUNCT_1.th18 hx1]
      have h2 : FUNCT_1.apply hg_ext (FUNCT_1.apply hf_ext x2) = x2 := by
        rw [← FUNCT_1.th13 hhf_fun.2 hhg_fun.2 (hhf_dom ▸ hx2), hcomp1_id, FUNCT_1.th18 hx2]
      have hfx1 : FUNCT_1.apply hf_ext x1 ∈ M.carrier :=
        hhf_rng _ ((FUNCT_1.def3 hhf_fun.2).mpr ⟨x1, hhf_dom ▸ hx1, rfl⟩)
      have hfx2 : FUNCT_1.apply hf_ext x2 ∈ M.carrier :=
        hhf_rng _ ((FUNCT_1.def3 hhf_fun.2).mpr ⟨x2, hhf_dom ▸ hx2, rfl⟩)
      rw [← h1, ← h2]
      exact hhg_mono _ _ hfx1 hfx2 hle

/-- `WAYBEL22:18` (`Th18`, Representation Theorem for Free Continuous Lattices):
If `G` is a free generating set of a continuous complete non-empty poset `L` with
`card G = card X`, then `L` is isomorphic to `InclPoset (Filt (BoolePoset X))`. -/
theorem th18 {L : RelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hLP : ORDERS_2.isPoset L)
    (hLC : LATTICE3.isCompletePoset L) (hLcont : WAYBEL_3.isContinuous L)
    {G X : TarskiSet.{u}}
    (hG : isFreeGenSetOf L G) (hcard : CARD_1.card G = CARD_1.card X) :
    WAYBEL_1.areIsomorphic L (YELLOW_1.InclPoset (WAYBEL_0.Filt (YELLOW_1.BoolePoset X))) := by
  let BP := YELLOW_1.BoolePoset X
  let IP := YELLOW_1.InclPoset (WAYBEL_0.Filt BP)
  have hBPne : BP.carrier ≠ (∅ : TarskiSet.{u}) := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBPP : ORDERS_2.isPoset BP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBPC : LATTICE3.isCompletePoset BP := YELLOW_1.BoolePoset_complete X
  have hBPinf : LATTICE3.withInfima BP := complete_withInfima (YELLOW_1.BoolePoset_nonempty_poset X).1 hBPC hBPP.2.2
  have hBPub : YELLOW_0.isUpperBounded BP := complete_isUpperBounded hBPC
  have hIPne : IP.carrier ≠ (∅ : TarskiSet.{u}) := by
    intro hemp
    have hmem : BP.carrier ∈ IP.carrier := mem_Filt_iff.mpr ⟨fun _ h => h, ⟨fun _ h => h, hBPne,
      fun _ _ _ hb _ _ => hb,
      fun a b ha hb _ _ => by
        obtain ⟨c, hc, hca, hcb, _⟩ := hBPinf.2 a b ha hb
        exact ⟨c, hc, hc, hca, hcb⟩⟩⟩
    rw [hemp] at hmem; exact (XBOOLE_0.empty_iff _).mp hmem
  have hIPP : ORDERS_2.isPoset IP := YELLOW_1.InclPoset_poset _
  have hIPC : LATTICE3.isCompletePoset IP := WAYBEL16.InclPoset_Filt_complete hBPP hBPinf hBPub
  have hIPcont : WAYBEL_3.isContinuous IP := reg_InclPoset_Filt_continuous hBPne hBPP hBPinf hBPub
  exact th17 hLne hLP hLC hLcont hIPne hIPP hIPC hIPcont hG (th16 X) (hcard.trans (th10 X).symm)

end WAYBEL22
