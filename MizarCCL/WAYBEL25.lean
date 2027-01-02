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
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_5
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCT_7
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.CLASSES1
public import MizarCCL.PBOOLE
public import MizarCCL.PRALG_1
public import MizarCCL.QUANTAL1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.CONNSP_2
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.T_0TOPSP
public import MizarCCL.TMAP_1
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_6
public import MizarCCL.YELLOW_8
public import MizarCCL.YELLOW_9
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL11
public import MizarCCL.WAYBEL14
public import MizarCCL.WAYBEL15
public import MizarCCL.EQUATION
public import MizarCCL.WAYBEL17
public import MizarCCL.WAYBEL18
public import MizarCCL.WAYBEL20
public import MizarCCL.WAYBEL21
public import MizarCCL.WAYBEL24
public import MizarCCL.YELLOW14

/-!
# WAYBEL25: Injective Spaces, Part II

Full Lean 4 translation of Mizar MML article `WAYBEL25`
("Injective Spaces, Part II" by Artur Korniłowicz and Jarosław Gryko).
-/

@[expose] public section

namespace WAYBEL25

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun hx => XBOOLE_0.emptySet_empty ⟨x, hx⟩

private theorem mem_ne {X x : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h0 => not_mem_empty x (h0 ▸ hx)

private theorem zero0_ne_one1 : (∅ : TarskiSet.{u}) ≠ TARSKI.singleton (∅ : TarskiSet.{u}) := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at hm; exact not_mem_empty _ hm

private theorem mk_point {T : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.isPoint x T.toOneSorted :=
  Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩

private theorem cl_mem_iff {T : PRE_TOPC.TopStruct.{u}} {A x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    x ∈ PRE_TOPC.Cl T A ↔
      ∀ G, G ⊆ T.carrier → PRE_TOPC.isOpen T G → x ∈ G → ∃ y, y ∈ A ∧ y ∈ G := by
  rw [PRE_TOPC.th24 (mk_point hx)]
  constructor
  · intro ⟨_, hall⟩ G hGT hGo hxG
    have hnm := hall G hGT hGo hxG
    exact Classical.byContradiction fun hnone => hnm (TARSKI.th1 fun z => by
      rw [XBOOLE_0.def4]
      exact ⟨fun ⟨hzA, hzG⟩ => False.elim (hnone ⟨z, hzA, hzG⟩), fun hz => False.elim (not_mem_empty z hz)⟩)
  · intro hall
    refine ⟨mem_ne hx, fun G hGT hGo hxG hmiss => ?_⟩
    obtain ⟨y, hyA, hyG⟩ := hall G hGT hGo hxG
    exact not_mem_empty y (hmiss ▸ (XBOOLE_0.def4 A G y).mpr ⟨hyA, hyG⟩)

private theorem comp_isFunctionOf {A B C f g : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u})) (hCne : C ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A B) (hg : FUNCT_2.isFunctionOf g B C) :
    FUNCT_2.isFunctionOf (RELAT_1.comp f g) A C := by
  have hfdom : RELAT_1.dom f = A := FUNCT_2.functionOf_dom_eq hf hBne
  have hgdom : RELAT_1.dom g = B := FUNCT_2.functionOf_dom_eq hg hCne
  have hfn : FUNCT_1.isFunction (RELAT_1.comp f g) := FUNCT_1.comp_isFunction hf.1.1 hg.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp f g) = A := by
    apply TARSKI.th1; intro x
    rw [FUNCT_1.th11 hf.1.1.2, hfdom, hgdom]
    exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 hf hBne hx⟩⟩
  have hrng : RELAT_1.rng (RELAT_1.comp f g) ⊆ C := fun z hz => by
    obtain ⟨x, hxz⟩ := (RELAT_1.rng_iff _ z).mp hz
    obtain ⟨y, _, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).2
  exact FUNCT_2.functionOf_of hfn hdom hrng

private theorem comp_isContinuous {X Y Z : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hZne : Z.carrier ≠ (∅ : TarskiSet.{u}))
    {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hg : FUNCT_2.isFunctionOf g Y.carrier Z.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f) (hgc : PRE_TOPC.isContinuous Y Z g) :
    PRE_TOPC.isContinuous X Z (RELAT_1.comp f g) := by
  intro P hPZ hPcl
  have hinv : RELAT_1.invimage (RELAT_1.comp f g) P = RELAT_1.invimage f (RELAT_1.invimage g P) := by
    apply TARSKI.th1; intro x
    rw [RELAT_1.def14, RELAT_1.def14]
    constructor
    · rintro ⟨z, hxz, hzP⟩
      obtain ⟨y, hxy, hyz⟩ := (RELAT_1.def8 f g x z).mp hxz
      exact ⟨y, hxy, (RELAT_1.def14 g P y).mpr ⟨z, hyz, hzP⟩⟩
    · rintro ⟨y, hxy, hyinv⟩
      obtain ⟨z, hyz, hzP⟩ := (RELAT_1.def14 g P y).mp hyinv
      exact ⟨z, (RELAT_1.def8 f g x z).mpr ⟨y, hxy, hyz⟩, hzP⟩
  have hgP_sub : RELAT_1.invimage g P ⊆ Y.carrier := fun y hy => by
    obtain ⟨z, hyz, _⟩ := (RELAT_1.def14 g P y).mp hy
    exact (ZFMISC_1.th87.mp (hg.1.2 _ hyz)).1
  have _ := hYne; have _ := hZne; have _ := hf
  rw [hinv]
  exact hfc _ hgP_sub (hgc P hPZ hPcl)

private theorem isT0_of_isT0TopSpace {T : PRE_TOPC.TopStruct.{u}}
    (h : T_0TOPSP.isT0TopSpace T) : PRE_TOPC.isT0 T := h.2.2

/-! ## Section 1: Injective Spaces (`Th1`–`Th12`, `Def1`, Clusters) -/

/-- `WAYBEL25:1` — in `Sierpinski_Space`, `{0}` is closed. -/
theorem th1 :
    PRE_TOPC.isClosed WAYBEL18.Sierpinski_Space.{u} (TARSKI.singleton (∅ : TarskiSet.{u})) := by
  change (WAYBEL18.Sierpinski_Space.{u}.carrier \ TARSKI.singleton (∅ : TarskiSet.{u})) ∈
    WAYBEL18.Sierpinski_Space.{u}.topology
  have hdiff : WAYBEL18.Sierpinski_Space.{u}.carrier \ TARSKI.singleton (∅ : TarskiSet.{u}) =
      TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u})) := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5, TARSKI.def1, TARSKI.def1]
    change (z ∈ TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) ∧ z ≠ ∅) ↔ _
    rw [TARSKI.def2]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, Ne.symm zero0_ne_one1⟩
  rw [hdiff]
  change TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u})) ∈
    TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u}))) ∪ _
  exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))

/-- `WAYBEL25:2` — in `Sierpinski_Space`, `{1}` is not closed. -/
theorem th2 :
    ¬ PRE_TOPC.isClosed WAYBEL18.Sierpinski_Space.{u}
      (TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u}))) := by
  intro hcl
  change (WAYBEL18.Sierpinski_Space.{u}.carrier \ TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u}))) ∈
    WAYBEL18.Sierpinski_Space.{u}.topology at hcl
  have hdiff : WAYBEL18.Sierpinski_Space.{u}.carrier \ TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u})) =
      TARSKI.singleton (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5, TARSKI.def1, TARSKI.def1]
    change (z ∈ TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) ∧ z ≠ _) ↔ _
    rw [TARSKI.def2]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact False.elim (hne rfl)
    · rintro rfl; exact ⟨Or.inl rfl, zero0_ne_one1⟩
  rw [hdiff] at hcl
  rcases (XBOOLE_0.def3 _ _ _).mp hcl with h1 | h2
  · rcases (TARSKI.def2 _ _ _).mp h1 with h0 | h11
    · have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
      rw [h0] at hm; exact not_mem_empty _ hm
    · have hm : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mpr rfl
      rw [h11] at hm
      exact zero0_ne_one1 ((TARSKI.def1 _ _).mp hm)
  · have heq : TARSKI.singleton (∅ : TarskiSet.{u}) = WAYBEL18.Sierpinski_Space.{u}.carrier := (TARSKI.def1 _ _).mp h2
    have hm : TARSKI.singleton (∅ : TarskiSet.{u}) ∈ WAYBEL18.Sierpinski_Space.{u}.carrier :=
      (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
    rw [← heq] at hm
    exact zero0_ne_one1 ((TARSKI.def1 _ _).mp hm).symm

/-- Cluster registration: `Sierpinski_Space` is not `T_1`. -/
theorem reg_Sierpinski_non_T1 :
    ¬ PRE_TOPC.isT1 WAYBEL18.Sierpinski_Space.{u} := by
  intro hT1
  have h0m : (∅ : TarskiSet.{u}) ∈ WAYBEL18.Sierpinski_Space.{u}.carrier := (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  have h1m : TARSKI.singleton (∅ : TarskiSet.{u}) ∈ WAYBEL18.Sierpinski_Space.{u}.carrier := (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  obtain ⟨G, hGsub, hGo, h0G, h1C⟩ := hT1 _ _ (mk_point h0m) (mk_point h1m) zero0_ne_one1
  have h1notG : TARSKI.singleton (∅ : TarskiSet.{u}) ∉ G := ((XBOOLE_0.def5 _ _ _).mp h1C).2
  have hGeq : G = TARSKI.singleton (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro z
    rw [TARSKI.def1]
    constructor
    · intro hzG
      rcases (TARSKI.def2 _ _ z).mp (hGsub z hzG) with rfl | rfl
      · rfl
      · exact False.elim (h1notG hzG)
    · rintro rfl; exact h0G
  rw [hGeq] at hGo
  apply th2
  change (WAYBEL18.Sierpinski_Space.{u}.carrier \ TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u}))) ∈
    WAYBEL18.Sierpinski_Space.{u}.topology
  have hdiff : WAYBEL18.Sierpinski_Space.{u}.carrier \ TARSKI.singleton (TARSKI.singleton (∅ : TarskiSet.{u})) =
      TARSKI.singleton (∅ : TarskiSet.{u}) := by
    apply TARSKI.th1; intro z
    rw [XBOOLE_0.def5, TARSKI.def1, TARSKI.def1]
    change (z ∈ TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) ∧ z ≠ _) ↔ _
    rw [TARSKI.def2]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact False.elim (hne rfl)
    · rintro rfl; exact ⟨Or.inl rfl, zero0_ne_one1⟩
  rw [hdiff]; exact hGo

/-- Cluster registration: every complete Scott `TopLattice` is `T_0`. -/
theorem reg_complete_Scott_T0 {T : WAYBEL_9.TopRelStr.{u}}
    (hP : ORDERS_2.isPoset T.toRelStr) (hup : WAYBEL_0.isUpComplete T.toRelStr)
    (hSc : WAYBEL11.isScott T) :
    PRE_TOPC.isT0 T.toTopStruct := by
  intro x y hxpt hypt hsame
  rcases hxpt with ⟨hTe, hx0⟩ | ⟨_, hx⟩
  · rcases hypt with ⟨_, hy0⟩ | ⟨hTne, _⟩
    · exact TARSKI.th1 fun z => ⟨fun hz => False.elim (hx0 ⟨z, hz⟩), fun hz => False.elim (hy0 ⟨z, hz⟩)⟩
    · exact False.elim (hTne hTe)
  · rcases hypt with ⟨hTe, _⟩ | ⟨_, hy⟩
    · exact False.elim (hTe ⟨x, hx⟩)
    · exact Classical.byContradiction fun hne => by
        obtain ⟨O, hOT, hOo, hsep⟩ := WAYBEL11.th10 hP hup hSc x y hx hy hne
        rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 ((hsame O hOT hOo).mp h1)
        · exact h2 ((hsame O hOT hOo).mpr h1)

/-- Cluster registration: existence of an injective `T_0-TopSpace`. -/
theorem reg_exists_injective_T0 :
    ∃ T : PRE_TOPC.TopStruct.{u}, T_0TOPSP.isT0TopSpace T ∧ WAYBEL18.isInjective T :=
  ⟨WAYBEL18.Sierpinski_Space,
    ⟨mem_ne ((TARSKI.def2 (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) (∅ : TarskiSet.{u})).mpr (Or.inl rfl)),
     WAYBEL18.Sierpinski_Space_isTopSpace,
     WAYBEL18.Sierpinski_Space_isT0⟩,
    WAYBEL18.Sierpinski_Space_isInjective⟩

/-- `WAYBEL25:3` — for any Scott `TopAugmentation` `T` of `product (I --> BoolePoset 1)`,
`T.carrier = (product (I --> Sierpinski_Space)).carrier`. -/
theorem th3 {I : TarskiSet.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hAug : YELLOW_9.isTopAugmentation
      (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset WAYBEL18.one1.{u})))) T) :
    T.carrier = (WAYBEL18.productTop I (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u}))).carrier := by
  have hcar1 : T.carrier = (YELLOW_1.product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset WAYBEL18.one1.{u})))).carrier := by
    change T.toRelStr.carrier = _; rw [hAug]
  rw [hcar1]
  change CARD_3.product (PRALG_1.Carrier I _) = CARD_3.product (PRALG_1.Carrier I _)
  congr 1
  have hms1 : PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset WAYBEL18.one1.{u}))) :=
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have h1s1 : PRALG_1.isOneSortedYielding (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr (YELLOW_1.BoolePoset WAYBEL18.one1.{u}))) := by
    intro v hv
    exact ⟨(YELLOW_1.BoolePoset WAYBEL18.one1.{u}).toOneSorted, (YELLOW_1.BoolePoset WAYBEL18.one1.{u}).InternalRel,
      FUNCOP_1.th7 (hms1.2 ▸ hv)⟩
  have hms2 : PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u})) :=
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have h1s2 : PRALG_1.isOneSortedYielding (FUNCOP_1.mapsTo I (WAYBEL18.encodeTopStruct WAYBEL18.Sierpinski_Space.{u})) := by
    intro v hv
    exact ⟨WAYBEL18.Sierpinski_Space.toOneSorted, WAYBEL18.Sierpinski_Space.topology,
      FUNCOP_1.th7 (hms2.2 ▸ hv)⟩
  have hC1 := (PRALG_1.def13 hms1 h1s1).1
  have hC2 := (PRALG_1.def13 hms2 h1s2).1
  refine FUNCT_1.th2 hC1.1 hC2.1 (hC1.2.trans hC2.2.symm) (fun i hi => ?_)
  have hiI : i ∈ I := hC1.2 ▸ hi
  obtain ⟨S1, _, hS1j, hS1eq⟩ := (PRALG_1.def13 hms1 h1s1).2 i hiI
  obtain ⟨S2, _, hS2j, hS2eq⟩ := (PRALG_1.def13 hms2 h1s2).2 i hiI
  have hS1c : S1.carrier = ZFMISC_1.bool WAYBEL18.one1.{u} :=
    (XTUPLE_0.th1 (hS1j.symm.trans (FUNCOP_1.th7 hiI))).1
  have hS2c : S2.carrier = WAYBEL18.Sierpinski_Space.{u}.carrier :=
    (XTUPLE_0.th1 (hS2j.symm.trans (FUNCOP_1.th7 hiI))).1
  rw [hS1eq, hS2eq, hS1c, hS2c]
  change ZFMISC_1.bool (TARSKI.singleton (∅ : TarskiSet.{u})) = TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u}))
  exact ZFMISC_1.th24

/-- `WAYBEL25:4` — an order isomorphism between complete lattices is a homeomorphism between
their Scott `TopAugmentation`s. -/
theorem th4 {L1 L2 : ORDERS_2.RelStr.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}}
    (h1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hP1 : ORDERS_2.isPoset L1) (hC1 : LATTICE3.isCompletePoset L1)
    (hP2 : ORDERS_2.isPoset L2) (hC2 : LATTICE3.isCompletePoset L2)
    (hAug1 : YELLOW_9.isTopAugmentation L1 T1) (hSc1 : WAYBEL11.isScott T1)
    (hAug2 : YELLOW_9.isTopAugmentation L2 T2) (hSc2 : WAYBEL11.isScott T2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f) :
    TOPS_2.isHomeomorphism T1.toTopStruct T2.toTopStruct f := by
  have hc1 : T1.carrier = L1.carrier := by change T1.toRelStr.carrier = _; rw [hAug1]
  have hc2 : T2.carrier = L2.carrier := by change T2.toRelStr.carrier = _; rw [hAug2]
  have h1up : WAYBEL_0.isUpComplete T1.toRelStr := hAug1.symm ▸ (WAYBEL_0.th75 hP1.1 hP1.2.2).mpr (fun D _ _ _ => (YELLOW_0.th17 hC1 hP1.2.2 D).1)
  have h2up : WAYBEL_0.isUpComplete T2.toRelStr := hAug2.symm ▸ (WAYBEL_0.th75 hP2.1 hP2.2.2).mpr (fun D _ _ _ => (YELLOW_0.th17 hC2 hP2.2.2 D).1)
  have h66 := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have h11 := h66.1
  have hrng := h66.2.1
  have hdom : RELAT_1.dom f = L1.carrier := FUNCT_2.functionOf_dom_eq hf h2ne
  have hinv_iso : WAYBEL_0.isIsomorphic L2 L1 (FUNCT_1.inv f) := YELLOW14.th10 h1ne h2ne hf hiso
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) L2.carrier L1.carrier := by
    rcases hiso with ⟨_, _, _, _, hifn, _⟩ | ⟨he, _⟩
    · exact hifn
    · exact False.elim (h1ne he)
  -- An order isomorphism preserves all sups, hence directed sups, hence is Scott-continuous!
  have iso_dsp : ∀ {A B : ORDERS_2.RelStr.{u}} (hAne : A.carrier ≠ ∅) (hBne : B.carrier ≠ ∅)
      (hPB : ORDERS_2.isPoset B) {g : TarskiSet.{u}}
      (hg : FUNCT_2.isFunctionOf g A.carrier B.carrier) (hgiso : WAYBEL_0.isIsomorphic A B g),
      WAYBEL_0.isDirectedSupsPreserving A B g := by
    intro A B hAne hBne hPB g hg hgiso D hD _ _ hexD
    have hexIm := YELLOW14.th16 hAne hBne hD hg hgiso hexD
    refine ⟨hexIm, ?_⟩
    have hgdom : RELAT_1.dom g = A.carrier := FUNCT_2.functionOf_dom_eq hg hBne
    rcases hgiso with ⟨_, _, hg11, hgmon, hginvfn, hginvmon⟩ | ⟨he, _⟩
    · have hsupD := YELLOW_0.def9 hexD
      have hsupIm := YELLOW_0.def9 hexIm
      have hgsB : FUNCT_1.apply g (YELLOW_0.sup D A) ∈ B.carrier := FUNCT_2.th5 hg hBne hsupD.1
      have hle1 : ORDERS_2.le B (YELLOW_0.sup (RELAT_1.image g D) B) (FUNCT_1.apply g (YELLOW_0.sup D A)) := by
        refine hsupIm.2.2.1 _ hgsB fun y _ hy => ?_
        obtain ⟨x, hxy, hxD⟩ := (RELAT_1.def13 g D y).mp hy
        have hyeq : y = FUNCT_1.apply g x := ((FUNCT_1.th1 hg.1.1.2).mp hxy).2
        rw [hyeq]; exact hgmon x _ (hD x hxD) hsupD.1 (hsupD.2.1 x (hD x hxD) hxD)
      have hle2 : ORDERS_2.le B (FUNCT_1.apply g (YELLOW_0.sup D A)) (YELLOW_0.sup (RELAT_1.image g D) B) := by
        have hgrng := YELLOW14.th9 hg (Or.inl ⟨hAne, hBne, hg11, hgmon, hginvfn, hginvmon⟩)
        have hinv_s : FUNCT_1.apply (FUNCT_1.inv g) (YELLOW_0.sup (RELAT_1.image g D) B) ∈ A.carrier :=
          FUNCT_2.th5 hginvfn hAne hsupIm.1
        have h1 : ORDERS_2.le A (YELLOW_0.sup D A) (FUNCT_1.apply (FUNCT_1.inv g) (YELLOW_0.sup (RELAT_1.image g D) B)) :=
          hsupD.2.2.1 _ hinv_s fun x hxA hxD => by
            have hgx_im : FUNCT_1.apply g x ∈ RELAT_1.image g D :=
              (RELAT_1.def13 g D _).mpr ⟨x, (FUNCT_1.th1 hg.1.1.2).mpr ⟨hgdom.symm ▸ hxA, rfl⟩, hxD⟩
            have h2 := hginvmon _ _ (FUNCT_2.th5 hg hBne hxA) hsupIm.1 (hsupIm.2.1 _ (FUNCT_2.th5 hg hBne hxA) hgx_im)
            rwa [(FUNCT_1.th34 hg.1.1 hg11 (hgdom.symm ▸ hxA)).1] at h2
        have h2 := hgmon _ _ hsupD.1 hinv_s h1
        rwa [(FUNCT_1.th35 hg.1.1 hg11 (hgrng.symm ▸ hsupIm.1)).1] at h2
      exact hPB.2.2 _ _ hsupIm.1 hgsB hle1 hle2
    · exact False.elim (hAne he)
  have hf_dsp : WAYBEL_0.isDirectedSupsPreserving T1.toRelStr T2.toRelStr f := by
    rw [hAug1, hAug2]; exact iso_dsp h1ne h2ne hP2 hf hiso
  have hinv_dsp : WAYBEL_0.isDirectedSupsPreserving T2.toRelStr T1.toRelStr (FUNCT_1.inv f) := by
    rw [hAug1, hAug2]; exact iso_dsp h2ne h1ne hP1 hinv_fn hinv_iso
  have hf_cont : PRE_TOPC.isContinuous T1.toTopStruct T2.toTopStruct f :=
    WAYBEL17.lm4 (hAug1.symm ▸ hP1) h1up hSc1 (hAug2.symm ▸ hP2) h2up hSc2 (hc2.symm ▸ h2ne) (hc1.symm ▸ hc2.symm ▸ hf) hf_dsp
  have hinv_cont : PRE_TOPC.isContinuous T2.toTopStruct T1.toTopStruct (FUNCT_1.inv f) :=
    WAYBEL17.lm4 (hAug2.symm ▸ hP2) h2up hSc2 (hAug1.symm ▸ hP1) h1up hSc1 (hc1.symm ▸ h1ne) (hc1.symm ▸ hc2.symm ▸ hinv_fn) hinv_dsp
  exact ⟨hc1.symm ▸ hc2.symm ▸ hf, hdom.trans hc1.symm, hrng.trans hc2.symm, h11, hf_cont, hinv_cont⟩

/-- `WAYBEL25:5` — isomorphic complete lattices have homeomorphic Scott `TopAugmentation`s. -/
theorem th5 {L1 L2 : ORDERS_2.RelStr.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}}
    (h1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hP1 : ORDERS_2.isPoset L1) (hC1 : LATTICE3.isCompletePoset L1)
    (hP2 : ORDERS_2.isPoset L2) (hC2 : LATTICE3.isCompletePoset L2)
    (hAug1 : YELLOW_9.isTopAugmentation L1 T1) (hSc1 : WAYBEL11.isScott T1)
    (hAug2 : YELLOW_9.isTopAugmentation L2 T2) (hSc2 : WAYBEL11.isScott T2)
    (hiso : WAYBEL_1.areIsomorphic L1 L2) :
    T_0TOPSP.areHomeomorphic T1.toTopStruct T2.toTopStruct := by
  obtain ⟨f, hf, hfi⟩ := hiso
  exact ⟨f, th4 h1ne h2ne hP1 hC1 hP2 hC2 hAug1 hSc1 hAug2 hSc2 hf hfi⟩

/-- `WAYBEL25:6` — injectivity is preserved by homeomorphism. -/
theorem th6 {S T : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hSinj : WAYBEL18.isInjective S) (hhom : T_0TOPSP.areHomeomorphic S T) :
    WAYBEL18.isInjective T := by
  obtain ⟨h, hh⟩ := hhom
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv h) T.carrier S.carrier := by
    refine FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hh.1.1.1 hh.2.2.2.1)
      ((RELAT_1.th20 (R := h)).1.symm.trans hh.2.2.1)
      (by change RELAT_1.rng (RELAT_1.converse h) ⊆ _; rw [(RELAT_1.th20 (R := h)).2.symm, hh.2.1])
  intro X Y hXne hXTop hYne hYTop hXsub f hf hfc
  have hf_hinv := comp_isFunctionOf hTne hSne hf hinv_fn
  have hf_hinv_c := comp_isContinuous hTne hSne hf hinv_fn hfc hh.2.2.2.2.2
  obtain ⟨g0, hg0, hg0c, hg0ext⟩ := hSinj X Y hXne hXTop hYne hYTop hXsub (RELAT_1.comp f (FUNCT_1.inv h)) hf_hinv hf_hinv_c
  refine ⟨RELAT_1.comp g0 h, comp_isFunctionOf hSne hTne hg0 hh.1,
    comp_isContinuous hSne hTne hg0 hh.1 hg0c hh.2.2.2.2.1, ?_⟩
  have hdom_l : RELAT_1.dom (RELAT_1.restrict (RELAT_1.comp g0 h) X.carrier) = X.carrier := by
    have hcd : RELAT_1.dom (RELAT_1.comp g0 h) = Y.carrier :=
      FUNCT_2.functionOf_dom_eq (comp_isFunctionOf hSne hTne hg0 hh.1) hTne
    apply TARSKI.th1; intro x
    rw [RELAT_1.th57, hcd]
    exact ⟨fun p => p.1, fun hx => ⟨hx, hXsub.1 x hx⟩⟩
  have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hTne
  have hg0dom : RELAT_1.dom g0 = Y.carrier := FUNCT_2.functionOf_dom_eq hg0 hSne
  refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction (FUNCT_1.comp_isFunction hg0.1.1 hh.1.1.1))
    hf.1.1 (hdom_l.trans hfdom.symm) (fun x hx => ?_)
  have hxX : x ∈ X.carrier := hdom_l ▸ hx
  have hxY : x ∈ Y.carrier := hXsub.1 x hxX
  rw [FUNCT_1.th49 (FUNCT_1.comp_isFunction hg0.1.1 hh.1.1.1).2 hxX,
      FUNCT_1.th13 hg0.1.1.2 hh.1.1.1.2 (hg0dom.symm ▸ hxY)]
  have hg0x : FUNCT_1.apply g0 x = FUNCT_1.apply (FUNCT_1.inv h) (FUNCT_1.apply f x) := by
    have h1 := FUNCT_1.th49 hg0.1.1.2 hxX
    rw [hg0ext, FUNCT_1.th13 hf.1.1.2 hinv_fn.1.1.2 (hfdom.symm ▸ hxX)] at h1
    exact h1.symm
  rw [hg0x]
  exact (FUNCT_1.th35 hh.1.1.1 hh.2.2.2.1 (hh.2.2.1.symm ▸ FUNCT_2.th5 hf hTne hxX)).1

/-- `WAYBEL25:7` — if complete lattices `L1, L2` are isomorphic and `T1` (Scott) is injective,
then `T2` (Scott) is injective. -/
theorem th7 {L1 L2 : ORDERS_2.RelStr.{u}} {T1 T2 : WAYBEL_9.TopRelStr.{u}}
    (h1ne : L1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (hP1 : ORDERS_2.isPoset L1) (hC1 : LATTICE3.isCompletePoset L1)
    (hP2 : ORDERS_2.isPoset L2) (hC2 : LATTICE3.isCompletePoset L2)
    (hAug1 : YELLOW_9.isTopAugmentation L1 T1) (hSc1 : WAYBEL11.isScott T1)
    (hAug2 : YELLOW_9.isTopAugmentation L2 T2) (hSc2 : WAYBEL11.isScott T2)
    (hiso : WAYBEL_1.areIsomorphic L1 L2) (h1inj : WAYBEL18.isInjective T1.toTopStruct) :
    WAYBEL18.isInjective T2.toTopStruct := by
  have hc1 : T1.carrier ≠ (∅ : TarskiSet.{u}) := by change T1.toRelStr.carrier ≠ _; rw [hAug1]; exact h1ne
  have hc2 : T2.carrier ≠ (∅ : TarskiSet.{u}) := by change T2.toRelStr.carrier ≠ _; rw [hAug2]; exact h2ne
  exact th6 hc1 hc2 h1inj (th5 h1ne h2ne hP1 hC1 hP2 hC2 hAug1 hSc1 hAug2 hSc2 hiso)

/-- `WAYBEL25:def 1` (redefinition) — `X is_Retract_of Y` iff there exist continuous
`c : X → Y` and `r : Y → X` with `r * c = id X`. -/
theorem def1_redef {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL18.isRetractOf X Y ↔
      ∃ c r, FUNCT_2.isFunctionOf c X.carrier Y.carrier ∧ PRE_TOPC.isContinuous X Y c ∧
        FUNCT_2.isFunctionOf r Y.carrier X.carrier ∧ PRE_TOPC.isContinuous Y X r ∧
        RELAT_1.comp c r = RELAT_1.id X.carrier := by
  constructor
  · rintro ⟨f, hf, hfc, hff, ⟨h, hh⟩⟩
    have hIne := WAYBEL18.Image_nonempty (X := Y.toOneSorted) hYne hYne hf
    have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv h) X.carrier (WAYBEL18.Image Y f).carrier :=
      FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hh.1.1.1 hh.2.2.2.1)
        ((RELAT_1.th20 (R := h)).1.symm.trans hh.2.2.1)
        (by change RELAT_1.rng (RELAT_1.converse h) ⊆ _; rw [(RELAT_1.th20 (R := h)).2.symm, hh.2.1])
    have hsub : PRE_TOPC.isSubSpace (WAYBEL18.Image Y f) Y := by
      refine ⟨fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2,
        fun P hP => by
          change P ∈ AXIOMS.sep (ZFMISC_1.bool (RELAT_1.rng f)) _ ↔ _
          rw [AXIOMS.sep_iff]
          exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ P).mpr hP, h⟩⟩⟩
    let c := RELAT_1.comp (FUNCT_1.inv h) (TMAP_1.incl (WAYBEL18.Image Y f))
    let r := RELAT_1.comp (WAYBEL18.corestr f) h
    have hincl_fn := TMAP_1.incl_isFunctionOf hsub
    have hincl_c := TMAP_1.th87 hYne hsub
    have hcf := WAYBEL18.corestr_isFunctionOf (X := Y.toOneSorted) hYne hf
    have hcf_c := WAYBEL18.th10 hYne hYne hf hfc
    refine ⟨c, r,
      comp_isFunctionOf hIne hYne hinv_fn hincl_fn,
      comp_isContinuous hIne hYne hinv_fn hincl_fn hh.2.2.2.2.2 hincl_c,
      comp_isFunctionOf hIne hXne hcf hh.1,
      comp_isContinuous hIne hXne hcf hh.1 hcf_c hh.2.2.2.2.1, ?_⟩
    have hcomp_fn := comp_isFunctionOf hYne hXne
      (comp_isFunctionOf hIne hYne hinv_fn hincl_fn)
      (comp_isFunctionOf hIne hXne hcf hh.1)
    have hcomp_dom := FUNCT_2.functionOf_dom_eq hcomp_fn hXne
    have hinv_dom : RELAT_1.dom (FUNCT_1.inv h) = X.carrier := FUNCT_2.functionOf_dom_eq hinv_fn hIne
    have hincl_dom : RELAT_1.dom (TMAP_1.incl (WAYBEL18.Image Y f)) = (WAYBEL18.Image Y f).carrier :=
      (RELAT_1.th45 (X := (WAYBEL18.Image Y f).carrier)).1
    have hcf_dom : RELAT_1.dom (WAYBEL18.corestr f) = Y.carrier := FUNCT_2.functionOf_dom_eq hcf hIne
    refine FUNCT_1.th2 hcomp_fn.1.1 (FUNCT_1.id_isFunction X.carrier)
      (hcomp_dom.trans (RELAT_1.th45 (X := X.carrier)).1.symm) (fun x hx => ?_)
    have hxX : x ∈ X.carrier := hcomp_dom ▸ hx
    rw [FUNCT_1.th18 hxX]
    have hc_dom : RELAT_1.dom c = X.carrier := FUNCT_2.functionOf_dom_eq (comp_isFunctionOf hIne hYne hinv_fn hincl_fn) hYne
    rw [FUNCT_1.th13 (comp_isFunctionOf hIne hYne hinv_fn hincl_fn).1.1.2 (comp_isFunctionOf hIne hXne hcf hh.1).1.1.2 (hc_dom.symm ▸ hxX)]
    rw [FUNCT_1.th13 hinv_fn.1.1.2 hincl_fn.1.1.2 (hinv_dom.symm ▸ hxX)]
    have hix : FUNCT_1.apply (FUNCT_1.inv h) x ∈ (WAYBEL18.Image Y f).carrier := FUNCT_2.th5 hinv_fn hIne hxX
    rw [TMAP_1.th84 hix, FUNCT_1.th13 hcf.1.1.2 hh.1.1.1.2 (hcf_dom.symm ▸ hsub.1 _ hix)]
    have hfix : FUNCT_1.apply (WAYBEL18.corestr f) (FUNCT_1.apply (FUNCT_1.inv h) x) = FUNCT_1.apply (FUNCT_1.inv h) x := by
      have h35 := YELLOW14.th35 hYne hf hff
      have h1 := FUNCT_1.th18 hix
      rw [← h35] at h1
      have h2 := FUNCT_1.th13 hincl_fn.1.1.2 hcf.1.1.2 (hincl_dom.symm ▸ hix)
      rw [TMAP_1.th84 hix] at h2
      exact h2.symm.trans h1
    rw [hfix]
    exact (FUNCT_1.th35 hh.1.1.1 hh.2.2.2.1 (hh.2.2.1.symm ▸ hxX)).1
  · rintro ⟨c, r, hc, hcc, hr, hrc, hcr⟩
    let f := RELAT_1.comp r c
    have hf : FUNCT_2.isFunctionOf f Y.carrier Y.carrier := comp_isFunctionOf hXne hYne hr hc
    have hfc : PRE_TOPC.isContinuous Y Y f := comp_isContinuous hXne hYne hr hc hrc hcc
    have hrdom : RELAT_1.dom r = Y.carrier := FUNCT_2.functionOf_dom_eq hr hXne
    have hcdom : RELAT_1.dom c = X.carrier := FUNCT_2.functionOf_dom_eq hc hYne
    have hfdom : RELAT_1.dom f = Y.carrier := FUNCT_2.functionOf_dom_eq hf hYne
    have hrc_pt : ∀ x, x ∈ X.carrier → FUNCT_1.apply r (FUNCT_1.apply c x) = x := fun x hx => by
      rw [← FUNCT_1.th13 hc.1.1.2 hr.1.1.2 (hcdom.symm ▸ hx), hcr, FUNCT_1.th18 hx]
    have hff : RELAT_1.comp f f = f := by
      have hff_fn := comp_isFunctionOf hYne hYne hf hf
      have hff_dom := FUNCT_2.functionOf_dom_eq hff_fn hYne
      refine FUNCT_1.th2 hff_fn.1.1 hf.1.1 (hff_dom.trans hfdom.symm) (fun y hy => ?_)
      have hyY : y ∈ Y.carrier := hff_dom ▸ hy
      rw [FUNCT_1.th13 hf.1.1.2 hf.1.1.2 (hfdom.symm ▸ hyY)]
      have h1 : FUNCT_1.apply f y = FUNCT_1.apply c (FUNCT_1.apply r y) :=
        FUNCT_1.th13 hr.1.1.2 hc.1.1.2 (hrdom.symm ▸ hyY)
      rw [h1]
      rw [FUNCT_1.th13 hr.1.1.2 hc.1.1.2 (hrdom.symm ▸ FUNCT_2.th5 hc hYne (FUNCT_2.th5 hr hXne hyY)),
          hrc_pt _ (FUNCT_2.th5 hr hXne hyY)]
    refine ⟨f, hf, hfc, hff, ?_⟩
    -- corestr c : X → Image Y f is a homeomorphism, so Image Y f and X are homeomorphic
    have hrng_eq : RELAT_1.rng f = RELAT_1.rng c := by
      apply TARSKI.th1; intro y
      rw [RELAT_1.rng_iff, RELAT_1.rng_iff]
      constructor
      · rintro ⟨w, hwy⟩
        obtain ⟨x, _, hxy⟩ := (RELAT_1.def8 r c w y).mp hwy
        exact ⟨x, hxy⟩
      · rintro ⟨x, hxy⟩
        have hxX : x ∈ X.carrier := (ZFMISC_1.th87.mp (hc.1.2 _ hxy)).1
        have hyc : y = FUNCT_1.apply c x := ((FUNCT_1.th1 hc.1.1.2).mp hxy).2
        have hcx : FUNCT_1.apply c x ∈ Y.carrier := FUNCT_2.th5 hc hYne hxX
        refine ⟨FUNCT_1.apply c x, (RELAT_1.def8 r c _ y).mpr ⟨x, ?_, hxy⟩⟩
        exact (FUNCT_1.th1 hr.1.1.2).mpr ⟨hrdom.symm ▸ hcx, (hrc_pt x hxX).symm⟩
    let h := RELAT_1.restrict r (WAYBEL18.Image Y f).carrier
    have hIsub : (WAYBEL18.Image Y f).carrier ⊆ Y.carrier := fun y hy => by
      obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2
    have hfn : FUNCT_2.isFunctionOf h (WAYBEL18.Image Y f).carrier X.carrier := by
      have hdom : RELAT_1.dom h = (WAYBEL18.Image Y f).carrier := by
        apply TARSKI.th1; intro y; rw [RELAT_1.th57, hrdom]
        exact ⟨fun p => p.1, fun hy => ⟨hy, hIsub y hy⟩⟩
      have hrng : RELAT_1.rng h ⊆ X.carrier := fun x hx => by
        obtain ⟨y, hyx⟩ := (RELAT_1.rng_iff _ x).mp hx
        exact (ZFMISC_1.th87.mp (hr.1.2 _ ((RELAT_1.def11 r _ y x).mp hyx).2)).2
      exact FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction hr.1.1) hdom hrng
    have hdom : RELAT_1.dom h = (WAYBEL18.Image Y f).carrier := FUNCT_2.functionOf_dom_eq hfn hXne
    have h11 : FUNCT_1.isOneToOne h := by
      intro y1 y2 hy1 hy2 heq
      have hy1I : y1 ∈ (WAYBEL18.Image Y f).carrier := hdom ▸ hy1
      have hy2I : y2 ∈ (WAYBEL18.Image Y f).carrier := hdom ▸ hy2
      dsimp only [h] at heq
      rw [FUNCT_1.th49 hr.1.1.2 hy1I, FUNCT_1.th49 hr.1.1.2 hy2I] at heq
      have hy1c : y1 ∈ RELAT_1.rng c := hrng_eq ▸ hy1I
      have hy2c : y2 ∈ RELAT_1.rng c := hrng_eq ▸ hy2I
      obtain ⟨x1, hx1, h1eq⟩ := (FUNCT_1.def3 hc.1.1.2).mp hy1c
      obtain ⟨x2, hx2, h2eq⟩ := (FUNCT_1.def3 hc.1.1.2).mp hy2c
      subst h1eq; subst h2eq
      rw [hrc_pt x1 (hcdom ▸ hx1), hrc_pt x2 (hcdom ▸ hx2)] at heq
      rw [heq]
    have hrng : RELAT_1.rng h = X.carrier := by
      apply TARSKI.th1; intro x
      constructor
      · intro hx; obtain ⟨y, hyx⟩ := (RELAT_1.rng_iff _ x).mp hx
        exact (ZFMISC_1.th87.mp (hfn.1.2 _ hyx)).2
      · intro hxX
        have hcxI : FUNCT_1.apply c x ∈ (WAYBEL18.Image Y f).carrier := by
          change FUNCT_1.apply c x ∈ RELAT_1.rng f
          rw [hrng_eq]; exact (FUNCT_1.def3 hc.1.1.2).mpr ⟨x, hcdom.symm ▸ hxX, rfl⟩
        refine (FUNCT_1.def3 hfn.1.1.2).mpr ⟨FUNCT_1.apply c x, hdom.symm ▸ hcxI, ?_⟩
        dsimp only [h]; rw [FUNCT_1.th49 hr.1.1.2 hcxI, hrc_pt x hxX]
    have hsub : PRE_TOPC.isSubSpace (WAYBEL18.Image Y f) Y :=
      ⟨hIsub, fun P hP => by
        change P ∈ AXIOMS.sep (ZFMISC_1.bool (RELAT_1.rng f)) _ ↔ _
        rw [AXIOMS.sep_iff]
        exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ P).mpr hP, p⟩⟩⟩
    have h_eq_comp : h = RELAT_1.comp (TMAP_1.incl (WAYBEL18.Image Y f)) r := by
      have hincl_fn := TMAP_1.incl_isFunctionOf hsub
      have hcfn := comp_isFunctionOf hYne hXne hincl_fn hr
      have hcd := FUNCT_2.functionOf_dom_eq hcfn hXne
      refine FUNCT_1.th2 hfn.1.1 hcfn.1.1 (hdom.trans hcd.symm) (fun y hy => ?_)
      have hyI : y ∈ (WAYBEL18.Image Y f).carrier := hdom ▸ hy
      dsimp only [h]
      rw [FUNCT_1.th49 hr.1.1.2 hyI,
          FUNCT_1.th13 hincl_fn.1.1.2 hr.1.1.2 ((RELAT_1.th45 (X := (WAYBEL18.Image Y f).carrier)).1.symm ▸ hyI),
          TMAP_1.th84 hyI]
    have hcont : PRE_TOPC.isContinuous (WAYBEL18.Image Y f) X h := by
      rw [h_eq_comp]
      exact comp_isContinuous hYne hXne (TMAP_1.incl_isFunctionOf hsub) hr (TMAP_1.th87 hYne hsub) hrc
    have hinv_eq : FUNCT_1.inv h = WAYBEL18.corestr c := by
      have hinv_dom : RELAT_1.dom (FUNCT_1.inv h) = X.carrier :=
        (RELAT_1.th20 (R := h)).1.symm.trans hrng
      refine FUNCT_1.th2 (FUNCT_1.inv_isFunction hfn.1.1 h11) hc.1.1 (hinv_dom.trans hcdom.symm) (fun x hx => ?_)
      have hxX : x ∈ X.carrier := hinv_dom ▸ hx
      have hcxI : FUNCT_1.apply c x ∈ (WAYBEL18.Image Y f).carrier := by
        change FUNCT_1.apply c x ∈ RELAT_1.rng f
        rw [hrng_eq]; exact (FUNCT_1.def3 hc.1.1.2).mpr ⟨x, hcdom.symm ▸ hxX, rfl⟩
      have hhcx : FUNCT_1.apply h (FUNCT_1.apply c x) = x := by
        dsimp only [h]; rw [FUNCT_1.th49 hr.1.1.2 hcxI, hrc_pt x hxX]
      have h34 := (FUNCT_1.th34 hfn.1.1 h11 (hdom.symm ▸ hcxI)).1
      rw [hhcx] at h34; exact h34
    have hinv_cont : PRE_TOPC.isContinuous X (WAYBEL18.Image Y f) (FUNCT_1.inv h) := by
      rw [hinv_eq]
      have hIeq : WAYBEL18.Image Y f = WAYBEL18.Image Y c := by
        unfold WAYBEL18.Image; rw [hrng_eq]
      rw [hIeq]
      exact WAYBEL18.th10 hXne hYne hc hcc
    exact ⟨h, hfn, hdom, hrng, h11, hcont, hinv_cont⟩

/-- `WAYBEL25:8` — `isRetractOf` depends only on the `TopStruct`s. -/
theorem th8 {S T X Y : PRE_TOPC.TopStruct.{u}}
    (hST : S = T) (hXY : X = Y) (hret : WAYBEL18.isRetractOf S X) :
    WAYBEL18.isRetractOf T Y := hST ▸ hXY ▸ hret

/-- `WAYBEL25:9` — if `S1, S2` are homeomorphic and `S1` is a retract of `T`, then `S2` is a retract of `T`. -/
theorem th9 {T S1 S2 : PRE_TOPC.TopStruct.{u}}
    (h1ne : S1.carrier ≠ (∅ : TarskiSet.{u})) (h2ne : S2.carrier ≠ (∅ : TarskiSet.{u}))
    (hhom : T_0TOPSP.areHomeomorphic S1 S2) (hret : WAYBEL18.isRetractOf S1 T) :
    WAYBEL18.isRetractOf S2 T := by
  obtain ⟨f, hf, hfc, hff, hhom1⟩ := hret
  obtain ⟨g1, hg1⟩ := hhom1
  obtain ⟨g2, hg2⟩ := hhom
  have hIne : (WAYBEL18.Image T f).carrier ≠ (∅ : TarskiSet.{u}) :=
    fun hIe => h1ne ((YELLOW14.th18 (Or.inl ⟨g1, hg1⟩)).mp hIe)
  refine ⟨f, hf, hfc, hff, RELAT_1.comp g1 g2, ?_⟩
  have hcfn := comp_isFunctionOf h1ne h2ne hg1.1 hg2.1
  have hcdom : RELAT_1.dom (RELAT_1.comp g1 g2) = (WAYBEL18.Image T f).carrier :=
    FUNCT_2.functionOf_dom_eq hcfn h2ne
  have hcrng : RELAT_1.rng (RELAT_1.comp g1 g2) = S2.carrier := by
    apply TARSKI.th1; intro z
    constructor
    · intro hz; obtain ⟨x, hxz⟩ := (RELAT_1.rng_iff _ z).mp hz
      exact (ZFMISC_1.th87.mp (hcfn.1.2 _ hxz)).2
    · intro hz
      obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hg2.1.1.1.2).mp (hg2.2.2.1.symm ▸ hz)
      have hy1 : y ∈ S1.carrier := hg2.2.1 ▸ hy
      obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hg1.1.1.1.2).mp (hg1.2.2.1.symm ▸ hy1)
      refine (FUNCT_1.def3 hcfn.1.1.2).mpr ⟨x, hcdom.symm ▸ (hg1.2.1 ▸ hx), ?_⟩
      exact (FUNCT_1.th13 hg1.1.1.1.2 hg2.1.1.1.2 hx).symm
  have hc11 : FUNCT_1.isOneToOne (RELAT_1.comp g1 g2) :=
    FUNCT_1.th24 hg1.1.1.1.2 hg2.1.1.1.2 hg1.2.2.2.1 hg2.2.2.2.1
  have hccont : PRE_TOPC.isContinuous (WAYBEL18.Image T f) S2 (RELAT_1.comp g1 g2) :=
    comp_isContinuous h1ne h2ne hg1.1 hg2.1 hg1.2.2.2.2.1 hg2.2.2.2.2.1
  have hinv_eq : FUNCT_1.inv (RELAT_1.comp g1 g2) = RELAT_1.comp (FUNCT_1.inv g2) (FUNCT_1.inv g1) :=
    FUNCT_1.th44 hg1.1.1.1 hg2.1.1.1 hg1.2.2.2.1 hg2.2.2.2.1
  have hinv1_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv g1) S1.carrier (WAYBEL18.Image T f).carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hg1.1.1.1 hg1.2.2.2.1)
      ((RELAT_1.th20 (R := g1)).1.symm.trans hg1.2.2.1)
      (by change RELAT_1.rng (RELAT_1.converse g1) ⊆ _; rw [(RELAT_1.th20 (R := g1)).2.symm, hg1.2.1])
  have hinv2_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv g2) S2.carrier S1.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hg2.1.1.1 hg2.2.2.2.1)
      ((RELAT_1.th20 (R := g2)).1.symm.trans hg2.2.2.1)
      (by change RELAT_1.rng (RELAT_1.converse g2) ⊆ _; rw [(RELAT_1.th20 (R := g2)).2.symm, hg2.2.1])
  have hcinv_cont : PRE_TOPC.isContinuous S2 (WAYBEL18.Image T f) (FUNCT_1.inv (RELAT_1.comp g1 g2)) := by
    rw [hinv_eq]
    exact comp_isContinuous h1ne hIne hinv2_fn hinv1_fn hg2.2.2.2.2.2 hg1.2.2.2.2.2
  exact ⟨hcfn, hcdom, hcrng, hc11, hccont, hcinv_cont⟩

/-- `WAYBEL25:10` — a retract of an injective space is injective. -/
theorem th10 {S T : PRE_TOPC.TopStruct.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTinj : WAYBEL18.isInjective T) (hret : WAYBEL18.isRetractOf S T) :
    WAYBEL18.isInjective S := by
  obtain ⟨c, r, hc, hcc, hr, hrc, hcr⟩ := (def1_redef hSne hTne).mp hret
  intro X Y hXne hXTop hYne hYTop hXsub f hf hfc
  obtain ⟨g0, hg0, hg0c, hg0ext⟩ := hTinj X Y hXne hXTop hYne hYTop hXsub (RELAT_1.comp f c)
    (comp_isFunctionOf hSne hTne hf hc) (comp_isContinuous hSne hTne hf hc hfc hcc)
  refine ⟨RELAT_1.comp g0 r, comp_isFunctionOf hTne hSne hg0 hr,
    comp_isContinuous hTne hSne hg0 hr hg0c hrc, ?_⟩
  have hdom_l : RELAT_1.dom (RELAT_1.restrict (RELAT_1.comp g0 r) X.carrier) = X.carrier := by
    have hcd := FUNCT_2.functionOf_dom_eq (comp_isFunctionOf hTne hSne hg0 hr) hSne
    apply TARSKI.th1; intro x; rw [RELAT_1.th57, hcd]
    exact ⟨fun p => p.1, fun hx => ⟨hx, hXsub.1 x hx⟩⟩
  have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hSne
  have hg0dom : RELAT_1.dom g0 = Y.carrier := FUNCT_2.functionOf_dom_eq hg0 hTne
  have hcdom : RELAT_1.dom c = S.carrier := FUNCT_2.functionOf_dom_eq hc hTne
  refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction (FUNCT_1.comp_isFunction hg0.1.1 hr.1.1))
    hf.1.1 (hdom_l.trans hfdom.symm) (fun x hx => ?_)
  have hxX : x ∈ X.carrier := hdom_l ▸ hx
  rw [FUNCT_1.th49 (FUNCT_1.comp_isFunction hg0.1.1 hr.1.1).2 hxX,
      FUNCT_1.th13 hg0.1.1.2 hr.1.1.2 (hg0dom.symm ▸ hXsub.1 x hxX)]
  have hg0x : FUNCT_1.apply g0 x = FUNCT_1.apply c (FUNCT_1.apply f x) := by
    have h1 := FUNCT_1.th49 hg0.1.1.2 hxX
    rw [hg0ext, FUNCT_1.th13 hf.1.1.2 hc.1.1.2 (hfdom.symm ▸ hxX)] at h1
    exact h1.symm
  rw [hg0x, ← FUNCT_1.th13 hc.1.1.2 hr.1.1.2 (hcdom.symm ▸ FUNCT_2.th5 hf hSne hxX),
      hcr, FUNCT_1.th18 (FUNCT_2.th5 hf hSne hxX)]

/-- `WAYBEL25:11` (p. 126 Exercise 3.13, 1 ⇒ 2) — if `J` is an injective subspace of `Y`,
then `J is_Retract_of Y`. -/
theorem th11 {J Y : PRE_TOPC.TopStruct.{u}}
    (hJne : J.carrier ≠ (∅ : TarskiSet.{u})) (hJTop : PRE_TOPC.isTopSpace J)
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) (hYTop : PRE_TOPC.isTopSpace Y)
    (hJinj : WAYBEL18.isInjective J) (hsub : PRE_TOPC.isSubSpace J Y) :
    WAYBEL18.isRetractOf J Y := by
  have hid_fn : FUNCT_2.isFunctionOf (RELAT_1.id J.carrier) J.carrier J.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction J.carrier)
      (RELAT_1.th45 (X := J.carrier)).1 (by rw [(RELAT_1.th45 (X := J.carrier)).2])
  have hid_c : PRE_TOPC.isContinuous J J (RELAT_1.id J.carrier) := fun P hP hPcl => by
    have hinv : RELAT_1.invimage (RELAT_1.id J.carrier) P = P := by
      apply TARSKI.th1; intro x; rw [RELAT_1.def14]
      exact ⟨fun ⟨y, hxy, hyP⟩ => ((RELAT_1.def10 J.carrier x y).mp hxy).2 ▸ hyP,
             fun hxP => ⟨x, (RELAT_1.def10 J.carrier x x).mpr ⟨hP x hxP, rfl⟩, hxP⟩⟩
    rw [hinv]; exact hPcl
  obtain ⟨r, hr, hrc, hrext⟩ := hJinj J Y hJne hJTop hYne hYTop hsub (RELAT_1.id J.carrier) hid_fn hid_c
  refine (def1_redef hJne hYne).mpr ⟨TMAP_1.incl J, r, TMAP_1.incl_isFunctionOf hsub, TMAP_1.th87 hYne hsub, hr, hrc, ?_⟩
  have hcomp_fn := comp_isFunctionOf hYne hJne (TMAP_1.incl_isFunctionOf hsub) hr
  have hcd := FUNCT_2.functionOf_dom_eq hcomp_fn hJne
  refine FUNCT_1.th2 hcomp_fn.1.1 (FUNCT_1.id_isFunction J.carrier)
    (hcd.trans (RELAT_1.th45 (X := J.carrier)).1.symm) (fun x hx => ?_)
  have hxJ : x ∈ J.carrier := hcd ▸ hx
  rw [FUNCT_1.th13 (TMAP_1.incl_isFunctionOf hsub).1.1.2 hr.1.1.2 ((RELAT_1.th45 (X := J.carrier)).1.symm ▸ hxJ),
      TMAP_1.th84 hxJ, ← FUNCT_1.th49 hr.1.1.2 hxJ, hrext]

/-- `WAYBEL25:12` & cluster registration — every Scott `TopAugmentation` of a complete
continuous lattice is injective. -/
theorem th12 {L : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE L) (hLC : LATTICE3.isCompletePoset L)
    (hLcont : WAYBEL_3.isContinuous L)
    (hAug : YELLOW_9.isTopAugmentation L T) (hSc : WAYBEL11.isScott T) :
    WAYBEL18.isInjective T.toTopStruct := by
  have hP := hLat.2.2
  have hTcar : T.carrier = L.carrier := by change T.toRelStr.carrier = _; rw [hAug]
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hTcar.symm ▸ hLne
  intro X Y hXne _hXTop hYne hYTop hXsub f hf hfc
  let infVal : TarskiSet.{u} → TarskiSet.{u} := fun V =>
    YELLOW_0.inf (RELAT_1.image f (V ∩ X.carrier)) L
  let A_of : TarskiSet.{u} → TarskiSet.{u} := fun y =>
    AXIOMS.sep L.carrier (fun a => ∃ V, V ⊆ Y.carrier ∧ PRE_TOPC.isOpen Y V ∧ y ∈ V ∧ a = infVal V)
  let g := PBOOLE.msLambda Y.carrier (fun y => YELLOW_0.sup (A_of y) L)
  have hgms := PBOOLE.msLambda_isManySortedSet Y.carrier (fun y => YELLOW_0.sup (A_of y) L)
  have hg : FUNCT_2.isFunctionOf g Y.carrier T.carrier := by
    refine FUNCT_2.functionOf_of hgms.1 hgms.2 fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := (FUNCT_1.def3 hgms.1.2).mp hz
    have hyY : y ∈ Y.carrier := hgms.2 ▸ hy
    rw [PBOOLE.msLambda_apply _ hyY, hTcar]
    exact (YELLOW_0.def9 (YELLOW_0.th17 hLC hP.2.2 (A_of y)).1).1
  have hinf_mem : ∀ V, infVal V ∈ L.carrier := fun V =>
    (YELLOW_0.def10 (YELLOW_0.th17 hLC hP.2.2 _).2).1
  have hinf_anti : ∀ {V1 V2}, V1 ⊆ V2 → ORDERS_2.le L (infVal V2) (infVal V1) := by
    intro V1 V2 h12
    have h1 := YELLOW_0.def10 (YELLOW_0.th17 hLC hP.2.2 (RELAT_1.image f (V1 ∩ X.carrier))).2
    have h2 := YELLOW_0.def10 (YELLOW_0.th17 hLC hP.2.2 (RELAT_1.image f (V2 ∩ X.carrier))).2
    refine h1.2.2.1 _ h2.1 fun u hu hu1 => h2.2.1 u hu ?_
    obtain ⟨x, hxu, hx1⟩ := (RELAT_1.def13 f _ u).mp hu1
    have ⟨hxV1, hxX⟩ := (XBOOLE_0.def4 V1 X.carrier x).mp hx1
    exact (RELAT_1.def13 f _ u).mpr ⟨x, hxu, (XBOOLE_0.def4 V2 X.carrier x).mpr ⟨h12 x hxV1, hxX⟩⟩
  have hAdir : ∀ y, y ∈ Y.carrier → A_of y ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L (A_of y) := by
    intro y hyY
    refine ⟨mem_ne ((AXIOMS.sep_iff _ _ _).mpr ⟨hinf_mem Y.carrier, Y.carrier, fun _ h => h, hYTop.1, hyY, rfl⟩),
      fun a b _ _ ha hb => ?_⟩
    obtain ⟨_, Va, hVaY, hVao, hyVa, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp ha
    obtain ⟨_, Vb, hVbY, hVbo, hyVb, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hb
    have hVabY : Va ∩ Vb ⊆ Y.carrier := fun z hz => hVaY z ((XBOOLE_0.def4 Va Vb z).mp hz).1
    have hVabo : PRE_TOPC.isOpen Y (Va ∩ Vb) := hYTop.2.2 Va Vb hVaY hVbY hVao hVbo
    have hyVab : y ∈ Va ∩ Vb := (XBOOLE_0.def4 Va Vb y).mpr ⟨hyVa, hyVb⟩
    refine ⟨infVal (Va ∩ Vb), hinf_mem _, (AXIOMS.sep_iff _ _ _).mpr ⟨hinf_mem _, Va ∩ Vb, hVabY, hVabo, hyVab, rfl⟩,
      hinf_anti (fun z hz => ((XBOOLE_0.def4 Va Vb z).mp hz).1),
      hinf_anti (fun z hz => ((XBOOLE_0.def4 Va Vb z).mp hz).2)⟩
  have hgc : PRE_TOPC.isContinuous Y T.toTopStruct g := by
    rw [TOPS_2.th43 hg (fun h => False.elim (hTne h))]
    intro P hPT hPo
    have ⟨hPinacc, hPup⟩ := (hSc P hPT).mp hPo
    let F := AXIOMS.sep Y.topology (fun B => B ⊆ RELAT_1.invimage g P)
    have hFsub : F ⊆ Y.topology := fun B hB => ((AXIOMS.sep_iff _ _ B).mp hB).1
    have hFfam : F ⊆ ZFMISC_1.bool Y.carrier := fun B hB => Y.topology_family B (hFsub B hB)
    have hunion : RELAT_1.invimage g P = TARSKI.union F := by
      apply TARSKI.th1; intro y
      rw [TARSKI.def4]
      constructor
      · intro hyinv
        obtain ⟨u, hyu, huP⟩ := (RELAT_1.def14 g P y).mp hyinv
        have ⟨hyY, hueq⟩ := (FUNCT_1.th1 hgms.1.2).mp hyu
        have hyY' : y ∈ Y.carrier := hgms.2 ▸ hyY
        have hgyP : YELLOW_0.sup (A_of y) L ∈ P := by
          have h1 : u = YELLOW_0.sup (A_of y) L := hueq.trans (PBOOLE.msLambda_apply _ hyY')
          exact h1 ▸ huP
        have ⟨hAne, hAd⟩ := hAdir y hyY'
        have hAsub : A_of y ⊆ T.carrier := fun a ha => hTcar.symm ▸ ((AXIOMS.sep_iff _ _ a).mp ha).1
        have hAdirT : WAYBEL_0.isDirected T.toRelStr (A_of y) := hAug.symm ▸ hAd
        have hsupT : YELLOW_0.sup (A_of y) T.toRelStr ∈ P := by rw [hAug]; exact hgyP
        have hmeet := hPinacc (A_of y) hAsub hAne hAdirT hsupT
        obtain ⟨b, hb⟩ := XBOOLE_0.th7 hmeet
        have ⟨hbA, hbP⟩ := (XBOOLE_0.def4 (A_of y) P b).mp hb
        obtain ⟨_, B, hBY, hBo, hyB, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hbA
        refine ⟨B, hyB, (AXIOMS.sep_iff _ _ B).mpr ⟨hBo, fun z hzB => ?_⟩⟩
        have hzY : z ∈ Y.carrier := hBY z hzB
        have hbAz : infVal B ∈ A_of z := (AXIOMS.sep_iff _ _ _).mpr ⟨hinf_mem B, B, hBY, hBo, hzB, rfl⟩
        have hble : ORDERS_2.le T.toRelStr (infVal B) (FUNCT_1.apply g z) := by
          rw [PBOOLE.msLambda_apply _ hzY, hAug]
          exact (YELLOW_0.def9 (YELLOW_0.th17 hLC hP.2.2 (A_of z)).1).2.1 _ (hinf_mem B) hbAz
        have hgzP : FUNCT_1.apply g z ∈ P :=
          hPup (infVal B) (FUNCT_1.apply g z) (hTcar.symm ▸ hinf_mem B) (FUNCT_2.th5 hg hTne hzY) hbP hble
        exact (RELAT_1.def14 g P z).mpr ⟨FUNCT_1.apply g z, (FUNCT_1.th1 hgms.1.2).mpr ⟨hgms.2.symm ▸ hzY, rfl⟩, hgzP⟩
      · rintro ⟨B, hyB, hBF⟩
        exact ((AXIOMS.sep_iff _ _ B).mp hBF).2 y hyB
    rw [hunion]
    exact hYTop.2.1 F hFfam hFsub
  have hgext : RELAT_1.restrict g X.carrier = f := by
    have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hTne
    have hdom_l : RELAT_1.dom (RELAT_1.restrict g X.carrier) = X.carrier := by
      apply TARSKI.th1; intro x; rw [RELAT_1.th57, hgms.2]
      exact ⟨fun p => p.1, fun hx => ⟨hx, hXsub.1 x hx⟩⟩
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hgms.1) hf.1.1 (hdom_l.trans hfdom.symm) (fun x hx => ?_)
    have hxX : x ∈ X.carrier := hdom_l ▸ hx
    have hxY : x ∈ Y.carrier := hXsub.1 x hxX
    rw [FUNCT_1.th49 hgms.1.2 hxX, PBOOLE.msLambda_apply _ hxY]
    have hfxL : FUNCT_1.apply f x ∈ L.carrier := hTcar ▸ FUNCT_2.th5 hf hTne hxX
    have hsupA := YELLOW_0.def9 (YELLOW_0.th17 hLC hP.2.2 (A_of x)).1
    have hle1 : ORDERS_2.le L (YELLOW_0.sup (A_of x) L) (FUNCT_1.apply f x) := by
      refine hsupA.2.2.1 _ hfxL fun a _ ha => ?_
      obtain ⟨_, V, _, _, hxV, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp ha
      have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f (V ∩ X.carrier) :=
        (RELAT_1.def13 f _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hxX, rfl⟩,
          (XBOOLE_0.def4 V X.carrier x).mpr ⟨hxV, hxX⟩⟩
      exact (YELLOW_0.def10 (YELLOW_0.th17 hLC hP.2.2 _).2).2.1 _ hfxL hfx_im
    have hle2 : ORDERS_2.le L (FUNCT_1.apply f x) (YELLOW_0.sup (A_of x) L) := by
      have hwb_eq : FUNCT_1.apply f x = YELLOW_0.sup (WAYBEL_3.waybelow L (FUNCT_1.apply f x)) L :=
        hLcont.2.2 _ hfxL
      rw [hwb_eq]
      refine (YELLOW_0.def9 (YELLOW_0.th17 hLC hP.2.2 (WAYBEL_3.waybelow L (FUNCT_1.apply f x))).1).2.2.1 _ hsupA.1 ?_
      intro w hwL hwb
      have hwa_open : PRE_TOPC.isOpen T.toTopStruct (WAYBEL_3.wayabove T.toRelStr w) :=
        WAYBEL11.th36 (hAug.symm ▸ hLat) (hAug.symm ▸ hLC) (hAug.symm ▸ hLcont) hSc (hTcar.symm ▸ hwL)
      have hwa_sub : WAYBEL_3.wayabove T.toRelStr w ⊆ T.carrier := WAYBEL_3.wayabove_sub T.toRelStr w
      have hinv_open : PRE_TOPC.isOpen X (RELAT_1.invimage f (WAYBEL_3.wayabove T.toRelStr w)) :=
        (TOPS_2.th43 hf (fun h => False.elim (hTne h))).mp hfc _ hwa_sub hwa_open
      have hinv_sub : RELAT_1.invimage f (WAYBEL_3.wayabove T.toRelStr w) ⊆ X.carrier := fun z hz => by
        obtain ⟨u, hzu, _⟩ := (RELAT_1.def14 f _ z).mp hz
        exact (ZFMISC_1.th87.mp (hf.1.2 _ hzu)).1
      obtain ⟨V, hVY, hVo, hVeq⟩ := (hXsub.2 _ hinv_sub).mp hinv_open
      have hfx_wa : FUNCT_1.apply f x ∈ WAYBEL_3.wayabove T.toRelStr w := by
        rw [hAug]
        exact (WAYBEL_3.th8 hfxL).mpr ((WAYBEL_3.th7 hwL).mp hwb)
      have hxV : x ∈ V := by
        have hxinv : x ∈ RELAT_1.invimage f (WAYBEL_3.wayabove T.toRelStr w) :=
          (RELAT_1.def14 f _ x).mpr ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hxX, rfl⟩, hfx_wa⟩
        exact ((XBOOLE_0.def4 V X.carrier x).mp (hVeq ▸ hxinv)).1
      have hw_le_inf : ORDERS_2.le L w (infVal V) := by
        refine (YELLOW_0.def10 (YELLOW_0.th17 hLC hP.2.2 _).2).2.2.1 w hwL fun u huL hu_im => ?_
        obtain ⟨z, hzu, hzVX⟩ := (RELAT_1.def13 f _ u).mp hu_im
        have hzinv : z ∈ RELAT_1.invimage f (WAYBEL_3.wayabove T.toRelStr w) := hVeq.symm ▸ hzVX
        obtain ⟨u', hzu', hu'wa⟩ := (RELAT_1.def14 f _ z).mp hzinv
        have huu' : u = u' := hf.1.1.2 z u u' hzu hzu'
        have huwa : u ∈ WAYBEL_3.wayabove L w := hAug ▸ (huu' ▸ hu'wa)
        exact WAYBEL_3.th1 hP.1 hP.2.2 huL ((WAYBEL_3.th8 huL).mp huwa)
      have hinf_le_sup : ORDERS_2.le L (infVal V) (YELLOW_0.sup (A_of x) L) :=
        hsupA.2.1 _ (hinf_mem V) ((AXIOMS.sep_iff _ _ _).mpr ⟨hinf_mem V, V, hVY, hVo, hxV, rfl⟩)
      exact hP.2.1 w (infVal V) _ hwL (hinf_mem V) hsupA.1 hw_le_inf hinf_le_sup
    exact hP.2.2 _ _ hsupA.1 hfxL hle1 hle2
  have _ := hXne; have _ := hYne
  exact ⟨g, hg, hgc, hgext⟩

/-- Cluster registration: `the TopStruct of T` is injective when `T` is injective. -/
theorem reg_TopStruct_injective {T : PRE_TOPC.TopStruct.{u}} (h : WAYBEL18.isInjective T) :
    WAYBEL18.isInjective T := h

/-! ## Section 2: Specialization Order `Omega T` (`Def2`, `Lm1`–`Lm3`, `Th13`–`Th23`, Clusters) -/

/-- `WAYBEL25:def 2` (p. 124 Definition 3.6) — `Omega T`, the specialization order on a `TopStruct`:
same carrier and topology as `T`, with `x ≤ y ↔ x ∈ Cl {y}`. -/
noncomputable def Omega (T : PRE_TOPC.TopStruct.{u}) : WAYBEL_9.TopRelStr.{u} where
  carrier := T.carrier
  topology := T.topology
  topology_family := T.topology_family
  InternalRel := AXIOMS.sep (ZFMISC_1.product T.carrier T.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x ∈ PRE_TOPC.Cl T (TARSKI.singleton y))
  internalRel_rel := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1

theorem def2 (T : PRE_TOPC.TopStruct.{u}) :
    (Omega T).toTopStruct = T ∧
    ∀ x y, x ∈ T.carrier → y ∈ T.carrier →
      (ORDERS_2.le (Omega T).toRelStr x y ↔ x ∈ PRE_TOPC.Cl T (TARSKI.singleton y)) := by
  refine ⟨rfl, fun x y hx hy => ?_⟩
  change TARSKI.pair x y ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, a, b, heq, hcl⟩
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
    exact hcl
  · intro hcl
    exact ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, rfl, hcl⟩

/-- `WAYBEL25:Lm1` — `T.carrier = (Omega T).carrier`. -/
theorem lm1 (T : PRE_TOPC.TopStruct.{u}) : T.carrier = (Omega T).carrier := rfl

/-- Cluster registrations for `Omega T`: empty, non-empty, `TopSpace-like`, reflexive. -/
theorem reg_Omega_empty {T : PRE_TOPC.TopStruct.{u}} (h : T.carrier = (∅ : TarskiSet.{u})) :
    (Omega T).carrier = (∅ : TarskiSet.{u}) := h

theorem reg_Omega_nonempty {T : PRE_TOPC.TopStruct.{u}} (h : T.carrier ≠ (∅ : TarskiSet.{u})) :
    (Omega T).carrier ≠ (∅ : TarskiSet.{u}) := h

theorem reg_Omega_isTopSpace {T : PRE_TOPC.TopStruct.{u}} (h : PRE_TOPC.isTopSpace T) :
    PRE_TOPC.isTopSpace (Omega T).toTopStruct := h

theorem reg_Omega_reflexive (T : PRE_TOPC.TopStruct.{u}) :
    ORDERS_2.isReflexive (Omega T).toRelStr := fun x hx =>
  ((def2 T).2 x x hx hx).mpr (PRE_TOPC.th18 (fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hx) x ((TARSKI.def1 x x).mpr rfl))

/-- `WAYBEL25:Lm2` — for `x, y ∈ T`, `x ∈ Cl {y} ↔ Cl {x} ⊆ Cl {y}`. -/
theorem lm2 {T : PRE_TOPC.TopStruct.{u}} {x y : TarskiSet.{u}}
    (hx : x ∈ T.carrier) (_hy : y ∈ T.carrier) :
    x ∈ PRE_TOPC.Cl T (TARSKI.singleton y) ↔
      PRE_TOPC.Cl T (TARSKI.singleton x) ⊆ PRE_TOPC.Cl T (TARSKI.singleton y) := by
  constructor
  · intro hxCl z hzCl
    have hzT : z ∈ T.carrier := PRE_TOPC.Cl_isSubset T _ z hzCl
    refine (cl_mem_iff hzT).mpr fun G hGT hGo hzG => ?_
    have hxG : x ∈ G := YELLOW14.th21 hzT hzCl hGT hGo hzG
    exact (cl_mem_iff hx).mp hxCl G hGT hGo hxG
  · intro hsub
    exact YELLOW14.th20 hx rfl hsub

/-- Cluster registration: `Omega T` is transitive. -/
theorem reg_Omega_transitive (T : PRE_TOPC.TopStruct.{u}) :
    ORDERS_2.isTransitive (Omega T).toRelStr := fun x y z hx hy hz hxy hyz => by
  have h1 := ((def2 T).2 x y hx hy).mp hxy
  have h2 := ((def2 T).2 y z hy hz).mp hyz
  exact ((def2 T).2 x z hx hz).mpr ((lm2 hx hz).mpr (fun w hw => (lm2 hy hz).mp h2 w ((lm2 hx hy).mp h1 w hw)))

/-- Cluster registration: `Omega T` is antisymmetric when `T` is `T_0`. -/
theorem reg_Omega_antisymmetric {T : PRE_TOPC.TopStruct.{u}} (hT0 : PRE_TOPC.isT0 T) :
    ORDERS_2.isAntisymmetric (Omega T).toRelStr := fun x y hx hy hxy hyx => by
  have h1 := ((def2 T).2 x y hx hy).mp hxy
  have h2 := ((def2 T).2 y x hy hx).mp hyx
  refine hT0 x y (mk_point hx) (mk_point hy) fun G hGT hGo => ?_
  exact ⟨fun hxG => YELLOW14.th21 hx h1 hGT hGo hxG, fun hyG => YELLOW14.th21 hy h2 hGT hGo hyG⟩

/-- `WAYBEL25:13` — `S = T → Omega S = Omega T`. -/
theorem th13 {S T : PRE_TOPC.TopStruct.{u}} (h : S = T) : Omega S = Omega T := h ▸ rfl

/-- `WAYBEL25:14` — `(Omega (product (M --> T))).toRelStr = product (M --> Omega T)`. -/
theorem th14 {M : TarskiSet.{u}} {T : PRE_TOPC.TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    (Omega (WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T)))).toRelStr =
      YELLOW_1.product M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr (Omega T).toRelStr)) := by
  let Jt := FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct T)
  let Jr := FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr (Omega T).toRelStr)
  have hmst : PBOOLE.isManySortedSet M Jt := ⟨FUNCOP_1.mapsTo_isFunction M _, (FUNCOP_1.th13 M _).1⟩
  have htyt : WAYBEL18.isTopStructYielding Jt := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmst.1.2).mp hv; exact ⟨T, FUNCOP_1.th7 (hmst.2 ▸ hi)⟩
  have h1st := WAYBEL18.isTopStructYielding_to_isOneSortedYielding hmst.1 htyt
  have hmsr : PBOOLE.isManySortedSet M Jr := ⟨FUNCOP_1.mapsTo_isFunction M _, (FUNCOP_1.th13 M _).1⟩
  have hryr : YELLOW_1.isRelStrYielding Jr := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsr.1.2).mp hv; exact ⟨(Omega T).toRelStr, FUNCOP_1.th7 (hmsr.2 ▸ hi)⟩
  have h1sr := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hmsr.1 hryr
  have hCeq : PRALG_1.Carrier M Jt = PRALG_1.Carrier M Jr := by
    have hCt := (PRALG_1.def13 hmst h1st).1
    have hCr := (PRALG_1.def13 hmsr h1sr).1
    refine FUNCT_1.th2 hCt.1 hCr.1 (hCt.2.trans hCr.2.symm) (fun i hi => ?_)
    have hiM : i ∈ M := hCt.2 ▸ hi
    obtain ⟨St, _, hStj, hSteq⟩ := (PRALG_1.def13 hmst h1st).2 i hiM
    obtain ⟨Sr, _, hSrj, hSreq⟩ := (PRALG_1.def13 hmsr h1sr).2 i hiM
    have h1 : St.carrier = T.carrier := (XTUPLE_0.th1 (hStj.symm.trans (FUNCOP_1.th7 hiM))).1
    have h2 : Sr.carrier = T.carrier := (XTUPLE_0.th1 (hSrj.symm.trans (FUNCOP_1.th7 hiM))).1
    rw [hSteq, hSreq, h1, h2]
  have hcar : (Omega (WAYBEL18.productTop M Jt)).carrier = (YELLOW_1.product M Jr).carrier := by
    change CARD_3.product (PRALG_1.Carrier M Jt) = CARD_3.product (PRALG_1.Carrier M Jr)
    rw [hCeq]
  have hrelAt : ∀ i, i ∈ M → WAYBEL_3.relAt Jr i = (Omega T).toRelStr := by
    intro i hi
    have hJi : FUNCT_1.apply Jr i = ORDERS_3.encodeRelStr (Omega T).toRelStr := FUNCOP_1.th7 hi
    have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply Jr i = ORDERS_3.encodeRelStr R := ⟨_, hJi⟩
    have hsp : FUNCT_1.apply Jr i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt Jr i) := by
      unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ORDERS_3.encodeRelStr_inj (hsp.symm.trans hJi)
  have hrel : (Omega (WAYBEL18.productTop M Jt)).InternalRel = (YELLOW_1.product M Jr).InternalRel := by
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨hprod, x, y, rfl, hcl⟩ := (AXIOMS.sep_iff _ _ p).mp hp
      have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hprod
      have hxr : x ∈ (YELLOW_1.product M Jr).carrier := hcar ▸ hx
      have hyr : y ∈ (YELLOW_1.product M Jr).carrier := hcar ▸ hy
      refine (WAYBEL_3.th28 hmsr hryr hxr hyr).mpr fun i hi => ?_
      rw [hrelAt i hi]
      exact ((def2 T).2 _ _ (YELLOW14.def4_redef hx hi) (YELLOW14.def4_redef hy hi)).mpr
        ((YELLOW14.th30 hTne hT hx hy).mp hcl i hi)
    · intro hp
      have hprod := (YELLOW_1.product M Jr).internalRel_rel p hp
      obtain ⟨x, y, hxr, hyr, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hprod
      have hx : x ∈ (WAYBEL18.productTop M Jt).carrier := hcar.symm ▸ hxr
      have hy : y ∈ (WAYBEL18.productTop M Jt).carrier := hcar.symm ▸ hyr
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, x, y, rfl, ?_⟩
      refine (YELLOW14.th30 hTne hT hx hy).mpr fun i hi => ?_
      have hle := (WAYBEL_3.th28 hmsr hryr hxr hyr).mp hp i hi
      rw [hrelAt i hi] at hle
      exact ((def2 T).2 _ _ (YELLOW14.def4_redef hx hi) (YELLOW14.def4_redef hy hi)).mp hle
  have hcar' : (Omega (WAYBEL18.productTop M Jt)).toRelStr.carrier = (YELLOW_1.product M Jr).carrier := hcar
  have hrel' : (Omega (WAYBEL18.productTop M Jt)).toRelStr.InternalRel = (YELLOW_1.product M Jr).InternalRel := hrel
  cases hA : (Omega (WAYBEL18.productTop M Jt)).toRelStr with | mk A1 Ar Af =>
  cases hB : (YELLOW_1.product M Jr) with | mk B1 Br Bf =>
  cases A1; cases B1
  rw [hA, hB] at hcar' hrel'
  simp only at hcar' hrel'; subst hcar'; subst hrel'; rfl

/-- `WAYBEL25:15` — for a Scott complete `TopLattice` `S`, `Omega S.toTopStruct = S`. -/
theorem th15 {S : WAYBEL_9.TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSSc : WAYBEL11.isScott S) :
    Omega S.toTopStruct = S := by
  have hSup : WAYBEL_0.isUpComplete S.toRelStr :=
    (WAYBEL_0.th75 hSP.1 hSP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hSC hSP.2.2 D).1
  have hrel : (Omega S.toTopStruct).InternalRel = S.InternalRel := by
    apply TARSKI.th1; intro p
    constructor
    · intro hp
      obtain ⟨hprod, x, y, rfl, hxCl⟩ := (AXIOMS.sep_iff _ _ p).mp hp
      have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hprod
      have hdown_cl : PRE_TOPC.isClosed S.toTopStruct (WAYBEL_0.downarrowPt S.toRelStr y) :=
        WAYBEL11.th11 hSP hSup hSSc hy
      have hsub : TARSKI.singleton y ⊆ WAYBEL_0.downarrowPt S.toRelStr y := fun z hz => by
        rw [(TARSKI.def1 y z).mp hz]; exact (WAYBEL_0.th17 hy hy).mpr (hSP.1 y hy)
      have hx_in : x ∈ WAYBEL_0.downarrowPt S.toRelStr y := Classical.byContradiction fun hnot => by
        have hcomp_open : PRE_TOPC.isOpen S.toTopStruct (S.carrier \ WAYBEL_0.downarrowPt S.toRelStr y) := hdown_cl
        have hcomp_sub : S.carrier \ WAYBEL_0.downarrowPt S.toRelStr y ⊆ S.carrier := XBOOLE_1.th36
        have hy_comp := YELLOW14.th21 hx hxCl hcomp_sub hcomp_open ((XBOOLE_0.def5 _ _ x).mpr ⟨hx, hnot⟩)
        exact ((XBOOLE_0.def5 _ _ y).mp hy_comp).2 (hsub y ((TARSKI.def1 y y).mpr rfl))
      exact (WAYBEL_0.th17 hy hx).mp hx_in
    · intro hp
      obtain ⟨x, y, hx', hy', rfl⟩ := (ZFMISC_1.def2 _ _ p).mp (S.internalRel_rel p hp)
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx', hy'⟩, x, y, rfl, ?_⟩
      refine (cl_mem_iff hx').mpr fun G hGT hGo hxG => ?_
      have hGup := ((hSSc G hGT).mp hGo).2
      exact ⟨y, (TARSKI.def1 y y).mpr rfl, hGup x y hx' hy' hxG hp⟩
  cases S with | mk S1 Sr Srf =>
  have hrel' : (Omega S1).InternalRel = Sr := hrel
  have h1 : (Omega S1).toTopStruct = S1 := rfl
  cases hO : Omega S1 with | mk O1 Or Orf =>
  rw [hO] at h1 hrel'
  simp only at h1 hrel'; subst h1; subst hrel'; rfl

/-- `WAYBEL25:16` — for a complete lattice `L` and Scott `TopAugmentation` `S` of `L`,
`(Omega S.toTopStruct).toRelStr = L`. -/
theorem th16 {L : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L)
    (hAug : YELLOW_9.isTopAugmentation L S) (hSSc : WAYBEL11.isScott S) :
    (Omega S.toTopStruct).toRelStr = L := by
  have h15 := th15 (hAug.symm ▸ hLP) (hAug.symm ▸ hLC) hSSc
  rw [h15]; exact hAug

/-- Cluster registration: `Omega S` is complete for a Scott complete `TopLattice` `S`. -/
theorem reg_Omega_complete {S : WAYBEL_9.TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSSc : WAYBEL11.isScott S) :
    LATTICE3.isCompletePoset (Omega S.toTopStruct).toRelStr := by
  rw [th15 hSP hSC hSSc]; exact hSC

/-- `WAYBEL25:17` — for a subspace `S` of `T`, `Omega S` is a full `SubRelStr` of `Omega T`. -/
theorem th17 {T S : PRE_TOPC.TopStruct.{u}} (hsub : PRE_TOPC.isSubSpace S T) :
    YELLOW_0.isSubRelStr (Omega T).toRelStr (Omega S).toRelStr ∧
    YELLOW_0.isFull (Omega T).toRelStr (Omega S).toRelStr := by
  have hiff : ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
      (x ∈ PRE_TOPC.Cl S (TARSKI.singleton y) ↔ x ∈ PRE_TOPC.Cl T (TARSKI.singleton y)) := by
    intro x y hxS hyS
    rw [cl_mem_iff hxS, cl_mem_iff (hsub.1 x hxS)]
    constructor
    · intro hS G hGT hGo hxG
      have hGS_sub : G ∩ S.carrier ⊆ S.carrier := fun z hz => ((XBOOLE_0.def4 G S.carrier z).mp hz).2
      have hGS_o : PRE_TOPC.isOpen S (G ∩ S.carrier) := (hsub.2 _ hGS_sub).mpr ⟨G, hGT, hGo, rfl⟩
      obtain ⟨z, hzy, hzGS⟩ := hS _ hGS_sub hGS_o ((XBOOLE_0.def4 G S.carrier x).mpr ⟨hxG, hxS⟩)
      exact ⟨z, hzy, ((XBOOLE_0.def4 G S.carrier z).mp hzGS).1⟩
    · intro hT G hGS hGo hxG
      obtain ⟨Q, hQT, hQo, rfl⟩ := (hsub.2 G hGS).mp hGo
      obtain ⟨z, hzy, hzQ⟩ := hT Q hQT hQo ((XBOOLE_0.def4 Q S.carrier x).mp hxG).1
      exact ⟨z, hzy, (XBOOLE_0.def4 Q S.carrier z).mpr ⟨hzQ, ((TARSKI.def1 y z).mp hzy) ▸ hyS⟩⟩
  have hfull : (Omega S).InternalRel = WELLORD1.restrict2 (Omega T).InternalRel (Omega S).carrier := by
    apply TARSKI.th1; intro p
    change p ∈ (Omega S).InternalRel ↔ p ∈ (Omega T).InternalRel ∩ ZFMISC_1.product S.carrier S.carrier
    rw [XBOOLE_0.def4]
    constructor
    · intro hp
      obtain ⟨hprod, x, y, rfl, hcl⟩ := (AXIOMS.sep_iff _ _ p).mp hp
      have ⟨hxS, hyS⟩ := ZFMISC_1.th87.mp hprod
      exact ⟨((def2 T).2 x y (hsub.1 x hxS) (hsub.1 y hyS)).mpr ((hiff x y hxS hyS).mp hcl), hprod⟩
    · rintro ⟨hpT, hprod⟩
      obtain ⟨x, y, hxS, hyS, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hprod
      exact ((def2 S).2 x y hxS hyS).mpr ((hiff x y hxS hyS).mpr (((def2 T).2 x y (hsub.1 x hxS) (hsub.1 y hyS)).mp hpT))
  refine ⟨⟨hsub.1, fun p hp => ?_⟩, hfull⟩
  have hp' : p ∈ WELLORD1.restrict2 (Omega T).InternalRel (Omega S).carrier := hfull ▸ hp
  exact ((XBOOLE_0.def4 _ _ p).mp hp').1

/-- `WAYBEL25:18` — a homeomorphism `h : S → T` is an order isomorphism `Omega S → Omega T`. -/
theorem th18 {S T : PRE_TOPC.TopStruct.{u}}
    {h : TarskiSet.{u}} (hhom : TOPS_2.isHomeomorphism S T h) :
    WAYBEL_0.isIsomorphic (Omega S).toRelStr (Omega T).toRelStr h := by
  by_cases hSe : S.carrier = (∅ : TarskiSet.{u})
  · have hTe : T.carrier = (∅ : TarskiSet.{u}) := (YELLOW14.th18 (Or.inl ⟨h, hhom⟩)).mp hSe
    exact Or.inr ⟨hSe, hTe⟩
  · have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := fun hTe => hSe ((YELLOW14.th18 (Or.inl ⟨h, hhom⟩)).mpr hTe)
    have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv h) T.carrier S.carrier :=
      FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hhom.1.1.1 hhom.2.2.2.1)
        ((RELAT_1.th20 (R := h)).1.symm.trans hhom.2.2.1)
        (by change RELAT_1.rng (RELAT_1.converse h) ⊆ _; rw [(RELAT_1.th20 (R := h)).2.symm, hhom.2.1])
    have cont_mon : ∀ {A B : PRE_TOPC.TopStruct.{u}} (hBne : B.carrier ≠ ∅) {f : TarskiSet.{u}},
        FUNCT_2.isFunctionOf f A.carrier B.carrier → PRE_TOPC.isContinuous A B f →
        ORDERS_3.isMonotone (Omega A).toRelStr (Omega B).toRelStr f := by
      intro A B hBne f hf hfc x y hx hy hle
      have hcl := ((def2 A).2 x y hx hy).mp hle
      have hfdom : RELAT_1.dom f = A.carrier := FUNCT_2.functionOf_dom_eq hf hBne
      refine ((def2 B).2 _ _ (FUNCT_2.th5 hf hBne hx) (FUNCT_2.th5 hf hBne hy)).mpr ?_
      refine (cl_mem_iff (FUNCT_2.th5 hf hBne hx)).mpr fun G hGB hGo hfxG => ?_
      have hinv_o := (TOPS_2.th43 hf (fun h => False.elim (hBne h))).mp hfc G hGB hGo
      have hinv_sub : RELAT_1.invimage f G ⊆ A.carrier := fun z hz => by
        obtain ⟨u, hzu, _⟩ := (RELAT_1.def14 f G z).mp hz
        exact (ZFMISC_1.th87.mp (hf.1.2 _ hzu)).1
      have hxinv : x ∈ RELAT_1.invimage f G :=
        (RELAT_1.def14 f G x).mpr ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hx, rfl⟩, hfxG⟩
      have hyinv := YELLOW14.th21 hx hcl hinv_sub hinv_o hxinv
      obtain ⟨u, hyu, huG⟩ := (RELAT_1.def14 f G y).mp hyinv
      have huy : u = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hyu).2
      exact ⟨FUNCT_1.apply f y, (TARSKI.def1 _ _).mpr rfl, huy ▸ huG⟩
    exact Or.inl ⟨hSe, hTne, hhom.2.2.2.1,
      cont_mon hTne hhom.1 hhom.2.2.2.2.1,
      hinv_fn,
      cont_mon hSe hinv_fn hhom.2.2.2.2.2⟩

/-- `WAYBEL25:19` — homeomorphic spaces have isomorphic specialization orders. -/
theorem th19 {S T : PRE_TOPC.TopStruct.{u}} (hhom : T_0TOPSP.areHomeomorphic S T) :
    WAYBEL_1.areIsomorphic (Omega S).toRelStr (Omega T).toRelStr := by
  obtain ⟨h, hh⟩ := hhom
  exact ⟨h, hh.1, th18 hh⟩

/-- `WAYBEL25:Lm3` — `isProjection` depends only on the `RelStr`. -/
theorem lm3 {S T : ORDERS_2.RelStr.{u}} (h : S = T) {f : TarskiSet.{u}}
    (hp : WAYBEL_1.isProjection S f) : WAYBEL_1.isProjection T f := h ▸ hp

/-- `WAYBEL25:21` & cluster registration — every continuous `f : Omega X → Omega Y` is monotone. -/
theorem th21 {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u})) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f) :
    ORDERS_3.isMonotone (Omega X).toRelStr (Omega Y).toRelStr f := by
  intro x y hx hy hle
  have hcl := ((def2 X).2 x y hx hy).mp hle
  have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hYne
  refine ((def2 Y).2 _ _ (FUNCT_2.th5 hf hYne hx) (FUNCT_2.th5 hf hYne hy)).mpr ?_
  refine (cl_mem_iff (FUNCT_2.th5 hf hYne hx)).mpr fun G hGY hGo hfxG => ?_
  have hinv_o := (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hfc G hGY hGo
  have hinv_sub : RELAT_1.invimage f G ⊆ X.carrier := fun z hz => by
    obtain ⟨u, hzu, _⟩ := (RELAT_1.def14 f G z).mp hz
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hzu)).1
  have hxinv : x ∈ RELAT_1.invimage f G :=
    (RELAT_1.def14 f G x).mpr ⟨FUNCT_1.apply f x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hx, rfl⟩, hfxG⟩
  have hyinv := YELLOW14.th21 hx hcl hinv_sub hinv_o hxinv
  obtain ⟨u, hyu, huG⟩ := (RELAT_1.def14 f G y).mp hyinv
  have huy : u = FUNCT_1.apply f y := ((FUNCT_1.th1 hf.1.1.2).mp hyu).2
  exact ⟨FUNCT_1.apply f y, (TARSKI.def1 _ _).mpr rfl, huy ▸ huG⟩

private theorem BoolePoset_isLATTICE (X : TarskiSet.{u}) :
    WAYBEL_0.isLATTICE (YELLOW_1.BoolePoset X) := by
  have hBne : ¬ STRUCT_0.isEmpty (YELLOW_1.BoolePoset X).toOneSorted :=
    mem_ne ((ZFMISC_1.def1 X (∅ : TarskiSet.{u})).mpr (fun _ h => False.elim (not_mem_empty _ h)))
  have hBP : ORDERS_2.isPoset (YELLOW_1.BoolePoset X) := by
    refine ⟨fun a ha => (YELLOW_1.th2 ha ha).mpr (fun _ h => h),
      fun a b c ha hb hc hab hbc => (YELLOW_1.th2 ha hc).mpr (fun z hz => (YELLOW_1.th2 hb hc).mp hbc z ((YELLOW_1.th2 ha hb).mp hab z hz)),
      fun a b ha hb hab hba => TARSKI.th1 fun z => ⟨(YELLOW_1.th2 ha hb).mp hab z, (YELLOW_1.th2 hb ha).mp hba z⟩⟩
  have hI : LATTICE3.withInfima (YELLOW_1.BoolePoset X) := by
    refine ⟨hBne, fun a b ha hb => ?_⟩
    refine ⟨a ∩ b, (ZFMISC_1.def1 X _).mpr (fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1),
      (YELLOW_1.th2 ((ZFMISC_1.def1 X _).mpr (fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1)) ha).mpr
        (fun z hz => ((XBOOLE_0.def4 a b z).mp hz).1),
      (YELLOW_1.th2 ((ZFMISC_1.def1 X _).mpr (fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1)) hb).mpr
        (fun z hz => ((XBOOLE_0.def4 a b z).mp hz).2),
      fun v hv hva hvb => (YELLOW_1.th2 hv ((ZFMISC_1.def1 X _).mpr (fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1))).mpr
        (fun z hz => (XBOOLE_0.def4 a b z).mpr ⟨(YELLOW_1.th2 hv ha).mp hva z hz, (YELLOW_1.th2 hv hb).mp hvb z hz⟩)⟩
  have hS : LATTICE3.withSuprema (YELLOW_1.BoolePoset X) := by
    refine ⟨hBne, fun a b ha hb => ?_⟩
    have habX : a ∪ b ∈ (YELLOW_1.BoolePoset X).carrier :=
      (ZFMISC_1.def1 X _).mpr fun z hz => by
        rcases (XBOOLE_0.def3 a b z).mp hz with h | h
        · exact (ZFMISC_1.def1 X a).mp ha z h
        · exact (ZFMISC_1.def1 X b).mp hb z h
    refine ⟨a ∪ b, habX,
      (YELLOW_1.th2 ha habX).mpr (fun z hz => (XBOOLE_0.def3 a b z).mpr (Or.inl hz)),
      (YELLOW_1.th2 hb habX).mpr (fun z hz => (XBOOLE_0.def3 a b z).mpr (Or.inr hz)),
      fun v hv hav hbv => (YELLOW_1.th2 habX hv).mpr fun z hz => by
        rcases (XBOOLE_0.def3 a b z).mp hz with h | h
        · exact (YELLOW_1.th2 ha hv).mp hav z h
        · exact (YELLOW_1.th2 hb hv).mp hbv z h⟩
  exact ⟨hI, hS, hBP⟩

private theorem scott_cont_dsp {TL : WAYBEL_9.TopRelStr.{u}}
    (hne : TL.carrier ≠ (∅ : TarskiSet.{u}))
    (hP : ORDERS_2.isPoset TL.toRelStr) (hC : LATTICE3.isCompletePoset TL.toRelStr)
    (hSc : WAYBEL11.isScott TL) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f TL.carrier TL.carrier)
    (hfc : PRE_TOPC.isContinuous TL.toTopStruct TL.toTopStruct f) :
    WAYBEL_0.isDirectedSupsPreserving TL.toRelStr TL.toRelStr f := by
  have hup : WAYBEL_0.isUpComplete TL.toRelStr :=
    (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hC hP.2.2 D).1
  have hmon : ORDERS_3.isMonotone TL.toRelStr TL.toRelStr f :=
    WAYBEL17.th4 hP hup hSc hP hup hSc hne hf hfc
  intro D hDsub hDne hDdir _
  have hsupD := YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 D).1
  have hsupfD := YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 (RELAT_1.image f D)).1
  have hle1 : ORDERS_2.le TL.toRelStr (YELLOW_0.sup (RELAT_1.image f D) TL.toRelStr)
      (FUNCT_1.apply f (YELLOW_0.sup D TL.toRelStr)) := by
    refine hsupfD.2.2.1 _ (FUNCT_2.th5 hf hne hsupD.1) fun y _ hy => ?_
    obtain ⟨x, hxy, hxD⟩ := (RELAT_1.def13 f D y).mp hy
    have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
    rw [hyeq]; exact hmon x _ (hDsub x hxD) hsupD.1 (hsupD.2.1 x (hDsub x hxD) hxD)
  have hle2 : ORDERS_2.le TL.toRelStr (FUNCT_1.apply f (YELLOW_0.sup D TL.toRelStr))
      (YELLOW_0.sup (RELAT_1.image f D) TL.toRelStr) := by
    apply Classical.byContradiction; intro hnot
    have hU_cl : PRE_TOPC.isClosed TL.toTopStruct
        (WAYBEL_0.downarrowPt TL.toRelStr (YELLOW_0.sup (RELAT_1.image f D) TL.toRelStr)) :=
      WAYBEL11.th11 hP hup hSc hsupfD.1
    let V := TL.carrier \ WAYBEL_0.downarrowPt TL.toRelStr (YELLOW_0.sup (RELAT_1.image f D) TL.toRelStr)
    have hVo : PRE_TOPC.isOpen TL.toTopStruct V := hU_cl
    have hVsub : V ⊆ TL.carrier := XBOOLE_1.th36
    have hinv_o : PRE_TOPC.isOpen TL.toTopStruct (RELAT_1.invimage f V) :=
      (TOPS_2.th43 hf (fun h => False.elim (hne h))).mp hfc V hVsub hVo
    have hinv_sub : RELAT_1.invimage f V ⊆ TL.carrier := fun z hz => by
      obtain ⟨u, hzu, _⟩ := (RELAT_1.def14 f V z).mp hz
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hzu)).1
    have hfsupV : FUNCT_1.apply f (YELLOW_0.sup D TL.toRelStr) ∈ V :=
      (XBOOLE_0.def5 _ _ _).mpr ⟨FUNCT_2.th5 hf hne hsupD.1,
        fun hmem => hnot ((WAYBEL_0.th17 hsupfD.1 (FUNCT_2.th5 hf hne hsupD.1)).mp hmem)⟩
    have hsup_inv : YELLOW_0.sup D TL.toRelStr ∈ RELAT_1.invimage f V :=
      (RELAT_1.def14 f V _).mpr ⟨FUNCT_1.apply f (YELLOW_0.sup D TL.toRelStr),
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hf hne).symm ▸ hsupD.1, rfl⟩, hfsupV⟩
    have hmeet := ((hSc _ hinv_sub).mp hinv_o).1 D hDsub hDne hDdir hsup_inv
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hmeet
    have ⟨hdD, hdinv⟩ := (XBOOLE_0.def4 D _ d).mp hd
    obtain ⟨u, hdu, huV⟩ := (RELAT_1.def14 f V d).mp hdinv
    have hufd : u = FUNCT_1.apply f d := ((FUNCT_1.th1 hf.1.1.2).mp hdu).2
    have hfd_im : FUNCT_1.apply f d ∈ RELAT_1.image f D :=
      (RELAT_1.def13 f D _).mpr ⟨d, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(FUNCT_2.functionOf_dom_eq hf hne).symm ▸ hDsub d hdD, rfl⟩, hdD⟩
    exact ((XBOOLE_0.def5 _ _ u).mp huV).2 ((WAYBEL_0.th17 hsupfD.1 (hufd ▸ FUNCT_2.th5 hf hne (hDsub d hdD))).mpr
      (hufd ▸ hsupfD.2.1 _ (FUNCT_2.th5 hf hne (hDsub d hdD)) hfd_im))
  exact ⟨(YELLOW_0.th17 hC hP.2.2 (RELAT_1.image f D)).1,
    hP.2.2 _ _ hsupfD.1 (FUNCT_2.th5 hf hne hsupD.1) hle1 hle2⟩

/-- `WAYBEL25:20` & cluster registration — for an injective `T_0-TopSpace` `T`,
`Omega T` is a complete continuous LATTICE. -/
theorem th20 {T : PRE_TOPC.TopStruct.{u}}
    (hT0 : T_0TOPSP.isT0TopSpace T) (hTinj : WAYBEL18.isInjective T) :
    WAYBEL_0.isLATTICE (Omega T).toRelStr ∧
    LATTICE3.isCompletePoset (Omega T).toRelStr ∧
    WAYBEL_3.isContinuous (Omega T).toRelStr := by
  obtain ⟨M, hMne, hret⟩ := WAYBEL18.th19 hT0 hTinj
  obtain ⟨f, hf, hfc, hff, hhom⟩ := hret
  let SS := WAYBEL18.Sierpinski_Space.{u}
  let B := YELLOW_1.BoolePoset (WAYBEL18.one1.{u})
  let PmS := WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct SS))
  let PmB := YELLOW_1.product M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B))
  let TL : WAYBEL_9.TopRelStr.{u} :=
    { carrier := PmB.carrier
      topology := AXIOMS.sep (ZFMISC_1.bool PmB.carrier)
        (fun U => WAYBEL11.isInaccessible PmB U ∧ WAYBEL_0.isUpper PmB U)
      topology_family := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
      InternalRel := PmB.InternalRel
      internalRel_rel := PmB.internalRel_rel }
  have hB_cl : WAYBEL_0.isLATTICE B ∧ LATTICE3.isCompletePoset B :=
    ⟨BoolePoset_isLATTICE (WAYBEL18.one1.{u}), YELLOW_1.BoolePoset_complete (WAYBEL18.one1.{u})⟩
  have hmsB : PBOOLE.isManySortedSet M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) :=
    ⟨FUNCOP_1.mapsTo_isFunction M _, (FUNCOP_1.th13 M _).1⟩
  have hryB : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsB.1.2).mp hv; exact ⟨B, FUNCOP_1.th7 (hmsB.2 ▸ hi)⟩
  have hneB : WAYBEL_3.isNonEmptyYielding (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) := by
    intro v hv R hR
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsB.1.2).mp hv
    have hRB : R = B := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsB.2 ▸ hi)))
    rw [hRB]; exact mem_ne ((ZFMISC_1.def1 _ (∅ : TarskiSet.{u})).mpr (fun _ h => False.elim (not_mem_empty _ h)))
  have hrfB : WAYBEL_3.isReflexiveYielding (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) := by
    intro v hv R hR
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsB.1.2).mp hv
    have hRB : R = B := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsB.2 ▸ hi)))
    rw [hRB]; exact hB_cl.1.2.2.1
  have hrelAtB : ∀ i, i ∈ M → WAYBEL_3.relAt (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i = B := by
    intro i hi
    have hJi := FUNCOP_1.th7 (A := M) (z := ORDERS_3.encodeRelStr B) hi
    have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i = ORDERS_3.encodeRelStr R := ⟨B, hJi⟩
    have hsp : FUNCT_1.apply (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i) := by
      unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ORDERS_3.encodeRelStr_inj (hsp.symm.trans hJi)
  have ⟨hPmB_lat, hPmB_C⟩ := WAYBEL_3.th31 hmsB hryB hneB hrfB (fun i hi => by rw [hrelAtB i hi]; exact hB_cl)
  have hPmB_ne : PmB.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL_3.reg_product_nonempty hmsB hryB hneB
  have hPmB_cont : WAYBEL_3.isContinuous PmB := by
    obtain ⟨e, hefn, heiso⟩ := WAYBEL18.th14 hMne
    have hBM_ne : (YELLOW_1.BoolePoset M).carrier ≠ (∅ : TarskiSet.{u}) :=
      mem_ne ((ZFMISC_1.def1 M (∅ : TarskiSet.{u})).mpr (fun _ h => False.elim (not_mem_empty _ h)))
    have hBM_L := BoolePoset_isLATTICE M
    have hBM_cont : WAYBEL_3.isContinuous (YELLOW_1.BoolePoset M) :=
      ((WAYBEL_8.th7 hBM_L).mp (WAYBEL_8.th31 M)).1
    exact WAYBEL15.th9 hBM_ne hPmB_ne hBM_L.2.2 hPmB_lat.2.2 ⟨e, hefn, heiso.1⟩ hBM_cont
  have hTL_sc : WAYBEL11.isScott TL := fun U hU => by
    change U ∈ AXIOMS.sep (ZFMISC_1.bool PmB.carrier) _ ↔ _
    rw [AXIOMS.sep_iff]
    exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ U).mpr hU, p⟩⟩
  have hTL_car : TL.carrier = PmS.carrier := th3 (T := TL) rfl
  have hTL_top : TL.topology = PmS.topology := WAYBEL18.th15 hMne (T := TL) rfl hTL_sc
  have hTL_eq : TL.toTopStruct = PmS := by
    cases h1 : TL.toTopStruct with | mk a1 at1 af1 =>
    cases h2 : PmS with | mk b1 bt1 bf1 =>
    cases a1; cases b1; rw [h1, h2] at hTL_car hTL_top
    simp only at hTL_car hTL_top; subst hTL_car; subst hTL_top; rfl
  have hPmB_up : WAYBEL_0.isUpComplete PmB :=
    (WAYBEL_0.th75 hPmB_lat.2.2.1 hPmB_lat.2.2.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hPmB_C hPmB_lat.2.2.2.2 D).1
  have hff_fn : FUNCT_2.isFunctionOf f PmB.carrier PmB.carrier := hTL_car.symm ▸ hf
  have hff_cont : PRE_TOPC.isContinuous TL.toTopStruct TL.toTopStruct f := hTL_eq.symm ▸ hfc
  have hff_dsp : WAYBEL_0.isDirectedSupsPreserving PmB PmB f :=
    scott_cont_dsp (TL := TL) hPmB_ne hPmB_lat.2.2 hPmB_C hTL_sc hff_fn hff_cont
  have hff_mon : ORDERS_3.isMonotone PmB PmB f :=
    YELLOW_2.th16 hPmB_ne hPmB_lat.2.2 hPmB_lat.2.1 hff_fn hff_dsp
  have hff_proj : WAYBEL_1.isProjection PmB f := ⟨hff, hff_mon⟩
  have ⟨hImg_lat, hImg_C, hImg_cont⟩ :=
    WAYBEL15.th15 hPmB_ne hPmB_lat hPmB_C hPmB_cont hff_fn hff_proj hff_dsp
  have hOm_eq : (Omega (WAYBEL18.Image PmS f)).toRelStr = YELLOW_2.Image PmB f := by
    have hsub_PmS : PRE_TOPC.isSubSpace (WAYBEL18.Image PmS f) PmS :=
      ⟨fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hf.1.2 _ hxy)).2,
       fun P hP => by
         change P ∈ AXIOMS.sep (ZFMISC_1.bool (RELAT_1.rng f)) _ ↔ _
         rw [AXIOMS.sep_iff]
         exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ P).mpr hP, p⟩⟩⟩
    have hOm_full := (th17 hsub_PmS).2
    have hOm_PmS : (Omega PmS).toRelStr = PmB := by
      rw [← hTL_eq]
      exact th16 hPmB_lat.2.2 hPmB_C (S := TL) rfl hTL_sc
    have hcar_eq : (Omega (WAYBEL18.Image PmS f)).carrier = (YELLOW_2.Image PmB f).carrier := rfl
    have hImg_full : YELLOW_0.isFull PmB (YELLOW_2.Image PmB f) :=
      (YELLOW_0.def15 (fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hff_fn.1.2 _ hxy)).2)).2.1
    rw [hOm_PmS] at hOm_full
    exact YELLOW_0.th57 hOm_full hImg_full hcar_eq
  have hiso : WAYBEL_1.areIsomorphic (YELLOW_2.Image PmB f) (Omega T).toRelStr :=
    hOm_eq ▸ th19 hhom
  have hImg_ne : (YELLOW_2.Image PmB f).carrier ≠ (∅ : TarskiSet.{u}) :=
    WAYBEL18.Image_nonempty (X := PmS.toOneSorted) (Y := PmS) (hTL_car ▸ hPmB_ne) (hTL_car ▸ hPmB_ne) hf
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hT0.1
  have hOmT_P : ORDERS_2.isPoset (Omega T).toRelStr :=
    ⟨reg_Omega_reflexive T, reg_Omega_transitive T, reg_Omega_antisymmetric (isT0_of_isT0TopSpace hT0)⟩
  have hOmT_I : LATTICE3.withInfima (Omega T).toRelStr := YELLOW14.th11 hImg_ne hTne hiso hImg_lat.1
  have hOmT_S : LATTICE3.withSuprema (Omega T).toRelStr := YELLOW14.th12 hImg_ne hTne hiso hImg_lat.2.1
  have hOmT_C : LATTICE3.isCompletePoset (Omega T).toRelStr := WAYBEL20.th18 hImg_ne hTne hiso hImg_C
  have hOmT_cont : WAYBEL_3.isContinuous (Omega T).toRelStr :=
    WAYBEL15.th9 hImg_ne hTne hImg_lat.2.2 hOmT_P hiso hImg_cont
  exact ⟨⟨hOmT_I, hOmT_S, hOmT_P⟩, hOmT_C, hOmT_cont⟩

/-- `WAYBEL25:22` & cluster registration — in `Omega T`, `Cl {x} = downarrow x`. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.Cl T (TARSKI.singleton x) = WAYBEL_0.downarrowPt (Omega T).toRelStr x := by
  apply TARSKI.th1; intro y
  constructor
  · intro hyCl
    have hyT : y ∈ T.carrier := PRE_TOPC.Cl_isSubset T _ y hyCl
    exact (WAYBEL_0.th17 hx hyT).mpr (((def2 T).2 y x hyT hx).mpr hyCl)
  · intro hyD
    have hyT : y ∈ T.carrier := WAYBEL_0.downarrow_sub (Omega T).toRelStr (TARSKI.singleton x) y hyD
    exact ((def2 T).2 y x hyT hx).mp ((WAYBEL_0.th17 hx hyT).mp hyD)

theorem reg_Cl_singleton_nonempty_lower_directed {T : PRE_TOPC.TopStruct.{u}}
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    PRE_TOPC.Cl T (TARSKI.singleton x) ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isLower (Omega T).toRelStr (PRE_TOPC.Cl T (TARSKI.singleton x)) ∧
    WAYBEL_0.isDirected (Omega T).toRelStr (PRE_TOPC.Cl T (TARSKI.singleton x)) := by
  rw [th22 hx]
  have hd := WAYBEL_0.downarrowPt_nonempty_directed (reg_Omega_reflexive T) hx
  exact ⟨hd.1, WAYBEL_0.downarrow_isLower (reg_Omega_transitive T) _, hd.2⟩

/-- `WAYBEL25:23` & cluster registration — every open subset of `Omega X` is upper. -/
theorem th23 {X : PRE_TOPC.TopStruct.{u}} {A : TarskiSet.{u}}
    (hA : A ⊆ X.carrier) (hAo : PRE_TOPC.isOpen X A) :
    WAYBEL_0.isUpper (Omega X).toRelStr A := by
  intro x y hx hy hxA hxy
  exact YELLOW14.th21 hx (((def2 X).2 x y hx hy).mp hxy) hA hAo hxA


/-- `WAYBEL25:Lm4` — for a net `N` of `ContMaps(X, Omega Y)`, `N.mapping ∈ Funcs(N.carrier, Funcs(X.carrier, Y.carrier))`
and `N.mapping` is Function-yielding. -/
theorem lm4 {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u})) :
    N.mapping ∈ FUNCT_2.Funcs N.carrier (FUNCT_2.Funcs X.carrier Y.carrier) ∧
    FUNCOP_1.isFunctionYielding N.mapping := by
  have hsub : (WAYBEL24.ContMaps X (Omega Y)).carrier ⊆ FUNCT_2.Funcs X.carrier Y.carrier := by
    intro f hf
    have ⟨hfn, _⟩ := (WAYBEL24.th21 hYne).mpr hf
    exact (FUNCT_2.def2 X.carrier Y.carrier f).mpr ⟨f, hfn.1.1, rfl, FUNCT_2.functionOf_dom_eq hfn hYne,
      fun y hy => by obtain ⟨x, hxy⟩ := (RELAT_1.rng_iff f y).mp hy; exact (ZFMISC_1.th87.mp (hfn.1.2 _ hxy)).2⟩
  have hdom : RELAT_1.dom N.mapping = N.carrier := FUNCT_2.functionOf_dom_eq N.mapping_fn hCne
  have hrng : RELAT_1.rng N.mapping ⊆ FUNCT_2.Funcs X.carrier Y.carrier := fun f hf => by
    obtain ⟨j, hjf⟩ := (RELAT_1.rng_iff N.mapping f).mp hf
    exact hsub f (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hjf)).2
  refine ⟨(FUNCT_2.def2 _ _ N.mapping).mpr ⟨N.mapping, N.mapping_fn.1.1, rfl, hdom, hrng⟩, ?_⟩
  intro j hj
  have hfj : FUNCT_1.apply N.mapping j ∈ FUNCT_2.Funcs X.carrier Y.carrier :=
    hrng _ ((FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, hj, rfl⟩)
  obtain ⟨g, hg, hgeq, _, _⟩ := (FUNCT_2.def2 X.carrier Y.carrier _).mp hfj
  exact hgeq ▸ hg

/-- Cluster registration: every net of `ContMaps(X, Omega Y)` is Function-yielding. -/
theorem reg_net_ContMaps_FunctionYielding {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u})) :
    YELLOW14.isFunctionYieldingNet N := (lm4 hYne hCne).2

/-- `WAYBEL25:def 3` — `commute(N, i, S)`: given a net `N` of `T` where `T.carrier ⊆ (S |^ I).carrier`,
the net in `S` with the same underlying `RelStr` as `N` and mapping `(commute N.mapping).i`. -/
noncomputable def commuteNet {I : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : T.carrier ⊆ (YELLOW_1.powerRelStr I S).carrier)
    (N : WAYBEL_0.NetStr T.toOneSorted) (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (i : TarskiSet.{u}) (hi : i ∈ I) :
    WAYBEL_0.NetStr S.toOneSorted where
  carrier := N.carrier
  InternalRel := N.InternalRel
  internalRel_rel := N.internalRel_rel
  mapping := FUNCT_1.apply (FUNCT_6.commute N.mapping) i
  mapping_fn := by
    have hTsubF : T.carrier ⊆ FUNCT_2.Funcs I S.carrier := by
      intro f hf; exact (YELLOW_1.th28 I S) ▸ hsub f hf
    have hNmem : N.mapping ∈ FUNCT_2.Funcs N.carrier (FUNCT_2.Funcs I S.carrier) :=
      (FUNCT_2.def2 _ _ N.mapping).mpr ⟨N.mapping, N.mapping_fn.1.1, rfl,
        FUNCT_2.functionOf_dom_eq N.mapping_fn hTne,
        fun f hf => by
          obtain ⟨j, hjf⟩ := (RELAT_1.rng_iff N.mapping f).mp hf
          exact hTsubF f (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hjf)).2⟩
    have ⟨hdom, hrng⟩ := EQUATION.th3 hNne hIne hNmem hi
    have hcf := FUNCT_6.th55 hNne hIne hNmem
    obtain ⟨g, hgn, hgeq, hgdom, _⟩ := (FUNCT_2.def2 I (FUNCT_2.Funcs N.carrier S.carrier) _).mp hcf
    have hfn : FUNCT_1.isFunction (FUNCT_1.apply (FUNCT_6.commute N.mapping) i) :=
      FUNCT_6.th54 (hgeq.symm ▸ (hgdom.symm ▸ hi))
    exact FUNCT_2.functionOf_of hfn hdom hrng

theorem def3 {I : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : T.carrier ⊆ (YELLOW_1.powerRelStr I S).carrier)
    (N : WAYBEL_0.NetStr T.toOneSorted) (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (i : TarskiSet.{u}) (hi : i ∈ I) :
    (commuteNet hIne hTne hsub N hNne i hi).toRelStr = N.toRelStr ∧
    (commuteNet hIne hTne hsub N hNne i hi).mapping = FUNCT_1.apply (FUNCT_6.commute N.mapping) i :=
  ⟨rfl, rfl⟩

/-- `commuteNet` of a net is a net. -/
theorem commuteNet_isNet {I : TarskiSet.{u}} {S T : ORDERS_2.RelStr.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hsub : T.carrier ⊆ (YELLOW_1.powerRelStr I S).carrier)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hNnet : WAYBEL_0.isNet N) (i : TarskiSet.{u}) (hi : i ∈ I) :
    WAYBEL_0.isNet (commuteNet hIne hTne hsub N hNne i hi) := hNnet

theorem contMaps_sub_power (X Y : PRE_TOPC.TopStruct.{u}) :
    (WAYBEL24.ContMaps X (Omega Y)).carrier ⊆
      (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr).carrier :=
  fun _ hf => ((AXIOMS.sep_iff _ _ _).mp hf).1

/-- `WAYBEL25:24` — for a net `N` of `ContMaps(X, Omega Y)`,
`(commute(N, x, Omega Y)).i = (N.i).x`. -/
theorem th24 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}))
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    {i x : TarskiSet.{u}} (hi : i ∈ N.carrier) (hx : x ∈ X.carrier) :
    FUNCT_1.apply (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx).mapping i =
      FUNCT_1.apply (FUNCT_1.apply N.mapping i) x := by
  have hNmem := (lm4 hYne hCne (N := N)).1
  exact (FUNCT_6.th56 hNne hXne hNmem hi hx rfl rfl).1

/-- `WAYBEL25:25` & cluster registration — if `N` is an eventually-directed net of
`ContMaps(X, Omega Y)`, then `commute(N, x, Omega Y)` is eventually-directed. -/
theorem th25 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}))
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hNdir : WAYBEL_0.isEventuallyDirected (L := WAYBEL24.ContMaps X (Omega Y)) N)
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    WAYBEL_0.isEventuallyDirected (L := (Omega Y).toRelStr)
      (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx) := by
  intro i hi
  obtain ⟨k, hk, hkb⟩ := hNdir i hi
  refine ⟨k, hk, fun j hj hkj => ?_⟩
  have hmem := hkb j hj hkj
  obtain ⟨_, m, hm, hjm, hle⟩ := (AXIOMS.sep_iff _ _ _).mp hmem
  have hNm_le : ORDERS_2.le (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr)
      (WAYBEL_0.netApply N i) (WAYBEL_0.netApply N j) := by
    rw [hjm]
    exact ((XBOOLE_0.def4 _ _ _).mp hle).1
  have hNiP : WAYBEL_0.netApply N i ∈ (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr).carrier :=
    contMaps_sub_power X Y _ (WAYBEL_0.netApply_mem hCne N hi)
  have hNjP : WAYBEL_0.netApply N j ∈ (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr).carrier :=
    contMaps_sub_power X Y _ (WAYBEL_0.netApply_mem hCne N hj)
  have hpt : ORDERS_2.le (Omega Y).toRelStr
      (FUNCT_1.apply (WAYBEL_0.netApply N i) x) (FUNCT_1.apply (WAYBEL_0.netApply N j) x) :=
    (YELLOW_1.powerRelStr_le_iff hNiP hNjP).mp hNm_le x hx
  have hci : WAYBEL_0.netApply (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx) i =
      FUNCT_1.apply (WAYBEL_0.netApply N i) x := th24 hXne hYne hCne hNne hi hx
  have hcj : WAYBEL_0.netApply (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx) j =
      FUNCT_1.apply (WAYBEL_0.netApply N j) x := th24 hXne hYne hCne hNne hj hx
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨WAYBEL_0.netApply_mem hYne _ hj, j, hj, rfl, ?_⟩
  rw [hci, hcj]; exact hpt

/-- `WAYBEL25:Lm5` — for a net `N` of `ContMaps(X, Omega Y)`, `N.i` is a function `X → Y`. -/
theorem lm5 {X Y : PRE_TOPC.TopStruct.{u}}
    (hYne : Y.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}))
    {i : TarskiSet.{u}} (hi : i ∈ N.carrier) :
    FUNCT_2.isFunctionOf (WAYBEL_0.netApply N i) X.carrier (Omega Y).carrier ∧
    FUNCT_2.isFunctionOf (WAYBEL_0.netApply N i) X.carrier Y.carrier := by
  have h := ((WAYBEL24.th21 hYne).mpr (WAYBEL_0.netApply_mem hCne N hi)).1
  exact ⟨h, h⟩

/-- `WAYBEL25:Lm6` — `(commute(N, x, Omega Y)).carrier = N.carrier`. -/
theorem lm6 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}))
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : x ∈ X.carrier) :
    (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx).carrier = N.carrier := rfl

open Classical in
/-- `WAYBEL25:26` — if `commute(N, x, Omega Y)` has a sup for every `x ∈ X`, then
`rng N.mapping` has a sup in `(Omega Y) |^ X.carrier`. -/
theorem th26 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hY0 : T_0TOPSP.isT0TopSpace Y)
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}))
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hsupx : ∀ x (hx : x ∈ X.carrier),
      YELLOW_0.exSupOf (RELAT_1.rng (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx).mapping)
        (Omega Y).toRelStr) :
    YELLOW_0.exSupOf (RELAT_1.rng N.mapping)
      (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr) := by
  have hYne : Y.carrier ≠ (∅ : TarskiSet.{u}) := hY0.1
  have hYanti : ORDERS_2.isAntisymmetric (Omega Y).toRelStr := reg_Omega_antisymmetric hY0.2.2
  let P := YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr
  let s_of : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if hx : x ∈ X.carrier then
      YELLOW_0.sup (RELAT_1.rng (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx).mapping)
        (Omega Y).toRelStr
    else (∅ : TarskiSet.{u})
  let f := PBOOLE.msLambda X.carrier s_of
  have hfms := PBOOLE.msLambda_isManySortedSet X.carrier s_of
  have hfP : f ∈ P.carrier := by
    rw [← YELLOW_1.th28]
    refine (FUNCT_2.def2 X.carrier Y.carrier f).mpr ⟨f, hfms.1, rfl, hfms.2, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hfms.1.2).mp hz
    have hxX : x ∈ X.carrier := hfms.2 ▸ hx
    rw [PBOOLE.msLambda_apply _ hxX]; dsimp only [s_of]; rw [dite_eq_left hxX]
    exact (YELLOW_0.def9 (hsupx x hxX)).1
  have hNdom : RELAT_1.dom N.mapping = N.carrier := FUNCT_2.functionOf_dom_eq N.mapping_fn hCne
  have hle_f : LATTICE3.isSetLEThan P (RELAT_1.rng N.mapping) f := by
    intro g hgP hgrng
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hgrng
    have hjN : j ∈ N.carrier := hNdom ▸ hj
    refine (YELLOW_1.powerRelStr_le_iff hgP hfP).mpr fun x hx => ?_
    rw [PBOOLE.msLambda_apply _ hx]; dsimp only [s_of]; rw [dite_eq_left hx]
    let hcx := commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx
    have hmem : FUNCT_1.apply (FUNCT_1.apply N.mapping j) x ∈ RELAT_1.rng hcx.mapping := by
      have hdomc : RELAT_1.dom hcx.mapping = N.carrier :=
        FUNCT_2.functionOf_dom_eq hcx.mapping_fn hYne
      refine (FUNCT_1.def3 hcx.mapping_fn.1.1.2).mpr ⟨j, hdomc.symm ▸ hjN, ?_⟩
      exact (th24 hXne hYne hCne hNne hjN hx).symm
    exact (YELLOW_0.def9 (hsupx x hx)).2.1 _ (FUNCT_2.th5 (lm5 hYne hCne hjN).1 hYne hx) hmem
  have hmin : ∀ b, b ∈ P.carrier → LATTICE3.isSetLEThan P (RELAT_1.rng N.mapping) b → ORDERS_2.le P f b := by
    intro b hbP hble
    refine (YELLOW_1.powerRelStr_le_iff hfP hbP).mpr fun x hx => ?_
    rw [PBOOLE.msLambda_apply _ hx]; dsimp only [s_of]; rw [dite_eq_left hx]
    have hbxY : FUNCT_1.apply b x ∈ Y.carrier := by
      have hbF : b ∈ FUNCT_2.Funcs X.carrier Y.carrier := by change _ ∈ FUNCT_2.Funcs X.carrier (Omega Y).toRelStr.carrier; rw [YELLOW_1.th28]; exact hbP
      obtain ⟨g, hg, hgeq, hgdom, hgrng⟩ := (FUNCT_2.def2 X.carrier Y.carrier b).mp hbF
      rw [hgeq]; exact hgrng _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hgdom.symm ▸ hx, rfl⟩)
    refine (YELLOW_0.def9 (hsupx x hx)).2.2.1 _ hbxY fun y hyY hyrng => ?_
    let hcx := commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx
    have hdomc : RELAT_1.dom hcx.mapping = N.carrier := FUNCT_2.functionOf_dom_eq hcx.mapping_fn hYne
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hcx.mapping_fn.1.1.2).mp hyrng
    have hjN : j ∈ N.carrier := hdomc ▸ hj
    rw [th24 hXne hYne hCne hNne hjN hx]
    have hNjP : FUNCT_1.apply N.mapping j ∈ P.carrier :=
      contMaps_sub_power X Y _ (WAYBEL_0.netApply_mem hCne N hjN)
    have hNjrng : FUNCT_1.apply N.mapping j ∈ RELAT_1.rng N.mapping :=
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, hNdom.symm ▸ hjN, rfl⟩
    exact (YELLOW_1.powerRelStr_le_iff hNjP hbP).mp (hble _ hNjP hNjrng) x hx
  have hPanti : ORDERS_2.isAntisymmetric P := fun a b haP hbP hab hba => by
    have haF : a ∈ FUNCT_2.Funcs X.carrier Y.carrier := by change _ ∈ FUNCT_2.Funcs X.carrier (Omega Y).toRelStr.carrier; rw [YELLOW_1.th28]; exact haP
    obtain ⟨ga, hga, rfl, hgadom, hgarng⟩ := (FUNCT_2.def2 X.carrier Y.carrier a).mp haF
    have hbF : b ∈ FUNCT_2.Funcs X.carrier Y.carrier := by change _ ∈ FUNCT_2.Funcs X.carrier (Omega Y).toRelStr.carrier; rw [YELLOW_1.th28]; exact hbP
    obtain ⟨gb, hgb, rfl, hgbdom, hgbrng⟩ := (FUNCT_2.def2 X.carrier Y.carrier b).mp hbF
    refine FUNCT_1.th2 hga hgb (hgadom.trans hgbdom.symm) (fun x hx => ?_)
    have hxX : x ∈ X.carrier := hgadom ▸ hx
    have haxY : FUNCT_1.apply a x ∈ Y.carrier :=
      hgarng _ ((FUNCT_1.def3 hga.2).mpr ⟨x, hx, rfl⟩)
    have hbxY : FUNCT_1.apply b x ∈ Y.carrier :=
      hgbrng _ ((FUNCT_1.def3 hgb.2).mpr ⟨x, hgbdom.symm ▸ hxX, rfl⟩)
    exact hYanti _ _ haxY hbxY ((YELLOW_1.powerRelStr_le_iff haP hbP).mp hab x hxX) ((YELLOW_1.powerRelStr_le_iff hbP haP).mp hba x hxX)
  exact ⟨f, hfP, hle_f, hmin, fun c hcP hcle hcmin => hPanti c f hcP hfP (hcmin f hfP hle_f) (hmin c hcP hcle)⟩

/-! ## Section 3: Monotone Convergence Topological Spaces (`Def4`, `Lm7`, `Th27`–`Th43`, Clusters) -/

/-- `WAYBEL25:def 4` (p. 125 Definition 3.9) — `T` is `monotone-convergence` (a d-space):
every non-empty directed subset `D` of `Omega T` has a sup in `Omega T`, and every open
set containing `sup D` meets `D`. -/
def isMonotoneConvergence (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ D, D ⊆ T.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected (Omega T).toRelStr D →
    YELLOW_0.exSupOf D (Omega T).toRelStr ∧
    ∀ V, V ⊆ T.carrier → PRE_TOPC.isOpen T V →
      YELLOW_0.sup D (Omega T).toRelStr ∈ V → XBOOLE_0.meets D V

/-- `WAYBEL25:27` — `isMonotoneConvergence` depends only on the `TopStruct`. -/
theorem th27 {S T : PRE_TOPC.TopStruct.{u}} (h : S = T)
    (hmc : isMonotoneConvergence S) : isMonotoneConvergence T := h ▸ hmc

/-- `WAYBEL25:Lm7` — in a trivial (singleton) non-empty 1-sorted structure `{d}`,
every non-empty subset `D` equals `{d}`. -/
theorem lm7 {T : STRUCT_0.OneSorted.{u}} {D d : TarskiSet.{u}}
    (hDsub : D ⊆ T.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hT : T.carrier = TARSKI.singleton d) : D = TARSKI.singleton d := by
  apply TARSKI.th1; intro x
  constructor
  · intro hx; exact hT ▸ hDsub x hx
  · intro hx
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 hDne
    have hyd : y = d := (TARSKI.def1 d y).mp (hT ▸ hDsub y hy)
    have hxd : x = d := (TARSKI.def1 d x).mp hx
    rw [hxd, ← hyd]; exact hy

/-- Cluster registration: every trivial `T_0-TopSpace` is `monotone-convergence`. -/
theorem reg_trivial_monotoneConvergence {T : PRE_TOPC.TopStruct.{u}}
    (_hT0 : T_0TOPSP.isT0TopSpace T) {d : TarskiSet.{u}}
    (htriv : T.carrier = TARSKI.singleton d) : isMonotoneConvergence T := by
  have hd : d ∈ T.carrier := htriv ▸ (TARSKI.def1 d d).mpr rfl
  intro D hDsub hDne _
  have hDeq : D = TARSKI.singleton d := lm7 hDsub hDne htriv
  have hex : YELLOW_0.exSupOf D (Omega T).toRelStr := by
    refine ⟨d, hd, fun b hb _ => ?_, fun b hb _ => ?_, fun c hc _ _ => (TARSKI.def1 d c).mp (htriv ▸ hc)⟩
    · rw [(TARSKI.def1 d b).mp (htriv ▸ hb)]; exact reg_Omega_reflexive T d hd
    · rw [(TARSKI.def1 d b).mp (htriv ▸ hb)]; exact reg_Omega_reflexive T d hd
  have hsup : YELLOW_0.sup D (Omega T).toRelStr = d :=
    (TARSKI.def1 d _).mp (htriv ▸ (YELLOW_0.def9 hex).1)
  refine ⟨hex, fun V _ _ hsupV => ?_⟩
  rw [hsup] at hsupV
  exact (XBOOLE_0.th3 D V).mpr ⟨d, hDeq.symm ▸ (TARSKI.def1 d d).mpr rfl, hsupV⟩

/-- `WAYBEL25:28` — `monotone-convergence` is preserved by homeomorphism of `T_0` spaces. -/
theorem th28 {S T : PRE_TOPC.TopStruct.{u}}
    (hS0 : T_0TOPSP.isT0TopSpace S) (hT0 : T_0TOPSP.isT0TopSpace T)
    (hSmc : isMonotoneConvergence S) (hhom : T_0TOPSP.areHomeomorphic S T) :
    isMonotoneConvergence T := by
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := hS0.1
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hT0.1
  obtain ⟨h, hh⟩ := hhom
  have hiso : WAYBEL_0.isIsomorphic (Omega S).toRelStr (Omega T).toRelStr h := th18 hh
  have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv h) T.carrier S.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.inv_isFunction hh.1.1.1 hh.2.2.2.1)
      ((RELAT_1.th20 (R := h)).1.symm.trans hh.2.2.1)
      (by change RELAT_1.rng (RELAT_1.converse h) ⊆ _; rw [(RELAT_1.th20 (R := h)).2.symm, hh.2.1])
  have hSP : ORDERS_2.isPoset (Omega S).toRelStr :=
    ⟨reg_Omega_reflexive S, reg_Omega_transitive S, reg_Omega_antisymmetric hS0.2.2⟩
  have hTP : ORDERS_2.isPoset (Omega T).toRelStr :=
    ⟨reg_Omega_reflexive T, reg_Omega_transitive T, reg_Omega_antisymmetric hT0.2.2⟩
  intro D hDsub hDne hDdir
  let E := RELAT_1.image (FUNCT_1.inv h) D
  have hEsub : E ⊆ S.carrier := fun y hy => by
    obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 _ D y).mp hy
    exact (ZFMISC_1.th87.mp (hinv_fn.1.2 _ hxy)).2
  have hEne : E ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hDne
    have hdom_inv : RELAT_1.dom (FUNCT_1.inv h) = T.carrier := FUNCT_2.functionOf_dom_eq hinv_fn hSne
    exact mem_ne ((RELAT_1.def13 _ D _).mpr ⟨x, (FUNCT_1.th1 hinv_fn.1.1.2).mpr ⟨hdom_inv.symm ▸ hDsub x hx, rfl⟩, hx⟩)
  have hinv_mon : ORDERS_3.isMonotone (Omega T).toRelStr (Omega S).toRelStr (FUNCT_1.inv h) :=
    th21 hSne hinv_fn hh.2.2.2.2.2
  have hEdir : WAYBEL_0.isDirected (Omega S).toRelStr E := by
    intro a b _ _ ha hb
    obtain ⟨x, hxa, hxD⟩ := (RELAT_1.def13 _ D a).mp ha
    obtain ⟨y, hyb, hyD⟩ := (RELAT_1.def13 _ D b).mp hb
    have haeq : a = FUNCT_1.apply (FUNCT_1.inv h) x := ((FUNCT_1.th1 hinv_fn.1.1.2).mp hxa).2
    have hbeq : b = FUNCT_1.apply (FUNCT_1.inv h) y := ((FUNCT_1.th1 hinv_fn.1.1.2).mp hyb).2
    obtain ⟨z, hzT, hzD, hxz, hyz⟩ := hDdir x y (hDsub x hxD) (hDsub y hyD) hxD hyD
    have hdom_inv : RELAT_1.dom (FUNCT_1.inv h) = T.carrier := FUNCT_2.functionOf_dom_eq hinv_fn hSne
    refine ⟨FUNCT_1.apply (FUNCT_1.inv h) z, FUNCT_2.th5 hinv_fn hSne hzT,
      (RELAT_1.def13 _ D _).mpr ⟨z, (FUNCT_1.th1 hinv_fn.1.1.2).mpr ⟨hdom_inv.symm ▸ hzT, rfl⟩, hzD⟩,
      haeq ▸ hinv_mon x z (hDsub x hxD) hzT hxz, hbeq ▸ hinv_mon y z (hDsub y hyD) hzT hyz⟩
  have ⟨hexE, hEopen⟩ := hSmc E hEsub hEne hEdir
  have hhE_eq : RELAT_1.image h E = D := by
    apply TARSKI.th1; intro z
    rw [RELAT_1.def13]
    constructor
    · rintro ⟨w, hwz, hwE⟩
      obtain ⟨x, hxw, hxD⟩ := (RELAT_1.def13 _ D w).mp hwE
      have hweq : w = FUNCT_1.apply (FUNCT_1.inv h) x := ((FUNCT_1.th1 hinv_fn.1.1.2).mp hxw).2
      have hzeq : z = FUNCT_1.apply h w := ((FUNCT_1.th1 hh.1.1.1.2).mp hwz).2
      rw [hzeq, hweq, (FUNCT_1.th35 hh.1.1.1 hh.2.2.2.1 (hh.2.2.1.symm ▸ hDsub x hxD)).1]
      exact hxD
    · intro hzD
      have hdom_inv : RELAT_1.dom (FUNCT_1.inv h) = T.carrier := FUNCT_2.functionOf_dom_eq hinv_fn hSne
      have hwS : FUNCT_1.apply (FUNCT_1.inv h) z ∈ S.carrier := FUNCT_2.th5 hinv_fn hSne (hDsub z hzD)
      refine ⟨FUNCT_1.apply (FUNCT_1.inv h) z,
        (FUNCT_1.th1 hh.1.1.1.2).mpr ⟨hh.2.1.symm ▸ hwS, ((FUNCT_1.th35 hh.1.1.1 hh.2.2.2.1 (hh.2.2.1.symm ▸ hDsub z hzD)).1).symm⟩,
        (RELAT_1.def13 _ D _).mpr ⟨z, (FUNCT_1.th1 hinv_fn.1.1.2).mpr ⟨hdom_inv.symm ▸ hDsub z hzD, rfl⟩, hzD⟩⟩
  have hpres := (WAYBEL13.th20 (L1 := (Omega S).toRelStr) (L2 := (Omega T).toRelStr) hSne hTne hSP.2.2 hTP.2.2 hh.1 hiso).2 E hEsub hexE
  have hexD : YELLOW_0.exSupOf D (Omega T).toRelStr := hhE_eq ▸ hpres.1
  have hsupD_eq : YELLOW_0.sup D (Omega T).toRelStr = FUNCT_1.apply h (YELLOW_0.sup E (Omega S).toRelStr) := by
    rw [← hhE_eq]; exact hpres.2
  refine ⟨hexD, fun V hVT hVo hsupV => ?_⟩
  have hinvV_o : PRE_TOPC.isOpen S (RELAT_1.invimage h V) :=
    (TOPS_2.th43 hh.1 (fun h0 => False.elim (hTne h0))).mp hh.2.2.2.2.1 V hVT hVo
  have hinvV_sub : RELAT_1.invimage h V ⊆ S.carrier := fun y hy => by
    obtain ⟨u, hyu, _⟩ := (RELAT_1.def14 h V y).mp hy
    exact (ZFMISC_1.th87.mp (hh.1.1.2 _ hyu)).1
  have hsupE_mem : YELLOW_0.sup E (Omega S).toRelStr ∈ RELAT_1.invimage h V :=
    (RELAT_1.def14 h V _).mpr ⟨FUNCT_1.apply h (YELLOW_0.sup E (Omega S).toRelStr),
      (FUNCT_1.th1 hh.1.1.1.2).mpr ⟨hh.2.1.symm ▸ (YELLOW_0.def9 hexE).1, rfl⟩, hsupD_eq ▸ hsupV⟩
  have hmeet := hEopen _ hinvV_sub hinvV_o hsupE_mem
  obtain ⟨e, he⟩ := XBOOLE_0.th7 hmeet
  have ⟨heE, heinv⟩ := (XBOOLE_0.def4 E _ e).mp he
  obtain ⟨u, heu, huV⟩ := (RELAT_1.def14 h V e).mp heinv
  have huD : u ∈ D := hhE_eq ▸ (RELAT_1.def13 h E u).mpr ⟨e, heu, heE⟩
  exact (XBOOLE_0.th3 D V).mpr ⟨u, huD, huV⟩

/-- `WAYBEL25:29` & cluster registrations — every Scott complete `TopLattice` is `monotone-convergence`. -/
theorem th29 {S : WAYBEL_9.TopRelStr.{u}}
    (hSP : ORDERS_2.isPoset S.toRelStr) (hSC : LATTICE3.isCompletePoset S.toRelStr)
    (hSSc : WAYBEL11.isScott S) : isMonotoneConvergence S.toTopStruct := by
  have hOm := th15 hSP hSC hSSc
  intro D hDsub hDne hDdir
  have hDdirS : WAYBEL_0.isDirected S.toRelStr D := by rw [← hOm]; exact hDdir
  have hex : YELLOW_0.exSupOf D (Omega S.toTopStruct).toRelStr := by
    rw [hOm]; exact (YELLOW_0.th17 hSC hSP.2.2 D).1
  refine ⟨hex, fun V hVS hVo hsupV => ?_⟩
  have hsupS : YELLOW_0.sup D S.toRelStr ∈ V := by rw [← hOm]; exact hsupV
  exact ((hSSc V hVS).mp hVo).1 D hDsub hDne hDdirS hsupS

theorem reg_Scott_TopAugmentation_monotoneConvergence {L : ORDERS_2.RelStr.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hLP : ORDERS_2.isPoset L) (hLC : LATTICE3.isCompletePoset L)
    (hAug : YELLOW_9.isTopAugmentation L S) (hSSc : WAYBEL11.isScott S) :
    isMonotoneConvergence S.toTopStruct :=
  th29 (hAug.symm ▸ hLP) (hAug.symm ▸ hLC) hSSc

/-- `WAYBEL25:30` & cluster registration — for a `monotone-convergence` `T_0-TopSpace` `X`,
`Omega X` is `up-complete`. -/
theorem th30 {X : PRE_TOPC.TopStruct.{u}}
    (hX0 : T_0TOPSP.isT0TopSpace X) (hXmc : isMonotoneConvergence X) :
    WAYBEL_0.isUpComplete (Omega X).toRelStr :=
  (WAYBEL_0.th75 (reg_Omega_reflexive X) (reg_Omega_antisymmetric hX0.2.2)).mpr
    fun D hDsub hDne hDdir => (hXmc D hDsub hDne hDdir).1

/-- `WAYBEL25:31` — in a `monotone-convergence` space `X`, every eventually-directed prenet `N`
of `Omega X` has a sup. -/
theorem th31 {X : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hXmc : isMonotoneConvergence X)
    {N : WAYBEL_0.NetStr (Omega X).toOneSorted} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hNdir : WAYBEL_0.isEventuallyDirected (L := (Omega X).toRelStr) N)
    (hNp : WAYBEL_0.isPrenet N) :
    YELLOW_0.exSupOf (RELAT_1.rng N.mapping) (Omega X).toRelStr := by
  have hdom : RELAT_1.dom N.mapping = N.carrier := FUNCT_2.functionOf_dom_eq N.mapping_fn hXne
  have hrng_sub : RELAT_1.rng N.mapping ⊆ X.carrier := fun y hy => by
    obtain ⟨j, hjy⟩ := (RELAT_1.rng_iff N.mapping y).mp hy
    exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hjy)).2
  have hrng_ne : RELAT_1.rng N.mapping ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨j, hj⟩ := XBOOLE_0.th7 hNne
    exact mem_ne ((FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, hdom.symm ▸ hj, rfl⟩)
  have hrng_dir : WAYBEL_0.isDirected (Omega X).toRelStr (RELAT_1.rng N.mapping) := by
    intro a b _ _ ha hb
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp ha
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hb
    have hiN : i ∈ N.carrier := hdom ▸ hi
    have hjN : j ∈ N.carrier := hdom ▸ hj
    obtain ⟨k1, hk1, hkb1⟩ := hNdir i hiN
    obtain ⟨k2, hk2, hkb2⟩ := hNdir j hjN
    obtain ⟨k, hk, _, hk1k, hk2k⟩ := hNp.1 k1 k2 hk1 hk2 hk1 hk2
    have h1 := hkb1 k hk hk1k
    have h2 := hkb2 k hk hk2k
    obtain ⟨_, _, _, heq1, hle1⟩ := (AXIOMS.sep_iff _ _ _).mp h1
    obtain ⟨_, _, _, heq2, hle2⟩ := (AXIOMS.sep_iff _ _ _).mp h2
    refine ⟨WAYBEL_0.netApply N k, WAYBEL_0.netApply_mem hXne N hk,
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨k, hdom.symm ▸ hk, rfl⟩,
      heq1 ▸ hle1, heq2 ▸ hle2⟩
  exact (hXmc _ hrng_sub hrng_ne hrng_dir).1

/-- `WAYBEL25:32` — in a `monotone-convergence` space `X`, for every eventually-directed net `N`
of `Omega X`, `sup N ∈ Lim N`. -/
theorem th32 {X : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hXTop : PRE_TOPC.isTopSpace X) (hXmc : isMonotoneConvergence X)
    {N : WAYBEL_0.NetStr (Omega X).toOneSorted} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hNdir : WAYBEL_0.isEventuallyDirected (L := (Omega X).toRelStr) N)
    (hNp : WAYBEL_0.isPrenet N) :
    YELLOW_0.sup (RELAT_1.rng N.mapping) (Omega X).toRelStr ∈ YELLOW_6.Lim (T := X) N := by
  have hdom : RELAT_1.dom N.mapping = N.carrier := FUNCT_2.functionOf_dom_eq N.mapping_fn hXne
  have hrng_sub : RELAT_1.rng N.mapping ⊆ X.carrier := fun y hy => by
    obtain ⟨j, hjy⟩ := (RELAT_1.rng_iff N.mapping y).mp hy
    exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hjy)).2
  have hrng_ne : RELAT_1.rng N.mapping ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨j, hj⟩ := XBOOLE_0.th7 hNne
    exact mem_ne ((FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, hdom.symm ▸ hj, rfl⟩)
  have hrng_dir : WAYBEL_0.isDirected (Omega X).toRelStr (RELAT_1.rng N.mapping) := by
    intro a b _ _ ha hb
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp ha
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hb
    obtain ⟨k1, hk1, hkb1⟩ := hNdir i (hdom ▸ hi)
    obtain ⟨k2, hk2, hkb2⟩ := hNdir j (hdom ▸ hj)
    obtain ⟨k, hk, _, hk1k, hk2k⟩ := hNp.1 k1 k2 hk1 hk2 hk1 hk2
    obtain ⟨_, _, _, heq1, hle1⟩ := (AXIOMS.sep_iff _ _ _).mp (hkb1 k hk hk1k)
    obtain ⟨_, _, _, heq2, hle2⟩ := (AXIOMS.sep_iff _ _ _).mp (hkb2 k hk hk2k)
    exact ⟨WAYBEL_0.netApply N k, WAYBEL_0.netApply_mem hXne N hk,
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨k, hdom.symm ▸ hk, rfl⟩,
      heq1 ▸ hle1, heq2 ▸ hle2⟩
  have ⟨hex, hopen⟩ := hXmc _ hrng_sub hrng_ne hrng_dir
  have hsupX : YELLOW_0.sup (RELAT_1.rng N.mapping) (Omega X).toRelStr ∈ X.carrier := (YELLOW_0.def9 hex).1
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hsupX, fun V hVnb => ?_⟩
  obtain ⟨hVsub, hsupInt⟩ := hVnb
  have hIntSub : TOPS_1.Int X V ⊆ X.carrier := TOPS_1.Int_isSubset X V
  have hIntOpen : PRE_TOPC.isOpen X (TOPS_1.Int X V) := TOPS_1.Int_isOpen hXTop V
  have hmeet := hopen _ hIntSub hIntOpen hsupInt
  obtain ⟨y, hy⟩ := XBOOLE_0.th7 hmeet
  have ⟨hyrng, hyInt⟩ := (XBOOLE_0.def4 _ _ y).mp hy
  obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hyrng
  have hiN : i ∈ N.carrier := hdom ▸ hi
  obtain ⟨k, hk, hkb⟩ := hNdir i hiN
  refine ⟨k, hk, fun j hj hkj => ?_⟩
  obtain ⟨_, _, _, heq, hle⟩ := (AXIOMS.sep_iff _ _ _).mp (hkb j hj hkj)
  have hNjInt : WAYBEL_0.netApply N j ∈ TOPS_1.Int X V :=
    th23 hIntSub hIntOpen _ _ (WAYBEL_0.netApply_mem hXne N hiN) (WAYBEL_0.netApply_mem hXne N hj) hyInt (heq ▸ hle)
  exact TOPS_1.th16 hVsub _ hNjInt

/-- `WAYBEL25:33` & cluster registration — in a `monotone-convergence` space `X`,
every eventually-directed net of `Omega X` is convergent. -/
theorem th33 {X : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hXTop : PRE_TOPC.isTopSpace X) (hXmc : isMonotoneConvergence X)
    {N : WAYBEL_0.NetStr (Omega X).toOneSorted} (hNne : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hNdir : WAYBEL_0.isEventuallyDirected (L := (Omega X).toRelStr) N)
    (hNp : WAYBEL_0.isPrenet N) :
    YELLOW_6.isConvergent (T := X) N :=
  mem_ne (th32 hXne hXTop hXmc hNne hNdir hNp)

/-- `WAYBEL25:34` — converse: if every eventually-directed net `N` of `Omega X` has a sup
and `sup N ∈ Lim N`, then `X` is `monotone-convergence`. -/
theorem th34 {X : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hXTop : PRE_TOPC.isTopSpace X)
    (h : ∀ N : WAYBEL_0.NetStr (Omega X).toOneSorted,
      N.carrier ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isNet N →
      WAYBEL_0.isEventuallyDirected (L := (Omega X).toRelStr) N →
      YELLOW_0.exSupOf (RELAT_1.rng N.mapping) (Omega X).toRelStr ∧
      YELLOW_0.sup (RELAT_1.rng N.mapping) (Omega X).toRelStr ∈ YELLOW_6.Lim (T := X) N) :
    isMonotoneConvergence X := by
  intro D hDsub hDne hDdir
  let N : WAYBEL_0.NetStr (Omega X).toOneSorted :=
    { carrier := D
      InternalRel := WELLORD1.restrict2 (Omega X).InternalRel D
      internalRel_rel := fun p hp => ((XBOOLE_0.def4 _ _ p).mp hp).2
      mapping := RELAT_1.id D
      mapping_fn := FUNCT_2.functionOf_of (FUNCT_1.id_isFunction D) (RELAT_1.th45 (X := D)).1
        (by rw [(RELAT_1.th45 (X := D)).2]; exact hDsub) }
  have hNnet : WAYBEL_0.isNet N := by
    refine ⟨fun x y z hx hy hz hxy hyz =>
      (XBOOLE_0.def4 _ _ _).mpr ⟨reg_Omega_transitive X x y z (hDsub x hx) (hDsub y hy) (hDsub z hz)
        ((XBOOLE_0.def4 _ _ _).mp hxy).1 ((XBOOLE_0.def4 _ _ _).mp hyz).1, ZFMISC_1.th87.mpr ⟨hx, hz⟩⟩,
      ⟨fun x y hx hy _ _ => by
        obtain ⟨z, _, hzD, hxz, hyz⟩ := hDdir x y (hDsub x hx) (hDsub y hy) hx hy
        exact ⟨z, hzD, hzD, (XBOOLE_0.def4 _ _ _).mpr ⟨hxz, ZFMISC_1.th87.mpr ⟨hx, hzD⟩⟩,
          (XBOOLE_0.def4 _ _ _).mpr ⟨hyz, ZFMISC_1.th87.mpr ⟨hy, hzD⟩⟩⟩, hDne⟩⟩
  have hNed : WAYBEL_0.isEventuallyDirected (L := (Omega X).toRelStr) N := by
    intro i hi
    refine ⟨i, hi, fun j hj hij => ?_⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨WAYBEL_0.netApply_mem hXne N hj, j, hj, rfl, ?_⟩
    change ORDERS_2.le (Omega X).toRelStr (FUNCT_1.apply (RELAT_1.id D) i) (FUNCT_1.apply (RELAT_1.id D) j)
    rw [FUNCT_1.th18 hi, FUNCT_1.th18 hj]
    exact ((XBOOLE_0.def4 _ _ _).mp hij).1
  have hrng : RELAT_1.rng N.mapping = D := (RELAT_1.th45 (X := D)).2
  have ⟨hex, hlim⟩ := h N hDne hNnet hNed
  rw [hrng] at hex hlim
  refine ⟨hex, fun V hVX hVo hsupV => ?_⟩
  have hsupX : YELLOW_0.sup D (Omega X).toRelStr ∈ X.carrier := (YELLOW_0.def9 hex).1
  have hVnb : CONNSP_2.isNeighborhoodOfPoint X (YELLOW_0.sup D (Omega X).toRelStr) V :=
    ⟨hVX, by rw [(TOPS_1.th23 hXTop hVX).1 hVo]; exact hsupV⟩
  have hev := ((AXIOMS.sep_iff _ _ _).mp hlim).2 V hVnb
  obtain ⟨k, hk, hkb⟩ := hev
  have hkV : k ∈ V := by
    have h1 := hkb k hk ((XBOOLE_0.def4 _ _ _).mpr ⟨reg_Omega_reflexive X k (hDsub k hk), ZFMISC_1.th87.mpr ⟨hk, hk⟩⟩)
    change FUNCT_1.apply (RELAT_1.id D) k ∈ V at h1
    rwa [FUNCT_1.th18 hk] at h1
  exact (XBOOLE_0.th3 D V).mpr ⟨k, hk, hkV⟩


/-- `WAYBEL25:35` & cluster registration — every continuous `f : Omega X → Omega Y` from a
`monotone-convergence` space `X` to a `T_0` space `Y` is `directed-sups-preserving`. -/
theorem th35 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXmc : isMonotoneConvergence X) (hY0 : T_0TOPSP.isT0TopSpace Y)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f X.carrier Y.carrier)
    (hfc : PRE_TOPC.isContinuous X Y f) :
    WAYBEL_0.isDirectedSupsPreserving (Omega X).toRelStr (Omega Y).toRelStr f := by
  have hYne : Y.carrier ≠ (∅ : TarskiSet.{u}) := hY0.1
  have hmon : ORDERS_3.isMonotone (Omega X).toRelStr (Omega Y).toRelStr f := th21 hYne hf hfc
  have hYanti : ORDERS_2.isAntisymmetric (Omega Y).toRelStr := reg_Omega_antisymmetric hY0.2.2
  have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hf hYne
  intro D hDsub hDne hDdir hexD
  have hsupD := YELLOW_0.def9 hexD
  have hfsupY : FUNCT_1.apply f (YELLOW_0.sup D (Omega X).toRelStr) ∈ Y.carrier := FUNCT_2.th5 hf hYne hsupD.1
  have hub : LATTICE3.isSetLEThan (Omega Y).toRelStr (RELAT_1.image f D)
      (FUNCT_1.apply f (YELLOW_0.sup D (Omega X).toRelStr)) := by
    intro y _ hy
    obtain ⟨x, hxy, hxD⟩ := (RELAT_1.def13 f D y).mp hy
    have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
    rw [hyeq]; exact hmon x _ (hDsub x hxD) hsupD.1 (hsupD.2.1 x (hDsub x hxD) hxD)
  have hmin : ∀ b, b ∈ Y.carrier → LATTICE3.isSetLEThan (Omega Y).toRelStr (RELAT_1.image f D) b →
      ORDERS_2.le (Omega Y).toRelStr (FUNCT_1.apply f (YELLOW_0.sup D (Omega X).toRelStr)) b := by
    intro b hbY hble
    refine ((def2 Y).2 _ b hfsupY hbY).mpr ((cl_mem_iff hfsupY).mpr fun G hGY hGo hfsupG => ?_)
    have hinv_o : PRE_TOPC.isOpen X (RELAT_1.invimage f G) :=
      (TOPS_2.th43 hf (fun h => False.elim (hYne h))).mp hfc G hGY hGo
    have hinv_sub : RELAT_1.invimage f G ⊆ X.carrier := fun z hz => by
      obtain ⟨u, hzu, _⟩ := (RELAT_1.def14 f G z).mp hz
      exact (ZFMISC_1.th87.mp (hf.1.2 _ hzu)).1
    have hsup_inv : YELLOW_0.sup D (Omega X).toRelStr ∈ RELAT_1.invimage f G :=
      (RELAT_1.def14 f G _).mpr ⟨FUNCT_1.apply f (YELLOW_0.sup D (Omega X).toRelStr),
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hsupD.1, rfl⟩, hfsupG⟩
    have hmeet := (hXmc D hDsub hDne hDdir).2 _ hinv_sub hinv_o hsup_inv
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hmeet
    have ⟨hdD, hdinv⟩ := (XBOOLE_0.def4 D _ d).mp hd
    obtain ⟨u, hdu, huG⟩ := (RELAT_1.def14 f G d).mp hdinv
    have hufd : u = FUNCT_1.apply f d := ((FUNCT_1.th1 hf.1.1.2).mp hdu).2
    have hfd_im : FUNCT_1.apply f d ∈ RELAT_1.image f D :=
      (RELAT_1.def13 f D _).mpr ⟨d, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfdom.symm ▸ hDsub d hdD, rfl⟩, hdD⟩
    have hfdb : ORDERS_2.le (Omega Y).toRelStr (FUNCT_1.apply f d) b :=
      hble _ (FUNCT_2.th5 hf hYne (hDsub d hdD)) hfd_im
    have hbG : b ∈ G := th23 hGY hGo _ b (FUNCT_2.th5 hf hYne (hDsub d hdD)) hbY (hufd ▸ huG) hfdb
    exact ⟨b, (TARSKI.def1 b b).mpr rfl, hbG⟩
  have hex_im : YELLOW_0.exSupOf (RELAT_1.image f D) (Omega Y).toRelStr :=
    ⟨FUNCT_1.apply f (YELLOW_0.sup D (Omega X).toRelStr), hfsupY, hub, hmin,
      fun c hcY hcub hcmin => hYanti c _ hcY hfsupY (hcmin _ hfsupY hub) (hmin c hcY hcub)⟩
  refine ⟨hex_im, (YELLOW_0.def9 hex_im).2.2.2 _ hfsupY hub hmin |>.symm⟩

/-- `WAYBEL25:36` — a retract of a `monotone-convergence` `T_0` space is `monotone-convergence`. -/
theorem th36 {T R : PRE_TOPC.TopStruct.{u}}
    (hT0 : T_0TOPSP.isT0TopSpace T) (hR0 : T_0TOPSP.isT0TopSpace R)
    (hTmc : isMonotoneConvergence T) (hret : WAYBEL18.isRetractOf R T) :
    isMonotoneConvergence R := by
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hT0.1
  have hRne : R.carrier ≠ (∅ : TarskiSet.{u}) := hR0.1
  obtain ⟨c, r, hc, hcc, hr, hrc, hcr⟩ := (def1_redef hRne hTne).mp hret
  have hcdom : RELAT_1.dom c = R.carrier := FUNCT_2.functionOf_dom_eq hc hTne
  have hrdom : RELAT_1.dom r = T.carrier := FUNCT_2.functionOf_dom_eq hr hRne
  have hrc_pt : ∀ x, x ∈ R.carrier → FUNCT_1.apply r (FUNCT_1.apply c x) = x := fun x hx => by
    rw [← FUNCT_1.th13 hc.1.1.2 hr.1.1.2 (hcdom.symm ▸ hx), hcr, FUNCT_1.th18 hx]
  have hc_mon : ORDERS_3.isMonotone (Omega R).toRelStr (Omega T).toRelStr c := th21 hTne hc hcc
  have hr_dsp : WAYBEL_0.isDirectedSupsPreserving (Omega T).toRelStr (Omega R).toRelStr r :=
    th35 hTmc hR0 hr hrc
  intro D hDsub hDne hDdir
  let cD := RELAT_1.image c D
  have hcDsub : cD ⊆ T.carrier := fun y hy => by
    obtain ⟨x, hxy, _⟩ := (RELAT_1.def13 c D y).mp hy
    exact (ZFMISC_1.th87.mp (hc.1.2 _ hxy)).2
  have hcDne : cD ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hDne
    exact mem_ne ((RELAT_1.def13 c D _).mpr ⟨x, (FUNCT_1.th1 hc.1.1.2).mpr ⟨hcdom.symm ▸ hDsub x hx, rfl⟩, hx⟩)
  have hcDdir : WAYBEL_0.isDirected (Omega T).toRelStr cD := by
    intro a b _ _ ha hb
    obtain ⟨x, hxa, hxD⟩ := (RELAT_1.def13 c D a).mp ha
    obtain ⟨y, hyb, hyD⟩ := (RELAT_1.def13 c D b).mp hb
    have haeq : a = FUNCT_1.apply c x := ((FUNCT_1.th1 hc.1.1.2).mp hxa).2
    have hbeq : b = FUNCT_1.apply c y := ((FUNCT_1.th1 hc.1.1.2).mp hyb).2
    obtain ⟨z, hzR, hzD, hxz, hyz⟩ := hDdir x y (hDsub x hxD) (hDsub y hyD) hxD hyD
    exact ⟨FUNCT_1.apply c z, FUNCT_2.th5 hc hTne hzR,
      (RELAT_1.def13 c D _).mpr ⟨z, (FUNCT_1.th1 hc.1.1.2).mpr ⟨hcdom.symm ▸ hzR, rfl⟩, hzD⟩,
      haeq ▸ hc_mon x z (hDsub x hxD) hzR hxz, hbeq ▸ hc_mon y z (hDsub y hyD) hzR hyz⟩
  have ⟨hex_cD, hcD_open⟩ := hTmc cD hcDsub hcDne hcDdir
  have hrcD_eq : RELAT_1.image r cD = D := by
    apply TARSKI.th1; intro z
    rw [RELAT_1.def13]
    constructor
    · rintro ⟨w, hwz, hwcD⟩
      obtain ⟨x, hxw, hxD⟩ := (RELAT_1.def13 c D w).mp hwcD
      have hweq : w = FUNCT_1.apply c x := ((FUNCT_1.th1 hc.1.1.2).mp hxw).2
      have hzeq : z = FUNCT_1.apply r w := ((FUNCT_1.th1 hr.1.1.2).mp hwz).2
      rw [hzeq, hweq, hrc_pt x (hDsub x hxD)]; exact hxD
    · intro hzD
      exact ⟨FUNCT_1.apply c z,
        (FUNCT_1.th1 hr.1.1.2).mpr ⟨hrdom.symm ▸ FUNCT_2.th5 hc hTne (hDsub z hzD), (hrc_pt z (hDsub z hzD)).symm⟩,
        (RELAT_1.def13 c D _).mpr ⟨z, (FUNCT_1.th1 hc.1.1.2).mpr ⟨hcdom.symm ▸ hDsub z hzD, rfl⟩, hzD⟩⟩
  have hpres := hr_dsp cD hcDsub hcDne hcDdir hex_cD
  have hexD : YELLOW_0.exSupOf D (Omega R).toRelStr := hrcD_eq ▸ hpres.1
  have hsupD_eq : YELLOW_0.sup D (Omega R).toRelStr = FUNCT_1.apply r (YELLOW_0.sup cD (Omega T).toRelStr) := by
    rw [← hrcD_eq]; exact hpres.2
  refine ⟨hexD, fun V hVR hVo hsupV => ?_⟩
  have hinvV_o : PRE_TOPC.isOpen T (RELAT_1.invimage r V) :=
    (TOPS_2.th43 hr (fun h => False.elim (hRne h))).mp hrc V hVR hVo
  have hinvV_sub : RELAT_1.invimage r V ⊆ T.carrier := fun y hy => by
    obtain ⟨u, hyu, _⟩ := (RELAT_1.def14 r V y).mp hy
    exact (ZFMISC_1.th87.mp (hr.1.2 _ hyu)).1
  have hsup_inv : YELLOW_0.sup cD (Omega T).toRelStr ∈ RELAT_1.invimage r V :=
    (RELAT_1.def14 r V _).mpr ⟨FUNCT_1.apply r (YELLOW_0.sup cD (Omega T).toRelStr),
      (FUNCT_1.th1 hr.1.1.2).mpr ⟨hrdom.symm ▸ (YELLOW_0.def9 hex_cD).1, rfl⟩, hsupD_eq ▸ hsupV⟩
  have hmeet := hcD_open _ hinvV_sub hinvV_o hsup_inv
  obtain ⟨w, hw⟩ := XBOOLE_0.th7 hmeet
  have ⟨hwcD, hwinv⟩ := (XBOOLE_0.def4 cD _ w).mp hw
  obtain ⟨u, hwu, huV⟩ := (RELAT_1.def14 r V w).mp hwinv
  have huD : u ∈ D := hrcD_eq ▸ (RELAT_1.def13 r cD u).mpr ⟨w, hwu, hwcD⟩
  exact (XBOOLE_0.th3 D V).mpr ⟨u, huD, huV⟩

/-- `WAYBEL25:37` (p. 124 Theorem 3.8(ii, part b)) — for an injective `T_0-TopSpace` `T` and any
Scott `TopAugmentation` `S` of `Omega T`, `S.toTopStruct = T`. -/
theorem th37 {T : PRE_TOPC.TopStruct.{u}} {S : WAYBEL_9.TopRelStr.{u}}
    (hT0 : T_0TOPSP.isT0TopSpace T) (hTinj : WAYBEL18.isInjective T)
    (hAug : YELLOW_9.isTopAugmentation (Omega T).toRelStr S) (hSSc : WAYBEL11.isScott S) :
    S.toTopStruct = T := by
  have hTne : T.carrier ≠ (∅ : TarskiSet.{u}) := hT0.1
  have ⟨hOmL, hOmC, _⟩ := th20 hT0 hTinj
  have hOmP := hOmL.2.2
  have hOmUp : WAYBEL_0.isUpComplete (Omega T).toRelStr :=
    (WAYBEL_0.th75 hOmP.1 hOmP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hOmC hOmP.2.2 D).1
  obtain ⟨M, hMne, hret⟩ := WAYBEL18.th19 hT0 hTinj
  let SS := WAYBEL18.Sierpinski_Space.{u}
  let B := YELLOW_1.BoolePoset (WAYBEL18.one1.{u})
  let PmS := WAYBEL18.productTop M (FUNCOP_1.mapsTo M (WAYBEL18.encodeTopStruct SS))
  let PmB := YELLOW_1.product M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B))
  let S2M : WAYBEL_9.TopRelStr.{u} :=
    { carrier := PmB.carrier
      topology := AXIOMS.sep (ZFMISC_1.bool PmB.carrier)
        (fun U => WAYBEL11.isInaccessible PmB U ∧ WAYBEL_0.isUpper PmB U)
      topology_family := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
      InternalRel := PmB.InternalRel
      internalRel_rel := PmB.internalRel_rel }
  have hS2M_sc : WAYBEL11.isScott S2M := fun U hU => by
    change U ∈ AXIOMS.sep (ZFMISC_1.bool PmB.carrier) _ ↔ _
    rw [AXIOMS.sep_iff]; exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ U).mpr hU, p⟩⟩
  have hS2M_car : S2M.carrier = PmS.carrier := th3 (T := S2M) rfl
  have hS2M_top : S2M.topology = PmS.topology := WAYBEL18.th15 hMne (T := S2M) rfl hS2M_sc
  have hS2M_eq : S2M.toTopStruct = PmS := by
    cases h1 : S2M.toTopStruct with | mk a1 at1 af1 =>
    cases h2 : PmS with | mk b1 bt1 bf1 =>
    cases a1; cases b1; rw [h1, h2] at hS2M_car hS2M_top
    simp only at hS2M_car hS2M_top; subst hS2M_car; subst hS2M_top; rfl
  have hmsB : PBOOLE.isManySortedSet M (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) :=
    ⟨FUNCOP_1.mapsTo_isFunction M _, (FUNCOP_1.th13 M _).1⟩
  have hryB : YELLOW_1.isRelStrYielding (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsB.1.2).mp hv; exact ⟨B, FUNCOP_1.th7 (hmsB.2 ▸ hi)⟩
  have hneB : WAYBEL_3.isNonEmptyYielding (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) := by
    intro v hv R hR
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsB.1.2).mp hv
    have hRB : R = B := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsB.2 ▸ hi)))
    rw [hRB]; exact mem_ne ((ZFMISC_1.def1 _ (∅ : TarskiSet.{u})).mpr (fun _ h => False.elim (not_mem_empty _ h)))
  have hrfB : WAYBEL_3.isReflexiveYielding (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) := by
    intro v hv R hR
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hmsB.1.2).mp hv
    have hRB : R = B := ORDERS_3.encodeRelStr_inj (hR.symm.trans (FUNCOP_1.th7 (hmsB.2 ▸ hi)))
    rw [hRB]; exact (BoolePoset_isLATTICE _).2.2.1
  have hrelAtB : ∀ i, i ∈ M → WAYBEL_3.relAt (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i = B := by
    intro i hi
    have hJi := FUNCOP_1.th7 (A := M) (z := ORDERS_3.encodeRelStr B) hi
    have hex : ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i = ORDERS_3.encodeRelStr R := ⟨B, hJi⟩
    have hsp : FUNCT_1.apply (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i = ORDERS_3.encodeRelStr (WAYBEL_3.relAt (FUNCOP_1.mapsTo M (ORDERS_3.encodeRelStr B)) i) := by
      unfold WAYBEL_3.relAt; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ORDERS_3.encodeRelStr_inj (hsp.symm.trans hJi)
  have ⟨hPmB_lat, hPmB_C⟩ := WAYBEL_3.th31 hmsB hryB hneB hrfB
    (fun i hi => by rw [hrelAtB i hi]; exact ⟨BoolePoset_isLATTICE _, YELLOW_1.BoolePoset_complete _⟩)
  have hPmB_ne : PmB.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL_3.reg_product_nonempty hmsB hryB hneB
  have hPmB_up : WAYBEL_0.isUpComplete PmB :=
    (WAYBEL_0.th75 hPmB_lat.2.2.1 hPmB_lat.2.2.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hPmB_C hPmB_lat.2.2.2.2 D).1
  have hPmS_ne : PmS.carrier ≠ (∅ : TarskiSet.{u}) := hS2M_car ▸ hPmB_ne
  have hPmS_T0 : T_0TOPSP.isT0TopSpace PmS := by
    have hS2M_topspace : PRE_TOPC.isTopSpace PmS := WAYBEL18.productTop_isTopSpace _ _
    have hS2M_T0 : PRE_TOPC.isT0 S2M.toTopStruct := reg_complete_Scott_T0 hPmB_lat.2.2 hPmB_up hS2M_sc
    exact ⟨hPmS_ne, hS2M_topspace, hS2M_eq ▸ hS2M_T0⟩
  have hPmS_mc : isMonotoneConvergence PmS := hS2M_eq ▸ th29 hPmB_lat.2.2 hPmB_C hS2M_sc
  have hT_mc : isMonotoneConvergence T := th36 hPmS_T0 hT0 hPmS_mc hret
  obtain ⟨c, r, hc, hcc, hr, hrc, hcr⟩ := (def1_redef hTne hPmS_ne).mp hret
  have hOmPmS : (Omega PmS).toRelStr = PmB := by
    rw [← hS2M_eq]; exact th16 hPmB_lat.2.2 hPmB_C (S := S2M) rfl hS2M_sc
  -- r : PmS → T is continuous, hence directed-sups-preserving PmB → Omega T, hence continuous S2M → S
  have hr_dsp : WAYBEL_0.isDirectedSupsPreserving PmB (Omega T).toRelStr r := by
    rw [← hOmPmS]; exact th35 hPmS_mc hT0 hr hrc
  have hScar : S.carrier = T.carrier := by change S.toRelStr.carrier = _; rw [hAug]; rfl
  have hr_fn_S : FUNCT_2.isFunctionOf r S2M.carrier S.carrier := by
    rw [hS2M_car, hScar]; exact hr
  have hr_cont_S : PRE_TOPC.isContinuous PmS S.toTopStruct r := by
    rw [← hS2M_eq]
    exact WAYBEL17.lm4 (S := S2M) (T := S) hPmB_lat.2.2 hPmB_up hS2M_sc (hAug.symm ▸ hOmP) (hAug.symm ▸ hOmUp) hSSc
      (hScar.symm ▸ hTne) hr_fn_S (hAug.symm ▸ hr_dsp)
  -- c : T → PmS is continuous, hence directed-sups-preserving Omega T → PmB, hence continuous S → S2M
  have hc_dsp : WAYBEL_0.isDirectedSupsPreserving (Omega T).toRelStr PmB c := by
    rw [← hOmPmS]; exact th35 hT_mc hPmS_T0 hc hcc
  have hc_fn_S : FUNCT_2.isFunctionOf c S.carrier S2M.carrier := by
    rw [hS2M_car, hScar]; exact hc
  have hc_cont_S : PRE_TOPC.isContinuous S.toTopStruct PmS c := by
    rw [← hS2M_eq]
    exact WAYBEL17.lm4 (S := S) (T := S2M) (hAug.symm ▸ hOmP) (hAug.symm ▸ hOmUp) hSSc hPmB_lat.2.2 hPmB_up hS2M_sc
      hPmB_ne hc_fn_S (hAug.symm ▸ hc_dsp)
  -- id T = r * c is continuous T → S and S → T, hence S.toTopStruct = T by YELLOW14:33
  have hid_TS : PRE_TOPC.isContinuous T S.toTopStruct (RELAT_1.id T.carrier) := by
    rw [← hcr]
    exact comp_isContinuous hPmS_ne (hScar.symm ▸ hTne) hc (hScar.symm ▸ hr) hcc hr_cont_S
  have hid_ST : PRE_TOPC.isContinuous S.toTopStruct T (RELAT_1.id T.carrier) := by
    rw [← hcr]
    exact comp_isContinuous hPmS_ne hTne (hScar.symm ▸ hc) hr hc_cont_S hrc
  have hid_fn_TS : FUNCT_2.isFunctionOf (RELAT_1.id T.carrier) T.carrier S.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction T.carrier) (RELAT_1.th45 (X := T.carrier)).1
      (by rw [(RELAT_1.th45 (X := T.carrier)).2, hScar])
  have hid_fn_ST : FUNCT_2.isFunctionOf (RELAT_1.id T.carrier) S.carrier T.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction T.carrier) ((RELAT_1.th45 (X := T.carrier)).1.trans hScar.symm)
      (by rw [(RELAT_1.th45 (X := T.carrier)).2])
  exact (YELLOW14.th33 hTne (hScar.symm ▸ hTne) hid_fn_TS hid_fn_ST rfl rfl hid_TS hid_ST).symm

/-- `WAYBEL25:38` — every injective `T_0-TopSpace` is compact, locally-compact, and sober.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the carrier `T.carrier`. -/
theorem th38 {T : PRE_TOPC.TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hT0 : T_0TOPSP.isT0TopSpace T) (hTinj : WAYBEL18.isInjective T) :
    COMPTS_1.isCompact T ∧ WAYBEL_3.isLocallyCompact T ∧ YELLOW_8.isSober T := by
  have ⟨hOmL, hOmC, hOmCont⟩ := th20 hT0 hTinj
  let S : WAYBEL_9.TopRelStr.{u} :=
    { carrier := T.carrier
      topology := AXIOMS.sep (ZFMISC_1.bool T.carrier)
        (fun U => WAYBEL11.isInaccessible (Omega T).toRelStr U ∧ WAYBEL_0.isUpper (Omega T).toRelStr U)
      topology_family := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
      InternalRel := (Omega T).InternalRel
      internalRel_rel := (Omega T).internalRel_rel }
  have hSSc : WAYBEL11.isScott S := fun U hU => by
    change U ∈ AXIOMS.sep (ZFMISC_1.bool T.carrier) _ ↔ _
    rw [AXIOMS.sep_iff]; exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ U).mpr hU, p⟩⟩
  have hSeq : S.toTopStruct = T := th37 hT0 hTinj rfl hSSc
  have hS32 := WAYBEL14.th32 (L := S) hEx hT0.1 (hSeq.symm ▸ hT0.2.1) hOmL hOmC hSSc hOmCont
  rw [hSeq] at hS32
  exact ⟨hS32.1, hS32.2.1, hS32.2.2.1⟩

/-- `WAYBEL25:39` & cluster registration — every injective `T_0-TopSpace` is `monotone-convergence`. -/
theorem th39 {T : PRE_TOPC.TopStruct.{u}}
    (hT0 : T_0TOPSP.isT0TopSpace T) (hTinj : WAYBEL18.isInjective T) :
    isMonotoneConvergence T := by
  have ⟨hOmL, hOmC, _⟩ := th20 hT0 hTinj
  let S : WAYBEL_9.TopRelStr.{u} :=
    { carrier := T.carrier
      topology := AXIOMS.sep (ZFMISC_1.bool T.carrier)
        (fun U => WAYBEL11.isInaccessible (Omega T).toRelStr U ∧ WAYBEL_0.isUpper (Omega T).toRelStr U)
      topology_family := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
      InternalRel := (Omega T).InternalRel
      internalRel_rel := (Omega T).internalRel_rel }
  have hSSc : WAYBEL11.isScott S := fun U hU => by
    change U ∈ AXIOMS.sep (ZFMISC_1.bool T.carrier) _ ↔ _
    rw [AXIOMS.sep_iff]; exact ⟨fun p => p.2, fun p => ⟨(ZFMISC_1.def1 _ U).mpr hU, p⟩⟩
  have hSeq : S.toTopStruct = T := th37 hT0 hTinj rfl hSSc
  exact th27 hSeq (th29 hOmL.2.2 hOmC hSSc)

/-- `WAYBEL25:40` — for `f = sup(rng N.mapping, (Omega Y) |^ X.carrier)` and `g ∈ rng N.mapping`,
`g ≤ f` in `(Omega Y) |^ X.carrier`. -/
theorem th40 {X Y : PRE_TOPC.TopStruct.{u}}
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    {f g : TarskiSet.{u}}
    (hf : f = YELLOW_0.sup (RELAT_1.rng N.mapping) (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr))
    (hex : YELLOW_0.exSupOf (RELAT_1.rng N.mapping) (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr))
    (hgP : g ∈ (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr).carrier)
    (hgrng : g ∈ RELAT_1.rng N.mapping) :
    ORDERS_2.le (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr) g f := by
  rw [hf]; exact (YELLOW_0.def9 hex).2.1 g hgP hgrng

open Classical in
/-- `WAYBEL25:41` — for a net `N` of `ContMaps(X, Omega Y)` whose fibers `commute(N, a, Omega Y)`
are eventually-directed, if `f = sup(rng N.mapping, (Omega Y) |^ X.carrier)`, then
`f.x = sup commute(N, x, Omega Y)`. -/
theorem th41 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hY0 : T_0TOPSP.isT0TopSpace Y)
    (hYmc : isMonotoneConvergence Y)
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}))
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u})) (hNp : WAYBEL_0.isPrenet N)
    (hed : ∀ a (ha : a ∈ X.carrier),
      WAYBEL_0.isEventuallyDirected (L := (Omega Y).toRelStr)
        (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne a ha))
    {x f : TarskiSet.{u}} (hx : x ∈ X.carrier)
    (hf : f = YELLOW_0.sup (RELAT_1.rng N.mapping) (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr)) :
    FUNCT_1.apply f x =
      YELLOW_0.sup (RELAT_1.rng (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx).mapping)
        (Omega Y).toRelStr := by
  have hYne : Y.carrier ≠ (∅ : TarskiSet.{u}) := hY0.1
  have hYanti : ORDERS_2.isAntisymmetric (Omega Y).toRelStr := reg_Omega_antisymmetric hY0.2.2
  have hsupx : ∀ a (ha : a ∈ X.carrier),
      YELLOW_0.exSupOf (RELAT_1.rng (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne a ha).mapping)
        (Omega Y).toRelStr := fun a ha => th31 hYne hYmc hNne (hed a ha) hNp
  have hexN := th26 hXne hY0 hCne hNne hsupx
  have hNdom : RELAT_1.dom N.mapping = N.carrier := FUNCT_2.functionOf_dom_eq N.mapping_fn hCne
  let P := YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr
  have hfP : f ∈ P.carrier := hf ▸ (YELLOW_0.def9 hexN).1
  have hfxY : FUNCT_1.apply f x ∈ Y.carrier := by
    have hfF : f ∈ FUNCT_2.Funcs X.carrier Y.carrier := by change _ ∈ FUNCT_2.Funcs X.carrier (Omega Y).toRelStr.carrier; rw [YELLOW_1.th28]; exact hfP
    obtain ⟨g, hg, hgeq, hgdom, hgrng⟩ := (FUNCT_2.def2 X.carrier Y.carrier f).mp hfF
    rw [hgeq]; exact hgrng _ ((FUNCT_1.def3 hg.2).mpr ⟨x, hgdom.symm ▸ hx, rfl⟩)
  let hcx := commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx
  have hsupcx := YELLOW_0.def9 (hsupx x hx)
  have hle1 : ORDERS_2.le (Omega Y).toRelStr
      (YELLOW_0.sup (RELAT_1.rng hcx.mapping) (Omega Y).toRelStr) (FUNCT_1.apply f x) := by
    refine hsupcx.2.2.1 _ hfxY fun y _ hyrng => ?_
    have hdomc : RELAT_1.dom hcx.mapping = N.carrier := FUNCT_2.functionOf_dom_eq hcx.mapping_fn hYne
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 hcx.mapping_fn.1.1.2).mp hyrng
    have hjN : j ∈ N.carrier := hdomc ▸ hj
    rw [th24 hXne hYne hCne hNne hjN hx]
    have hNjP : FUNCT_1.apply N.mapping j ∈ P.carrier :=
      contMaps_sub_power X Y _ (WAYBEL_0.netApply_mem hCne N hjN)
    have hNjrng : FUNCT_1.apply N.mapping j ∈ RELAT_1.rng N.mapping :=
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, hNdom.symm ▸ hjN, rfl⟩
    exact (YELLOW_1.powerRelStr_le_iff hNjP hfP).mp (th40 hf hexN hNjP hNjrng) x hx
  -- For the reverse inequality, construct the pointwise sup function g ∈ P and show g is an upper bound of rng N.mapping
  let s_of : TarskiSet.{u} → TarskiSet.{u} := fun a =>
    if ha : a ∈ X.carrier then
      YELLOW_0.sup (RELAT_1.rng (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne a ha).mapping)
        (Omega Y).toRelStr
    else (∅ : TarskiSet.{u})
  let g := PBOOLE.msLambda X.carrier s_of
  have hgms := PBOOLE.msLambda_isManySortedSet X.carrier s_of
  have hgP : g ∈ P.carrier := by
    rw [← YELLOW_1.th28]
    refine (FUNCT_2.def2 X.carrier Y.carrier g).mpr ⟨g, hgms.1, rfl, hgms.2, fun z hz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (FUNCT_1.def3 hgms.1.2).mp hz
    have haX : a ∈ X.carrier := hgms.2 ▸ ha
    rw [PBOOLE.msLambda_apply _ haX]; dsimp only [s_of]; rw [dite_eq_left haX]
    exact (YELLOW_0.def9 (hsupx a haX)).1
  have hle_g : LATTICE3.isSetLEThan P (RELAT_1.rng N.mapping) g := by
    intro k hkP hkrng
    obtain ⟨j, hj, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hkrng
    have hjN : j ∈ N.carrier := hNdom ▸ hj
    refine (YELLOW_1.powerRelStr_le_iff hkP hgP).mpr fun a ha => ?_
    rw [PBOOLE.msLambda_apply _ ha]; dsimp only [s_of]; rw [dite_eq_left ha]
    let hca := commuteNet hXne hCne (contMaps_sub_power X Y) N hNne a ha
    have hdomca : RELAT_1.dom hca.mapping = N.carrier := FUNCT_2.functionOf_dom_eq hca.mapping_fn hYne
    have hmem : FUNCT_1.apply (FUNCT_1.apply N.mapping j) a ∈ RELAT_1.rng hca.mapping :=
      (FUNCT_1.def3 hca.mapping_fn.1.1.2).mpr ⟨j, hdomca.symm ▸ hjN, (th24 hXne hYne hCne hNne hjN ha).symm⟩
    exact (YELLOW_0.def9 (hsupx a ha)).2.1 _ (FUNCT_2.th5 (lm5 hYne hCne hjN).1 hYne ha) hmem
  have hfg : ORDERS_2.le P f g := hf ▸ (YELLOW_0.def9 hexN).2.2.1 g hgP hle_g
  have hle2 : ORDERS_2.le (Omega Y).toRelStr (FUNCT_1.apply f x)
      (YELLOW_0.sup (RELAT_1.rng hcx.mapping) (Omega Y).toRelStr) := by
    have hpt := (YELLOW_1.powerRelStr_le_iff hfP hgP).mp hfg x hx
    rw [PBOOLE.msLambda_apply _ hx] at hpt; dsimp only [s_of] at hpt; rw [dite_eq_left hx] at hpt
    exact hpt
  exact hYanti _ _ hfxY hsupcx.1 hle2 hle1

/-- `WAYBEL25:42` — for a net `N` of `ContMaps(X, Omega Y)` whose fibers `commute(N, x, Omega Y)`
are eventually-directed, `sup(rng N.mapping, (Omega Y) |^ X.carrier)` is a continuous function `X → Y`. -/
theorem th42 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hXTop : PRE_TOPC.isTopSpace X)
    (hY0 : T_0TOPSP.isT0TopSpace Y) (hYmc : isMonotoneConvergence Y)
    {N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted}
    (hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}))
    (hNne : N.carrier ≠ (∅ : TarskiSet.{u})) (hNp : WAYBEL_0.isPrenet N)
    (hed : ∀ x (hx : x ∈ X.carrier),
      WAYBEL_0.isEventuallyDirected (L := (Omega Y).toRelStr)
        (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hx)) :
    FUNCT_2.isFunctionOf
      (YELLOW_0.sup (RELAT_1.rng N.mapping) (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr))
      X.carrier Y.carrier ∧
    PRE_TOPC.isContinuous X Y
      (YELLOW_0.sup (RELAT_1.rng N.mapping) (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr)) := by
  have hYne : Y.carrier ≠ (∅ : TarskiSet.{u}) := hY0.1
  let f := YELLOW_0.sup (RELAT_1.rng N.mapping) (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr)
  have hsupx : ∀ a (ha : a ∈ X.carrier),
      YELLOW_0.exSupOf (RELAT_1.rng (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne a ha).mapping)
        (Omega Y).toRelStr := fun a ha => th31 hYne hYmc hNne (hed a ha) hNp
  have hexN := th26 hXne hY0 hCne hNne hsupx
  have hfP : f ∈ (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr).carrier := (YELLOW_0.def9 hexN).1
  have hfF : f ∈ FUNCT_2.Funcs X.carrier Y.carrier := by change _ ∈ FUNCT_2.Funcs X.carrier (Omega Y).toRelStr.carrier; rw [YELLOW_1.th28]; exact hfP
  obtain ⟨g, hgn, hgeq, hgdom, hgrng⟩ := (FUNCT_2.def2 X.carrier Y.carrier f).mp hfF
  have hffn : FUNCT_2.isFunctionOf f X.carrier Y.carrier :=
    hgeq.symm ▸ FUNCT_2.functionOf_of hgn hgdom hgrng
  have hfdom : RELAT_1.dom f = X.carrier := FUNCT_2.functionOf_dom_eq hffn hYne
  refine ⟨hffn, (TOPS_2.th43 hffn (fun h => False.elim (hYne h))).mpr fun V hVY hVo => ?_⟩
  let F := AXIOMS.sep X.topology (fun U => U ⊆ RELAT_1.invimage f V)
  have hFsub : F ⊆ X.topology := fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1
  have hFfam : F ⊆ ZFMISC_1.bool X.carrier := fun U hU => X.topology_family U (hFsub U hU)
  have hunion : RELAT_1.invimage f V = TARSKI.union F := by
    apply TARSKI.th1; intro x
    rw [TARSKI.def4]
    constructor
    · intro hxinv
      obtain ⟨y, hxy, hyV⟩ := (RELAT_1.def14 f V x).mp hxinv
      have hxX : x ∈ X.carrier := (ZFMISC_1.th87.mp (hffn.1.2 _ hxy)).1
      have hyeq : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hffn.1.1.2).mp hxy).2
      have hfxV : FUNCT_1.apply f x ∈ V := hyeq ▸ hyV
      have hfx_eq := th41 hXne hY0 hYmc hCne hNne hNp hed hxX rfl
      let hcx := commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hxX
      have hlim := th32 hYne hY0.2.1 hYmc hNne (hed x hxX) hNp
      have hVnb : CONNSP_2.isNeighborhoodOfPoint Y (FUNCT_1.apply f x) V :=
        ⟨hVY, by rw [(TOPS_1.th23 hY0.2.1 hVY).1 hVo]; exact hfxV⟩
      have hev := ((AXIOMS.sep_iff _ _ _).mp hlim).2 V (hfx_eq ▸ hVnb)
      obtain ⟨i, hi, hib⟩ := hev
      obtain ⟨j, hj, _, hij, _⟩ := hNp.1 i i hi hi hi hi
      have hNjxV : FUNCT_1.apply (WAYBEL_0.netApply N j) x ∈ V := by
        have h1 : FUNCT_1.apply (commuteNet hXne hCne (contMaps_sub_power X Y) N hNne x hxX).mapping j ∈ V := hib j hj hij
        rwa [th24 hXne hYne hCne hNne hj hxX] at h1
      have ⟨hNj_fn, hNj_cont⟩ := (WAYBEL24.th21 hYne).mpr (WAYBEL_0.netApply_mem hCne N hj)
      have hNj_dom : RELAT_1.dom (WAYBEL_0.netApply N j) = X.carrier := FUNCT_2.functionOf_dom_eq hNj_fn hYne
      have hU_o : PRE_TOPC.isOpen X (RELAT_1.invimage (WAYBEL_0.netApply N j) V) :=
        (TOPS_2.th43 hNj_fn (fun h => False.elim (hYne h))).mp hNj_cont V hVY hVo
      have hxU : x ∈ RELAT_1.invimage (WAYBEL_0.netApply N j) V :=
        (RELAT_1.def14 _ V x).mpr ⟨FUNCT_1.apply (WAYBEL_0.netApply N j) x,
          (FUNCT_1.th1 hNj_fn.1.1.2).mpr ⟨hNj_dom.symm ▸ hxX, rfl⟩, hNjxV⟩
      refine ⟨RELAT_1.invimage (WAYBEL_0.netApply N j) V, hxU, (AXIOMS.sep_iff _ _ _).mpr ⟨hU_o, fun z hzU => ?_⟩⟩
      obtain ⟨w, hzw, hwV⟩ := (RELAT_1.def14 _ V z).mp hzU
      have hzX : z ∈ X.carrier := (ZFMISC_1.th87.mp (hNj_fn.1.2 _ hzw)).1
      have hweq : w = FUNCT_1.apply (WAYBEL_0.netApply N j) z := ((FUNCT_1.th1 hNj_fn.1.1.2).mp hzw).2
      have hNjP : WAYBEL_0.netApply N j ∈ (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr).carrier :=
        contMaps_sub_power X Y _ (WAYBEL_0.netApply_mem hCne N hj)
      have hNdom : RELAT_1.dom N.mapping = N.carrier := FUNCT_2.functionOf_dom_eq N.mapping_fn hCne
      have hNjrng : WAYBEL_0.netApply N j ∈ RELAT_1.rng N.mapping :=
        (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, hNdom.symm ▸ hj, rfl⟩
      have hle_z : ORDERS_2.le (Omega Y).toRelStr (FUNCT_1.apply (WAYBEL_0.netApply N j) z) (FUNCT_1.apply f z) :=
        (YELLOW_1.powerRelStr_le_iff hNjP hfP).mp (th40 rfl hexN hNjP hNjrng) z hzX
      have hfzV : FUNCT_1.apply f z ∈ V :=
        th23 hVY hVo _ _ (FUNCT_2.th5 hNj_fn hYne hzX) (FUNCT_2.th5 hffn hYne hzX) (hweq ▸ hwV) hle_z
      exact (RELAT_1.def14 f V z).mpr ⟨FUNCT_1.apply f z, (FUNCT_1.th1 hffn.1.1.2).mpr ⟨hfdom.symm ▸ hzX, rfl⟩, hfzV⟩
    · rintro ⟨U, hxU, hUF⟩
      exact ((AXIOMS.sep_iff _ _ U).mp hUF).2 x hxU
  rw [hunion]
  exact hXTop.2.1 F hFfam hFsub

/-- `WAYBEL25:43` — for a non-empty TopSpace `X` and a `monotone-convergence` `T_0-TopSpace` `Y`,
`ContMaps(X, Omega Y)` is a `directed-sups-inheriting` `SubRelStr` of `(Omega Y) |^ X.carrier`. -/
theorem th43 {X Y : PRE_TOPC.TopStruct.{u}}
    (hXne : X.carrier ≠ (∅ : TarskiSet.{u})) (hXTop : PRE_TOPC.isTopSpace X)
    (hY0 : T_0TOPSP.isT0TopSpace Y) (hYmc : isMonotoneConvergence Y) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr) (WAYBEL24.ContMaps X (Omega Y)) ∧
    WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr) (WAYBEL24.ContMaps X (Omega Y)) := by
  have hYne : Y.carrier ≠ (∅ : TarskiSet.{u}) := hY0.1
  have hsub : YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr X.carrier (Omega Y).toRelStr) (WAYBEL24.ContMaps X (Omega Y)) :=
    (YELLOW_0.def15 (contMaps_sub_power X Y)).1
  refine ⟨hsub, fun D hDsub hDdir hDne _ => ?_⟩
  have hCne : (WAYBEL24.ContMaps X (Omega Y)).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne; exact mem_ne (hDsub d hd)
  let N : WAYBEL_0.NetStr (WAYBEL24.ContMaps X (Omega Y)).toOneSorted :=
    { carrier := D
      InternalRel := WELLORD1.restrict2 (WAYBEL24.ContMaps X (Omega Y)).InternalRel D
      internalRel_rel := fun p hp => ((XBOOLE_0.def4 _ _ p).mp hp).2
      mapping := RELAT_1.id D
      mapping_fn := FUNCT_2.functionOf_of (FUNCT_1.id_isFunction D) (RELAT_1.th45 (X := D)).1
        (by rw [(RELAT_1.th45 (X := D)).2]; exact hDsub) }
  have hNp : WAYBEL_0.isPrenet N := ⟨fun x y hx hy _ _ => by
    obtain ⟨z, _, hzD, hxz, hyz⟩ := hDdir x y (hDsub x hx) (hDsub y hy) hx hy
    exact ⟨z, hzD, hzD, (XBOOLE_0.def4 _ _ _).mpr ⟨hxz, ZFMISC_1.th87.mpr ⟨hx, hzD⟩⟩,
      (XBOOLE_0.def4 _ _ _).mpr ⟨hyz, ZFMISC_1.th87.mpr ⟨hy, hzD⟩⟩⟩, hDne⟩
  have hNed : WAYBEL_0.isEventuallyDirected (L := WAYBEL24.ContMaps X (Omega Y)) N := by
    intro i hi
    refine ⟨i, hi, fun j hj hij => ?_⟩
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨WAYBEL_0.netApply_mem hCne N hj, j, hj, rfl, ?_⟩
    change ORDERS_2.le (WAYBEL24.ContMaps X (Omega Y)) (FUNCT_1.apply (RELAT_1.id D) i) (FUNCT_1.apply (RELAT_1.id D) j)
    rw [FUNCT_1.th18 hi, FUNCT_1.th18 hj]
    exact ((XBOOLE_0.def4 _ _ _).mp hij).1
  have hed : ∀ x (hx : x ∈ X.carrier),
      WAYBEL_0.isEventuallyDirected (L := (Omega Y).toRelStr)
        (commuteNet hXne hCne (contMaps_sub_power X Y) N hDne x hx) :=
    fun x hx => th25 hXne hYne hCne hDne hNed hx
  have h42 := th42 hXne hXTop hY0 hYmc hCne hDne hNp hed
  have hrng : RELAT_1.rng N.mapping = D := (RELAT_1.th45 (X := D)).2
  rw [hrng] at h42
  exact (WAYBEL24.th21 (T := Omega Y) hYne).mp h42

end WAYBEL25
