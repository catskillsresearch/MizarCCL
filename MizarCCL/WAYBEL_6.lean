module

public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_5
public import MizarCCL.YELLOW_7
public import MizarCCL.YELLOW_5
public import MizarCCL.ORDERS_1

/-!
# Mizar WAYBEL_6 — Irreducible and Prime Elements

Translation of Mizar MML article WAYBEL_6 (Beata Madras).
-/

@[expose] public section

namespace WAYBEL_6

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0 YELLOW_1 WAYBEL_1 YELLOW_2 WAYBEL_2 WAYBEL_3 WAYBEL_4 WAYBEL_5 YELLOW_7

local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
local notation:50 x:51 " ≪[" L "] " y:51 => WAYBEL_3.isWayBelow L x y

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem fun_apply_mem {f X Y x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hYne : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) :
    FUNCT_1.apply f x ∈ Y := by
  have hr := (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, (hf.2.1 hYne).symm ▸ hx, rfl⟩
  obtain ⟨a, hp⟩ := (RELAT_1.rng_iff f _).mp hr
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2

private theorem fun_image_upair {f X Y x y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ X) (hy : y ∈ X) :
    RELAT_1.image f (TARSKI.upair x y) = TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have hdom : RELAT_1.dom f = X := hf.2.1 hYne
  apply TARSKI.extensionality; intro z
  rw [RELAT_1.def13, TARSKI.def2]
  constructor
  · rintro ⟨a, hp, ha⟩
    have hval : z = FUNCT_1.apply f a := ((FUNCT_1.th1 hf.1.1.2).mp hp).2
    rcases (TARSKI.def2 x y a).mp ha with rfl | rfl
    · exact Or.inl hval
    · exact Or.inr hval
  · rintro (rfl | rfl)
    · exact ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hx, rfl⟩, (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩
    · exact ⟨y, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hy, rfl⟩, (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩

private theorem inf_upair_eq_posetMeet {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.inf (TARSKI.upair x y) L = LATTICE3.posetMeet L x y ∧
      YELLOW_0.exInfOf (TARSKI.upair x y) L := by
  have hm := LATTICE3.posetMeet_spec hI hx hy
  have h31 := (YELLOW_0.th31 ha hm.1 (TARSKI.upair x y)).mpr
    ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hm.2.1) (· ▸ hm.2.2.1),
     fun c hc hcb => hm.2.2.2 c hc
       (hcb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
       (hcb y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  exact ⟨h31.1.symm, h31.2⟩

private theorem sup_upair_eq_posetJoin {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.sup (TARSKI.upair x y) L = LATTICE3.posetJoin L x y ∧
      YELLOW_0.exSupOf (TARSKI.upair x y) L := by
  have hj := LATTICE3.posetJoin_spec hS hx hy
  have h30 := (YELLOW_0.th30 ha hj.1 (TARSKI.upair x y)).mpr
    ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
     fun c hc hcb => hj.2.2.2 c hc
       (hcb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
       (hcb y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩
  exact ⟨h30.1.symm, h30.2⟩


/-! ## Preservation & Embeddings (Th1–Th4) -/

/-- WAYBEL_6:1: f is meet-preserving ↔ ∀ x y, f.(x ∧ y) = f.x ∧ f.y. -/
theorem th1 {S T : RelStr.{u}} (hS : WAYBEL_0.isSemilattice S) (hT : WAYBEL_0.isSemilattice T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    WAYBEL_0.isMeetPreserving S T f ↔
      ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
        FUNCT_1.apply f (LATTICE3.posetMeet S x y) =
          LATTICE3.posetMeet T (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  constructor
  · intro hmp x y hx hy
    have hfx := fun_apply_mem hf hTne hx
    have hfy := fun_apply_mem hf hTne hy
    have ⟨hinfS, hexS⟩ := inf_upair_eq_posetMeet hS.2.2.2 hS.1 hx hy
    have ⟨hinfT, _⟩ := inf_upair_eq_posetMeet hT.2.2.2 hT.1 hfx hfy
    have hp := hmp x y hx hy hexS
    rw [fun_image_upair hf hTne hx hy, hinfT, hinfS] at hp
    exact hp.2.symm
  · intro hall x y hx hy _
    have hfx := fun_apply_mem hf hTne hx
    have hfy := fun_apply_mem hf hTne hy
    have ⟨hinfS, _⟩ := inf_upair_eq_posetMeet hS.2.2.2 hS.1 hx hy
    have ⟨hinfT, hexT⟩ := inf_upair_eq_posetMeet hT.2.2.2 hT.1 hfx hfy
    rw [fun_image_upair hf hTne hx hy, hinfT, hinfS]
    exact ⟨hexT, (hall x y hx hy).symm⟩

/-- WAYBEL_6:2: f is join-preserving ↔ ∀ x y, f.(x ⊔ y) = f.x ⊔ f.y. -/
theorem th2 {S T : RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice S) (hT : WAYBEL_0.isSupSemilattice T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    WAYBEL_0.isJoinPreserving S T f ↔
      ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
        FUNCT_1.apply f (LATTICE3.posetJoin S x y) =
          LATTICE3.posetJoin T (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  constructor
  · intro hjp x y hx hy
    have hfx := fun_apply_mem hf hTne hx
    have hfy := fun_apply_mem hf hTne hy
    have ⟨hsupS, hexS⟩ := sup_upair_eq_posetJoin hS.2.2.2 hS.1 hx hy
    have ⟨hsupT, _⟩ := sup_upair_eq_posetJoin hT.2.2.2 hT.1 hfx hfy
    have hp := hjp x y hx hy hexS
    rw [fun_image_upair hf hTne hx hy, hsupT, hsupS] at hp
    exact hp.2.symm
  · intro hall x y hx hy _
    have hfx := fun_apply_mem hf hTne hx
    have hfy := fun_apply_mem hf hTne hy
    have ⟨hsupS, _⟩ := sup_upair_eq_posetJoin hS.2.2.2 hS.1 hx hy
    have ⟨hsupT, hexT⟩ := sup_upair_eq_posetJoin hT.2.2.2 hT.1 hfx hfy
    rw [fun_image_upair hf hTne hx hy, hsupT, hsupS]
    exact ⟨hexT, (hall x y hx hy).symm⟩

/-- WAYBEL_6:3: If T is distributive and f : S → T is a meet- and join-preserving injection, then S is distributive. -/
theorem th3 {S T : RelStr.{u}} (hS : WAYBEL_0.isLATTICE S) (hT : WAYBEL_0.isLATTICE T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTdist : WAYBEL_1.isDistributive T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmp : WAYBEL_0.isMeetPreserving S T f) (hjp : WAYBEL_0.isJoinPreserving S T f)
    (hoto : FUNCT_1.isOneToOne f) :
    WAYBEL_1.isDistributive S := by
  have hm := (th1 ⟨hS.1, hS.2.2⟩ ⟨hT.1, hT.2.2⟩ hTne hf).mp hmp
  have hj := (th2 ⟨hS.2.1, hS.2.2⟩ ⟨hT.2.1, hT.2.2⟩ hTne hf).mp hjp
  have hdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
  intro x y z hx hy hz
  have hyz := (LATTICE3.posetJoin_spec hS.2.1 hy hz).1
  have hxy := (LATTICE3.posetMeet_spec hS.1 hx hy).1
  have hxz := (LATTICE3.posetMeet_spec hS.1 hx hz).1
  have hlhs := (LATTICE3.posetMeet_spec hS.1 hx hyz).1
  have hrhs := (LATTICE3.posetJoin_spec hS.2.1 hxy hxz).1
  apply hoto _ _ (hdom.symm ▸ hlhs) (hdom.symm ▸ hrhs)
  rw [hm x _ hx hyz, hj y z hy hz, hj _ _ hxy hxz, hm x y hx hy, hm x z hx hz]
  exact hTdist (FUNCT_1.apply f x) (FUNCT_1.apply f y) (FUNCT_1.apply f z)
    (fun_apply_mem hf hTne hx) (fun_apply_mem hf hTne hy) (fun_apply_mem hf hTne hz)

/-- WAYBEL_6:4: If T is a meet-continuous complete lattice and f : S → T is a sups-preserving meet-preserving injection from a complete lattice S, then S is meet-continuous. -/
theorem th4 {S T : RelStr.{u}} (hS : WAYBEL_0.isLATTICE S) (hT : WAYBEL_0.isLATTICE T)
    (hSC : LATTICE3.isCompletePoset S) (_hTC : LATTICE3.isCompletePoset T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hTmc : WAYBEL_2.isMeetContinuous T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hsp : WAYBEL_0.isSupsPreserving S T f) (hmp : WAYBEL_0.isMeetPreserving S T f)
    (hoto : FUNCT_1.isOneToOne f) :
    WAYBEL_2.isMeetContinuous S := by
  have hm := (th1 ⟨hS.1, hS.2.2⟩ ⟨hT.1, hT.2.2⟩ hTne hf).mp hmp
  have hdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
  have hupS : WAYBEL_0.isUpComplete S := fun D _ _ _ => hSC D
  refine ⟨hupS, fun x D hx hDsub hDne hDdir => ?_⟩
  have hfx := fun_apply_mem hf hTne hx
  have hexD := (YELLOW_0.th17 hSC hS.2.2.2.2 D).1
  have hsupD_mem := (YELLOW_0.def9 hexD).1
  have hlhs_mem := (LATTICE3.posetMeet_spec hS.1 hx hsupD_mem).1
  have hMD_sub := YELLOW_4.subsetMeet_sub S (TARSKI.singleton x) D
  have hexMD := (YELLOW_0.th17 hSC hS.2.2.2.2 (YELLOW_4.subsetMeet S (TARSKI.singleton x) D)).1
  have hrhs_mem := (YELLOW_0.def9 hexMD).1
  apply hoto _ _ (hdom.symm ▸ hlhs_mem) (hdom.symm ▸ hrhs_mem)
  have hfD_sub : RELAT_1.image f D ⊆ T.carrier := fun y hy => by
    obtain ⟨a, hp, _⟩ := (RELAT_1.def13 f D y).mp hy
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2
  have hfD_ne : RELAT_1.image f D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    have hm' : FUNCT_1.apply f d ∈ RELAT_1.image f D :=
      (RELAT_1.def13 f D _).mpr ⟨d, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hDsub d hdD, rfl⟩, hdD⟩
    rw [h0] at hm'; exact not_mem_empty _ hm'
  have hmon : ORDERS_3.isMonotone S T f := fun a b ha hb hab => by
    have hfab := hm a b ha hb
    have hmeq : LATTICE3.posetMeet S a b = a := ((YELLOW_0.th25 hS.2.2.2.2 hS.2.2.1 hS.1 ha hb).mpr hab).symm
    rw [hmeq] at hfab
    exact (YELLOW_0.th25 hT.2.2.2.2 hT.2.2.1 hT.1 (fun_apply_mem hf hTne ha) (fun_apply_mem hf hTne hb)).mp hfab
  have hfD_dir : WAYBEL_0.isDirected T (RELAT_1.image f D) := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨d1, hp1, hd1D⟩ := (RELAT_1.def13 f D y1).mp hy1
    obtain ⟨d2, hp2, hd2D⟩ := (RELAT_1.def13 f D y2).mp hy2
    have hy1eq := ((FUNCT_1.th1 hf.1.1.2).mp hp1).2
    have hy2eq := ((FUNCT_1.th1 hf.1.1.2).mp hp2).2
    obtain ⟨d3, hd3S, hd3D, h13, h23⟩ := hDdir d1 d2 (hDsub d1 hd1D) (hDsub d2 hd2D) hd1D hd2D
    refine ⟨FUNCT_1.apply f d3, fun_apply_mem hf hTne hd3S,
      (RELAT_1.def13 f D _).mpr ⟨d3, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hd3S, rfl⟩, hd3D⟩,
      hy1eq ▸ hmon d1 d3 (hDsub d1 hd1D) hd3S h13,
      hy2eq ▸ hmon d2 d3 (hDsub d2 hd2D) hd3S h23⟩
  have him_eq : RELAT_1.image f (YELLOW_4.subsetMeet S (TARSKI.singleton x) D) =
      YELLOW_4.subsetMeet T (TARSKI.singleton (FUNCT_1.apply f x)) (RELAT_1.image f D) := by
    apply TARSKI.extensionality; intro z
    rw [RELAT_1.def13, YELLOW_4.mem_subsetMeet_iff hT.1]
    constructor
    · rintro ⟨a, hp, haMD⟩
      obtain ⟨x', d, _, hdS, hx'S, hdD, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp haMD
      rw [(TARSKI.def1 x x').mp hx'S] at hp
      have hzeq : z = FUNCT_1.apply f (LATTICE3.posetMeet S x d) := ((FUNCT_1.th1 hf.1.1.2).mp hp).2
      rw [hzeq, hm x d hx hdS]
      exact ⟨FUNCT_1.apply f x, FUNCT_1.apply f d, hfx, fun_apply_mem hf hTne hdS,
        (TARSKI.def1 _ _).mpr rfl,
        (RELAT_1.def13 f D _).mpr ⟨d, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hdS, rfl⟩, hdD⟩, rfl⟩
    · rintro ⟨u, v, _, _, huS, hvD, rfl⟩
      rw [(TARSKI.def1 _ u).mp huS]
      obtain ⟨d, hp, hdD⟩ := (RELAT_1.def13 f D v).mp hvD
      have hdS := hDsub d hdD
      have hveq : v = FUNCT_1.apply f d := ((FUNCT_1.th1 hf.1.1.2).mp hp).2
      rw [hveq, ← hm x d hx hdS]
      have hxdS := (LATTICE3.posetMeet_spec hS.1 hx hdS).1
      exact ⟨LATTICE3.posetMeet S x d,
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hxdS, rfl⟩,
        (YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨x, d, hx, hdS, (TARSKI.def1 x x).mpr rfl, hdD, rfl⟩⟩
  have hspD := (hsp D hDsub hexD).2
  have hspMD := (hsp _ hMD_sub hexMD).2
  rw [hm x _ hx hsupD_mem, ← hspD, hTmc.2 _ _ hfx hfD_sub hfD_ne hfD_dir, ← him_eq, hspMD]

/-! ## Open Sets (Def1, Th5–Th9) -/

/-- WAYBEL_6:def 1: X is Open (Scott-open upper condition: ∀ x ∈ X, ∃ y ∈ X, y ≪ x). -/
def isOpen (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ L.carrier → x ∈ X → ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ y ≪[L] x

/-- WAYBEL_6:5: X is Open ↔ ∀ x ∈ X, waybelow x meets X. -/
theorem th5 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    isOpen L X ↔ ∀ x, x ∈ L.carrier → x ∈ X → WAYBEL_3.waybelow L x ∩ X ≠ (∅ : TarskiSet.{u}) := by
  constructor
  · intro ho x hx hxX h0
    obtain ⟨y, hyL, hyX, hyx⟩ := ho x hx hxX
    have hm : y ∈ WAYBEL_3.waybelow L x ∩ X :=
      (XBOOLE_0.def4 _ _ y).mpr ⟨(WAYBEL_3.th7 hyL).mpr hyx, hyX⟩
    rw [h0] at hm; exact not_mem_empty y hm
  · intro h x hx hxX
    obtain ⟨y, hy⟩ := XBOOLE_0.th7 (h x hx hxX)
    have ⟨hyW, hyX⟩ := (XBOOLE_0.def4 _ _ y).mp hy
    have hyL := WAYBEL_3.waybelow_sub L x y hyW
    exact ⟨y, hyL, hyX, (WAYBEL_3.th7 hyL).mp hyW⟩

/-- WAYBEL_6:6: For an upper subset X, X is Open ↔ X = ⋃ { wayabove x | x ∈ X }. -/
theorem th6 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {X : TarskiSet.{u}}
    (hXsub : X ⊆ L.carrier) (hXup : WAYBEL_0.isUpper L X) :
    isOpen L X ↔
      X = TARSKI.union (Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool L.carrier)
        (fun Y => ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ Y = WAYBEL_3.wayabove L x))) := by
  let F := Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool L.carrier)
    (fun Y => ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ Y = WAYBEL_3.wayabove L x))
  have hF : ∀ Y, Y ∈ F ↔ Y ∈ ZFMISC_1.bool L.carrier ∧ ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ Y = WAYBEL_3.wayabove L x :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  constructor
  · intro ho
    apply TARSKI.extensionality; intro z
    rw [TARSKI.def4]
    constructor
    · intro hzX
      have hzL := hXsub z hzX
      obtain ⟨y, hyL, hyX, hyz⟩ := ho z hzL hzX
      refine ⟨WAYBEL_3.wayabove L y, (WAYBEL_3.th8 hzL).mpr hyz,
        (hF _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_3.wayabove_sub L y), y, hyL, hyX, rfl⟩⟩
    · rintro ⟨Y, hzY, hYF⟩
      obtain ⟨_, x, hxL, hxX, rfl⟩ := (hF Y).mp hYF
      have hzL := WAYBEL_3.wayabove_sub L x z hzY
      have hxz : x ≤[L] z := WAYBEL_3.th1 hP.1 hP.2.2 hzL ((WAYBEL_3.th8 hzL).mp hzY)
      exact hXup x z hxL hzL hxX hxz
  · intro heq x hxL hxX
    rw [heq] at hxX
    obtain ⟨Y, hxY, hYF⟩ := (TARSKI.def4 F x).mp hxX
    obtain ⟨_, y, hyL, hyX, rfl⟩ := (hF Y).mp hYF
    exact ⟨y, hyL, hyX, (WAYBEL_3.th8 hxL).mp hxY⟩

/-- WAYBEL_6:7: In a complete continuous lattice, wayabove x is Open. -/
theorem th7 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isOpen L (WAYBEL_3.wayabove L x) := by
  intro y hyL hyW
  have hxy : x ≪[L] y := (WAYBEL_3.th8 hyL).mp hyW
  obtain ⟨z, hzL, hxz, hzy⟩ := WAYBEL_4.th52 hL hC hcont hx hyL hxy
  exact ⟨z, hzL, (WAYBEL_3.th8 hzL).mpr hxz, hzy⟩

/-- WAYBEL_6:8 (Proposition 3.3): In a complete continuous lattice, x ≪ y → ∃ Open Filter F with y ∈ F ∧ F ⊆ wayabove x. -/
theorem th8 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : x ≪[L] y) :
    ∃ F, WAYBEL_0.isFilter L F ∧ isOpen L F ∧ y ∈ F ∧ F ⊆ WAYBEL_3.wayabove L x := by
  have hP := hL.2.2
  -- Build a Nat-indexed descending sequence s : Nat → TarskiSet with s 0 = y, x ≪ s n, s (n+1) ≪ s n
  let step : TarskiSet.{u} → TarskiSet.{u} := fun z =>
    open Classical in
    if h : z ∈ L.carrier ∧ x ≪[L] z then
      Classical.choose (WAYBEL_4.th52 hL hC hcont hx h.1 h.2)
    else z
  have hstep : ∀ z, z ∈ L.carrier → x ≪[L] z →
      step z ∈ L.carrier ∧ x ≪[L] step z ∧ step z ≪[L] z := fun z hz hxz => by
    open Classical in
    have hspec := Classical.choose_spec (WAYBEL_4.th52 hL hC hcont hx hz hxz)
    dsimp only [step]
    simp only [dite_eq_left (And.intro hz hxz)]
    exact hspec
  let s : Nat → TarskiSet.{u} := Nat.rec y (fun _ prev => step prev)
  have hs_props : ∀ n : Nat, s n ∈ L.carrier ∧ x ≪[L] s n := by
    intro n; induction n with
    | zero => exact ⟨hy, hxy⟩
    | succ k ih =>
      have hst := hstep (s k) ih.1 ih.2
      exact ⟨hst.1, hst.2.1⟩
  have hs_wb : ∀ n : Nat, s (n + 1) ≪[L] s n := fun n =>
    (hstep (s n) (hs_props n).1 (hs_props n).2).2.2
  have hs_le : ∀ {m n : Nat}, m ≤ n → s n ≤[L] s m := by
    intro m n hmn
    induction hmn with
    | refl => exact hP.1 (s m) (hs_props m).1
    | @step k _ ih =>
      exact hP.2.1 (s (k + 1)) (s k) (s m) (hs_props (k + 1)).1 (hs_props k).1 (hs_props m).1
        (WAYBEL_3.th1 hP.1 hP.2.2 (hs_props k).1 (hs_wb k)) ih
  -- Define F = { z ∈ L | ∃ n : Nat, s n ≤ z }
  let F := Classical.choose (XBOOLE_0.sch_separation L.carrier (fun z => ∃ n : Nat, s n ≤[L] z))
  have hF : ∀ z, z ∈ F ↔ z ∈ L.carrier ∧ ∃ n : Nat, s n ≤[L] z :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hFsub : F ⊆ L.carrier := fun z hz => ((hF z).mp hz).1
  have hyF : y ∈ F := (hF y).mpr ⟨hy, 0, hP.1 y hy⟩
  have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hyF; exact not_mem_empty y hyF
  have hFup : WAYBEL_0.isUpper L F := fun a b haL hbL haF hab => by
    obtain ⟨_, n, hna⟩ := (hF a).mp haF
    exact (hF b).mpr ⟨hbL, n, hP.2.1 (s n) a b (hs_props n).1 haL hbL hna hab⟩
  have hFfilt : WAYBEL_0.isFiltered L F := fun a b haL hbL haF hbF => by
    obtain ⟨_, m, hma⟩ := (hF a).mp haF
    obtain ⟨_, n, hnb⟩ := (hF b).mp hbF
    let k := max m n
    refine ⟨s k, (hs_props k).1, (hF (s k)).mpr ⟨(hs_props k).1, k, hP.1 _ (hs_props k).1⟩,
      hP.2.1 (s k) (s m) a (hs_props k).1 (hs_props m).1 haL (hs_le (Nat.le_max_left m n)) hma,
      hP.2.1 (s k) (s n) b (hs_props k).1 (hs_props n).1 hbL (hs_le (Nat.le_max_right m n)) hnb⟩
  have hFopen : isOpen L F := fun z hzL hzF => by
    obtain ⟨_, n, hnz⟩ := (hF z).mp hzF
    exact ⟨s (n + 1), (hs_props (n + 1)).1,
      (hF _).mpr ⟨(hs_props (n + 1)).1, n + 1, hP.1 _ (hs_props (n + 1)).1⟩,
      WAYBEL_3.th2 hP.2.1 (hs_props (n + 1)).1 (hs_props (n + 1)).1 (hs_props n).1 hzL
        (hP.1 _ (hs_props (n + 1)).1) (hs_wb n) hnz⟩
  have hFwa : F ⊆ WAYBEL_3.wayabove L x := fun z hzF => by
    obtain ⟨hzL, n, hnz⟩ := (hF z).mp hzF
    exact (WAYBEL_3.th8 hzL).mpr
      (WAYBEL_3.th2 hP.2.1 hx hx (hs_props n).1 hzL (hP.1 x hx) (hs_props n).2 hnz)
  exact ⟨F, ⟨hFsub, hFne, hFup, hFfilt⟩, hFopen, hyF, hFwa⟩

/-- WAYBEL_6:9 (Lemma 3.4): In a complete lattice, for Open upper X and x ∈ L  X, there exists m ≥ x maximal in L  X. -/
theorem th9 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {X x : TarskiSet.{u}} (_hXsub : X ⊆ L.carrier) (hXup : WAYBEL_0.isUpper L X)
    (hXopen : isOpen L X) (hx : x ∈ L.carrier) (hxX : x ∉ X) :
    ∃ m, m ∈ L.carrier ∧ x ≤[L] m ∧ WAYBEL_4.isMaximalIn L (L.carrier \ X) m := by
  have hP := hL.2.2
  -- Family A of chains C ⊆ L  X containing x
  let A := Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.bool L.carrier)
    (fun C => C ⊆ L.carrier \ X ∧ x ∈ C ∧
      ∀ a b, a ∈ C → b ∈ C → a ≤[L] b ∨ b ≤[L] a))
  have hA : ∀ C, C ∈ A ↔ C ∈ ZFMISC_1.bool L.carrier ∧ C ⊆ L.carrier \ X ∧ x ∈ C ∧
      ∀ a b, a ∈ C → b ∈ C → a ≤[L] b ∨ b ≤[L] a :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hsingA : TARSKI.singleton x ∈ A := by
    refine (hA _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr fun a ha => (TARSKI.def1 x a).mp ha ▸ hx,
      fun a ha => (TARSKI.def1 x a).mp ha ▸ (XBOOLE_0.def5 L.carrier X x).mpr ⟨hx, hxX⟩,
      (TARSKI.def1 x x).mpr rfl, fun a b ha hb => ?_⟩
    rw [(TARSKI.def1 x a).mp ha, (TARSKI.def1 x b).mp hb]
    exact Or.inl (hP.1 x hx)
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hsingA; exact not_mem_empty _ hsingA
  -- Apply Zorn's Lemma (ORDERS_1.th65) to A
  have hzorn : ∀ Z, Z ⊆ A → ORDINAL1.isCLinear Z → ∃ Y, Y ∈ A ∧ ∀ C, C ∈ Z → C ⊆ Y := by
    intro Z hZA hZlin
    by_cases hZ0 : Z = (∅ : TarskiSet.{u})
    · exact ⟨TARSKI.singleton x, hsingA, fun C hCZ => (not_mem_empty C (hZ0 ▸ hCZ)).elim⟩
    · refine ⟨TARSKI.union Z, ?_, fun C hCZ a ha => (TARSKI.def4 Z a).mpr ⟨C, ha, hCZ⟩⟩
      have hUZsub : TARSKI.union Z ⊆ L.carrier \ X := fun a ha => by
        obtain ⟨C, haC, hCZ⟩ := (TARSKI.def4 Z a).mp ha
        exact ((hA C).mp (hZA C hCZ)).2.1 a haC
      have hUZL : TARSKI.union Z ⊆ L.carrier := fun a ha => ((XBOOLE_0.def5 L.carrier X a).mp (hUZsub a ha)).1
      obtain ⟨C0, hC0Z⟩ := XBOOLE_0.th7 hZ0
      have hxUZ : x ∈ TARSKI.union Z := (TARSKI.def4 Z x).mpr ⟨C0, ((hA C0).mp (hZA C0 hC0Z)).2.2.1, hC0Z⟩
      refine (hA _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr hUZL, hUZsub, hxUZ, fun a b ha hb => ?_⟩
      obtain ⟨C1, ha1, hC1Z⟩ := (TARSKI.def4 Z a).mp ha
      obtain ⟨C2, hb2, hC2Z⟩ := (TARSKI.def4 Z b).mp hb
      rcases hZlin C1 C2 hC1Z hC2Z with h12 | h21
      · exact ((hA C2).mp (hZA C2 hC2Z)).2.2.2 a b (h12 a ha1) hb2
      · exact ((hA C1).mp (hZA C1 hC1Z)).2.2.2 a b ha1 (h21 b hb2)
  obtain ⟨M, hMA, hMmax⟩ := ORDERS_1.th65 hAne hzorn
  have ⟨hMb, hMsub, hxM, hMch⟩ := (hA M).mp hMA
  have hML : M ⊆ L.carrier := (ZFMISC_1.def1 L.carrier M).mp hMb
  have hMne : M ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hxM; exact not_mem_empty x hxM
  have hMdir : WAYBEL_0.isDirected L M := fun a b _ _ haM hbM => by
    rcases hMch a b haM hbM with hab | hba
    · exact ⟨b, hML b hbM, hbM, hab, hP.1 b (hML b hbM)⟩
    · exact ⟨a, hML a haM, haM, hP.1 a (hML a haM), hba⟩
  let m := YELLOW_0.sup M L
  have hexM := (YELLOW_0.th17 hC hP.2.2 M).1
  have hsM := YELLOW_0.def9 hexM
  have hmL : m ∈ L.carrier := hsM.1
  have hxm : x ≤[L] m := hsM.2.1 x hx hxM
  have hmnotX : m ∉ X := fun hmX => by
    obtain ⟨u, huL, huX, hum⟩ := hXopen m hmL hmX
    obtain ⟨d, hdL, hdM, hud⟩ := hum M hML hMne hMdir (hP.1 m hmL)
    have hdX : d ∈ X := hXup u d huL hdL huX hud
    exact ((XBOOLE_0.def5 L.carrier X d).mp (hMsub d hdM)).2 hdX
  have hmC : m ∈ L.carrier \ X := (XBOOLE_0.def5 L.carrier X m).mpr ⟨hmL, hmnotX⟩
  refine ⟨m, hmL, hxm, hmC, fun ⟨y, hyC, hym, hmy⟩ => ?_⟩
  have hyL := ((XBOOLE_0.def5 L.carrier X y).mp hyC).1
  let M' := M ∪ TARSKI.singleton y
  have hM'A : M' ∈ A := by
    have hM'sub : M' ⊆ L.carrier \ X := fun a ha =>
      ((XBOOLE_0.def3 M _ a).mp ha).elim (hMsub a) (fun h => (TARSKI.def1 y a).mp h ▸ hyC)
    have hM'L : M' ⊆ L.carrier := fun a ha => ((XBOOLE_0.def5 L.carrier X a).mp (hM'sub a ha)).1
    refine (hA M').mpr ⟨(ZFMISC_1.def1 L.carrier M').mpr hM'L, hM'sub,
      (XBOOLE_0.def3 M _ x).mpr (Or.inl hxM), fun a b ha hb => ?_⟩
    rcases (XBOOLE_0.def3 M _ a).mp ha with haM | hay <;>
    rcases (XBOOLE_0.def3 M _ b).mp hb with hbM | hby
    · exact hMch a b haM hbM
    · rw [(TARSKI.def1 y b).mp hby]
      exact Or.inl (hP.2.1 a m y (hML a haM) hmL hyL (hsM.2.1 a (hML a haM) haM) hmy)
    · rw [(TARSKI.def1 y a).mp hay]
      exact Or.inr (hP.2.1 b m y (hML b hbM) hmL hyL (hsM.2.1 b (hML b hbM) hbM) hmy)
    · rw [(TARSKI.def1 y a).mp hay, (TARSKI.def1 y b).mp hby]
      exact Or.inl (hP.1 y hyL)
  have hMM' : M ⊆ M' := fun a ha => (XBOOLE_0.def3 M _ a).mpr (Or.inl ha)
  have hM'ne : M' ≠ M := fun heq => by
    have hyM : y ∈ M := heq ▸ (XBOOLE_0.def3 M _ y).mpr (Or.inr ((TARSKI.def1 y y).mpr rfl))
    have hym_le : y ≤[L] m := hsM.2.1 y hyL hyM
    exact hym (hP.2.2 y m hyL hmL hym_le hmy)
  exact hMmax M' hM'A hM'ne hMM'

/-! ### Irreducible elements (Def2–Def4, Th10–Th14) -/

/-- Mizar `WAYBEL_6:def 2`: `g` is meet-irreducible (synonym: irreducible) in `L`. -/
def isMeetIrreducible (L : RelStr.{u}) (g : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → g = LATTICE3.posetMeet L x y → x = g ∨ y = g

/-- Mizar `WAYBEL_6` synonym: `g is irreducible` for `g is meet-irreducible`. -/
abbrev isIrreducible (L : RelStr.{u}) (g : TarskiSet.{u}) : Prop :=
  isMeetIrreducible L g

/-- Mizar `WAYBEL_6:def 3`: `g` is join-irreducible in `L`. -/
def isJoinIrreducible (L : RelStr.{u}) (g : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → g = LATTICE3.posetJoin L x y → x = g ∨ y = g

/-- Mizar `WAYBEL_6:def 4`: `IRR L`, the set of irreducible elements of `L`. -/
noncomputable def IRR (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation L.carrier (fun x => isIrreducible L x))

theorem mem_IRR (L : RelStr.{u}) (x : TarskiSet.{u}) :
    x ∈ IRR L ↔ x ∈ L.carrier ∧ isIrreducible L x :=
  Classical.choose_spec (XBOOLE_0.sch_separation L.carrier (fun x => isIrreducible L x)) x

theorem IRR_sub (L : RelStr.{u}) : IRR L ⊆ L.carrier :=
  fun x hx => ((mem_IRR L x).mp hx).1

/-- Mizar `WAYBEL_6:10` (`Th10`): `Top L` is irreducible. -/
theorem th10 {L : RelStr.{u}}
    (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L) :
    isIrreducible L (YELLOW_0.Top L) := by
  intro x y hx hy hxy
  have htop : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 ((YELLOW_0.th43 hub ha).1)).1
  have hm := (YELLOW_0.th23 ha hI hx hy htop).mp hxy
  have hxle : x ≤[L] YELLOW_0.Top L := YELLOW_0.th45 hub ha hx
  exact Or.inl (ha x (YELLOW_0.Top L) hx htop hxle hm.1)

/-- Mizar `WAYBEL_6:11`: in a semilattice, `x` is irreducible iff whenever `x = inf A`
    for a finite non-empty subset `A`, `x ∈ A`. -/
theorem th11 {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hS : WAYBEL_0.isSemilattice L)
    {x : TarskiSet.{u}} (_hx : x ∈ L.carrier) :
    isIrreducible L x ↔
      ∀ A, FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) → A ⊆ L.carrier →
        x = YELLOW_0.inf A L → x ∈ A := by
  have hI : LATTICE3.withInfima L := hS.1
  have hP : ORDERS_2.isPoset L := hS.2
  have hr : ORDERS_2.isReflexive L := hP.1
  have ht : ORDERS_2.isTransitive L := hP.2.1
  have ha : ORDERS_2.isAntisymmetric L := hP.2.2
  constructor
  · intro hirr A hAfin hAne hAsub hxinf
    exact FINSET_1.sch_Finite (A := A)
      (fun B => B ≠ (∅ : TarskiSet.{u}) → x = YELLOW_0.inf B L → x ∈ B) hAfin
      (fun h0 _ => (h0 rfl).elim)
      (fun a B haA hBA hih _ hxeq => by
        have haL : a ∈ L.carrier := hAsub a haA
        have hBsub : B ⊆ L.carrier := fun z hz => hAsub z (hBA z hz)
        by_cases hB0 : B = (∅ : TarskiSet.{u})
        · subst hB0
          have hu : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton a = TARSKI.singleton a := by
            apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def3]
            exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id, Or.inr⟩
          rw [hu] at hxeq ⊢
          have hinf1 : YELLOW_0.inf (TARSKI.singleton a) L = a :=
            (YELLOW_0.th39 hr ha haL).2
          rw [hinf1] at hxeq
          exact (TARSKI.def1 a x).mpr hxeq
        · have hBfin : FINSET_1.isFinite B := FINSET_1.subset_isFinite hBA hAfin
          have hexB : YELLOW_0.exInfOf B L := (YELLOW_0.th55 hne hr ht ha).mp hI B hBfin hB0 hBsub
          have hexA : YELLOW_0.exInfOf (TARSKI.singleton a) L :=
            ((YELLOW_0.th31 ha haL (TARSKI.singleton a)).mpr
              ⟨fun c _ hc => (TARSKI.def1 a c).mp hc ▸ hr a haL,
               fun c _ hcb => hcb a haL ((TARSKI.def1 a a).mpr rfl)⟩).2
          have hinfA : YELLOW_0.inf (TARSKI.singleton a) L = a := (YELLOW_0.th39 hr ha haL).2
          have h4 := (YELLOW_2.th4 ha ht hI hexB hexA).2
          rw [hinfA] at h4
          rw [h4] at hxeq
          have hBm : YELLOW_0.inf B L ∈ L.carrier := (YELLOW_0.def10 hexB).1
          rcases hirr (YELLOW_0.inf B L) a hBm haL hxeq with hB | ha'
          · exact (XBOOLE_0.def3 B (TARSKI.singleton a) x).mpr (Or.inl (hih hB0 hB.symm))
          · exact (XBOOLE_0.def3 B (TARSKI.singleton a) x).mpr
              (Or.inr ((TARSKI.def1 a x).mpr ha'.symm)))
      hAne hxinf
  · intro hall a b haL hbL hxab
    have hfin : FINSET_1.isFinite (TARSKI.upair a b) := FINSET_1.upair_isFinite a b
    have hneab : TARSKI.upair a b ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      not_mem_empty a (h0 ▸ (TARSKI.def2 a b a).mpr (Or.inl rfl))
    have hsubab : TARSKI.upair a b ⊆ L.carrier := fun z hz => by
      rcases (TARSKI.def2 a b z).mp hz with rfl | rfl <;> assumption
    have hinfab : YELLOW_0.inf (TARSKI.upair a b) L = LATTICE3.posetMeet L a b :=
      (inf_upair_eq_posetMeet ha hI haL hbL).1
    have hmem := hall (TARSKI.upair a b) hfin hneab hsubab (hxab.trans hinfab.symm)
    rcases (TARSKI.def2 a b x).mp hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Mizar `WAYBEL_6:12`: if `↑l \ {l}` is a filter of `L`, then `l` is irreducible. -/
theorem th12 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier)
    (hF : WAYBEL_0.isFilter L (WAYBEL_0.uparrowPt L l \ TARSKI.singleton l)) :
    isIrreducible L l := by
  have ha : ORDERS_2.isAntisymmetric L := hLat.2.2.2.2
  have hI : LATTICE3.withInfima L := hLat.1
  intro x y hx hy hlxy
  exact Classical.byContradiction fun hnot => by
    have hxne : x ≠ l := fun h => hnot (Or.inl h)
    have hyne : y ≠ l := fun h => hnot (Or.inr h)
    have hm := (YELLOW_0.th23 ha hI hx hy hl).mp hlxy
    have hxF : x ∈ WAYBEL_0.uparrowPt L l \ TARSKI.singleton l :=
      (XBOOLE_0.def5 _ _ _).mpr ⟨(WAYBEL_0.th18 hl hx).mpr hm.1,
        fun h => hxne ((TARSKI.def1 l x).mp h)⟩
    have hyF : y ∈ WAYBEL_0.uparrowPt L l \ TARSKI.singleton l :=
      (XBOOLE_0.def5 _ _ _).mpr ⟨(WAYBEL_0.th18 hl hy).mpr hm.2.1,
        fun h => hyne ((TARSKI.def1 l y).mp h)⟩
    obtain ⟨z, hzL, hzF, hzx, hzy⟩ := hF.2.2.2 x y hx hy hxF hyF
    have hzl : z ≤[L] l := hm.2.2 z hzL hzx hzy
    have hlF : l ∈ WAYBEL_0.uparrowPt L l \ TARSKI.singleton l := hF.2.2.1 z l hzL hl hzF hzl
    exact ((XBOOLE_0.def5 _ _ _).mp hlF).2 ((TARSKI.def1 l l).mpr rfl)

/-- Mizar `WAYBEL_6:13` (`Th13`, Compendium 3.6): a maximal element of `F'` for a filter `F`
    is irreducible. -/
theorem th13 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L)
    {p F : TarskiSet.{u}} (hp : p ∈ L.carrier) (hF : WAYBEL_0.isFilter L F)
    (hmax : WAYBEL_4.isMaximalIn L (L.carrier \ F) p) :
    isIrreducible L p := by
  have ha : ORDERS_2.isAntisymmetric L := hLat.2.2.2.2
  have hI : LATTICE3.withInfima L := hLat.1
  have hpX : p ∈ L.carrier \ F := hmax.1
  intro x y hx hy hpxy
  exact Classical.byContradiction fun hnot => by
    have hxne : x ≠ p := fun h => hnot (Or.inl h)
    have hyne : y ≠ p := fun h => hnot (Or.inr h)
    have hm := (YELLOW_0.th23 ha hI hx hy hp).mp hpxy
    have hnotBoth : ¬ (x ∈ F ∧ y ∈ F) := by
      rintro ⟨hxF, hyF⟩
      obtain ⟨z, hzL, hzF, hzx, hzy⟩ := hF.2.2.2 x y hx hy hxF hyF
      have hzp : z ≤[L] p := hm.2.2 z hzL hzx hzy
      exact ((XBOOLE_0.def5 _ _ _).mp hpX).2 (hF.2.2.1 z p hzL hp hzF hzp)
    by_cases hxF : x ∈ F
    · have hyF : y ∉ F := fun h => hnotBoth ⟨hxF, h⟩
      have hyX : y ∈ L.carrier \ F := (XBOOLE_0.def5 _ _ _).mpr ⟨hy, hyF⟩
      exact hmax.2 ⟨y, hyX, hyne, hm.2.1⟩
    · have hxX : x ∈ L.carrier \ F := (XBOOLE_0.def5 _ _ _).mpr ⟨hx, hxF⟩
      exact hmax.2 ⟨x, hxX, hxne, hm.1⟩

/-- Mizar `WAYBEL_6:14` (`Th14`, Compendium 3.7): in a complete continuous lattice,
    if `¬ y ≤ x`, then there is an irreducible `p` with `x ≤ p` and `¬ y ≤ p`. -/
theorem th14 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hnyx : ¬ y ≤[L] x) :
    ∃ p, p ∈ L.carrier ∧ isIrreducible L p ∧ x ≤[L] p ∧ ¬ y ≤[L] p := by
  have hS : WAYBEL_0.isSemilattice L := ⟨hLat.1, hLat.2.2⟩
  have hP := hLat.2.2
  obtain ⟨u, huL, huy, hnux⟩ := (WAYBEL_3.th24 hS hcont.2.1 hcont.1).mp hcont.2.2 y x hy hx hnyx
  obtain ⟨F, hFfilt, hFopen, hyF, hFwa⟩ := th8 hLat hC hcont huL hy huy
  have hxnotF : x ∉ F := by
    intro hxF
    have hwa_sub : WAYBEL_3.wayabove L u ⊆ WAYBEL_0.uparrowPt L u :=
      (WAYBEL_3.th11 hP.1 hP.2.2 huL).2
    have hxup : x ∈ WAYBEL_0.uparrowPt L u := hwa_sub x (hFwa x hxF)
    exact hnux ((WAYBEL_0.th18 huL hx).mp hxup)
  obtain ⟨m, hmL, hxm, hmax⟩ := th9 hLat hC hFfilt.1 hFfilt.2.2.1 hFopen hx hxnotF
  have hnym : ¬ y ≤[L] m := fun hym =>
    ((XBOOLE_0.def5 _ _ _).mp hmax.1).2 (hFfilt.2.2.1 y m hy hmL hyF hym)
  exact ⟨m, hmL, th13 hLat hmL hFfilt hmax, hxm, hnym⟩

/-! ### Order-generating sets (Def5, Th15–Th19) -/

/-- Mizar `WAYBEL_6:def 5`: `X` is order-generating in `L`. -/
def isOrderGenerating (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ L.carrier →
    YELLOW_0.exInfOf (WAYBEL_0.uparrowPt L x ∩ X) L ∧
    x = YELLOW_0.inf (WAYBEL_0.uparrowPt L x ∩ X) L

/-- Mizar `WAYBEL_6:15` (`Th15`, Compendium 3.9 (1-2)): in a complete lattice,
    `X` is order-generating iff every element is the infimum of a subset of `X`. -/
theorem th15 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {X : TarskiSet.{u}} (_hXsub : X ⊆ L.carrier) :
    isOrderGenerating L X ↔
      ∀ l, l ∈ L.carrier → ∃ Y, Y ⊆ X ∧ l = YELLOW_0.inf Y L := by
  have ha : ORDERS_2.isAntisymmetric L := hLat.2.2.2.2
  constructor
  · intro hog l hl
    exact ⟨WAYBEL_0.uparrowPt L l ∩ X, fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2, (hog l hl).2⟩
  · intro hex l hl
    obtain ⟨Y, hYX, hlinf⟩ := hex l hl
    let S := WAYBEL_0.uparrowPt L l ∩ X
    have hexS : YELLOW_0.exInfOf S L := (YELLOW_0.th17 hC ha S).2
    refine ⟨hexS, ?_⟩
    have hleS : LATTICE3.isLEThan L l S := fun b hbL hbS =>
      (WAYBEL_0.th18 hl hbL).mp ((XBOOLE_0.def4 _ _ _).mp hbS).1
    have hglb : ∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b S → b ≤[L] l := by
      intro b hbL hbS
      have hleY : LATTICE3.isLEThan L b Y := fun x hxL hxY => by
        have hlY : LATTICE3.isLEThan L l Y := ((YELLOW_0.th33 hC ha hl Y).mp hlinf).1
        have hlx : l ≤[L] x := hlY x hxL hxY
        have hxS : x ∈ S := (XBOOLE_0.def4 _ _ _).mpr ⟨(WAYBEL_0.th18 hl hxL).mpr hlx, hYX x hxY⟩
        exact hbS x hxL hxS
      exact ((YELLOW_0.th33 hC ha hl Y).mp hlinf).2 b hbL hleY
    exact (YELLOW_0.th33 hC ha hl S).mpr ⟨hleS, hglb⟩

/-- Mizar `WAYBEL_6:16` (Compendium 3.9 (1-3)): `X` is order-generating iff `L.carrier` is
    the only subset containing `X` and closed under arbitrary infima. -/
theorem th16 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {X : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) :
    isOrderGenerating L X ↔
      ∀ Y, Y ⊆ L.carrier → X ⊆ Y →
        (∀ Z, Z ⊆ Y → YELLOW_0.inf Z L ∈ Y) → L.carrier = Y := by
  have hP := hLat.2.2
  have hr : ORDERS_2.isReflexive L := hP.1
  have ht : ORDERS_2.isTransitive L := hP.2.1
  have ha : ORDERS_2.isAntisymmetric L := hP.2.2
  constructor
  · intro hog Y hYsub hXY hclosed
    apply XBOOLE_0.def10.mpr
    refine ⟨?_, hYsub⟩
    intro l hl
    have hsub : WAYBEL_0.uparrowPt L l ∩ X ⊆ Y := fun z hz =>
      hXY z ((XBOOLE_0.def4 _ _ _).mp hz).2
    rw [(hog l hl).2]
    exact hclosed _ hsub
  · intro hall
    let Y := Classical.choose (XBOOLE_0.sch_separation L.carrier
      (fun y => ∃ A, A ⊆ X ∧ y = YELLOW_0.inf A L))
    have hY : ∀ y, y ∈ Y ↔ y ∈ L.carrier ∧ ∃ A, A ⊆ X ∧ y = YELLOW_0.inf A L :=
      Classical.choose_spec (XBOOLE_0.sch_separation _ _)
    have hYsub : Y ⊆ L.carrier := fun _ hy => ((hY _).mp hy).1
    have hXY : X ⊆ Y := fun x hx => by
      have hxL : x ∈ L.carrier := hXsub x hx
      exact (hY x).mpr ⟨hxL, TARSKI.singleton x,
        fun z hz => ((TARSKI.def1 x z).mp hz) ▸ hx, (YELLOW_0.th39 hr ha hxL).2.symm⟩
    have hclosed : ∀ Z, Z ⊆ Y → YELLOW_0.inf Z L ∈ Y := by
      intro Z hZY
      let S := Classical.choose (XBOOLE_0.sch_separation X
        (fun a => ∃ A, A ⊆ X ∧ a ∈ A ∧ YELLOW_0.inf A L ∈ Z))
      have hS : ∀ a, a ∈ S ↔ a ∈ X ∧ ∃ A, A ⊆ X ∧ a ∈ A ∧ YELLOW_0.inf A L ∈ Z :=
        Classical.choose_spec (XBOOLE_0.sch_separation _ _)
      have hSX : S ⊆ X := fun _ ha' => ((hS _).mp ha').1
      have hexZ : YELLOW_0.exInfOf Z L := (YELLOW_0.th17 hC ha Z).2
      have hexS : YELLOW_0.exInfOf S L := (YELLOW_0.th17 hC ha S).2
      have hiZ : YELLOW_0.inf Z L ∈ L.carrier := (YELLOW_0.def10 hexZ).1
      have hiS : YELLOW_0.inf S L ∈ L.carrier := (YELLOW_0.def10 hexS).1
      have hle1 : YELLOW_0.inf Z L ≤[L] YELLOW_0.inf S L := by
        apply ((YELLOW_0.th33 hC ha hiS S).mp rfl).2 _ hiZ
        intro a haL haS
        obtain ⟨_, A, _, haA, hinfAZ⟩ := (hS a).mp haS
        have hexA : YELLOW_0.exInfOf A L := (YELLOW_0.th17 hC ha A).2
        have hiA : YELLOW_0.inf A L ∈ L.carrier := (YELLOW_0.def10 hexA).1
        have hZA : YELLOW_0.inf Z L ≤[L] YELLOW_0.inf A L :=
          ((YELLOW_0.th33 hC ha hiZ Z).mp rfl).1 _ hiA hinfAZ
        have hAa : YELLOW_0.inf A L ≤[L] a :=
          ((YELLOW_0.th33 hC ha hiA A).mp rfl).1 a haL haA
        exact ht _ _ _ hiZ hiA haL hZA hAa
      have hle2 : YELLOW_0.inf S L ≤[L] YELLOW_0.inf Z L := by
        apply ((YELLOW_0.th33 hC ha hiZ Z).mp rfl).2 _ hiS
        intro z _ hzZ
        obtain ⟨_, A, hAX, rfl⟩ := (hY z).mp (hZY z hzZ)
        have hAS : A ⊆ S := fun a haA =>
          (hS a).mpr ⟨hAX a haA, A, hAX, haA, hzZ⟩
        exact YELLOW_0.th35 hAS (YELLOW_0.th17 hC ha A).2 hexS
      have heq : YELLOW_0.inf Z L = YELLOW_0.inf S L := ha _ _ hiZ hiS hle1 hle2
      exact (hY _).mpr ⟨hiZ, S, hSX, heq⟩
    have hLY : L.carrier = Y := hall Y hYsub hXY hclosed
    refine (th15 hLat hC hXsub).mpr ?_
    intro l hl
    rw [hLY] at hl
    exact ((hY l).mp hl).2

/-- Mizar `WAYBEL_6:17` (`Th17`, Compendium 3.9 (1-4)): `X` is order-generating iff
    whenever `¬ l2 ≤ l1`, there is `p ∈ X` with `l1 ≤ p` and `¬ l2 ≤ p`. -/
theorem th17 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {X : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) :
    isOrderGenerating L X ↔
      ∀ l1 l2, l1 ∈ L.carrier → l2 ∈ L.carrier → ¬ l2 ≤[L] l1 →
        ∃ p, p ∈ L.carrier ∧ p ∈ X ∧ l1 ≤[L] p ∧ ¬ l2 ≤[L] p := by
  have ha : ORDERS_2.isAntisymmetric L := hLat.2.2.2.2
  constructor
  · intro hog l1 l2 hl1 hl2 hnot
    obtain ⟨P, hPX, hl1P⟩ := (th15 hLat hC hXsub).mp hog l1 hl1
    have hexp : ∃ p, p ∈ L.carrier ∧ p ∈ P ∧ ¬ l2 ≤[L] p :=
      Classical.byContradiction fun hall => by
        have hle : LATTICE3.isLEThan L l2 P := fun p hpL hpP =>
          Classical.byContradiction fun hnp => hall ⟨p, hpL, hpP, hnp⟩
        exact hnot (((YELLOW_0.th33 hC ha hl1 P).mp hl1P).2 l2 hl2 hle)
    obtain ⟨p, hpL, hpP, hnp⟩ := hexp
    exact ⟨p, hpL, hPX p hpP, ((YELLOW_0.th33 hC ha hl1 P).mp hl1P).1 p hpL hpP, hnp⟩
  · intro hsep l hl
    let S := WAYBEL_0.uparrowPt L l ∩ X
    have hexS : YELLOW_0.exInfOf S L := (YELLOW_0.th17 hC ha S).2
    refine ⟨hexS, ?_⟩
    let y := YELLOW_0.inf S L
    have hyL : y ∈ L.carrier := (YELLOW_0.def10 hexS).1
    have hleS : LATTICE3.isLEThan L l S := fun b hbL hbS =>
      (WAYBEL_0.th18 hl hbL).mp ((XBOOLE_0.def4 _ _ _).mp hbS).1
    have hly : l ≤[L] y := ((YELLOW_0.th33 hC ha hyL S).mp rfl).2 l hl hleS
    exact Classical.byContradiction fun hne => by
      have hnyl : ¬ y ≤[L] l := fun hyl => hne (ha l y hl hyL hly hyl)
      obtain ⟨p, hpL, hpX, hlp, hnyp⟩ := hsep l y hl hyL hnyl
      have hpS : p ∈ S := (XBOOLE_0.def4 _ _ _).mpr ⟨(WAYBEL_0.th18 hl hpL).mpr hlp, hpX⟩
      exact hnyp (((YELLOW_0.th33 hC ha hyL S).mp rfl).1 p hpL hpS)

/-- Mizar `WAYBEL_6:18` (`Th18`, Compendium 3.10): in a complete continuous lattice,
    `IRR L \ {Top L}` is order-generating. -/
theorem th18 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) :
    isOrderGenerating L (IRR L \ TARSKI.singleton (YELLOW_0.Top L)) := by
  have ha : ORDERS_2.isAntisymmetric L := hLat.2.2.2.2
  have hexTop : YELLOW_0.exSupOf L.carrier L := (YELLOW_0.th17 hC ha L.carrier).1
  have hub : YELLOW_0.isUpperBounded L :=
    ⟨YELLOW_0.sup L.carrier L, (YELLOW_0.def9 hexTop).1, (YELLOW_0.def9 hexTop).2.1⟩
  have hXsub : IRR L \ TARSKI.singleton (YELLOW_0.Top L) ⊆ L.carrier :=
    fun z hz => IRR_sub L z ((XBOOLE_0.def5 _ _ _).mp hz).1
  refine (th17 hLat hC hXsub).mpr ?_
  intro x y hx hy hnyx
  obtain ⟨p, hpL, hpirr, hxp, hnyp⟩ := th14 hLat hC hcont hx hy hnyx
  have hpne : p ≠ YELLOW_0.Top L := fun h => by
    subst h; exact hnyp (YELLOW_0.th45 hub ha hy)
  refine ⟨p, hpL, (XBOOLE_0.def5 _ _ _).mpr ⟨(mem_IRR L p).mpr ⟨hpL, hpirr⟩,
    fun h => hpne ((TARSKI.def1 _ _).mp h)⟩, hxp, hnyp⟩

/-- Mizar `WAYBEL_6:19`: any superset of an order-generating set is order-generating. -/
theorem th19 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {X Y : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) (hYsub : Y ⊆ L.carrier)
    (hXog : isOrderGenerating L X) (hXY : X ⊆ Y) :
    isOrderGenerating L Y := by
  refine (th17 hLat hC hYsub).mpr ?_
  intro l1 l2 hl1 hl2 hnot
  obtain ⟨p, hpL, hpX, hl1p, hnl2p⟩ := (th17 hLat hC hXsub).mp hXog l1 l2 hl1 hl2 hnot
  exact ⟨p, hpL, hXY p hpX, hl1p, hnl2p⟩

/-! ### Prime and co-prime elements (Def6–Def8, Th20–Th33) -/

/-- Mizar `WAYBEL_6:def 6`: `l` is prime in `L`. -/
def isPrime (L : RelStr.{u}) (l : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → LATTICE3.posetMeet L x y ≤[L] l → x ≤[L] l ∨ y ≤[L] l

/-- Mizar `WAYBEL_6:def 7`: `PRIME L`, the set of prime elements of `L`. -/
noncomputable def PRIME (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation L.carrier (fun x => isPrime L x))

theorem mem_PRIME (L : RelStr.{u}) (x : TarskiSet.{u}) :
    x ∈ PRIME L ↔ x ∈ L.carrier ∧ isPrime L x :=
  Classical.choose_spec (XBOOLE_0.sch_separation L.carrier (fun x => isPrime L x)) x

theorem PRIME_sub (L : RelStr.{u}) : PRIME L ⊆ L.carrier :=
  fun x hx => ((mem_PRIME L x).mp hx).1

/-- Mizar `WAYBEL_6:def 8`: `l` is co-prime in `L` (`l~ is prime` in `L~`). -/
def isCoPrime (L : RelStr.{u}) (l : TarskiSet.{u}) : Prop :=
  isPrime (YELLOW_7.opp L) l

/-- Mizar `WAYBEL_6:20` (`Th20`): `Top L` is prime. -/
theorem th20 {L : RelStr.{u}}
    (hub : YELLOW_0.isUpperBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    isPrime L (YELLOW_0.Top L) := by
  intro x _ hx _ _
  exact Or.inl (YELLOW_0.th45 hub ha hx)

/-- Mizar `WAYBEL_6:21`: `Bottom L` is co-prime. -/
theorem th21 {L : RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    isCoPrime L (YELLOW_0.Bottom L) := by
  have hub_opp : YELLOW_0.isUpperBounded (YELLOW_7.opp L) := by
    rcases hlb with ⟨b, hb, hble⟩
    exact ⟨b, hb, fun x hx _ => YELLOW_7.th2.1.mp (hble x hx hx)⟩
  have ha_opp : ORDERS_2.isAntisymmetric (YELLOW_7.opp L) :=
    fun x y hx hy hxy hyx => ha x y hx hy (YELLOW_7.th2.1.mpr hyx) (YELLOW_7.th2.1.mpr hxy)
  have htop : YELLOW_0.Top (YELLOW_7.opp L) = YELLOW_0.Bottom L := (YELLOW_7.th33 ha hlb).symm
  unfold isCoPrime
  rw [← htop]
  exact th20 hub_opp ha_opp

/-- Mizar `WAYBEL_6:22` (`Th22`): in a semilattice, `l` is prime iff for every finite
    non-empty subset `A`, `inf A ≤ l → ∃ a ∈ A, a ≤ l`. -/
theorem th22 {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hS : WAYBEL_0.isSemilattice L)
    {l : TarskiSet.{u}} (_hl : l ∈ L.carrier) :
    isPrime L l ↔
      ∀ A, FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) → A ⊆ L.carrier →
        YELLOW_0.inf A L ≤[L] l → ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ a ≤[L] l := by
  have hI : LATTICE3.withInfima L := hS.1
  have hP : ORDERS_2.isPoset L := hS.2
  have hr : ORDERS_2.isReflexive L := hP.1
  have ht : ORDERS_2.isTransitive L := hP.2.1
  have ha : ORDERS_2.isAntisymmetric L := hP.2.2
  constructor
  · intro hpr A hAfin hAne hAsub hle
    exact FINSET_1.sch_Finite (A := A)
      (fun B => B ≠ (∅ : TarskiSet.{u}) → YELLOW_0.inf B L ≤[L] l →
        ∃ a, a ∈ L.carrier ∧ a ∈ B ∧ a ≤[L] l) hAfin
      (fun h0 _ => (h0 rfl).elim)
      (fun a B haA hBA hih _ hleU => by
        have haL : a ∈ L.carrier := hAsub a haA
        have hBsub : B ⊆ L.carrier := fun z hz => hAsub z (hBA z hz)
        by_cases hB0 : B = (∅ : TarskiSet.{u})
        · subst hB0
          have hu : (∅ : TarskiSet.{u}) ∪ TARSKI.singleton a = TARSKI.singleton a := by
            apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def3]
            exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id, Or.inr⟩
          rw [hu] at hleU ⊢
          rw [(YELLOW_0.th39 hr ha haL).2] at hleU
          exact ⟨a, haL, (TARSKI.def1 a a).mpr rfl, hleU⟩
        · have hBfin : FINSET_1.isFinite B := FINSET_1.subset_isFinite hBA hAfin
          have hexB : YELLOW_0.exInfOf B L := (YELLOW_0.th55 hne hr ht ha).mp hI B hBfin hB0 hBsub
          have hexA : YELLOW_0.exInfOf (TARSKI.singleton a) L :=
            ((YELLOW_0.th31 ha haL (TARSKI.singleton a)).mpr
              ⟨fun c _ hc => (TARSKI.def1 a c).mp hc ▸ hr a haL,
               fun c _ hcb => hcb a haL ((TARSKI.def1 a a).mpr rfl)⟩).2
          have hinfA : YELLOW_0.inf (TARSKI.singleton a) L = a := (YELLOW_0.th39 hr ha haL).2
          have h4 := (YELLOW_2.th4 ha ht hI hexB hexA).2
          rw [hinfA] at h4
          rw [h4] at hleU
          have hBm : YELLOW_0.inf B L ∈ L.carrier := (YELLOW_0.def10 hexB).1
          rcases hpr (YELLOW_0.inf B L) a hBm haL hleU with hB | ha'
          · obtain ⟨b, hbL, hbB, hbl⟩ := hih hB0 hB
            exact ⟨b, hbL, (XBOOLE_0.def3 B (TARSKI.singleton a) b).mpr (Or.inl hbB), hbl⟩
          · exact ⟨a, haL, (XBOOLE_0.def3 B (TARSKI.singleton a) a).mpr
              (Or.inr ((TARSKI.def1 a a).mpr rfl)), ha'⟩)
      hAne hle
  · intro hall a b haL hbL hle
    have hfin : FINSET_1.isFinite (TARSKI.upair a b) := FINSET_1.upair_isFinite a b
    have hneab : TARSKI.upair a b ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      not_mem_empty a (h0 ▸ (TARSKI.def2 a b a).mpr (Or.inl rfl))
    have hsubab : TARSKI.upair a b ⊆ L.carrier := fun z hz => by
      rcases (TARSKI.def2 a b z).mp hz with rfl | rfl <;> assumption
    have hinfab : YELLOW_0.inf (TARSKI.upair a b) L = LATTICE3.posetMeet L a b :=
      (inf_upair_eq_posetMeet ha hI haL hbL).1
    obtain ⟨c, _, hc, hcl⟩ := hall (TARSKI.upair a b) hfin hneab hsubab (hinfab.symm ▸ hle)
    rcases (TARSKI.def2 a b c).mp hc with rfl | rfl
    · exact Or.inl hcl
    · exact Or.inr hcl

/-- Mizar `WAYBEL_6:23` (`Th23`): in a sup-semilattice, `x` is co-prime iff for every finite
    non-empty subset `A`, `x ≤ sup A → ∃ a ∈ A, x ≤ a`. -/
theorem th23 {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hSup : WAYBEL_0.isSupSemilattice L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isCoPrime L x ↔
      ∀ A, FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) → A ⊆ L.carrier →
        x ≤[L] YELLOW_0.sup A L → ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ x ≤[L] a := by
  have hP := hSup.2
  have hr := hP.1; have ht := hP.2.1; have ha := hP.2.2
  have hne_opp : ¬ STRUCT_0.isEmpty (YELLOW_7.opp L).toOneSorted := hne
  have hP_opp : ORDERS_2.isPoset (YELLOW_7.opp L) :=
    ⟨fun a ha' => YELLOW_7.th2.1.mp (hr a ha'),
     fun a b c ha' hb' hc' hab hbc => YELLOW_7.th2.1.mp (ht c b a hc' hb' ha' (YELLOW_7.th2.1.mpr hbc) (YELLOW_7.th2.1.mpr hab)),
     fun a b ha' hb' hab hba => ha a b ha' hb' (YELLOW_7.th2.1.mpr hba) (YELLOW_7.th2.1.mpr hab)⟩
  have hI_opp : LATTICE3.withInfima (YELLOW_7.opp L) := (YELLOW_7.reg_withSuprema_opp L).mp hSup.1
  have hS_opp : WAYBEL_0.isSemilattice (YELLOW_7.opp L) := ⟨hI_opp, hP_opp⟩
  constructor
  · intro hcp A hAfin hAne hAsub hle
    have hexA : YELLOW_0.exSupOf A L := (YELLOW_0.th54 hne hr ht ha).mp hSup.1 A hAfin hAne hAsub
    have hexInf : YELLOW_0.exInfOf A (YELLOW_7.opp L) := YELLOW_7.th10.mp hexA
    have hsup_eq : YELLOW_0.sup A L = YELLOW_0.inf A (YELLOW_7.opp L) := by
      have hs := YELLOW_0.def9 hexA
      refine ((YELLOW_0.th31 hP_opp.2.2 hs.1 A).mpr ⟨?_, ?_⟩).1
      · exact YELLOW_7.th8.2.mp hs.2.1
      · intro y hy hyA; exact YELLOW_7.th2.1.mp (hs.2.2.1 y hy (YELLOW_7.th8.2.mpr hyA))
    have hle_opp : YELLOW_0.inf A (YELLOW_7.opp L) ≤[YELLOW_7.opp L] x :=
      YELLOW_7.th2.1.mp (hsup_eq ▸ hle)
    obtain ⟨a, haL, haA, hax⟩ := (th22 hne_opp hS_opp hx).mp hcp A hAfin hAne hAsub hle_opp
    exact ⟨a, haL, haA, YELLOW_7.th2.1.mpr hax⟩
  · intro hall
    refine (th22 hne_opp hS_opp hx).mpr ?_
    intro A hAfin hAne hAsub hle_opp
    have hexA : YELLOW_0.exSupOf A L := (YELLOW_0.th54 hne hr ht ha).mp hSup.1 A hAfin hAne hAsub
    have hsup_eq : YELLOW_0.sup A L = YELLOW_0.inf A (YELLOW_7.opp L) := by
      have hs := YELLOW_0.def9 hexA
      refine ((YELLOW_0.th31 hP_opp.2.2 hs.1 A).mpr ⟨?_, ?_⟩).1
      · exact YELLOW_7.th8.2.mp hs.2.1
      · intro y hy hyA; exact YELLOW_7.th2.1.mp (hs.2.2.1 y hy (YELLOW_7.th8.2.mpr hyA))
    have hle : x ≤[L] YELLOW_0.sup A L := hsup_eq.symm ▸ YELLOW_7.th2.1.mpr hle_opp
    obtain ⟨a, haL, haA, hxa⟩ := hall A hAfin hAne hAsub hle
    exact ⟨a, haL, haA, YELLOW_7.th2.1.mp hxa⟩

/-- Mizar `WAYBEL_6:24` (`Th24`): every prime element of a lattice is irreducible. -/
theorem th24 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier) (hpr : isPrime L l) :
    isIrreducible L l := by
  have hP := hLat.2.2
  intro x y hx hy hlxy
  have hm := (YELLOW_0.th23 hP.2.2 hLat.1 hx hy hl).mp hlxy
  have hle : LATTICE3.posetMeet L x y ≤[L] l := hlxy ▸ hP.1 l hl
  rcases hpr x y hx hy hle with hxl | hyl
  · exact Or.inl (hP.2.2 x l hx hl hxl hm.1)
  · exact Or.inr (hP.2.2 y l hy hl hyl hm.2.1)

private theorem boolePoset_singleton_carrier (x : TarskiSet.{u}) :
    (YELLOW_1.BoolePoset (TARSKI.singleton x)).carrier =
      TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton x) := by
  rw [YELLOW_1.th4 (TARSKI.singleton x), (YELLOW_1.th1 _).1]
  exact ZFMISC_1.th24


/-- Mizar `WAYBEL_6:25` (`Th25`, Compendium 3.12 (1-2)): `l` is prime iff every function
    `f : L → BoolePoset {x}` with `f.p = ∅ ↔ p ≤ l` is meet- and join-preserving. -/
theorem th25 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier) :
    isPrime L l ↔
      ∀ x f, FUNCT_2.isFunctionOf f L.carrier (YELLOW_1.BoolePoset (TARSKI.singleton x)).carrier →
        (∀ p, p ∈ L.carrier → (FUNCT_1.apply f p = (∅ : TarskiSet.{u}) ↔ p ≤[L] l)) →
        WAYBEL_0.isMeetPreserving L (YELLOW_1.BoolePoset (TARSKI.singleton x)) f ∧
        WAYBEL_0.isJoinPreserving L (YELLOW_1.BoolePoset (TARSKI.singleton x)) f := by
  have hP := hLat.2.2
  constructor
  · intro hpr x f hf hfp
    let B := YELLOW_1.BoolePoset (TARSKI.singleton x)
    have hBLat : WAYBEL_0.isLATTICE B := (WAYBEL_1.BoolePoset_isBoolean (TARSKI.singleton x)).1
    have hBcar : B.carrier = TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton x) :=
      boolePoset_singleton_carrier x
    have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have hm0 : (∅ : TarskiSet.{u}) ∈ B.carrier := by rw [hBcar]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      rw [h0] at hm0; exact not_mem_empty _ hm0
    have hmem : ∀ z, z ∈ L.carrier → FUNCT_1.apply f z = (∅ : TarskiSet.{u}) ∨
        FUNCT_1.apply f z = TARSKI.singleton x := fun z hz =>
      (TARSKI.def2 _ _ _).mp (hBcar ▸ fun_apply_mem hf hBne hz)
    constructor
    · intro z y hz hy _
      have himg := fun_image_upair hf hBne hz hy
      have hfz : FUNCT_1.apply f z ∈ B.carrier := fun_apply_mem hf hBne hz
      have hfy : FUNCT_1.apply f y ∈ B.carrier := fun_apply_mem hf hBne hy
      have hBin := inf_upair_eq_posetMeet hBLat.2.2.2.2 hBLat.1 hfz hfy
      have hLin := inf_upair_eq_posetMeet hP.2.2 hLat.1 hz hy
      refine ⟨himg.symm ▸ hBin.2, ?_⟩
      rw [himg, hBin.1, hLin.1, (YELLOW_1.th17 hfz hfy).2]
      have hm := LATTICE3.posetMeet_spec hLat.1 hz hy
      rcases hmem z hz with hfz0 | hfz1 <;> rcases hmem y hy with hfy0 | hfy1
      · rw [hfz0, hfy0]
        have hle : LATTICE3.posetMeet L z y ≤[L] l :=
          hP.2.1 _ _ _ hm.1 hz hl hm.2.1 ((hfp z hz).mp hfz0)
        rw [(hfp _ hm.1).mpr hle]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      · rw [hfz0, hfy1]
        have hle : LATTICE3.posetMeet L z y ≤[L] l :=
          hP.2.1 _ _ _ hm.1 hz hl hm.2.1 ((hfp z hz).mp hfz0)
        rw [(hfp _ hm.1).mpr hle]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => (not_mem_empty a h).elim⟩
      · rw [hfz1, hfy0]
        have hle : LATTICE3.posetMeet L z y ≤[L] l :=
          hP.2.1 _ _ _ hm.1 hy hl hm.2.2.1 ((hfp y hy).mp hfy0)
        rw [(hfp _ hm.1).mpr hle]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def4]; exact ⟨fun h => h.2, fun h => (not_mem_empty a h).elim⟩
      · rw [hfz1, hfy1]
        have hnz : ¬ z ≤[L] l := fun h => by
          have h0 := (hfp z hz).mpr h; rw [hfz1] at h0
          exact not_mem_empty x (h0 ▸ (TARSKI.def1 x x).mpr rfl)
        have hny : ¬ y ≤[L] l := fun h => by
          have h0 := (hfp y hy).mpr h; rw [hfy1] at h0
          exact not_mem_empty x (h0 ▸ (TARSKI.def1 x x).mpr rfl)
        have hnzy : ¬ LATTICE3.posetMeet L z y ≤[L] l := fun h =>
          (hpr z y hz hy h).elim hnz hny
        have hfm1 : FUNCT_1.apply f (LATTICE3.posetMeet L z y) = TARSKI.singleton x :=
          (hmem _ hm.1).elim (fun h0 => (hnzy ((hfp _ hm.1).mp h0)).elim) id
        rw [hfm1]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def4]; exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    · intro z y hz hy _
      have himg := fun_image_upair hf hBne hz hy
      have hfz : FUNCT_1.apply f z ∈ B.carrier := fun_apply_mem hf hBne hz
      have hfy : FUNCT_1.apply f y ∈ B.carrier := fun_apply_mem hf hBne hy
      have hBsp := sup_upair_eq_posetJoin hBLat.2.2.2.2 hBLat.2.1 hfz hfy
      have hLsp := sup_upair_eq_posetJoin hP.2.2 hLat.2.1 hz hy
      refine ⟨himg.symm ▸ hBsp.2, ?_⟩
      rw [himg, hBsp.1, hLsp.1, (YELLOW_1.th17 hfz hfy).1]
      have hj := LATTICE3.posetJoin_spec hLat.2.1 hz hy
      rcases hmem z hz with hfz0 | hfz1 <;> rcases hmem y hy with hfy0 | hfy1
      · rw [hfz0, hfy0]
        have hle : LATTICE3.posetJoin L z y ≤[L] l :=
          hj.2.2.2 l hl ((hfp z hz).mp hfz0) ((hfp y hy).mp hfy0)
        rw [(hfp _ hj.1).mpr hle]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
      · rw [hfz0, hfy1]
        have hny : ¬ y ≤[L] l := fun h => by
          have h0 := (hfp y hy).mpr h; rw [hfy1] at h0
          exact not_mem_empty x (h0 ▸ (TARSKI.def1 x x).mpr rfl)
        have hnzy : ¬ LATTICE3.posetJoin L z y ≤[L] l := fun h =>
          hny (hP.2.1 y _ l hy hj.1 hl hj.2.2.1 h)
        have hfj1 : FUNCT_1.apply f (LATTICE3.posetJoin L z y) = TARSKI.singleton x :=
          (hmem _ hj.1).elim (fun h0 => (hnzy ((hfp _ hj.1).mp h0)).elim) id
        rw [hfj1]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h0 => (not_mem_empty a h0).elim) id, Or.inr⟩
      · rw [hfz1, hfy0]
        have hnz : ¬ z ≤[L] l := fun h => by
          have h0 := (hfp z hz).mpr h; rw [hfz1] at h0
          exact not_mem_empty x (h0 ▸ (TARSKI.def1 x x).mpr rfl)
        have hnzy : ¬ LATTICE3.posetJoin L z y ≤[L] l := fun h =>
          hnz (hP.2.1 z _ l hz hj.1 hl hj.2.1 h)
        have hfj1 : FUNCT_1.apply f (LATTICE3.posetJoin L z y) = TARSKI.singleton x :=
          (hmem _ hj.1).elim (fun h0 => (hnzy ((hfp _ hj.1).mp h0)).elim) id
        rw [hfj1]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id (fun h0 => (not_mem_empty a h0).elim), Or.inl⟩
      · rw [hfz1, hfy1]
        have hnz : ¬ z ≤[L] l := fun h => by
          have h0 := (hfp z hz).mpr h; rw [hfz1] at h0
          exact not_mem_empty x (h0 ▸ (TARSKI.def1 x x).mpr rfl)
        have hnzy : ¬ LATTICE3.posetJoin L z y ≤[L] l := fun h =>
          hnz (hP.2.1 z _ l hz hj.1 hl hj.2.1 h)
        have hfj1 : FUNCT_1.apply f (LATTICE3.posetJoin L z y) = TARSKI.singleton x :=
          (hmem _ hj.1).elim (fun h0 => (hnzy ((hfp _ hj.1).mp h0)).elim) id
        rw [hfj1]
        exact TARSKI.extensionality fun a => by
          rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim id id, Or.inl⟩
  · intro hall z y hz hy hle
    let B := YELLOW_1.BoolePoset (TARSKI.singleton (∅ : TarskiSet.{u}))
    have hBLat : WAYBEL_0.isLATTICE B :=
      (WAYBEL_1.BoolePoset_isBoolean (TARSKI.singleton (∅ : TarskiSet.{u}))).1
    have hBcar : B.carrier = TARSKI.upair (∅ : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) :=
      boolePoset_singleton_carrier (∅ : TarskiSet.{u})
    have hBne : B.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have hm0 : (∅ : TarskiSet.{u}) ∈ B.carrier := by rw [hBcar]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
      rw [h0] at hm0; exact not_mem_empty _ hm0
    let f := FUNCT_3.chi (L.carrier \ WAYBEL_0.downarrowPt L l) L.carrier
    have hf : FUNCT_2.isFunctionOf f L.carrier B.carrier := by
      rw [hBcar]
      exact FUNCT_3.chi_isFunctionOf (L.carrier \ WAYBEL_0.downarrowPt L l) L.carrier
    have hfp : ∀ p, p ∈ L.carrier → (FUNCT_1.apply f p = (∅ : TarskiSet.{u}) ↔ p ≤[L] l) := by
      intro p hp
      have hd := FUNCT_3.def3 (A := L.carrier \ WAYBEL_0.downarrowPt L l) (X := L.carrier) hp
      constructor
      · intro h0
        exact Classical.byContradiction fun hnp => by
          have hpA : p ∈ L.carrier \ WAYBEL_0.downarrowPt L l :=
            (XBOOLE_0.def5 _ _ _).mpr ⟨hp, fun h => hnp ((WAYBEL_0.th17 hl hp).mp h)⟩
          have h1 := hd.1 hpA
          rw [h0] at h1
          exact FUNCT_3.one_ne_empty h1.symm
      · intro hpl
        have hpA : p ∉ L.carrier \ WAYBEL_0.downarrowPt L l := fun h =>
          ((XBOOLE_0.def5 _ _ _).mp h).2 ((WAYBEL_0.th17 hl hp).mpr hpl)
        exact hd.2 hpA
    have hmp := (hall (∅ : TarskiSet.{u}) f hf hfp).1 z y hz hy
    have hLin := inf_upair_eq_posetMeet hP.2.2 hLat.1 hz hy
    have hfz : FUNCT_1.apply f z ∈ B.carrier := fun_apply_mem hf hBne hz
    have hfy : FUNCT_1.apply f y ∈ B.carrier := fun_apply_mem hf hBne hy
    have hBin := inf_upair_eq_posetMeet hBLat.2.2.2.2 hBLat.1 hfz hfy
    have heq := (hmp hLin.2).2
    rw [fun_image_upair hf hBne hz hy, hBin.1, hLin.1, (YELLOW_1.th17 hfz hfy).2] at heq
    have hm := LATTICE3.posetMeet_spec hLat.1 hz hy
    have h0 : FUNCT_1.apply f z ∩ FUNCT_1.apply f y = (∅ : TarskiSet.{u}) :=
      heq.trans ((hfp _ hm.1).mpr hle)
    exact Classical.byContradiction fun hnot => by
      have hnz : FUNCT_1.apply f z ≠ (∅ : TarskiSet.{u}) := fun h => hnot (Or.inl ((hfp z hz).mp h))
      have hny : FUNCT_1.apply f y ≠ (∅ : TarskiSet.{u}) := fun h => hnot (Or.inr ((hfp y hy).mp h))
      have hfz1 : FUNCT_1.apply f z = TARSKI.singleton (∅ : TarskiSet.{u}) :=
        ((TARSKI.def2 _ _ _).mp (hBcar ▸ hfz)).elim (fun h => (hnz h).elim) id
      have hfy1 : FUNCT_1.apply f y = TARSKI.singleton (∅ : TarskiSet.{u}) :=
        ((TARSKI.def2 _ _ _).mp (hBcar ▸ hfy)).elim (fun h => (hny h).elim) id
      rw [hfz1, hfy1] at h0
      have hmem0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) ∩ TARSKI.singleton (∅ : TarskiSet.{u}) :=
        (XBOOLE_0.def4 _ _ _).mpr ⟨(TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl⟩
      rw [h0] at hmem0
      exact not_mem_empty _ hmem0

/-- Mizar `WAYBEL_6:26` (`Th26`, Compendium 3.12 (1-3)): for `l ≠ Top L` in an upper-bounded
    lattice, `l` is prime iff `(↓l)'` is a filter of `L`. -/
theorem th26 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hub : YELLOW_0.isUpperBounded L)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier) (hneTop : l ≠ YELLOW_0.Top L) :
    isPrime L l ↔ WAYBEL_0.isFilter L (L.carrier \ WAYBEL_0.downarrowPt L l) := by
  have hP := hLat.2.2
  let X := L.carrier \ WAYBEL_0.downarrowPt L l
  constructor
  · intro hpr
    have hsub : X ⊆ L.carrier := fun _ hx => ((XBOOLE_0.def5 _ _ _).mp hx).1
    have htop : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hub hP.2.2).1).1
    have htopX : YELLOW_0.Top L ∈ X := (XBOOLE_0.def5 _ _ _).mpr ⟨htop, fun h => by
      have htle : YELLOW_0.Top L ≤[L] l := (WAYBEL_0.th17 hl htop).mp h
      exact hneTop (hP.2.2 l _ hl htop (YELLOW_0.th45 hub hP.2.2 hl) htle)⟩
    have hneX : X ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ htopX)
    have hup : WAYBEL_0.isUpper L X := fun x y hx hy hxX hxy =>
      (XBOOLE_0.def5 _ _ _).mpr ⟨hy, fun hyl =>
        ((XBOOLE_0.def5 _ _ _).mp hxX).2 ((WAYBEL_0.th17 hl hx).mpr
          (hP.2.1 x y l hx hy hl hxy ((WAYBEL_0.th17 hl hy).mp hyl)))⟩
    have hfilt : WAYBEL_0.isFiltered L X := fun x y hx hy hxX hyX => by
      have hnx : ¬ x ≤[L] l := fun h => ((XBOOLE_0.def5 _ _ _).mp hxX).2 ((WAYBEL_0.th17 hl hx).mpr h)
      have hny : ¬ y ≤[L] l := fun h => ((XBOOLE_0.def5 _ _ _).mp hyX).2 ((WAYBEL_0.th17 hl hy).mpr h)
      have hm := LATTICE3.posetMeet_spec hLat.1 hx hy
      have hmX : LATTICE3.posetMeet L x y ∈ X :=
        (XBOOLE_0.def5 _ _ _).mpr ⟨hm.1, fun h =>
          (hpr x y hx hy ((WAYBEL_0.th17 hl hm.1).mp h)).elim hnx hny⟩
      exact ⟨LATTICE3.posetMeet L x y, hm.1, hmX, hm.2.1, hm.2.2.1⟩
    exact ⟨hsub, hneX, hup, hfilt⟩
  · intro hF x y hx hy hle
    exact Classical.byContradiction fun hnot => by
      have hxX : x ∈ X := (XBOOLE_0.def5 _ _ _).mpr ⟨hx, fun h => hnot (Or.inl ((WAYBEL_0.th17 hl hx).mp h))⟩
      have hyX : y ∈ X := (XBOOLE_0.def5 _ _ _).mpr ⟨hy, fun h => hnot (Or.inr ((WAYBEL_0.th17 hl hy).mp h))⟩
      obtain ⟨z, hzL, hzX, hzx, hzy⟩ := hF.2.2.2 x y hx hy hxX hyX
      have hm := LATTICE3.posetMeet_spec hLat.1 hx hy
      have hzl : z ≤[L] l := hP.2.1 z _ l hzL hm.1 hl (hm.2.2.2 z hzL hzx hzy) hle
      have hlX : l ∈ X := hF.2.2.1 z l hzL hl hzX hzl
      exact ((XBOOLE_0.def5 _ _ _).mp hlX).2 ((WAYBEL_0.th17 hl hl).mpr (hP.1 l hl))

/-- Mizar `WAYBEL_6:27` (`Th27`, Compendium 3.12 (1-4)): in a distributive lattice,
    `l` is prime iff `l` is irreducible. -/
theorem th27 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hdist : WAYBEL_1.isDistributive L)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier) :
    isPrime L l ↔ isIrreducible L l := by
  have hP := hLat.2.2
  refine ⟨th24 hLat hl, fun hirr x y hx hy hle => ?_⟩
  have hm := LATTICE3.posetMeet_spec hLat.1 hx hy
  have hjx := LATTICE3.posetJoin_spec hLat.2.1 hl hx
  have hjy := LATTICE3.posetJoin_spec hLat.2.1 hl hy
  have heq1 : l = LATTICE3.posetJoin L l (LATTICE3.posetMeet L x y) :=
    (YELLOW_0.th24 hP.2.2 hP.1 hLat.2.1 hl hm.1).mpr hle
  have heq2 : LATTICE3.posetJoin L l (LATTICE3.posetMeet L x y) =
      LATTICE3.posetMeet L (LATTICE3.posetJoin L l x) (LATTICE3.posetJoin L l y) :=
    (WAYBEL_1.th5 hLat).mp hdist l x y hl hx hy
  rcases hirr _ _ hjx.1 hjy.1 (heq1.trans heq2) with h1 | h2
  · exact Or.inl ((YELLOW_0.th24 hP.2.2 hP.1 hLat.2.1 hl hx).mp h1.symm)
  · exact Or.inr ((YELLOW_0.th24 hP.2.2 hP.1 hLat.2.1 hl hy).mp h2.symm)

/-- Mizar `WAYBEL_6:28` (`Th28`): in a distributive lattice, `PRIME L = IRR L`. -/
theorem th28 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hdist : WAYBEL_1.isDistributive L) :
    PRIME L = IRR L := by
  apply TARSKI.extensionality; intro x
  rw [mem_PRIME, mem_IRR]
  exact ⟨fun ⟨hx, hpr⟩ => ⟨hx, (th27 hLat hdist hx).mp hpr⟩,
         fun ⟨hx, hirr⟩ => ⟨hx, (th27 hLat hdist hx).mpr hirr⟩⟩

/-- Mizar `WAYBEL_6:29` (Compendium 3.12 (1-5)): in a Boolean lattice, for `l ≠ Top L`,
    `l` is prime iff `l` is a co-atom (`∀ x, l < x → x = Top L`). -/
theorem th29 {L : RelStr.{u}}
    (hB : WAYBEL_1.isBoolean L)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier) (hneTop : l ≠ YELLOW_0.Top L) :
    isPrime L l ↔ ∀ x, x ∈ L.carrier → ORDERS_2.lt L l x → x = YELLOW_0.Top L := by
  have hLat := hB.1
  have hP := hLat.2.2
  have hlb := hB.2.1.1
  have hub := hB.2.1.2
  have hdist := hB.2.2.1
  have hcomp := hB.2.2.2
  constructor
  · intro hpr x hx hlx
    obtain ⟨y, hy, hxy_join, hxy_meet⟩ := hcomp x hx
    have hle : LATTICE3.posetMeet L x y ≤[L] l := hxy_meet.symm ▸ YELLOW_0.th44 hlb hP.2.2 hl
    have hyl : y ≤[L] l := (hpr x y hx hy hle).elim
      (fun hxl => (hlx.2 (hP.2.2 l x hl hx hlx.1 hxl)).elim) id
    have hyx : y ≤[L] x := hP.2.1 y l x hy hl hx hyl hlx.1
    have htop_eq : LATTICE3.posetJoin L x y = x :=
      ((YELLOW_0.th24 hP.2.2 hP.1 hLat.2.1 hx hy).mpr hyx).symm
    exact htop_eq.symm.trans hxy_join
  · intro hcoat x y hx hy hle
    exact Classical.byContradiction fun hnot => by
      have hnx : ¬ x ≤[L] l := fun h => hnot (Or.inl h)
      have hny : ¬ y ≤[L] l := fun h => hnot (Or.inr h)
      have hm := LATTICE3.posetMeet_spec hLat.1 hx hy
      have hjx := LATTICE3.posetJoin_spec hLat.2.1 hl hx
      have hjy := LATTICE3.posetJoin_spec hLat.2.1 hl hy
      have heq : l = LATTICE3.posetMeet L (LATTICE3.posetJoin L l x) (LATTICE3.posetJoin L l y) :=
        ((YELLOW_0.th24 hP.2.2 hP.1 hLat.2.1 hl hm.1).mpr hle).trans
          ((WAYBEL_1.th5 hLat).mp hdist l x y hl hx hy)
      have hlx_ne : l ≠ LATTICE3.posetJoin L l x := fun h =>
        hnx ((YELLOW_0.th24 hP.2.2 hP.1 hLat.2.1 hl hx).mp h)
      have hly_ne : l ≠ LATTICE3.posetJoin L l y := fun h =>
        hny ((YELLOW_0.th24 hP.2.2 hP.1 hLat.2.1 hl hy).mp h)
      have htx : LATTICE3.posetJoin L l x = YELLOW_0.Top L := hcoat _ hjx.1 ⟨hjx.2.1, hlx_ne⟩
      have hty : LATTICE3.posetJoin L l y = YELLOW_0.Top L := hcoat _ hjy.1 ⟨hjy.2.1, hly_ne⟩
      rw [htx, hty] at heq
      have htop : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hub hP.2.2).1).1
      have hidem : LATTICE3.posetMeet L (YELLOW_0.Top L) (YELLOW_0.Top L) = YELLOW_0.Top L :=
        ((YELLOW_0.th25 hP.2.2 hP.1 hLat.1 htop htop).mpr (hP.1 _ htop)).symm
      exact hneTop (heq.trans hidem)

/-- Mizar `WAYBEL_6:30` (Compendium 3.12 (1-6)): in a complete continuous distributive lattice,
    for `l ≠ Top L`, `l` is prime iff `∃` open filter `F` with `l` maximal in `F'`. -/
theorem th30 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) (hdist : WAYBEL_1.isDistributive L)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier) (hneTop : l ≠ YELLOW_0.Top L) :
    isPrime L l ↔ ∃ F, WAYBEL_0.isFilter L F ∧ isOpen L F ∧ WAYBEL_4.isMaximalIn L (L.carrier \ F) l := by
  have hP := hLat.2.2
  have hexTop : YELLOW_0.exSupOf L.carrier L := (YELLOW_0.th17 hC hP.2.2 L.carrier).1
  have hub : YELLOW_0.isUpperBounded L :=
    ⟨YELLOW_0.sup L.carrier L, (YELLOW_0.def9 hexTop).1, (YELLOW_0.def9 hexTop).2.1⟩
  constructor
  · intro hpr
    let F := L.carrier \ WAYBEL_0.downarrowPt L l
    have hF : WAYBEL_0.isFilter L F := (th26 hLat hub hl hneTop).mp hpr
    have hS : WAYBEL_0.isSemilattice L := ⟨hLat.1, hP⟩
    have hopen : isOpen L F := fun x hx hxF => by
      have hnx : ¬ x ≤[L] l := fun h => ((XBOOLE_0.def5 _ _ _).mp hxF).2 ((WAYBEL_0.th17 hl hx).mpr h)
      obtain ⟨y, hyL, hyx, hnyl⟩ := (WAYBEL_3.th24 hS hcont.2.1 hcont.1).mp hcont.2.2 x l hx hl hnx
      exact ⟨y, hyL, (XBOOLE_0.def5 _ _ _).mpr ⟨hyL, fun h => hnyl ((WAYBEL_0.th17 hl hyL).mp h)⟩, hyx⟩
    have hlnotF : l ∉ F := fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 ((WAYBEL_0.th17 hl hl).mpr (hP.1 l hl))
    have hmax : WAYBEL_4.isMaximalIn L (L.carrier \ F) l := by
      refine ⟨(XBOOLE_0.def5 _ _ _).mpr ⟨hl, hlnotF⟩, fun ⟨y, hyC, hne, hly⟩ => ?_⟩
      have ⟨hyL, hynotF⟩ := (XBOOLE_0.def5 _ _ _).mp hyC
      have hyl : y ≤[L] l := Classical.byContradiction fun hn =>
        hynotF ((XBOOLE_0.def5 _ _ _).mpr ⟨hyL, fun h => hn ((WAYBEL_0.th17 hl hyL).mp h)⟩)
      exact hne (hP.2.2 y l hyL hl hyl hly)
    exact ⟨F, hF, hopen, hmax⟩
  · rintro ⟨F, hF, _, hmax⟩
    exact (th27 hLat hdist hl).mpr (th13 hLat hl hF hmax)

/-- Mizar `WAYBEL_6:31` (`Th31`): `chi(X, L.carrier)` is a function from `L` to `BoolePoset {∅}`. -/
theorem th31 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (FUNCT_3.chi X L.carrier) L.carrier
      (YELLOW_1.BoolePoset (TARSKI.singleton (∅ : TarskiSet.{u}))).carrier := by
  rw [boolePoset_singleton_carrier (∅ : TarskiSet.{u})]
  exact FUNCT_3.chi_isFunctionOf X L.carrier

/-- Mizar `WAYBEL_6:32` (`Th32`): `chi((↓p)', L.carrier).x = ∅ ↔ x ≤ p`. -/
theorem th32 {L : RelStr.{u}} {p x : TarskiSet.{u}} (hp : p ∈ L.carrier) (hx : x ∈ L.carrier) :
    FUNCT_1.apply (FUNCT_3.chi (L.carrier \ WAYBEL_0.downarrowPt L p) L.carrier) x = (∅ : TarskiSet.{u}) ↔
      x ≤[L] p := by
  have hd := FUNCT_3.def3 (A := L.carrier \ WAYBEL_0.downarrowPt L p) (X := L.carrier) hx
  constructor
  · intro h0
    exact Classical.byContradiction fun hnp => by
      have hxA : x ∈ L.carrier \ WAYBEL_0.downarrowPt L p :=
        (XBOOLE_0.def5 _ _ _).mpr ⟨hx, fun h => hnp ((WAYBEL_0.th17 hp hx).mp h)⟩
      have h1 := hd.1 hxA
      rw [h0] at h1
      exact FUNCT_3.one_ne_empty h1.symm
  · intro hxp
    have hxA : x ∉ L.carrier \ WAYBEL_0.downarrowPt L p := fun h =>
      ((XBOOLE_0.def5 _ _ _).mp h).2 ((WAYBEL_0.th17 hp hx).mpr hxp)
    exact hd.2 hxA

/-- Mizar `WAYBEL_6:33` (`Th33`): for a prime element `p`, `chi((↓p)', L.carrier)` is
    meet-preserving and join-preserving. -/
theorem th33 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hpr : isPrime L p) :
    WAYBEL_0.isMeetPreserving L (YELLOW_1.BoolePoset (TARSKI.singleton (∅ : TarskiSet.{u})))
      (FUNCT_3.chi (L.carrier \ WAYBEL_0.downarrowPt L p) L.carrier) ∧
    WAYBEL_0.isJoinPreserving L (YELLOW_1.BoolePoset (TARSKI.singleton (∅ : TarskiSet.{u})))
      (FUNCT_3.chi (L.carrier \ WAYBEL_0.downarrowPt L p) L.carrier) :=
  (th25 hLat hp).mp hpr (∅ : TarskiSet.{u}) _ (th31 L _) (fun _ hx => th32 hp hx)

/-! ### Main characterization theorems (Th34–Th39, Compendium 3.13–3.15) -/

private theorem boolePoset_complete (X : TarskiSet.{u}) :
    LATTICE3.isCompletePoset (YELLOW_1.BoolePoset X) := by
  intro Y
  have hcar : (YELLOW_1.BoolePoset X).carrier = ZFMISC_1.bool X := by
    rw [YELLOW_1.th4 X, (YELLOW_1.th1 _).1]
  have hne_bool : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X ∅).mpr (fun _ h => (not_mem_empty _ h).elim)
    rw [h0] at hm; exact not_mem_empty _ hm
  let U := TARSKI.union (Y ∩ ZFMISC_1.bool X)
  have hUX : U ⊆ X := fun z hz => by
    obtain ⟨A, hzA, hAY⟩ := (TARSKI.def4 _ z).mp hz
    exact ((ZFMISC_1.def1 X A).mp ((XBOOLE_0.def4 _ _ _).mp hAY).2) z hzA
  have hUmem : U ∈ (YELLOW_1.BoolePoset X).carrier := by
    rw [hcar]; exact (ZFMISC_1.def1 X U).mpr hUX
  refine ⟨U, hUmem, ?_, ?_⟩
  · intro b hb hbY
    rw [YELLOW_1.th4 X]; refine (YELLOW_1.th3 hne_bool (hcar ▸ hb) (hcar ▸ hUmem)).mpr ?_
    intro z hz
    exact (TARSKI.def4 _ z).mpr ⟨b, hz, (XBOOLE_0.def4 _ _ _).mpr ⟨hbY, hcar ▸ hb⟩⟩
  · intro c hc hcY
    rw [YELLOW_1.th4 X]; refine (YELLOW_1.th3 hne_bool (hcar ▸ hUmem) (hcar ▸ hc)).mpr ?_
    intro z hz
    obtain ⟨A, hzA, hAY⟩ := (TARSKI.def4 _ z).mp hz
    have ⟨hA_in_Y, hAb⟩ := (XBOOLE_0.def4 _ _ _).mp hAY
    have hAc : A ≤[YELLOW_1.BoolePoset X] c := hcY A (hcar.symm ▸ hAb) hA_in_Y
    rw [YELLOW_1.th4 X] at hAc
    exact ((YELLOW_1.th3 hne_bool hAb (hcar ▸ hc)).mp hAc) z hzA

/-- Mizar `WAYBEL_6:34` (`Th34`, Compendium 3.13): in a complete lattice, if `PRIME L` is
    order-generating, then `L` is distributive and meet-continuous. -/
theorem th34 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hP_og : isOrderGenerating L (PRIME L)) :
    WAYBEL_1.isDistributive L ∧ WAYBEL_2.isMeetContinuous L := by
  have hP := hLat.2.2
  let P := PRIME L
  let B := YELLOW_1.BoolePoset P
  have hBbool : WAYBEL_1.isBoolean B := WAYBEL_1.BoolePoset_isBoolean P
  have hBLat : WAYBEL_0.isLATTICE B := hBbool.1
  have hBC : LATTICE3.isCompletePoset B := boolePoset_complete P
  have hBcar : B.carrier = ZFMISC_1.bool P := by dsimp only [B]; rw [YELLOW_1.th4 P, (YELLOW_1.th1 _).1]
  have hBne_car : B.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : (∅ : TarskiSet.{u}) ∈ B.carrier := by
      rw [hBcar]; exact (ZFMISC_1.def1 P ∅).mpr (fun _ h => (not_mem_empty _ h).elim)
    rw [h0] at hm; exact not_mem_empty _ hm
  have hBne_bool : ZFMISC_1.bool P ≠ (∅ : TarskiSet.{u}) := hBcar ▸ hBne_car
  have hBne : ¬ STRUCT_0.isEmpty B.toOneSorted := hBne_car
  have hBmc : WAYBEL_2.isMeetContinuous B :=
    ((WAYBEL_2.th56 hBne hBLat.2.2 hBC).mp (WAYBEL_1.Boolean_isHeyting hBbool)).1
  -- Embedding F(x) = {p ∈ PRIME L | ¬ x ≤ p} : L → BoolePoset (PRIME L)
  let Fx : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    Classical.choose (XBOOLE_0.sch_separation P (fun p => ¬ x ≤[L] p))
  have hFx : ∀ x p, p ∈ Fx x ↔ p ∈ P ∧ ¬ x ≤[L] p :=
    fun x => Classical.choose_spec (XBOOLE_0.sch_separation P (fun p => ¬ x ≤[L] p))
  have hFx_mem : ∀ x, Fx x ∈ B.carrier := fun x => by
    rw [hBcar]; exact (ZFMISC_1.def1 P _).mpr (fun p hp => ((hFx x p).mp hp).1)
  let F := Classical.choose (FUNCT_1.sch_Lambda L.carrier Fx)
  have hFspec := Classical.choose_spec (FUNCT_1.sch_Lambda L.carrier Fx)
  have hFfun : FUNCT_1.isFunction F := hFspec.1
  have hFdom : RELAT_1.dom F = L.carrier := hFspec.2.1
  have hFval : ∀ x, x ∈ L.carrier → FUNCT_1.apply F x = Fx x := hFspec.2.2
  have hFrng : RELAT_1.rng F ⊆ B.carrier := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := (FUNCT_1.def3 hFfun.2).mp hy
    rw [hyx, hFval x (hFdom ▸ hx)]; exact hFx_mem x
  have hF : FUNCT_2.isFunctionOf F L.carrier B.carrier := by
    have h := FUNCT_2.th2 hFfun hFrng; rwa [hFdom] at h
  have hFmp : WAYBEL_0.isMeetPreserving L B F := by
    refine (th1 ⟨hLat.1, hP⟩ ⟨hBLat.1, hBLat.2.2⟩ hBne_car hF).mpr ?_
    intro x y hx hy
    have hm := LATTICE3.posetMeet_spec hLat.1 hx hy
    rw [hFval _ hm.1, hFval x hx, hFval y hy, (YELLOW_1.th17 (hFx_mem x) (hFx_mem y)).2]
    apply TARSKI.extensionality; intro p
    rw [XBOOLE_0.def4, hFx, hFx, hFx]
    constructor
    · rintro ⟨hpP, hnm⟩
      have hpr := ((mem_PRIME L p).mp hpP).2
      have hpL := ((mem_PRIME L p).mp hpP).1
      exact ⟨⟨hpP, fun hxp => hnm (hP.2.1 _ x p hm.1 hx hpL hm.2.1 hxp)⟩,
             ⟨hpP, fun hyp => hnm (hP.2.1 _ y p hm.1 hy hpL hm.2.2.1 hyp)⟩⟩
    · rintro ⟨⟨hpP, hnx⟩, ⟨_, hny⟩⟩
      have hpr := ((mem_PRIME L p).mp hpP).2
      exact ⟨hpP, fun hmle => (hpr x y hx hy hmle).elim hnx hny⟩
  have hFsp : WAYBEL_0.isSupsPreserving L B F := by
    intro X hXsub hexX
    have hexImg : YELLOW_0.exSupOf (RELAT_1.image F X) B := (YELLOW_0.th17 hBC hBLat.2.2.2.2 _).1
    refine ⟨hexImg, ?_⟩
    have hsX := YELLOW_0.def9 hexX
    have hFX_mem : FUNCT_1.apply F (YELLOW_0.sup X L) ∈ B.carrier := fun_apply_mem hF hBne_car hsX.1
    refine ((YELLOW_0.th30 hBLat.2.2.2.2 hFX_mem (RELAT_1.image F X)).mpr ⟨?_, ?_⟩).1.symm
    · intro b hb hbImg
      obtain ⟨x, hp, hxX⟩ := (RELAT_1.def13 F X b).mp hbImg
      have hxL : x ∈ L.carrier := hXsub x hxX
      have hbx : b = Fx x := (((FUNCT_1.th1 hFfun.2).mp hp).2).trans (hFval x hxL)
      dsimp only [B]; rw [YELLOW_1.th4 P]; refine (YELLOW_1.th3 hBne_bool (hBcar ▸ hb) (hBcar ▸ hFX_mem)).mpr ?_
      intro p hpB
      rw [hbx, hFx] at hpB; rw [hFval _ hsX.1, hFx]
      exact ⟨hpB.1, fun hsup_p => hpB.2 (hP.2.1 x _ p hxL hsX.1 (((mem_PRIME L p).mp hpB.1).1) (hsX.2.1 x hxL hxX) hsup_p)⟩
    · intro c hc hcImg
      dsimp only [B]; rw [YELLOW_1.th4 P]; refine (YELLOW_1.th3 hBne_bool (hBcar ▸ hFX_mem) (hBcar ▸ hc)).mpr ?_
      intro p hpSup
      rw [hFval _ hsX.1, hFx] at hpSup
      have hpL := ((mem_PRIME L p).mp hpSup.1).1
      have hex_x : ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ ¬ x ≤[L] p :=
        Classical.byContradiction fun hno => by
          have hle : LATTICE3.isSetLEThan L X p := fun x hxL hxX =>
            Classical.byContradiction fun hn => hno ⟨x, hxL, hxX, hn⟩
          exact hpSup.2 (hsX.2.2.1 p hpL hle)
      obtain ⟨x, hxL, hxX, hnxp⟩ := hex_x
      have hFxImg : Fx x ∈ RELAT_1.image F X :=
        (RELAT_1.def13 F X (Fx x)).mpr ⟨x, (FUNCT_1.th1 hFfun.2).mpr ⟨hFdom.symm ▸ hxL, (hFval x hxL).symm⟩, hxX⟩
      have hFxc : Fx x ≤[B] c := hcImg (Fx x) (hFx_mem x) hFxImg
      dsimp only [B] at hFxc; rw [YELLOW_1.th4 P] at hFxc
      exact ((YELLOW_1.th3 hBne_bool (hBcar ▸ hFx_mem x) (hBcar ▸ hc)).mp hFxc) p ((hFx x p).mpr ⟨hpSup.1, hnxp⟩)
  have hFjp : WAYBEL_0.isJoinPreserving L B F := fun x y hx hy =>
    hFsp (TARSKI.upair x y) (fun z hz => ((TARSKI.def2 x y z).mp hz).elim (· ▸ hx) (· ▸ hy))
  have hFoto : FUNCT_1.isOneToOne F := by
    intro x y hxD hyD hFeq
    have hxL : x ∈ L.carrier := hFdom ▸ hxD
    have hyL : y ∈ L.carrier := hFdom ▸ hyD
    rw [hFval x hxL, hFval y hyL] at hFeq
    have hxy : x ≤[L] y := Classical.byContradiction fun hn => by
      obtain ⟨p, _, hpP, hyp, hnxp⟩ := (th17 hLat hC (PRIME_sub L)).mp hP_og y x hyL hxL hn
      have hpFx : p ∈ Fx x := (hFx x p).mpr ⟨hpP, hnxp⟩
      rw [hFeq] at hpFx
      exact ((hFx y p).mp hpFx).2 hyp
    have hyx : y ≤[L] x := Classical.byContradiction fun hn => by
      obtain ⟨p, _, hpP, hxp, hnyp⟩ := (th17 hLat hC (PRIME_sub L)).mp hP_og x y hxL hyL hn
      have hpFy : p ∈ Fx y := (hFx y p).mpr ⟨hpP, hnyp⟩
      rw [← hFeq] at hpFy
      exact ((hFx x p).mp hpFy).2 hxp
    exact hP.2.2 x y hxL hyL hxy hyx
  exact ⟨th3 hLat hBLat hBne_car hBbool.2.2.1 hF hFmp hFjp hFoto,
         th4 hLat hBLat hC hBC hBne_car hBmc hF hFsp hFmp hFoto⟩

/-- Mizar `WAYBEL_6:35` (`Th35`, Compendium 3.14 (1-3)): in a complete continuous lattice,
    `L` is distributive iff `PRIME L` is order-generating. -/
theorem th35 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL_1.isDistributive L ↔ isOrderGenerating L (PRIME L) := by
  constructor
  · intro hdist
    have hsub1 : IRR L \ TARSKI.singleton (YELLOW_0.Top L) ⊆ L.carrier :=
      fun z hz => IRR_sub L z ((XBOOLE_0.def5 _ _ _).mp hz).1
    have hsub2 : IRR L \ TARSKI.singleton (YELLOW_0.Top L) ⊆ PRIME L := by
      rw [th28 hLat hdist]
      exact fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1
    exact th19 hLat hC hsub1 (PRIME_sub L) (th18 hLat hC hcont) hsub2
  · intro hog
    exact (th34 hLat hC hog).1

/-- Mizar `WAYBEL_6:36` (Compendium 3.14 (1-2)): in a complete continuous lattice,
    `L` is distributive iff `L` is Heyting. -/
theorem th36 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL_1.isDistributive L ↔ WAYBEL_1.isHeyting L := by
  constructor
  · intro hdist
    have hog := (th35 hLat hC hcont).mp hdist
    have ⟨hd, hmc⟩ := th34 hLat hC hog
    exact (WAYBEL_2.th56 hLne hLat.2.2 hC).mpr ⟨hmc, hd⟩
  · intro hHeyt
    exact ((WAYBEL_2.th56 hLne hLat.2.2 hC).mp hHeyt).2

/-- Mizar `WAYBEL_6:37` (`Th37`): in a complete continuous lattice where every element is a sup
    of co-primes, every element `l` satisfies `l = sup (waybelow l ∩ PRIME (opp L)) L`. -/
theorem th37 {L : RelStr.{u}}
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L)
    (hcp : ∀ l, l ∈ L.carrier → ∃ X, X ⊆ L.carrier ∧ l = YELLOW_0.sup X L ∧
      ∀ x, x ∈ X → isCoPrime L x)
    {l : TarskiSet.{u}} (hl : l ∈ L.carrier) :
    l = YELLOW_0.sup (WAYBEL_3.waybelow L l ∩ PRIME (YELLOW_7.opp L)) L := by
  have hP := hLat.2.2
  let S := WAYBEL_3.waybelow L l ∩ PRIME (YELLOW_7.opp L)
  have hl_wb : l = YELLOW_0.sup (WAYBEL_3.waybelow L l) L := hcont.2.2 l hl
  have hexS : YELLOW_0.exSupOf S L := (YELLOW_0.th17 hC hP.2.2 S).1
  have hexW : YELLOW_0.exSupOf (WAYBEL_3.waybelow L l) L := (YELLOW_0.th17 hC hP.2.2 _).1
  have hle1 : YELLOW_0.sup S L ≤[L] l := by
    rw [hl_wb]
    exact YELLOW_0.th34 (fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).1) hexS hexW
  have hle2 : l ≤[L] YELLOW_0.sup S L := by
    rw [hl_wb]
    apply (YELLOW_0.def9 hexW).2.2.1 _ (YELLOW_0.def9 hexS).1
    intro w hwL hwW
    have hwl : w ≪[L] l := (WAYBEL_3.th7 hwL).mp hwW
    obtain ⟨X, hXsub, hwX, hXcp⟩ := hcp w hwL
    have hexX : YELLOW_0.exSupOf X L := (YELLOW_0.th17 hC hP.2.2 X).1
    rw [hwX]
    apply (YELLOW_0.def9 hexX).2.2.1 _ (YELLOW_0.def9 hexS).1
    intro x hxL hxX
    have hxw : x ≤[L] w := hwX ▸ (YELLOW_0.def9 hexX).2.1 x hxL hxX
    have hxl : x ≪[L] l := WAYBEL_3.th2 hP.2.1 hxL hwL hl hl hxw hwl (hP.1 l hl)
    have hxS : x ∈ S :=
      (XBOOLE_0.def4 _ _ _).mpr ⟨(WAYBEL_3.th7 hxL).mpr hxl, (mem_PRIME (YELLOW_7.opp L) x).mpr ⟨hxL, hXcp x hxX⟩⟩
    exact (YELLOW_0.def9 hexS).2.1 x hxL hxS
  exact hP.2.2 l _ hl (YELLOW_0.def9 hexS).1 hle2 hle1

private theorem opp_isLATTICE {L : RelStr.{u}} (hLat : WAYBEL_0.isLATTICE L) :
    WAYBEL_0.isLATTICE (YELLOW_7.opp L) := by
  have hP := hLat.2.2
  have hP_opp : ORDERS_2.isPoset (YELLOW_7.opp L) :=
    ⟨fun a ha => YELLOW_7.th2.1.mp (hP.1 a ha),
     fun a b c ha hb hc hab hbc => YELLOW_7.th2.1.mp (hP.2.1 c b a hc hb ha (YELLOW_7.th2.1.mpr hbc) (YELLOW_7.th2.1.mpr hab)),
     fun a b ha hb hab hba => hP.2.2 a b ha hb (YELLOW_7.th2.1.mpr hba) (YELLOW_7.th2.1.mpr hab)⟩
  exact ⟨(YELLOW_7.reg_withSuprema_opp L).mp hLat.2.1, (YELLOW_7.th16 L).mp hLat.1, hP_opp⟩

private theorem lm2 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L)
    (hcp : ∀ l, l ∈ L.carrier → ∃ X, X ⊆ L.carrier ∧ l = YELLOW_0.sup X L ∧
      ∀ x, x ∈ X → isCoPrime L x) :
    WAYBEL_5.isCompletelyDistributive L := by
  have hP := hLat.2.2
  refine ⟨hC, fun J K F hJ hF hKne => ?_⟩
  let l := YELLOW_0.inf (RELAT_1.rng (WAYBEL_5.Sups F L)) L
  have hexSups : YELLOW_0.exInfOf (RELAT_1.rng (WAYBEL_5.Sups F L)) L := (YELLOW_0.th17 hC hP.2.2 _).2
  have hl : l ∈ L.carrier := (YELLOW_0.def10 hexSups).1
  let X := WAYBEL_3.waybelow L l ∩ PRIME (YELLOW_7.opp L)
  have hXeq : l = YELLOW_0.sup X L := th37 hLat hC hcont hcp hl
  let rhs := YELLOW_0.sup (RELAT_1.rng (WAYBEL_5.Infs (FUNCT_6.Frege F) L)) L
  have hexRhs : YELLOW_0.exSupOf (RELAT_1.rng (WAYBEL_5.Infs (FUNCT_6.Frege F) L)) L :=
    (YELLOW_0.th17 hC hP.2.2 _).1
  have hrhsL : rhs ∈ L.carrier := (YELLOW_0.def9 hexRhs).1
  have hle_rhs : l ≤[L] rhs := by
    rw [hXeq]
    apply (YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 X).1).2.2.1 rhs hrhsL
    intro p hpL hpX
    have hpl : p ≪[L] l := (WAYBEL_3.th7 hpL).mp ((XBOOLE_0.def4 _ _ _).mp hpX).1
    have hpcp : isCoPrime L p := ((mem_PRIME (YELLOW_7.opp L) p).mp ((XBOOLE_0.def4 _ _ _).mp hpX).2).2
    have hchoice : ∀ j, j ∈ J → ∃ k, k ∈ FUNCT_1.apply K j ∧ p ≤[L] FUNCT_1.apply (FUNCT_1.apply F j) k := by
      intro j hj
      have hFj := WAYBEL_5.th6 hF hj
      have hFj_ne : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
      have hFj_rng_sub : RELAT_1.rng (FUNCT_1.apply F j) ⊆ L.carrier := fun y hy => by
        obtain ⟨k, hp⟩ := (RELAT_1.rng_iff _ y).mp hy
        exact (ZFMISC_1.th87.mp (hFj.1.2 _ hp)).2
      have hSup_mem : YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) L ∈ RELAT_1.rng (WAYBEL_5.Sups F L) :=
        (WAYBEL_5.th14 hF _).1.mpr ⟨j, hj, rfl⟩
      have hSup_L : YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) L ∈ L.carrier :=
        (YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 _).1).1
      have hl_le : l ≤[L] YELLOW_0.sup (RELAT_1.rng (FUNCT_1.apply F j)) L :=
        (YELLOW_0.def10 hexSups).2.1 _ hSup_L hSup_mem
      obtain ⟨A, hAfin, hAsub, hpA⟩ := WAYBEL_3.th18 hLat hC hpl hFj_rng_sub hl_le
      obtain ⟨k0, hk0⟩ := XBOOLE_0.th7 (hKne j hj)
      let v0 := FUNCT_1.apply (FUNCT_1.apply F j) k0
      have hv0L : v0 ∈ L.carrier := WAYBEL_5.apply_mem_of_functionOf hFj hFj_ne hk0
      let A' := A ∪ TARSKI.singleton v0
      have hA'fin : FINSET_1.isFinite A' := FINSET_1.union_isFinite hAfin (FINSET_1.singleton_isFinite v0)
      have hA'ne : A' ≠ (∅ : TarskiSet.{u}) := fun h0 =>
        not_mem_empty v0 (h0 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
      have hA'sub : A' ⊆ L.carrier := fun z hz =>
        ((XBOOLE_0.def3 _ _ _).mp hz).elim (fun h => hFj_rng_sub z (hAsub z h)) (fun h => (TARSKI.def1 v0 z).mp h ▸ hv0L)
      have hAA' : A ⊆ A' := fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)
      have hsupA_le : YELLOW_0.sup A L ≤[L] YELLOW_0.sup A' L :=
        YELLOW_0.th34 hAA' (YELLOW_0.th17 hC hP.2.2 A).1 (YELLOW_0.th17 hC hP.2.2 A').1
      have hpA' : p ≤[L] YELLOW_0.sup A' L :=
        hP.2.1 p _ _ hpL (YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 A).1).1
          (YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 A').1).1 hpA hsupA_le
      obtain ⟨a, _, haA', hpa⟩ := (th23 hLne ⟨hLat.2.1, hP⟩ hpL).mp hpcp A' hA'fin hA'ne hA'sub hpA'
      rcases (XBOOLE_0.def3 _ _ _).mp haA' with haA | hav0
      · obtain ⟨k1, hk1D, haeq⟩ := (FUNCT_1.def3 hFj.1.1.2).mp (hAsub a haA)
        have hk1 : k1 ∈ FUNCT_1.apply K j := (hFj.2.1 hFj_ne) ▸ hk1D
        exact ⟨k1, hk1, haeq ▸ hpa⟩
      · rw [(TARSKI.def1 v0 a).mp hav0] at hpa; exact ⟨k0, hk0, hpa⟩
    let f1 := Classical.choose (FUNCT_1.sch_Lambda J (fun j =>
      open Classical in if h : j ∈ J then Classical.choose (hchoice j h) else (∅ : TarskiSet.{u})))
    have hf1s := Classical.choose_spec (FUNCT_1.sch_Lambda J (fun j =>
      open Classical in if h : j ∈ J then Classical.choose (hchoice j h) else (∅ : TarskiSet.{u})))
    have hf1_fun : FUNCT_1.isFunction f1 := hf1s.1
    have hf1_dom : RELAT_1.dom f1 = J := hf1s.2.1
    have hf1_prop : ∀ j, j ∈ J → FUNCT_1.apply f1 j ∈ FUNCT_1.apply K j ∧
        p ≤[L] FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply f1 j) := fun j hj => by
      open Classical in
      rw [hf1s.2.2 j hj, dite_eq_left hj]
      exact Classical.choose_spec (hchoice j hj)
    have hFfun : FUNCT_1.isFunction F := hF.1.1
    have hFdom : RELAT_1.dom F = J := hF.1.2
    have hfy : FUNCOP_1.isFunctionYielding F := WAYBEL_5.doubleIndexed_fy hF
    have hdoms : RELAT_1.dom (FUNCT_6.doms F) = J := (FUNCT_6.th59 hFfun hfy).trans hFdom
    have hf1_prod : f1 ∈ CARD_3.product (FUNCT_6.doms F) := by
      refine (CARD_3.th9 (FUNCT_6.doms_isFunction F) hf1_fun).mpr ⟨hf1_dom.trans hdoms.symm, ?_⟩
      intro j hj
      have hjJ : j ∈ J := hdoms ▸ hj
      have hFj := WAYBEL_5.th6 hF hjJ
      have hFj_ne : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
      rw [(FUNCT_6.th22 hFfun (hfy _ (hFdom.symm ▸ hjJ)) (hFdom.symm ▸ hjJ) rfl).2.1, hFj.2.1 hFj_ne]
      exact (hf1_prop j hjJ).1
    have hf1_frege : f1 ∈ RELAT_1.dom (FUNCT_6.Frege F) := (WAYBEL_5.lm7 hF).mp hf1_prod
    have hGf := WAYBEL_5.th10 hF hf1_fun hf1_frege
    have hFj_ne : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
    have hGf_dom : RELAT_1.dom (FUNCT_1.apply (FUNCT_6.Frege F) f1) = J := hGf.2.1 hFj_ne
    let G := FUNCT_1.apply (FUNCT_6.Frege F) f1
    have hexG : YELLOW_0.exInfOf (RELAT_1.rng G) L := (YELLOW_0.th17 hC hP.2.2 _).2
    have hp_le_G : p ≤[L] YELLOW_0.inf (RELAT_1.rng G) L := by
      apply (YELLOW_0.def10 hexG).2.2.1 p hpL
      intro b _ hbR
      obtain ⟨j, hjD, hbeq⟩ := (FUNCT_1.def3 hGf.1.1.2).mp hbR
      have hjJ : j ∈ J := hGf_dom ▸ hjD
      have h9 := WAYBEL_5.th9 hFfun hfy hf1_fun hf1_frege (hFdom.symm ▸ hjJ)
      rw [hbeq, h9.2.1]
      exact (hf1_prop j hjJ).2
    have hInfG_mem : YELLOW_0.inf (RELAT_1.rng G) L ∈ RELAT_1.rng (WAYBEL_5.Infs (FUNCT_6.Frege F) L) :=
      WAYBEL_5.th13.2.mpr ⟨f1, hf1_frege, rfl⟩
    have hInfG_le : YELLOW_0.inf (RELAT_1.rng G) L ≤[L] rhs :=
      (YELLOW_0.def9 hexRhs).2.1 _ (YELLOW_0.def10 hexG).1 hInfG_mem
    exact hP.2.1 p _ rhs hpL (YELLOW_0.def10 hexG).1 hrhsL hp_le_G hInfG_le
  have hge_rhs : rhs ≤[L] l := WAYBEL_5.th16 hLne hC hP hF
  exact hP.2.2 l rhs hl hrhsL hle_rhs hge_rhs

private theorem lm3 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hcd : WAYBEL_5.isCompletelyDistributive L) :
    WAYBEL_1.isDistributive L ∧ WAYBEL_3.isContinuous L ∧ WAYBEL_3.isContinuous (YELLOW_7.opp L) := by
  have hP := hLat.2.2
  have hcont : WAYBEL_3.isContinuous L := WAYBEL_5.th24 hLne hLat hcd
  have hcd_opp : WAYBEL_5.isCompletelyDistributive (YELLOW_7.opp L) :=
    (YELLOW_7.th51 hLne hP).mp hcd
  have hcont_opp : WAYBEL_3.isContinuous (YELLOW_7.opp L) :=
    WAYBEL_5.th24 hLne (opp_isLATTICE hLat) hcd_opp
  have hdist : WAYBEL_1.isDistributive L := by
    intro x y z hx hy hz
    have hXsub : TARSKI.upair y z ⊆ L.carrier := fun w hw =>
      ((TARSKI.def2 y z w).mp hw).elim (· ▸ hy) (· ▸ hz)
    have h26 := WAYBEL_5.th26 hLne hLat hcd hXsub hx
    rw [(sup_upair_eq_posetJoin hP.2.2 hLat.2.1 hy hz).1] at h26
    have hm_eq : WAYBEL_5.meetSet L x (TARSKI.upair y z) =
        TARSKI.upair (LATTICE3.posetMeet L x y) (LATTICE3.posetMeet L x z) := by
      apply TARSKI.extensionality; intro w
      rw [WAYBEL_5.meetSet, AXIOMS.sep_iff, TARSKI.def2]
      constructor
      · rintro ⟨_, a, ha, rfl⟩
        rcases (TARSKI.def2 y z a).mp ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(LATTICE3.posetMeet_spec hLat.1 hx hy).1, y, (TARSKI.def2 y z y).mpr (Or.inl rfl), rfl⟩
        · exact ⟨(LATTICE3.posetMeet_spec hLat.1 hx hz).1, z, (TARSKI.def2 y z z).mpr (Or.inr rfl), rfl⟩
    rw [hm_eq, (sup_upair_eq_posetJoin hP.2.2 hLat.2.1 (LATTICE3.posetMeet_spec hLat.1 hx hy).1
      (LATTICE3.posetMeet_spec hLat.1 hx hz).1).1] at h26
    exact h26
  exact ⟨hdist, hcont, hcont_opp⟩

private theorem lm4 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hdist : WAYBEL_1.isDistributive L) (hcont_opp : WAYBEL_3.isContinuous (YELLOW_7.opp L)) :
    ∀ l, l ∈ L.carrier → ∃ X, X ⊆ L.carrier ∧ l = YELLOW_0.sup X L ∧
      ∀ x, x ∈ X → isCoPrime L x := by
  have hLat_opp := opp_isLATTICE hLat
  have hC_opp : LATTICE3.isCompletePoset (YELLOW_7.opp L) := (YELLOW_7.th17 hLne).mp hC
  have hdist_opp : WAYBEL_1.isDistributive (YELLOW_7.opp L) := by
    intro x y z hx hy hz
    have hP := hLat.2.2
    have h5 := (WAYBEL_1.th5 hLat).mp hdist x y z hx hy hz
    have hmeet_opp : ∀ a b, a ∈ L.carrier → b ∈ L.carrier →
        LATTICE3.posetMeet (YELLOW_7.opp L) a b = LATTICE3.posetJoin L a b := fun a b ha hb =>
      (YELLOW_7.th24 hP hLat.2.1 ha hb).symm
    have hjoin_opp : ∀ a b, a ∈ L.carrier → b ∈ L.carrier →
        LATTICE3.posetJoin (YELLOW_7.opp L) a b = LATTICE3.posetMeet L a b := fun a b ha hb =>
      (YELLOW_7.th22 hP hLat.1 ha hb).symm
    have hmyz := (LATTICE3.posetMeet_spec hLat.1 hy hz).1
    have hjxy := (LATTICE3.posetJoin_spec hLat.2.1 hx hy).1
    have hjxz := (LATTICE3.posetJoin_spec hLat.2.1 hx hz).1
    rw [hjoin_opp y z hy hz, hmeet_opp x _ hx hmyz, hmeet_opp x y hx hy, hmeet_opp x z hx hz,
        hjoin_opp _ _ hjxy hjxz]
    exact h5
  have hog_opp : isOrderGenerating (YELLOW_7.opp L) (PRIME (YELLOW_7.opp L)) :=
    (th35 hLat_opp hC_opp hcont_opp).mp hdist_opp
  intro l hl
  obtain ⟨Y, hYP, hlY⟩ := (th15 hLat_opp hC_opp (PRIME_sub (YELLOW_7.opp L))).mp hog_opp l hl
  have hYsub : Y ⊆ L.carrier := fun x hx => PRIME_sub (YELLOW_7.opp L) x (hYP x hx)
  have hsup_eq : YELLOW_0.sup Y L = YELLOW_0.inf Y (YELLOW_7.opp L) :=
    YELLOW_7.th12 (Or.inl (YELLOW_0.th17 hC hLat.2.2.2.2 Y).1)
  refine ⟨Y, hYsub, hlY.trans hsup_eq.symm, fun x hxY => ?_⟩
  exact ((mem_PRIME (YELLOW_7.opp L) x).mp (hYP x hxY)).2

/-- Mizar `WAYBEL_6:38` (Compendium 3.15 (2-1)): a complete lattice is completely-distributive
    iff it is continuous and every element is the supremum of a set of co-prime elements. -/
theorem th38 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_5.isCompletelyDistributive L ↔
      WAYBEL_3.isContinuous L ∧
      ∀ l, l ∈ L.carrier → ∃ X, X ⊆ L.carrier ∧ l = YELLOW_0.sup X L ∧
        ∀ x, x ∈ X → isCoPrime L x := by
  constructor
  · intro hcd
    have ⟨hdist, hcont, hcont_opp⟩ := lm3 hLne hLat hcd
    exact ⟨hcont, lm4 hLne hLat hC hdist hcont_opp⟩
  · rintro ⟨hcont, hcp⟩
    exact lm2 hLne hLat hC hcont hcp

/-- Mizar `WAYBEL_6:39` (Compendium 3.15 (2-3)): a complete lattice is completely-distributive
    iff it is distributive and continuous, and `L opp` is continuous. -/
theorem th39 {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hLat : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_5.isCompletelyDistributive L ↔
      WAYBEL_1.isDistributive L ∧ WAYBEL_3.isContinuous L ∧ WAYBEL_3.isContinuous (YELLOW_7.opp L) := by
  constructor
  · exact lm3 hLne hLat
  · rintro ⟨hdist, hcont, hcont_opp⟩
    exact lm2 hLne hLat hC hcont (lm4 hLne hLat hC hdist hcont_opp)

end WAYBEL_6
