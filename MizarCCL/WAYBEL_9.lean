module

public import MizarCCL.WAYBEL_8
public import MizarCCL.YELLOW_6
public import MizarCCL.WAYBEL_2
public import MizarCCL.YELLOW_4
public import MizarCCL.COMPTS_1
public import MizarCCL.CONNSP_2
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.TDLAT_3

/-!
# Mizar WAYBEL_9 — On The Topological Properties of Meet-Continuous Lattices

Translation of Mizar MML article WAYBEL_9 (Artur Korniłowicz).
-/

@[expose] public section

namespace WAYBEL_9

open ORDERS_2 LATTICE3

local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem mem_singleton_iff {x z : TarskiSet.{u}} :
    z ∈ TARSKI.singleton x ↔ z = x := TARSKI.def1 x z

private theorem mem_bunion_iff {X Y z : TarskiSet.{u}} :
    z ∈ (X ∪ Y) ↔ z ∈ X ∨ z ∈ Y := XBOOLE_0.def3 X Y z

private theorem mem_binter_iff {X Y z : TarskiSet.{u}} :
    z ∈ (X ∩ Y) ↔ z ∈ X ∧ z ∈ Y := XBOOLE_0.def4 X Y z

private theorem mem_sdiff_iff {X Y z : TarskiSet.{u}} :
    z ∈ (X \ Y) ↔ z ∈ X ∧ z ∉ Y := XBOOLE_0.def5 X Y z

private theorem mem_bool_iff {X Y : TarskiSet.{u}} :
    Y ∈ ZFMISC_1.bool X ↔ Y ⊆ X := ZFMISC_1.def1 X Y

private theorem fun_apply_mem {f X Y x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hYne : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) :
    FUNCT_1.apply f x ∈ Y := by
  have hr := (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, (hf.2.1 hYne).symm ▸ hx, rfl⟩
  obtain ⟨_, hp⟩ := (RELAT_1.rng_iff f _).mp hr
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2

private theorem posetMeet_comm {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetMeet L x y = LATTICE3.posetMeet L y x := by
  have hm1 := LATTICE3.posetMeet_spec hI hx hy
  have hm2 := LATTICE3.posetMeet_spec hI hy hx
  exact ha _ _ hm1.1 hm2.1
    (hm2.2.2.2 _ hm1.1 hm1.2.2.1 hm1.2.1)
    (hm1.2.2.2 _ hm2.1 hm2.2.2.1 hm2.2.1)

private theorem posetJoin_comm {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x y = LATTICE3.posetJoin L y x := by
  have hj1 := LATTICE3.posetJoin_spec hS hx hy
  have hj2 := LATTICE3.posetJoin_spec hS hy hx
  exact ha _ _ hj1.1 hj2.1
    (hj1.2.2.2 _ hj2.1 hj2.2.2.1 hj2.2.1)
    (hj2.2.2.2 _ hj1.1 hj1.2.2.1 hj1.2.1)

theorem id_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X :=
  ⟨⟨FUNCT_1.id_isFunction X,
    fun p hp => by
      obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation X) p hp
      have ⟨ha, hab⟩ := (RELAT_1.def10 X a b).mp hp
      exact ZFMISC_1.th87.mpr ⟨ha, hab ▸ ha⟩⟩,
   fun _ => RELAT_1.id_dom X,
   fun h0 => by
     rw [h0]; apply TARSKI.extensionality; intro p
     constructor
     · intro hp
       obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation ∅) p hp
       exact (not_mem_empty _ ((RELAT_1.def10 ∅ a b).mp hp).1).elim
     · intro h; exact (not_mem_empty _ h).elim⟩

private theorem rng_subset_target {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) : RELAT_1.rng f ⊆ Y := fun y hy => by
  obtain ⟨_, hp⟩ := (RELAT_1.rng_iff f y).mp hy
  exact (ZFMISC_1.th87.mp (hf.1.2 _ hp)).2

/-! ## Preliminaries & Net Constructions (Def1–Def8, Lm1–Lm3, Th1–Th20) -/

/-- WAYBEL_9:1: Monotonicity is invariant under RelStr equality. -/
theorem th1 {S T K L : RelStr.{u}} (h1 : S = K) (h2 : T = L) {f g : TarskiSet.{u}}
    (hfg : f = g) (hm : ORDERS_3.isMonotone S T f) : ORDERS_3.isMonotone K L g := by
  subst h1; subst h2; subst hfg; exact hm

/-- WAYBEL_9:2: Antitonicity is invariant under RelStr equality. -/
theorem th2 {S T K L : RelStr.{u}} (h1 : S = K) (h2 : T = L) {f g : TarskiSet.{u}}
    (hfg : f = g) (ha : WAYBEL_0.isAntitone S T f) : WAYBEL_0.isAntitone K L g := by
  subst h1; subst h2; subst hfg; exact ha

/-- WAYBEL_9:3: Cover property is invariant under carrier equality. -/
theorem th3 {A B : STRUCT_0.OneSorted.{u}} (h : A.carrier = B.carrier) {F G : TarskiSet.{u}}
    (hFG : F = G) (hc : SETFAM_1.isCover F A.carrier) : SETFAM_1.isCover G B.carrier := by
  rw [← h, ← hFG]; exact hc

/-- WAYBEL_9:Lm1: uparrow x = { z ∈ L | z ∧ x = x }. -/
theorem lm1 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.uparrowPt L x = AXIOMS.sep L.carrier (fun z => LATTICE3.posetMeet L z x = x) := by
  apply TARSKI.extensionality; intro z
  rw [AXIOMS.sep_iff]
  constructor
  · intro hz
    have hzL : z ∈ L.carrier := ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hxz := (WAYBEL_0.th18 hx hzL).mp hz
    have hm := LATTICE3.posetMeet_spec hI hzL hx
    exact ⟨hzL, ha _ x hm.1 hx hm.2.2.1 (hm.2.2.2 x hx hxz (hr x hx))⟩
  · rintro ⟨hzL, hzx⟩
    have hm := LATTICE3.posetMeet_spec hI hzL hx
    exact (WAYBEL_0.th18 hx hzL).mpr (hzx ▸ hm.2.1)

/-- WAYBEL_9:4: uparrow x = {x} ∨ L. -/
theorem th4 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.uparrowPt L x = YELLOW_4.subsetJoin L (TARSKI.singleton x) L.carrier := by
  apply TARSKI.extensionality; intro z
  rw [YELLOW_4.mem_subsetJoin_iff hS]
  constructor
  · intro hz
    have hzL : z ∈ L.carrier := ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hxz := (WAYBEL_0.th18 hx hzL).mp hz
    have hj := LATTICE3.posetJoin_spec hS hx hzL
    have heq : LATTICE3.posetJoin L x z = z := ha _ z hj.1 hzL (hj.2.2.2 z hzL hxz (hr z hzL)) hj.2.2.1
    exact ⟨x, z, hx, hzL, mem_singleton_iff.mpr rfl, hzL, heq.symm⟩
  · rintro ⟨a, b, haL, hbL, haS, _, rfl⟩
    have ha_eq : a = x := mem_singleton_iff.mp haS
    subst ha_eq
    have hj := LATTICE3.posetJoin_spec hS haL hbL
    exact (WAYBEL_0.th18 haL hj.1).mpr hj.2.1

/-- WAYBEL_9:Lm2: downarrow x = { z ∈ L | z ∨ x = x }. -/
theorem lm2 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.downarrowPt L x = AXIOMS.sep L.carrier (fun z => LATTICE3.posetJoin L z x = x) := by
  apply TARSKI.extensionality; intro z
  rw [AXIOMS.sep_iff]
  constructor
  · intro hz
    have hzL : z ∈ L.carrier := ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hzx := (WAYBEL_0.th17 hx hzL).mp hz
    have hj := LATTICE3.posetJoin_spec hS hzL hx
    exact ⟨hzL, ha _ x hj.1 hx (hj.2.2.2 x hx hzx (hr x hx)) hj.2.2.1⟩
  · rintro ⟨hzL, hzx⟩
    have hj := LATTICE3.posetJoin_spec hS hzL hx
    exact (WAYBEL_0.th17 hx hzL).mpr (hzx ▸ hj.2.1)

/-- WAYBEL_9:5: downarrow x = {x} ∧ L. -/
theorem th5 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.downarrowPt L x = YELLOW_4.subsetMeet L (TARSKI.singleton x) L.carrier := by
  apply TARSKI.extensionality; intro z
  rw [YELLOW_4.mem_subsetMeet_iff hI]
  constructor
  · intro hz
    have hzL : z ∈ L.carrier := ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hzx := (WAYBEL_0.th17 hx hzL).mp hz
    have hm := LATTICE3.posetMeet_spec hI hx hzL
    have heq : LATTICE3.posetMeet L x z = z := ha _ z hm.1 hzL hm.2.2.1 (hm.2.2.2 z hzL hzx (hr z hzL))
    exact ⟨x, z, hx, hzL, mem_singleton_iff.mpr rfl, hzL, heq.symm⟩
  · rintro ⟨a, b, haL, hbL, haS, _, rfl⟩
    have ha_eq : a = x := mem_singleton_iff.mp haS
    subst ha_eq
    have hm := LATTICE3.posetMeet_spec hI haL hbL
    exact (WAYBEL_0.th17 haL hm.1).mpr hm.2.1

/-- WAYBEL_9:6: (y ∧ -).:(uparrow y) = {y}. -/
theorem th6 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {y : TarskiSet.{u}} (hy : y ∈ L.carrier) :
    RELAT_1.image (WAYBEL_1.meetMap L y) (WAYBEL_0.uparrowPt L y) = TARSKI.singleton y := by
  have hmf := WAYBEL_1.meetMap_isFunctionOf hI hy
  have hdom : RELAT_1.dom (WAYBEL_1.meetMap L y) = L.carrier := hmf.2.1 hI.1
  apply TARSKI.extensionality; intro z
  rw [RELAT_1.def13, mem_singleton_iff]
  constructor
  · rintro ⟨a, hp, haU⟩
    have haL : a ∈ L.carrier := ((AXIOMS.sep_iff _ _ a).mp haU).1
    have hval : z = FUNCT_1.apply (WAYBEL_1.meetMap L y) a := ((FUNCT_1.th1 hmf.1.1.2).mp hp).2
    rw [WAYBEL_1.meetMap_apply hI hy haL] at hval
    have hm := LATTICE3.posetMeet_spec hI hy haL
    exact hval.trans (ha _ y hm.1 hy hm.2.1 (hm.2.2.2 y hy (hr y hy) ((WAYBEL_0.th18 hy haL).mp haU)))
  · intro hzy; rw [hzy]
    have hyy : FUNCT_1.apply (WAYBEL_1.meetMap L y) y = y := by
      rw [WAYBEL_1.meetMap_apply hI hy hy]
      have hm := LATTICE3.posetMeet_spec hI hy hy
      exact ha _ y hm.1 hy hm.2.1 (hm.2.2.2 y hy (hr y hy) (hr y hy))
    exact ⟨y, (FUNCT_1.th1 hmf.1.1.2).mpr ⟨hdom.symm ▸ hy, hyy.symm⟩,
      (WAYBEL_0.th18 hy hy).mpr (hr y hy)⟩

/-- WAYBEL_9:7: (x ∧ -)⁻¹({x}) = uparrow x. -/
theorem th7 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    RELAT_1.invimage (WAYBEL_1.meetMap L x) (TARSKI.singleton x) = WAYBEL_0.uparrowPt L x := by
  have hmf := WAYBEL_1.meetMap_isFunctionOf hI hx
  have hdom : RELAT_1.dom (WAYBEL_1.meetMap L x) = L.carrier := hmf.2.1 hI.1
  apply TARSKI.extensionality; intro z
  rw [RELAT_1.def14]
  constructor
  · rintro ⟨w, hp, hwS⟩
    have hwx : w = x := mem_singleton_iff.mp hwS
    subst hwx
    have ⟨hzdom, hval⟩ := (FUNCT_1.th1 hmf.1.1.2).mp hp
    have hzL : z ∈ L.carrier := hdom ▸ hzdom
    rw [WAYBEL_1.meetMap_apply hI hx hzL] at hval
    have hm := LATTICE3.posetMeet_spec hI hx hzL
    exact (WAYBEL_0.th18 hx hzL).mpr (hval ▸ hm.2.2.1)
  · intro hzU
    have hzL : z ∈ L.carrier := ((AXIOMS.sep_iff _ _ z).mp hzU).1
    have hxz := (WAYBEL_0.th18 hx hzL).mp hzU
    have hm := LATTICE3.posetMeet_spec hI hx hzL
    have heq : FUNCT_1.apply (WAYBEL_1.meetMap L x) z = x := by
      rw [WAYBEL_1.meetMap_apply hI hx hzL]
      exact ha _ x hm.1 hx hm.2.1 (hm.2.2.2 x hx (hr x hx) hxz)
    exact ⟨x, (FUNCT_1.th1 hmf.1.1.2).mpr ⟨hdom.symm ▸ hzL, heq.symm⟩, mem_singleton_iff.mpr rfl⟩

/-- WAYBEL_9:8: Every non-empty NetStr over T is eventually in rng N.mapping. -/
theorem th8 {T : STRUCT_0.OneSorted.{u}} (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr T} (hNne : N.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.isEventuallyIn N (RELAT_1.rng N.mapping) := by
  obtain ⟨i, hi⟩ := XBOOLE_0.th7 hNne
  refine ⟨i, hi, fun j hj _ => ?_⟩
  exact (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, (N.mapping_fn.2.1 hTne).symm ▸ hj, rfl⟩

/-- WAYBEL_9:Lm3: A non-empty directed subset D of a reflexive transitive RelStr L with
a mapping n : D → L forms a net over L. -/
theorem lm3 {L : RelStr.{u}} (_hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {D n : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected L D) (hn : FUNCT_2.isFunctionOf n D L.carrier) :
    WAYBEL_0.isNet ({ toRelStr := YELLOW_0.subrelstr L D, mapping := n, mapping_fn := hn } : WAYBEL_0.NetStr L.toOneSorted) := by
  have hle : ∀ a b, a ∈ D → b ∈ D → (ORDERS_2.le (YELLOW_0.subrelstr L D) a b ↔ a ≤[L] b) := fun a b ha hb => by
    change TARSKI.pair a b ∈ L.InternalRel ∩ ZFMISC_1.product D D ↔ TARSKI.pair a b ∈ L.InternalRel
    rw [mem_binter_iff]; exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩⟩
  refine ⟨fun a b c ha hb hc hab hbc => (hle a c ha hc).mpr
      (ht a b c (hDsub a ha) (hDsub b hb) (hDsub c hc) ((hle a b ha hb).mp hab) ((hle b c hb hc).mp hbc)),
    fun a b ha hb _ _ => by
      obtain ⟨c, _, hcD, hac, hbc⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
      exact ⟨c, hcD, hcD, (hle a c ha hcD).mpr hac, (hle b c hb hcD).mpr hbc⟩,
    hDne⟩

/-- WAYBEL_9:9: If x ∧ sup N = sup ({x} ∧ rng N) for every eventually-directed net N,
then L satisfies MC. -/
theorem th9 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hall : ∀ x, x ∈ L.carrier → ∀ N : WAYBEL_0.NetStr L.toOneSorted,
      WAYBEL_0.isNet N → WAYBEL_0.isEventuallyDirected N →
      LATTICE3.posetMeet L x (WAYBEL_2.supNet N) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng N.mapping)) L) :
    WAYBEL_2.isSatisfyingMC L := by
  intro x D hx hDsub hDne hDdir
  have hfn : FUNCT_2.isFunctionOf (RELAT_1.id D) D L.carrier :=
    ⟨⟨FUNCT_1.id_isFunction D, fun p hp => by
      obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation D) p hp
      have ⟨ha, hab⟩ := (RELAT_1.def10 D a b).mp hp
      exact ZFMISC_1.th87.mpr ⟨ha, hDsub b (hab ▸ ha)⟩⟩,
     fun _ => RELAT_1.id_dom D, fun h0 => absurd h0 hLne⟩
  let N : WAYBEL_0.NetStr L.toOneSorted :=
    { toRelStr := YELLOW_0.subrelstr L D, mapping := RELAT_1.id D, mapping_fn := hfn }
  have hNnet : WAYBEL_0.isNet N := lm3 hr ht hDsub hDne hDdir hfn
  have hNdir : WAYBEL_0.isEventuallyDirected N := by
    intro i hi
    have hiD : i ∈ D := hi
    refine ⟨i, hi, fun j hj hij => ?_⟩
    have hjD : j ∈ D := hj
    have hni : WAYBEL_0.netApply N i = i := FUNCT_1.th18 hiD
    have hnj : WAYBEL_0.netApply N j = j := FUNCT_1.th18 hjD
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hnj.symm ▸ hDsub j hjD, j, hj, rfl, hni.symm ▸ hnj.symm ▸ (mem_binter_iff.mp hij).1⟩
  have hrng : RELAT_1.rng N.mapping = D := RELAT_1.id_rng D
  have h := hall x hx N hNnet hNdir
  change LATTICE3.posetMeet L x (YELLOW_0.sup (RELAT_1.rng N.mapping) L) = _ at h
  rwa [hrng] at h

/-- WAYBEL_9:10: a ∧ N is a net of L whenever N is a net of L. -/
theorem th10 {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (a : TarskiSet.{u}) {N : WAYBEL_0.NetStr L.toOneSorted} (hN : WAYBEL_0.isNet N) :
    WAYBEL_0.isNet (WAYBEL_2.infNet hLne a N) := hN

/-- WAYBEL_9:def 2: inf N = Inf (rng N.mapping). -/
noncomputable def netInf {L : RelStr.{u}} (N : WAYBEL_0.NetStr L.toOneSorted) : TarskiSet.{u} :=
  YELLOW_0.inf (RELAT_1.rng N.mapping) L

/-- WAYBEL_9:def 3: ex_sup_of N ↔ ex_sup_of (rng N.mapping), L. -/
def exSupOfNet {L : RelStr.{u}} (N : WAYBEL_0.NetStr L.toOneSorted) : Prop :=
  YELLOW_0.exSupOf (RELAT_1.rng N.mapping) L

/-- WAYBEL_9:def 4: ex_inf_of N ↔ ex_inf_of (rng N.mapping), L. -/
def exInfOfNet {L : RelStr.{u}} (N : WAYBEL_0.NetStr L.toOneSorted) : Prop :=
  YELLOW_0.exInfOf (RELAT_1.rng N.mapping) L

/-- WAYBEL_9:def 5: L+id is the identity NetStr over L. -/
noncomputable def posetIdNet (L : RelStr.{u}) : WAYBEL_0.NetStr L.toOneSorted where
  toRelStr := L
  mapping := RELAT_1.id L.carrier
  mapping_fn := id_isFunctionOf L.carrier

/-- WAYBEL_9:def 6: L opp+id is the opposite identity NetStr over L. -/
noncomputable def posetOppIdNet (L : RelStr.{u}) : WAYBEL_0.NetStr L.toOneSorted where
  toRelStr := LATTICE3.dualRelStr L
  mapping := RELAT_1.id L.carrier
  mapping_fn := id_isFunctionOf L.carrier

/-- WAYBEL_9:11: the RelStr of L~ = the RelStr of L opp+id. -/
theorem th11 (L : RelStr.{u}) : LATTICE3.dualRelStr L = (posetOppIdNet L).toRelStr := rfl

/-- WAYBEL_9:def 7: N|i is the truncation of N at i (carrier = { y ∈ N | i ≤ y }). -/
noncomputable def truncateNet {L : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr L) (i : TarskiSet.{u}) :
    WAYBEL_0.NetStr L :=
  let C := AXIOMS.sep N.carrier (fun y => ORDERS_2.le N.toRelStr i y)
  { toRelStr := YELLOW_0.subrelstr N.toRelStr C
    mapping := RELAT_1.restrict N.mapping C
    mapping_fn := by
      have hCsub : C ⊆ N.carrier := fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
      refine ⟨⟨FUNCT_1.restrict_isFunction N.mapping_fn.1.1,
        fun p hp => by
          obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation N.mapping C) p hp
          have ⟨haC, hpN⟩ := (RELAT_1.def11 N.mapping C a b).mp hp
          exact ZFMISC_1.th87.mpr ⟨haC, (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hpN)).2⟩⟩,
        fun hLne => by
          rw [RELAT_1.th61, N.mapping_fn.2.1 hLne, XBOOLE_0.inter_comm]
          exact XBOOLE_1.th28 hCsub,
        fun hL0 => by
          have hN0 : N.mapping = (∅ : TarskiSet.{u}) := N.mapping_fn.2.2 hL0
          rw [hN0]; apply TARSKI.extensionality; intro p
          constructor
          · intro hp
            obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation ∅ C) p hp
            exact ((RELAT_1.def11 ∅ C a b).mp hp).2
          · intro h; exact (not_mem_empty _ h).elim⟩ }

/-- WAYBEL_9:12: carrier of N|i = { y ∈ N | i ≤ y }. -/
theorem th12 {L : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr L) (i : TarskiSet.{u}) :
    (truncateNet N i).carrier = AXIOMS.sep N.carrier (fun y => ORDERS_2.le N.toRelStr i y) := rfl

/-- WAYBEL_9:13: carrier of N|i ⊆ carrier of N. -/
theorem th13 {L : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr L) (i : TarskiSet.{u}) :
    (truncateNet N i).carrier ⊆ N.carrier :=
  fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1

/-- WAYBEL_9:14: N|i is a full SubNetStr of N. -/
theorem th14 {L : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr L) (i : TarskiSet.{u}) :
    YELLOW_6.isSubNetStr (truncateNet N i) N ∧ YELLOW_0.isFull N.toRelStr (truncateNet N i).toRelStr :=
  ⟨⟨⟨th13 N i, XBOOLE_1.th17⟩, rfl⟩, rfl⟩

/-- WAYBEL_9:15 & 16: (N|i).x = N.x for x ∈ N|i. -/
theorem th15 {L : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr L} {i x : TarskiSet.{u}}
    (hx : x ∈ (truncateNet N i).carrier) :
    FUNCT_1.apply (truncateNet N i).mapping x = FUNCT_1.apply N.mapping x :=
  FUNCT_1.th49 N.mapping_fn.1.1.2 hx

theorem th16 {L : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr L} {i x : TarskiSet.{u}}
    (hx : x ∈ (truncateNet N i).carrier) :
    FUNCT_1.apply (truncateNet N i).mapping x = FUNCT_1.apply N.mapping x :=
  th15 hx

/-- WAYBEL_9:17: For a net N and i ∈ N, N|i is a subnet of N. -/
theorem th17 {L : STRUCT_0.OneSorted.{u}} (_hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr L} (hN : WAYBEL_0.isNet N) {i : TarskiSet.{u}} (hi : i ∈ N.carrier) :
    YELLOW_6.isSubnet (truncateNet N i) N := by
  have hCsub := th13 N i
  have hle : ∀ a b, a ∈ (truncateNet N i).carrier → b ∈ (truncateNet N i).carrier →
      (ORDERS_2.le (truncateNet N i).toRelStr a b ↔ ORDERS_2.le N.toRelStr a b) := fun a b ha hb => by
    change TARSKI.pair a b ∈ N.InternalRel ∩ ZFMISC_1.product _ _ ↔ TARSKI.pair a b ∈ N.InternalRel
    rw [mem_binter_iff]; exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩⟩
  have hTrNet : WAYBEL_0.isNet (truncateNet N i) := by
    refine ⟨fun a b c ha hb hc hab hbc => (hle a c ha hc).mpr
        (hN.1 a b c (hCsub a ha) (hCsub b hb) (hCsub c hc) ((hle a b ha hb).mp hab) ((hle b c hb hc).mp hbc)),
      fun a b ha hb _ _ => by
        obtain ⟨c, hcN, _, hac, hbc⟩ := hN.2.1 a b (hCsub a ha) (hCsub b hb) (hCsub a ha) (hCsub b hb)
        have hic : ORDERS_2.le N.toRelStr i c :=
          hN.1 i a c hi (hCsub a ha) hcN ((AXIOMS.sep_iff _ _ a).mp ha).2 hac
        have hcC : c ∈ (truncateNet N i).carrier := (AXIOMS.sep_iff _ _ c).mpr ⟨hcN, hic⟩
        exact ⟨c, hcC, hcC, (hle a c ha hcC).mpr hac, (hle b c hb hcC).mpr hbc⟩,
      fun h0 => by
        obtain ⟨c, hcN, _, hic, _⟩ := hN.2.1 i i hi hi hi hi
        have hcC : c ∈ (truncateNet N i).carrier := (AXIOMS.sep_iff _ _ c).mpr ⟨hcN, hic⟩
        rw [h0] at hcC; exact not_mem_empty _ hcC⟩
  have hinc : FUNCT_2.isFunctionOf (RELAT_1.id (truncateNet N i).carrier) (truncateNet N i).carrier N.carrier :=
    ⟨⟨FUNCT_1.id_isFunction _, fun p hp => by
      obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation _) p hp
      have ⟨ha, hab⟩ := (RELAT_1.def10 _ a b).mp hp
      exact ZFMISC_1.th87.mpr ⟨ha, hCsub b (hab ▸ ha)⟩⟩,
     fun _ => RELAT_1.id_dom _, fun h0 => absurd h0 hN.2.2⟩
  refine ⟨hTrNet, hN, RELAT_1.id (truncateNet N i).carrier, hinc, ?_, ?_⟩
  · -- mapping = comp (id C) N.mapping
    apply TARSKI.extensionality; intro p
    constructor
    · intro hp
      obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation N.mapping _) p hp
      have ⟨haC, hpN⟩ := (RELAT_1.def11 N.mapping _ a b).mp hp
      exact (RELAT_1.def8 _ _ a b).mpr ⟨a, (RELAT_1.def10 _ a a).mpr ⟨haC, rfl⟩, hpN⟩
    · intro hp
      obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) p hp
      obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hp
      have ⟨haC, hac⟩ := (RELAT_1.def10 _ a c).mp h1
      subst hac
      exact (RELAT_1.def11 N.mapping _ a b).mpr ⟨haC, h2⟩
  · intro m hm
    obtain ⟨n, hnN, _, hin, hmn⟩ := hN.2.1 i m hi hm hi hm
    have hnC : n ∈ (truncateNet N i).carrier := (AXIOMS.sep_iff _ _ n).mpr ⟨hnN, hin⟩
    refine ⟨n, hnC, fun q hq hnq => ?_⟩
    rw [FUNCT_1.th18 hq]
    exact hN.1 m n q hm hnN (hCsub q hq) hmn ((hle n q hnC hq).mp hnq)

/-- WAYBEL_9:def 8: f * N is the composition of a function f : S → T with a NetStr N over S. -/
noncomputable def compNet {S T : STRUCT_0.OneSorted.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) (N : WAYBEL_0.NetStr S) :
    WAYBEL_0.NetStr T where
  toRelStr := N.toRelStr
  mapping := RELAT_1.comp N.mapping f
  mapping_fn := by
    refine ⟨⟨FUNCT_1.comp_isFunction N.mapping_fn.1.1 hf.1.1,
      fun p hp => by
        obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) p hp
        obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hp
        exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ h1)).1,
          (ZFMISC_1.th87.mp (hf.1.2 _ h2)).2⟩⟩,
      fun _ => by
        apply TARSKI.extensionality; intro x
        rw [RELAT_1.dom_iff]
        constructor
        · rintro ⟨y, hp⟩
          obtain ⟨c, h1, _⟩ := (RELAT_1.def8 _ _ x y).mp hp
          exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ h1)).1
        · intro hx
          have hxdom : x ∈ RELAT_1.dom N.mapping := (N.mapping_fn.2.1 hSne).symm ▸ hx
          have hfxS : FUNCT_1.apply N.mapping x ∈ S.carrier := fun_apply_mem N.mapping_fn hSne hx
          have hfxdom : FUNCT_1.apply N.mapping x ∈ RELAT_1.dom f := (hf.2.1 hTne).symm ▸ hfxS
          exact ⟨FUNCT_1.apply f (FUNCT_1.apply N.mapping x),
            (RELAT_1.def8 _ _ x _).mpr ⟨FUNCT_1.apply N.mapping x,
              (FUNCT_1.th1 N.mapping_fn.1.1.2).mpr ⟨hxdom, rfl⟩,
              (FUNCT_1.th1 hf.1.1.2).mpr ⟨hfxdom, rfl⟩⟩⟩,
      fun h0 => absurd h0 hTne⟩

/-- WAYBEL_9:18: (x ∧ -) * N = x ∧ N. -/
theorem th18 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (N : WAYBEL_0.NetStr L.toOneSorted) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    compNet hI.1 hI.1 (WAYBEL_1.meetMap_isFunctionOf hI hx) N = WAYBEL_2.infNet hI.1 x N := by
  have hmf := WAYBEL_1.meetMap_isFunctionOf hI hx
  have hmap_eq : (compNet hI.1 hI.1 hmf N).mapping = (WAYBEL_2.infNet hI.1 x N).mapping := by
    apply FUNCT_1.th2 (compNet hI.1 hI.1 hmf N).mapping_fn.1.1 (WAYBEL_2.infNet hI.1 x N).mapping_fn.1.1
    · rw [(compNet hI.1 hI.1 hmf N).mapping_fn.2.1 hI.1, (WAYBEL_2.infNet hI.1 x N).mapping_fn.2.1 hI.1]; rfl
    · intro i hi
      rw [(compNet hI.1 hI.1 hmf N).mapping_fn.2.1 hI.1] at hi
      change FUNCT_1.apply (RELAT_1.comp N.mapping (WAYBEL_1.meetMap L x)) i = _
      rw [FUNCT_1.th13 N.mapping_fn.1.1.2 hmf.1.1.2 ((N.mapping_fn.2.1 hI.1).symm ▸ hi),
        WAYBEL_1.meetMap_apply hI hx (fun_apply_mem N.mapping_fn hI.1 hi),
        WAYBEL_2.infNet_apply hI hx N hi]
  cases h : compNet hI.1 hI.1 hmf N
  cases h' : WAYBEL_2.infNet hI.1 x N
  have htr : (compNet hI.1 hI.1 hmf N).toRelStr = (WAYBEL_2.infNet hI.1 x N).toRelStr := rfl
  rw [h, h'] at htr hmap_eq
  cases htr; cases hmap_eq; rfl

/-- WAYBEL_9:19: Openness of a family is invariant under TopStruct equality. -/
theorem th19 {S T : PRE_TOPC.TopStruct.{u}} (h : S = T) {F G : TarskiSet.{u}}
    (hFG : F = G) (hop : TOPS_2.isOpenFamily S F) : TOPS_2.isOpenFamily T G := by
  subst h; subst hFG; exact hop

/-- WAYBEL_9:20: Closedness of a family is invariant under TopStruct equality. -/
theorem th20 {S T : PRE_TOPC.TopStruct.{u}} (h : S = T) {F G : TarskiSet.{u}}
    (hFG : F = G) (hcl : TOPS_2.isClosedFamily S F) : TOPS_2.isClosedFamily T G := by
  subst h; subst hFG; exact hcl

/-! ## TopRelStr, TopLattice, Cluster Points & Meet-Continuity (Def9, Lm4–Lm8, Th21–Th41) -/

/-- WAYBEL_9:struct TopRelStr: combines TopStruct and RelStr on a common carrier. -/
structure TopRelStr.{u} extends PRE_TOPC.TopStruct.{u} where
  InternalRel : TarskiSet.{u}
  internalRel_rel : RELSET_1.isRelationOf InternalRel carrier carrier

/-- Project a TopRelStr to its underlying RelStr. -/
def TopRelStr.toRelStr (T : TopRelStr.{u}) : ORDERS_2.RelStr.{u} where
  carrier := T.carrier
  InternalRel := T.InternalRel
  internalRel_rel := T.internalRel_rel

/-- WAYBEL_9:Lm4: The 1-element discrete reflexive TopRelStr on {0}. -/
theorem lm4 :
    ∃ T : TopRelStr.{u},
      ORDERS_2.isReflexive T.toRelStr ∧
      TDLAT_3.isDiscrete T.toTopStruct ∧
      FINSET_1.isFinite T.carrier ∧
      T.carrier = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  let X : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  let T : TopRelStr.{u} :=
    { carrier := X
      topology := ZFMISC_1.bool X
      topology_family := fun _ h => h
      InternalRel := ZFMISC_1.product X X
      internalRel_rel := fun _ h => h }
  refine ⟨T, fun x hx => ZFMISC_1.th87.mpr ⟨hx, hx⟩, rfl, FINSET_1.singleton_isFinite ∅, rfl⟩

/-- WAYBEL_9:mode TopLattice: a TopRelStr whose RelStr is a LATTICE and whose TopStruct is a TopSpace. -/
def isTopLattice (T : TopRelStr.{u}) : Prop :=
  WAYBEL_0.isLATTICE T.toRelStr ∧ PRE_TOPC.isTopSpace T.toTopStruct


private theorem mem_isPoint {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    PRE_TOPC.isPoint x S :=
  Or.inr ⟨fun he => he ⟨x, hx⟩, hx⟩

private theorem open_isNeighborhood {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {p O : TarskiSet.{u}} (hOsub : O ⊆ T.carrier) (hOop : PRE_TOPC.isOpen T O) (hpO : p ∈ O) :
    CONNSP_2.isNeighborhoodOfPoint T p O :=
  ⟨hOsub, ((TOPS_1.th23 hT hOsub).1 hOop).symm ▸ hpO⟩

private theorem neighborhood_exists_open {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {p V : TarskiSet.{u}} (hV : CONNSP_2.isNeighborhoodOfPoint T p V) :
    ∃ O, O ⊆ T.carrier ∧ PRE_TOPC.isOpen T O ∧ p ∈ O ∧ O ⊆ V :=
  ⟨TOPS_1.Int T V, TOPS_1.Int_isSubset T V, TOPS_1.Int_isOpen hT V, hV.2, TOPS_1.th16 hV.1⟩

/-- WAYBEL_9:21: Every element of OpenNeighborhoods p is a neighborhood of p. -/
theorem th21 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {p A : TarskiSet.{u}}
    (hA : A ∈ (YELLOW_6.OpenNeighborhoods T p).carrier) :
    CONNSP_2.isNeighborhoodOfPoint T p A := by
  have ⟨hAsub, hpA, hAop⟩ := YELLOW_6.th29 hA
  exact open_isNeighborhood hT hAsub hAop hpA

/-- WAYBEL_9:22: OpenNeighborhoods p is closed under binary intersection. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {p A B : TarskiSet.{u}}
    (hA : A ∈ (YELLOW_6.OpenNeighborhoods T p).carrier)
    (hB : B ∈ (YELLOW_6.OpenNeighborhoods T p).carrier) :
    A ∩ B ∈ (YELLOW_6.OpenNeighborhoods T p).carrier := by
  have ⟨hAsub, hpA, hAop⟩ := YELLOW_6.th29 hA
  have ⟨hBsub, hpB, hBop⟩ := YELLOW_6.th29 hB
  exact YELLOW_6.th30.mpr ⟨mem_binter_iff.mpr ⟨hpA, hpB⟩, hT.2.2 A B hAsub hBsub hAop hBop⟩

/-- WAYBEL_9:23: OpenNeighborhoods p is closed under binary union. -/
theorem th23 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) {p A B : TarskiSet.{u}}
    (hA : A ∈ (YELLOW_6.OpenNeighborhoods T p).carrier)
    (hB : B ∈ (YELLOW_6.OpenNeighborhoods T p).carrier) :
    A ∪ B ∈ (YELLOW_6.OpenNeighborhoods T p).carrier := by
  have ⟨hAsub, hpA, hAop⟩ := YELLOW_6.th29 hA
  have ⟨hBsub, _, hBop⟩ := YELLOW_6.th29 hB
  have hABop : PRE_TOPC.isOpen T (A ∪ B) := by
    have hu := hT.2.1 (TARSKI.upair A B)
      (fun z hz => (TARSKI.def2 A B z).mp hz |>.elim (· ▸ mem_bool_iff.mpr hAsub) (· ▸ mem_bool_iff.mpr hBsub))
      (fun z hz => (TARSKI.def2 A B z).mp hz |>.elim (· ▸ hAop) (· ▸ hBop))
    rwa [ZFMISC_1.th75] at hu
  exact YELLOW_6.th30.mpr ⟨mem_bunion_iff.mpr (Or.inl hpA), hABop⟩

/-- WAYBEL_9:24: If p ∈ Lim N, then p ∈ Cl (rng N.mapping). -/
theorem th24 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {p : TarskiSet.{u}}
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N) (hpLim : p ∈ YELLOW_6.Lim N) :
    p ∈ PRE_TOPC.Cl T (RELAT_1.rng N.mapping) := by
  have ⟨hpT, hall⟩ := YELLOW_6.def15.mp hpLim
  have hSsub : RELAT_1.rng N.mapping ⊆ T.carrier := rng_subset_target N.mapping_fn
  apply (PRE_TOPC.th15 hSsub hpT).mpr
  intro C _ hCcl hSC
  exact Classical.byContradiction fun hpC => by
    have hOp : PRE_TOPC.isOpen T (T.carrier \ C) := hCcl
    obtain ⟨i, hi, hge⟩ := hall (T.carrier \ C) (open_isNeighborhood hT XBOOLE_1.th36 hOp (mem_sdiff_iff.mpr ⟨hpT, hpC⟩))
    obtain ⟨j, hj, _, hij, _⟩ := hN.2.1 i i hi hi hi hi
    have hjDiff : FUNCT_1.apply N.mapping j ∈ T.carrier \ C := hge j hj hij
    have hjR : FUNCT_1.apply N.mapping j ∈ RELAT_1.rng N.mapping :=
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, (N.mapping_fn.2.1 hTne).symm ▸ hj, rfl⟩
    exact (mem_sdiff_iff.mp hjDiff).2 (hSC _ hjR)

private theorem open_preimage_of_continuous {S T : PRE_TOPC.TopStruct.{u}}
    (_hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {f V : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous S T f) (hVop : PRE_TOPC.isOpen T V) :
    PRE_TOPC.isOpen S (RELAT_1.invimage f V) := by
  have hVsub : V ⊆ T.carrier := mem_bool_iff.mp (T.topology_family V hVop)
  have hVc : PRE_TOPC.isClosed T (T.carrier \ V) := by
    show PRE_TOPC.isOpen T (T.carrier \ (T.carrier \ V))
    have heq : T.carrier \ (T.carrier \ V) = V := TARSKI.extensionality fun z => by
      rw [mem_sdiff_iff, mem_sdiff_iff]
      exact ⟨fun ⟨hzT, hn⟩ => Classical.byContradiction fun hzv => hn ⟨hzT, hzv⟩,
        fun hzv => ⟨hVsub z hzv, fun h => h.2 hzv⟩⟩
    rwa [heq]
  have hpreC : PRE_TOPC.isClosed S (RELAT_1.invimage f (T.carrier \ V)) :=
    hcont (T.carrier \ V) XBOOLE_1.th36 hVc
  have heq : S.carrier \ RELAT_1.invimage f (T.carrier \ V) = RELAT_1.invimage f V := by
    have hdom : RELAT_1.dom f = S.carrier := hf.2.1 hTne
    apply TARSKI.extensionality; intro z
    rw [mem_sdiff_iff, RELAT_1.def14, RELAT_1.def14]
    constructor
    · intro ⟨hzS, hnot⟩
      refine ⟨FUNCT_1.apply f z, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hzS, rfl⟩, ?_⟩
      exact Classical.byContradiction fun hnv => hnot ⟨FUNCT_1.apply f z,
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hzS, rfl⟩,
        mem_sdiff_iff.mpr ⟨fun_apply_mem hf hTne hzS, hnv⟩⟩
    · rintro ⟨w, hp, hwV⟩
      have ⟨hzdom, hval⟩ := (FUNCT_1.th1 hf.1.1.2).mp hp
      refine ⟨hdom ▸ hzdom, fun ⟨w', hp', hw'⟩ => ?_⟩
      have hval' := ((FUNCT_1.th1 hf.1.1.2).mp hp').2
      exact (mem_sdiff_iff.mp hw').2 ((hval'.trans hval.symm) ▸ hwV)
  rwa [← heq]

/-- WAYBEL_9:25: If f : T → T is continuous and p ∈ Lim N, then f.p ∈ Lim (f * N). -/
theorem th25 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {N : WAYBEL_0.NetStr T.toOneSorted} {f p : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f T.carrier T.carrier)
    (hcont : PRE_TOPC.isContinuous T T f) (hpLim : p ∈ YELLOW_6.Lim N) :
    FUNCT_1.apply f p ∈ YELLOW_6.Lim (compNet hTne hTne hf N) := by
  have ⟨hpT, hall⟩ := YELLOW_6.def15.mp hpLim
  have hfpT : FUNCT_1.apply f p ∈ T.carrier := fun_apply_mem hf hTne hpT
  refine YELLOW_6.def15.mpr ⟨hfpT, fun V hV => ?_⟩
  obtain ⟨O, _, hOop, hfpO, hOV⟩ := neighborhood_exists_open hT hV
  let W := RELAT_1.invimage f O
  have hWop : PRE_TOPC.isOpen T W := open_preimage_of_continuous hTne hTne hf hcont hOop
  have hWsub : W ⊆ T.carrier := mem_bool_iff.mp (T.topology_family W hWop)
  have hpW : p ∈ W := (RELAT_1.def14 f O p).mpr
    ⟨FUNCT_1.apply f p, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(hf.2.1 hTne).symm ▸ hpT, rfl⟩, hfpO⟩
  obtain ⟨i, hi, hge⟩ := hall W (open_isNeighborhood hT hWsub hWop hpW)
  refine ⟨i, hi, fun j hj hij => ?_⟩
  have hjW : FUNCT_1.apply N.mapping j ∈ W := hge j hj hij
  obtain ⟨w, hp, hwO⟩ := (RELAT_1.def14 f O _).mp hjW
  have hval : w = FUNCT_1.apply f (FUNCT_1.apply N.mapping j) := ((FUNCT_1.th1 hf.1.1.2).mp hp).2
  change FUNCT_1.apply (RELAT_1.comp N.mapping f) j ∈ V
  rw [FUNCT_1.th13 N.mapping_fn.1.1.2 hf.1.1.2 ((N.mapping_fn.2.1 hTne).symm ▸ hj)]
  exact hOV _ (hval ▸ hwO)

/-- WAYBEL_9:26: If x ∧ - is continuous and p ∈ Lim N, then x ∧ p ∈ Lim (x ∧ N). -/
theorem th26 {T : TopRelStr.{u}} (hTL : isTopLattice T)
    {N : WAYBEL_0.NetStr T.toRelStr.toOneSorted} {x p : TarskiSet.{u}} (hx : x ∈ T.carrier)
    (hcont : PRE_TOPC.isContinuous T.toTopStruct T.toTopStruct (WAYBEL_1.meetMap T.toRelStr x))
    (hpLim : p ∈ YELLOW_6.Lim (T := T.toTopStruct) N) :
    LATTICE3.posetMeet T.toRelStr x p ∈ YELLOW_6.Lim (T := T.toTopStruct) (WAYBEL_2.infNet hTL.1.1.1 x N) := by
  have hmf := WAYBEL_1.meetMap_isFunctionOf hTL.1.1 hx
  have h := th25 hTL.2 hTL.1.1.1 hmf hcont hpLim
  have heq : compNet hTL.1.1.1 hTL.1.1.1 hmf N = WAYBEL_2.infNet hTL.1.1.1 x N := th18 hTL.1.1 N hx
  rw [WAYBEL_1.meetMap_apply hTL.1.1 hx (YELLOW_6.Lim_subset (T := T.toTopStruct) N p hpLim)] at h
  exact heq ▸ h

/-- WAYBEL_9:27: In a Hausdorff TopLattice where every a ∧ - is continuous, uparrow x is closed. -/
theorem th27 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {x : TarskiSet.{u}} (hx : x ∈ S.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x)) :
    PRE_TOPC.isClosed S.toTopStruct (WAYBEL_0.uparrowPt S.toRelStr x) := by
  have hS := S.toTopStruct
  have hT := hTL.2
  have hmf := WAYBEL_1.meetMap_isFunctionOf hTL.1.1 hx
  -- In a Hausdorff space, {x} is closed!
  have hsing_closed : PRE_TOPC.isClosed S.toTopStruct (TARSKI.singleton x) := by
    show PRE_TOPC.isOpen S.toTopStruct (S.carrier \ TARSKI.singleton x)
    let U := AXIOMS.sep S.topology (fun O => O ⊆ S.carrier \ TARSKI.singleton x)
    have hUsub : U ⊆ S.topology := fun O hO => ((AXIOMS.sep_iff _ _ O).mp hO).1
    have heq : S.carrier \ TARSKI.singleton x = TARSKI.union U := by
      apply TARSKI.extensionality; intro y
      constructor
      · intro hy
        have ⟨hyS, hynx⟩ := mem_sdiff_iff.mp hy
        have hne : y ≠ x := fun h => hynx (mem_singleton_iff.mpr h)
        obtain ⟨G1, G2, hG1sub, _, hG1op, _, hyG1, hxG2, hdisj⟩ := hT2 y x (mem_isPoint hyS) (mem_isPoint hx) hne
        have hG1U : G1 ∈ U := (AXIOMS.sep_iff _ _ G1).mpr ⟨hG1op, fun z hz =>
          mem_sdiff_iff.mpr ⟨hG1sub z hz, fun hzx => by
            have h0 : z ∈ G1 ∩ G2 := mem_binter_iff.mpr ⟨hz, (mem_singleton_iff.mp hzx) ▸ hxG2⟩
            rw [hdisj] at h0; exact not_mem_empty _ h0⟩⟩
        exact (TARSKI.def4 U y).mpr ⟨G1, hyG1, hG1U⟩
      · intro hy
        obtain ⟨O, hyO, hOU⟩ := (TARSKI.def4 U y).mp hy
        exact ((AXIOMS.sep_iff _ _ O).mp hOU).2 y hyO
    rw [heq]
    exact hT.2.1 U (XBOOLE_1.th1 hUsub S.topology_family) hUsub
  rw [← th7 hTL.1.2.2.1 hTL.1.2.2.2.2 hTL.1.1 hx]
  exact hcont (TARSKI.singleton x) (fun z hz => (mem_singleton_iff.mp hz) ▸ hx) hsing_closed

/-- WAYBEL_9:28: In a Hausdorff TopLattice where x ∧ - is continuous, downarrow x is closed. -/
theorem th28 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {x : TarskiSet.{u}} (hx : x ∈ S.carrier)
    (hcont : PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x)) :
    PRE_TOPC.isClosed S.toTopStruct (WAYBEL_0.downarrowPt S.toRelStr x) := by
  have hP := hTL.1.2.2
  have hI := hTL.1.1
  have hmf := WAYBEL_1.meetMap_isFunctionOf hI hx
  show PRE_TOPC.isOpen S.toTopStruct (S.carrier \ WAYBEL_0.downarrowPt S.toRelStr x)
  let U := AXIOMS.sep S.topology (fun O => O ⊆ S.carrier \ WAYBEL_0.downarrowPt S.toRelStr x)
  have hUsub : U ⊆ S.topology := fun O hO => ((AXIOMS.sep_iff _ _ O).mp hO).1
  have heq : S.carrier \ WAYBEL_0.downarrowPt S.toRelStr x = TARSKI.union U := by
    apply TARSKI.extensionality; intro y
    constructor
    · intro hy
      have ⟨hyS, hynd⟩ := mem_sdiff_iff.mp hy
      have hm := LATTICE3.posetMeet_spec hI hx hyS
      have hne : LATTICE3.posetMeet S.toRelStr x y ≠ y := fun heq =>
        hynd ((WAYBEL_0.th17 hx hyS).mpr (heq ▸ hm.2.1))
      obtain ⟨G1, G2, _, hG2sub, hG1op, hG2op, hmG1, hyG2, hdisj⟩ := hT2 _ y (mem_isPoint hm.1) (mem_isPoint hyS) hne
      let W := G2 ∩ RELAT_1.invimage (WAYBEL_1.meetMap S.toRelStr x) G1
      have hpreOp : PRE_TOPC.isOpen S.toTopStruct (RELAT_1.invimage (WAYBEL_1.meetMap S.toRelStr x) G1) :=
        open_preimage_of_continuous hI.1 hI.1 hmf hcont hG1op
      have hWop : PRE_TOPC.isOpen S.toTopStruct W := hTL.2.2.2 _ _ hG2sub (mem_bool_iff.mp (S.topology_family _ hpreOp)) hG2op hpreOp
      have hyW : y ∈ W := mem_binter_iff.mpr ⟨hyG2, (RELAT_1.def14 _ G1 y).mpr
        ⟨LATTICE3.posetMeet S.toRelStr x y,
         (FUNCT_1.th1 hmf.1.1.2).mpr ⟨(hmf.2.1 hI.1).symm ▸ hyS, (WAYBEL_1.meetMap_apply hI hx hyS).symm⟩,
         hmG1⟩⟩
      have hWU : W ∈ U := (AXIOMS.sep_iff _ _ W).mpr ⟨hWop, fun z hzW => by
        have ⟨hzG2, hzPre⟩ := mem_binter_iff.mp hzW
        have hzS := hG2sub z hzG2
        refine mem_sdiff_iff.mpr ⟨hzS, fun hzd => ?_⟩
        obtain ⟨w, hp, hwG1⟩ := (RELAT_1.def14 _ G1 z).mp hzPre
        have hval : w = FUNCT_1.apply (WAYBEL_1.meetMap S.toRelStr x) z := ((FUNCT_1.th1 hmf.1.1.2).mp hp).2
        rw [WAYBEL_1.meetMap_apply hI hx hzS] at hval
        have hmz := LATTICE3.posetMeet_spec hI hx hzS
        have hz_eq : LATTICE3.posetMeet S.toRelStr x z = z :=
          hP.2.2 _ z hmz.1 hzS hmz.2.2.1 (hmz.2.2.2 z hzS ((WAYBEL_0.th17 hx hzS).mp hzd) (hP.1 z hzS))
        have h0 : z ∈ G1 ∩ G2 := mem_binter_iff.mpr ⟨(hz_eq ▸ hval) ▸ hwG1, hzG2⟩
        rw [hdisj] at h0; exact not_mem_empty _ h0⟩
      exact (TARSKI.def4 U y).mpr ⟨W, hyW, hWU⟩
    · intro hy
      obtain ⟨O, hyO, hOU⟩ := (TARSKI.def4 U y).mp hy
      exact ((AXIOMS.sep_iff _ _ O).mp hOU).2 y hyO
  rw [heq]
  exact hTL.2.2.1 U (XBOOLE_1.th1 hUsub S.topology_family) hUsub

/-- WAYBEL_9:def 9: p is a cluster point of net N iff N is often in every neighborhood of p. -/
def isAClusterPointOfNet {T : PRE_TOPC.TopStruct.{u}} (N : WAYBEL_0.NetStr T.toOneSorted)
    (p : TarskiSet.{u}) : Prop :=
  ∀ O, CONNSP_2.isNeighborhoodOfPoint T p O → WAYBEL_0.isOftenIn N O

/-- WAYBEL_9:29: Every limit point of a net N is a cluster point of N. -/
theorem th29 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted}
    (hN : WAYBEL_0.isNet N) {c : TarskiSet.{u}} (hcLim : c ∈ YELLOW_6.Lim N) :
    isAClusterPointOfNet N c := by
  have ⟨_, hall⟩ := YELLOW_6.def15.mp hcLim
  intro O hO i hi
  obtain ⟨i0, hi0, hge⟩ := hall O hO
  obtain ⟨j, hj, _, hij, hi0j⟩ := hN.2.1 i i0 hi hi0 hi hi0
  exact ⟨j, hj, hij, hge j hj hi0j⟩

/-- WAYBEL_9:30: Every net in a compact non-empty TopSpace has a cluster point. -/
theorem th30 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hcomp : COMPTS_1.isCompact T)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N) :
    ∃ c, c ∈ T.carrier ∧ isAClusterPointOfNet N c := by
  exact Classical.byContradiction fun hno => by
    let F := AXIOMS.sep T.topology (fun O => ¬ WAYBEL_0.isOftenIn N O)
    have hFsub : F ⊆ T.topology := fun O hO => ((AXIOMS.sep_iff _ _ O).mp hO).1
    have hFcov : SETFAM_1.isCover F T.carrier := fun p hpT => by
      have hnotcl : ¬ isAClusterPointOfNet N p := fun hcl => hno ⟨p, hpT, hcl⟩
      have hex : ∃ V, CONNSP_2.isNeighborhoodOfPoint T p V ∧ ¬ WAYBEL_0.isOftenIn N V :=
        Classical.byContradiction fun hna => hnotcl fun V hV =>
          Classical.byContradiction fun hnoV => hna ⟨V, hV, hnoV⟩
      obtain ⟨V, hV, hnotOft⟩ := hex
      obtain ⟨O, _, hOop, hpO, hOV⟩ := neighborhood_exists_open hT hV
      have hnotOftO : ¬ WAYBEL_0.isOftenIn N O := fun hoft => hnotOft fun i hi => by
        obtain ⟨j, hj, hij, hjO⟩ := hoft i hi
        exact ⟨j, hj, hij, hOV _ hjO⟩
      exact (TARSKI.def4 F p).mpr ⟨O, hpO, (AXIOMS.sep_iff _ _ O).mpr ⟨hOop, hnotOftO⟩⟩
    obtain ⟨G, _, hGF, hGcov, hGfin⟩ := hcomp F (XBOOLE_1.th1 hFsub T.topology_family) hFcov hFsub
    -- By finite induction on G, there exists i ∈ N such that ∀ j ≥ i, N.j ∉ ⋃ G!
    have hex_i : ∃ i, i ∈ N.carrier ∧ ∀ j, j ∈ N.carrier → ORDERS_2.le N.toRelStr i j →
        FUNCT_1.apply N.mapping j ∉ TARSKI.union G := by
      apply FINSET_1.sch_Finite (A := G) (fun H =>
        ∃ i, i ∈ N.carrier ∧ ∀ j, j ∈ N.carrier → ORDERS_2.le N.toRelStr i j →
          FUNCT_1.apply N.mapping j ∉ TARSKI.union H) hGfin
      · obtain ⟨i, hi⟩ := XBOOLE_0.th7 hN.2.2
        exact ⟨i, hi, fun _ _ _ h => by rw [ZFMISC_1.th2] at h; exact not_mem_empty _ h⟩
      · intro O H hOG _ ⟨i1, hi1, hH⟩
        have hnotO : ¬ WAYBEL_0.isOftenIn N O := ((AXIOMS.sep_iff _ _ O).mp (hGF O hOG)).2
        have hex2 : ∃ i2, i2 ∈ N.carrier ∧ ∀ j, j ∈ N.carrier → ORDERS_2.le N.toRelStr i2 j →
            FUNCT_1.apply N.mapping j ∉ O :=
          Classical.byContradiction fun hna => hnotO fun i hi =>
            Classical.byContradiction fun hnj => hna ⟨i, hi, fun j hj hij hjO => hnj ⟨j, hj, hij, hjO⟩⟩
        obtain ⟨i2, hi2, hO⟩ := hex2
        obtain ⟨i, hi, _, hi1i, hi2i⟩ := hN.2.1 i1 i2 hi1 hi2 hi1 hi2
        refine ⟨i, hi, fun j hj hij hjU => ?_⟩
        rw [ZFMISC_1.th78, ZFMISC_1.th25] at hjU
        rcases mem_bunion_iff.mp hjU with hjH | hjO
        · exact hH j hj (hN.1 i1 i j hi1 hi hj hi1i hij) hjH
        · exact hO j hj (hN.1 i2 i j hi2 hi hj hi2i hij) hjO
    obtain ⟨i, hi, hnotU⟩ := hex_i
    obtain ⟨j, hj, _, hij, _⟩ := hN.2.1 i i hi hi hi hi
    exact hnotU j hj hij (hGcov _ (fun_apply_mem N.mapping_fn hTne hj))

/-- WAYBEL_9:31: Every cluster point of a subnet M of N is a cluster point of N. -/
theorem th31 {T : PRE_TOPC.TopStruct.{u}} {N M : WAYBEL_0.NetStr T.toOneSorted}
    (hMN : YELLOW_6.isSubnet M N) {c : TarskiSet.{u}} (hcM : isAClusterPointOfNet M c) :
    isAClusterPointOfNet N c := by
  obtain ⟨_, hN, f, hf, hmap, hcof⟩ := hMN
  intro O hO i hi
  obtain ⟨n, hnM, hfn⟩ := hcof i hi
  obtain ⟨p, hpM, hnp, hpO⟩ := hcM O hO n hnM
  have hfpN : FUNCT_1.apply f p ∈ N.carrier := fun_apply_mem hf hN.2.2 hpM
  have hval : FUNCT_1.apply M.mapping p = FUNCT_1.apply N.mapping (FUNCT_1.apply f p) := by
    rw [hmap, FUNCT_1.th13 hf.1.1.2 N.mapping_fn.1.1.2 ((hf.2.1 hN.2.2).symm ▸ hpM)]
  exact ⟨FUNCT_1.apply f p, hfpN, hfn p hpM hnp, by show FUNCT_1.apply N.mapping (FUNCT_1.apply f p) ∈ O; rw [← hval]; exact hpO⟩

/-- WAYBEL_9:32: If x is a cluster point of a net N in T, then there exists a subnet M of N
with x ∈ Lim M. -/
theorem th32 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {N : WAYBEL_0.NetStr T.toOneSorted}
    (hN : WAYBEL_0.isNet N) {x : TarskiSet.{u}} (hx : x ∈ T.carrier)
    (hcl : isAClusterPointOfNet N x) :
    ∃ M : WAYBEL_0.NetStr T.toOneSorted, YELLOW_6.isSubnet M N ∧ x ∈ YELLOW_6.Lim M := by
  let ON := (YELLOW_6.OpenNeighborhoods T x).carrier
  let C := AXIOMS.sep (ZFMISC_1.product N.carrier ON) (fun p =>
    ∃ i U, p = TARSKI.pair i U ∧ FUNCT_1.apply N.mapping i ∈ U)
  have hCmem : ∀ i U, TARSKI.pair i U ∈ C ↔
      i ∈ N.carrier ∧ U ∈ ON ∧ FUNCT_1.apply N.mapping i ∈ U := fun i U => by
    unfold C; rw [AXIOMS.sep_iff, ZFMISC_1.th87]
    constructor
    · rintro ⟨⟨hi, hU⟩, i', U', heq, hmem⟩
      have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq; exact ⟨hi, hU, hmem⟩
    · rintro ⟨hi, hU, hmem⟩; exact ⟨⟨hi, hU⟩, i, U, rfl, hmem⟩
  let R := AXIOMS.sep (ZFMISC_1.product C C) (fun q =>
    ∃ i1 U1 i2 U2, q = TARSKI.pair (TARSKI.pair i1 U1) (TARSKI.pair i2 U2) ∧
      ORDERS_2.le N.toRelStr i1 i2 ∧ U2 ⊆ U1)
  have hRmem : ∀ i1 U1 i2 U2, TARSKI.pair i1 U1 ∈ C → TARSKI.pair i2 U2 ∈ C →
      (TARSKI.pair (TARSKI.pair i1 U1) (TARSKI.pair i2 U2) ∈ R ↔
        ORDERS_2.le N.toRelStr i1 i2 ∧ U2 ⊆ U1) := fun i1 U1 i2 U2 h1 h2 => by
    unfold R; rw [AXIOMS.sep_iff, ZFMISC_1.th87]
    constructor
    · rintro ⟨_, a, b, c, d, heq, hle, hsub⟩
      have ⟨he1, he2⟩ := XTUPLE_0.th1 heq
      have ⟨rfl, rfl⟩ := XTUPLE_0.th1 he1
      have ⟨rfl, rfl⟩ := XTUPLE_0.th1 he2
      exact ⟨hle, hsub⟩
    · rintro ⟨hle, hsub⟩; exact ⟨⟨h1, h2⟩, i1, U1, i2, U2, rfl, hle, hsub⟩
  let f := WAYBEL_2.mkFunc C N.carrier (fun p => XTUPLE_0.fst p)
  have hf_mem : ∀ p, p ∈ C → XTUPLE_0.fst p ∈ N.carrier := fun p hp => by
    rcases (AXIOMS.sep_iff _ _ p).mp hp with ⟨hpProd, i, U, rfl, _⟩
    rw [XTUPLE_0.fst_pair]; exact (ZFMISC_1.th87.mp hpProd).1
  have hf : FUNCT_2.isFunctionOf f C N.carrier := WAYBEL_2.mkFunc_isFunctionOf hf_mem
  have hf_apply : ∀ i U, TARSKI.pair i U ∈ C → FUNCT_1.apply f (TARSKI.pair i U) = i := fun i U h => by
    show FUNCT_1.apply (WAYBEL_2.mkFunc C N.carrier _) (TARSKI.pair i U) = i
    rw [WAYBEL_2.mkFunc_apply hf_mem h, XTUPLE_0.fst_pair]
  let M : WAYBEL_0.NetStr T.toOneSorted :=
    { carrier := C
      InternalRel := R
      internalRel_rel := fun q hq => ((AXIOMS.sep_iff _ _ q).mp hq).1
      mapping := RELAT_1.comp f N.mapping
      mapping_fn := by
        refine ⟨⟨FUNCT_1.comp_isFunction hf.1.1 N.mapping_fn.1.1, fun q hq => by
          obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) q hq
          obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hq
          exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp (hf.1.2 _ h1)).1,
            (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ h2)).2⟩⟩,
          fun _ => by
            apply TARSKI.extensionality; intro p
            rw [RELAT_1.dom_iff]
            constructor
            · rintro ⟨y, hp⟩
              obtain ⟨c, h1, _⟩ := (RELAT_1.def8 _ _ p y).mp hp
              exact (ZFMISC_1.th87.mp (hf.1.2 _ h1)).1
            · intro hpC
              have hfpN : FUNCT_1.apply f p ∈ N.carrier := fun_apply_mem hf hN.2.2 hpC
              exact ⟨FUNCT_1.apply N.mapping (FUNCT_1.apply f p),
                (RELAT_1.def8 _ _ p _).mpr ⟨FUNCT_1.apply f p,
                  (FUNCT_1.th1 hf.1.1.2).mpr ⟨(hf.2.1 hN.2.2).symm ▸ hpC, rfl⟩,
                  (FUNCT_1.th1 N.mapping_fn.1.1.2).mpr ⟨(N.mapping_fn.2.1 hTne).symm ▸ hfpN, rfl⟩⟩⟩,
          fun h0 => absurd h0 hTne⟩ }
  have hMnet : WAYBEL_0.isNet M := by
    refine ⟨?_, ?_, ?_⟩
    · intro p1 p2 p3 hp1 hp2 hp3 h12 h23
      obtain ⟨_, i1, U1, rfl, _⟩ := (AXIOMS.sep_iff _ _ p1).mp hp1
      obtain ⟨_, i2, U2, rfl, _⟩ := (AXIOMS.sep_iff _ _ p2).mp hp2
      obtain ⟨_, i3, U3, rfl, _⟩ := (AXIOMS.sep_iff _ _ p3).mp hp3
      have ⟨hi1, _, _⟩ := (hCmem i1 U1).mp hp1
      have ⟨hi2, _, _⟩ := (hCmem i2 U2).mp hp2
      have ⟨hi3, _, _⟩ := (hCmem i3 U3).mp hp3
      have ⟨h12i, h12U⟩ := (hRmem i1 U1 i2 U2 hp1 hp2).mp h12
      have ⟨h23i, h23U⟩ := (hRmem i2 U2 i3 U3 hp2 hp3).mp h23
      exact (hRmem i1 U1 i3 U3 hp1 hp3).mpr ⟨hN.1 i1 i2 i3 hi1 hi2 hi3 h12i h23i, XBOOLE_1.th1 h23U h12U⟩
    · intro p1 p2 hp1 hp2 _ _
      obtain ⟨_, i1, U1, rfl, _⟩ := (AXIOMS.sep_iff _ _ p1).mp hp1
      obtain ⟨_, i2, U2, rfl, _⟩ := (AXIOMS.sep_iff _ _ p2).mp hp2
      have ⟨hi1, hU1, _⟩ := (hCmem i1 U1).mp hp1
      have ⟨hi2, hU2, _⟩ := (hCmem i2 U2).mp hp2
      obtain ⟨i0, hi0, _, hi10, hi20⟩ := hN.2.1 i1 i2 hi1 hi2 hi1 hi2
      have hU12 : U1 ∩ U2 ∈ ON := th22 hT hU1 hU2
      obtain ⟨j, hj, hi0j, hjU12⟩ := hcl (U1 ∩ U2) (th21 hT hU12) i0 hi0
      have hjC : TARSKI.pair j (U1 ∩ U2) ∈ C := (hCmem j (U1 ∩ U2)).mpr ⟨hj, hU12, hjU12⟩
      exact ⟨TARSKI.pair j (U1 ∩ U2), hjC, hjC,
        (hRmem i1 U1 j (U1 ∩ U2) hp1 hjC).mpr ⟨hN.1 i1 i0 j hi1 hi0 hj hi10 hi0j, XBOOLE_1.th17⟩,
        (hRmem i2 U2 j (U1 ∩ U2) hp2 hjC).mpr ⟨hN.1 i2 i0 j hi2 hi0 hj hi20 hi0j, fun _ h => (mem_binter_iff.mp h).2⟩⟩
    · obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
      have hTon : T.carrier ∈ ON := YELLOW_6.th30.mpr ⟨hx, hT.1⟩
      have hpC : TARSKI.pair i0 T.carrier ∈ C :=
        (hCmem i0 T.carrier).mpr ⟨hi0, hTon, fun_apply_mem N.mapping_fn hTne hi0⟩
      intro h0; rw [STRUCT_0.isEmpty] at h0; change C = ∅ at h0; rw [h0] at hpC; exact not_mem_empty _ hpC
  have hsub : YELLOW_6.isSubnet M N := by
    refine ⟨hMnet, hN, f, hf, rfl, fun m hm => ?_⟩
    have hTon : T.carrier ∈ ON := YELLOW_6.th30.mpr ⟨hx, hT.1⟩
    have hmC : TARSKI.pair m T.carrier ∈ C :=
      (hCmem m T.carrier).mpr ⟨hm, hTon, fun_apply_mem N.mapping_fn hTne hm⟩
    refine ⟨TARSKI.pair m T.carrier, hmC, fun p hp hle => ?_⟩
    rcases (AXIOMS.sep_iff _ _ p).mp hp with ⟨_, i, U, rfl, _⟩
    rw [hf_apply i U hp]
    exact ((hRmem m T.carrier i U hmC hp).mp hle).1
  have hLim : x ∈ YELLOW_6.Lim M := by
    refine YELLOW_6.def15.mpr ⟨hx, fun V hV => ?_⟩
    obtain ⟨O, _, hOop, hxO, hOV⟩ := neighborhood_exists_open hT hV
    have hOon : O ∈ ON := YELLOW_6.th30.mpr ⟨hxO, hOop⟩
    obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
    obtain ⟨i1, hi1, _, hi1O⟩ := hcl O (th21 hT hOon) i0 hi0
    have h1C : TARSKI.pair i1 O ∈ C := (hCmem i1 O).mpr ⟨hi1, hOon, hi1O⟩
    refine ⟨TARSKI.pair i1 O, h1C, fun p hp hle => ?_⟩
    rcases (AXIOMS.sep_iff _ _ p).mp hp with ⟨_, j, U, rfl, hjU⟩
    have hUO := ((hRmem i1 O j U h1C hp).mp hle).2
    change FUNCT_1.apply (RELAT_1.comp f N.mapping) (TARSKI.pair j U) ∈ V
    rw [FUNCT_1.th13 hf.1.1.2 N.mapping_fn.1.1.2 ((hf.2.1 hN.2.2).symm ▸ hp), hf_apply j U hp]
    exact hOV _ (hUO _ hjU)
  exact ⟨M, hsub, hLim⟩

/-- WAYBEL_9:33: In a compact TopSpace, if a net N has a unique cluster point s, then s ∈ Lim N. -/
theorem th33 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hcomp : COMPTS_1.isCompact T)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    (huniq : ∀ c d, c ∈ T.carrier → d ∈ T.carrier →
      isAClusterPointOfNet N c → isAClusterPointOfNet N d → c = d)
    {s : TarskiSet.{u}} (hs : s ∈ T.carrier) (hscl : isAClusterPointOfNet N s) :
    s ∈ YELLOW_6.Lim N := by
  refine YELLOW_6.def15.mpr ⟨hs, fun V hV => ?_⟩
  obtain ⟨O, hOsub, hOop, hsO, hOV⟩ := neighborhood_exists_open hT hV
  exact Classical.byContradiction fun hnotEv => by
    -- N is not eventually in V, hence not eventually in O; build subnet M on { j ∈ N | N.j ∉ O }!
    let C := AXIOMS.sep N.carrier (fun j => FUNCT_1.apply N.mapping j ∉ O)
    have hCsub : C ⊆ N.carrier := fun j hj => ((AXIOMS.sep_iff _ _ j).mp hj).1
    have hcof : ∀ i, i ∈ N.carrier → ∃ j, j ∈ C ∧ ORDERS_2.le N.toRelStr i j := fun i hi =>
      Classical.byContradiction fun hno => hnotEv ⟨i, hi, fun j hj hij =>
        hOV _ (Classical.byContradiction fun hjO => hno ⟨j, (AXIOMS.sep_iff _ _ j).mpr ⟨hj, hjO⟩, hij⟩)⟩
    let M : WAYBEL_0.NetStr T.toOneSorted :=
      { toRelStr := YELLOW_0.subrelstr N.toRelStr C
        mapping := RELAT_1.restrict N.mapping C
        mapping_fn := by
          refine ⟨⟨FUNCT_1.restrict_isFunction N.mapping_fn.1.1, fun p hp => by
            obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation N.mapping C) p hp
            have ⟨haC, hpN⟩ := (RELAT_1.def11 N.mapping C a b).mp hp
            exact ZFMISC_1.th87.mpr ⟨haC, (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hpN)).2⟩⟩,
            fun _ => by rw [RELAT_1.th61, N.mapping_fn.2.1 hTne, XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 hCsub,
            fun h0 => absurd h0 hTne⟩ }
    have hle : ∀ a b, a ∈ C → b ∈ C → (ORDERS_2.le M.toRelStr a b ↔ ORDERS_2.le N.toRelStr a b) := fun a b ha hb => by
      change TARSKI.pair a b ∈ N.InternalRel ∩ ZFMISC_1.product C C ↔ TARSKI.pair a b ∈ N.InternalRel
      rw [mem_binter_iff]; exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩⟩
    have hMnet : WAYBEL_0.isNet M := by
      refine ⟨fun a b c ha hb hc hab hbc => (hle a c ha hc).mpr
          (hN.1 a b c (hCsub a ha) (hCsub b hb) (hCsub c hc) ((hle a b ha hb).mp hab) ((hle b c hb hc).mp hbc)),
        fun a b ha hb _ _ => by
          obtain ⟨i0, hi0, _, hai0, hbi0⟩ := hN.2.1 a b (hCsub a ha) (hCsub b hb) (hCsub a ha) (hCsub b hb)
          obtain ⟨j, hjC, hi0j⟩ := hcof i0 hi0
          exact ⟨j, hjC, hjC, (hle a j ha hjC).mpr (hN.1 a i0 j (hCsub a ha) hi0 (hCsub j hjC) hai0 hi0j),
            (hle b j hb hjC).mpr (hN.1 b i0 j (hCsub b hb) hi0 (hCsub j hjC) hbi0 hi0j)⟩,
        fun h0 => by
          obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
          obtain ⟨j, hjC, _⟩ := hcof i0 hi0
          rw [STRUCT_0.isEmpty] at h0; change C = ∅ at h0; rw [h0] at hjC; exact not_mem_empty _ hjC⟩
    have hMsub : YELLOW_6.isSubnet M N := by
      have hinc : FUNCT_2.isFunctionOf (RELAT_1.id C) C N.carrier :=
        ⟨⟨FUNCT_1.id_isFunction C, fun p hp => by
          obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation C) p hp
          have ⟨ha, hab⟩ := (RELAT_1.def10 C a b).mp hp
          exact ZFMISC_1.th87.mpr ⟨ha, hCsub b (hab ▸ ha)⟩⟩,
         fun _ => RELAT_1.id_dom C, fun h0 => absurd h0 hN.2.2⟩
      refine ⟨hMnet, hN, RELAT_1.id C, hinc, ?_, fun m hm => ?_⟩
      · apply TARSKI.extensionality; intro p
        constructor
        · intro hp
          obtain ⟨a, b, rfl⟩ := (RELAT_1.restrict_isRelation N.mapping C) p hp
          have ⟨haC, hpN⟩ := (RELAT_1.def11 N.mapping C a b).mp hp
          exact (RELAT_1.def8 _ _ a b).mpr ⟨a, (RELAT_1.def10 C a a).mpr ⟨haC, rfl⟩, hpN⟩
        · intro hp
          obtain ⟨a, b, rfl⟩ := (RELAT_1.comp_isRelation _ _) p hp
          obtain ⟨c, h1, h2⟩ := (RELAT_1.def8 _ _ a b).mp hp
          have ⟨haC, hac⟩ := (RELAT_1.def10 C a c).mp h1
          subst hac
          exact (RELAT_1.def11 N.mapping C a b).mpr ⟨haC, h2⟩
      · obtain ⟨j, hjC, hmj⟩ := hcof m hm
        refine ⟨j, hjC, fun q hq hjq => ?_⟩
        have hid : FUNCT_1.apply (RELAT_1.id C) q = q := FUNCT_1.th18 hq
        rw [hid]
        exact hN.1 m j q hm (hCsub j hjC) (hCsub q hq) hmj ((hle j q hjC hq).mp hjq)
    obtain ⟨c, hcT, hcM⟩ := th30 hT hTne hcomp hMnet
    have hc_eq_s : c = s := huniq c s hcT hs (th31 hMsub hcM) hscl
    subst hc_eq_s
    obtain ⟨i0, hi0C⟩ := XBOOLE_0.th7 hMnet.2.2
    obtain ⟨j, hjC, _, hjO⟩ := hcM O (open_isNeighborhood hT hOsub hOop hsO) i0 hi0C
    have hval : FUNCT_1.apply M.mapping j = FUNCT_1.apply N.mapping j := FUNCT_1.th49 N.mapping_fn.1.1.2 hjC
    have hjO' : FUNCT_1.apply M.mapping j ∈ O := hjO
    rw [hval] at hjO'
    exact ((AXIOMS.sep_iff _ _ j).mp hjC).2 hjO'

/-- WAYBEL_9:34: If c is a cluster point of N, A is closed, and rng N ⊆ A, then c ∈ A. -/
theorem th34 {S : PRE_TOPC.TopStruct.{u}} (hS : PRE_TOPC.isTopSpace S) {N : WAYBEL_0.NetStr S.toOneSorted}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N)
    {c A : TarskiSet.{u}} (hc : c ∈ S.carrier) (hcl : isAClusterPointOfNet N c)
    (hAcl : PRE_TOPC.isClosed S A) (hrng : RELAT_1.rng N.mapping ⊆ A) :
    c ∈ A := by
  exact Classical.byContradiction fun hcA => by
    have hOp : PRE_TOPC.isOpen S (S.carrier \ A) := hAcl
    have hNbh : CONNSP_2.isNeighborhoodOfPoint S c (S.carrier \ A) :=
      open_isNeighborhood hS XBOOLE_1.th36 hOp (mem_sdiff_iff.mpr ⟨hc, hcA⟩)
    obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
    obtain ⟨j, hj, _, hjDiff⟩ := hcl (S.carrier \ A) hNbh i0 hi0
    have hjR : FUNCT_1.apply N.mapping j ∈ RELAT_1.rng N.mapping :=
      (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨j, (N.mapping_fn.2.1 hSne).symm ▸ hj, rfl⟩
    exact (mem_sdiff_iff.mp hjDiff).2 (hrng _ hjR)

private theorem cluster_point_of_truncate {T : PRE_TOPC.TopStruct.{u}}
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N)
    {i c : TarskiSet.{u}} (hi : i ∈ N.carrier) (hcl : isAClusterPointOfNet N c) :
    isAClusterPointOfNet (truncateNet N i) c := by
  intro O hO k hk
  have hkN := th13 N i k hk
  obtain ⟨j, hjN, hkj, hjO⟩ := hcl O hO k hkN
  have hij : ORDERS_2.le N.toRelStr i j := hN.1 i k j hi hkN hjN ((AXIOMS.sep_iff _ _ k).mp hk).2 hkj
  have hjC : j ∈ (truncateNet N i).carrier := (AXIOMS.sep_iff _ _ j).mpr ⟨hjN, hij⟩
  have hle : ORDERS_2.le (truncateNet N i).toRelStr k j :=
    mem_binter_iff.mpr ⟨hkj, ZFMISC_1.th87.mpr ⟨hk, hjC⟩⟩
  exact ⟨j, hjC, hle, by show FUNCT_1.apply (truncateNet N i).mapping j ∈ O; rw [th15 hjC]; exact hjO⟩

/-- WAYBEL_9:Lm5: If N is eventually-directed and c is a cluster point of N, then c is an upper bound of rng N. -/
theorem lm5 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    (hed : WAYBEL_0.isEventuallyDirected N) {c : TarskiSet.{u}} (hc : c ∈ S.carrier)
    (hcl : isAClusterPointOfNet N c) :
    LATTICE3.isSetLEThan S.toRelStr (RELAT_1.rng N.mapping) c := by
  intro y hyS hyR
  obtain ⟨i, hidom, hy_eq⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hyR
  have hi : i ∈ N.carrier := (N.mapping_fn.2.1 hTL.1.1.1) ▸ hidom
  obtain ⟨i0, hi0, hge⟩ := hed i hi
  have hTrNet : WAYBEL_0.isNet (truncateNet N i0) := (th17 hTL.1.1.1 hN hi0).1
  have hrng_sub : RELAT_1.rng (truncateNet N i0).mapping ⊆ WAYBEL_0.uparrowPt S.toRelStr y := by
    intro z hzR
    obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 (truncateNet N i0).mapping_fn.1.1.2).mp hzR
    have hjC : j ∈ (truncateNet N i0).carrier := ((truncateNet N i0).mapping_fn.2.1 hTL.1.1.1) ▸ hjdom
    have hjN := th13 N i0 j hjC
    have hi0j := ((AXIOMS.sep_iff _ _ j).mp hjC).2
    have hval := hge j hjN hi0j
    have hle : y ≤[S.toRelStr] FUNCT_1.apply N.mapping j := by
      have ⟨_, _, _, hEq, hle'⟩ := (AXIOMS.sep_iff _ _ _).mp hval
      dsimp only [WAYBEL_0.netApply] at hEq hle'
      rw [hy_eq, hEq]; exact hle'
    rw [th15 hjC]
    exact (WAYBEL_0.th18 hyS (fun_apply_mem N.mapping_fn hTL.1.1.1 hjN)).mpr hle
  have hcU : c ∈ WAYBEL_0.uparrowPt S.toRelStr y :=
    WAYBEL_9.th34 hTL.2 hTL.1.1.1 hTrNet hc (cluster_point_of_truncate hN hi0 hcl) (th27 hTL hT2 hyS (hcont y hyS)) hrng_sub
  exact (WAYBEL_0.th18 hyS hc).mp hcU

/-- WAYBEL_9:Lm6: If c is a cluster point of N and rng N ≤ b, then c ≤ b. -/
theorem lm6 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    {c b : TarskiSet.{u}} (hc : c ∈ S.carrier) (hb : b ∈ S.carrier)
    (hcl : isAClusterPointOfNet N c) (hub : LATTICE3.isSetLEThan S.toRelStr (RELAT_1.rng N.mapping) b) :
    c ≤[S.toRelStr] b := by
  have hrng_sub : RELAT_1.rng N.mapping ⊆ WAYBEL_0.downarrowPt S.toRelStr b := fun y hyR =>
    (WAYBEL_0.th17 hb (rng_subset_target N.mapping_fn y hyR)).mpr
      (hub y (rng_subset_target N.mapping_fn y hyR) hyR)
  have hcD : c ∈ WAYBEL_0.downarrowPt S.toRelStr b :=
    WAYBEL_9.th34 hTL.2 hTL.1.1.1 hN hc hcl (th28 hTL hT2 hb (hcont b hb)) hrng_sub
  exact (WAYBEL_0.th17 hb hc).mp hcD

/-- WAYBEL_9:35: If N is eventually-directed and c is a cluster point of N, then c = sup N (and ex_sup_of N). -/
theorem th35 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    (hed : WAYBEL_0.isEventuallyDirected N) {c : TarskiSet.{u}} (hc : c ∈ S.carrier)
    (hcl : isAClusterPointOfNet N c) :
    c = WAYBEL_2.supNet N ∧ exSupOfNet N :=
  (YELLOW_0.th30 hTL.1.2.2.2.2 hc (RELAT_1.rng N.mapping)).mpr
    ⟨lm5 hTL hT2 hN hcont hed hc hcl, fun _ hb hub => lm6 hTL hT2 hN hcont hc hb hcl hub⟩

/-- WAYBEL_9:Lm7: If N is eventually-filtered and c is a cluster point of N, then c is a lower bound of rng N. -/
theorem lm7 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    (hef : WAYBEL_0.isEventuallyFiltered N) {c : TarskiSet.{u}} (hc : c ∈ S.carrier)
    (hcl : isAClusterPointOfNet N c) :
    LATTICE3.isLEThan S.toRelStr c (RELAT_1.rng N.mapping) := by
  intro y hyS hyR
  obtain ⟨i, hidom, hy_eq⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hyR
  have hi : i ∈ N.carrier := (N.mapping_fn.2.1 hTL.1.1.1) ▸ hidom
  obtain ⟨i0, hi0, hge⟩ := hef i hi
  have hTrNet : WAYBEL_0.isNet (truncateNet N i0) := (th17 hTL.1.1.1 hN hi0).1
  have hrng_sub : RELAT_1.rng (truncateNet N i0).mapping ⊆ WAYBEL_0.downarrowPt S.toRelStr y := by
    intro z hzR
    obtain ⟨j, hjdom, rfl⟩ := (FUNCT_1.def3 (truncateNet N i0).mapping_fn.1.1.2).mp hzR
    have hjC : j ∈ (truncateNet N i0).carrier := ((truncateNet N i0).mapping_fn.2.1 hTL.1.1.1) ▸ hjdom
    have hjN := th13 N i0 j hjC
    have hi0j := ((AXIOMS.sep_iff _ _ j).mp hjC).2
    have hval := hge j hjN hi0j
    have hle : FUNCT_1.apply N.mapping j ≤[S.toRelStr] y := by
      have ⟨_, _, _, hEq, hle'⟩ := (AXIOMS.sep_iff _ _ _).mp hval
      dsimp only [WAYBEL_0.netApply] at hEq hle'
      rw [hy_eq, hEq]; exact hle'
    rw [th15 hjC]
    exact (WAYBEL_0.th17 hyS (fun_apply_mem N.mapping_fn hTL.1.1.1 hjN)).mpr hle
  have hcD : c ∈ WAYBEL_0.downarrowPt S.toRelStr y :=
    WAYBEL_9.th34 hTL.2 hTL.1.1.1 hTrNet hc (cluster_point_of_truncate hN hi0 hcl) (th28 hTL hT2 hyS (hcont y hyS)) hrng_sub
  exact (WAYBEL_0.th17 hyS hc).mp hcD

/-- WAYBEL_9:Lm8: If c is a cluster point of N and b ≤ rng N, then b ≤ c. -/
theorem lm8 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    {c b : TarskiSet.{u}} (hc : c ∈ S.carrier) (hb : b ∈ S.carrier)
    (hcl : isAClusterPointOfNet N c) (hlb : LATTICE3.isLEThan S.toRelStr b (RELAT_1.rng N.mapping)) :
    b ≤[S.toRelStr] c := by
  have hrng_sub : RELAT_1.rng N.mapping ⊆ WAYBEL_0.uparrowPt S.toRelStr b := fun y hyR =>
    (WAYBEL_0.th18 hb (rng_subset_target N.mapping_fn y hyR)).mpr
      (hlb y (rng_subset_target N.mapping_fn y hyR) hyR)
  have hcU : c ∈ WAYBEL_0.uparrowPt S.toRelStr b :=
    WAYBEL_9.th34 hTL.2 hTL.1.1.1 hN hc hcl (th27 hTL hT2 hb (hcont b hb)) hrng_sub
  exact (WAYBEL_0.th18 hb hc).mp hcU

/-- WAYBEL_9:36: If N is eventually-filtered and c is a cluster point of N, then c = inf N (and ex_inf_of N). -/
theorem th36 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    (hef : WAYBEL_0.isEventuallyFiltered N) {c : TarskiSet.{u}} (hc : c ∈ S.carrier)
    (hcl : isAClusterPointOfNet N c) :
    c = netInf N ∧ exInfOfNet N :=
  (YELLOW_0.th31 hTL.1.2.2.2.2 hc (RELAT_1.rng N.mapping)).mpr
    ⟨lm7 hTL hT2 hN hcont hef hc hcl, fun _ hb hlb => lm8 hTL hT2 hN hcont hc hb hcl hlb⟩

private theorem Lim_unique_of_T2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) (hT2 : PRE_TOPC.isT2 T)
    {N : WAYBEL_0.NetStr T.toOneSorted} (hN : WAYBEL_0.isNet N) {a b : TarskiSet.{u}}
    (ha : a ∈ YELLOW_6.Lim N) (hb : b ∈ YELLOW_6.Lim N) : a = b := by
  have ⟨haT, haLim⟩ := YELLOW_6.def15.mp ha
  have ⟨hbT, hbLim⟩ := YELLOW_6.def15.mp hb
  exact Classical.byContradiction fun hne => by
    obtain ⟨G1, G2, hG1sub, hG2sub, hG1op, hG2op, haG1, hbG2, hdisj⟩ := hT2 a b (mem_isPoint haT) (mem_isPoint hbT) hne
    obtain ⟨i1, hi1, hge1⟩ := haLim G1 (open_isNeighborhood hT hG1sub hG1op haG1)
    obtain ⟨i2, hi2, hge2⟩ := hbLim G2 (open_isNeighborhood hT hG2sub hG2op hbG2)
    obtain ⟨j, hj, _, hi1j, hi2j⟩ := hN.2.1 i1 i2 hi1 hi2 hi1 hi2
    have h0 : FUNCT_1.apply N.mapping j ∈ G1 ∩ G2 := mem_binter_iff.mpr ⟨hge1 j hj hi1j, hge2 j hj hi2j⟩
    rw [hdisj] at h0; exact not_mem_empty _ h0

/-- WAYBEL_9:37: If a Hausdorff TopLattice S has ex_sup_of N and sup N ∈ Lim N for every
eventually-directed net N, and every x ∧ - is continuous, then S is meet-continuous. -/
theorem th37 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    (hed_lim : ∀ N : WAYBEL_0.NetStr S.toRelStr.toOneSorted, WAYBEL_0.isNet N → WAYBEL_0.isEventuallyDirected N →
      exSupOfNet N ∧ WAYBEL_2.supNet N ∈ YELLOW_6.Lim (T := S.toTopStruct) N)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x)) :
    WAYBEL_2.isMeetContinuous S.toRelStr := by
  have hP := hTL.1.2.2
  have hI := hTL.1.1
  have hup : WAYBEL_0.isUpComplete S.toRelStr := by
    intro D hDsub hDne hDdir
    have hfn : FUNCT_2.isFunctionOf (RELAT_1.id D) D S.carrier :=
      ⟨⟨FUNCT_1.id_isFunction D, fun p hp => by
        obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation D) p hp
        have ⟨ha, hab⟩ := (RELAT_1.def10 D a b).mp hp
        exact ZFMISC_1.th87.mpr ⟨ha, hDsub b (hab ▸ ha)⟩⟩,
       fun _ => RELAT_1.id_dom D, fun h0 => absurd h0 hI.1⟩
    let N : WAYBEL_0.NetStr S.toRelStr.toOneSorted :=
      { toRelStr := YELLOW_0.subrelstr S.toRelStr D, mapping := RELAT_1.id D, mapping_fn := hfn }
    have hNnet := lm3 hP.1 hP.2.1 hDsub hDne hDdir hfn
    have hNed : WAYBEL_0.isEventuallyDirected N := by
      intro i hi
      refine ⟨i, hi, fun j hj hij => ?_⟩
      have hni : WAYBEL_0.netApply N i = i := FUNCT_1.th18 hi
      have hnj : WAYBEL_0.netApply N j = j := FUNCT_1.th18 hj
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hnj.symm ▸ hDsub j hj, j, hj, rfl, hni.symm ▸ hnj.symm ▸ (mem_binter_iff.mp hij).1⟩
    have hex := (hed_lim N hNnet hNed).1
    have hrng : RELAT_1.rng N.mapping = D := RELAT_1.id_rng D
    rw [exSupOfNet, hrng] at hex
    exact (YELLOW_0.th15 hP.2.2 D).mp hex
  refine ⟨hup, th9 hP.1 hP.2.1 hI.1 fun x hx N hN hNed => ?_⟩
  have h1 := (hed_lim N hN hNed).2
  have hlim1 : LATTICE3.posetMeet S.toRelStr x (WAYBEL_2.supNet N) ∈ YELLOW_6.Lim (WAYBEL_2.infNet hI.1 x N) :=
    th26 hTL hx (hcont x hx) h1
  have hxN_ed : WAYBEL_0.isEventuallyDirected (WAYBEL_2.infNet hI.1 x N) := by
    intro i hi
    obtain ⟨i0, hi0, hge⟩ := hNed i hi
    refine ⟨i0, hi0, fun j hj hij => ?_⟩
    have hval := hge j hj hij
    have hle : FUNCT_1.apply N.mapping i ≤[S.toRelStr] FUNCT_1.apply N.mapping j := by
      have ⟨_, _, _, hEq, hle0⟩ := (AXIOMS.sep_iff _ _ _).mp hval
      dsimp only [WAYBEL_0.netApply] at hEq hle0
      rw [hEq]; exact hle0
    have hni := fun_apply_mem N.mapping_fn hI.1 hi
    have hnj := fun_apply_mem N.mapping_fn hI.1 hj
    have hmi := LATTICE3.posetMeet_spec hI hx hni
    have hmj := LATTICE3.posetMeet_spec hI hx hnj
    have hle' : LATTICE3.posetMeet S.toRelStr x (FUNCT_1.apply N.mapping i) ≤[S.toRelStr]
        LATTICE3.posetMeet S.toRelStr x (FUNCT_1.apply N.mapping j) :=
      hmj.2.2.2 _ hmi.1 hmi.2.1 (hP.2.1 _ _ _ hmi.1 hni hnj hmi.2.2.1 hle)
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨?_, j, hj, rfl, ?_⟩
    · show FUNCT_1.apply (WAYBEL_2.infNet hI.1 x N).mapping j ∈ S.carrier
      rw [WAYBEL_2.infNet_apply hI hx N hj]; exact hmj.1
    · show ORDERS_2.le S.toRelStr (FUNCT_1.apply (WAYBEL_2.infNet hI.1 x N).mapping i)
        (FUNCT_1.apply (WAYBEL_2.infNet hI.1 x N).mapping j)
      rw [WAYBEL_2.infNet_apply hI hx N hi, WAYBEL_2.infNet_apply hI hx N hj]; exact hle'
  have hlim2 := (hed_lim (WAYBEL_2.infNet hI.1 x N) (th10 hI.1 x hN) hxN_ed).2
  have heq := Lim_unique_of_T2 hTL.2 hT2 (th10 hI.1 x hN) hlim1 hlim2
  have hrng_eq : RELAT_1.rng (WAYBEL_2.infNet hI.1 x N).mapping =
      YELLOW_4.subsetMeet S.toRelStr (TARSKI.singleton x) (RELAT_1.rng N.mapping) := by
    apply TARSKI.extensionality; intro z
    rw [YELLOW_4.mem_subsetMeet_iff hI]
    constructor
    · intro hzR
      obtain ⟨i, hidom, rfl⟩ := (FUNCT_1.def3 (WAYBEL_2.infNet hI.1 x N).mapping_fn.1.1.2).mp hzR
      have hi : i ∈ N.carrier := ((WAYBEL_2.infNet hI.1 x N).mapping_fn.2.1 hI.1) ▸ hidom
      rw [WAYBEL_2.infNet_apply hI hx N hi]
      exact ⟨x, FUNCT_1.apply N.mapping i, hx, fun_apply_mem N.mapping_fn hI.1 hi,
        mem_singleton_iff.mpr rfl,
        (FUNCT_1.def3 N.mapping_fn.1.1.2).mpr ⟨i, (N.mapping_fn.2.1 hI.1).symm ▸ hi, rfl⟩, rfl⟩
    · rintro ⟨a, b, _, _, haS, hbR, rfl⟩
      have ha_eq : a = x := mem_singleton_iff.mp haS
      rw [ha_eq]
      obtain ⟨i, hidom, rfl⟩ := (FUNCT_1.def3 N.mapping_fn.1.1.2).mp hbR
      have hi : i ∈ N.carrier := (N.mapping_fn.2.1 hI.1) ▸ hidom
      rw [← WAYBEL_2.infNet_apply hI hx N hi]
      exact (FUNCT_1.def3 (WAYBEL_2.infNet hI.1 x N).mapping_fn.1.1.2).mpr
        ⟨i, ((WAYBEL_2.infNet hI.1 x N).mapping_fn.2.1 hI.1).symm ▸ hi, rfl⟩
  change _ = YELLOW_0.sup (RELAT_1.rng (WAYBEL_2.infNet hI.1 x N).mapping) S.toRelStr at heq
  rwa [hrng_eq] at heq

/-- WAYBEL_9:38: In a compact Hausdorff TopLattice with continuous x ∧ -,
every eventually-directed net N has ex_sup_of N and sup N ∈ Lim N. -/
theorem th38 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    (hcomp : COMPTS_1.isCompact S.toTopStruct)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hed : WAYBEL_0.isEventuallyDirected N) :
    exSupOfNet N ∧ WAYBEL_2.supNet N ∈ YELLOW_6.Lim (T := S.toTopStruct) N := by
  obtain ⟨c, hc, hcl⟩ := th30 hTL.2 hTL.1.1.1 hcomp hN
  have ⟨hc_eq, hex⟩ := th35 hTL hT2 hN hcont hed hc hcl
  have huniq : ∀ a b, a ∈ S.carrier → b ∈ S.carrier →
      isAClusterPointOfNet N a → isAClusterPointOfNet N b → a = b := fun a b ha hb haCl hbCl =>
    (th35 hTL hT2 hN hcont hed ha haCl).1.trans (th35 hTL hT2 hN hcont hed hb hbCl).1.symm
  exact ⟨hex, hc_eq ▸ th33 hTL.2 hTL.1.1.1 hcomp hN huniq hc hcl⟩

/-- WAYBEL_9:39: In a compact Hausdorff TopLattice with continuous x ∧ -,
every eventually-filtered net N has ex_inf_of N and inf N ∈ Lim N. -/
theorem th39 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    (hcomp : COMPTS_1.isCompact S.toTopStruct)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x))
    {N : WAYBEL_0.NetStr S.toRelStr.toOneSorted} (hN : WAYBEL_0.isNet N)
    (hef : WAYBEL_0.isEventuallyFiltered N) :
    exInfOfNet N ∧ netInf N ∈ YELLOW_6.Lim (T := S.toTopStruct) N := by
  obtain ⟨c, hc, hcl⟩ := th30 hTL.2 hTL.1.1.1 hcomp hN
  have ⟨hc_eq, hex⟩ := th36 hTL hT2 hN hcont hef hc hcl
  have huniq : ∀ a b, a ∈ S.carrier → b ∈ S.carrier →
      isAClusterPointOfNet N a → isAClusterPointOfNet N b → a = b := fun a b ha hb haCl hbCl =>
    (th36 hTL hT2 hN hcont hef ha haCl).1.trans (th36 hTL hT2 hN hcont hef hb hbCl).1.symm
  exact ⟨hex, hc_eq ▸ th33 hTL.2 hTL.1.1.1 hcomp hN huniq hc hcl⟩

/-- WAYBEL_9:40: Every compact Hausdorff TopLattice with continuous x ∧ - is bounded. -/
theorem th40 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    (hcomp : COMPTS_1.isCompact S.toTopStruct)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x)) :
    YELLOW_0.isBounded S.toRelStr := by
  have hP := hTL.1.2.2
  have hI := hTL.1.1
  have hS := hTL.1.2.1
  -- Lower bounded via posetOppIdNet (eventually-filtered!)
  have hOppNet : WAYBEL_0.isNet (posetOppIdNet S.toRelStr) :=
    ⟨fun a b c ha hb hc hab hbc => YELLOW_7.th2.1.mp (hP.2.1 c b a hc hb ha (YELLOW_7.th2.1.mpr hbc) (YELLOW_7.th2.1.mpr hab)),
     fun a b ha hb _ _ => by
       have hm := LATTICE3.posetMeet_spec hI ha hb
       exact ⟨LATTICE3.posetMeet S.toRelStr a b, hm.1, hm.1, YELLOW_7.th2.1.mp hm.2.1, YELLOW_7.th2.1.mp hm.2.2.1⟩,
     hI.1⟩
  have hOppEf : WAYBEL_0.isEventuallyFiltered (posetOppIdNet S.toRelStr) := by
    intro i hi
    refine ⟨i, hi, fun j hj hij => ?_⟩
    have hni : WAYBEL_0.netApply (posetOppIdNet S.toRelStr) i = i := FUNCT_1.th18 hi
    have hnj : WAYBEL_0.netApply (posetOppIdNet S.toRelStr) j = j := FUNCT_1.th18 hj
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hnj.symm ▸ hj, j, hj, rfl, hni.symm ▸ hnj.symm ▸ YELLOW_7.th2.1.mpr hij⟩
  have hexInf := (th39 hTL hT2 hcomp hcont hOppNet hOppEf).1
  have hrngOpp : RELAT_1.rng (posetOppIdNet S.toRelStr).mapping = S.carrier := RELAT_1.id_rng S.carrier
  rw [exInfOfNet, hrngOpp] at hexInf
  have hlb : YELLOW_0.isLowerBounded S.toRelStr :=
    ⟨YELLOW_0.inf S.carrier S.toRelStr, (YELLOW_0.def10 hexInf).1,
     fun x hx _ => (YELLOW_0.def10 hexInf).2.1 x hx hx⟩
  -- Upper bounded via posetIdNet (eventually-directed!)
  have hIdNet : WAYBEL_0.isNet (posetIdNet S.toRelStr) :=
    ⟨hP.2.1, fun a b ha hb _ _ => by
       have hj := LATTICE3.posetJoin_spec hS ha hb
       exact ⟨LATTICE3.posetJoin S.toRelStr a b, hj.1, hj.1, hj.2.1, hj.2.2.1⟩,
     hI.1⟩
  have hIdEd : WAYBEL_0.isEventuallyDirected (posetIdNet S.toRelStr) := by
    intro i hi
    refine ⟨i, hi, fun j hj hij => ?_⟩
    have hni : WAYBEL_0.netApply (posetIdNet S.toRelStr) i = i := FUNCT_1.th18 hi
    have hnj : WAYBEL_0.netApply (posetIdNet S.toRelStr) j = j := FUNCT_1.th18 hj
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hnj.symm ▸ hj, j, hj, rfl, hni.symm ▸ hnj.symm ▸ hij⟩
  have hexSup := (th38 hTL hT2 hcomp hcont hIdNet hIdEd).1
  have hrngId : RELAT_1.rng (posetIdNet S.toRelStr).mapping = S.carrier := RELAT_1.id_rng S.carrier
  rw [exSupOfNet, hrngId] at hexSup
  have hub : YELLOW_0.isUpperBounded S.toRelStr :=
    ⟨YELLOW_0.sup S.carrier S.toRelStr, (YELLOW_0.def9 hexSup).1,
     fun x hx _ => (YELLOW_0.def9 hexSup).2.1 x hx hx⟩
  exact ⟨hlb, hub⟩

/-- WAYBEL_9:41: Every compact Hausdorff TopLattice with continuous x ∧ - is meet-continuous. -/
theorem th41 {S : TopRelStr.{u}} (hTL : isTopLattice S) (hT2 : PRE_TOPC.isT2 S.toTopStruct)
    (hcomp : COMPTS_1.isCompact S.toTopStruct)
    (hcont : ∀ x, x ∈ S.carrier →
      PRE_TOPC.isContinuous S.toTopStruct S.toTopStruct (WAYBEL_1.meetMap S.toRelStr x)) :
    WAYBEL_2.isMeetContinuous S.toRelStr :=
  WAYBEL_9.th37 hTL hT2 (fun _ hN hed => WAYBEL_9.th38 hTL hT2 hcomp hcont hN hed) hcont

end WAYBEL_9
