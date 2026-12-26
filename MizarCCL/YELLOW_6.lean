module

public import MizarCCL.CLASSES2
public import MizarCCL.PRALG_1
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_3
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_3
public import MizarCCL.CONNSP_2
public import MizarCCL.TOPS_1
public import MizarCCL.COMPTS_1

/-!
# Mizar YELLOW_6 — Moore-Smith Convergence

Translation of Mizar MML article YELLOW_6 (Andrzej Trybulec).
-/

@[expose] public section

namespace YELLOW_6

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem ne_empty_of_not_isEmpty {S : STRUCT_0.OneSorted.{u}} (h : ¬ STRUCT_0.isEmpty S) :
    S.carrier ≠ (∅ : TarskiSet.{u}) :=
  fun he => h he

/-! ## Section 1: Preliminaries, Classical Mathematics (Def1, Th1) -/

/-- Mizar YELLOW_6:def 1: the_universe_of X = Tarski-Class (the_transitive-closure_of X). -/
noncomputable def theUniverseOf (X : TarskiSet.{u}) : TarskiSet.{u} :=
  CLASSES1.TarskiClass (CLASSES1.theTransitiveClosureOf X)

/-- Registration: the_universe_of X is a Universe (epsilon-transitive, Tarski, non-empty). -/
theorem theUniverseOf_isUniverse {X : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf X)) :
    CLASSES2.isUniverse (theUniverseOf X) :=
  ⟨CLASSES2.th47 hEx (CLASSES1.th51 X), CLASSES1.TarskiClass_nonempty hEx⟩

/-- Mizar YELLOW_6:1 (Th1): if dom f ∈ T and rng f ⊆ T for a Universe T, then product f ∈ T. -/
theorem th1 {T f : TarskiSet.{u}}
    (hT : CLASSES2.isUniverse T)
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f ∈ T) (hrng : RELAT_1.rng f ⊆ T) :
    CARD_3.product f ∈ T := by
  have hTarski : CLASSES1.isTarski T := hT.1.2
  have hU : TARSKI.union (RELAT_1.rng f) ∈ T := by
    have hrng_mem : RELAT_1.rng f ∈ T := by
      have hcard : CARD_1.card (RELAT_1.rng f) ⊆ CARD_1.card (RELAT_1.dom f) :=
        (CARD_1.th12 (RELAT_1.rng f) (RELAT_1.dom f)).mpr ⟨f, hf, rfl, fun _ h => h⟩
      have hnot_eq : ¬ TARSKI.are_equipotent (RELAT_1.rng f) T := by
        intro heq
        have hdom_le : CARD_1.card T ⊆ CARD_1.card (RELAT_1.dom f) := by
          rw [← (CARD_1.th5 (RELAT_1.rng f) T).mp heq]; exact hcard
        have hdom_lt : CARD_1.card (RELAT_1.dom f) ∈ CARD_1.card T :=
          (CLASSES2.th1 hT.1.2.1 hdom).2
        have hself := hdom_le _ hdom_lt
        rcases TARSKI.regularity ((TARSKI.def1 (CARD_1.card (RELAT_1.dom f)) (CARD_1.card (RELAT_1.dom f))).mpr rfl) with ⟨y, hy, hdisj⟩
        have hyeq : y = CARD_1.card (RELAT_1.dom f) := (TARSKI.def1 _ _).mp hy
        exact hdisj ⟨CARD_1.card (RELAT_1.dom f), (TARSKI.def1 _ _).mpr rfl, hyeq ▸ hself⟩
      rcases hTarski.2.2 (RELAT_1.rng f) hrng with heq | hmem
      · exact absurd heq hnot_eq
      · exact hmem
    exact (CLASSES2.th59 hT hrng_mem).2.1
  have hprod_sub : CARD_3.product f ⊆ ZFMISC_1.bool (ZFMISC_1.product (RELAT_1.dom f) (TARSKI.union (RELAT_1.rng f))) := by
    intro g hg
    rcases (CARD_3.def5 hf g).mp hg with ⟨g', hgfun, rfl, hgdom, hgval⟩
    refine (ZFMISC_1.def1 _ _).mpr fun p hp => ?_
    rcases hgfun.1 p hp with ⟨x, y, rfl⟩
    rcases (FUNCT_1.th1 hgfun.2).mp hp with ⟨hxdom, hyeq⟩
    rw [hgdom] at hxdom
    have hyfx : y ∈ FUNCT_1.apply f x := hyeq ▸ hgval x hxdom
    have hfxrng : FUNCT_1.apply f x ∈ RELAT_1.rng f := (FUNCT_1.def3 hf.2).mpr ⟨x, hxdom, rfl⟩
    exact ZFMISC_1.th87.mpr ⟨hxdom, (TARSKI.def4 _ y).mpr ⟨FUNCT_1.apply f x, hyfx, hfxrng⟩⟩
  have hcart : ZFMISC_1.product (RELAT_1.dom f) (TARSKI.union (RELAT_1.rng f)) ∈ T :=
    (CLASSES2.th61 hT hdom hU).1
  have hbool : ZFMISC_1.bool (ZFMISC_1.product (RELAT_1.dom f) (TARSKI.union (RELAT_1.rng f))) ∈ T :=
    hTarski.2.1 _ hcart
  exact hTarski.1 _ _ hbool hprod_sub

/-! ## Section 2: 1-sorted Structures and Relational Structures (Th2, Def2–Def5, Th3–Th5) -/

/-- Mizar YELLOW_6:2 (Th2): for 1-sorted-yielding J on Y and i ∈ Y, (Carrier J).i = (J.i).carrier. -/
theorem th2 {Y J i : TarskiSet.{u}} {S : STRUCT_0.OneSorted.{u}} {extra : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet Y J) (h1s : PRALG_1.isOneSortedYielding J)
    (hi : i ∈ Y) (hJi : FUNCT_1.apply J i = TARSKI.pair S.carrier extra) :
    FUNCT_1.apply (PRALG_1.Carrier Y J) i = S.carrier := by
  rcases (PRALG_1.def13 hJ h1s).2 i hi with ⟨R, ext, hEq, hCar⟩
  rw [hJi] at hEq
  have hcarEq : R.carrier = S.carrier := (XTUPLE_0.th1 hEq).1.symm
  rw [hCar, hcarEq]

/-- Mizar YELLOW_6:def 2: yielding_non-empty_carriers characterization. -/
def isYieldingNonEmptyCarriers (J : TarskiSet.{u}) : Prop :=
  ∀ v, v ∈ RELAT_1.rng J → ∃ S : STRUCT_0.OneSorted.{u}, ∃ extra, v = TARSKI.pair S.carrier extra ∧ S.carrier ≠ (∅ : TarskiSet.{u})

/-- Registration: X --> L is 1-sorted-yielding. -/
theorem const_isOneSortedYielding (X : TarskiSet.{u}) (S : STRUCT_0.OneSorted.{u}) (extra : TarskiSet.{u}) :
    PRALG_1.isOneSortedYielding (FUNCOP_1.mapsTo X (TARSKI.pair S.carrier extra)) := by
  intro x hx
  rw [(FUNCOP_1.th13 X _).1] at hx
  exact ⟨S, extra, FUNCOP_1.th7 hx⟩

/-- Mizar YELLOW_6:def 3: directed characterization for non-empty RelStr. -/
theorem def3 {N : ORDERS_2.RelStr.{u}} (_hne : N.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.isDirected N N.carrier ↔
      ∀ x y, x ∈ N.carrier → y ∈ N.carrier → ∃ z, z ∈ N.carrier ∧ ORDERS_2.le N x z ∧ ORDERS_2.le N y z := by
  constructor
  · intro h x y hx hy
    rcases h x y hx hy hx hy with ⟨z, hz, _, hxz, hyz⟩
    exact ⟨z, hz, hxz, hyz⟩
  · intro h x y hx hy _ _
    rcases h x y hx hy with ⟨z, hz, hxz, hyz⟩
    exact ⟨z, hz, hz, hxz, hyz⟩

/-- Mizar YELLOW_6:3 (Th3): the carrier of R equals the carrier of R~. -/
theorem th3 (R : ORDERS_2.RelStr.{u}) : R.carrier = (LATTICE3.dualRelStr R).carrier := rfl

/-- Mizar YELLOW_6:def 4: N is constant (its mapping is constant). -/
def isConstantNet {S : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr S) : Prop :=
  FUNCT_1.isConstant N.mapping

/-- Mizar YELLOW_6:def 5: ConstantNet(R, p). -/
noncomputable def ConstantNet (R : ORDERS_2.RelStr.{u}) {T : STRUCT_0.OneSorted.{u}}
    {p : TarskiSet.{u}} (hp : p ∈ T.carrier) : WAYBEL_0.NetStr T where
  carrier := R.carrier
  InternalRel := R.InternalRel
  internalRel_rel := R.internalRel_rel
  mapping := FUNCOP_1.mapsTo R.carrier p
  mapping_fn := by
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction R.carrier p) (FUNCOP_1.th13 R.carrier p).1 ?_
    intro y hy
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction R.carrier p).2).mp hy with ⟨x, hxdom, rfl⟩
    rw [(FUNCOP_1.th13 R.carrier p).1] at hxdom
    rw [FUNCOP_1.th7 hxdom]; exact hp

/-- Mizar YELLOW_6:4 (Th4): carrier of ConstantNet(R, p) is carrier of R. -/
theorem th4 (R : ORDERS_2.RelStr.{u}) {T : STRUCT_0.OneSorted.{u}} {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    (ConstantNet R hp).carrier = R.carrier := rfl

/-- Mizar YELLOW_6:5 (Th5): ConstantNet(R, p).q = p for q ∈ R. -/
theorem th5 {R : ORDERS_2.RelStr.{u}} {T : STRUCT_0.OneSorted.{u}} {p q : TarskiSet.{u}}
    (hp : p ∈ T.carrier) (hq : q ∈ (ConstantNet R hp).carrier) :
    WAYBEL_0.netApply (ConstantNet R hp) q = p :=
  FUNCOP_1.th7 hq

theorem ConstantNet_isConstant {R : ORDERS_2.RelStr.{u}} {T : STRUCT_0.OneSorted.{u}}
    {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    isConstantNet (ConstantNet R hp) := by
  intro x y hx hy
  have hx' : x ∈ R.carrier := (FUNCOP_1.th13 R.carrier p).1 ▸ hx
  have hy' : y ∈ R.carrier := (FUNCOP_1.th13 R.carrier p).1 ▸ hy
  change FUNCT_1.apply (FUNCOP_1.mapsTo R.carrier p) x = FUNCT_1.apply (FUNCOP_1.mapsTo R.carrier p) y
  rw [FUNCOP_1.th7 hx', FUNCOP_1.th7 hy']

/-! ## Section 3: Substructures of Nets (Th6–Th12, Def6–Def7) -/

/-- Mizar YELLOW_6:6 (Th6): R is a full SubRelStr of R. -/
theorem th6 (R : ORDERS_2.RelStr.{u}) : YELLOW_0.isSubRelStr R R ∧ YELLOW_0.isFull R R := by
  refine ⟨⟨fun _ h => h, fun _ h => h⟩, ?_⟩
  apply TARSKI.extensionality; intro p
  change p ∈ R.InternalRel ↔ p ∈ R.InternalRel ∩ ZFMISC_1.product R.carrier R.carrier
  rw [XBOOLE_0.def4]
  exact ⟨fun h => ⟨h, R.internalRel_rel p h⟩, fun h => h.1⟩

/-- Mizar YELLOW_6:7 (Th7): transitivity of SubRelStr. -/
theorem th7 {R S T : ORDERS_2.RelStr.{u}}
    (hSR : YELLOW_0.isSubRelStr R S) (hTS : YELLOW_0.isSubRelStr S T) :
    YELLOW_0.isSubRelStr R T :=
  ⟨XBOOLE_1.th1 hTS.1 hSR.1, XBOOLE_1.th1 hTS.2 hSR.2⟩

/-- Mizar YELLOW_6:def 6: M is a SubNetStr of N. -/
def isSubNetStr {S : STRUCT_0.OneSorted.{u}} (M N : WAYBEL_0.NetStr S) : Prop :=
  YELLOW_0.isSubRelStr N.toRelStr M.toRelStr ∧ M.mapping = RELAT_1.restrict N.mapping M.carrier

/-- Mizar YELLOW_6:8: reflexivity of SubNetStr. -/
theorem th8 {S : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr S) (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    isSubNetStr N N := by
  refine ⟨(th6 N.toRelStr).1, ?_⟩
  have hdom := FUNCT_2.functionOf_dom_eq N.mapping_fn hSne
  rw [← hdom]
  exact (RELAT_1.th68 (FUNCT_2.functionOf_isFunction N.mapping_fn).1 (fun _ h => h)).symm

/-- Mizar YELLOW_6:9: transitivity of SubNetStr. -/
theorem th9 {Q : STRUCT_0.OneSorted.{u}} {R S T : WAYBEL_0.NetStr Q}
    (hSR : isSubNetStr S R) (hTS : isSubNetStr T S) :
    isSubNetStr T R := by
  refine ⟨th7 hSR.1 hTS.1, ?_⟩
  rw [hTS.2, hSR.2]
  exact RELAT_1.th74 hTS.1.1

/-- Mizar YELLOW_6:def 7: full SubNetStr. -/
def isFullSubNetStr {S : STRUCT_0.OneSorted.{u}} (M N : WAYBEL_0.NetStr S) : Prop :=
  isSubNetStr M N ∧ YELLOW_0.isFull N.toRelStr M.toRelStr

/-- Mizar YELLOW_6:10 (Th10): carrier of a SubNetStr is a subset of carrier of N. -/
theorem th10 {S : STRUCT_0.OneSorted.{u}} {N M : WAYBEL_0.NetStr S}
    (hMN : isSubNetStr M N) : M.carrier ⊆ N.carrier :=
  hMN.1.1

/-- Mizar YELLOW_6:11 (Th11): SubNetStr preserves ≤. -/
theorem th11 {S : STRUCT_0.OneSorted.{u}} {N M : WAYBEL_0.NetStr S} {i j : TarskiSet.{u}}
    (hMN : isSubNetStr M N) (hij : ORDERS_2.le M.toRelStr i j) : ORDERS_2.le N.toRelStr i j :=
  hMN.1.2 _ hij

/-- Mizar YELLOW_6:12 (Th12): full SubNetStr reflects ≤. -/
theorem th12 {S : STRUCT_0.OneSorted.{u}} {N M : WAYBEL_0.NetStr S} {i j : TarskiSet.{u}}
    (hMN : isFullSubNetStr M N) (hi : i ∈ M.carrier) (hj : j ∈ M.carrier)
    (hij : ORDERS_2.le N.toRelStr i j) : ORDERS_2.le M.toRelStr i j := by
  show TARSKI.pair i j ∈ M.InternalRel
  rw [hMN.2]
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hij, ZFMISC_1.th87.mpr ⟨hi, hj⟩⟩

/-! ## Section 4: More about Nets and Restrictions (Def8–Def10, Th13–Th23) -/

/-- Mizar YELLOW_6:def 8: the_value_of N = the_value_of (the mapping of N). -/
noncomputable def theValueOf {T : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr T) : TarskiSet.{u} :=
  FUNCT_1.the_value_of N.mapping

/-- Mizar YELLOW_6:13 (Th13): the_value_of ConstantNet(R, p) = p. -/
theorem th13 {R : ORDERS_2.RelStr.{u}} {T : STRUCT_0.OneSorted.{u}} {p : TarskiSet.{u}}
    (hRne : R.carrier ≠ (∅ : TarskiSet.{u})) (hp : p ∈ T.carrier) :
    theValueOf (ConstantNet R hp) = p := by
  have hdom_ne : RELAT_1.dom (ConstantNet R hp).mapping ≠ ∅ := by
    change RELAT_1.dom (FUNCOP_1.mapsTo R.carrier p) ≠ ∅
    rw [(FUNCOP_1.th13 R.carrier p).1]; exact hRne
  rcases FUNCT_1.the_value_of_spec hdom_ne with ⟨x, hxdom, hval⟩
  have hxR : x ∈ R.carrier := (FUNCOP_1.th13 R.carrier p).1 ▸ hxdom
  rw [theValueOf, hval]; exact FUNCOP_1.th7 hxR

/-- Mizar YELLOW_6:def 9: M is a subnet of N. -/
def isSubnet {T : STRUCT_0.OneSorted.{u}} (M N : WAYBEL_0.NetStr T) : Prop :=
  WAYBEL_0.isNet M ∧ WAYBEL_0.isNet N ∧
  ∃ f, FUNCT_2.isFunctionOf f M.carrier N.carrier ∧
    M.mapping = RELAT_1.comp f N.mapping ∧
    ∀ m, m ∈ N.carrier → ∃ n, n ∈ M.carrier ∧
      ∀ p, p ∈ M.carrier → ORDERS_2.le M.toRelStr n p → ORDERS_2.le N.toRelStr m (FUNCT_1.apply f p)

/-- Mizar YELLOW_6:14: every net N is a subnet of itself. -/
theorem th14 {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) :
    isSubnet N N := by
  refine ⟨hN, hN, RELAT_1.id N.carrier, ?_, ?_, fun m hm => ⟨m, hm, fun p hp hmp => ?_⟩⟩
  · exact FUNCT_2.functionOf_of (FUNCT_1.id_isFunction N.carrier)
      (RELAT_1.th45 (X := N.carrier)).1 (fun _ h => (RELAT_1.th45 (X := N.carrier)).2 ▸ h)
  · have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
    have hdom := FUNCT_2.functionOf_dom_eq N.mapping_fn hTne
    rw [← hdom]; exact (RELAT_1.th51 hNfun.1 (fun _ h => h)).symm
  · rw [FUNCT_1.th18 hp]; exact hmp

/-- Mizar YELLOW_6:15: transitivity of subnet. -/
theorem th15 {T : STRUCT_0.OneSorted.{u}} {N1 N2 N3 : WAYBEL_0.NetStr T}
    (h12 : isSubnet N1 N2) (h23 : isSubnet N2 N3) : isSubnet N1 N3 := by
  rcases h12 with ⟨hN1, hN2, f, hf, hmap12, hcof12⟩
  rcases h23 with ⟨_, hN3, g, hg, hmap23, hcof23⟩
  have hN2ne := ne_empty_of_not_isEmpty hN2.2.2
  have hN3ne := ne_empty_of_not_isEmpty hN3.2.2
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hgfun := FUNCT_2.functionOf_isFunction hg
  have hdomf := FUNCT_2.functionOf_dom_eq hf hN2ne
  have hdomg := FUNCT_2.functionOf_dom_eq hg hN3ne
  have hdomc : RELAT_1.dom (RELAT_1.comp f g) = N1.carrier := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hffun.2, hdomf, hdomg]
    exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 hf hN2ne hx⟩⟩
  have hcfg : FUNCT_2.isFunctionOf (RELAT_1.comp f g) N1.carrier N3.carrier := by
    refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hffun hgfun) hdomc fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hffun hgfun).2).mp hy with ⟨x, hxdom, rfl⟩
    rw [FUNCT_1.th12 hffun.2 hgfun.2 hxdom]
    exact FUNCT_2.th5 hg hN3ne (FUNCT_2.th5 hf hN2ne (hdomc ▸ hxdom))
  refine ⟨hN1, hN3, RELAT_1.comp f g, hcfg, ?_, fun m hm => ?_⟩
  · rw [hmap12, hmap23, RELAT_1.th36]
  · rcases hcof23 m hm with ⟨n2, hn2, h2⟩
    rcases hcof12 n2 hn2 with ⟨n1, hn1, h1⟩
    refine ⟨n1, hn1, fun p hp hn1p => ?_⟩
    rw [FUNCT_1.th12 hffun.2 hgfun.2 (hdomc.symm ▸ hp)]
    exact h2 (FUNCT_1.apply f p) (FUNCT_2.th5 hf hN2ne hp) (h1 p hp hn1p)

/-- Mizar YELLOW_6:16 (Th16): for constant net N, N.i = the_value_of N. -/
theorem th16 {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T} {i : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hconst : isConstantNet N) (hi : i ∈ N.carrier) :
    WAYBEL_0.netApply N i = theValueOf N := by
  have hdom : i ∈ RELAT_1.dom N.mapping := (FUNCT_2.functionOf_dom_eq N.mapping_fn hTne).symm ▸ hi
  have hdom_ne : RELAT_1.dom N.mapping ≠ ∅ := fun h => not_mem_empty i (h ▸ hdom)
  rcases FUNCT_1.the_value_of_spec hdom_ne with ⟨x, hxdom, hval⟩
  rw [theValueOf, hval, WAYBEL_0.netApply]
  exact hconst i x hdom hxdom

/-- Mizar YELLOW_6:17 (Th17): if a net is eventually in X and eventually in Y, then X meets Y. -/
theorem th17 {L : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr L} {X Y : TarskiSet.{u}}
    (hN : WAYBEL_0.isNet N)
    (hX : WAYBEL_0.isEventuallyIn N X) (hY : WAYBEL_0.isEventuallyIn N Y) :
    ¬ XBOOLE_0.misses X Y := by
  rcases hX with ⟨i, hi, hXi⟩
  rcases hY with ⟨j, hj, hYj⟩
  rcases hN.2.1 i j hi hj hi hj with ⟨k, hk, _, hik, hjk⟩
  intro hdisj
  exact not_mem_empty (WAYBEL_0.netApply N k)
    (hdisj ▸ (XBOOLE_0.def4 X Y _).mpr ⟨hXi k hk hik, hYj k hk hjk⟩)

/-- Mizar YELLOW_6:18 (Th18): if a subnet M of N is often in X, then N is often in X. -/
theorem th18 {S : STRUCT_0.OneSorted.{u}} {N M : WAYBEL_0.NetStr S} {X : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hMN : isSubnet M N) (hM : WAYBEL_0.isOftenIn M X) : WAYBEL_0.isOftenIn N X := by
  rcases hMN with ⟨_hMnet, hNnet, f, hf, hmap, hcof⟩
  have hNne := ne_empty_of_not_isEmpty hNnet.2.2
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
  intro m hm
  rcases hcof m hm with ⟨n, hn, hnp⟩
  rcases hM n hn with ⟨p, hp, hle, hMpX⟩
  refine ⟨FUNCT_1.apply f p, FUNCT_2.th5 hf hNne hp, hnp p hp hle, ?_⟩
  have hdom_c : p ∈ RELAT_1.dom (RELAT_1.comp f N.mapping) := by
    rw [← hmap, FUNCT_2.functionOf_dom_eq M.mapping_fn hSne]; exact hp
  change FUNCT_1.apply M.mapping p ∈ X at hMpX
  rw [hmap, FUNCT_1.th12 hffun.2 hNfun.2 hdom_c] at hMpX
  exact hMpX

/-- Mizar YELLOW_6:19 (Th19): if N is eventually in X, then N is often in X. -/
theorem th19 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {X : TarskiSet.{u}}
    (hN : WAYBEL_0.isNet N) (hX : WAYBEL_0.isEventuallyIn N X) : WAYBEL_0.isOftenIn N X := by
  rcases hX with ⟨i, hi, hXi⟩
  intro j hj
  rcases hN.2.1 i j hi hj hi hj with ⟨k, hk, _, hik, hjk⟩
  exact ⟨k, hk, hjk, hXi k hk hik⟩

/-- Mizar YELLOW_6:20 (Th20): every net of S is eventually in |S|. -/
theorem th20 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) :
    WAYBEL_0.isEventuallyIn N S.carrier := by
  have hNne := ne_empty_of_not_isEmpty hN.2.2
  have hex : ∃ i, i ∈ N.carrier := Classical.byContradiction fun h =>
    hNne (XBOOLE_0.empty_eq fun ⟨i, hi⟩ => h ⟨i, hi⟩)
  rcases hex with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj _ => FUNCT_2.th5 N.mapping_fn hSne hj⟩

/-- Mizar YELLOW_6:def 10: restriction N"X of a net N to (mapping N)"X. -/
noncomputable def netRestrict {S : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr S) (X : TarskiSet.{u}) :
    WAYBEL_0.NetStr S where
  carrier := RELAT_1.invimage N.mapping X
  InternalRel := N.InternalRel ∩ ZFMISC_1.product (RELAT_1.invimage N.mapping X) (RELAT_1.invimage N.mapping X)
  internalRel_rel := fun p hp => ((XBOOLE_0.def4 _ _ p).mp hp).2
  mapping := RELAT_1.restrict N.mapping (RELAT_1.invimage N.mapping X)
  mapping_fn := by
    have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
    have hsub : RELAT_1.invimage N.mapping X ⊆ RELAT_1.dom N.mapping :=
      fun x hx => ((FUNCT_1.def7 hNfun.2).mp hx).1
    refine FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction hNfun) (RELAT_1.th62 hsub) ?_
    intro y hy
    rcases (FUNCT_1.def3 (FUNCT_1.restrict_isFunction hNfun).2).mp hy with ⟨x, hxdom, rfl⟩
    rw [RELAT_1.th62 hsub] at hxdom
    rw [FUNCT_1.th49 hNfun.2 hxdom]
    have hpair : TARSKI.pair x (FUNCT_1.apply N.mapping x) ∈ N.mapping :=
      (FUNCT_1.th1 hNfun.2).mpr ⟨hsub x hxdom, rfl⟩
    exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hpair)).2

theorem netRestrict_isFullSubNetStr {S : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr S) (X : TarskiSet.{u}) :
    isFullSubNetStr (netRestrict N X) N := by
  have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
  refine ⟨⟨⟨fun x hx => ?_, fun p hp => ((XBOOLE_0.def4 _ _ p).mp hp).1⟩, rfl⟩, rfl⟩
  have hpair : TARSKI.pair x (FUNCT_1.apply N.mapping x) ∈ N.mapping :=
    (FUNCT_1.th1 hNfun.2).mpr ⟨((FUNCT_1.def7 hNfun.2).mp hx).1, rfl⟩
  exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hpair)).1

/-- Mizar YELLOW_6:21 (Th21): if N is often in X, then N"X is a non-empty directed net. -/
theorem th21 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {X : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) (hoften : WAYBEL_0.isOftenIn N X) :
    WAYBEL_0.isNet (netRestrict N X) := by
  have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
  have hdomN := FUNCT_2.functionOf_dom_eq N.mapping_fn hSne
  have hfull := netRestrict_isFullSubNetStr N X
  have hNne := ne_empty_of_not_isEmpty hN.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx hy hz hxy hyz
    exact th12 hfull hx hz (hN.1 x y z (th10 hfull.1 x hx) (th10 hfull.1 y hy) (th10 hfull.1 z hz)
      (th11 hfull.1 hxy) (th11 hfull.1 hyz))
  · intro x y hx hy _ _
    rcases hN.2.1 x y (th10 hfull.1 x hx) (th10 hfull.1 y hy) (th10 hfull.1 x hx) (th10 hfull.1 y hy) with
      ⟨z0, hz0, _, hxz0, hyz0⟩
    rcases hoften z0 hz0 with ⟨z, hz, hz0z, hNzX⟩
    have hzM : z ∈ (netRestrict N X).carrier := (FUNCT_1.def7 hNfun.2).mpr ⟨hdomN.symm ▸ hz, hNzX⟩
    exact ⟨z, hzM, hzM,
      th12 hfull hx hzM (hN.1 x z0 z (th10 hfull.1 x hx) hz0 hz hxz0 hz0z),
      th12 hfull hy hzM (hN.1 y z0 z (th10 hfull.1 y hy) hz0 hz hyz0 hz0z)⟩
  · intro hempty
    have hex : ∃ i, i ∈ N.carrier := Classical.byContradiction fun h =>
      hNne (XBOOLE_0.empty_eq fun ⟨i, hi⟩ => h ⟨i, hi⟩)
    rcases hex with ⟨i, hi⟩
    rcases hoften i hi with ⟨j, hj, _, hNjX⟩
    exact not_mem_empty j (hempty ▸ (FUNCT_1.def7 hNfun.2).mpr ⟨hdomN.symm ▸ hj, hNjX⟩)

/-- Mizar YELLOW_6:22 (Th22): if N is often in X, then N"X is a subnet of N. -/
theorem th22 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {X : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) (hoften : WAYBEL_0.isOftenIn N X) :
    isSubnet (netRestrict N X) N := by
  have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
  have hdomN := FUNCT_2.functionOf_dom_eq N.mapping_fn hSne
  have hfull := netRestrict_isFullSubNetStr N X
  have hMnet := th21 hSne hN hoften
  let f := RELAT_1.id (netRestrict N X).carrier
  have hf : FUNCT_2.isFunctionOf f (netRestrict N X).carrier N.carrier :=
    FUNCT_2.functionOf_of (FUNCT_1.id_isFunction _) (RELAT_1.th45 (X := _)).1
      (fun x hx => th10 hfull.1 x (by rw [(RELAT_1.th45 (X := _)).2] at hx; exact hx))
  refine ⟨hMnet, hN, f, hf, ?_, fun m hm => ?_⟩
  · have hsub : (netRestrict N X).carrier ⊆ RELAT_1.dom N.mapping := fun x hx => hdomN.symm ▸ th10 hfull.1 x hx
    have hdomc : RELAT_1.dom (RELAT_1.comp f N.mapping) = (netRestrict N X).carrier := by
      apply TARSKI.extensionality; intro x
      rw [FUNCT_1.th11 (FUNCT_1.id_isFunction _).2, (RELAT_1.th45 (X := _)).1]
      exact ⟨fun h => h.1, fun hx => ⟨hx, by rw [FUNCT_1.th18 hx]; exact hsub x hx⟩⟩
    refine FUNCT_1.th2 (FUNCT_1.restrict_isFunction hNfun) (FUNCT_1.comp_isFunction (FUNCT_1.id_isFunction _) hNfun)
      ((RELAT_1.th62 hsub).trans hdomc.symm) ?_
    intro x hx
    have hx' : x ∈ (netRestrict N X).carrier := by
      change x ∈ RELAT_1.dom (RELAT_1.restrict N.mapping (netRestrict N X).carrier) at hx
      rw [RELAT_1.th62 hsub] at hx; exact hx
    change FUNCT_1.apply (RELAT_1.restrict N.mapping (netRestrict N X).carrier) x = _
    rw [FUNCT_1.th49 hNfun.2 hx', FUNCT_1.th12 (FUNCT_1.id_isFunction _).2 hNfun.2 (hdomc.symm ▸ hx'), FUNCT_1.th18 hx']
  · rcases hoften m hm with ⟨j, hj, hmj, hNjX⟩
    have hjM : j ∈ (netRestrict N X).carrier := (FUNCT_1.def7 hNfun.2).mpr ⟨hdomN.symm ▸ hj, hNjX⟩
    refine ⟨j, hjM, fun p hp hjp => ?_⟩
    rw [FUNCT_1.th18 hp]
    exact hN.1 m j p hm hj (th10 hfull.1 p hp) hmj (th11 hfull.1 hjp)

/-- Mizar YELLOW_6:23 (Th23): N"X (when nonempty) is eventually in X. -/
theorem th23 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {X : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) (hoften : WAYBEL_0.isOftenIn N X) :
    WAYBEL_0.isEventuallyIn (netRestrict N X) X := by
  have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
  have hMnet := th21 hSne hN hoften
  have hMne := ne_empty_of_not_isEmpty hMnet.2.2
  have hex : ∃ i, i ∈ (netRestrict N X).carrier := Classical.byContradiction fun h =>
    hMne (XBOOLE_0.empty_eq fun ⟨i, hi⟩ => h ⟨i, hi⟩)
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj _ => ?_⟩
  change FUNCT_1.apply (RELAT_1.restrict N.mapping (netRestrict N X).carrier) j ∈ X
  rw [FUNCT_1.th49 hNfun.2 hj]
  exact ((FUNCT_1.def7 hNfun.2).mp hj).2

/-! ## Section 5: Universe of Nets (Def11) -/

/-- Canonical encoding of a NetStr as a TarskiSet (automatically 1-sorted-yielding). -/
def encodeNetStr {S : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr S) : TarskiSet.{u} :=
  TARSKI.pair N.carrier (TARSKI.pair N.InternalRel N.mapping)

theorem encodeNetStr_inj {S : STRUCT_0.OneSorted.{u}} {N1 N2 : WAYBEL_0.NetStr S}
    (h : encodeNetStr N1 = encodeNetStr N2) :
    N1.carrier = N2.carrier ∧ N1.InternalRel = N2.InternalRel ∧ N1.mapping = N2.mapping := by
  rcases XTUPLE_0.th1 h with ⟨hcar, hrest⟩
  rcases XTUPLE_0.th1 hrest with ⟨hrel, hmap⟩
  exact ⟨hcar, hrel, hmap⟩

/-- Helper: build a function on a domain `D` via `FUNCT_1.sch_Lambda` (from `TREAL_1.mkGraph` pattern). -/
noncomputable def mkFunc (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda (A := D) (F := F))

theorem mkFunc_spec (D : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (mkFunc D F) ∧ RELAT_1.dom (mkFunc D F) = D ∧
      ∀ x, x ∈ D → FUNCT_1.apply (mkFunc D F) x = F x :=
  Classical.choose_spec (FUNCT_1.sch_Lambda (A := D) (F := F))

/-- Mizar YELLOW_6:def 11: NetUniv X — set of all strict nets of X with carrier in the_universe_of X.carrier. -/
noncomputable def NetUniv (X : STRUCT_0.OneSorted.{u}) : TarskiSet.{u} :=
  let U := theUniverseOf X.carrier
  let ambient := ZFMISC_1.product U (ZFMISC_1.product (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union U) (TARSKI.union U)))
    (ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union U) X.carrier)))
  AXIOMS.sep ambient (fun x => ∃ N : WAYBEL_0.NetStr X, WAYBEL_0.isNet N ∧ encodeNetStr N = x ∧ N.carrier ∈ U)

/-- Membership characterization of NetUniv X (Mizar YELLOW_6:def 11). -/
theorem def11 {X : STRUCT_0.OneSorted.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf X.carrier))
    {x : TarskiSet.{u}} :
    x ∈ NetUniv X ↔ ∃ N : WAYBEL_0.NetStr X, WAYBEL_0.isNet N ∧ encodeNetStr N = x ∧ N.carrier ∈ theUniverseOf X.carrier := by
  unfold NetUniv
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨N, hNnet, rfl, hNcar⟩
    refine ⟨?_, N, hNnet, rfl, hNcar⟩
    have hsubU : N.carrier ⊆ TARSKI.union (theUniverseOf X.carrier) :=
      fun z hz => (TARSKI.def4 _ z).mpr ⟨N.carrier, hz, hNcar⟩
    have hrel_mem : N.InternalRel ∈ ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union (theUniverseOf X.carrier)) (TARSKI.union (theUniverseOf X.carrier))) := by
      refine (ZFMISC_1.def1 _ _).mpr fun p hp => ?_
      rcases (ZFMISC_1.def2 _ _ p).mp (N.internalRel_rel p hp) with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hsubU a ha, hsubU b hb⟩
    have hmap_mem : N.mapping ∈ ZFMISC_1.bool (ZFMISC_1.product (TARSKI.union (theUniverseOf X.carrier)) X.carrier) := by
      refine (ZFMISC_1.def1 _ _).mpr fun p hp => ?_
      rcases (ZFMISC_1.def2 _ _ p).mp (N.mapping_fn.1.2 p hp) with ⟨a, b, ha, hb, rfl⟩
      exact ZFMISC_1.th87.mpr ⟨hsubU a ha, hb⟩
    have _ := hEx
    exact ZFMISC_1.th87.mpr ⟨hNcar, ZFMISC_1.th87.mpr ⟨hrel_mem, hmap_mem⟩⟩

/-- Registration: NetUniv X is non-empty for non-empty X. -/
theorem NetUniv_nonempty {X : STRUCT_0.OneSorted.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf X.carrier))
    {q : TarskiSet.{u}} (hq : q ∈ X.carrier) :
    NetUniv X ≠ (∅ : TarskiSet.{u}) := by
  let one := TARSKI.singleton (∅ : TarskiSet.{u})
  let r := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))
  let R : ORDERS_2.RelStr.{u} := {
    carrier := one
    InternalRel := r
    internalRel_rel := fun p hp => by
      have hpeq : p = TARSKI.pair ∅ ∅ := (TARSKI.def1 _ _).mp hp
      rw [hpeq]; exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl⟩
  }
  have hRle : ∀ x y, x ∈ R.carrier → y ∈ R.carrier → ORDERS_2.le R x y := fun x y hx hy => by
    have hx0 : x = ∅ := (TARSKI.def1 _ _).mp hx
    have hy0 : y = ∅ := (TARSKI.def1 _ _).mp hy
    show TARSKI.pair x y ∈ r
    rw [hx0, hy0]; exact (TARSKI.def1 _ _).mpr rfl
  let N := ConstantNet R hq
  have hNnet : WAYBEL_0.isNet N := ⟨
    fun x y z hx _ hz _ _ => hRle x z hx hz,
    fun x y hx hy _ _ => ⟨x, hx, hx, hRle x x hx hx, hRle y x hy hx⟩,
    fun hempty => by
      have h0 : (∅ : TarskiSet.{u}) ∈ N.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
      exact not_mem_empty ∅ (hempty ▸ h0)⟩
  have hU := theUniverseOf_isUniverse hEx
  have h0U : (∅ : TarskiSet.{u}) ∈ theUniverseOf X.carrier := CLASSES2.th56 hU
  have honeU : one ∈ theUniverseOf X.carrier := (CLASSES2.th2 hU.1.2 h0U h0U).1
  intro hempty
  exact not_mem_empty (encodeNetStr N) (hempty ▸ (def11 hEx).mpr ⟨N, hNnet, rfl, honeU⟩)

/-! ## Section 6: Parametrized Families of Nets and Iteration (Def12–Def13, Th24–Th28) -/

/-- Mizar YELLOW_6:def 12: net_set of X, T — a ManySortedSet of X whose values are encoded nets of T. -/
def isNetSet (X : TarskiSet.{u}) (T : STRUCT_0.OneSorted.{u}) (F : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet X F ∧ ∀ v, v ∈ RELAT_1.rng F → ∃ N : WAYBEL_0.NetStr T, WAYBEL_0.isNet N ∧ encodeNetStr N = v

/-- Mizar YELLOW_6:24 (Th24): F is net_set of X, T iff ∀ i ∈ X, F.i is a net of T. -/
theorem th24 {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedSet X F) :
    isNetSet X T F ↔ ∀ i, i ∈ X → ∃ N : WAYBEL_0.NetStr T, WAYBEL_0.isNet N ∧ encodeNetStr N = FUNCT_1.apply F i := by
  constructor
  · intro h i hi
    exact h.2 _ ((FUNCT_1.def3 hF.1.2).mpr ⟨i, hF.2.symm ▸ hi, rfl⟩)
  · intro h
    refine ⟨hF, fun v hv => ?_⟩
    rcases (FUNCT_1.def3 hF.1.2).mp hv with ⟨i, hidom, rfl⟩
    exact h i (hF.2 ▸ hidom)

/-- Registration: every net_set is 1-sorted-yielding and yielding_non-empty_carriers. -/
theorem isNetSet_isOneSortedYielding {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (hF : isNetSet X T F) : PRALG_1.isOneSortedYielding F := by
  intro i hi
  rcases (th24 hF.1).mp hF i (hF.1.2 ▸ hi) with ⟨N, _, hN⟩
  exact ⟨N.toOneSorted, TARSKI.pair N.InternalRel N.mapping, hN.symm⟩

theorem isNetSet_isYieldingNonEmptyCarriers {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (hF : isNetSet X T F) : isYieldingNonEmptyCarriers F := by
  intro v hv
  rcases hF.2 v hv with ⟨N, hNnet, rfl⟩
  exact ⟨N.toOneSorted, TARSKI.pair N.InternalRel N.mapping, rfl, ne_empty_of_not_isEmpty hNnet.2.2⟩

/-- Extract the RelStr-yielding family from a net_set J on X. -/
noncomputable def netSetRelStrs (X J : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc X (fun i => TARSKI.pair (XTUPLE_0.fst (FUNCT_1.apply J i)) (XTUPLE_0.fst (XTUPLE_0.snd (FUNCT_1.apply J i))))

theorem netSetRelStrs_apply {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {J i : TarskiSet.{u}}
    {N : WAYBEL_0.NetStr T} (hi : i ∈ X) (hJi : encodeNetStr N = FUNCT_1.apply J i) :
    FUNCT_1.apply (netSetRelStrs X J) i = ORDERS_3.encodeRelStr N.toRelStr := by
  unfold netSetRelStrs
  rw [(mkFunc_spec X _).2.2 i hi, ← hJi, encodeNetStr, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, XTUPLE_0.fst_pair]
  rfl

theorem netSetRelStrs_carrier_eq {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {J : TarskiSet.{u}}
    (hJ : isNetSet X T J) :
    PRALG_1.Carrier X (netSetRelStrs X J) = PRALG_1.Carrier X J := by
  have hR_ms : PBOOLE.isManySortedSet X (netSetRelStrs X J) :=
    ⟨(mkFunc_spec X _).1, (mkFunc_spec X _).2.1⟩
  have hR_1s : PRALG_1.isOneSortedYielding (netSetRelStrs X J) := by
    intro i hi
    have hiX : i ∈ X := (mkFunc_spec X _).2.1 ▸ hi
    rcases (th24 hJ.1).mp hJ i hiX with ⟨N, _, hN⟩
    exact ⟨N.toOneSorted, N.InternalRel, netSetRelStrs_apply hiX hN⟩
  have hC1 := PRALG_1.def13 hR_ms hR_1s
  have hC2 := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
  refine FUNCT_1.th2 hC1.1.1 hC2.1.1 (hC1.1.2.trans hC2.1.2.symm) fun i hi => ?_
  have hiX : i ∈ X := hC1.1.2 ▸ hi
  rcases (th24 hJ.1).mp hJ i hiX with ⟨N, _, hN⟩
  rw [th2 hR_ms hR_1s hiX (netSetRelStrs_apply hiX hN), th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hiX hN.symm]

/-- Product RelStr of a net_set J on X. -/
noncomputable def productNetSet (X J : TarskiSet.{u}) : ORDERS_2.RelStr.{u} :=
  YELLOW_1.product X (netSetRelStrs X J)

theorem productNetSet_carrier {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {J : TarskiSet.{u}}
    (hJ : isNetSet X T J) :
    (productNetSet X J).carrier = CARD_3.product (PRALG_1.Carrier X J) := by
  change CARD_3.product (PRALG_1.Carrier X (netSetRelStrs X J)) = _
  rw [netSetRelStrs_carrier_eq hJ]

/-- Registration: product of a net_set is non-empty, transitive, and directed. -/
theorem productNetSet_isNonEmpty {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {J : TarskiSet.{u}}
    (hJ : isNetSet X T J) : (productNetSet X J).carrier ≠ (∅ : TarskiSet.{u}) := by
  rw [productNetSet_carrier hJ]
  have hC := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
  have hPex : ∀ i, ∃ y, y ∈ FUNCT_1.apply (PRALG_1.Carrier X J) i ∨ i ∉ X := fun i =>
    Classical.byCases (fun hi : i ∈ X => by
      rcases (th24 hJ.1).mp hJ i hi with ⟨N, hNnet, hN⟩
      have hNne := ne_empty_of_not_isEmpty hNnet.2.2
      have hex : ∃ y, y ∈ N.carrier := Classical.byContradiction fun h => hNne (XBOOLE_0.empty_eq fun ⟨y, hy⟩ => h ⟨y, hy⟩)
      rcases hex with ⟨y, hy⟩
      rw [th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hi hN.symm]
      exact ⟨y, Or.inl hy⟩) (fun hni => ⟨∅, Or.inr hni⟩)
  let g := mkFunc X (fun i => Classical.choose (hPex i))
  have hg_mem : g ∈ CARD_3.product (PRALG_1.Carrier X J) := by
    refine (CARD_3.def5 hC.1.1 g).mpr ⟨g, (mkFunc_spec X _).1, rfl, (mkFunc_spec X _).2.1.trans hC.1.2.symm, fun i hi => ?_⟩
    have hiX : i ∈ X := hC.1.2 ▸ hi
    rw [(mkFunc_spec X _).2.2 i hiX]
    rcases Classical.choose_spec (hPex i) with hy | hni
    · exact hy
    · exact absurd hiX hni
  intro hempty; exact not_mem_empty g (hempty ▸ hg_mem)

theorem productNetSet_isTransitive {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {J : TarskiSet.{u}}
    (hJ : isNetSet X T J) : ORDERS_2.isTransitive (productNetSet X J) := by
  intro x y z hx hy hz hxy hyz
  rcases (YELLOW_1.def4 hx hy).mp hxy with ⟨fx, fy, hfx, hfy, rfl, rfl, h1⟩
  rcases (YELLOW_1.def4 hy hz).mp hyz with ⟨fy', fz, _, hfz, hfy_eq, rfl, h2⟩
  subst hfy_eq
  refine (YELLOW_1.def4 hx hz).mpr ⟨fx, fz, hfx, hfz, rfl, rfl, fun i hi => ?_⟩
  rcases h1 i hi with ⟨R1, hR1, hxi, hyi, hle1⟩
  rcases h2 i hi with ⟨R2, hR2, _, hzi, hle2⟩
  rcases (th24 hJ.1).mp hJ i hi with ⟨N, hNnet, hN⟩
  have hRN := netSetRelStrs_apply hi hN
  have h1eq : R1.carrier = N.carrier ∧ R1.InternalRel = N.InternalRel := XTUPLE_0.th1 (hR1.symm.trans hRN)
  have h2eq : R2.carrier = N.carrier ∧ R2.InternalRel = N.InternalRel := XTUPLE_0.th1 (hR2.symm.trans hRN)
  refine ⟨N.toRelStr, hRN, h1eq.1 ▸ hxi, h2eq.1 ▸ hzi, ?_⟩
  exact hNnet.1 _ _ _ (h1eq.1 ▸ hxi) (h1eq.1 ▸ hyi) (h2eq.1 ▸ hzi) (h1eq.2 ▸ hle1) (h2eq.2 ▸ hle2)

theorem productNetSet_isDirected {X : TarskiSet.{u}} {T : STRUCT_0.OneSorted.{u}} {J : TarskiSet.{u}}
    (hJ : isNetSet X T J) : WAYBEL_0.isDirected (productNetSet X J) (productNetSet X J).carrier := by
  have hC := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
  intro x y hx hy _ _
  have hx' : x ∈ CARD_3.product (PRALG_1.Carrier X J) := productNetSet_carrier hJ ▸ hx
  have hy' : y ∈ CARD_3.product (PRALG_1.Carrier X J) := productNetSet_carrier hJ ▸ hy
  rcases (CARD_3.def5 hC.1.1 x).mp hx' with ⟨_, hfx, rfl, _, hfxval⟩
  rcases (CARD_3.def5 hC.1.1 y).mp hy' with ⟨_, hfy, rfl, _, hfyval⟩
  let P : TarskiSet.{u} → TarskiSet.{u} → Prop := fun i zi =>
    (i ∈ X → ∃ N : WAYBEL_0.NetStr T, encodeNetStr N = FUNCT_1.apply J i ∧
      zi ∈ N.carrier ∧ ORDERS_2.le N.toRelStr (FUNCT_1.apply x i) zi ∧ ORDERS_2.le N.toRelStr (FUNCT_1.apply y i) zi)
  have hPex : ∀ i, ∃ zi, P i zi := fun i => Classical.byCases (fun hi : i ∈ X => by
    rcases (th24 hJ.1).mp hJ i hi with ⟨N, hNnet, hN⟩
    have hCi : FUNCT_1.apply (PRALG_1.Carrier X J) i = N.carrier :=
      th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hi hN.symm
    have hxi : FUNCT_1.apply x i ∈ N.carrier := hCi ▸ hfxval i (hC.1.2.symm ▸ hi)
    have hyi : FUNCT_1.apply y i ∈ N.carrier := hCi ▸ hfyval i (hC.1.2.symm ▸ hi)
    rcases hNnet.2.1 _ _ hxi hyi hxi hyi with ⟨zi, hzi, _, hxz, hyz⟩
    exact ⟨zi, fun _ => ⟨N, hN, hzi, hxz, hyz⟩⟩) (fun hni => ⟨∅, fun hi => absurd hi hni⟩)
  let fz := mkFunc X (fun i => Classical.choose (hPex i))
  have hfz_mem : fz ∈ (productNetSet X J).carrier := by
    rw [productNetSet_carrier hJ]
    refine (CARD_3.def5 hC.1.1 fz).mpr ⟨fz, (mkFunc_spec X _).1, rfl, (mkFunc_spec X _).2.1.trans hC.1.2.symm, fun i hi => ?_⟩
    have hiX : i ∈ X := hC.1.2 ▸ hi
    rw [(mkFunc_spec X _).2.2 i hiX]
    rcases Classical.choose_spec (hPex i) hiX with ⟨N, hN, hzi, _, _⟩
    rw [th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hiX hN.symm]; exact hzi
  refine ⟨fz, hfz_mem, hfz_mem, ?_, ?_⟩
  · refine (YELLOW_1.def4 hx hfz_mem).mpr ⟨x, fz, hfx, (mkFunc_spec X _).1, rfl, rfl, fun i hi => ?_⟩
    rcases Classical.choose_spec (hPex i) hi with ⟨N, hN, hzi, hxz, _⟩
    have hxi : FUNCT_1.apply x i ∈ N.carrier := by
      rw [← th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hi hN.symm]; exact hfxval i (hC.1.2.symm ▸ hi)
    refine ⟨N.toRelStr, netSetRelStrs_apply hi hN, hxi, ?_, ?_⟩
    · rw [(mkFunc_spec X _).2.2 i hi]; exact hzi
    · rw [(mkFunc_spec X _).2.2 i hi]; exact hxz
  · refine (YELLOW_1.def4 hy hfz_mem).mpr ⟨y, fz, hfy, (mkFunc_spec X _).1, rfl, rfl, fun i hi => ?_⟩
    rcases Classical.choose_spec (hPex i) hi with ⟨N, hN, hzi, _, hyz⟩
    have hyi : FUNCT_1.apply y i ∈ N.carrier := by
      rw [← th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hi hN.symm]; exact hfyval i (hC.1.2.symm ▸ hi)
    refine ⟨N.toRelStr, netSetRelStrs_apply hi hN, hyi, ?_, ?_⟩
    · rw [(mkFunc_spec X _).2.2 i hi]; exact hzi
    · rw [(mkFunc_spec X _).2.2 i hi]; exact hyz

/-- Mizar YELLOW_6:def 13: Iterated J (iterated net for a net Y and net_set J on Y.carrier). -/
noncomputable def Iterated {T : STRUCT_0.OneSorted.{u}} (Y : WAYBEL_0.NetStr T) (J : TarskiSet.{u})
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hJ : isNetSet Y.carrier T J) : WAYBEL_0.NetStr T where
  carrier := (YELLOW_3.prodRelStr Y.toRelStr (productNetSet Y.carrier J)).carrier
  InternalRel := (YELLOW_3.prodRelStr Y.toRelStr (productNetSet Y.carrier J)).InternalRel
  internalRel_rel := (YELLOW_3.prodRelStr Y.toRelStr (productNetSet Y.carrier J)).internalRel_rel
  mapping := mkFunc (YELLOW_3.prodRelStr Y.toRelStr (productNetSet Y.carrier J)).carrier
    (fun p => FUNCT_1.apply (XTUPLE_0.snd (XTUPLE_0.snd (FUNCT_1.apply J (XTUPLE_0.fst p))))
      (FUNCT_1.apply (XTUPLE_0.snd p) (XTUPLE_0.fst p)))
  mapping_fn := by
    have hspec := mkFunc_spec (YELLOW_3.prodRelStr Y.toRelStr (productNetSet Y.carrier J)).carrier
      (fun p => FUNCT_1.apply (XTUPLE_0.snd (XTUPLE_0.snd (FUNCT_1.apply J (XTUPLE_0.fst p))))
        (FUNCT_1.apply (XTUPLE_0.snd p) (XTUPLE_0.fst p)))
    refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 fun y hy => ?_
    rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨p, hpdom, rfl⟩
    have hp : p ∈ (YELLOW_3.prodRelStr Y.toRelStr (productNetSet Y.carrier J)).carrier := hspec.2.1 ▸ hpdom
    rw [hspec.2.2 p hp]
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨i, f, hi, hf, rfl⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    rcases (th24 hJ.1).mp hJ i hi with ⟨N, _, hN⟩
    rw [← hN]
    unfold encodeNetStr
    rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
    have hC := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
    have hf' : f ∈ CARD_3.product (PRALG_1.Carrier Y.carrier J) := productNetSet_carrier hJ ▸ hf
    rcases (CARD_3.def5 hC.1.1 f).mp hf' with ⟨_, _, rfl, _, hgval⟩
    have hfi : FUNCT_1.apply f i ∈ N.carrier := by
      rw [← th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hi hN.symm]; exact hgval i (hC.1.2.symm ▸ hi)
    exact FUNCT_2.th5 N.mapping_fn hTne hfi

/-- Iterated J is a net of T. -/
theorem Iterated_isNet {T : STRUCT_0.OneSorted.{u}} {Y : WAYBEL_0.NetStr T} {J : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hY : WAYBEL_0.isNet Y) (hJ : isNetSet Y.carrier T J) :
    WAYBEL_0.isNet (Iterated Y J hTne hJ) := by
  have hPne := productNetSet_isNonEmpty hJ
  have hPtr := productNetSet_isTransitive hJ
  have hPdir := productNetSet_isDirected hJ
  have hYne := ne_empty_of_not_isEmpty hY.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx hy hz hxy hyz
    rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
    rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
    rcases (ZFMISC_1.def2 _ _ z).mp hz with ⟨z1, z2, hz1, hz2, rfl⟩
    rcases YELLOW_3.th11.mpr hxy with ⟨h1, h2⟩
    rcases YELLOW_3.th11.mpr hyz with ⟨h3, h4⟩
    exact YELLOW_3.th11.mp ⟨hY.1 x1 y1 z1 hx1 hy1 hz1 h1 h3, hPtr x2 y2 z2 hx2 hy2 hz2 h2 h4⟩
  · intro x y hx hy _ _
    rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
    rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
    rcases hY.2.1 x1 y1 hx1 hy1 hx1 hy1 with ⟨z1, hz1, _, hxz1, hyz1⟩
    rcases hPdir x2 y2 hx2 hy2 hx2 hy2 with ⟨z2, hz2, _, hxz2, hyz2⟩
    have hz : TARSKI.pair z1 z2 ∈ (Iterated Y J hTne hJ).carrier := ZFMISC_1.th87.mpr ⟨hz1, hz2⟩
    exact ⟨TARSKI.pair z1 z2, hz, hz, YELLOW_3.th11.mp ⟨hxz1, hxz2⟩, YELLOW_3.th11.mp ⟨hyz1, hyz2⟩⟩
  · intro hempty
    have hex1 : ∃ i, i ∈ Y.carrier := Classical.byContradiction fun h => hYne (XBOOLE_0.empty_eq fun ⟨i, hi⟩ => h ⟨i, hi⟩)
    have hex2 : ∃ f, f ∈ (productNetSet Y.carrier J).carrier := Classical.byContradiction fun h => hPne (XBOOLE_0.empty_eq fun ⟨f, hf⟩ => h ⟨f, hf⟩)
    rcases hex1 with ⟨i, hi⟩; rcases hex2 with ⟨f, hf⟩
    exact not_mem_empty (TARSKI.pair i f) (hempty ▸ ZFMISC_1.th87.mpr ⟨hi, hf⟩)

/-- Mizar YELLOW_6:25 (Th25): if Y ∈ NetUniv T and ∀ i ∈ Y, J.i ∈ NetUniv T, then Iterated J ∈ NetUniv T. -/
theorem th25 {T : STRUCT_0.OneSorted.{u}} {Y : WAYBEL_0.NetStr T} {J : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hY : WAYBEL_0.isNet Y) (hJ : isNetSet Y.carrier T J)
    (hYU : encodeNetStr Y ∈ NetUniv T)
    (hJU : ∀ i, i ∈ Y.carrier → FUNCT_1.apply J i ∈ NetUniv T) :
    encodeNetStr (Iterated Y J hTne hJ) ∈ NetUniv T := by
  have hU := theUniverseOf_isUniverse hEx
  rcases (def11 hEx).mp hYU with ⟨Y', _, hYeq, hY'car⟩
  have hYcar : Y.carrier ∈ theUniverseOf T.carrier := (encodeNetStr_inj hYeq).1 ▸ hY'car
  have hC := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
  have hrng_sub : RELAT_1.rng (PRALG_1.Carrier Y.carrier J) ⊆ theUniverseOf T.carrier := by
    intro x hx
    rcases (FUNCT_1.def3 hC.1.1.2).mp hx with ⟨i, hidom, rfl⟩
    have hi : i ∈ Y.carrier := hC.1.2 ▸ hidom
    rcases (def11 hEx).mp (hJU i hi) with ⟨N, _, hNeq, hNcar⟩
    rw [th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hi hNeq.symm]; exact hNcar
  have hprodU : CARD_3.product (PRALG_1.Carrier Y.carrier J) ∈ theUniverseOf T.carrier :=
    th1 hU hC.1.1 (hC.1.2.symm ▸ hYcar) hrng_sub
  have hItcar : (Iterated Y J hTne hJ).carrier ∈ theUniverseOf T.carrier := by
    change ZFMISC_1.product Y.carrier (productNetSet Y.carrier J).carrier ∈ theUniverseOf T.carrier
    rw [productNetSet_carrier hJ]
    exact (CLASSES2.th61 hU hYcar hprodU).1
  exact (def11 hEx).mpr ⟨Iterated Y J hTne hJ, Iterated_isNet hTne hY hJ, rfl, hItcar⟩

/-- Mizar YELLOW_6:26 (Th26): carrier of Iterated J = [:carrier of N, product Carrier J:]. -/
theorem th26 {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T} {J : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hJ : isNetSet N.carrier T J) :
    (Iterated N J hTne hJ).carrier = ZFMISC_1.product N.carrier (CARD_3.product (PRALG_1.Carrier N.carrier J)) := by
  change ZFMISC_1.product N.carrier (productNetSet N.carrier J).carrier = _
  rw [productNetSet_carrier hJ]

/-- Mizar YELLOW_6:27 (Th27): (Iterated J).[i, f] = (J.i).(f.i). -/
theorem th27 {T : STRUCT_0.OneSorted.{u}} {Y : WAYBEL_0.NetStr T} {J i f : TarskiSet.{u}}
    {Ni : WAYBEL_0.NetStr T}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hJ : isNetSet Y.carrier T J)
    (hi : i ∈ Y.carrier) (hf : f ∈ (productNetSet Y.carrier J).carrier)
    (hJi : encodeNetStr Ni = FUNCT_1.apply J i) :
    WAYBEL_0.netApply (Iterated Y J hTne hJ) (TARSKI.pair i f) = WAYBEL_0.netApply Ni (FUNCT_1.apply f i) := by
  have hp : TARSKI.pair i f ∈ (YELLOW_3.prodRelStr Y.toRelStr (productNetSet Y.carrier J)).carrier :=
    ZFMISC_1.th87.mpr ⟨hi, hf⟩
  unfold WAYBEL_0.netApply Iterated
  dsimp only
  rw [(mkFunc_spec _ _).2.2 (TARSKI.pair i f) hp, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair, ← hJi]
  unfold encodeNetStr
  rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]

/-- Mizar YELLOW_6:28 (Th28): rng (mapping of Iterated J) ⊆ union of rng (mapping of J.i). -/
theorem th28 {T : STRUCT_0.OneSorted.{u}} {Y : WAYBEL_0.NetStr T} {J : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hJ : isNetSet Y.carrier T J) :
    ∀ x, x ∈ RELAT_1.rng (Iterated Y J hTne hJ).mapping →
      ∃ i, i ∈ Y.carrier ∧ ∃ Ni : WAYBEL_0.NetStr T, encodeNetStr Ni = FUNCT_1.apply J i ∧ x ∈ RELAT_1.rng Ni.mapping := by
  intro x hx
  have hIfun := FUNCT_2.functionOf_isFunction (Iterated Y J hTne hJ).mapping_fn
  rcases (FUNCT_1.def3 hIfun.2).mp hx with ⟨p, hpdom, rfl⟩
  have hp : p ∈ (Iterated Y J hTne hJ).carrier := (FUNCT_2.functionOf_dom_eq (Iterated Y J hTne hJ).mapping_fn hTne) ▸ hpdom
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨i, f, hi, hf, rfl⟩
  rcases (th24 hJ.1).mp hJ i hi with ⟨Ni, _, hNi⟩
  refine ⟨i, hi, Ni, hNi, ?_⟩
  have hval : FUNCT_1.apply (Iterated Y J hTne hJ).mapping (TARSKI.pair i f) = FUNCT_1.apply Ni.mapping (FUNCT_1.apply f i) :=
    th27 hTne hJ hi hf hNi
  rw [hval]
  have hC := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
  have hf' : f ∈ CARD_3.product (PRALG_1.Carrier Y.carrier J) := productNetSet_carrier hJ ▸ hf
  rcases (CARD_3.def5 hC.1.1 f).mp hf' with ⟨_, _, rfl, _, hgval⟩
  have hfi : FUNCT_1.apply f i ∈ Ni.carrier := by
    rw [← th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hi hNi.symm]; exact hgval i (hC.1.2.symm ▸ hi)
  have hNfun := FUNCT_2.functionOf_isFunction Ni.mapping_fn
  exact (FUNCT_1.def3 hNfun.2).mpr ⟨FUNCT_1.apply f i, (FUNCT_2.functionOf_dom_eq Ni.mapping_fn hTne).symm ▸ hfi, rfl⟩

/-! ## Section 7: Poset of Open Neighborhoods (Def14, Th29–Th31) -/

/-- Mizar YELLOW_6:def 14: OpenNeighborhoods p = (InclPoset { V ⊆ T : p ∈ V ∧ V is open })~. -/
noncomputable def OpenNeighborhoods (T : PRE_TOPC.TopStruct.{u}) (p : TarskiSet.{u}) : ORDERS_2.RelStr.{u} :=
  LATTICE3.dualRelStr (YELLOW_1.InclPoset (AXIOMS.sep T.topology (fun V => p ∈ V)))

/-- Registration: OpenNeighborhoods p is non-empty for a TopSpace T and p ∈ T. -/
theorem OpenNeighborhoods_nonempty {T : PRE_TOPC.TopStruct.{u}} {p : TarskiSet.{u}}
    (hTop : PRE_TOPC.isTopSpace T) (hp : p ∈ T.carrier) :
    (OpenNeighborhoods T p).carrier ≠ (∅ : TarskiSet.{u}) := by
  intro hempty
  have hTmem : T.carrier ∈ (OpenNeighborhoods T p).carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨hTop.1, hp⟩
  exact not_mem_empty T.carrier (hempty ▸ hTmem)

/-- Mizar YELLOW_6:29 (Th29): every element of OpenNeighborhoods p is an open subset of T containing p. -/
theorem th29 {T : PRE_TOPC.TopStruct.{u}} {p x : TarskiSet.{u}}
    (hx : x ∈ (OpenNeighborhoods T p).carrier) :
    x ⊆ T.carrier ∧ p ∈ x ∧ PRE_TOPC.isOpen T x := by
  rcases (AXIOMS.sep_iff _ _ _).mp hx with ⟨hopen, hpx⟩
  exact ⟨(ZFMISC_1.def1 _ _).mp (T.topology_family _ hopen), hpx, hopen⟩

/-- Mizar YELLOW_6:30 (Th30): x ∈ OpenNeighborhoods p ↔ p ∈ x ∧ x is open. -/
theorem th30 {T : PRE_TOPC.TopStruct.{u}} {p x : TarskiSet.{u}} :
    x ∈ (OpenNeighborhoods T p).carrier ↔ p ∈ x ∧ PRE_TOPC.isOpen T x := by
  change x ∈ AXIOMS.sep T.topology (fun V => p ∈ V) ↔ _
  rw [AXIOMS.sep_iff]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- Mizar YELLOW_6:31 (Th31): x ≤ y in OpenNeighborhoods p ↔ y ⊆ x. -/
theorem th31 {T : PRE_TOPC.TopStruct.{u}} {p x y : TarskiSet.{u}}
    (hTop : PRE_TOPC.isTopSpace T) (hp : p ∈ T.carrier)
    (hx : x ∈ (OpenNeighborhoods T p).carrier) (hy : y ∈ (OpenNeighborhoods T p).carrier) :
    ORDERS_2.le (OpenNeighborhoods T p) x y ↔ y ⊆ x := by
  have hne : AXIOMS.sep T.topology (fun V => p ∈ V) ≠ ∅ := OpenNeighborhoods_nonempty hTop hp
  change TARSKI.pair x y ∈ RELAT_1.converse (YELLOW_1.InclPoset (AXIOMS.sep T.topology (fun V => p ∈ V))).InternalRel ↔ _
  rw [RELAT_1.def7]
  exact YELLOW_1.th3 hne hy hx

/-- Registration: OpenNeighborhoods p is transitive and directed. -/
theorem OpenNeighborhoods_isTransitive {T : PRE_TOPC.TopStruct.{u}} {p : TarskiSet.{u}}
    (hTop : PRE_TOPC.isTopSpace T) (hp : p ∈ T.carrier) :
    ORDERS_2.isTransitive (OpenNeighborhoods T p) := by
  intro x y z hx hy hz hxy hyz
  exact (th31 hTop hp hx hz).mpr (XBOOLE_1.th1 ((th31 hTop hp hy hz).mp hyz) ((th31 hTop hp hx hy).mp hxy))

theorem OpenNeighborhoods_isDirected {T : PRE_TOPC.TopStruct.{u}} {p : TarskiSet.{u}}
    (hTop : PRE_TOPC.isTopSpace T) (hp : p ∈ T.carrier) :
    WAYBEL_0.isDirected (OpenNeighborhoods T p) (OpenNeighborhoods T p).carrier := by
  intro x y hx hy _ _
  rcases th29 hx with ⟨hxsub, hpx, hxopen⟩
  rcases th29 hy with ⟨hysub, hpy, hyopen⟩
  have hz : x ∩ y ∈ (OpenNeighborhoods T p).carrier :=
    th30.mpr ⟨(XBOOLE_0.def4 _ _ _).mpr ⟨hpx, hpy⟩, hTop.2.2 x y hxsub hysub hxopen hyopen⟩
  exact ⟨x ∩ y, hz, hz, (th31 hTop hp hx hz).mpr (fun z hz' => ((XBOOLE_0.def4 x y z).mp hz').1), (th31 hTop hp hy hz).mpr (fun z hz' => ((XBOOLE_0.def4 x y z).mp hz').2)⟩

/-! ## Section 8: Limits of Nets (Def15–Def17, Th32–Th39) -/

/-- Mizar YELLOW_6:def 15: Lim N = { p ∈ T : ∀ V : a_neighborhood of p, N is_eventually_in V }. -/
noncomputable def Lim {T : PRE_TOPC.TopStruct.{u}} (N : WAYBEL_0.NetStr T.toOneSorted) : TarskiSet.{u} :=
  AXIOMS.sep T.carrier (fun p => ∀ V, CONNSP_2.isNeighborhoodOfPoint T p V → WAYBEL_0.isEventuallyIn N V)

theorem def15 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {p : TarskiSet.{u}} :
    p ∈ Lim N ↔ p ∈ T.carrier ∧ ∀ V, CONNSP_2.isNeighborhoodOfPoint T p V → WAYBEL_0.isEventuallyIn N V :=
  AXIOMS.sep_iff _ _ _

theorem Lim_subset {T : PRE_TOPC.TopStruct.{u}} (N : WAYBEL_0.NetStr T.toOneSorted) :
    Lim N ⊆ T.carrier :=
  fun _ hp => (def15.mp hp).1

/-- Mizar YELLOW_6:32 (Th32): if Y is a subnet of N, then Lim N ⊆ Lim Y. -/
theorem th32 {T : PRE_TOPC.TopStruct.{u}} {N Y : WAYBEL_0.NetStr T.toOneSorted}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hYN : isSubnet Y N) :
    Lim N ⊆ Lim Y := by
  rcases hYN with ⟨_, hNnet, f, hf, hmap, hcof⟩
  have hNne := ne_empty_of_not_isEmpty hNnet.2.2
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hNfun := FUNCT_2.functionOf_isFunction N.mapping_fn
  intro p hp
  rcases def15.mp hp with ⟨hpT, hpLim⟩
  refine def15.mpr ⟨hpT, fun V hV => ?_⟩
  rcases hpLim V hV with ⟨ii, hii, hiiV⟩
  rcases hcof ii hii with ⟨n, hn, hncof⟩
  refine ⟨n, hn, fun j hj hnj => ?_⟩
  have hdom_c : j ∈ RELAT_1.dom (RELAT_1.comp f N.mapping) := by
    rw [← hmap, FUNCT_2.functionOf_dom_eq Y.mapping_fn hTne]; exact hj
  change FUNCT_1.apply Y.mapping j ∈ V
  rw [hmap, FUNCT_1.th12 hffun.2 hNfun.2 hdom_c]
  exact hiiV (FUNCT_1.apply f j) (FUNCT_2.th5 hf hNne hj) (hncof j hj hnj)

/-- Mizar YELLOW_6:33 (Th33): for a constant net N, the_value_of N ∈ Lim N. -/
theorem th33 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) (hconst : isConstantNet N) :
    theValueOf N ∈ Lim N := by
  have hNne := ne_empty_of_not_isEmpty hN.2.2
  have hex : ∃ i, i ∈ N.carrier := Classical.byContradiction fun h =>
    hNne (XBOOLE_0.empty_eq fun ⟨i, hi⟩ => h ⟨i, hi⟩)
  rcases hex with ⟨i, hi⟩
  have hpT : theValueOf N ∈ T.carrier := by
    rw [← th16 hTne hconst hi]; exact FUNCT_2.th5 N.mapping_fn hTne hi
  refine def15.mpr ⟨hpT, fun V hV => ⟨i, hi, fun j hj _ => ?_⟩⟩
  rw [th16 hTne hconst hj]; exact CONNSP_2.th4 hV

/-- Mizar YELLOW_6:34 (Th34): if p ∈ Lim N and d ∈ N, then p ∈ Cl { N.c : c ∈ N, d ≤ c }. -/
theorem th34 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {p d : TarskiSet.{u}}
    (hTop : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hN : WAYBEL_0.isNet N) (hp : p ∈ Lim N) (hd : d ∈ N.carrier) :
    ∃ S, S ⊆ T.carrier ∧ (∀ x, x ∈ S ↔ ∃ c, c ∈ N.carrier ∧ ORDERS_2.le N.toRelStr d c ∧ x = WAYBEL_0.netApply N c) ∧
      p ∈ PRE_TOPC.Cl T S := by
  rcases def15.mp hp with ⟨hpT, hpLim⟩
  let S := AXIOMS.sep T.carrier (fun x => ∃ c, c ∈ N.carrier ∧ ORDERS_2.le N.toRelStr d c ∧ x = WAYBEL_0.netApply N c)
  have hSsub : S ⊆ T.carrier := fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1
  have hSiff : ∀ x, x ∈ S ↔ ∃ c, c ∈ N.carrier ∧ ORDERS_2.le N.toRelStr d c ∧ x = WAYBEL_0.netApply N c := fun x => by
    rw [AXIOMS.sep_iff]
    refine ⟨fun h => h.2, fun ⟨c, hc, hdc, hxc⟩ => ⟨?_, c, hc, hdc, hxc⟩⟩
    rw [hxc]; exact FUNCT_2.th5 N.mapping_fn hTne hc
  refine ⟨S, hSsub, hSiff, (CONNSP_2.th27 hTop hSsub hpT).mpr fun G hG => ?_⟩
  rcases hpLim G hG with ⟨i, hi, hiG⟩
  rcases hN.2.1 d i hd hi hd hi with ⟨e, he, _, hde, hie⟩
  intro hmiss
  exact not_mem_empty (WAYBEL_0.netApply N e)
    (hmiss ▸ (XBOOLE_0.def4 G S _).mpr ⟨hiG e he hie, (hSiff _).mpr ⟨e, he, hde, rfl⟩⟩)

/-- Mizar YELLOW_6:35 (Th35): T is Hausdorff (T_2) iff every net in T has at most one limit. -/
theorem th35 {T : PRE_TOPC.TopStruct.{u}} (hTop : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isT2 T ↔ ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
      ∀ p q, p ∈ Lim N → q ∈ Lim N → p = q := by
  constructor
  · intro hT2 N hN p q hp hq
    rcases def15.mp hp with ⟨hpT, hpLim⟩
    rcases def15.mp hq with ⟨hqT, hqLim⟩
    exact Classical.byContradiction fun hne => by
      rcases hT2 p q (SUBSET_1.isElement_of hpT) (SUBSET_1.isElement_of hqT) hne with
        ⟨W, V, hWsub, hVsub, hWop, hVop, hpW, hqV, hmiss⟩
      exact th17 hN (hpLim W (CONNSP_2.th3 hTop hWsub hWop hpW)) (hqLim V (CONNSP_2.th3 hTop hVsub hVop hqV)) hmiss
  · intro huniq p q hpEl hqEl hne
    have hpT : p ∈ T.carrier := SUBSET_1.isElement_mem (fun h => hTne (XBOOLE_0.empty_eq h)) hpEl
    have hqT : q ∈ T.carrier := SUBSET_1.isElement_mem (fun h => hTne (XBOOLE_0.empty_eq h)) hqEl
    exact Classical.byContradiction fun hno => by
      have hmeet : ∀ W V, W ⊆ T.carrier → V ⊆ T.carrier → PRE_TOPC.isOpen T W → PRE_TOPC.isOpen T V →
          p ∈ W → q ∈ V → ∃ z, z ∈ W ∩ V := fun W V hWs hVs hWo hVo hpW hqV =>
        Classical.byContradiction fun hnone =>
          hno ⟨W, V, hWs, hVs, hWo, hVo, hpW, hqV, XBOOLE_0.empty_eq fun ⟨z, hz⟩ => hnone ⟨z, hz⟩⟩
      let pN := YELLOW_3.prodRelStr (OpenNeighborhoods T p) (OpenNeighborhoods T q)
      have hex_pt : ∀ u, ∃ z, (u ∈ pN.carrier → z ∈ XTUPLE_0.fst u ∩ XTUPLE_0.snd u) := fun u =>
        Classical.byCases (fun hu : u ∈ pN.carrier => by
          rcases (ZFMISC_1.def2 _ _ u).mp hu with ⟨W, V, hW, hV, rfl⟩
          rcases th29 hW with ⟨hWs, hpW, hWo⟩
          rcases th29 hV with ⟨hVs, hqV, hVo⟩
          rcases hmeet W V hWs hVs hWo hVo hpW hqV with ⟨z, hz⟩
          exact ⟨z, fun _ => by rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]; exact hz⟩)
        (fun hnu => ⟨∅, fun hu => absurd hu hnu⟩)
      let N : WAYBEL_0.NetStr T.toOneSorted := {
        carrier := pN.carrier
        InternalRel := pN.InternalRel
        internalRel_rel := pN.internalRel_rel
        mapping := mkFunc pN.carrier (fun u => Classical.choose (hex_pt u))
        mapping_fn := by
          have hspec := mkFunc_spec pN.carrier (fun u => Classical.choose (hex_pt u))
          refine FUNCT_2.functionOf_of hspec.1 hspec.2.1 fun y hy => ?_
          rcases (FUNCT_1.def3 hspec.1.2).mp hy with ⟨u, hudom, rfl⟩
          have hu : u ∈ pN.carrier := hspec.2.1 ▸ hudom
          rw [hspec.2.2 u hu]
          have hz := Classical.choose_spec (hex_pt u) hu
          rcases (ZFMISC_1.def2 _ _ u).mp hu with ⟨W, V, hW, _, rfl⟩
          have hz' : Classical.choose (hex_pt (TARSKI.pair W V)) ∈ W ∩ V := by
            simpa only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using hz
          exact (th29 hW).1 _ ((XBOOLE_0.def4 W V _).mp hz').1
      }
      have hNnet : WAYBEL_0.isNet N := by
        have hptr := OpenNeighborhoods_isTransitive hTop hpT
        have hqtr := OpenNeighborhoods_isTransitive hTop hqT
        have hpdir := OpenNeighborhoods_isDirected hTop hpT
        have hqdir := OpenNeighborhoods_isDirected hTop hqT
        refine ⟨?_, ?_, ?_⟩
        · intro x y z hx hy hz hxy hyz
          rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
          rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
          rcases (ZFMISC_1.def2 _ _ z).mp hz with ⟨z1, z2, hz1, hz2, rfl⟩
          rcases YELLOW_3.th11.mpr hxy with ⟨h1, h2⟩
          rcases YELLOW_3.th11.mpr hyz with ⟨h3, h4⟩
          exact YELLOW_3.th11.mp ⟨hptr x1 y1 z1 hx1 hy1 hz1 h1 h3, hqtr x2 y2 z2 hx2 hy2 hz2 h2 h4⟩
        · intro x y hx hy _ _
          rcases (ZFMISC_1.def2 _ _ x).mp hx with ⟨x1, x2, hx1, hx2, rfl⟩
          rcases (ZFMISC_1.def2 _ _ y).mp hy with ⟨y1, y2, hy1, hy2, rfl⟩
          rcases hpdir x1 y1 hx1 hy1 hx1 hy1 with ⟨z1, hz1, _, hxz1, hyz1⟩
          rcases hqdir x2 y2 hx2 hy2 hx2 hy2 with ⟨z2, hz2, _, hxz2, hyz2⟩
          have hz : TARSKI.pair z1 z2 ∈ N.carrier := ZFMISC_1.th87.mpr ⟨hz1, hz2⟩
          exact ⟨TARSKI.pair z1 z2, hz, hz, YELLOW_3.th11.mp ⟨hxz1, hxz2⟩, YELLOW_3.th11.mp ⟨hyz1, hyz2⟩⟩
        · intro hempty
          have hT1 : T.carrier ∈ (OpenNeighborhoods T p).carrier := th30.mpr ⟨hpT, hTop.1⟩
          have hT2' : T.carrier ∈ (OpenNeighborhoods T q).carrier := th30.mpr ⟨hqT, hTop.1⟩
          exact not_mem_empty (TARSKI.pair T.carrier T.carrier) (hempty ▸ ZFMISC_1.th87.mpr ⟨hT1, hT2'⟩)
      have hpLim : p ∈ Lim N := by
        refine def15.mpr ⟨hpT, fun G hG => ?_⟩
        rcases (CONNSP_2.th6 hTop hG.1).mp hG with ⟨W, _, hWop, hWG, hpW⟩
        have hWmem : W ∈ (OpenNeighborhoods T p).carrier := th30.mpr ⟨hpW, hWop⟩
        have hTmem : T.carrier ∈ (OpenNeighborhoods T q).carrier := th30.mpr ⟨hqT, hTop.1⟩
        refine ⟨TARSKI.pair W T.carrier, ZFMISC_1.th87.mpr ⟨hWmem, hTmem⟩, fun u hu hle => ?_⟩
        rcases (ZFMISC_1.def2 _ _ u).mp hu with ⟨W', V', hW', hV', rfl⟩
        rcases YELLOW_3.th11.mpr hle with ⟨hWW', _⟩
        have hsub : W' ⊆ W := (th31 hTop hpT hWmem hW').mp hWW'
        have hval : WAYBEL_0.netApply N (TARSKI.pair W' V') = Classical.choose (hex_pt (TARSKI.pair W' V')) :=
          (mkFunc_spec pN.carrier _).2.2 _ hu
        rw [hval]
        have hz : Classical.choose (hex_pt (TARSKI.pair W' V')) ∈ W' ∩ V' := by
          simpa only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using Classical.choose_spec (hex_pt (TARSKI.pair W' V')) hu
        exact hWG _ (hsub _ ((XBOOLE_0.def4 W' V' _).mp hz).1)
      have hqLim : q ∈ Lim N := by
        refine def15.mpr ⟨hqT, fun G hG => ?_⟩
        rcases (CONNSP_2.th6 hTop hG.1).mp hG with ⟨V, _, hVop, hVG, hqV⟩
        have hTmem : T.carrier ∈ (OpenNeighborhoods T p).carrier := th30.mpr ⟨hpT, hTop.1⟩
        have hVmem : V ∈ (OpenNeighborhoods T q).carrier := th30.mpr ⟨hqV, hVop⟩
        refine ⟨TARSKI.pair T.carrier V, ZFMISC_1.th87.mpr ⟨hTmem, hVmem⟩, fun u hu hle => ?_⟩
        rcases (ZFMISC_1.def2 _ _ u).mp hu with ⟨W', V', hW', hV', rfl⟩
        rcases YELLOW_3.th11.mpr hle with ⟨_, hVV'⟩
        have hsub : V' ⊆ V := (th31 hTop hqT hVmem hV').mp hVV'
        have hval : WAYBEL_0.netApply N (TARSKI.pair W' V') = Classical.choose (hex_pt (TARSKI.pair W' V')) :=
          (mkFunc_spec pN.carrier _).2.2 _ hu
        rw [hval]
        have hz : Classical.choose (hex_pt (TARSKI.pair W' V')) ∈ W' ∩ V' := by
          simpa only [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] using Classical.choose_spec (hex_pt (TARSKI.pair W' V')) hu
        exact hVG _ (hsub _ ((XBOOLE_0.def4 W' V' _).mp hz).2)
      exact hne (huniq N hNnet p q hpLim hqLim)

/-- Mizar YELLOW_6:def 16: N is convergent iff Lim N ≠ ∅. -/
def isConvergent {T : PRE_TOPC.TopStruct.{u}} (N : WAYBEL_0.NetStr T.toOneSorted) : Prop :=
  Lim N ≠ (∅ : TarskiSet.{u})

/-- Registration: every constant net is convergent. -/
theorem isConstantNet_isConvergent {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) (hconst : isConstantNet N) :
    isConvergent N :=
  fun hempty => not_mem_empty (theValueOf N) (hempty ▸ th33 hTne hN hconst)

/-- Mizar YELLOW_6:def 17: lim N — the unique limit of a convergent net in a Hausdorff space. -/
theorem lim_ex {T : PRE_TOPC.TopStruct.{u}} (N : WAYBEL_0.NetStr T.toOneSorted) :
    ∃ p, p ∈ Lim N ∨ Lim N = (∅ : TarskiSet.{u}) := by
  by_cases h : Lim N = (∅ : TarskiSet.{u})
  · exact ⟨∅, Or.inr h⟩
  · have hex : ∃ p, p ∈ Lim N := Classical.byContradiction fun hall =>
      h (XBOOLE_0.empty_eq fun ⟨p, hp⟩ => hall ⟨p, hp⟩)
    rcases hex with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩

noncomputable def lim {T : PRE_TOPC.TopStruct.{u}} (N : WAYBEL_0.NetStr T.toOneSorted) : TarskiSet.{u} :=
  Classical.choose (lim_ex N)

theorem def17 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted}
    (hconv : isConvergent N) : lim N ∈ Lim N := by
  rcases Classical.choose_spec (lim_ex N) with hp | hempty
  · exact hp
  · exact absurd hempty hconv

/-- Mizar YELLOW_6:36 (Th36): in a Hausdorff space, lim N = the_value_of N for constant net N. -/
theorem th36 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted}
    (hTop : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT2 : PRE_TOPC.isT2 T)
    (hN : WAYBEL_0.isNet N) (hconst : isConstantNet N) :
    lim N = theValueOf N :=
  (th35 hTop hTne).mp hT2 N hN (lim N) (theValueOf N)
    (def17 (isConstantNet_isConvergent hTne hN hconst)) (th33 hTne hN hconst)

/-- Mizar YELLOW_6:37 (Th37): if p ∉ Lim N, then ∃ subnet Y of N with no subnet Z of Y having p ∈ Lim Z. -/
theorem th37 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {p : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N)
    (hpT : p ∈ T.carrier) (hnotLim : p ∉ Lim N) :
    ∃ Y : WAYBEL_0.NetStr T.toOneSorted, isSubnet Y N ∧ Y.carrier ⊆ N.carrier ∧
      ¬ ∃ Z : WAYBEL_0.NetStr T.toOneSorted, isSubnet Z Y ∧ p ∈ Lim Z := by
  have hexV : ∃ V, CONNSP_2.isNeighborhoodOfPoint T p V ∧ ¬ WAYBEL_0.isEventuallyIn N V :=
    Classical.byContradiction fun hall => hnotLim (def15.mpr ⟨hpT, fun V hV =>
      Classical.byContradiction fun hne => hall ⟨V, hV, hne⟩⟩)
  rcases hexV with ⟨V, hV, hnotEv⟩
  have hoften : WAYBEL_0.isOftenIn N (T.carrier \ V) := by
    intro i hi
    have hexj : ∃ j, j ∈ N.carrier ∧ ORDERS_2.le N.toRelStr i j ∧ WAYBEL_0.netApply N j ∉ V :=
      Classical.byContradiction fun hall => hnotEv ⟨i, hi, fun j hj hij =>
        Classical.byContradiction fun hnj => hall ⟨j, hj, hij, hnj⟩⟩
    rcases hexj with ⟨j, hj, hij, hnj⟩
    exact ⟨j, hj, hij, (XBOOLE_0.def5 T.carrier V _).mpr ⟨FUNCT_2.th5 N.mapping_fn hTne hj, hnj⟩⟩
  refine ⟨netRestrict N (T.carrier \ V), th22 hTne hN hoften, (netRestrict_isFullSubNetStr N _).1.1.1, ?_⟩
  rintro ⟨Z, hZY, hpZ⟩
  have hZevV : WAYBEL_0.isEventuallyIn Z V := (def15.mp hpZ).2 V hV
  have hZevC : WAYBEL_0.isEventuallyIn Z (T.carrier \ V) := by
    rcases hZY with ⟨_, hYnet, f, hf, hmap, hcof⟩
    have hYne := ne_empty_of_not_isEmpty hYnet.2.2
    have hffun := FUNCT_2.functionOf_isFunction hf
    have hYfun := FUNCT_2.functionOf_isFunction (netRestrict N (T.carrier \ V)).mapping_fn
    rcases th23 hTne hN hoften with ⟨i0, hi0, hi0C⟩
    rcases hcof i0 hi0 with ⟨n, hn, hncof⟩
    refine ⟨n, hn, fun j hj hnj => ?_⟩
    have hdom_c : j ∈ RELAT_1.dom (RELAT_1.comp f (netRestrict N (T.carrier \ V)).mapping) := by
      rw [← hmap, FUNCT_2.functionOf_dom_eq Z.mapping_fn hTne]; exact hj
    change FUNCT_1.apply Z.mapping j ∈ T.carrier \ V
    rw [hmap, FUNCT_1.th12 hffun.2 hYfun.2 hdom_c]
    exact hi0C (FUNCT_1.apply f j) (FUNCT_2.th5 hf hYne hj) (hncof j hj hnj)
  have hdisj : XBOOLE_0.misses V (T.carrier \ V) :=
    XBOOLE_0.empty_eq fun ⟨x, hx⟩ =>
      ((XBOOLE_0.def5 T.carrier V x).mp ((XBOOLE_0.def4 V (T.carrier \ V) x).mp hx).2).2
        ((XBOOLE_0.def4 V (T.carrier \ V) x).mp hx).1
  exact th17 hZY.1 hZevV hZevC hdisj

/-- Mizar YELLOW_6:38 (Th38): universe-preserving version of Th37 (Y ∈ NetUniv T). -/
theorem th38 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {p : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N)
    (hNU : encodeNetStr N ∈ NetUniv T.toOneSorted) (hpT : p ∈ T.carrier) (hnotLim : p ∉ Lim N) :
    ∃ Y : WAYBEL_0.NetStr T.toOneSorted, isSubnet Y N ∧ encodeNetStr Y ∈ NetUniv T.toOneSorted ∧
      ¬ ∃ Z : WAYBEL_0.NetStr T.toOneSorted, isSubnet Z Y ∧ p ∈ Lim Z := by
  rcases th37 hTne hN hpT hnotLim with ⟨Y, hYN, hYsub, hnoZ⟩
  rcases (def11 hEx).mp hNU with ⟨N', _, hNeq, hN'car⟩
  have hNcar : N.carrier ∈ theUniverseOf T.carrier := (encodeNetStr_inj hNeq).1 ▸ hN'car
  have hU := theUniverseOf_isUniverse hEx
  have hYcar : Y.carrier ∈ theUniverseOf T.carrier := hU.1.2.1 _ _ hNcar hYsub
  exact ⟨Y, hYN, (def11 hEx).mpr ⟨Y, hYN.1, rfl, hYcar⟩, hnoZ⟩

/-- Mizar YELLOW_6:39 (Th39): iterated limits theorem for topological spaces. -/
theorem th39 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {p J : TarskiSet.{u}}
    (hTop : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hJ : isNetSet N.carrier T.toOneSorted J) (hp : p ∈ Lim N)
    (hJlim : ∀ i, i ∈ N.carrier → ∀ Ni : WAYBEL_0.NetStr T.toOneSorted, encodeNetStr Ni = FUNCT_1.apply J i →
      WAYBEL_0.netApply N i ∈ Lim Ni) :
    p ∈ Lim (Iterated N J hTne hJ) := by
  rcases def15.mp hp with ⟨hpT, hpLim⟩
  have hC := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
  refine def15.mpr ⟨hpT, fun V hV => ?_⟩
  rcases (CONNSP_2.th6 hTop hV.1).mp hV with ⟨W, hWsub, hWop, hWV, hpW⟩
  rcases hpLim W (CONNSP_2.th3 hTop hWsub hWop hpW) with ⟨i0, hi0, hi0W⟩
  have hPex : ∀ i, ∃ zi, (i ∈ N.carrier → ∃ Ni : WAYBEL_0.NetStr T.toOneSorted, encodeNetStr Ni = FUNCT_1.apply J i ∧
      zi ∈ Ni.carrier ∧ (ORDERS_2.le N.toRelStr i0 i → ∀ k, k ∈ Ni.carrier → ORDERS_2.le Ni.toRelStr zi k → WAYBEL_0.netApply Ni k ∈ W)) :=
    fun i => Classical.byCases (fun hi : i ∈ N.carrier => by
      rcases (th24 hJ.1).mp hJ i hi with ⟨Ni, hNinet, hNi⟩
      by_cases hle : ORDERS_2.le N.toRelStr i0 i
      · have hNiW : WAYBEL_0.netApply N i ∈ W := hi0W i hi hle
        have hLimNi := hJlim i hi Ni hNi
        rcases (def15.mp hLimNi).2 W (CONNSP_2.th3 hTop hWsub hWop hNiW) with ⟨zi, hzi, hziW⟩
        exact ⟨zi, fun _ => ⟨Ni, hNi, hzi, fun _ => hziW⟩⟩
      · have hNine := ne_empty_of_not_isEmpty hNinet.2.2
        have hex : ∃ zi, zi ∈ Ni.carrier := Classical.byContradiction fun h => hNine (XBOOLE_0.empty_eq fun ⟨z, hz⟩ => h ⟨z, hz⟩)
        rcases hex with ⟨zi, hzi⟩
        exact ⟨zi, fun _ => ⟨Ni, hNi, hzi, fun hle' => absurd hle' hle⟩⟩)
    (fun hni => ⟨∅, fun hi => absurd hi hni⟩)
  let f0 := mkFunc N.carrier (fun i => Classical.choose (hPex i))
  have hf0 : f0 ∈ (productNetSet N.carrier J).carrier := by
    rw [productNetSet_carrier hJ]
    refine (CARD_3.def5 hC.1.1 f0).mpr ⟨f0, (mkFunc_spec N.carrier _).1, rfl, (mkFunc_spec N.carrier _).2.1.trans hC.1.2.symm, fun i hi => ?_⟩
    have hiN : i ∈ N.carrier := hC.1.2 ▸ hi
    rw [(mkFunc_spec N.carrier _).2.2 i hiN]
    rcases Classical.choose_spec (hPex i) hiN with ⟨Ni, hNi, hzi, _⟩
    rw [th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hiN hNi.symm]; exact hzi
  refine ⟨TARSKI.pair i0 f0, ZFMISC_1.th87.mpr ⟨hi0, hf0⟩, fun u hu hle => ?_⟩
  rcases (ZFMISC_1.def2 _ _ u).mp hu with ⟨i, f, hi, hf, rfl⟩
  rcases YELLOW_3.th11.mpr hle with ⟨hi0i, hf0f⟩
  rcases Classical.choose_spec (hPex i) hi with ⟨Ni, hNi, _, hziW⟩
  rw [th27 hTne hJ hi hf hNi]
  rcases (YELLOW_1.def4 hf0 hf).mp hf0f with ⟨f0', f', _, _, hf0eq, hfeq, hcomp⟩
  rw [hf0eq, hfeq] at hcomp
  rcases hcomp i hi with ⟨R, hR, _, hfiR, hleR⟩
  have hRN := netSetRelStrs_apply hi hNi
  have hReq : R.carrier = Ni.carrier ∧ R.InternalRel = Ni.InternalRel := XTUPLE_0.th1 (hR.symm.trans hRN)
  have hfi : FUNCT_1.apply f i ∈ Ni.carrier := hReq.1 ▸ hfiR
  have hle_i : ORDERS_2.le Ni.toRelStr (Classical.choose (hPex i)) (FUNCT_1.apply f i) := by
    have hle' : ORDERS_2.le Ni.toRelStr (FUNCT_1.apply f0 i) (FUNCT_1.apply f i) := by
      change TARSKI.pair (FUNCT_1.apply f0 i) (FUNCT_1.apply f i) ∈ Ni.InternalRel
      rw [← hReq.2]; exact hleR
    rwa [(mkFunc_spec N.carrier _).2.2 i hi] at hle'
  exact hWV _ (hziW hi0i (FUNCT_1.apply f i) hfi hle_i)

/-! ## Section 9: Convergence Classes and Kelley's Theorem (Def18–Def25, Th40–Th44) -/

/-- Mizar YELLOW_6:def 18: Convergence-Class of S (subset of [:NetUniv S, carrier of S:]). -/
def isConvergenceClass (S : STRUCT_0.OneSorted.{u}) (C : TarskiSet.{u}) : Prop :=
  C ⊆ ZFMISC_1.product (NetUniv S) S.carrier

theorem isConvergenceClass_isRelation {S : STRUCT_0.OneSorted.{u}} {C : TarskiSet.{u}}
    (hC : isConvergenceClass S C) : RELAT_1.isRelation C :=
  fun p hp => let ⟨a, b, _, _, hab⟩ := (ZFMISC_1.def2 _ _ p).mp (hC p hp); ⟨a, b, hab⟩

/-- Mizar YELLOW_6:def 19: Convergence T = { [N, p] ∈ [:NetUniv T, |T|:] : p ∈ Lim N }. -/
noncomputable def Convergence (T : PRE_TOPC.TopStruct.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (NetUniv T.toOneSorted) T.carrier)
    (fun x => ∃ N : WAYBEL_0.NetStr T.toOneSorted, ∃ p, x = TARSKI.pair (encodeNetStr N) p ∧ p ∈ Lim N)

theorem Convergence_isConvergenceClass (T : PRE_TOPC.TopStruct.{u}) :
    isConvergenceClass T.toOneSorted (Convergence T) :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem def19 {T : PRE_TOPC.TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {p : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hp : p ∈ T.carrier) :
    TARSKI.pair (encodeNetStr N) p ∈ Convergence T ↔ encodeNetStr N ∈ NetUniv T.toOneSorted ∧ p ∈ Lim N := by
  unfold Convergence; rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hmem, N', p', heq, hp'⟩
    rcases XTUPLE_0.th1 heq with ⟨hNeq, rfl⟩
    rcases encodeNetStr_inj hNeq with ⟨hcar, hrel, hmap⟩
    have hNeq' : N = N' := by
      rcases N with ⟨⟨⟨c1⟩, r1, _⟩, m1, _⟩
      rcases N' with ⟨⟨⟨c2⟩, r2, _⟩, m2, _⟩
      simp only at hcar hrel hmap; subst hcar; subst hrel; subst hmap; rfl
    exact ⟨(ZFMISC_1.th87.mp hmem).1, hNeq' ▸ hp'⟩
  · rintro ⟨hNU, hpLim⟩
    have _ := hEx
    exact ⟨ZFMISC_1.th87.mpr ⟨hNU, hp⟩, N, p, rfl, hpLim⟩

/-- Mizar YELLOW_6:def 20: (CONSTANTS). -/
def isConstants (T : STRUCT_0.OneSorted.{u}) (C : TarskiSet.{u}) : Prop :=
  ∀ N : WAYBEL_0.NetStr T, WAYBEL_0.isNet N → isConstantNet N →
    encodeNetStr N ∈ NetUniv T → TARSKI.pair (encodeNetStr N) (theValueOf N) ∈ C

/-- Mizar YELLOW_6:def 21: (SUBNETS). -/
def isSubnets (T : STRUCT_0.OneSorted.{u}) (C : TarskiSet.{u}) : Prop :=
  ∀ N Y : WAYBEL_0.NetStr T, isSubnet Y N → encodeNetStr Y ∈ NetUniv T →
    ∀ p, p ∈ T.carrier → TARSKI.pair (encodeNetStr N) p ∈ C → TARSKI.pair (encodeNetStr Y) p ∈ C

/-- Mizar YELLOW_6:def 22: (DIVERGENCE). -/
def isDivergence (T : STRUCT_0.OneSorted.{u}) (C : TarskiSet.{u}) : Prop :=
  ∀ X : WAYBEL_0.NetStr T, WAYBEL_0.isNet X → ∀ p, p ∈ T.carrier →
    encodeNetStr X ∈ NetUniv T → TARSKI.pair (encodeNetStr X) p ∉ C →
      ∃ Y : WAYBEL_0.NetStr T, isSubnet Y X ∧ encodeNetStr Y ∈ NetUniv T ∧
        ¬ ∃ Z : WAYBEL_0.NetStr T, isSubnet Z Y ∧ TARSKI.pair (encodeNetStr Z) p ∈ C

/-- Mizar YELLOW_6:def 23: (ITERATED_LIMITS). -/
def isIteratedLimits (T : STRUCT_0.OneSorted.{u}) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (C : TarskiSet.{u}) : Prop :=
  ∀ X : WAYBEL_0.NetStr T, WAYBEL_0.isNet X → ∀ p, p ∈ T.carrier →
    TARSKI.pair (encodeNetStr X) p ∈ C →
    ∀ J, (hJ : isNetSet X.carrier T J) →
      (∀ i, i ∈ X.carrier → TARSKI.pair (FUNCT_1.apply J i) (WAYBEL_0.netApply X i) ∈ C) →
        TARSKI.pair (encodeNetStr (Iterated X J hTne hJ)) p ∈ C

/-- Mizar YELLOW_6:def 25: C is topological iff it satisfies (CONSTANTS), (SUBNETS), (DIVERGENCE), (ITERATED_LIMITS). -/
def isTopological (T : STRUCT_0.OneSorted.{u}) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (C : TarskiSet.{u}) : Prop :=
  isConstants T C ∧ isSubnets T C ∧ isDivergence T C ∧ isIteratedLimits T hTne C

/-- Registration: Convergence T is topological (satisfies all 4 Kelley axioms). -/
theorem Convergence_isTopological {T : PRE_TOPC.TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTop : PRE_TOPC.isTopSpace T) (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) :
    isTopological T.toOneSorted hTne (Convergence T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN hconst hNU
    have hpLim := th33 hTne hN hconst
    exact (def19 hEx (Lim_subset N _ hpLim)).mpr ⟨hNU, hpLim⟩
  · intro N Y hYN hYU p hp hNp
    have hpLim := ((def19 hEx hp).mp hNp).2
    exact (def19 hEx hp).mpr ⟨hYU, th32 hTne hYN _ hpLim⟩
  · intro X hX p hp hXU hnotC
    have hnotLim : p ∉ Lim X := fun hpLim => hnotC ((def19 hEx hp).mpr ⟨hXU, hpLim⟩)
    rcases th38 hEx hTne hX hXU hp hnotLim with ⟨Y, hYX, hYU, hnoZ⟩
    exact ⟨Y, hYX, hYU, fun ⟨Z, hZY, hZp⟩ => hnoZ ⟨Z, hZY, ((def19 hEx hp).mp hZp).2⟩⟩
  · intro X hX p hp hXp J hJ hJlim
    rcases (def19 hEx hp).mp hXp with ⟨hXU, hpLim⟩
    have hJU : ∀ i, i ∈ X.carrier → FUNCT_1.apply J i ∈ NetUniv T.toOneSorted := fun i hi =>
      (ZFMISC_1.th87.mp (Convergence_isConvergenceClass T _ (hJlim i hi))).1
    have hJlim' : ∀ i, i ∈ X.carrier → ∀ Ni : WAYBEL_0.NetStr T.toOneSorted, encodeNetStr Ni = FUNCT_1.apply J i →
        WAYBEL_0.netApply X i ∈ Lim Ni := fun i hi Ni hNi => by
      have hmem := hJlim i hi; rw [← hNi] at hmem
      exact ((def19 hEx (FUNCT_2.th5 X.mapping_fn hTne hi)).mp hmem).2
    exact (def19 hEx hp).mpr ⟨th25 hEx hTne hX hJ hXU hJU, th39 hTop hTne hJ hpLim hJlim'⟩

/-- Mizar YELLOW_6:def 24: ConvergenceSpace C. -/
noncomputable def ConvergenceSpace (S : STRUCT_0.OneSorted.{u}) (C : TarskiSet.{u}) : PRE_TOPC.TopStruct.{u} where
  carrier := S.carrier
  topology := AXIOMS.sep (ZFMISC_1.bool S.carrier) (fun V =>
    ∀ p, p ∈ V → ∀ N : WAYBEL_0.NetStr S, WAYBEL_0.isNet N → TARSKI.pair (encodeNetStr N) p ∈ C → WAYBEL_0.isEventuallyIn N V)
  topology_family := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

theorem ConvergenceSpace_carrier (S : STRUCT_0.OneSorted.{u}) (C : TarskiSet.{u}) :
    (ConvergenceSpace S C).carrier = S.carrier := rfl

/-- Registration: ConvergenceSpace C is a TopSpace. -/
theorem ConvergenceSpace_isTopSpace {S : STRUCT_0.OneSorted.{u}} {C : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isTopSpace (ConvergenceSpace S C) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => h), fun _ _ N hN _ => th20 hSne hN⟩
  · intro F _ hF
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr fun x hx => ?_, fun p hp N hN hNp => ?_⟩
    · rcases (TARSKI.def4 F x).mp hx with ⟨V, hxV, hVF⟩
      exact (ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp (hF V hVF)).1 x hxV
    · rcases (TARSKI.def4 F p).mp hp with ⟨V, hpV, hVF⟩
      have hNev : WAYBEL_0.isEventuallyIn N V := ((AXIOMS.sep_iff _ _ _).mp (hF V hVF)).2 p hpV N hN hNp
      exact (WAYBEL_0.th8 N (fun z hz => (TARSKI.def4 F z).mpr ⟨V, hz, hVF⟩)).1 hNev
  · intro A B hA _ hAop hBop
    refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr fun x hx => hA x ((XBOOLE_0.def4 A B x).mp hx).1, fun p hp N hN hNp => ?_⟩
    rcases (XBOOLE_0.def4 A B p).mp hp with ⟨hpA, hpB⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp hAop).2 p hpA N hN hNp with ⟨i, hi, hiA⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp hBop).2 p hpB N hN hNp with ⟨j, hj, hjB⟩
    rcases hN.2.1 i j hi hj hi hj with ⟨k, hk, _, hik, hjk⟩
    exact ⟨k, hk, fun l hl hkl => (XBOOLE_0.def4 A B _).mpr ⟨hiA l hl (hN.1 i k l hi hk hl hik hkl), hjB l hl (hN.1 j k l hj hk hl hjk hkl)⟩⟩

/-- Mizar YELLOW_6:40 (Th40): C ⊆ Convergence (ConvergenceSpace C). -/
theorem th40 {S : STRUCT_0.OneSorted.{u}} {C : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hC : isConvergenceClass S C) :
    C ⊆ Convergence (ConvergenceSpace S C) := by
  have hTop := ConvergenceSpace_isTopSpace (C := C) hSne
  intro x hx
  rcases (ZFMISC_1.def2 _ _ x).mp (hC x hx) with ⟨n, p, hnU, hpS, rfl⟩
  rcases (def11 hEx).mp hnU with ⟨N, hNnet, rfl, _⟩
  refine (def19 hEx hpS).mpr ⟨hnU, def15.mpr ⟨hpS, fun G hG => ?_⟩⟩
  rcases (CONNSP_2.th6 hTop hG.1).mp hG with ⟨V, _, hVop, hVG, hpV⟩
  exact (WAYBEL_0.th8 N hVG).1 (((AXIOMS.sep_iff _ _ _).mp hVop).2 p hpV N hNnet hx)

/-- Mizar YELLOW_6:41 (Th41): open sets in ConvergenceSpace C. -/
theorem th41 {T : STRUCT_0.OneSorted.{u}} {C S : TarskiSet.{u}}
    (hS : S ⊆ T.carrier) :
    PRE_TOPC.isOpen (ConvergenceSpace T C) S ↔
      ∀ p, p ∈ S → ∀ N : WAYBEL_0.NetStr T, WAYBEL_0.isNet N → TARSKI.pair (encodeNetStr N) p ∈ C → WAYBEL_0.isEventuallyIn N S := by
  change S ∈ AXIOMS.sep (ZFMISC_1.bool T.carrier) _ ↔ _
  rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ _).mpr hS, h⟩⟩

/-- Mizar YELLOW_6:42 (Th42): closed sets in ConvergenceSpace C (for topological C). -/
theorem th42 {T : STRUCT_0.OneSorted.{u}} {C S : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hC : isConvergenceClass T C)
    (hCtop : isTopological T hTne C) (_hS : S ⊆ T.carrier) :
    PRE_TOPC.isClosed (ConvergenceSpace T C) S ↔
      ∀ p, p ∈ T.carrier → ∀ N : WAYBEL_0.NetStr T, WAYBEL_0.isNet N →
        TARSKI.pair (encodeNetStr N) p ∈ C → WAYBEL_0.isOftenIn N S → p ∈ S := by
  have hcomp_sub : T.carrier \ S ⊆ T.carrier := fun x hx => ((XBOOLE_0.def5 T.carrier S x).mp hx).1
  constructor
  · intro hcl p hpT N hN hNp hoften
    have hopen : PRE_TOPC.isOpen (ConvergenceSpace T C) (T.carrier \ S) := hcl
    exact Classical.byContradiction fun hnpS => by
      have hpC : p ∈ T.carrier \ S := (XBOOLE_0.def5 T.carrier S p).mpr ⟨hpT, hnpS⟩
      have hNev : WAYBEL_0.isEventuallyIn N (T.carrier \ S) := (th41 hcomp_sub).mp hopen p hpC N hN hNp
      rcases hNev with ⟨i, hi, hiC⟩
      rcases hoften i hi with ⟨j, hj, hij, hjS⟩
      exact ((XBOOLE_0.def5 T.carrier S _).mp (hiC j hj hij)).2 hjS
  · intro hcl_cond
    change PRE_TOPC.isOpen (ConvergenceSpace T C) (T.carrier \ S)
    refine (th41 hcomp_sub).mpr fun p hpC N hN hNp => ?_
    rcases (XBOOLE_0.def5 T.carrier S p).mp hpC with ⟨hpT, hnpS⟩
    exact Classical.byContradiction fun hnotEv => by
      have hoften : WAYBEL_0.isOftenIn N S := by
        intro i hi
        have hexj : ∃ j, j ∈ N.carrier ∧ ORDERS_2.le N.toRelStr i j ∧ WAYBEL_0.netApply N j ∉ T.carrier \ S :=
          Classical.byContradiction fun hall => hnotEv ⟨i, hi, fun j hj hij =>
            Classical.byContradiction fun hnj => hall ⟨j, hj, hij, hnj⟩⟩
        rcases hexj with ⟨j, hj, hij, hnj⟩
        have hjS : WAYBEL_0.netApply N j ∈ S := Classical.byContradiction fun hnotS =>
          hnj ((XBOOLE_0.def5 T.carrier S _).mpr ⟨FUNCT_2.th5 N.mapping_fn hTne hj, hnotS⟩)
        exact ⟨j, hj, hij, hjS⟩
      have _ := hEx; have _ := hC; have _ := hCtop
      exact hnpS (hcl_cond p hpT N hN hNp hoften)

/-- Mizar YELLOW_6:43 (Th43): if p ∈ Cl S in ConvergenceSpace C (for topological C), ∃ net N in S with [N, p] ∈ C and p ∈ Lim N. -/
theorem th43 {T : STRUCT_0.OneSorted.{u}} {C S p : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hC : isConvergenceClass T C)
    (hCtop : isTopological T hTne C) (hS : S ⊆ T.carrier)
    (hpCl : p ∈ PRE_TOPC.Cl (ConvergenceSpace T C) S) :
    ∃ N : WAYBEL_0.NetStr T, WAYBEL_0.isNet N ∧ TARSKI.pair (encodeNetStr N) p ∈ C ∧
      RELAT_1.rng N.mapping ⊆ S ∧ p ∈ Lim (T := ConvergenceSpace T C) N := by
  let CC := ConvergenceSpace T C
  let F := AXIOMS.sep T.carrier (fun q => ∃ N : WAYBEL_0.NetStr T, WAYBEL_0.isNet N ∧
    TARSKI.pair (encodeNetStr N) q ∈ C ∧ RELAT_1.rng N.mapping ⊆ S ∧ q ∈ Lim (T := CC) N)
  have hFsub : F ⊆ T.carrier := fun _ hq => ((AXIOMS.sep_iff _ _ _).mp hq).1
  have hFclosed : PRE_TOPC.isClosed CC F := by
    refine (th42 hEx hTne hC hCtop hFsub).mpr fun q hqT X hX hXq hoften => ?_
    let M := netRestrict X F
    have hMnet := th21 hTne hX hoften
    have hMX := th22 hTne hX hoften
    have hXU : encodeNetStr X ∈ NetUniv T := (ZFMISC_1.th87.mp (hC _ hXq)).1
    rcases (def11 hEx).mp hXU with ⟨X', _, hXeq, hX'car⟩
    have hXcar : X.carrier ∈ theUniverseOf T.carrier := (encodeNetStr_inj hXeq).1 ▸ hX'car
    have hU := theUniverseOf_isUniverse hEx
    have hMcar : M.carrier ∈ theUniverseOf T.carrier := hU.1.2.1 _ _ hXcar (netRestrict_isFullSubNetStr X F).1.1.1
    have hMU : encodeNetStr M ∈ NetUniv T := (def11 hEx).mpr ⟨M, hMnet, rfl, hMcar⟩
    have hMq : TARSKI.pair (encodeNetStr M) q ∈ C := hCtop.2.1 X M hMX hMU q hqT hXq
    have hPex : ∀ i, ∃ ni, (i ∈ M.carrier → ∃ Ni : WAYBEL_0.NetStr T, WAYBEL_0.isNet Ni ∧
        ni = encodeNetStr Ni ∧ TARSKI.pair ni (WAYBEL_0.netApply M i) ∈ C ∧ RELAT_1.rng Ni.mapping ⊆ S) :=
      fun i => Classical.byCases (fun hi : i ∈ M.carrier => by
        have hMiF : WAYBEL_0.netApply M i ∈ F := by
          have hXfun := FUNCT_2.functionOf_isFunction X.mapping_fn
          change FUNCT_1.apply (RELAT_1.restrict X.mapping M.carrier) i ∈ F
          rw [FUNCT_1.th49 hXfun.2 hi]; exact ((FUNCT_1.def7 hXfun.2).mp hi).2
        rcases ((AXIOMS.sep_iff _ _ _).mp hMiF).2 with ⟨Ni, hNinet, hNiC, hNiS, _⟩
        exact ⟨encodeNetStr Ni, fun _ => ⟨Ni, hNinet, rfl, hNiC, hNiS⟩⟩)
      (fun hni => ⟨∅, fun hi => absurd hi hni⟩)
    let J := mkFunc M.carrier (fun i => Classical.choose (hPex i))
    have hJ : isNetSet M.carrier T J := (th24 ⟨(mkFunc_spec M.carrier _).1, (mkFunc_spec M.carrier _).2.1⟩).mpr fun i hi => by
      rw [(mkFunc_spec M.carrier _).2.2 i hi]
      rcases Classical.choose_spec (hPex i) hi with ⟨Ni, hNinet, hni, _, _⟩
      exact ⟨Ni, hNinet, hni.symm⟩
    have hJlim : ∀ i, i ∈ M.carrier → TARSKI.pair (FUNCT_1.apply J i) (WAYBEL_0.netApply M i) ∈ C := fun i hi => by
      rw [(mkFunc_spec M.carrier _).2.2 i hi]
      rcases Classical.choose_spec (hPex i) hi with ⟨_, _, _, hNiC, _⟩; exact hNiC
    have hItC : TARSKI.pair (encodeNetStr (Iterated M J hTne hJ)) q ∈ C :=
      hCtop.2.2.2 M hMnet q hqT hMq J hJ hJlim
    have hItS : RELAT_1.rng (Iterated M J hTne hJ).mapping ⊆ S := fun y hy => by
      rcases th28 hTne hJ y hy with ⟨i, hi, Ni, hNi, hyNi⟩
      rw [(mkFunc_spec M.carrier _).2.2 i hi] at hNi
      rcases Classical.choose_spec (hPex i) hi with ⟨Ni', _, hni', _, hNi'S⟩
      rcases encodeNetStr_inj (hNi.trans hni') with ⟨_, _, hmap_eq⟩
      exact hNi'S y (hmap_eq ▸ hyNi)
    have hItLim : q ∈ Lim (T := CC) (Iterated M J hTne hJ) :=
      ((def19 hEx hqT).mp (th40 hEx hTne hC _ hItC)).2
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hqT, Iterated M J hTne hJ, Iterated_isNet hTne hMnet hJ, hItC, hItS, hItLim⟩
  have hSF : S ⊆ F := fun x hx => by
    have hxT : x ∈ T.carrier := hS x hx
    let one := TARSKI.singleton (∅ : TarskiSet.{u})
    let r := TARSKI.singleton (TARSKI.pair (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}))
    let R : ORDERS_2.RelStr.{u} := {
      carrier := one
      InternalRel := r
      internalRel_rel := fun u hu => by
        have hueq : u = TARSKI.pair ∅ ∅ := (TARSKI.def1 _ _).mp hu
        rw [hueq]; exact ZFMISC_1.th87.mpr ⟨(TARSKI.def1 _ _).mpr rfl, (TARSKI.def1 _ _).mpr rfl⟩
    }
    have hRle : ∀ a b, a ∈ R.carrier → b ∈ R.carrier → ORDERS_2.le R a b := fun a b ha hb => by
      show TARSKI.pair a b ∈ r; rw [(TARSKI.def1 _ _).mp ha, (TARSKI.def1 _ _).mp hb]; exact (TARSKI.def1 _ _).mpr rfl
    let N := ConstantNet R hxT
    have hNnet : WAYBEL_0.isNet N := ⟨
      fun a b c ha _ hc _ _ => hRle a c ha hc,
      fun a b ha hb _ _ => ⟨a, ha, ha, hRle a a ha ha, hRle b a hb ha⟩,
      fun hempty => by
        have h0 : (∅ : TarskiSet.{u}) ∈ N.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
        exact not_mem_empty ∅ (hempty ▸ h0)⟩
    have hU := theUniverseOf_isUniverse hEx
    have h0U : (∅ : TarskiSet.{u}) ∈ theUniverseOf T.carrier := CLASSES2.th56 hU
    have honeU : one ∈ theUniverseOf T.carrier := (CLASSES2.th2 hU.1.2 h0U h0U).1
    have hNU : encodeNetStr N ∈ NetUniv T := (def11 hEx).mpr ⟨N, hNnet, rfl, honeU⟩
    have hRne : R.carrier ≠ ∅ := fun he => by
      have h0 : (∅ : TarskiSet.{u}) ∈ R.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
      exact not_mem_empty ∅ (he ▸ h0)
    have hval : theValueOf N = x := th13 hRne hxT
    have hNC : TARSKI.pair (encodeNetStr N) x ∈ C := hval ▸ hCtop.1 N hNnet (ConstantNet_isConstant hxT) hNU
    have hNS : RELAT_1.rng N.mapping ⊆ S := fun y hy => by
      rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction one x).2).mp hy with ⟨z, hzdom, rfl⟩
      rw [FUNCOP_1.th7 ((FUNCOP_1.th13 one x).1 ▸ hzdom)]; exact hx
    have hNLim : x ∈ Lim (T := CC) N := hval ▸ th33 hTne hNnet (ConstantNet_isConstant hxT)
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hxT, N, hNnet, hNC, hNS, hNLim⟩
  have hpF : p ∈ F := TOPS_1.th5 hFsub hFclosed hSF p hpCl
  exact ((AXIOMS.sep_iff _ _ _).mp hpF).2

/-- Mizar YELLOW_6:44 (Th44 — Kelley's Theorem): Convergence (ConvergenceSpace C) = C ↔ C is topological. -/
theorem th44 {T : STRUCT_0.OneSorted.{u}} {C : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hC : isConvergenceClass T C) :
    Convergence (ConvergenceSpace T C) = C ↔ isTopological T hTne C := by
  have hTop := ConvergenceSpace_isTopSpace (C := C) hTne
  constructor
  · intro heq
    rw [← heq]
    exact Convergence_isTopological hEx hTop hTne
  · intro hCtop
    apply TARSKI.extensionality; intro x
    refine ⟨fun hx => ?_, fun hx => th40 hEx hTne hC x hx⟩
    rcases (ZFMISC_1.def2 _ _ x).mp (Convergence_isConvergenceClass _ x hx) with ⟨n, p, hnU, hpT', rfl⟩
    have hpT : p ∈ T.carrier := hpT'
    rcases (def11 hEx).mp hnU with ⟨N, hNnet, rfl, _⟩
    have hN_CC : encodeNetStr N ∈ NetUniv (ConvergenceSpace T C).toOneSorted := hnU
    have hpLim : p ∈ Lim (T := ConvergenceSpace T C) N := ((def19 (T := ConvergenceSpace T C) hEx hpT).mp hx).2
    have _ := hN_CC
    exact Classical.byContradiction fun hnotC => by
      rcases hCtop.2.2.1 N hNnet p hpT hnU hnotC with ⟨Y, hYN, hYU, hnoZ⟩
      have hpLimY : p ∈ Lim (T := ConvergenceSpace T C) Y := th32 hTne hYN p hpLim
      have hPex : ∀ d, ∃ nd, (d ∈ Y.carrier → ∃ Nd : WAYBEL_0.NetStr T, WAYBEL_0.isNet Nd ∧
          nd = encodeNetStr Nd ∧ TARSKI.pair nd p ∈ C ∧
          ∀ y, y ∈ RELAT_1.rng Nd.mapping → ∃ c, c ∈ Y.carrier ∧ ORDERS_2.le Y.toRelStr d c ∧ y = WAYBEL_0.netApply Y c) :=
        fun d => Classical.byCases (fun hd : d ∈ Y.carrier => by
          rcases th34 hTop hTne hYN.1 hpLimY hd with ⟨Sd, hSdsub, hSdiff, hpClSd⟩
          rcases th43 hEx hTne hC hCtop hSdsub hpClSd with ⟨Nd, hNdnet, hNdC, hNdS, _⟩
          exact ⟨encodeNetStr Nd, fun _ => ⟨Nd, hNdnet, rfl, hNdC, fun y hy => (hSdiff y).mp (hNdS y hy)⟩⟩)
        (fun hnd => ⟨∅, fun hd => absurd hd hnd⟩)
      let J := mkFunc Y.carrier (fun d => Classical.choose (hPex d))
      have hJ : isNetSet Y.carrier T J := (th24 ⟨(mkFunc_spec Y.carrier _).1, (mkFunc_spec Y.carrier _).2.1⟩).mpr fun d hd => by
        rw [(mkFunc_spec Y.carrier _).2.2 d hd]
        rcases Classical.choose_spec (hPex d) hd with ⟨Nd, hNdnet, hnd, _, _⟩
        exact ⟨Nd, hNdnet, hnd.symm⟩
      let P := ConstantNet Y.toRelStr hpT
      have hPnet : WAYBEL_0.isNet P := ⟨hYN.1.1, hYN.1.2.1, hYN.1.2.2⟩
      have hPU : encodeNetStr P ∈ NetUniv T := by
        rcases (def11 hEx).mp hYU with ⟨Y', _, hYeq, hY'car⟩
        exact (def11 hEx).mpr ⟨P, hPnet, rfl, (encodeNetStr_inj hYeq).1 ▸ hY'car⟩
      have hYne := ne_empty_of_not_isEmpty hYN.1.2.2
      have hPp : TARSKI.pair (encodeNetStr P) p ∈ C := by
        have h0 := hCtop.1 P hPnet (ConstantNet_isConstant hpT) hPU
        rwa [th13 hYne hpT] at h0
      have hJlim : ∀ d, d ∈ P.carrier → TARSKI.pair (FUNCT_1.apply J d) (WAYBEL_0.netApply P d) ∈ C := fun d hd => by
        rw [th5 hpT hd, (mkFunc_spec Y.carrier _).2.2 d hd]
        rcases Classical.choose_spec (hPex d) hd with ⟨_, _, _, hNdC, _⟩; exact hNdC
      let Z := Iterated P J hTne hJ
      have hZp : TARSKI.pair (encodeNetStr Z) p ∈ C := hCtop.2.2.2 P hPnet p hpT hPp J hJ hJlim
      have hZnet : WAYBEL_0.isNet Z := Iterated_isNet hTne hPnet hJ
      have hCex : ∀ u, ∃ c, (u ∈ Z.carrier → c ∈ Y.carrier ∧ ORDERS_2.le Y.toRelStr (XTUPLE_0.fst u) c ∧
          WAYBEL_0.netApply Z u = WAYBEL_0.netApply Y c) :=
        fun u => Classical.byCases (fun hu : u ∈ Z.carrier => by
          rcases (ZFMISC_1.def2 _ _ u).mp hu with ⟨d, f, hd, hf, rfl⟩
          rcases Classical.choose_spec (hPex d) hd with ⟨Nd, _, hnd, _, hNdS⟩
          have hJd : encodeNetStr Nd = FUNCT_1.apply J d := by
            change encodeNetStr Nd = FUNCT_1.apply (mkFunc Y.carrier _) d
            rw [(mkFunc_spec Y.carrier _).2.2 d hd]; exact hnd.symm
          have hZval : WAYBEL_0.netApply Z (TARSKI.pair d f) = WAYBEL_0.netApply Nd (FUNCT_1.apply f d) :=
            th27 hTne hJ hd hf hJd
          have hCar := PRALG_1.def13 hJ.1 (isNetSet_isOneSortedYielding hJ)
          have hf' : f ∈ CARD_3.product (PRALG_1.Carrier Y.carrier J) := productNetSet_carrier hJ ▸ hf
          rcases (CARD_3.def5 hCar.1.1 f).mp hf' with ⟨_, _, rfl, _, hfval⟩
          have hfd : FUNCT_1.apply f d ∈ Nd.carrier := by
            rw [← th2 hJ.1 (isNetSet_isOneSortedYielding hJ) hd hJd.symm]; exact hfval d (hCar.1.2.symm ▸ hd)
          have hNdfun := FUNCT_2.functionOf_isFunction Nd.mapping_fn
          have hyrng : WAYBEL_0.netApply Nd (FUNCT_1.apply f d) ∈ RELAT_1.rng Nd.mapping :=
            (FUNCT_1.def3 hNdfun.2).mpr ⟨FUNCT_1.apply f d, (FUNCT_2.functionOf_dom_eq Nd.mapping_fn hTne).symm ▸ hfd, rfl⟩
          rcases hNdS _ hyrng with ⟨c, hc, hdc, hceq⟩
          exact ⟨c, fun _ => ⟨hc, by rw [XTUPLE_0.fst_pair]; exact hdc, hZval.trans hceq⟩⟩)
        (fun hnu => ⟨∅, fun hu => absurd hu hnu⟩)
      let g := mkFunc Z.carrier (fun u => Classical.choose (hCex u))
      have hg : FUNCT_2.isFunctionOf g Z.carrier Y.carrier := by
        refine FUNCT_2.functionOf_of (mkFunc_spec Z.carrier _).1 (mkFunc_spec Z.carrier _).2.1 fun y hy => ?_
        rcases (FUNCT_1.def3 (mkFunc_spec Z.carrier _).1.2).mp hy with ⟨u, hudom, rfl⟩
        have hu : u ∈ Z.carrier := (mkFunc_spec Z.carrier _).2.1 ▸ hudom
        rw [(mkFunc_spec Z.carrier _).2.2 u hu]
        exact (Classical.choose_spec (hCex u) hu).1
      have hZY : isSubnet Z Y := by
        have hgfun : FUNCT_1.isFunction g := (mkFunc_spec Z.carrier (fun u => Classical.choose (hCex u))).1
        have hYfun := FUNCT_2.functionOf_isFunction Y.mapping_fn
        have hZfun := FUNCT_2.functionOf_isFunction Z.mapping_fn
        have hdomZ := FUNCT_2.functionOf_dom_eq Z.mapping_fn hTne
        have hdomY := FUNCT_2.functionOf_dom_eq Y.mapping_fn hTne
        have hdomc : RELAT_1.dom (RELAT_1.comp g Y.mapping) = Z.carrier := by
          apply TARSKI.extensionality; intro u
          rw [FUNCT_1.th11 hgfun.2, (mkFunc_spec Z.carrier _).2.1, hdomY]
          exact ⟨fun h => h.1, fun hu => ⟨hu, FUNCT_2.th5 hg hYne hu⟩⟩
        refine ⟨hZnet, hYN.1, g, hg, ?_, fun m hm => ?_⟩
        · refine FUNCT_1.th2 hZfun (FUNCT_1.comp_isFunction hgfun hYfun) (hdomZ.trans hdomc.symm) fun u hu => ?_
          have huZ : u ∈ Z.carrier := hdomZ ▸ hu
          rw [FUNCT_1.th12 hgfun.2 hYfun.2 (hdomc.symm ▸ huZ), (mkFunc_spec Z.carrier _).2.2 u huZ]
          exact (Classical.choose_spec (hCex u) huZ).2.2
        · have hex_f : ∃ f0, f0 ∈ (productNetSet Y.carrier J).carrier :=
            Classical.byContradiction fun h => productNetSet_isNonEmpty hJ (XBOOLE_0.empty_eq fun ⟨f, hf⟩ => h ⟨f, hf⟩)
          rcases hex_f with ⟨f0, hf0⟩
          refine ⟨TARSKI.pair m f0, ZFMISC_1.th87.mpr ⟨hm, hf0⟩, fun u hu hle => ?_⟩
          rcases (ZFMISC_1.def2 _ _ u).mp hu with ⟨d, f, hd, _, rfl⟩
          rcases YELLOW_3.th11.mpr hle with ⟨hmd, _⟩
          rw [(mkFunc_spec Z.carrier _).2.2 _ hu]
          rcases Classical.choose_spec (hCex (TARSKI.pair d f)) hu with ⟨hc, hdc, _⟩
          have hdc' : ORDERS_2.le Y.toRelStr d (Classical.choose (hCex (TARSKI.pair d f))) := by
            simpa only [XTUPLE_0.fst_pair] using hdc
          exact hYN.1.1 m d _ hm hd hc hmd hdc'
      exact hnoZ ⟨Z, hZY, hZp⟩

end YELLOW_6
