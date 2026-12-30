module
public import MizarCCL.YELLOW19

@[expose] public section

/-!
# WAYBEL33 — Compactness of Lim-inf Topology

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL33
("Compactness of Lim-inf Topology").
-/

namespace WAYBEL33

universe u

open ORDERS_2 (RelStr)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

/-- WAYBEL33:def 1 — the limit inferior of a filter. -/
noncomputable def limInfFilter (L : RelStr.{u}) (F : TarskiSet.{u}) : TarskiSet.{u} :=
  YELLOW_0.sup (AXIOMS.sep L.carrier (fun y => ∃ B, B ⊆ L.carrier ∧ B ∈ F ∧ y = YELLOW_0.inf B L)) L

theorem th1 {L1 L2 : RelStr.{u}} {X1 X2 F1 F2 : TarskiSet.{u}}
    (_hL1 : WAYBEL_0.isLATTICE L1) (_hL2 : WAYBEL_0.isLATTICE L2)
    (_hC1 : LATTICE3.isCompletePoset L1) (_hC2 : LATTICE3.isCompletePoset L2)
    (hL : L1 = L2)
    (_hX1 : X1 ⊆ L1.carrier) (_hX2 : X2 ⊆ L2.carrier)
    (_hX1n : X1 ≠ (∅ : TarskiSet.{u})) (_hX2n : X2 ≠ (∅ : TarskiSet.{u}))
    (_hF1 : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X1) F1)
    (_hF2 : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X2) F2) (hF : F1 = F2) :
    limInfFilter L1 F1 = limInfFilter L2 F2 := by
  subst L2
  subst F2
  rfl

/-- WAYBEL33:def 2 — a topological ordered structure carrying the limit inferior topology. -/
def isLimInf (L : WAYBEL_9.TopRelStr.{u}) : Prop :=
  L.topology = WAYBEL28.xi L.toRelStr

/-- Cluster registration: a limit inferior structure is a topological space. -/
theorem reg_isLimInf_TopSpace {L : WAYBEL_9.TopRelStr.{u}}
    (hn : L.carrier ≠ (∅ : TarskiSet.{u})) (h : isLimInf L) :
    PRE_TOPC.isTopSpace L.toTopStruct := by
  have ht := YELLOW_6.ConvergenceSpace_isTopSpace
    (S := L.toRelStr.toOneSorted) (C := WAYBEL28.limInfConvergence L.toRelStr) hn
  unfold PRE_TOPC.isTopSpace at ht ⊢
  change L.carrier ∈ L.topology ∧ _
  rw [show L.topology = WAYBEL28.xi L.toRelStr from h]
  exact ht

/-- Cluster registration: every trivial topological lattice carries the limit inferior topology. -/
theorem reg_trivial_isLimInf {L : WAYBEL_9.TopRelStr.{u}}
    (hL : WAYBEL_9.isTopLattice L) (htr : STRUCT_0.isTrivial L.toOneSorted) :
    isLimInf L := by
  have hn : L.carrier ≠ (∅ : TarskiSet.{u}) := hL.1.1.1
  obtain ⟨e, he⟩ := XBOOLE_0.th7 hn
  have h1 : L.carrier = TARSKI.singleton e := by
    apply TARSKI.th1
    intro x
    rw [TARSKI.def1]
    exact ⟨fun hx => htr x e hx he, fun hx => hx ▸ he⟩
  have ht := YELLOW_6.ConvergenceSpace_isTopSpace
    (S := L.toRelStr.toOneSorted) (C := WAYBEL28.limInfConvergence L.toRelStr) hn
  exact (YELLOW_9.th9 hL.2 h1).1.trans (YELLOW_9.th9 ht h1).1.symm

/-- WAYBEL33:def 3 — the limit inferior topological augmentation of an ordered structure. -/
noncomputable def Xi (L : RelStr.{u}) : WAYBEL_9.TopRelStr.{u} where
  carrier := L.carrier
  topology := WAYBEL28.xi L
  topology_family := (WAYBEL28.def4 L).2
  InternalRel := L.InternalRel
  internalRel_rel := L.internalRel_rel

/-- Cluster registration: there exists a continuous complete limit inferior topological lattice. -/
theorem reg_exists_limInf_continuous_complete :
    ∃ T : WAYBEL_9.TopRelStr.{u}, WAYBEL_9.isTopLattice T ∧ isLimInf T ∧
      WAYBEL_3.isContinuous T.toRelStr ∧ LATTICE3.isCompletePoset T.toRelStr := by
  obtain ⟨L, hne, h1, hL⟩ := WAYBEL_2.reg_strict_1element_LATTICE.{u}
  obtain ⟨e, heL⟩ := XBOOLE_0.th7 hne
  have hup : WAYBEL_0.isUpComplete L := fun _ _ _ _ =>
    ⟨e, heL, fun c hc _ => (h1 c e hc heL) ▸ hL.2.2.1 e heL,
      fun b hb _ => (h1 e b heL hb) ▸ hL.2.2.1 b hb⟩
  have hlb : YELLOW_0.isLowerBounded L :=
    ⟨e, heL, fun c hc _ => (h1 e c heL hc) ▸ hL.2.2.1 c hc⟩
  have hc : LATTICE3.isCompletePoset L := by
    apply YELLOW_2.th28 hne
    intro A _
    exact ⟨e, heL, fun c hc _ => (h1 c e hc heL) ▸ hL.2.2.1 e heL,
      fun b hb _ => (h1 e b heL hb) ▸ hL.2.2.1 b hb, fun u hu _ _ => h1 u e hu heL⟩
  have hcont := WAYBEL_3.reg_continuous_of_approx ⟨hL.2.1, hL.2.2⟩ hlb hup
      (WAYBEL_3.reg_1element_approx h1 hne hL.2.2.1)
  exact ⟨Xi L, ⟨hL, YELLOW_6.ConvergenceSpace_isTopSpace hne⟩, rfl, hcont, hc⟩

private def transfer {L1 L2 : STRUCT_0.OneSorted.{u}} (h : L1.carrier = L2.carrier)
    (N : WAYBEL_0.NetStr L1) : WAYBEL_0.NetStr L2 where
  toRelStr := N.toRelStr
  mapping := N.mapping
  mapping_fn := h ▸ N.mapping_fn

private theorem transfer_net {L1 L2 : STRUCT_0.OneSorted.{u}} (h : L1.carrier = L2.carrier)
    {N : WAYBEL_0.NetStr L1} (hN : WAYBEL_0.isNet N) : WAYBEL_0.isNet (transfer h N) := hN

private theorem transfer_univ {L1 L2 : STRUCT_0.OneSorted.{u}} (h : L1.carrier = L2.carrier)
    {N : WAYBEL_0.NetStr L1}
    (hN : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv L1) :
    YELLOW_6.encodeNetStr (transfer h N) ∈ YELLOW_6.NetUniv L2 := by
  obtain ⟨hm, M, hM, he, hcar⟩ := (AXIOMS.sep_iff _ _ _).mp hN
  obtain ⟨hc, hr, hf⟩ := YELLOW_6.encodeNetStr_inj he
  have hMN : WAYBEL_0.isNet N := by
    unfold WAYBEL_0.isNet WAYBEL_0.isPrenet WAYBEL_0.isDirectedRelStr WAYBEL_0.isDirected
      ORDERS_2.isTransitive RELAT_2.isTransitiveIn ORDERS_2.le STRUCT_0.isEmpty at hM ⊢
    change M.carrier = N.carrier at hc
    change M.InternalRel = N.InternalRel at hr
    change M.carrier = N.carrier at hc
    rw [hc, hr] at hM
    exact hM
  apply (AXIOMS.sep_iff _ _ _).mpr
  refine ⟨?_, transfer h N, hMN, rfl, ?_⟩
  · change YELLOW_6.encodeNetStr N ∈ _ 
    rw [← h]
    exact hm
  · change N.carrier ∈ YELLOW_6.theUniverseOf L2.carrier
    rw [← h, ← hc]
    exact hcar

theorem th2 {L1 L2 : STRUCT_0.OneSorted.{u}}
    (_h1 : L1.carrier ≠ (∅ : TarskiSet.{u})) (_h2 : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (h : L1.carrier = L2.carrier) (N1 : WAYBEL_0.NetStr L1) :
    ∃ N2 : WAYBEL_0.NetStr L2, N1.toRelStr = N2.toRelStr ∧ N1.mapping = N2.mapping :=
  ⟨transfer h N1, rfl, rfl⟩

theorem th3 {L1 L2 : STRUCT_0.OneSorted.{u}}
    (_h1 : L1.carrier ≠ (∅ : TarskiSet.{u})) (_h2 : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (h : L1.carrier = L2.carrier) {N1 : WAYBEL_0.NetStr L1}
    (hN : YELLOW_6.encodeNetStr N1 ∈ YELLOW_6.NetUniv L1) :
    ∃ N2 : WAYBEL_0.NetStr L2, WAYBEL_0.isNet N2 ∧
      YELLOW_6.encodeNetStr N2 ∈ YELLOW_6.NetUniv L2 ∧
      N1.toRelStr = N2.toRelStr ∧ N1.mapping = N2.mapping := by
  have hu := transfer_univ h hN
  obtain ⟨M, hM, he, _⟩ := ((AXIOMS.sep_iff _ _ _).mp hu).2
  obtain ⟨hc, hr, _⟩ := YELLOW_6.encodeNetStr_inj he
  refine ⟨transfer h N1, ?_, hu, rfl, rfl⟩
  unfold WAYBEL_0.isNet WAYBEL_0.isPrenet WAYBEL_0.isDirectedRelStr WAYBEL_0.isDirected
    ORDERS_2.isTransitive RELAT_2.isTransitiveIn ORDERS_2.le STRUCT_0.isEmpty at hM ⊢
  change M.carrier = (transfer h N1).carrier at hc
  change M.InternalRel = (transfer h N1).InternalRel at hr
  rw [hc, hr] at hM
  exact hM

theorem lm1 {L1 L2 : RelStr.{u}} {N1 : WAYBEL_0.NetStr L1.toOneSorted}
    {N2 : WAYBEL_0.NetStr L2.toOneSorted} {j1 j2 : TarskiSet.{u}}
    (_h1 : L1.carrier ≠ (∅ : TarskiSet.{u})) (_h2 : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (_hN1 : WAYBEL_0.isNet N1) (_hN2 : WAYBEL_0.isNet N2)
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping)
    (_hj1 : j1 ∈ N1.carrier) (_hj2 : j2 ∈ N2.carrier) (hj : j1 = j2) :
    AXIOMS.sep L1.carrier (fun y => ∃ i, i ∈ N1.carrier ∧
      ORDERS_2.le N1.toRelStr j1 i ∧ FUNCT_1.apply N1.mapping i = y) ⊆
    AXIOMS.sep L1.carrier (fun y => ∃ i, i ∈ N2.carrier ∧
      ORDERS_2.le N2.toRelStr j2 i ∧ FUNCT_1.apply N2.mapping i = y) := by
  intro y hy
  obtain ⟨hyL, i, hi, hji, he⟩ := (AXIOMS.sep_iff _ _ _).mp hy
  have hc : N1.carrier = N2.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hR
  exact (AXIOMS.sep_iff _ _ _).mpr
    ⟨hyL, i, hc ▸ hi, by rw [← hR, ← hj]; exact hji, hM ▸ he⟩

private theorem tailSet_congr {L1 L2 : RelStr.{u}} {N1 : WAYBEL_0.NetStr L1.toOneSorted}
    {N2 : WAYBEL_0.NetStr L2.toOneSorted} (hL : L1.carrier = L2.carrier)
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping) (j : TarskiSet.{u}) :
    WAYBEL11.tailSet (R := L1) N1 j = WAYBEL11.tailSet (R := L2) N2 j := by
  have hc : N1.carrier = N2.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hR
  unfold WAYBEL11.tailSet
  rw [hL, hc, hR, hM]

private theorem tailInfs_congr {L1 L2 : RelStr.{u}} {N1 : WAYBEL_0.NetStr L1.toOneSorted}
    {N2 : WAYBEL_0.NetStr L2.toOneSorted} (hL : L1 = L2)
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping) :
    WAYBEL11.tailInfs (R := L1) N1 = WAYBEL11.tailInfs (R := L2) N2 := by
  subst L2
  apply TARSKI.th1
  intro y
  unfold WAYBEL11.tailInfs
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  have hc : N1.carrier = N2.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hR
  have ht := tailSet_congr (L1 := L1) (L2 := L1) rfl hR hM
  simp only [ht, hc]

theorem lm2 {L1 L2 : RelStr.{u}} {N1 : WAYBEL_0.NetStr L1.toOneSorted}
    {N2 : WAYBEL_0.NetStr L2.toOneSorted}
    (_h1 : WAYBEL_0.isSemilattice L1) (_h2 : WAYBEL_0.isSemilattice L2)
    (_hm1 : WAYBEL_0.isMeetComplete L1) (_hm2 : WAYBEL_0.isMeetComplete L2)
    (hL : L1 = L2) (_hN1 : WAYBEL_0.isNet N1) (_hN2 : WAYBEL_0.isNet N2)
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping) :
    WAYBEL11.tailInfs (R := L1) N1 ⊆ WAYBEL11.tailInfs (R := L2) N2 := by
  rw [tailInfs_congr hL hR hM]

theorem th4 {L1 L2 : RelStr.{u}} {N1 : WAYBEL_0.NetStr L1.toOneSorted}
    {N2 : WAYBEL_0.NetStr L2.toOneSorted}
    (_h1 : WAYBEL_0.isSemilattice L1) (_h2 : WAYBEL_0.isSemilattice L2)
    (_hm1 : WAYBEL_0.isMeetComplete L1) (_hm2 : WAYBEL_0.isMeetComplete L2)
    (_hu1 : WAYBEL_0.isUpComplete L1) (_hu2 : WAYBEL_0.isUpComplete L2)
    (hL : L1 = L2) (_hN1 : WAYBEL_0.isNet N1) (_hN2 : WAYBEL_0.isNet N2)
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping) :
    WAYBEL11.limInf (R := L1) N1 = WAYBEL11.limInf (R := L2) N2 := by
  unfold WAYBEL11.limInf
  rw [tailInfs_congr hL hR hM, hL]

private theorem transfer_subnet {L1 L2 : STRUCT_0.OneSorted.{u}} (h : L1.carrier = L2.carrier)
    {N1 S1 : WAYBEL_0.NetStr L1} {N2 : WAYBEL_0.NetStr L2}
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping)
    (hN2 : WAYBEL_0.isNet N2) (hS : YELLOW_6.isSubnet S1 N1) :
    YELLOW_6.isSubnet (transfer h S1) N2 := by
  obtain ⟨hS1, _, f, hf, hmap, hcof⟩ := hS
  refine ⟨hS1, hN2, f, ?_, ?_, ?_⟩
  · have hc : N1.carrier = N2.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hR
    change FUNCT_2.isFunctionOf f S1.carrier N2.carrier
    rw [← hc]
    exact hf
  · change S1.mapping = RELAT_1.comp f N2.mapping
    rw [← hM]
    exact hmap
  · intro m hm
    have hc : N1.carrier = N2.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hR
    obtain ⟨n, hn, hh⟩ := hcof m (hc.symm ▸ hm)
    refine ⟨n, hn, ?_⟩
    intro p hp hnp
    rw [← hR]
    exact hh p hp hnp

theorem th5 {L1 L2 : STRUCT_0.OneSorted.{u}}
    (_h1 : L1.carrier ≠ (∅ : TarskiSet.{u})) (_h2 : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (h : L1.carrier = L2.carrier) {N1 S1 : WAYBEL_0.NetStr L1} {N2 : WAYBEL_0.NetStr L2}
    (_hN1 : WAYBEL_0.isNet N1) (hN2 : WAYBEL_0.isNet N2)
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping)
    (hS : YELLOW_6.isSubnet S1 N1) :
    ∃ S2 : WAYBEL_0.NetStr L2, YELLOW_6.isSubnet S2 N2 ∧
      S1.toRelStr = S2.toRelStr ∧ S1.mapping = S2.mapping :=
  ⟨transfer h S1, transfer_subnet h hR hM hN2 hS, rfl, rfl⟩

theorem th6 {L1 L2 : RelStr.{u}} {N1 : WAYBEL_0.NetStr L1.toOneSorted} {a : TarskiSet.{u}}
    (_h1 : WAYBEL_0.isSemilattice L1) (_h2 : WAYBEL_0.isSemilattice L2)
    (_hm1 : WAYBEL_0.isMeetComplete L1) (_hm2 : WAYBEL_0.isMeetComplete L2)
    (_hu1 : WAYBEL_0.isUpComplete L1) (_hu2 : WAYBEL_0.isUpComplete L2)
    (hL : L1 = L2)
    (ha : TARSKI.pair (YELLOW_6.encodeNetStr N1) a ∈ WAYBEL28.limInfConvergence L1) :
    ∃ N2 : WAYBEL_0.NetStr L2.toOneSorted, WAYBEL_0.isNet N2 ∧
      TARSKI.pair (YELLOW_6.encodeNetStr N2) a ∈ WAYBEL28.limInfConvergence L2 ∧
      N1.toRelStr = N2.toRelStr ∧ N1.mapping = N2.mapping := by
  subst L2
  obtain ⟨M, hM, he, _⟩ := ((AXIOMS.sep_iff _ _ _).mp (WAYBEL28.th20 ha)).2
  obtain ⟨hc, hr, _⟩ := YELLOW_6.encodeNetStr_inj he
  refine ⟨N1, ?_, ha, rfl, rfl⟩
  unfold WAYBEL_0.isNet WAYBEL_0.isPrenet WAYBEL_0.isDirectedRelStr WAYBEL_0.isDirected
    ORDERS_2.isTransitive RELAT_2.isTransitiveIn ORDERS_2.le STRUCT_0.isEmpty at hM ⊢
  change M.carrier = N1.carrier at hc
  change M.InternalRel = N1.InternalRel at hr
  rw [hc, hr] at hM
  exact hM

theorem th7 {L1 L2 : STRUCT_0.OneSorted.{u}} {N1 : WAYBEL_0.NetStr L1}
    {N2 : WAYBEL_0.NetStr L2} {X : TarskiSet.{u}}
    (_h1 : L1.carrier ≠ (∅ : TarskiSet.{u})) (_h2 : L2.carrier ≠ (∅ : TarskiSet.{u}))
    (_hN1 : N1.carrier ≠ (∅ : TarskiSet.{u})) (_hN2 : N2.carrier ≠ (∅ : TarskiSet.{u}))
    (hR : N1.toRelStr = N2.toRelStr) (hM : N1.mapping = N2.mapping)
    (h : WAYBEL_0.isEventuallyIn N1 X) : WAYBEL_0.isEventuallyIn N2 X := by
  obtain ⟨i, hi, hev⟩ := h
  have hc : N1.carrier = N2.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hR
  refine ⟨i, hc ▸ hi, ?_⟩
  intro j hj hij
  have := hev j (hc.symm ▸ hj) (hR.symm ▸ hij)
  change FUNCT_1.apply N2.mapping j ∈ X
  rw [← hM]
  exact this

theorem lm3 {L1 L2 : RelStr.{u}}
    (_h1 : WAYBEL_0.isSemilattice L1) (_h2 : WAYBEL_0.isSemilattice L2)
    (_hm1 : WAYBEL_0.isMeetComplete L1) (_hm2 : WAYBEL_0.isMeetComplete L2)
    (_hu1 : WAYBEL_0.isUpComplete L1) (_hu2 : WAYBEL_0.isUpComplete L2)
    (hL : L1 = L2) :
    (YELLOW_6.ConvergenceSpace L1.toOneSorted (WAYBEL28.limInfConvergence L1)).topology ⊆
      (YELLOW_6.ConvergenceSpace L2.toOneSorted (WAYBEL28.limInfConvergence L2)).topology := by
  subst L2
  exact fun _ h => h

theorem th8 {L1 L2 : RelStr.{u}}
    (_h1 : WAYBEL_0.isSemilattice L1) (_h2 : WAYBEL_0.isSemilattice L2)
    (_hm1 : WAYBEL_0.isMeetComplete L1) (_hm2 : WAYBEL_0.isMeetComplete L2)
    (_hu1 : WAYBEL_0.isUpComplete L1) (_hu2 : WAYBEL_0.isUpComplete L2)
    (hL : L1 = L2) :
    YELLOW_6.ConvergenceSpace L1.toOneSorted (WAYBEL28.limInfConvergence L1) =
      YELLOW_6.ConvergenceSpace L2.toOneSorted (WAYBEL28.limInfConvergence L2) := by
  subst L2
  rfl

theorem th9 {L1 L2 : RelStr.{u}}
    (_h1 : WAYBEL_0.isSemilattice L1) (_h2 : WAYBEL_0.isSemilattice L2)
    (_hm1 : WAYBEL_0.isMeetComplete L1) (_hm2 : WAYBEL_0.isMeetComplete L2)
    (_hu1 : WAYBEL_0.isUpComplete L1) (_hu2 : WAYBEL_0.isUpComplete L2)
    (hL : L1 = L2) : WAYBEL28.xi L1 = WAYBEL28.xi L2 := by
  subst L2
  rfl

/-- Cluster registration: a topological augmentation of a meet-complete structure is meet-complete. -/
theorem reg_TopAugmentation_meetComplete {R : RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hR : WAYBEL_0.isMeetComplete R) (_hn : R.carrier ≠ (∅ : TarskiSet.{u}))
    (_hr : ORDERS_2.isReflexive R) (hT : YELLOW_9.isTopAugmentation R T) :
    WAYBEL_0.isMeetComplete T.toRelStr := by
  rw [show T.toRelStr = R from hT]
  exact hR

/-- Cluster registration: a topological augmentation of a semilattice has infima. -/
theorem reg_TopAugmentation_withInfima {R : RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hR : WAYBEL_0.isSemilattice R) (hT : YELLOW_9.isTopAugmentation R T) :
    LATTICE3.withInfima T.toRelStr := by
  rw [show T.toRelStr = R from hT]
  exact hR.1

/-- Cluster registration: a meet-complete up-complete semilattice has a limit inferior augmentation. -/
theorem reg_exists_limInf_TopAugmentation {L : RelStr.{u}}
    (_hL : WAYBEL_0.isSemilattice L) (_hm : WAYBEL_0.isMeetComplete L)
    (_hu : WAYBEL_0.isUpComplete L) :
    ∃ T : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L T ∧ isLimInf T :=
  ⟨Xi L, rfl, rfl⟩

theorem th10 {L : RelStr.{u}} {X : WAYBEL_9.TopRelStr.{u}}
    (_hL : WAYBEL_0.isSemilattice L) (_hm : WAYBEL_0.isMeetComplete L)
    (_hu : WAYBEL_0.isUpComplete L) (hX : YELLOW_9.isTopAugmentation L X)
    (hxi : isLimInf X) : WAYBEL28.xi L = X.topology := by
  rw [hxi]
  exact congrArg WAYBEL28.xi hX.symm

theorem def3 {L : RelStr.{u}}
    (_hL : WAYBEL_0.isSemilattice L) (_hm : WAYBEL_0.isMeetComplete L)
    (_hu : WAYBEL_0.isUpComplete L) :
    YELLOW_9.isTopAugmentation L (Xi L) ∧ isLimInf (Xi L) ∧
      ∀ T : WAYBEL_9.TopRelStr.{u}, YELLOW_9.isTopAugmentation L T → isLimInf T → T = Xi L := by
  refine ⟨rfl, rfl, ?_⟩
  intro T hT hxi
  have ht : T.topology = WAYBEL28.xi L := by
    rw [hxi]
    exact congrArg WAYBEL28.xi hT
  change T.toRelStr = L at hT
  subst L
  have aux : ∀ (c : STRUCT_0.OneSorted.{u}) (t1 t2 : TarskiSet.{u})
      (tf1 : t1 ⊆ ZFMISC_1.bool c.carrier) (tf2 : t2 ⊆ ZFMISC_1.bool c.carrier)
      (r : TarskiSet.{u}) (rr1 rr2 : RELSET_1.isRelationOf r c.carrier c.carrier),
      t1 = t2 →
      (⟨⟨c, t1, tf1⟩, r, rr1⟩ : WAYBEL_9.TopRelStr.{u}) = ⟨⟨c, t2, tf2⟩, r, rr2⟩ := by
    intro c t1 t2 tf1 tf2 r rr1 rr2 e
    subst t2
    rfl
  exact aux _ _ _ _ _ _ _ _ ht

/-- Cluster registration: Xi L carries the limit inferior topology. -/
theorem reg_Xi_isLimInf {L : RelStr.{u}}
    (_hL : WAYBEL_0.isSemilattice L) (_hm : WAYBEL_0.isMeetComplete L)
    (_hu : WAYBEL_0.isUpComplete L) : isLimInf (Xi L) := rfl

private theorem inf_spec {L : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) (X : TarskiSet.{u}) :
    YELLOW_0.inf X L ∈ L.carrier ∧ LATTICE3.isLEThan L (YELLOW_0.inf X L) X ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isLEThan L a X → ORDERS_2.le L a (YELLOW_0.inf X L)) :=
  let h := YELLOW_0.def10 (YELLOW_0.th17 hC hP.2.2 X).2
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem sup_spec {L : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) (X : TarskiSet.{u}) :
    YELLOW_0.sup X L ∈ L.carrier ∧ LATTICE3.isSetLEThan L X (YELLOW_0.sup X L) ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isSetLEThan L X a → ORDERS_2.le L (YELLOW_0.sup X L) a) :=
  let h := YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 X).1
  ⟨h.1, h.2.1, h.2.2.1⟩

private theorem inf_anti {L : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {X Y : TarskiSet.{u}} (h : X ⊆ Y) :
    ORDERS_2.le L (YELLOW_0.inf Y L) (YELLOW_0.inf X L) :=
  (inf_spec hP hC X).2.2 _ (inf_spec hP hC Y).1
    (fun z hz hzX => (inf_spec hP hC Y).2.1 z hz (h z hzX))

private theorem tail_eq_truncate {L : RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N)
    {i : TarskiSet.{u}} (hi : i ∈ N.carrier) :
    WAYBEL11.tailSet (R := L) N i = RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping := by
  apply TARSKI.th1
  intro z
  rw [YELLOW19.th7 hL hN hi]
  unfold WAYBEL11.tailSet
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, j, hj, hij, rfl⟩
    exact ⟨j, hj, hij, rfl⟩
  · rintro ⟨j, hj, hij, rfl⟩
    exact ⟨FUNCT_2.th5 N.mapping_fn hL hj, j, hj, hij, rfl⟩

theorem th11 {L : RelStr.{u}} {N : WAYBEL_0.NetStr L.toOneSorted}
    (_hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hN : WAYBEL_0.isNet N) :
    WAYBEL11.limInf (R := L) N =
      YELLOW_0.sup (AXIOMS.sep L.carrier (fun y => ∃ i, i ∈ N.carrier ∧
        y = WAYBEL_9.netInf (L := L) (WAYBEL_9.truncateNet N i))) L := by
  unfold WAYBEL11.limInf WAYBEL11.tailInfs
  congr 1
  apply TARSKI.th1
  intro y
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hy, i, hi, rfl⟩
    refine ⟨hy, i, hi, ?_⟩
    unfold WAYBEL_9.netInf
    rw [tail_eq_truncate (WAYBEL28.complete_nonempty hC) hN hi]
  · rintro ⟨hy, i, hi, rfl⟩
    refine ⟨hy, i, hi, ?_⟩
    unfold WAYBEL_9.netInf
    rw [tail_eq_truncate (WAYBEL28.complete_nonempty hC) hN hi]

private theorem anet_mem {L : RelStr.{u}} {F p : TarskiSet.{u}} :
    p ∈ (YELLOW19.aNet L.toOneSorted F).carrier ↔
      ∃ a f, a ∈ L.carrier ∧ f ∈ F ∧ p = TARSKI.pair a f ∧ a ∈ f := by
  change p ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff, ZFMISC_1.def2]
  constructor
  · rintro ⟨⟨a, f, ha, hf, rfl⟩, h⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair] at h
    exact ⟨a, f, ha, hf, rfl, h⟩
  · rintro ⟨a, f, ha, hf, rfl, h⟩
    refine ⟨⟨a, f, ha, hf, rfl⟩, ?_⟩
    rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact h

private theorem anet_le {L : RelStr.{u}} {F i j : TarskiSet.{u}}
    (hi : i ∈ (YELLOW19.aNet L.toOneSorted F).carrier)
    (hj : j ∈ (YELLOW19.aNet L.toOneSorted F).carrier) :
    ORDERS_2.le (YELLOW19.aNet L.toOneSorted F).toRelStr i j ↔
      XTUPLE_0.snd j ⊆ XTUPLE_0.snd i := by
  change TARSKI.pair i j ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff, ZFMISC_1.th87, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨⟨hi, hj⟩, h⟩⟩

private theorem anet_apply {L : RelStr.{u}} {F i : TarskiSet.{u}}
    (hi : i ∈ (YELLOW19.aNet L.toOneSorted F).carrier) :
    FUNCT_1.apply (YELLOW19.aNet L.toOneSorted F).mapping i = XTUPLE_0.fst i :=
  PBOOLE.msLambda_apply (I := (YELLOW19.aNet L.toOneSorted F).carrier) XTUPLE_0.fst hi

private theorem fsub {X F A : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F) (hA : A ∈ F) : A ⊆ X :=
  (ZFMISC_1.def1 X A).mp (hF.1 A hA)

theorem anet_net {L : RelStr.{u}} {F : TarskiSet.{u}}
    (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset L.carrier).carrier) :
    WAYBEL_0.isNet (YELLOW19.aNet L.toOneSorted F) := by
  have hL := WAYBEL28.complete_nonempty hC
  obtain ⟨A, hA⟩ := XBOOLE_0.th7 hF.2.1
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 (YELLOW19.th1 hL hF hP hA)
  have hi := (anet_mem (L := L)).mpr ⟨a, A, fsub hF hA a ha, hA, rfl, ha⟩
  exact ⟨(YELLOW19.reg_aNet_reflexive_transitive hL (fun _ h => h) hL hF).2,
    YELLOW19.reg_aNet_directed hL (fun _ h => h) hL hF hP, mem_ne hi⟩

theorem th12 {L : RelStr.{u}} {F f i : TarskiSet.{u}}
    (_hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset L.carrier).carrier)
    (_hf : f ⊆ L.carrier) (hfF : f ∈ F)
    (hi : i ∈ (YELLOW19.aNet L.toOneSorted F).carrier) (he : XTUPLE_0.snd i = f) :
    YELLOW_0.inf f L =
      WAYBEL_9.netInf (L := L) (WAYBEL_9.truncateNet (YELLOW19.aNet L.toOneSorted F) i) := by
  unfold WAYBEL_9.netInf
  congr 1
  apply TARSKI.th1
  intro b
  rw [YELLOW19.th7 (WAYBEL28.complete_nonempty hC) (anet_net hC hF hP) hi]
  constructor
  · intro hb
    have hj := (anet_mem (L := L)).mpr ⟨b, f, fsub hF hfF b hb, hfF, rfl, hb⟩
    refine ⟨_, hj, (anet_le hi hj).mpr ?_, ?_⟩
    · simp only [XTUPLE_0.snd_pair, he]
      exact fun _ h => h
    · change b = FUNCT_1.apply (YELLOW19.aNet L.toOneSorted F).mapping _
      rw [anet_apply hj, XTUPLE_0.fst_pair]
  · rintro ⟨j, hj, hij, rfl⟩
    obtain ⟨a, g, _, _, rfl, ha⟩ := anet_mem.mp hj
    have hs := (anet_le hi hj).mp hij
    simp only [XTUPLE_0.snd_pair, he] at hs
    change FUNCT_1.apply (YELLOW19.aNet L.toOneSorted F).mapping _ ∈ f
    rw [anet_apply hj, XTUPLE_0.fst_pair]
    exact hs a ha

theorem th13 {L : RelStr.{u}} {F : TarskiSet.{u}}
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset L.carrier).carrier) :
    limInfFilter L F = WAYBEL11.limInf (R := L) (YELLOW19.aNet L.toOneSorted F) := by
  rw [th11 hL hC (anet_net hC hF hP)]
  unfold limInfFilter
  congr 1
  apply TARSKI.th1
  intro y
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hy, B, hB, hBF, rfl⟩
    obtain ⟨a, ha⟩ := XBOOLE_0.th7
      (YELLOW19.th1 (WAYBEL28.complete_nonempty hC) hF hP hBF)
    have hi := (anet_mem (L := L)).mpr ⟨a, B, hB a ha, hBF, rfl, ha⟩
    exact ⟨hy, _, hi, th12 hL hC hF hP hB hBF hi (XTUPLE_0.snd_pair _ _)⟩
  · rintro ⟨hy, i, hi, rfl⟩
    obtain ⟨a, f, _, hf, rfl, _⟩ := anet_mem.mp hi
    exact ⟨hy, f, fsub hF hf, hf,
      (th12 hL hC hF hP (fsub hF hf) hf hi (XTUPLE_0.snd_pair _ _)).symm⟩

theorem lm4 {L : RelStr.{u}} {F : TarskiSet.{u}}
    (_hL : WAYBEL_0.isLATTICE L) (_hne : F ≠ (∅ : TarskiSet.{u}))
    (hF : F ⊆ (YELLOW_1.BoolePoset L.carrier).carrier) :
    (YELLOW19.aNet L.toOneSorted F).carrier ⊆
      ZFMISC_1.product L.carrier (ZFMISC_1.bool L.carrier) := by
  intro p hp
  obtain ⟨a, f, ha, hf, rfl, _⟩ := anet_mem.mp hp
  exact ZFMISC_1.th87.mpr ⟨ha, hF f hf⟩

theorem th14 {L : RelStr.{u}} {F : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset L.carrier).carrier) :
    YELLOW_6.encodeNetStr (YELLOW19.aNet L.toOneSorted F) ∈
      YELLOW_6.NetUniv L.toOneSorted := by
  apply (YELLOW_6.def11 hEx).mpr
  refine ⟨_, anet_net hC hF hP, rfl, ?_⟩
  have hU := YELLOW_6.theUniverseOf_isUniverse hEx
  have hLU : L.carrier ∈ YELLOW_6.theUniverseOf L.carrier :=
    WAYBEL28.th23 hEx (fun _ h => h)
  have hB : ZFMISC_1.bool L.carrier ∈ YELLOW_6.theUniverseOf L.carrier :=
    CLASSES1.th4 hEx hLU
  have hprod := (CLASSES2.th61 hU hLU hB).1
  exact CLASSES1.th3 hEx hprod (lm4 hL hF.2.1 hF.1)

private theorem filter_inf_le {L : RelStr.{u}} {F A : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F) (hA : A ∈ F) :
    ORDERS_2.le L (YELLOW_0.inf A L) (limInfFilter L F) :=
  (sup_spec hP hC _).2.1 _ (inf_spec hP hC A).1
    ((AXIOMS.sep_iff _ _ _).mpr ⟨(inf_spec hP hC A).1, A, fsub hF hA, hA, rfl⟩)

private theorem ultra_split {X F A : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F)
    (hu : WAYBEL_7.isUltra (YELLOW_1.BoolePoset X) F) (hA : A ⊆ X) :
    A ∈ F ∨ X \ A ∈ F :=
  (WAYBEL_7.th21 hF).mp ((WAYBEL_7.th22 (WAYBEL_1.BoolePoset_isBoolean X) hF).mpr hu).2 A hA

theorem th15 {L : RelStr.{u}} {F p : TarskiSet.{u}}
    (_hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hu : WAYBEL_7.isUltra (YELLOW_1.BoolePoset L.carrier) F)
    (hp : FUNCT_2.isFunctionOf p (YELLOW19.aNet L.toOneSorted F).carrier
      (YELLOW19.aNet L.toOneSorted F).carrier)
    (hpg : WAYBEL28.isGreaterOrEqualToId (YELLOW19.aNet L.toOneSorted F).toRelStr p) :
    ORDERS_2.le L
      (WAYBEL_9.netInf (L := L) (WAYBEL28.reindex (WAYBEL28.complete_nonempty hC)
        (YELLOW19.aNet L.toOneSorted F) (anet_net hC hF hu.1).2.2 p hp))
      (limInfFilter L F) := by
  have hLP : ORDERS_2.isPoset L := _hL.2.2
  let N := YELLOW19.aNet L.toOneSorted F
  have hN : WAYBEL_0.isNet N := anet_net hC hF hu.1
  have hL := WAYBEL28.complete_nonempty hC
  let M := WAYBEL28.reindex hL N hN.2.2 p hp
  let R := RELAT_1.rng M.mapping
  have hR : R ⊆ L.carrier := FUNCT_2.functionOf_rng_sub M.mapping_fn
  rcases ultra_split hF hu hR with h | h
  · exact hLP.2.1 _ _ _ (inf_spec hLP hC R).1 (inf_spec hLP hC R).1
      (sup_spec hLP hC _).1 (hLP.1 _ (inf_spec hLP hC R).1)
      (filter_inf_le hLP hC hF h)
  · let D := L.carrier \ R
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 (YELLOW19.th1 hL hF hu.1 h)
    have hi : TARSKI.pair d D ∈ N.carrier :=
      anet_mem.mpr ⟨d, D, fsub hF h d hd, h, rfl, hd⟩
    let j := FUNCT_1.apply p (TARSKI.pair d D)
    have hj : j ∈ N.carrier := FUNCT_2.th5 hp hN.2.2 hi
    have hle : ORDERS_2.le N.toRelStr (TARSKI.pair d D) j := hpg _ hi
    have hs := (anet_le hi hj).mp hle
    obtain ⟨a, g, _, _, he, ha⟩ := anet_mem.mp hj
    have hval : FUNCT_1.apply M.mapping (TARSKI.pair d D) = a := by
      change FUNCT_1.apply (RELAT_1.comp p N.mapping) _ = a
      rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hp).2
        (FUNCT_2.functionOf_isFunction N.mapping_fn).2
        ((FUNCT_2.functionOf_dom_eq hp hN.2.2).symm ▸ hi)]
      change FUNCT_1.apply N.mapping j = a
      rw [anet_apply hj, he, XTUPLE_0.fst_pair]
    have haD : a ∈ D := by
      have h1 : a ∈ XTUPLE_0.snd j := by
        rw [he, XTUPLE_0.snd_pair]
        exact ha
      have h2 := hs a h1
      rwa [XTUPLE_0.snd_pair] at h2
    have haR : a ∈ R := by
      rw [← hval]
      exact FUNCT_2.th4 M.mapping_fn hL hi
    exact False.elim (((XBOOLE_0.def5 _ _ _).mp haD).2 haR)

theorem th16 {L : RelStr.{u}} {F : TarskiSet.{u}} {M : WAYBEL_0.NetStr L.toOneSorted}
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hu : WAYBEL_7.isUltra (YELLOW_1.BoolePoset L.carrier) F)
    (hM : YELLOW_6.isSubnet M (YELLOW19.aNet L.toOneSorted F)) :
    limInfFilter L F = WAYBEL11.limInf (R := L) M := by
  apply WAYBEL28.th14 hL.2.2 hC (anet_net hC hF hu.1) _ M hM
  exact ⟨th13 hL hC hF hu.1, fun p hp hpg => th15 hL hC hF hu hp hpg⟩

theorem th17 {L : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr L} {A : TarskiSet.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N)
    (hA : WAYBEL_0.isOftenIn N A) :
    ∃ S : WAYBEL_0.NetStr L, YELLOW_6.isSubnet S N ∧
      RELAT_1.rng S.mapping ⊆ A ∧ YELLOW_6.isSubNetStr S N := by
  refine ⟨YELLOW_6.netRestrict N A, YELLOW_6.th22 hL hN hA, ?_,
    (YELLOW_6.netRestrict_isFullSubNetStr N A).1⟩
  intro y hy
  let S := YELLOW_6.netRestrict N A
  change y ∈ RELAT_1.rng S.mapping at hy
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction S.mapping_fn).2).mp hy
  have hxS : x ∈ S.carrier := (FUNCT_2.functionOf_dom_eq S.mapping_fn hL) ▸ hx
  change FUNCT_1.apply (RELAT_1.restrict N.mapping S.carrier) x ∈ A
  rw [FUNCT_1.th49 (FUNCT_2.functionOf_isFunction N.mapping_fn).2 hxS]
  exact ((FUNCT_1.def7 (FUNCT_2.functionOf_isFunction N.mapping_fn).2).mp hxS).2

private theorem limFilter_mem {L : RelStr.{u}} {F : TarskiSet.{u}}
    (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L) :
    limInfFilter L F ∈ L.carrier := (sup_spec hP hC _).1

private theorem filter_inter {X F A B : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F) (hA : A ∈ F) (hB : B ∈ F) :
    A ∩ B ∈ F := by
  obtain ⟨C, _, hCF, hCA, hCB⟩ := hF.2.2.2 A B (hF.1 A hA) (hF.1 B hB) hA hB
  have hAX := fsub hF hA
  have hBX := fsub hF hB
  have hCX := fsub hF hCF
  have hI : A ∩ B ⊆ X := fun z hz => hAX z ((XBOOLE_0.def4 _ _ _).mp hz).1
  have bm : ∀ D, D ⊆ X → D ∈ (YELLOW_1.BoolePoset X).carrier :=
    fun D hD => (ZFMISC_1.def1 X D).mpr hD
  apply hF.2.2.1 C (A ∩ B) (bm C hCX) (bm _ hI) hCF
  apply (YELLOW_1.th2 (bm C hCX) (bm _ hI)).mpr
  intro z hz
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨(YELLOW_1.th2 (bm C hCX) (bm A hAX)).mp hCA z hz,
     (YELLOW_1.th2 (bm C hCX) (bm B hBX)).mp hCB z hz⟩

private theorem ultra_filter_converges {L : RelStr.{u}} {F : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hu : WAYBEL_7.isUltra (YELLOW_1.BoolePoset L.carrier) F) :
    TARSKI.pair (YELLOW_6.encodeNetStr (YELLOW19.aNet L.toOneSorted F)) (limInfFilter L F)
      ∈ WAYBEL28.limInfConvergence L :=
  (WAYBEL28.def3 (limFilter_mem hL.2.2 hC)).mpr
    ⟨th14 hEx hL hC hF hu.1, fun _ hM => th16 hL hC hF hu hM⟩

theorem th18 {T : WAYBEL_9.TopRelStr.{u}} {A : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hT : WAYBEL_9.isTopLattice T) (hC : LATTICE3.isCompletePoset T.toRelStr)
    (hxi : isLimInf T) (hA : A ⊆ T.carrier) (_hAn : A ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isClosed T.toTopStruct A ↔
      ∀ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F →
        WAYBEL_7.isUltra (YELLOW_1.BoolePoset T.carrier) F → A ∈ F →
        limInfFilter T.toRelStr F ∈ A := by
  classical
  let L := T.toRelStr
  have hP : ORDERS_2.isPoset L := hT.1.2.2
  have hL : L.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL28.complete_nonempty hC
  constructor
  · intro hc F hF hu hAF
    apply Classical.byContradiction
    intro hno
    have hopen : L.carrier \ A ∈ WAYBEL28.xi L := by
      rw [← show T.topology = WAYBEL28.xi T.toRelStr from hxi]
      exact hc
    have hx : limInfFilter L F ∈ L.carrier \ A :=
      (XBOOLE_0.def5 _ _ _).mpr ⟨limFilter_mem hP hC, hno⟩
    have hev := ((AXIOMS.sep_iff _ _ _).mp hopen).2 _ hx _
      (anet_net hC hF hu.1) (ultra_filter_converges hEx hT.1 hC hF hu)
    have hcomp : L.carrier \ A ∈ YELLOW19.aFilter (YELLOW19.aNet L.toOneSorted F) :=
      (YELLOW19.th10 hL (anet_net hC hF hu.1).2.2).mpr
        ⟨hev, fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1⟩
    rw [← YELLOW19.th14 hL hF hu.1] at hcomp
    have hI := filter_inter hF hAF hcomp
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 (YELLOW19.th1 hL hF hu.1 hI)
    obtain ⟨hzA, hzC⟩ := (XBOOLE_0.def4 _ _ _).mp hz
    exact ((XBOOLE_0.def5 _ _ _).mp hzC).2 hzA
  · intro h
    change PRE_TOPC.compl T.toOneSorted A ∈ T.topology
    rw [show T.topology = WAYBEL28.xi T.toRelStr from hxi]
    apply (AXIOMS.sep_iff _ _ _).mpr
    refine ⟨(ZFMISC_1.def1 _ _).mpr (fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1), ?_⟩
    intro p hp N hN hconv
    apply Classical.byContradiction
    intro hnot
    have hoften : WAYBEL_0.isOftenIn N A := (WAYBEL_0.th10 hL N A).mpr hnot
    obtain ⟨S, hS, hSA, _⟩ := th17 hL hN hoften
    have hSn := hS.1
    obtain ⟨hF0, hP0⟩ := YELLOW19.reg_aFilter_proper_filtered hL hSn
    obtain ⟨F, hF, hsub, hu⟩ := WAYBEL_7.th26 (WAYBEL_1.BoolePoset_isBoolean L.carrier)
      (WAYBEL_7.BoolePoset_nonTrivial hL) hF0 hP0
    have hAF0 : A ∈ YELLOW19.aFilter S := by
      obtain ⟨i, hi⟩ := XBOOLE_0.th7 hSn.2.2
      exact (YELLOW19.th10 hL hSn.2.2).mpr
        ⟨⟨i, hi, fun j hj _ => hSA _ (FUNCT_2.th4 S.mapping_fn hL hj)⟩, hA⟩
    have hAF := hsub A hAF0
    have hpL : p ∈ L.carrier := ((XBOOLE_0.def5 _ _ _).mp hp).1
    have hlim : p = WAYBEL11.limInf (R := L) S :=
      ((WAYBEL28.def3 hpL).mp hconv).2 S hS
    have htail : ∀ i, i ∈ S.carrier →
        WAYBEL11.tailSet (R := L) S i ∈ F := by
      intro i hi
      apply hsub
      apply (YELLOW19.th10 hL hSn.2.2).mpr
      constructor
      · refine ⟨i, hi, ?_⟩
        intro j hj hij
        exact (AXIOMS.sep_iff _ _ _).mpr
          ⟨FUNCT_2.th5 S.mapping_fn hL hj, j, hj, hij, rfl⟩
      · exact fun z hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
    have h1 : ORDERS_2.le L p (limInfFilter L F) := by
      rw [hlim]
      apply (sup_spec hP hC _).2.2 _ (limFilter_mem hP hC)
      intro y _ hy
      obtain ⟨i, hi, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hy).2
      exact filter_inf_le hP hC hF (htail i hi)
    have h2 : ORDERS_2.le L (limInfFilter L F) p := by
      apply (sup_spec hP hC _).2.2 _ hpL
      intro y _ hy
      obtain ⟨B, hB, hBF, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hy).2
      have hex : ∀ j, j ∈ S.carrier → ∃ k, k ∈ S.carrier ∧
          ORDERS_2.le S.toRelStr j k ∧ FUNCT_1.apply S.mapping k ∈ B := by
        intro j hj
        have hI := filter_inter hF hBF (htail j hj)
        obtain ⟨z, hz⟩ := XBOOLE_0.th7 (YELLOW19.th1 hL hF hu.1 hI)
        obtain ⟨hzB, hzT⟩ := (XBOOLE_0.def4 _ _ _).mp hz
        obtain ⟨k, hk, hjk, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hzT).2
        exact ⟨k, hk, hjk, hzB⟩
      let K : TarskiSet.{u} → TarskiSet.{u} := fun j =>
        if hj : j ∈ S.carrier then Classical.choose (hex j hj) else ∅
      have hK : ∀ j, j ∈ S.carrier → K j ∈ S.carrier ∧
          ORDERS_2.le S.toRelStr j (K j) ∧ FUNCT_1.apply S.mapping (K j) ∈ B := by
        intro j hj
        simp only [K, dite_eq_left hj]
        exact Classical.choose_spec (hex j hj)
      let f := PBOOLE.msLambda S.carrier K
      have hf : FUNCT_2.isFunctionOf f S.carrier S.carrier :=
        FUNCT_2.th3 (PBOOLE.msLambda_isManySortedSet _ _).1
          (PBOOLE.msLambda_isManySortedSet _ _).2
          (fun j hj => by rw [PBOOLE.msLambda_apply _ hj]; exact (hK j hj).1)
      have hfg : WAYBEL28.isGreaterOrEqualToId S.toRelStr f := by
        intro j hj
        rw [PBOOLE.msLambda_apply _ hj]
        exact (hK j hj).2.1
      let Q := WAYBEL28.reindex hL S hSn.2.2 f hf
      have hQ : YELLOW_6.isSubnet Q S := WAYBEL28.th12 hL S hSn f hf hfg
      have hQN : YELLOW_6.isSubnet Q N := YELLOW_6.th15 hQ hS
      have hpQ : p = WAYBEL11.limInf (R := L) Q :=
        ((WAYBEL28.def3 hpL).mp hconv).2 Q hQN
      have hQR : RELAT_1.rng Q.mapping ⊆ B := by
        intro z hz
        obtain ⟨j, hj, rfl⟩ :=
          (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction Q.mapping_fn).2).mp hz
        have hjS : j ∈ S.carrier := (FUNCT_2.functionOf_dom_eq Q.mapping_fn hL) ▸ hj
        change FUNCT_1.apply (RELAT_1.comp f S.mapping) j ∈ B
        rw [FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hf).2
          (FUNCT_2.functionOf_isFunction S.mapping_fn).2
          ((FUNCT_2.functionOf_dom_eq hf hSn.2.2).symm ▸ hjS)]
        rw [PBOOLE.msLambda_apply _ hjS]
        exact (hK j hjS).2.2
      have hle1 := inf_anti hP hC hQR
      have hle2 := WAYBEL28.th1 hP hC hQ.1
      rw [hpQ]
      exact hP.2.1 _ _ _ (inf_spec hP hC B).1
        (inf_spec hP hC (RELAT_1.rng Q.mapping)).1 (sup_spec hP hC _).1 hle1 hle2
    have he : p = limInfFilter L F :=
      hP.2.2 _ _ hpL (limFilter_mem hP hC) h1 h2
    have hpA : p ∈ A := he.symm ▸ h F hF hu hAF
    exact ((XBOOLE_0.def5 _ _ _).mp hp).2 hpA

theorem th19 {L : RelStr.{u}} (hL : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hr : ORDERS_2.isReflexive L) : WAYBEL11.sigma L ⊆ WAYBEL28.xi L :=
  fun _ h => WAYBEL28.th28 hL hr h

private theorem generated_sub {T : PRE_TOPC.TopStruct.{u}} {X B : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hB : B ⊆ T.topology) (hX : X ∈ T.topology) :
    CANTOR_1.UniCl X (CANTOR_1.FinMeetCl X B) ⊆ T.topology := by
  intro U hU
  obtain ⟨Y, _, hYF, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hU).2
  have hYT : Y ⊆ T.topology := by
    intro V hV
    obtain ⟨Z, _, hZB, hfin, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp (hYF V hV)).2
    by_cases he : Z = (∅ : TarskiSet.{u})
    · rw [he, SETFAM_1.def9_empty]
      exact hX
    · have hZT : Z ⊆ T.topology := fun W hW => hB W (hZB W hW)
      have hZb : Z ⊆ ZFMISC_1.bool T.carrier := fun W hW => T.topology_family W (hZT W hW)
      have hmem : SETFAM_1.Intersect T.carrier Z ∈
          CANTOR_1.FinMeetCl T.carrier T.topology := by
        refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, Z, hZb, hZT, hfin, rfl⟩
        intro z hz
        rw [SETFAM_1.def9 he] at hz
        obtain ⟨W, hW⟩ := XBOOLE_0.th7 he
        exact (ZFMISC_1.def1 _ _).mp (hZb W hW) z ((SETFAM_1.def1 he).mp hz W hW)
      rw [SETFAM_1.def9 he]
      rw [← CANTOR_1.th5 hT, SETFAM_1.def9 he] at hmem
      exact hmem
  have hYb : Y ⊆ ZFMISC_1.bool T.carrier := fun W hW => T.topology_family W (hYT W hW)
  exact hT.2.1 Y hYb hYT

theorem th20 {T1 T2 : PRE_TOPC.TopStruct.{u}} {B : TarskiSet.{u}}
    (_h1 : T1.carrier ≠ (∅ : TarskiSet.{u})) (_h2 : T2.carrier ≠ (∅ : TarskiSet.{u}))
    (hT1 : PRE_TOPC.isTopSpace T1) (hT2 : PRE_TOPC.isTopSpace T2)
    (hB : CANTOR_1.isPrebasis T1 B) (hsub : B ⊆ T2.topology)
    (hcar : T1.carrier ∈ T2.topology) : T1.topology ⊆ T2.topology := by
  have hbas := (YELLOW_9.th23 hT1 hB.1).mp hB
  rw [(YELLOW_9.th22 hT1 hbas.1).mpr hbas]
  exact generated_sub hT2 hsub hcar

private theorem xi_top {L : RelStr.{u}} (hL : L.carrier ≠ (∅ : TarskiSet.{u})) :
    PRE_TOPC.isTopSpace (Xi L).toTopStruct :=
  YELLOW_6.ConvergenceSpace_isTopSpace hL

theorem th21 {L : RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL19.omega L ⊆ WAYBEL28.xi L := by
  have hLn := WAYBEL28.complete_nonempty hC
  have htop := xi_top hLn
  apply generated_sub (T := (Xi L).toTopStruct) htop _ htop.1
  intro U hU
  obtain ⟨x, hx, rfl⟩ := WAYBEL19.mem_lowerSubbasis_iff.mp hU
  let A := WAYBEL_0.uparrowPt L x
  have hxA : x ∈ A := (WAYBEL_0.th18 hx hx).mpr (hL.2.2.1 x hx)
  have hA : A ⊆ L.carrier := by
    intro y hy
    exact ((AXIOMS.sep_iff _ _ _).mp hy).1
  have hc : PRE_TOPC.isClosed (Xi L).toTopStruct A := by
    apply (th18 (T := Xi L) hEx ⟨hL, htop⟩ hC rfl hA (mem_ne hxA)).mpr
    intro F hF _ hAF
    have hle := filter_inf_le hL.2.2 hC hF hAF
    have he : YELLOW_0.inf A L = x := (WAYBEL_0.th39 hL.2.2 hx).2
    rw [he] at hle
    exact (WAYBEL_0.th18 hx (limFilter_mem hL.2.2 hC)).mpr hle
  exact hc

theorem th22 {T1 T2 T R : PRE_TOPC.TopStruct.{u}}
    (_hT1 : PRE_TOPC.isTopSpace T1) (_hT2 : PRE_TOPC.isTopSpace T2)
    (_hTn : T.carrier ≠ (∅ : TarskiSet.{u})) (_hT : PRE_TOPC.isTopSpace T)
    (h1 : YELLOW_9.isTopExtension T1 T) (h2 : YELLOW_9.isTopExtension T2 T)
    (hR : YELLOW_9.isRefinement T1 T2 R) : YELLOW_9.isTopExtension R T := by
  have hcar : R.carrier = T.carrier := by
    rw [hR.2.1, h1.2.1, h2.2.1]
    apply TARSKI.th1
    intro x
    rw [XBOOLE_0.def3]
    exact ⟨fun h => h.elim id id, Or.inl⟩
  have hB : T1.topology ∪ T2.topology ⊆ T.topology := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with h | h
    · exact h1.2.2 U h
    · exact h2.2.2 U h
  have hbas := (YELLOW_9.th23 hR.1 hR.2.2.1).mp hR.2.2
  refine ⟨h1.1, hcar, ?_⟩
  rw [(YELLOW_9.th22 hR.1 hbas.1).mpr hbas]
  apply generated_sub h1.1 hB
  rw [hcar]
  exact h1.1.1

theorem th23 {T1 T2 : PRE_TOPC.TopStruct.{u}} {A : TarskiSet.{u}}
    (_hT1 : PRE_TOPC.isTopSpace T1) (h : YELLOW_9.isTopExtension T1 T2)
    (hA : A ⊆ T1.carrier) :
    (PRE_TOPC.isOpen T1 A → A ⊆ T2.carrier ∧ PRE_TOPC.isOpen T2 A) ∧
    (PRE_TOPC.isClosed T1 A → A ⊆ T2.carrier ∧ PRE_TOPC.isClosed T2 A) := by
  have hA2 : A ⊆ T2.carrier := h.2.1 ▸ hA
  constructor
  · intro ho
    exact ⟨hA2, h.2.2 A ho⟩
  · intro hc
    refine ⟨hA2, ?_⟩
    change T2.carrier \ A ∈ T2.topology
    rw [← h.2.1]
    exact h.2.2 _ hc

theorem th24 {L : RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL19.lambda L ⊆ WAYBEL28.xi L := by
  have hLn := WAYBEL28.complete_nonempty hC
  have htop := xi_top hLn
  apply generated_sub (T := (Xi L).toTopStruct) htop _ htop.1
  intro U hU
  rcases (XBOOLE_0.def3 _ _ U).mp hU with h | h
  · exact th21 hEx hL hC U h
  · exact th19 hLn hL.2.2.1 U h

theorem th25 {L : RelStr.{u}} {T S : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hT : YELLOW_9.isTopAugmentation L T) (hxi : isLimInf T)
    (hS : YELLOW_9.isTopAugmentation L S) (hSt : PRE_TOPC.isTopSpace S.toTopStruct)
    (hLaw : WAYBEL19.isLawson S) :
    YELLOW_9.isTopExtension S.toTopStruct T.toTopStruct := by
  have hLn := WAYBEL28.complete_nonempty hC
  have hTc : T.carrier = L.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hT
  have hSc : S.carrier = L.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hS
  refine ⟨reg_isLimInf_TopSpace (hTc.symm ▸ hLn) hxi, hSc.trans hTc.symm, ?_⟩
  change S.topology ⊆ T.topology
  rw [← WAYBEL19.def4 hS hSt hLaw, show T.topology = WAYBEL28.xi T.toRelStr from hxi,
    show T.toRelStr = L from hT]
  exact th24 hEx hL hC

theorem th26 {T : WAYBEL_9.TopRelStr.{u}} {F : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hT : WAYBEL_9.isTopLattice T) (hC : LATTICE3.isCompletePoset T.toRelStr)
    (hxi : isLimInf T)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hu : WAYBEL_7.isUltra (YELLOW_1.BoolePoset T.carrier) F) :
    WAYBEL_7.isAConvergencePointOf T.toTopStruct F (limInfFilter T.toRelStr F) := by
  intro A hA ho hx
  rcases ultra_split hF hu hA with h | h
  · exact h
  · have hclosed : PRE_TOPC.isClosed T.toTopStruct (T.carrier \ A) := by
      change T.carrier \ (T.carrier \ A) ∈ T.topology
      have he : T.carrier \ (T.carrier \ A) = A := by
        apply TARSKI.th1
        intro z
        rw [XBOOLE_0.def5, XBOOLE_0.def5]
        constructor
        · rintro ⟨hz, hn⟩
          exact Classical.byContradiction (fun hza => hn ⟨hz, hza⟩)
        · intro hz
          exact ⟨hA z hz, fun hh => hh.2 hz⟩
      rw [he]
      exact ho
    have hLn := WAYBEL28.complete_nonempty hC
    have hne := YELLOW19.th1 hLn hF hu.1 h
    have hm := (th18 hEx hT hC hxi
      (fun z hz => ((XBOOLE_0.def5 _ _ _).mp hz).1) hne).mp hclosed F hF hu h
    exact False.elim (((XBOOLE_0.def5 _ _ _).mp hm).2 hx)

theorem th27 {T : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hT : WAYBEL_9.isTopLattice T) (hC : LATTICE3.isCompletePoset T.toRelStr)
    (hxi : isLimInf T) :
    COMPTS_1.isCompact T.toTopStruct ∧ PRE_TOPC.isT1 T.toTopStruct := by
  have hLn : T.carrier ≠ (∅ : TarskiSet.{u}) := WAYBEL28.complete_nonempty hC
  constructor
  · apply (YELLOW19.th31 (T := T.toTopStruct) hLn hT.2).mpr
    intro F hF hu
    have hm := limFilter_mem (F := F) hT.1.2.2 hC
    exact ⟨_, Or.inr ⟨fun h => h ⟨_, hm⟩, hm⟩, th26 hEx hT hC hxi hF hu⟩
  · obtain ⟨S, hS, hSt, hLaw⟩ := WAYBEL19.exists_Lawson_TopAugmentation (R := T.toRelStr)
    have hSc : S.carrier = T.carrier := congrArg (fun R : RelStr.{u} => R.carrier) hS
    have hSn : S.carrier ≠ (∅ : TarskiSet.{u}) := hSc.symm ▸ hLn
    have hSEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier) :=
      hSc.symm ▸ hEx
    have hST1 : PRE_TOPC.isT1 S.toTopStruct := by
      apply (WAYBEL19.Lawson_isT1_isCompact hSEx hSn hSt ?_ ?_ hLaw).1
      · rw [show S.toRelStr = T.toRelStr from hS]; exact hT.1
      · rw [show S.toRelStr = T.toRelStr from hS]; exact hC
    have hext := th25 hEx hT.1 hC (T := T) rfl hxi hS hSt hLaw
    intro p q hp hq hpq
    have transfer_point : ∀ z, PRE_TOPC.isPoint z T.toOneSorted →
        PRE_TOPC.isPoint z S.toOneSorted := by
      intro z hz
      rcases hz with ⟨h, _⟩ | ⟨_, hz⟩
      · obtain ⟨a, ha⟩ := XBOOLE_0.th7 hLn
        exact False.elim (h ⟨a, ha⟩)
      · have hzS : z ∈ S.carrier := hSc.symm ▸ hz
        exact Or.inr ⟨fun h => h ⟨z, hzS⟩, hzS⟩
    obtain ⟨G, hG, ho, hpG, hqG⟩ :=
      hST1 p q (transfer_point p hp) (transfer_point q hq) hpq
    have hopen := (th23 hSt hext hG).1 ho
    refine ⟨G, hopen.1, hopen.2, hpG, ?_⟩
    change q ∈ S.carrier \ G at hqG
    change q ∈ T.carrier \ G
    rw [← hSc]
    exact hqG

end WAYBEL33
