module
public import MizarCCL.WAYBEL32
public import MizarCCL.WAYBEL_7

@[expose] public section

/-!
# YELLOW19 — On the characterizations of compactness

Full 1-to-1 Lean 4 translation of Mizar MML article YELLOW19
("On the characterizations of compactness").
-/

namespace YELLOW19

universe u

open PRE_TOPC (TopStruct)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

private theorem bmem {X A : TarskiSet.{u}} :
    A ∈ (YELLOW_1.BoolePoset X).carrier ↔ A ⊆ X := ZFMISC_1.def1 X A

private theorem ble {X A B : TarskiSet.{u}} (hA : A ⊆ X) (hB : B ⊆ X) :
    ORDERS_2.le (YELLOW_1.BoolePoset X) A B ↔ A ⊆ B :=
  YELLOW_1.th2 (bmem.mpr hA) (bmem.mpr hB)

private theorem fsub {X F A : TarskiSet.{u}}
    (hF : F ⊆ (YELLOW_1.BoolePoset X).carrier) (hA : A ∈ F) : A ⊆ X :=
  bmem.mp (hF A hA)

private theorem empty_sub (X : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ⊆ X :=
  fun x hx => False.elim (not_mem_empty x hx)

private theorem point_of_mem {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hx : x ∈ S.carrier) : PRE_TOPC.isPoint x S :=
  Or.inr ⟨fun h => h ⟨x, hx⟩, hx⟩

private theorem mem_of_point {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hx : PRE_TOPC.isPoint x S) : x ∈ S.carrier := by
  rcases hx with h | h
  · obtain ⟨y, hy⟩ := XBOOLE_0.th7 hS
    exact False.elim (h.1 ⟨y, hy⟩)
  · exact h.2

private theorem open_neigh {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x A : TarskiSet.{u}} (hA : A ⊆ T.carrier) (ho : PRE_TOPC.isOpen T A) (hx : x ∈ A) :
    CONNSP_2.isNeighborhoodOfPoint T x A :=
  ⟨hA, ((TOPS_1.th23 hT hA).1 ho).symm ▸ hx⟩

private theorem filter_inter {X F A B : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F) (hA : A ∈ F) (hB : B ∈ F) :
    A ∩ B ∈ F := by
  obtain ⟨C, _, hCF, hCA, hCB⟩ := hF.2.2.2 A B (hF.1 A hA) (hF.1 B hB) hA hB
  have hAX := fsub hF.1 hA
  have hBX := fsub hF.1 hB
  have hCX := fsub hF.1 hCF
  have hI : A ∩ B ⊆ X := fun z hz => hAX z ((XBOOLE_0.def4 _ _ _).mp hz).1
  apply hF.2.2.1 C (A ∩ B) (bmem.mpr hCX) (bmem.mpr hI) hCF
  apply (ble hCX hI).mpr
  intro z hz
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨(ble hCX hAX).mp hCA z hz, (ble hCX hBX).mp hCB z hz⟩

private theorem filter_upper {X F A B : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F)
    (hA : A ∈ F) (hB : B ⊆ X) (hAB : A ⊆ B) : B ∈ F :=
  hF.2.2.1 A B (hF.1 A hA) (bmem.mpr hB) hA ((ble (fsub hF.1 hA) hB).mpr hAB)

private theorem filter_whole {X F : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F) : X ∈ F := by
  obtain ⟨A, hA⟩ := XBOOLE_0.th7 hF.2.1
  exact filter_upper hF hA (fun _ h => h) (fsub hF.1 hA)

theorem th1 {X F A : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset X).carrier) (hA : A ∈ F) :
    A ≠ (∅ : TarskiSet.{u}) := by
  intro he
  subst A
  apply hP
  apply TARSKI.th1
  intro B
  exact ⟨hF.1 B, fun hB => filter_upper hF hA (bmem.mp hB) (empty_sub B)⟩

/-- YELLOW19:def 1 — the system of neighborhoods of a point. -/
noncomputable def NeighborhoodSystem (T : TopStruct.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => CONNSP_2.isNeighborhoodOfPoint T x A)

theorem th2 {T : TopStruct.{u}} {x A : TarskiSet.{u}}
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (_hT : PRE_TOPC.isTopSpace T)
    (_hx : PRE_TOPC.isPoint x T.toOneSorted) :
    A ∈ NeighborhoodSystem T x ↔ CONNSP_2.isNeighborhoodOfPoint T x A := by
  unfold NeighborhoodSystem
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private theorem mem_neigh {T : TopStruct.{u}} {x A : TarskiSet.{u}} :
    A ∈ NeighborhoodSystem T x ↔ CONNSP_2.isNeighborhoodOfPoint T x A := by
  unfold NeighborhoodSystem
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private theorem neigh_contains {T : TopStruct.{u}} {x A : TarskiSet.{u}}
    (h : CONNSP_2.isNeighborhoodOfPoint T x A) : x ∈ A :=
  TOPS_1.th16 h.1 x h.2

/-- Cluster registration: the neighborhood system is a nonempty proper filtered upper set. -/
theorem reg_NeighborhoodSystem_filter {T : TopStruct.{u}} {x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) (NeighborhoodSystem T x) ∧
      SUBSET_1.isProper (NeighborhoodSystem T x) (YELLOW_1.BoolePoset T.carrier).carrier := by
  have hxT := mem_of_point hTne hx
  have hwhole : T.carrier ∈ NeighborhoodSystem T x :=
    mem_neigh.mpr (open_neigh hT (fun _ h => h) hT.1 hxT)
  refine ⟨⟨fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, mem_ne hwhole, ?_, ?_⟩, ?_⟩
  · intro A B hA hB hAN hAB
    have hAn := mem_neigh.mp hAN
    exact mem_neigh.mpr ⟨bmem.mp hB,
      TOPS_1.th19 ((ble (bmem.mp hA) (bmem.mp hB)).mp hAB) x hAn.2⟩
  · intro A B _ _ hA hB
    have hI := (CONNSP_2.th2 hT (mem_neigh.mp hA).1 (mem_neigh.mp hB).1).mp
      ⟨mem_neigh.mp hA, mem_neigh.mp hB⟩
    have hIA : A ∩ B ⊆ A := fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1
    have hIB : A ∩ B ⊆ B := fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2
    exact ⟨A ∩ B, bmem.mpr hI.1, mem_neigh.mpr hI,
      (ble hI.1 (mem_neigh.mp hA).1).mpr hIA,
      (ble hI.1 (mem_neigh.mp hB).1).mpr hIB⟩
  · intro he
    have hempty : (∅ : TarskiSet.{u}) ∈ NeighborhoodSystem T x := by
      rw [he]
      exact bmem.mpr (empty_sub _)
    exact not_mem_empty x (neigh_contains (mem_neigh.mp hempty))

theorem th3 {T : TopStruct.{u}} {x F : TarskiSet.{u}}
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (_hx : PRE_TOPC.isPoint x T.toOneSorted)
    (_hF : F ⊆ (YELLOW_1.BoolePoset T.carrier).carrier)
    (hUpper : WAYBEL_0.isUpper (YELLOW_1.BoolePoset T.carrier) F) :
    WAYBEL_7.isAConvergencePointOf T F x ↔ NeighborhoodSystem T x ⊆ F := by
  constructor
  · intro h A hA
    have hn := mem_neigh.mp hA
    have hI := TOPS_1.Int_isSubset T A
    have hIF := h _ hI (TOPS_1.Int_isOpen hT A) hn.2
    exact hUpper _ A (bmem.mpr hI) (bmem.mpr hn.1) hIF
      ((ble hI hn.1).mpr (TOPS_1.th16 hn.1))
  · intro h A hA ho hxA
    exact h A (mem_neigh.mpr (open_neigh hT hA ho hxA))

theorem th4 {T : TopStruct.{u}} {x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    WAYBEL_7.isAConvergencePointOf T (NeighborhoodSystem T x) x := by
  have h := (reg_NeighborhoodSystem_filter hTne hT hx).1
  exact (th3 hTne hT hx h.1 h.2.2.1).mpr (fun _ hA => hA)

theorem th5 {T : TopStruct.{u}} {A : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.isOpen T A ↔
      ∀ x, PRE_TOPC.isPoint x T.toOneSorted → x ∈ A →
        ∀ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F →
          WAYBEL_7.isAConvergencePointOf T F x → A ∈ F := by
  constructor
  · intro ho x _ hx F _ hF
    exact hF A hA ho hx
  · intro h
    have hsub : A ⊆ TOPS_1.Int T A := by
      intro x hx
      have hp := point_of_mem (S := T.toOneSorted) (hA x hx)
      exact (mem_neigh.mp (h x hp hx _ (reg_NeighborhoodSystem_filter hTne hT hp).1
        (th4 hTne hT hp))).2
    have he : TOPS_1.Int T A = A :=
      TARSKI.th1 (fun x => ⟨TOPS_1.th16 hA x, hsub x⟩)
    rw [← he]
    exact TOPS_1.Int_isOpen hT A

/-- YELLOW19:def 2 — a tail of the net N. -/
def isTailSubset (S : STRUCT_0.OneSorted.{u}) (N : WAYBEL_0.NetStr S) (A : TarskiSet.{u}) : Prop :=
  ∃ i, i ∈ N.carrier ∧ A = RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping

theorem th6 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {i : TarskiSet.{u}}
    (_hS : S.carrier ≠ (∅ : TarskiSet.{u})) (_hN : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hi : i ∈ N.carrier) :
    isTailSubset S N (RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping) ∧
      RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping ⊆ S.carrier :=
  ⟨⟨i, hi, rfl⟩, FUNCT_2.functionOf_rng_sub (WAYBEL_9.truncateNet N i).mapping_fn⟩

/-- Cluster registration: tails of a reflexive net structure are nonempty. -/
theorem reg_tailSubset_nonempty {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S}
    {A : TarskiSet.{u}} (hS : S.carrier ≠ (∅ : TarskiSet.{u}))
    (_hN : N.carrier ≠ (∅ : TarskiSet.{u})) (hRef : ORDERS_2.isReflexive N.toRelStr)
    (hA : isTailSubset S N A) : A ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨i, hi, rfl⟩ := hA
  have hiK : i ∈ (WAYBEL_9.truncateNet N i).carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨hi, hRef i hi⟩
  exact mem_ne (FUNCT_2.th4 (WAYBEL_9.truncateNet N i).mapping_fn hS hiK)

private theorem mem_truncate_rng {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S}
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) {i x : TarskiSet.{u}} :
    x ∈ RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping ↔
      ∃ j, j ∈ N.carrier ∧ ORDERS_2.le N.toRelStr i j ∧ x = WAYBEL_0.netApply N j := by
  rw [WAYBEL11.th19 hS]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have h := (AXIOMS.sep_iff _ _ _).mp hj
    exact ⟨j, h.1, h.2, WAYBEL_9.th15 hj⟩
  · rintro ⟨j, hj, hij, rfl⟩
    have hjK : j ∈ (WAYBEL_9.truncateNet N i).carrier :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hj, hij⟩
    exact ⟨j, hjK, WAYBEL_9.th15 hjK⟩

theorem th7 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {i x : TarskiSet.{u}}
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (_hN : WAYBEL_0.isNet N)
    (_hi : i ∈ N.carrier) :
    x ∈ RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping ↔
      ∃ j, j ∈ N.carrier ∧ ORDERS_2.le N.toRelStr i j ∧ x = WAYBEL_0.netApply N j :=
  mem_truncate_rng hS

theorem th8 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {A : TarskiSet.{u}}
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (_hN : WAYBEL_0.isNet N)
    (hA : isTailSubset S N A) : WAYBEL_0.isEventuallyIn N A := by
  obtain ⟨i, hi, rfl⟩ := hA
  exact ⟨i, hi, fun j hj hij => (mem_truncate_rng hS).mpr ⟨j, hj, hij, rfl⟩⟩

theorem th9 {S : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr S} {F : TarskiSet.{u}}
    (hS : S.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N)
    (hFfin : FINSET_1.isFinite F) (_hFne : F ≠ (∅ : TarskiSet.{u}))
    (hF : ∀ A, A ∈ F → isTailSubset S N A) :
    ∃ B, isTailSubset S N B ∧ B ⊆ SETFAM_1.meet F := by
  classical
  let C : TarskiSet.{u} → TarskiSet.{u} := fun A =>
    if hA : A ∈ F then Classical.choose (hF A hA) else ∅
  let f := PBOOLE.msLambda F C
  have hf := PBOOLE.msLambda_isManySortedSet F C
  have hval : ∀ A, A ∈ F → FUNCT_1.apply f A ∈ N.carrier ∧
      A = RELAT_1.rng (WAYBEL_9.truncateNet N (FUNCT_1.apply f A)).mapping := by
    intro A hA
    have e : FUNCT_1.apply f A = Classical.choose (hF A hA) := by
      change FUNCT_1.apply (PBOOLE.msLambda F C) A = _
      rw [PBOOLE.msLambda_apply _ hA]
      simp only [C, dite_eq_left hA]
    rw [e]
    exact Classical.choose_spec (hF A hA)
  let Y := RELAT_1.rng f
  have hY : Y ⊆ N.carrier := by
    intro y hy
    obtain ⟨A, hA, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hy
    exact (hval A (hf.2 ▸ hA)).1
  have hYfin : FINSET_1.isFinite Y := FINSET_1.th8 hf.1 (hf.2.symm ▸ hFfin)
  obtain ⟨k, hk, _, hbound⟩ :=
    (WAYBEL_0.th1 hN.2.2 hN.1 (fun _ h => h)).mp ⟨hN.2.2, hN.2.1⟩ Y hYfin hY
  refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
  intro x hx
  apply (SETFAM_1.def1 _hFne).mpr
  intro A hA
  obtain ⟨j, hj, hkj, rfl⟩ := (mem_truncate_rng hS).mp hx
  have hv := hval A hA
  have hmem : FUNCT_1.apply f A ∈ Y :=
    (FUNCT_1.def3 hf.1.2).mpr ⟨A, hf.2.symm ▸ hA, rfl⟩
  have hle := hN.1 _ k j hv.1 hk hj (hbound _ hv.1 hmem) hkj
  rw [hv.2]
  exact (mem_truncate_rng hS).mpr ⟨j, hj, hle, rfl⟩

/-- YELLOW19:def 3 — the filter of sets in which a net is eventually contained. -/
noncomputable def aFilter {T : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr T) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => WAYBEL_0.isEventuallyIn N A)

private theorem mem_aFilter {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T}
    {A : TarskiSet.{u}} :
    A ∈ aFilter N ↔ WAYBEL_0.isEventuallyIn N A ∧ A ⊆ T.carrier := by
  unfold aFilter
  rw [AXIOMS.sep_iff, ZFMISC_1.def1]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem th10 {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T} {A : TarskiSet.{u}}
    (_hT : T.carrier ≠ (∅ : TarskiSet.{u})) (_hN : N.carrier ≠ (∅ : TarskiSet.{u})) :
    A ∈ aFilter N ↔ WAYBEL_0.isEventuallyIn N A ∧ A ⊆ T.carrier :=
  mem_aFilter

/-- Cluster registration: the eventuality filter of a net structure is nonempty and upper. -/
theorem reg_aFilter_upper {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u})) (hN : N.carrier ≠ (∅ : TarskiSet.{u})) :
    aFilter N ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isUpper (YELLOW_1.BoolePoset T.carrier) (aFilter N) := by
  constructor
  · obtain ⟨i, hi⟩ := XBOOLE_0.th7 hN
    exact mem_ne (mem_aFilter.mpr
      ⟨⟨i, hi, fun j hj _ => WAYBEL_0.netApply_mem hT N hj⟩, fun _ h => h⟩)
  · intro A B hA hB hAF hAB
    exact mem_aFilter.mpr ⟨(WAYBEL_0.th8 N ((ble (bmem.mp hA) (bmem.mp hB)).mp hAB)).1
      (mem_aFilter.mp hAF).1, bmem.mp hB⟩

private theorem eventually_inter {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T}
    (hN : WAYBEL_0.isNet N) {A B : TarskiSet.{u}}
    (hA : WAYBEL_0.isEventuallyIn N A) (hB : WAYBEL_0.isEventuallyIn N B) :
    WAYBEL_0.isEventuallyIn N (A ∩ B) := by
  obtain ⟨i, hi, hAi⟩ := hA
  obtain ⟨j, hj, hBj⟩ := hB
  obtain ⟨k, hk, _, hik, hjk⟩ := hN.2.1 i j hi hj hi hj
  refine ⟨k, hk, ?_⟩
  intro l hl hkl
  exact (XBOOLE_0.def4 _ _ _).mpr
    ⟨hAi l hl (hN.1 i k l hi hk hl hik hkl),
     hBj l hl (hN.1 j k l hj hk hl hjk hkl)⟩

/-- Cluster registration: the eventuality filter of a net is a proper filtered set. -/
theorem reg_aFilter_proper_filtered {T : STRUCT_0.OneSorted.{u}} {N : WAYBEL_0.NetStr T}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_0.isNet N) :
    WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) (aFilter N) ∧
      SUBSET_1.isProper (aFilter N) (YELLOW_1.BoolePoset T.carrier).carrier := by
  have hu := reg_aFilter_upper hT hN.2.2
  refine ⟨⟨fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1, hu.1, hu.2, ?_⟩, ?_⟩
  · intro A B hA hB hAF hBF
    have hI : A ∩ B ⊆ T.carrier :=
      fun z hz => (bmem.mp hA) z ((XBOOLE_0.def4 _ _ _).mp hz).1
    refine ⟨A ∩ B, bmem.mpr hI,
      mem_aFilter.mpr ⟨eventually_inter hN (mem_aFilter.mp hAF).1 (mem_aFilter.mp hBF).1, hI⟩,
      (ble hI (bmem.mp hA)).mpr (fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1),
      (ble hI (bmem.mp hB)).mpr (fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2)⟩
  · intro he
    have hempty : (∅ : TarskiSet.{u}) ∈ aFilter N := by
      rw [he]
      exact bmem.mpr (empty_sub _)
    obtain ⟨i, hi, h⟩ := (mem_aFilter.mp hempty).1
    obtain ⟨j, hj, _, hij, _⟩ := hN.2.1 i i hi hi hi hi
    exact not_mem_empty _ (h j hj hij)

theorem th11 {T : TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (_hN : WAYBEL_0.isNet N) (_hx : PRE_TOPC.isPoint x T.toOneSorted) :
    WAYBEL_9.isAClusterPointOfNet (T := T) N x ↔ WAYBEL_7.isAClusterPointOf T (aFilter N) x := by
  constructor
  · intro h A hA ho hxA B hB
    obtain ⟨i, hi, hev⟩ := (mem_aFilter.mp hB).1
    obtain ⟨j, hj, hij, hjA⟩ := h A (open_neigh hT hA ho hxA) i hi
    exact (XBOOLE_0.th3 _ _).mpr ⟨_, hjA, hev j hj hij⟩
  · intro h O hO i hi
    let B := RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping
    have hB : B ∈ aFilter N := mem_aFilter.mpr
      ⟨th8 hTne _hN ⟨i, hi, rfl⟩, FUNCT_2.functionOf_rng_sub (WAYBEL_9.truncateNet N i).mapping_fn⟩
    obtain ⟨z, hzI, hzB⟩ := (XBOOLE_0.th3 _ _).mp
      (h _ (TOPS_1.Int_isSubset T O) (TOPS_1.Int_isOpen hT O) hO.2 B hB)
    obtain ⟨j, hj, hij, rfl⟩ := (mem_truncate_rng hTne).mp hzB
    exact ⟨j, hj, hij, TOPS_1.th16 hO.1 _ hzI⟩

theorem th12 {T : TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (_hN : WAYBEL_0.isNet N) (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    x ∈ YELLOW_6.Lim N ↔ WAYBEL_7.isAConvergencePointOf T (aFilter N) x := by
  rw [YELLOW_6.def15]
  constructor
  · rintro ⟨_, h⟩ A hA ho hxA
    exact mem_aFilter.mpr ⟨h A (open_neigh hT hA ho hxA), hA⟩
  · intro h
    refine ⟨mem_of_point hTne hx, ?_⟩
    intro O hO
    have hI := h _ (TOPS_1.Int_isSubset T O) (TOPS_1.Int_isOpen hT O) hO.2
    exact (WAYBEL_0.th8 N (TOPS_1.th16 hO.1)).1 (mem_aFilter.mp hI).1

/-- YELLOW19:def 4 — the net of pairs (a, f) with a ∈ f, ordered by reverse inclusion of f. -/
noncomputable def aNet (L : STRUCT_0.OneSorted.{u}) (F : TarskiSet.{u}) : WAYBEL_0.NetStr L :=
  let C := AXIOMS.sep (ZFMISC_1.product L.carrier F)
    (fun p => XTUPLE_0.fst p ∈ XTUPLE_0.snd p)
  { carrier := C
    InternalRel := AXIOMS.sep (ZFMISC_1.product C C)
      (fun p => XTUPLE_0.snd (XTUPLE_0.snd p) ⊆ XTUPLE_0.snd (XTUPLE_0.fst p))
    internalRel_rel := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    mapping := PBOOLE.msLambda C XTUPLE_0.fst
    mapping_fn := FUNCT_2.th3 (PBOOLE.msLambda_isManySortedSet _ _).1
      (PBOOLE.msLambda_isManySortedSet _ _).2
      (fun p hp => by
        rw [PBOOLE.msLambda_apply _ hp]
        obtain ⟨a, b, ha, _, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ((AXIOMS.sep_iff _ _ _).mp hp).1
        rw [XTUPLE_0.fst_pair]
        exact ha) }

private theorem mem_aNet {L : STRUCT_0.OneSorted.{u}} {F p : TarskiSet.{u}} :
    p ∈ (aNet L F).carrier ↔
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

private theorem pair_mem_aNet {L : STRUCT_0.OneSorted.{u}} {F a f : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hf : f ∈ F) (h : a ∈ f) :
    TARSKI.pair a f ∈ (aNet L F).carrier :=
  mem_aNet.mpr ⟨a, f, ha, hf, rfl, h⟩

private theorem aNet_le {L : STRUCT_0.OneSorted.{u}} {F i j : TarskiSet.{u}}
    (hi : i ∈ (aNet L F).carrier) (hj : j ∈ (aNet L F).carrier) :
    ORDERS_2.le (aNet L F).toRelStr i j ↔ XTUPLE_0.snd j ⊆ XTUPLE_0.snd i := by
  change TARSKI.pair i j ∈ AXIOMS.sep _ _ ↔ _
  rw [AXIOMS.sep_iff, ZFMISC_1.th87, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨⟨hi, hj⟩, h⟩⟩

private theorem aNet_apply {L : STRUCT_0.OneSorted.{u}} {F a f : TarskiSet.{u}}
    (h : TARSKI.pair a f ∈ (aNet L F).carrier) :
    WAYBEL_0.netApply (aNet L F) (TARSKI.pair a f) = a := by
  exact (PBOOLE.msLambda_apply (I := (aNet L F).carrier) XTUPLE_0.fst h).trans (XTUPLE_0.fst_pair a f)

/-- YELLOW19:def 4 — characterization of the net associated with a filter. -/
theorem def4 {L : STRUCT_0.OneSorted.{u}} {O F : TarskiSet.{u}}
    (_hL : L.carrier ≠ (∅ : TarskiSet.{u})) (_hO : O ⊆ L.carrier)
    (_hOne : O ≠ (∅ : TarskiSet.{u})) (_hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset O) F) :
    (∀ p, p ∈ (aNet L F).carrier ↔
      ∃ a f, a ∈ L.carrier ∧ f ∈ F ∧ p = TARSKI.pair a f ∧ a ∈ f) ∧
    (∀ i j, i ∈ (aNet L F).carrier → j ∈ (aNet L F).carrier →
      (ORDERS_2.le (aNet L F).toRelStr i j ↔ XTUPLE_0.snd j ⊆ XTUPLE_0.snd i)) ∧
    (∀ i, i ∈ (aNet L F).carrier → WAYBEL_0.netApply (aNet L F) i = XTUPLE_0.fst i) :=
  ⟨fun _ => mem_aNet, fun _ _ hi hj => aNet_le hi hj,
    fun _ hi => PBOOLE.msLambda_apply _ hi⟩

/-- Cluster registration: the net associated with a filter is reflexive and transitive. -/
theorem reg_aNet_reflexive_transitive {L : STRUCT_0.OneSorted.{u}} {O F : TarskiSet.{u}}
    (_hL : L.carrier ≠ (∅ : TarskiSet.{u})) (_hO : O ⊆ L.carrier)
    (_hOne : O ≠ (∅ : TarskiSet.{u})) (_hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset O) F) :
    ORDERS_2.isReflexive (aNet L F).toRelStr ∧ ORDERS_2.isTransitive (aNet L F).toRelStr := by
  constructor
  · intro x hx
    exact (aNet_le hx hx).mpr (fun _ h => h)
  · intro x y z hx hy hz hxy hyz
    exact (aNet_le hx hz).mpr
      (fun w hw => (aNet_le hx hy).mp hxy w ((aNet_le hy hz).mp hyz w hw))

private theorem aNet_directed {L : STRUCT_0.OneSorted.{u}} {O F : TarskiSet.{u}}
    (hO : O ⊆ L.carrier) (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset O) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset O).carrier) :
    WAYBEL_0.isDirectedRelStr (aNet L F).toRelStr := by
  intro x y hx hy _ _
  obtain ⟨a, f, _, hf, rfl, _⟩ := mem_aNet.mp hx
  obtain ⟨b, g, _, hg, rfl, _⟩ := mem_aNet.mp hy
  have hI := filter_inter hF hf hg
  have hne : f ∩ g ≠ (∅ : TarskiSet.{u}) := by
    intro he
    apply hP
    apply TARSKI.th1
    intro B
    refine ⟨hF.1 B, fun hB => filter_upper hF hI (bmem.mp hB) ?_⟩
    rw [he]
    exact empty_sub B
  obtain ⟨s, hs⟩ := XBOOLE_0.th7 hne
  have hsL := hO s (fsub hF.1 hI s hs)
  have hz := pair_mem_aNet hsL hI hs
  refine ⟨_, hz, hz, (aNet_le hx hz).mpr ?_, (aNet_le hy hz).mpr ?_⟩
  · rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
    exact fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1
  · rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair]
    exact fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2

/-- Cluster registration: the net associated with a proper filter is directed. -/
theorem reg_aNet_directed {L : STRUCT_0.OneSorted.{u}} {O F : TarskiSet.{u}}
    (_hL : L.carrier ≠ (∅ : TarskiSet.{u})) (hO : O ⊆ L.carrier)
    (_hOne : O ≠ (∅ : TarskiSet.{u})) (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset O) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset O).carrier) :
    WAYBEL_0.isDirectedRelStr (aNet L F).toRelStr :=
  aNet_directed hO hF hP

private theorem aNet_isNet {L : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (hL : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset L.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset L.carrier).carrier) :
    WAYBEL_0.isNet (aNet L F) := by
  have hwhole := filter_whole hF
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hL
  refine ⟨?_, aNet_directed (fun _ h => h) hF hP, mem_ne (pair_mem_aNet ha hwhole ha)⟩
  intro x y z hx hy hz hxy hyz
  exact (aNet_le hx hz).mpr
    (fun w hw => (aNet_le hx hy).mp hxy w ((aNet_le hy hz).mp hyz w hw))

theorem th13 {T : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (_hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F) :
    F \ TARSKI.singleton (∅ : TarskiSet.{u}) = aFilter (aNet T F) := by
  apply TARSKI.th1
  intro x
  rw [XBOOLE_0.def5, TARSKI.singleton_iff, mem_aFilter]
  constructor
  · rintro ⟨hx, hne⟩
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hne
    have hxT := fsub hF.1 hx
    have hi := pair_mem_aNet (hxT a ha) hx ha
    refine ⟨⟨_, hi, ?_⟩, hxT⟩
    intro j hj hij
    obtain ⟨b, f, _, _, rfl, hb⟩ := mem_aNet.mp hj
    have hsub := (aNet_le hi hj).mp hij
    rw [XTUPLE_0.snd_pair, XTUPLE_0.snd_pair] at hsub
    rw [aNet_apply hj]
    exact hsub b hb
  · rintro ⟨⟨i, hi, hev⟩, hxT⟩
    obtain ⟨a, f, _, hf, rfl, ha⟩ := mem_aNet.mp hi
    have hsub : f ⊆ x := by
      intro b hb
      have hj := pair_mem_aNet (fsub hF.1 hf b hb) hf hb
      have hij : ORDERS_2.le (aNet T F).toRelStr (TARSKI.pair a f) (TARSKI.pair b f) := by
        apply (aNet_le hi hj).mpr
        simp only [XTUPLE_0.snd_pair]
        exact fun _ h => h
      have := hev _ hj hij
      rwa [aNet_apply hj] at this
    refine ⟨filter_upper hF hf hxT hsub, ?_⟩
    exact mem_ne (hsub a ha)

theorem th14 {T : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier) :
    F = aFilter (aNet T F) := by
  rw [← th13 hT hF]
  apply TARSKI.th1
  intro x
  rw [XBOOLE_0.def5, TARSKI.singleton_iff]
  exact ⟨fun hx => ⟨hx, th1 hT hF hP hx⟩, fun h => h.1⟩

theorem th15 {T : STRUCT_0.OneSorted.{u}} {F A : TarskiSet.{u}}
    (hT : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hA : A ⊆ T.carrier) (hAne : A ≠ (∅ : TarskiSet.{u})) :
    A ∈ F ↔ WAYBEL_0.isEventuallyIn (aNet T F) A := by
  have h := congrArg (fun X : TarskiSet.{u} => A ∈ X) (th13 hT hF)
  have e : A ∈ F \ TARSKI.singleton (∅ : TarskiSet.{u}) ↔
      A ∈ aFilter (aNet T F) := iff_of_eq h
  rw [XBOOLE_0.def5, TARSKI.singleton_iff, mem_aFilter] at e
  exact ⟨fun hAF => (e.mp ⟨hAF, hAne⟩).1, fun he => (e.mpr ⟨he, hA⟩).1⟩

theorem th16 {T : TopStruct.{u}} {F x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier)
    (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    WAYBEL_9.isAClusterPointOfNet (T := T) (aNet T.toOneSorted F) x ↔
      WAYBEL_7.isAClusterPointOf T F x := by
  rw [th11 hTne hT (aNet_isNet (L := T.toOneSorted) hTne hF hP) hx,
    ← th14 (T := T.toOneSorted) hTne hF hP]

theorem th17 {T : TopStruct.{u}} {F x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier)
    (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    x ∈ YELLOW_6.Lim (T := T) (aNet T.toOneSorted F) ↔
      WAYBEL_7.isAConvergencePointOf T F x := by
  rw [th12 hTne hT (aNet_isNet (L := T.toOneSorted) hTne hF hP) hx,
    ← th14 (T := T.toOneSorted) hTne hF hP]

theorem th18 {T : TopStruct.{u}} {F x A : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hx : PRE_TOPC.isPoint x T.toOneSorted) (hA : A ⊆ T.carrier)
    (hxA : x ∈ PRE_TOPC.Cl T A)
    (_hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (_hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier)
    (he : F = NeighborhoodSystem T x) :
    WAYBEL_0.isOftenIn (aNet T.toOneSorted F) A := by
  intro i hi
  obtain ⟨a, f, _, hf, rfl, _⟩ := mem_aNet.mp hi
  have hn : CONNSP_2.isNeighborhoodOfPoint T x f := mem_neigh.mp (he ▸ hf)
  obtain ⟨b, hbf, hbA⟩ := (XBOOLE_0.th3 _ _).mp
    ((CONNSP_2.th27 hT hA (mem_of_point hTne hx)).mp hxA f hn)
  have hj := pair_mem_aNet (L := T.toOneSorted) (hn.1 b hbf) hf hbf
  refine ⟨_, hj, (aNet_le hi hj).mpr ?_, ?_⟩
  · simp only [XTUPLE_0.snd_pair]
    exact fun _ h => h
  · rw [aNet_apply hj]
    exact hbA

theorem th19 {T : STRUCT_0.OneSorted.{u}} {A : TarskiSet.{u}} {N S : WAYBEL_0.NetStr T}
    (_hT : T.carrier ≠ (∅ : TarskiSet.{u})) (_hN : WAYBEL_0.isNet N)
    (hA : WAYBEL_0.isEventuallyIn N A) (hS : YELLOW_6.isSubnet S N) :
    WAYBEL_0.isEventuallyIn S A := by
  obtain ⟨i, hi, hev⟩ := hA
  obtain ⟨_, hN, f, hf, hmap, hcof⟩ := hS
  obtain ⟨n, hn, hnp⟩ := hcof i hi
  refine ⟨n, hn, ?_⟩
  intro p hp hnp'
  have hNne : N.carrier ≠ (∅ : TarskiSet.{u}) := hN.2.2
  have hfp := FUNCT_2.th5 hf hNne hp
  have hdom : p ∈ RELAT_1.dom f := (FUNCT_2.functionOf_dom_eq hf hNne).symm ▸ hp
  change FUNCT_1.apply S.mapping p ∈ A
  rw [hmap, FUNCT_1.th13 (FUNCT_2.functionOf_isFunction hf).2
    (FUNCT_2.functionOf_isFunction N.mapping_fn).2 hdom]
  exact hev _ hfp (hnp p hp hnp')

theorem th20 {T : TopStruct.{u}} {F G x : TarskiSet.{u}}
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (_hT : PRE_TOPC.isTopSpace T)
    (hFG : F ⊆ G) (h : WAYBEL_7.isAConvergencePointOf T F x) :
    WAYBEL_7.isAConvergencePointOf T G x :=
  fun A hA ho hx => hFG A (h A hA ho hx)

theorem th21 {T : TopStruct.{u}} {A x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    x ∈ PRE_TOPC.Cl T A ↔
      ∃ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N ∧
        WAYBEL_0.isEventuallyIn N A ∧ WAYBEL_9.isAClusterPointOfNet (T := T) N x := by
  constructor
  · intro hcl
    let F := NeighborhoodSystem T x
    obtain ⟨hF, hP⟩ := reg_NeighborhoodSystem_filter hTne hT hx
    have hN := aNet_isNet (L := T.toOneSorted) hTne hF hP
    have ho := th18 hTne hT hx hA hcl hF hP rfl
    have hS := YELLOW_6.th22 hTne hN ho
    let S := YELLOW_6.netRestrict (aNet T.toOneSorted F) A
    refine ⟨S, hS.1, YELLOW_6.th23 hTne hN ho, ?_⟩
    apply WAYBEL_9.th29 hS.1
    exact YELLOW_6.th32 hTne hS x
      ((th17 hTne hT hF hP hx).mpr (th4 hTne hT hx))
  · rintro ⟨N, _, ⟨i, hi, hev⟩, hcl⟩
    apply (PRE_TOPC.def7 (mem_of_point hTne hx)).mpr
    intro G hG ho hxG hmiss
    obtain ⟨j, hj, hij, hjG⟩ := hcl G (open_neigh hT hG ho hxG) i hi
    have hm := (XBOOLE_0.def4 A G _).mpr ⟨hev j hj hij, hjG⟩
    change A ∩ G = (∅ : TarskiSet.{u}) at hmiss
    rw [hmiss] at hm
    exact not_mem_empty _ hm

theorem th22 {T : TopStruct.{u}} {A x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    x ∈ PRE_TOPC.Cl T A ↔
      ∃ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N ∧
        YELLOW_6.isConvergent (T := T) N ∧
        WAYBEL_0.isEventuallyIn N A ∧ x ∈ YELLOW_6.Lim (T := T) N := by
  constructor
  · intro hcl
    obtain ⟨N, hN, hNA, hc⟩ := (th21 hTne hT hA hx).mp hcl
    obtain ⟨S, hS, hlim⟩ := WAYBEL_9.th32 hT hTne hN (mem_of_point hTne hx) hc
    exact ⟨S, hS.1, mem_ne hlim, th19 hTne hN hNA hS, hlim⟩
  · rintro ⟨N, hN, _, hNA, hlim⟩
    exact (th21 hTne hT hA hx).mpr ⟨N, hN, hNA, WAYBEL_9.th29 hN hlim⟩

theorem th23 {T : TopStruct.{u}} {A : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T A ↔
      ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
        WAYBEL_0.isEventuallyIn N A → ∀ x, PRE_TOPC.isPoint x T.toOneSorted →
          WAYBEL_9.isAClusterPointOfNet (T := T) N x → x ∈ A := by
  constructor
  · intro hc N hN hNA x hx hcl
    have h := (th21 hTne hT hA hx).mpr ⟨N, hN, hNA, hcl⟩
    rwa [(PRE_TOPC.th22 hA).1 hc] at h
  · intro h
    apply (PRE_TOPC.th22 hA).2 hT
    apply TARSKI.th1
    intro x
    refine ⟨?_, PRE_TOPC.th18 hA x⟩
    intro hx
    have hp := point_of_mem (S := T.toOneSorted) (PRE_TOPC.Cl_isSubset T A x hx)
    obtain ⟨N, hN, hNA, hc⟩ := (th21 hTne hT hA hp).mp hx
    exact h N hN hNA x hp hc

theorem th24 {T : TopStruct.{u}} {A : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T A ↔
      ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
        YELLOW_6.isConvergent (T := T) N →
        WAYBEL_0.isEventuallyIn N A → ∀ x, PRE_TOPC.isPoint x T.toOneSorted →
          x ∈ YELLOW_6.Lim (T := T) N → x ∈ A := by
  constructor
  · intro hc N hN hconv hNA x hx hlim
    have h := (th22 hTne hT hA hx).mpr ⟨N, hN, hconv, hNA, hlim⟩
    rwa [(PRE_TOPC.th22 hA).1 hc] at h
  · intro h
    apply (PRE_TOPC.th22 hA).2 hT
    apply TARSKI.th1
    intro x
    refine ⟨?_, PRE_TOPC.th18 hA x⟩
    intro hx
    have hp := point_of_mem (S := T.toOneSorted) (PRE_TOPC.Cl_isSubset T A x hx)
    obtain ⟨N, hN, hconv, hNA, hc⟩ := (th22 hTne hT hA hp).mp hx
    exact h N hN hconv hNA x hp hc

theorem th25 {T : TopStruct.{u}} {A x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    x ∈ PRE_TOPC.Cl T A ↔
      ∃ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F ∧
        SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier ∧
        A ∈ F ∧ WAYBEL_7.isAClusterPointOf T F x := by
  constructor
  · intro hcl
    obtain ⟨N, hN, hNA, hc⟩ := (th21 hTne hT hA hx).mp hcl
    obtain ⟨hF, hP⟩ := reg_aFilter_proper_filtered hTne hN
    exact ⟨aFilter N, hF, hP, mem_aFilter.mpr ⟨hNA, hA⟩, (th11 hTne hT hN hx).mp hc⟩
  · rintro ⟨F, hF, hP, hAF, hc⟩
    apply (th21 hTne hT hA hx).mpr
    refine ⟨aNet T.toOneSorted F, aNet_isNet hTne hF hP, ?_, (th16 hTne hT hF hP hx).mpr hc⟩
    have h : A ∈ aFilter (aNet T.toOneSorted F) :=
      (th14 (T := T.toOneSorted) hTne hF hP) ▸ hAF
    exact (mem_aFilter.mp h).1

private theorem ultra_extend {X F : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F)
    (hP : SUBSET_1.isProper F (YELLOW_1.BoolePoset X).carrier) :
    ∃ G, WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) G ∧ F ⊆ G ∧
      WAYBEL_7.isUltra (YELLOW_1.BoolePoset X) G :=
  WAYBEL_7.th26 (WAYBEL_1.BoolePoset_isBoolean X) (WAYBEL_7.BoolePoset_nonTrivial hX) hF hP

private theorem ultra_dichotomy {X F A : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F)
    (hu : WAYBEL_7.isUltra (YELLOW_1.BoolePoset X) F) (hA : A ⊆ X) :
    A ∈ F ∨ X \ A ∈ F :=
  (WAYBEL_7.th21 hF).mp ((WAYBEL_7.th22 (WAYBEL_1.BoolePoset_isBoolean X) hF).mpr hu).2 A hA

theorem th26 {T : TopStruct.{u}} {A x : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) (hx : PRE_TOPC.isPoint x T.toOneSorted) :
    x ∈ PRE_TOPC.Cl T A ↔
      ∃ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F ∧
        WAYBEL_7.isUltra (YELLOW_1.BoolePoset T.carrier) F ∧
        A ∈ F ∧ WAYBEL_7.isAConvergencePointOf T F x := by
  constructor
  · intro hcl
    obtain ⟨N, hN, _, hNA, hlim⟩ := (th22 hTne hT hA hx).mp hcl
    obtain ⟨hF, hP⟩ := reg_aFilter_proper_filtered hTne hN
    obtain ⟨G, hG, hFG, hGu⟩ := ultra_extend hTne hF hP
    exact ⟨G, hG, hGu, hFG A (mem_aFilter.mpr ⟨hNA, hA⟩),
      th20 hTne hT hFG ((th12 hTne hT hN hx).mp hlim)⟩
  · rintro ⟨F, hF, hu, hAF, hc⟩
    exact (th25 hTne hT hA hx).mpr ⟨F, hF, hu.1, hAF, (WAYBEL_7.th27 hF hu).mpr hc⟩

theorem th27 {T : TopStruct.{u}} {A : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T A ↔
      ∀ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F →
        SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier → A ∈ F →
        ∀ x, PRE_TOPC.isPoint x T.toOneSorted → WAYBEL_7.isAClusterPointOf T F x → x ∈ A := by
  constructor
  · intro hc F hF hP hAF x hx hcl
    have h := (th25 hTne hT hA hx).mpr ⟨F, hF, hP, hAF, hcl⟩
    rwa [(PRE_TOPC.th22 hA).1 hc] at h
  · intro h
    apply (PRE_TOPC.th22 hA).2 hT
    apply TARSKI.th1
    intro x
    refine ⟨?_, PRE_TOPC.th18 hA x⟩
    intro hx
    have hp := point_of_mem (S := T.toOneSorted) (PRE_TOPC.Cl_isSubset T A x hx)
    obtain ⟨F, hF, hP, hAF, hc⟩ := (th25 hTne hT hA hp).mp hx
    exact h F hF hP hAF x hp hc

theorem th28 {T : TopStruct.{u}} {A : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T A ↔
      ∀ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F →
        WAYBEL_7.isUltra (YELLOW_1.BoolePoset T.carrier) F → A ∈ F →
        ∀ x, PRE_TOPC.isPoint x T.toOneSorted → WAYBEL_7.isAConvergencePointOf T F x → x ∈ A := by
  constructor
  · intro hc F hF hu hAF x hx hcl
    have h := (th26 hTne hT hA hx).mpr ⟨F, hF, hu, hAF, hcl⟩
    rwa [(PRE_TOPC.th22 hA).1 hc] at h
  · intro h
    apply (PRE_TOPC.th22 hA).2 hT
    apply TARSKI.th1
    intro x
    refine ⟨?_, PRE_TOPC.th18 hA x⟩
    intro hx
    have hp := point_of_mem (S := T.toOneSorted) (PRE_TOPC.Cl_isSubset T A x hx)
    obtain ⟨F, hF, hu, hAF, hc⟩ := (th26 hTne hT hA hp).mp hx
    exact h F hF hu hAF x hp hc

theorem th29 {T : TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted} {s : TarskiSet.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hN : WAYBEL_0.isNet N) (hs : PRE_TOPC.isPoint s T.toOneSorted) :
    WAYBEL_9.isAClusterPointOfNet (T := T) N s ↔
      ∀ A, isTailSubset T.toOneSorted N A → s ∈ PRE_TOPC.Cl T A := by
  constructor
  · intro h A hA
    have hsub : A ⊆ T.carrier := by
      obtain ⟨i, _, rfl⟩ := hA
      exact FUNCT_2.functionOf_rng_sub (WAYBEL_9.truncateNet N i).mapping_fn
    exact (th21 hTne hT hsub hs).mpr ⟨N, hN, th8 hTne hN hA, h⟩
  · intro h V hV i hi
    have hcl := h _ ⟨i, hi, rfl⟩
    have hnot := (PRE_TOPC.def7 (mem_of_point hTne hs)).mp hcl _
      (TOPS_1.Int_isSubset T V) (TOPS_1.Int_isOpen hT V) hV.2
    apply Classical.byContradiction
    intro hno
    apply hnot
    apply TARSKI.th1
    intro x
    constructor
    · intro hx
      obtain ⟨hxA, hxV⟩ := (XBOOLE_0.def4 _ _ _).mp hx
      obtain ⟨j, hj, hij, rfl⟩ := (mem_truncate_rng hTne).mp hxA
      exact False.elim (hno ⟨j, hj, hij, TOPS_1.th16 hV.1 _ hxV⟩)
    · intro hx
      exact False.elim (not_mem_empty x hx)

theorem th30 {T : TopStruct.{u}} {F : TarskiSet.{u}}
    (_hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (_hF : SETFAM_1.isSubsetFamily F T.carrier) (hc : TOPS_2.isClosedFamily T F) :
    TOPS_2.isClosedFamily T (CANTOR_1.FinMeetCl T.carrier F) := by
  intro P hP
  obtain ⟨Y, hY, hYF, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hP).2
  by_cases he : Y = (∅ : TarskiSet.{u})
  · rw [he, SETFAM_1.def9_empty]
    exact PRE_TOPC.wholeSubset_isClosed hT
  · rw [SETFAM_1.def9 he]
    exact PRE_TOPC.th14 hT hY (fun A hA => hc A (hYF A hA))

private theorem closure_closed {T : TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    PRE_TOPC.isClosed T (PRE_TOPC.Cl T A) := by
  obtain ⟨F, hF, hmem, he⟩ := PRE_TOPC.th16 hT hA
  rw [he]
  apply PRE_TOPC.th14 hT hF
  intro C hC
  exact ((hmem C ((ZFMISC_1.def1 _ _).mp (hF C hC))).mp hC).1

theorem lm1 {T : TopStruct.{u}} {N : WAYBEL_0.NetStr T.toOneSorted}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (hc : COMPTS_1.isCompact T) (hN : WAYBEL_0.isNet N) :
    ∃ x, PRE_TOPC.isPoint x T.toOneSorted ∧ WAYBEL_9.isAClusterPointOfNet (T := T) N x := by
  classical
  let F := AXIOMS.sep (ZFMISC_1.bool T.carrier)
    (fun C => ∃ A, isTailSubset T.toOneSorted N A ∧ C = PRE_TOPC.Cl T A)
  have hF : F ⊆ ZFMISC_1.bool T.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
  have htail : ∀ A, isTailSubset T.toOneSorted N A → A ⊆ T.carrier := by
    rintro A ⟨i, _, rfl⟩
    exact FUNCT_2.functionOf_rng_sub (WAYBEL_9.truncateNet N i).mapping_fn
  have hmemF : ∀ A, isTailSubset T.toOneSorted N A → PRE_TOPC.Cl T A ∈ F := by
    intro A hA
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (PRE_TOPC.Cl_isSubset T A), A, hA, rfl⟩
  obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hN.2.2
  have hFne : F ≠ (∅ : TarskiSet.{u}) := mem_ne (hmemF _ ⟨i0, hi0, rfl⟩)
  have hclosed : TOPS_2.isClosedFamily T F := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hC).2
    exact closure_closed hT (htail A hA)
  have hcenter : FINSET_1.isCentered F := by
    refine ⟨hFne, ?_⟩
    intro G hGne hGF hGfin
    have hex : ∀ C, C ∈ G → ∃ i, i ∈ N.carrier ∧
        C = PRE_TOPC.Cl T (RELAT_1.rng (WAYBEL_9.truncateNet N i).mapping) := by
      intro C hC
      obtain ⟨A, ⟨i, hi, rfl⟩, he⟩ := ((AXIOMS.sep_iff _ _ _).mp (hGF C hC)).2
      exact ⟨i, hi, he⟩
    let K : TarskiSet.{u} → TarskiSet.{u} := fun C =>
      if hC : C ∈ G then Classical.choose (hex C hC) else ∅
    let f := PBOOLE.msLambda G K
    have hf := PBOOLE.msLambda_isManySortedSet G K
    have hval : ∀ C, C ∈ G → FUNCT_1.apply f C ∈ N.carrier ∧
        C = PRE_TOPC.Cl T
          (RELAT_1.rng (WAYBEL_9.truncateNet N (FUNCT_1.apply f C)).mapping) := by
      intro C hC
      have e : FUNCT_1.apply f C = Classical.choose (hex C hC) := by
        change FUNCT_1.apply (PBOOLE.msLambda G K) C = _
        rw [PBOOLE.msLambda_apply _ hC]
        simp only [K, dite_eq_left hC]
      rw [e]
      exact Classical.choose_spec (hex C hC)
    have hY : RELAT_1.rng f ⊆ N.carrier := by
      intro y hy
      obtain ⟨C, hC, rfl⟩ := (FUNCT_1.def3 hf.1.2).mp hy
      exact (hval C (hf.2 ▸ hC)).1
    have hYfin : FINSET_1.isFinite (RELAT_1.rng f) :=
      FINSET_1.th8 hf.1 (hf.2.symm ▸ hGfin)
    obtain ⟨k, hk, _, hbound⟩ :=
      (WAYBEL_0.th1 hN.2.2 hN.1 (fun _ h => h)).mp ⟨hN.2.2, hN.2.1⟩ _ hYfin hY
    obtain ⟨j, hj, _, hkj, _⟩ := hN.2.1 k k hk hk hk hk
    apply mem_ne (x := WAYBEL_0.netApply N j)
    apply (SETFAM_1.def1 hGne).mpr
    intro C hC
    have hv := hval C hC
    have hm : FUNCT_1.apply f C ∈ RELAT_1.rng f :=
      (FUNCT_1.def3 hf.1.2).mpr ⟨C, hf.2.symm ▸ hC, rfl⟩
    have hle := hN.1 _ k j hv.1 hk hj (hbound _ hv.1 hm) hkj
    rw [hv.2]
    exact PRE_TOPC.th18 (htail _ ⟨_, hv.1, rfl⟩) _
      ((mem_truncate_rng hTne).mpr ⟨j, hj, hle, rfl⟩)
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 ((COMPTS_1.th4 hTne hT).mp hc F hF hcenter hclosed)
  have hall := (SETFAM_1.def1 hFne).mp hx
  have hxT : x ∈ T.carrier :=
    PRE_TOPC.Cl_isSubset T _ x (hall _ (hmemF _ ⟨i0, hi0, rfl⟩))
  have hp := point_of_mem (S := T.toOneSorted) hxT
  exact ⟨x, hp, (th29 hTne hT hN hp).mpr (fun A hA => hall _ (hmemF A hA))⟩

private theorem mem_intersect {M Y x : TarskiSet.{u}} (hY : Y ⊆ ZFMISC_1.bool M) :
    x ∈ SETFAM_1.Intersect M Y ↔ x ∈ M ∧ ∀ A, A ∈ Y → x ∈ A := by
  by_cases he : Y = (∅ : TarskiSet.{u})
  · subst Y
    rw [SETFAM_1.def9_empty]
    exact ⟨fun h => ⟨h, fun A hA => False.elim (not_mem_empty A hA)⟩, fun h => h.1⟩
  · rw [SETFAM_1.def9 he, SETFAM_1.def1 he]
    constructor
    · intro h
      obtain ⟨A, hA⟩ := XBOOLE_0.th7 he
      exact ⟨(ZFMISC_1.def1 _ _).mp (hY A hA) x (h A hA), h⟩
    · exact fun h => h.2

private theorem finMeet_nonempty {M F C : TarskiSet.{u}}
    (hM : M ≠ (∅ : TarskiSet.{u})) (hc : FINSET_1.isCentered F)
    (hC : C ∈ CANTOR_1.FinMeetCl M F) : C ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨Y, _, hYF, hfin, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hC).2
  by_cases he : Y = (∅ : TarskiSet.{u})
  · rw [he, SETFAM_1.def9_empty]
    exact hM
  · rw [SETFAM_1.def9 he]
    exact hc.2 Y he hYF hfin

private theorem subset_finMeet {M F : TarskiSet.{u}} (hF : F ⊆ ZFMISC_1.bool M) :
    F ⊆ CANTOR_1.FinMeetCl M F := by
  intro A hA
  have hs : TARSKI.singleton A ⊆ F := by
    intro B hB
    rw [(TARSKI.singleton_iff _ _).mp hB]
    exact hA
  have hsM : TARSKI.singleton A ⊆ ZFMISC_1.bool M := fun B hB => hF B (hs B hB)
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hF A hA, TARSKI.singleton A, hsM, hs,
    FINSET_1.singleton_isFinite A, ?_⟩
  apply TARSKI.th1
  intro x
  rw [mem_intersect hsM]
  constructor
  · intro hx
    refine ⟨(ZFMISC_1.def1 _ _).mp (hF A hA) x hx, ?_⟩
    intro B hB
    rw [(TARSKI.singleton_iff _ _).mp hB]
    exact hx
  · intro h
    exact h.2 A ((TARSKI.singleton_iff _ _).mpr rfl)

private theorem finMeet_inter {M F A B : TarskiSet.{u}}
    (hA : A ∈ CANTOR_1.FinMeetCl M F) (hB : B ∈ CANTOR_1.FinMeetCl M F) :
    A ∩ B ∈ CANTOR_1.FinMeetCl M F := by
  obtain ⟨hAM, X, hX, hXF, hXfin, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hA
  obtain ⟨_, Y, hY, hYF, hYfin, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hB
  have hU : X ∪ Y ⊆ ZFMISC_1.bool M := by
    intro C hC
    rcases (XBOOLE_0.def3 _ _ _).mp hC with h | h
    · exact hX C h
    · exact hY C h
  have hUF : X ∪ Y ⊆ F := by
    intro C hC
    rcases (XBOOLE_0.def3 _ _ _).mp hC with h | h
    · exact hXF C h
    · exact hYF C h
  have he : SETFAM_1.Intersect M X ∩ SETFAM_1.Intersect M Y =
      SETFAM_1.Intersect M (X ∪ Y) := by
    apply TARSKI.th1
    intro x
    rw [XBOOLE_0.def4, mem_intersect hX, mem_intersect hY, mem_intersect hU]
    constructor
    · rintro ⟨⟨hx, hxX⟩, _, hxY⟩
      refine ⟨hx, ?_⟩
      intro C hC
      rcases (XBOOLE_0.def3 _ _ _).mp hC with h | h
      · exact hxX C h
      · exact hxY C h
    · rintro ⟨hx, hall⟩
      exact ⟨⟨hx, fun C hC => hall C ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hC))⟩,
        ⟨hx, fun C hC => hall C ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hC))⟩⟩
  rw [he]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, X ∪ Y, hU, hUF,
    FINSET_1.th2 hXfin hYfin, rfl⟩
  intro x hx
  exact ((mem_intersect hU).mp hx).1

private theorem finMeet_whole {M F : TarskiSet.{u}} :
    M ∈ CANTOR_1.FinMeetCl M F :=
  (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => h), ∅,
    empty_sub _, empty_sub _, FINSET_1.empty_isFinite, (SETFAM_1.def9_empty M).symm⟩

theorem lm2 {T : TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T)
    (h : ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
      YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv T.toOneSorted →
      ∃ x, PRE_TOPC.isPoint x T.toOneSorted ∧ WAYBEL_9.isAClusterPointOfNet (T := T) N x) :
    COMPTS_1.isCompact T := by
  classical
  apply (COMPTS_1.th4 hTne hT).mpr
  intro F hF hcenter hclosed
  let G := CANTOR_1.FinMeetCl T.carrier F
  have hGne : ∀ C, C ∈ G → C ≠ (∅ : TarskiSet.{u}) :=
    fun C hC => finMeet_nonempty hTne hcenter hC
  have hGsub : ∀ C, C ∈ G → C ⊆ T.carrier :=
    fun C hC => (ZFMISC_1.def1 _ _).mp (CANTOR_1.FinMeetCl_isSubsetFamily _ _ C hC)
  let K : TarskiSet.{u} → TarskiSet.{u} := fun C =>
    if hC : C ∈ G then Classical.choose (XBOOLE_0.th7 (hGne C hC)) else ∅
  let N : WAYBEL_0.NetStr T.toOneSorted :=
    { carrier := G
      InternalRel := AXIOMS.sep (ZFMISC_1.product G G)
        (fun p => XTUPLE_0.snd p ⊆ XTUPLE_0.fst p)
      internalRel_rel := fun _ hp => ((AXIOMS.sep_iff _ _ _).mp hp).1
      mapping := PBOOLE.msLambda G K
      mapping_fn := FUNCT_2.th3 (PBOOLE.msLambda_isManySortedSet _ _).1
        (PBOOLE.msLambda_isManySortedSet _ _).2
        (fun C hC => by
          rw [PBOOLE.msLambda_apply _ hC]
          simp only [K, dite_eq_left hC]
          exact hGsub C hC _ (Classical.choose_spec (XBOOLE_0.th7 (hGne C hC)))) }
  have hle : ∀ A B, A ∈ G → B ∈ G →
      (ORDERS_2.le N.toRelStr A B ↔ B ⊆ A) := by
    intro A B hA hB
    change TARSKI.pair A B ∈ AXIOMS.sep _ _ ↔ _
    rw [AXIOMS.sep_iff, ZFMISC_1.th87, XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
    exact ⟨fun hh => hh.2, fun hh => ⟨⟨hA, hB⟩, hh⟩⟩
  have hval : ∀ C, C ∈ G → WAYBEL_0.netApply N C ∈ C := by
    intro C hC
    change FUNCT_1.apply (PBOOLE.msLambda G K) C ∈ C
    rw [PBOOLE.msLambda_apply _ hC]
    simp only [K, dite_eq_left hC]
    exact Classical.choose_spec (XBOOLE_0.th7 (hGne C hC))
  have hN : WAYBEL_0.isNet N := by
    refine ⟨?_, ?_, mem_ne (finMeet_whole (M := T.carrier) (F := F))⟩
    · intro A B C hA hB hC hAB hBC
      exact (hle A C hA hC).mpr
        (fun z hz => (hle A B hA hB).mp hAB z ((hle B C hB hC).mp hBC z hz))
    · intro A B hA hB _ _
      have hI : A ∩ B ∈ G := finMeet_inter hA hB
      exact ⟨A ∩ B, hI, hI,
        (hle A _ hA hI).mpr (fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).1),
        (hle B _ hB hI).mpr (fun _ hz => ((XBOOLE_0.def4 _ _ _).mp hz).2)⟩
  have hTU : T.carrier ∈ YELLOW_6.theUniverseOf T.carrier :=
    CLASSES1.th3 hEx (CLASSES1.th2 hEx) (CLASSES1.th52 _)
  have hGU : G ∈ YELLOW_6.theUniverseOf T.carrier :=
    CLASSES1.th3 hEx (CLASSES1.th4 hEx hTU) (CANTOR_1.FinMeetCl_isSubsetFamily _ _)
  have hNU : YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv T.toOneSorted :=
    (YELLOW_6.def11 hEx).mpr ⟨N, hN, rfl, hGU⟩
  obtain ⟨x, hx, hcl⟩ := h N hN hNU
  apply mem_ne (x := x)
  apply (SETFAM_1.def1 hcenter.1).mpr
  intro A hA
  have hAG : A ∈ G := subset_finMeet hF A hA
  have hxcl : x ∈ PRE_TOPC.Cl T A := by
    apply (PRE_TOPC.def7 (mem_of_point hTne hx)).mpr
    intro V hV ho hxV hmiss
    obtain ⟨B, hB, hAB, hBV⟩ := hcl V (open_neigh hT hV ho hxV) A hAG
    have hBA := (hle A B hAG hB).mp hAB
    have hm := (XBOOLE_0.def4 A V _).mpr ⟨hBA _ (hval B hB), hBV⟩
    change A ∩ V = (∅ : TarskiSet.{u}) at hmiss
    rw [hmiss] at hm
    exact not_mem_empty _ hm
  rwa [(PRE_TOPC.th22 ((ZFMISC_1.def1 _ _).mp (hF A hA))).1 (hclosed A hA)] at hxcl

private theorem centered_filter {M F : TarskiSet.{u}}
    (hM : M ≠ (∅ : TarskiSet.{u})) (hF : F ⊆ ZFMISC_1.bool M)
    (hc : FINSET_1.isCentered F) :
    ∃ H, WAYBEL_0.isFilter (YELLOW_1.BoolePoset M) H ∧
      SUBSET_1.isProper H (YELLOW_1.BoolePoset M).carrier ∧ F ⊆ H := by
  let G := CANTOR_1.FinMeetCl M F
  let H := AXIOMS.sep (ZFMISC_1.bool M) (fun B => ∃ C, C ∈ G ∧ C ⊆ B)
  have hH : ∀ B, B ∈ H ↔ B ⊆ M ∧ ∃ C, C ∈ G ∧ C ⊆ B := by
    intro B
    change B ∈ AXIOMS.sep _ _ ↔ _
    rw [AXIOMS.sep_iff, ZFMISC_1.def1]
  have hGH : ∀ C, C ∈ G → C ∈ H := by
    intro C hC
    exact (hH C).mpr ⟨(ZFMISC_1.def1 _ _).mp
      (CANTOR_1.FinMeetCl_isSubsetFamily _ _ C hC), C, hC, fun _ h => h⟩
  refine ⟨H, ⟨fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1,
    mem_ne (hGH M finMeet_whole), ?_, ?_⟩, ?_, ?_⟩
  · intro A B _ hB hAH hAB
    obtain ⟨hAM, C, hC, hCA⟩ := (hH A).mp hAH
    have hBM := bmem.mp hB
    exact (hH B).mpr ⟨hBM, C, hC, fun z hz => (ble hAM hBM).mp hAB z (hCA z hz)⟩
  · intro A B _ _ hA hB
    obtain ⟨_, C, hC, hCA⟩ := (hH A).mp hA
    obtain ⟨_, D, hD, hDB⟩ := (hH B).mp hB
    obtain ⟨hAM, _⟩ := (hH A).mp hA
    obtain ⟨hBM, _⟩ := (hH B).mp hB
    have hI : C ∩ D ∈ G := finMeet_inter hC hD
    have hIH := hGH _ hI
    have hIM := ((hH _).mp hIH).1
    exact ⟨C ∩ D, bmem.mpr hIM, hIH,
      (ble hIM hAM).mpr (fun z hz => hCA z ((XBOOLE_0.def4 _ _ _).mp hz).1),
      (ble hIM hBM).mpr (fun z hz => hDB z ((XBOOLE_0.def4 _ _ _).mp hz).2)⟩
  · intro he
    have hempty : (∅ : TarskiSet.{u}) ∈ H := by
      rw [he]
      exact bmem.mpr (empty_sub _)
    obtain ⟨_, C, hC, hCe⟩ := (hH _).mp hempty
    obtain ⟨z, hz⟩ := XBOOLE_0.th7 (finMeet_nonempty hM hc hC)
    exact not_mem_empty z (hCe z hz)
  · intro A hA
    exact hGH A (subset_finMeet hF A hA)

theorem th31 {T : TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    COMPTS_1.isCompact T ↔
      ∀ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F →
        WAYBEL_7.isUltra (YELLOW_1.BoolePoset T.carrier) F →
        ∃ x, PRE_TOPC.isPoint x T.toOneSorted ∧ WAYBEL_7.isAConvergencePointOf T F x := by
  constructor
  · intro hc F hF hu
    obtain ⟨x, hx, hcl⟩ := lm1 hTne hT hc (aNet_isNet (L := T.toOneSorted) hTne hF hu.1)
    exact ⟨x, hx, (WAYBEL_7.th27 hF hu).mp ((th16 hTne hT hF hu.1 hx).mp hcl)⟩
  · intro h
    apply (COMPTS_1.th4 hTne hT).mpr
    intro F hF hcenter hclosed
    obtain ⟨H, hH, hHP, hFH⟩ := centered_filter hTne hF hcenter
    obtain ⟨U, hU, hHU, hUu⟩ := ultra_extend hTne hH hHP
    obtain ⟨x, hx, hconv⟩ := h U hU hUu
    apply mem_ne (x := x)
    apply (SETFAM_1.def1 hcenter.1).mpr
    intro A hA
    have hAS : A ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (hF A hA)
    have hAU := hHU A (hFH A hA)
    have hxcl : x ∈ PRE_TOPC.Cl T A := by
      apply (PRE_TOPC.def7 (mem_of_point hTne hx)).mpr
      intro V hV ho hxV hmiss
      have hI := filter_inter hU hAU (hconv V hV ho hxV)
      exact th1 hTne hU hUu.1 hI hmiss
    rwa [(PRE_TOPC.th22 hAS).1 (hclosed A hA)] at hxcl

theorem th32 {T : TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    COMPTS_1.isCompact T ↔
      ∀ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F →
        SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier →
        ∃ x, PRE_TOPC.isPoint x T.toOneSorted ∧ WAYBEL_7.isAClusterPointOf T F x := by
  constructor
  · intro hc F hF hP
    obtain ⟨x, hx, hcl⟩ := lm1 hTne hT hc (aNet_isNet (L := T.toOneSorted) hTne hF hP)
    exact ⟨x, hx, (th16 hTne hT hF hP hx).mp hcl⟩
  · intro h
    apply lm2 hEx hTne hT
    intro N hN _
    obtain ⟨hF, hP⟩ := reg_aFilter_proper_filtered hTne hN
    obtain ⟨x, hx, hcl⟩ := h _ hF hP
    exact ⟨x, hx, (th11 hTne hT hN hx).mpr hcl⟩

theorem th33 {T : TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    COMPTS_1.isCompact T ↔
      ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
        ∃ x, PRE_TOPC.isPoint x T.toOneSorted ∧ WAYBEL_9.isAClusterPointOfNet (T := T) N x :=
  ⟨fun hc _ hN => lm1 hTne hT hc hN,
    fun h => lm2 hEx hTne hT (fun N hN _ => h N hN)⟩

theorem th34 {T : TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    COMPTS_1.isCompact T ↔
      ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
        YELLOW_6.encodeNetStr N ∈ YELLOW_6.NetUniv T.toOneSorted →
        ∃ x, PRE_TOPC.isPoint x T.toOneSorted ∧ WAYBEL_9.isAClusterPointOfNet (T := T) N x :=
  ⟨fun hc _ hN _ => lm1 hTne hT hc hN, lm2 hEx hTne hT⟩

/-- Cluster registration: a full subnet structure of a transitive net structure is transitive. -/
theorem reg_fullSubNetStr_transitive {L : STRUCT_0.OneSorted.{u}}
    {N S : WAYBEL_0.NetStr L} (_hL : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hN : ORDERS_2.isTransitive N.toRelStr) (hS : YELLOW_6.isFullSubNetStr S N) :
    ORDERS_2.isTransitive S.toRelStr := by
  intro x y z hx hy hz hxy hyz
  have hsub := hS.1.1
  have hNxz := hN x y z (hsub.1 x hx) (hsub.1 y hy) (hsub.1 z hz)
    (hsub.2 _ hxy) (hsub.2 _ hyz)
  rw [hS.2]
  change TARSKI.pair x z ∈ N.InternalRel ∩ ZFMISC_1.product S.carrier S.carrier
  exact (XBOOLE_0.def4 _ _ _).mpr ⟨hNxz, ZFMISC_1.th87.mpr ⟨hx, hz⟩⟩

/-- Cluster registration: a nonempty directed net structure has a full nonempty directed subnet structure. -/
theorem reg_exists_fullSubNetStr {L : STRUCT_0.OneSorted.{u}}
    {N : WAYBEL_0.NetStr L} (hL : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hN : WAYBEL_0.isPrenet N) :
    ∃ S : WAYBEL_0.NetStr L, YELLOW_6.isFullSubNetStr S N ∧ WAYBEL_0.isPrenet S :=
  ⟨N, ⟨YELLOW_6.th8 N hL, (YELLOW_6.th6 N.toRelStr).2⟩, hN⟩

theorem th35 {T : TopStruct.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    COMPTS_1.isCompact T ↔
      ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
        ∃ S : WAYBEL_0.NetStr T.toOneSorted, YELLOW_6.isSubnet S N ∧
          YELLOW_6.isConvergent (T := T) S := by
  constructor
  · intro hc N hN
    obtain ⟨x, hx, hcl⟩ := lm1 hTne hT hc hN
    obtain ⟨S, hS, hlim⟩ := WAYBEL_9.th32 hT hTne hN (mem_of_point hTne hx) hcl
    exact ⟨S, hS, mem_ne hlim⟩
  · intro h
    apply (th33 hEx hTne hT).mpr
    intro N hN
    obtain ⟨S, hS, hconv⟩ := h N hN
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hconv
    exact ⟨x, point_of_mem (YELLOW_6.Lim_subset S x hx),
      WAYBEL_9.th31 hS (WAYBEL_9.th29 hS.1 hx)⟩

/-- YELLOW19:def 5 — a Cauchy net is eventually in every subset or its complement. -/
def isCauchy {S : STRUCT_0.OneSorted.{u}} (N : WAYBEL_0.NetStr S) : Prop :=
  ∀ A, A ⊆ S.carrier →
    WAYBEL_0.isEventuallyIn N A ∨ WAYBEL_0.isEventuallyIn N (PRE_TOPC.compl S A)

/-- Cluster registration: the net associated with an ultrafilter is Cauchy. -/
theorem reg_aNet_Cauchy {S : STRUCT_0.OneSorted.{u}} {F : TarskiSet.{u}}
    (hS : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset S.carrier) F)
    (hu : WAYBEL_7.isUltra (YELLOW_1.BoolePoset S.carrier) F) :
    isCauchy (aNet S F) := by
  intro A hA
  rcases ultra_dichotomy hF hu hA with h | h
  · left
    have he : A ∈ aFilter (aNet S F) := (th14 hS hF hu.1) ▸ h
    exact (mem_aFilter.mp he).1
  · right
    have he : S.carrier \ A ∈ aFilter (aNet S F) := (th14 hS hF hu.1) ▸ h
    exact (mem_aFilter.mp he).1

theorem th36 {T : TopStruct.{u}}
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) (hT : PRE_TOPC.isTopSpace T) :
    COMPTS_1.isCompact T ↔
      ∀ N : WAYBEL_0.NetStr T.toOneSorted, WAYBEL_0.isNet N →
        isCauchy N → YELLOW_6.isConvergent (T := T) N := by
  classical
  constructor
  · intro hc N hN hC
    obtain ⟨x, hx, hcl⟩ := lm1 hTne hT hc hN
    apply mem_ne (x := x)
    apply YELLOW_6.def15.mpr
    refine ⟨mem_of_point hTne hx, ?_⟩
    intro V hV
    rcases hC V hV.1 with h | ⟨i, hi, hev⟩
    · exact h
    · obtain ⟨j, hj, hij, hjV⟩ := hcl V hV i hi
      have hd := hev j hj hij
      change WAYBEL_0.netApply N j ∈ T.carrier \ V at hd
      exact False.elim (((XBOOLE_0.def5 _ _ _).mp hd).2 hjV)
  · intro h
    apply (th31 hTne hT).mpr
    intro F hF hu
    have hconv := h _ (aNet_isNet (L := T.toOneSorted) hTne hF hu.1)
      (reg_aNet_Cauchy (S := T.toOneSorted) hTne hF hu)
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hconv
    have hp := point_of_mem (S := T.toOneSorted) (YELLOW_6.Lim_subset _ x hx)
    exact ⟨x, hp, (th17 hTne hT hF hu.1 hp).mp hx⟩

end YELLOW19
