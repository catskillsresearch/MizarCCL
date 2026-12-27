module
public import MizarCCL.WAYBEL29
public import MizarCCL.YELLOW12

@[expose] public section

/-!
# WAYBEL30 — Meet Continuous Lattices Revisited

Full 1-to-1 Lean 4 translation of Mizar MML article WAYBEL30
("Meet Continuous Lattices Revisited").
-/

namespace WAYBEL30

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_ne {A x : TarskiSet.{u}} (h : x ∈ A) : A ≠ (∅ : TarskiSet.{u}) :=
  fun he => not_mem_empty x (he ▸ h)

theorem th1 (x D : TarskiSet.{u}) :
    x ∩ TARSKI.union D =
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool x) (fun z => ∃ d, d ∈ D ∧ z = x ∩ d)) := by
  apply TARSKI.th1
  intro a
  constructor
  · intro ha
    obtain ⟨hax, haD⟩ := (XBOOLE_0.def4 _ _ _).mp ha
    obtain ⟨d, had, hd⟩ := (TARSKI.def4 _ _).mp haD
    refine (TARSKI.def4 _ _).mpr ⟨x ∩ d, (XBOOLE_0.def4 _ _ _).mpr ⟨hax, had⟩, ?_⟩
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).1), d, hd, rfl⟩
  · intro ha
    obtain ⟨z, haz, hz⟩ := (TARSKI.def4 _ _).mp ha
    obtain ⟨d, hd, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hz).2
    obtain ⟨hax, had⟩ := (XBOOLE_0.def4 _ _ _).mp haz
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨hax, (TARSKI.def4 _ _).mpr ⟨d, had, hd⟩⟩

theorem th2 {R : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) D) :
    WAYBEL_0.isIdeal R (TARSKI.union D) := by
  have hi : ∀ I, I ∈ D → WAYBEL_0.isIdeal R I := fun I hI => YELLOW_2.th41.mp (hD I hI)
  refine ⟨?_, ?_, WAYBEL_0.th26 (fun I hI => (hi I hI).2.2.1), ?_⟩
  · intro a ha
    obtain ⟨I, haI, hI⟩ := (TARSKI.def4 _ _).mp ha
    exact (hi I hI).1 a haI
  · obtain ⟨I, hI⟩ := XBOOLE_0.th7 hDn
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 (hi I hI).2.1
    exact mem_ne ((TARSKI.def4 _ _).mpr ⟨I, ha, hI⟩)
  · intro a b _ _ ha hb
    obtain ⟨I, haI, hI⟩ := (TARSKI.def4 _ _).mp ha
    obtain ⟨J, hbJ, hJ⟩ := (TARSKI.def4 _ _).mp hb
    obtain ⟨K, _, hK, hIK, hJK⟩ := hDd I J (hD I hI) (hD J hJ) hI hJ
    have hKI := hi K hK
    have haK := (YELLOW_1.InclPoset_le.mp hIK).2.2 a haI
    have hbK := (YELLOW_1.InclPoset_le.mp hJK).2.2 b hbJ
    obtain ⟨c, hcR, hcK, hac, hbc⟩ :=
      hKI.2.2.2 a b (hKI.1 a haK) (hKI.1 b hbK) haK hbK
    exact ⟨c, hcR, (TARSKI.def4 _ _).mpr ⟨K, hcK, hK⟩, hac, hbc⟩

theorem lm1 {R : ORDERS_2.RelStr.{u}} {D UD : TarskiSet.{u}}
    (hD : D ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (hUD : UD ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (he : UD = TARSKI.union D) :
    LATTICE3.isSetLEThan (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) D UD := by
  intro d hd hdD
  apply YELLOW_1.InclPoset_le.mpr
  have h1 : d ∈ WAYBEL_0.Ids R := hD d hdD
  have h2 : UD ∈ WAYBEL_0.Ids R := hUD
  refine ⟨h1, h2, ?_⟩
  intro a ha
  rw [he]
  exact (TARSKI.def4 _ _).mpr ⟨d, ha, hdD⟩

theorem lm2 {R : ORDERS_2.RelStr.{u}} {D UD : TarskiSet.{u}}
    (hD : D ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (hUD : UD ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (he : UD = TARSKI.union D) :
    ∀ b, b ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier →
      LATTICE3.isSetLEThan (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) D b →
      ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) UD b := by
  intro b hb hbound
  apply YELLOW_1.InclPoset_le.mpr
  refine ⟨hUD, hb, ?_⟩
  intro a ha
  rw [he] at ha
  obtain ⟨d, had, hd⟩ := (TARSKI.def4 _ _).mp ha
  exact (YELLOW_1.InclPoset_le.mp (hbound d (hD d hd) hd)).2.2 a had

private theorem ideals_sup {R : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) D) :
    TARSKI.union D = YELLOW_0.sup D (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) ∧
      YELLOW_0.exSupOf D (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) := by
  have hu : TARSKI.union D ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier :=
    YELLOW_2.th41.mpr (th2 hD hDn hDd)
  exact (YELLOW_0.th30 (YELLOW_1.InclPoset_poset _).2.2 hu D).mpr
    ⟨lm1 hD hu rfl, lm2 hD hu rfl⟩

/-- Cluster registration: the ideals of a preorder form an up-complete poset. -/
theorem reg_Ids_upComplete {R : ORDERS_2.RelStr.{u}} :
    WAYBEL_0.isUpComplete (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) := by
  have hP := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids R)
  exact (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun _ hD hn hd => (ideals_sup hD hn hd).2

theorem th3 {R : ORDERS_2.RelStr.{u}} {D : TarskiSet.{u}}
    (hD : D ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) D) :
    YELLOW_0.sup D (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) = TARSKI.union D :=
  (ideals_sup hD hDn hDd).1.symm

theorem th4 {R : ORDERS_2.RelStr.{u}} {D x : TarskiSet.{u}}
    (hR : WAYBEL_0.isSemilattice R)
    (hD : D ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier)
    (hDn : D ≠ (∅ : TarskiSet.{u}))
    (hDd : WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) D)
    (hx : x ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids R)).carrier) :
    YELLOW_0.sup
      (YELLOW_4.subsetMeet (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) (TARSKI.singleton x) D)
      (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) =
    TARSKI.union (AXIOMS.sep (ZFMISC_1.bool x) (fun z => ∃ d, d ∈ D ∧ z = x ∩ d)) := by
  let I := YELLOW_1.InclPoset (WAYBEL_0.Ids R)
  let E := YELLOW_4.subsetMeet I (TARSKI.singleton x) D
  have hE : ∀ z, z ∈ E ↔ ∃ d, d ∈ D ∧ z = x ∩ d := by
    intro z
    change z ∈ YELLOW_4.subsetMeet I (TARSKI.singleton x) D ↔ _
    rw [YELLOW_4.th42 hx, AXIOMS.sep_iff]
    constructor
    · rintro ⟨_, y, hy, hyD, rfl⟩
      exact ⟨y, hyD, YELLOW_2.th43 hR.1.1 hR.1 hR.2 hx hy⟩
    · rintro ⟨d, hd, rfl⟩
      have hdI := hD d hd
      have hm : x ∩ d ∈ I.carrier := YELLOW_2.th41.mpr
        (YELLOW_2.th40 hR.1 hR.2 (YELLOW_2.th41.mp hx) (YELLOW_2.th41.mp hdI))
      exact ⟨hm, d, hdI, hd, (YELLOW_2.th43 hR.1.1 hR.1 hR.2 hx hdI).symm⟩
  have hEI : E ⊆ I.carrier := YELLOW_4.subsetMeet_sub _ _ _
  have hEn : E ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDn
    exact mem_ne ((hE _).mpr ⟨d, hd, rfl⟩)
  have hEd : WAYBEL_0.isDirected I E := by
    intro a b _ _ ha hb
    obtain ⟨d1, hd1, rfl⟩ := (hE a).mp ha
    obtain ⟨d2, hd2, rfl⟩ := (hE b).mp hb
    obtain ⟨d, _, hd, h1, h2⟩ := hDd d1 d2 (hD _ hd1) (hD _ hd2) hd1 hd2
    have hm : x ∩ d ∈ E := (hE _).mpr ⟨d, hd, rfl⟩
    refine ⟨x ∩ d, hEI _ hm, hm, ?_, ?_⟩
    · apply YELLOW_1.InclPoset_le.mpr
      refine ⟨hEI _ ha, hEI _ hm, fun z hz => ?_⟩
      obtain ⟨hzx, hzd⟩ := (XBOOLE_0.def4 _ _ _).mp hz
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hzx, (YELLOW_1.InclPoset_le.mp h1).2.2 z hzd⟩
    · apply YELLOW_1.InclPoset_le.mpr
      refine ⟨hEI _ hb, hEI _ hm, fun z hz => ?_⟩
      obtain ⟨hzx, hzd⟩ := (XBOOLE_0.def4 _ _ _).mp hz
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hzx, (YELLOW_1.InclPoset_le.mp h2).2.2 z hzd⟩
  rw [th3 hEI hEn hEd]
  apply TARSKI.th1
  intro a
  constructor
  · intro ha
    obtain ⟨z, haz, hz⟩ := (TARSKI.def4 _ _).mp ha
    obtain ⟨d, hd, rfl⟩ := (hE z).mp hz
    exact (TARSKI.def4 _ _).mpr ⟨x ∩ d, haz, (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (fun w hw => ((XBOOLE_0.def4 _ _ _).mp hw).1), d, hd, rfl⟩⟩
  · intro ha
    obtain ⟨z, haz, hz⟩ := (TARSKI.def4 _ _).mp ha
    exact (TARSKI.def4 _ _).mpr ⟨z, haz, (hE z).mpr ((AXIOMS.sep_iff _ _ _).mp hz).2⟩

/-- Cluster registration: the ideals of a meet-semilattice satisfy meet-continuity. -/
theorem reg_Ids_satisfyingMC {R : ORDERS_2.RelStr.{u}} (hR : WAYBEL_0.isSemilattice R) :
    WAYBEL_2.isSatisfyingMC (YELLOW_1.InclPoset (WAYBEL_0.Ids R)) := by
  intro x D hx hD hDn hDd
  have hs := (ideals_sup hD hDn hDd).2
  rw [YELLOW_2.th43 hR.1.1 hR.1 hR.2 hx (YELLOW_0.def9 hs).1,
    th3 hD hDn hDd, th1, th4 hR hD hDn hDd hx]

/-- Cluster registration: a topological augmentation of a trivial structure is trivial. -/
theorem reg_TopAugmentation_trivial {R : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (hR : STRUCT_0.isTrivial R.toOneSorted) (hT : YELLOW_9.isTopAugmentation R T) :
    STRUCT_0.isTrivial T.toOneSorted := by
  change ZFMISC_1.isTrivial T.toRelStr.carrier
  rw [hT]
  exact hR

private theorem topRel_ext {A B : WAYBEL_9.TopRelStr.{u}}
    (hR : A.toRelStr = B.toRelStr) (hT : A.topology = B.topology) : A = B := by
  cases A with
  | mk atp ar aar =>
    cases B with
    | mk btp br bar =>
      cases atp with
      | mk ao atop atopm =>
        cases btp with
        | mk bo btop btopm =>
          cases ao
          cases bo
          cases hR
          cases hT
          rfl

theorem th5 {S A : WAYBEL_9.TopRelStr.{u}} {T : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf T.carrier))
    (hTn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (hTl : WAYBEL_0.isLATTICE T) (hTc : LATTICE3.isCompletePoset T)
    (hSc : WAYBEL11.isScott S) (hA : YELLOW_9.isTopAugmentation T A)
    (hAs : WAYBEL11.isScott A) (hST : S.toRelStr = T) : A = S := by
  have hAT : A.topology = WAYBEL11.sigma T := YELLOW_9.th51 hEx hTn hTl.2.2 hTc hA hAs
  have hST' : S.topology = WAYBEL11.sigma T := YELLOW_9.th51 hEx hTn hTl.2.2 hTc hST hSc
  exact topRel_ext (hA.trans hST.symm) (hAT.trans hST'.symm)

theorem th6 {N A : WAYBEL_9.TopRelStr.{u}} {T : ORDERS_2.RelStr.{u}}
    (hN : PRE_TOPC.isTopSpace N.toTopStruct) (hNl : WAYBEL19.isLawson N)
    (hA : YELLOW_9.isTopAugmentation T A) (hAt : PRE_TOPC.isTopSpace A.toTopStruct)
    (hAl : WAYBEL19.isLawson A) (hNT : N.toRelStr = T) : A = N := by
  exact topRel_ext (hA.trans hNT.symm)
    ((WAYBEL19.def4 hA hAt hAl).symm.trans (WAYBEL19.def4 hNT hN hNl))

theorem th7 {N S : WAYBEL_9.TopRelStr.{u}} {A J : TarskiSet.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf S.carrier))
    (hSn : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hSl : WAYBEL_0.isLATTICE S.toRelStr) (hSc : LATTICE3.isCompletePoset S.toRelStr)
    (hS : YELLOW_9.isTopAugmentation N.toRelStr S) (hSs : WAYBEL11.isScott S)
    (hN : PRE_TOPC.isTopSpace N.toTopStruct) (hNl : WAYBEL19.isLawson N)
    (hAJ : A = J) (hJ : PRE_TOPC.isClosed S.toTopStruct J) :
    PRE_TOPC.isClosed N.toTopStruct A := by
  have hNS : YELLOW_9.isTopAugmentation S.toRelStr N := hS.symm
  have h := WAYBEL19.th37 hEx hSn hSl hSc hSs hN hNS hNl hJ
  have hc : S.carrier = N.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hS
  change PRE_TOPC.isOpen S.toTopStruct (PRE_TOPC.compl S.toOneSorted J) at hJ
  change PRE_TOPC.isOpen N.toTopStruct (PRE_TOPC.compl N.toOneSorted A)
  have he : PRE_TOPC.compl N.toOneSorted A = PRE_TOPC.compl S.toOneSorted J := by
    unfold PRE_TOPC.compl STRUCT_0.wholeSubset
    change XBOOLE_0.sdiffSet N.carrier A = XBOOLE_0.sdiffSet S.carrier J
    rw [hc, hAJ]
  rw [he]
  exact h

private theorem topology_props {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hn : T.carrier ≠ (∅ : TarskiSet.{u})) :
    LATTICE3.isCompletePoset (YELLOW_1.InclPoset T.topology) ∧
      ¬ STRUCT_0.isTrivial (YELLOW_1.InclPoset T.topology).toOneSorted := by
  let L := YELLOW_1.InclPoset T.topology
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset T.topology
  constructor
  · refine YELLOW_0.th53 fun X hX => ?_
    have hXsub : X ⊆ ZFMISC_1.bool T.carrier := fun U hU => T.topology_family U (hX U hU)
    have hUopen : TARSKI.union X ∈ T.topology := hT.2.1 X hXsub hX
    refine (YELLOW_0.th15 hP.2.2 X).mpr ⟨TARSKI.union X, hUopen, ?_, ?_⟩
    · intro U hUL hUX
      exact YELLOW_1.InclPoset_le.mpr ⟨hUL, hUopen, fun x hx => (TARSKI.def4 X x).mpr ⟨U, hx, hUX⟩⟩
    · intro B hBL hB
      refine YELLOW_1.InclPoset_le.mpr ⟨hUopen, hBL, fun x hx => ?_⟩
      obtain ⟨U, hxU, hUX⟩ := (TARSKI.def4 X x).mp hx
      exact (YELLOW_1.InclPoset_le.mp (hB U (hX U hUX) hUX)).2.2 x hxU
  · intro htr
    have he : (∅ : TarskiSet.{u}) = T.carrier := htr _ _ (PRE_TOPC.th1 hT) hT.1
    exact hn he.symm

/-- Cluster registration: the Lawson topology is nonempty. -/
theorem reg_lambda_nonempty {A : ORDERS_2.RelStr.{u}} :
    WAYBEL19.lambda A ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨T, hA, hT, hL⟩ := WAYBEL19.exists_Lawson_TopAugmentation (R := A)
  rw [WAYBEL19.def4 hA hT hL]
  exact mem_ne hT.1

/-- Cluster registration: the Scott topology of a nonempty space is a complete nontrivial poset. -/
theorem reg_Scott_sigma_complete {S : WAYBEL_9.TopRelStr.{u}}
    (hn : S.carrier ≠ (∅ : TarskiSet.{u})) :
    LATTICE3.isCompletePoset (YELLOW_1.InclPoset (WAYBEL11.sigma S.toRelStr)) ∧
      ¬ STRUCT_0.isTrivial (YELLOW_1.InclPoset (WAYBEL11.sigma S.toRelStr)).toOneSorted := by
  exact topology_props (YELLOW_6.ConvergenceSpace_isTopSpace (S := S.toOneSorted)
    (C := WAYBEL11.ScottConvergence S.toRelStr) hn) hn

/-- Cluster registration: the Scott and Lawson topologies of a Lawson space are complete and nontrivial. -/
theorem reg_Lawson_sigma_lambda_complete {N : WAYBEL_9.TopRelStr.{u}}
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : PRE_TOPC.isTopSpace N.toTopStruct)
    (hL : WAYBEL19.isLawson N) :
    (LATTICE3.isCompletePoset (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr)) ∧
      ¬ STRUCT_0.isTrivial (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr)).toOneSorted) ∧
    (LATTICE3.isCompletePoset (YELLOW_1.InclPoset (WAYBEL19.lambda N.toRelStr)) ∧
      ¬ STRUCT_0.isTrivial (YELLOW_1.InclPoset (WAYBEL19.lambda N.toRelStr)).toOneSorted) := by
  refine ⟨reg_Scott_sigma_complete hn, ?_⟩
  rw [WAYBEL19.def4 (YELLOW_9.th44 N) hN hL]
  exact topology_props hN hn

theorem th8 {T : ORDERS_2.RelStr.{u}} :
    WAYBEL11.sigma T ⊆ WAYBEL19.lawsonBasis T := by
  intro s hs
  have hsub : s ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp
    ((YELLOW_6.ConvergenceSpace T.toOneSorted (WAYBEL11.ScottConvergence T)).topology_family s hs)
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hsub,
    s, ∅, hs, (fun z hz => False.elim (not_mem_empty z hz)), FINSET_1.empty_isFinite, ?_⟩
  apply TARSKI.th1
  intro z
  rw [XBOOLE_0.def5]
  constructor
  · intro hz
    refine ⟨hz, ?_⟩
    intro hu
    obtain ⟨y, _, _, hy⟩ := ((AXIOMS.sep_iff _ _ _).mp hu).2
    exact not_mem_empty y hy
  · exact fun h => h.1

theorem th9 {N : WAYBEL_9.TopRelStr.{u}}
    (hN : PRE_TOPC.isTopSpace N.toTopStruct) (hL : WAYBEL19.isLawson N) :
    WAYBEL19.lambda N.toRelStr = N.topology :=
  WAYBEL19.def4 (YELLOW_9.th44 N) hN hL

theorem th10 {N : WAYBEL_9.TopRelStr.{u}}
    (hN : PRE_TOPC.isTopSpace N.toTopStruct) (hL : WAYBEL19.isLawson N) :
    WAYBEL11.sigma N.toRelStr ⊆ WAYBEL19.lambda N.toRelStr := by
  intro s hs
  rw [th9 hN hL]
  exact hL.2.1 s ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hs))

theorem th11 {M N : ORDERS_2.RelStr.{u}} (h : M = N) :
    WAYBEL19.lambda M = WAYBEL19.lambda N := by rw [h]

theorem th12 {N : WAYBEL_9.TopRelStr.{u}} {X : TarskiSet.{u}}
    (hN : PRE_TOPC.isTopSpace N.toTopStruct) (hL : WAYBEL19.isLawson N) :
    X ∈ WAYBEL19.lambda N.toRelStr ↔ PRE_TOPC.isOpen N.toTopStruct X := by
  rw [th9 hN hL]
  rfl

/-- Cluster registration: a one-element reflexive topological space is Scott. -/
theorem reg_oneElement_Scott {T : WAYBEL_9.TopRelStr.{u}} {x0 : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T.toTopStruct) (h1 : T.carrier = TARSKI.singleton x0) :
    WAYBEL11.isScott T := by
  intro S hS
  constructor
  · intro _
    constructor
    · intro D hD hn _ hsup
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hn
      have hd0 : d = x0 := (TARSKI.def1 _ _).mp (h1 ▸ hD d hd)
      have hs0 : YELLOW_0.sup D T.toRelStr = x0 := (TARSKI.def1 _ _).mp (h1 ▸ hS _ hsup)
      exact (XBOOLE_0.th3 _ _).mpr ⟨d, hd, (hd0.trans hs0.symm) ▸ hsup⟩
    · intro x y hx hy hxS _
      have he : x = y := ((TARSKI.def1 _ _).mp (h1 ▸ hx)).trans
        ((TARSKI.def1 _ _).mp (h1 ▸ hy)).symm
      exact he ▸ hxS
  · intro _
    change S ∈ T.topology
    rw [(YELLOW_9.th9 hT h1).1]
    exact (ZFMISC_1.def1 _ _).mpr hS

/-- Cluster registration: a trivial complete topological lattice is Lawson. -/
theorem reg_trivial_Lawson {T : WAYBEL_9.TopRelStr.{u}}
    (hT : WAYBEL_9.isTopLattice T) (hn : T.carrier ≠ (∅ : TarskiSet.{u}))
    (htr : STRUCT_0.isTrivial T.toOneSorted) : WAYBEL19.isLawson T := by
  obtain ⟨e, he⟩ := XBOOLE_0.th7 hn
  have h1 : T.carrier = TARSKI.singleton e := by
    apply TARSKI.th1
    intro x
    rw [TARSKI.def1]
    exact ⟨fun hx => htr x e hx he, fun hx => hx ▸ he⟩
  let K := WAYBEL19.omega T.toRelStr ∪ WAYBEL11.sigma T.toRelStr
  have hK : K ⊆ ZFMISC_1.bool T.carrier := by
    intro U hU
    rcases (XBOOLE_0.def3 _ _ U).mp hU with h | h
    · exact ((AXIOMS.sep_iff _ _ _).mp h).1
    · exact (YELLOW_6.ConvergenceSpace T.toOneSorted (WAYBEL11.ScottConvergence T.toRelStr)).topology_family U h
  let F := CANTOR_1.FinMeetCl T.carrier K
  have hF : F ⊆ ZFMISC_1.bool T.carrier := fun U hU => ((AXIOMS.sep_iff _ _ _).mp hU).1
  have hcar : T.carrier ∈ F := CANTOR_1.def3.mpr
    ⟨∅, (fun z hz => False.elim (not_mem_empty z hz)),
      (fun z hz => False.elim (not_mem_empty z hz)), FINSET_1.empty_isFinite,
      (SETFAM_1.def9_empty _).symm⟩
  apply (YELLOW_9.th23 hT.2 hK).mpr
  refine ⟨hF, ?_, ?_⟩
  · intro U hU
    change U ∈ T.topology
    rw [(YELLOW_9.th9 hT.2 h1).1]
    exact hF U hU
  · intro O hO
    have hOs : O ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family O hO)
    by_cases hOn : O = (∅ : TarskiSet.{u})
    · apply (CANTOR_1.def1 hF).mpr
      refine ⟨∅, (fun z hz => False.elim (not_mem_empty z hz)),
        (fun z hz => False.elim (not_mem_empty z hz)), ?_⟩
      rw [hOn]
      apply TARSKI.th1
      intro z
      constructor
      · intro hz; exact False.elim (not_mem_empty z hz)
      · intro hz
        obtain ⟨_, _, h⟩ := (TARSKI.def4 _ _).mp hz
        exact False.elim (not_mem_empty _ h)
    · obtain ⟨x, hx⟩ := XBOOLE_0.th7 hOn
      have hOC : O = T.carrier := by
        apply TARSKI.th1
        intro z
        exact ⟨hOs z, fun hz => (htr x z (hOs x hx) hz) ▸ hx⟩
      rw [hOC]
      exact CANTOR_1.th1 hF _ hcar

private theorem exists_trivial_continuous_complete :
    ∃ L : ORDERS_2.RelStr.{u}, L.carrier ≠ (∅ : TarskiSet.{u}) ∧
      STRUCT_0.isTrivial L.toOneSorted ∧ WAYBEL_0.isLATTICE L ∧
      LATTICE3.isCompletePoset L ∧ WAYBEL_3.isContinuous L ∧ YELLOW_0.isLowerBounded L := by
  obtain ⟨L, hne, h1, hL⟩ := WAYBEL_2.reg_strict_1element_LATTICE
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
  exact ⟨L, hne, h1, hL, hc,
    WAYBEL_3.reg_continuous_of_approx ⟨hL.2.1, hL.2.2⟩ hlb hup
      (WAYBEL_3.reg_1element_approx h1 hne hL.2.2.1), hlb⟩

/-- Cluster registration: there exists a continuous lower-bounded meet-continuous complete Scott lattice. -/
theorem reg_exists_continuous_meetContinuous_Scott :
    ∃ T : WAYBEL_9.TopRelStr.{u},
      T.carrier ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_9.isTopLattice T ∧
      LATTICE3.isCompletePoset T.toRelStr ∧ WAYBEL_3.isContinuous T.toRelStr ∧
      YELLOW_0.isLowerBounded T.toRelStr ∧ WAYBEL_2.isMeetContinuous T.toRelStr ∧
      WAYBEL11.isScott T := by
  obtain ⟨L, hn, _, hl, hc, hcont, hlb⟩ := exists_trivial_continuous_complete
  exact ⟨WAYBEL26.scottAug L, hn, ⟨hl, WAYBEL11.th16 (T := L)⟩, hc, hcont, hlb,
    WAYBEL_4.th38 hl hcont, WAYBEL26.scottAug_isScott L⟩

/-- Cluster registration: there exists a continuous compact Hausdorff complete Lawson lattice. -/
theorem reg_exists_continuous_compact_Hausdorff_Lawson :
    ∃ T : WAYBEL_9.TopRelStr.{u},
      T.carrier ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_9.isTopLattice T ∧
      LATTICE3.isCompletePoset T.toRelStr ∧ WAYBEL_3.isContinuous T.toRelStr ∧
      COMPTS_1.isCompact T.toTopStruct ∧ PRE_TOPC.isT2 T.toTopStruct ∧
      WAYBEL19.isLawson T := by
  obtain ⟨L, hn, htr, hl, hc, hcont, _⟩ := exists_trivial_continuous_complete
  obtain ⟨T, hA, hT, hLaw⟩ := WAYBEL19.exists_Lawson_TopAugmentation (R := L)
  have hcar : T.carrier = L.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hA
  have hTn : T.carrier ≠ (∅ : TarskiSet.{u}) := hcar.symm ▸ hn
  refine ⟨T, hTn, ⟨hA.symm ▸ hl, hT⟩, hA.symm ▸ hc, hA.symm ▸ hcont, ?_, ?_, hLaw⟩
  · intro F hF hcov _
    obtain ⟨e, he⟩ := XBOOLE_0.th7 hTn
    obtain ⟨U, heU, hUF⟩ := (TARSKI.def4 _ _).mp (hcov e he)
    refine ⟨TARSKI.singleton U, ?_, ?_, ?_, FINSET_1.singleton_isFinite U⟩
    · intro V hV
      rw [(TARSKI.def1 _ _).mp hV]
      exact hF U hUF
    · intro V hV
      rw [(TARSKI.def1 _ _).mp hV]
      exact hUF
    · intro x hx
      have hxe : x = e := htr x e (hcar ▸ hx) (hcar ▸ he)
      exact (TARSKI.def4 _ _).mpr ⟨U, hxe.symm ▸ heU, (TARSKI.def1 _ _).mpr rfl⟩
  · intro p q hp hq hpq
    have mem : ∀ x, PRE_TOPC.isPoint x T.toOneSorted → x ∈ T.carrier := by
      intro x hx
      rcases hx with ⟨h, _⟩ | ⟨_, h⟩
      · obtain ⟨e, he⟩ := XBOOLE_0.th7 hTn
        exact False.elim (h ⟨e, he⟩)
      · exact h
    exact False.elim (hpq (htr p q (hcar ▸ mem p hp) (hcar ▸ mem q hq)))

/-- WAYBEL30 scheme EmptySch. -/
theorem EmptySch (A : WAYBEL_9.TopRelStr.{u}) (F : TarskiSet.{u} → TarskiSet.{u})
    (B : TarskiSet.{u}) :
    AXIOMS.sep B (fun a => ∃ w, w ∈ A.carrier ∧ w ∈ (∅ : TarskiSet.{u}) ∧ a = F w) =
      (∅ : TarskiSet.{u}) ∧
    ∀ S : TarskiSet.{u},
      (∀ a, a ∈ S ↔ ∃ w, w ∈ A.carrier ∧ w ∈ (∅ : TarskiSet.{u}) ∧ a = F w) →
        S = (∅ : TarskiSet.{u}) := by
  have h : ∀ S : TarskiSet.{u},
      (∀ a, a ∈ S → ∃ w, w ∈ A.carrier ∧ w ∈ (∅ : TarskiSet.{u}) ∧ a = F w) →
        S = (∅ : TarskiSet.{u}) := by
    intro S hS
    apply TARSKI.th1
    intro a
    constructor
    · intro ha
      obtain ⟨w, _, hw, _⟩ := hS a ha
      exact False.elim (not_mem_empty w hw)
    · intro ha
      exact False.elim (not_mem_empty a ha)
  exact ⟨h _ (fun a ha => ((AXIOMS.sep_iff _ _ _).mp ha).2),
    fun S hS => h S (fun a ha => (hS a).mp ha)⟩

theorem th13 {N : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hN : WAYBEL_0.isLATTICE N) (hmc : WAYBEL_2.isMeetContinuous N)
    (hA : WAYBEL11.hasPropertyS N A) :
    WAYBEL11.hasPropertyS N (WAYBEL_0.uparrow N A) := by
  intro D hD hn hd hs
  have hP := hN.2.2
  obtain ⟨a, haN, has, haA⟩ := ((AXIOMS.sep_iff _ _ _).mp hs).2
  let E := YELLOW_4.subsetMeet N (TARSKI.singleton a) D
  have hE : ∀ z, z ∈ E ↔ ∃ d, d ∈ N.carrier ∧ d ∈ D ∧ z = LATTICE3.posetMeet N a d := by
    intro z
    change z ∈ YELLOW_4.subsetMeet N (TARSKI.singleton a) D ↔ _
    rw [YELLOW_4.th42 haN, AXIOMS.sep_iff]
    constructor
    · exact fun h => h.2
    · rintro ⟨d, hdN, hdD, rfl⟩
      exact ⟨(LATTICE3.posetMeet_spec hN.1 haN hdN).1, d, hdN, hdD, rfl⟩
  have hEn : E ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hn
    exact mem_ne ((hE _).mpr ⟨d, hD d hdD, hdD, rfl⟩)
  have hEd : WAYBEL_0.isDirected N E :=
    YELLOW_4.subsetMeet_directed hP.2.1 hN.1 (WAYBEL_0.th5 hP.1 haN).1 hd
  have heq : a = YELLOW_0.sup E N :=
    (WAYBEL_2.th52 hN hmc.1).mp hmc a D haN hD hn hd has
  obtain ⟨y, hyE, hy⟩ := hA E (YELLOW_4.subsetMeet_sub _ _ _) hEn hEd (heq ▸ haA)
  obtain ⟨d, hdN, hdD, hyd⟩ := (hE y).mp hyE
  have hm := LATTICE3.posetMeet_spec hN.1 haN hdN
  have hyN : y ∈ N.carrier := YELLOW_4.subsetMeet_sub _ _ _ y hyE
  have hyA : y ∈ A := hy y hyE (hP.1 y hyN)
  refine ⟨d, hdD, ?_⟩
  intro x hxD hdx
  have hxN := hD x hxD
  have hyd' : ORDERS_2.le N y d := hyd.symm ▸ hm.2.2.1
  exact (AXIOMS.sep_iff _ _ _).mpr
    ⟨hxN, y, hyN, hP.2.1 y d x hyN hdN hxN hyd' hdx, hyA⟩

/-- Cluster registration: the upper set generated by a property-(S) set has property (S). -/
theorem reg_uparrow_propertyS {N : ORDERS_2.RelStr.{u}} {A : TarskiSet.{u}}
    (hN : WAYBEL_0.isLATTICE N) (hmc : WAYBEL_2.isMeetContinuous N)
    (hA : WAYBEL11.hasPropertyS N A) :
    WAYBEL11.hasPropertyS N (WAYBEL_0.uparrow N A) :=
  th13 hN hmc hA

/-- Common hypotheses for a meet-continuous Lawson lattice and its Scott augmentation. -/
def isMeetContinuousLawsonPair (N S : WAYBEL_9.TopRelStr.{u}) : Prop :=
  CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier) ∧
  N.carrier ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_9.isTopLattice N ∧
  LATTICE3.isCompletePoset N.toRelStr ∧ WAYBEL_2.isMeetContinuous N.toRelStr ∧
  WAYBEL19.isLawson N ∧ YELLOW_9.isTopAugmentation N.toRelStr S ∧ WAYBEL11.isScott S

private theorem pair_scott_topology {N S : WAYBEL_9.TopRelStr.{u}}
    (h : isMeetContinuousLawsonPair N S) :
    WAYBEL11.sigma S.toRelStr = S.topology := by
  obtain ⟨hEx, hn, hN, hc, _, _, hS, hSs⟩ := h
  have hSN : S.toRelStr = N.toRelStr := hS
  have hcar : S.carrier = N.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hSN
  exact WAYBEL14.th23 (hcar.symm ▸ hEx) (hcar.symm ▸ hn)
    (hSN.symm ▸ hN.1.2.2) (hSN.symm ▸ hc) hSs

theorem th14 {N S : WAYBEL_9.TopRelStr.{u}} {A : TarskiSet.{u}}
    (h : isMeetContinuousLawsonPair N S) (hA : A ⊆ N.carrier)
    (hAl : A ∈ WAYBEL19.lambda N.toRelStr) :
    WAYBEL_0.uparrow N.toRelStr A ∈ WAYBEL11.sigma S.toRelStr := by
  have hsig := pair_scott_topology h
  obtain ⟨hEx, hn, hN, hc, hmc, hLaw, hS, hSs⟩ := h
  have hSN : S.toRelStr = N.toRelStr := hS
  have hp := WAYBEL19.th36 hEx hn hN.2 hN.1 hc hLaw hA ((th12 hN.2 hLaw).mp hAl)
  have hu := th13 hN.1 hmc hp
  rw [hsig]
  apply (WAYBEL11.th15 hSs ?_).mpr
  · rw [hSN]
    refine ⟨(WAYBEL_0.th24 _ _).mpr ?_, hu⟩
    intro z hz
    obtain ⟨hzN, y, hyN, hyz, hy⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    obtain ⟨_, a, haN, hay, haA⟩ := (AXIOMS.sep_iff _ _ _).mp hy
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨hzN, a, haN, hN.1.2.2.2.1 a y z haN hyN hzN hay hyz, haA⟩
  · have hcar : S.carrier = N.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hSN
    rw [hcar]
    exact WAYBEL_0.uparrow_sub _ _

theorem th15 {N S : WAYBEL_9.TopRelStr.{u}} {A J : TarskiSet.{u}}
    (h : isMeetContinuousLawsonPair N S) (hA : A ⊆ N.carrier)
    (hAJ : A = J) (hAo : PRE_TOPC.isOpen N.toTopStruct A) :
    PRE_TOPC.isOpen S.toTopStruct (WAYBEL_0.uparrow S.toRelStr J) := by
  have hsig := pair_scott_topology h
  have hAl : A ∈ WAYBEL19.lambda N.toRelStr :=
    (th12 h.2.2.1.2 h.2.2.2.2.2.1).mpr hAo
  have hu := th14 h hA hAl
  rw [hsig] at hu
  have hSN : S.toRelStr = N.toRelStr := h.2.2.2.2.2.2.1
  rw [hSN, ← hAJ]
  exact hu

private theorem pair_open_transfer {N S : WAYBEL_9.TopRelStr.{u}} {A : TarskiSet.{u}}
    (h : isMeetContinuousLawsonPair N S) (hA : PRE_TOPC.isOpen S.toTopStruct A) :
    PRE_TOPC.isOpen N.toTopStruct A := by
  obtain ⟨hEx, hn, hN, hc, _, hLaw, hS, hSs⟩ := h
  have hSN : S.toRelStr = N.toRelStr := hS
  have hcar : S.carrier = N.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hSN
  exact WAYBEL19.th37 (hcar.symm ▸ hEx) (hcar.symm ▸ hn) (hSN.symm ▸ hN.1)
    (hSN.symm ▸ hc) hSs hN.2 hSN.symm hLaw hA

theorem th16 {N S : WAYBEL_9.TopRelStr.{u}} {x y J : TarskiSet.{u}}
    (h : isMeetContinuousLawsonPair N S) (hx : x ∈ S.carrier) (hxy : x = y)
    (hJ : YELLOW_8.isBasisAt N.toTopStruct y J) :
    YELLOW_8.isBasisAt S.toTopStruct x
      (AXIOMS.sep (ZFMISC_1.bool S.carrier)
        (fun K => ∃ A, A ⊆ N.carrier ∧ A ∈ J ∧ K = WAYBEL_0.uparrow N.toRelStr A)) := by
  subst y
  have hSN : S.toRelStr = N.toRelStr := h.2.2.2.2.2.2.1
  have hcar : S.carrier = N.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hSN
  have hP := h.2.2.1.1.2.2
  let K := AXIOMS.sep (ZFMISC_1.bool S.carrier)
    (fun K => ∃ A, A ⊆ N.carrier ∧ A ∈ J ∧ K = WAYBEL_0.uparrow N.toRelStr A)
  have hK : K ⊆ ZFMISC_1.bool S.carrier := fun U hU => ((AXIOMS.sep_iff _ _ _).mp hU).1
  have hmem : ∀ U, U ∈ K ↔ ∃ A, A ⊆ N.carrier ∧ A ∈ J ∧ U = WAYBEL_0.uparrow N.toRelStr A := by
    intro U
    constructor
    · exact fun hu => ((AXIOMS.sep_iff _ _ _).mp hu).2
    · rintro ⟨A, hA, hAJ, rfl⟩
      refine (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr ?_, A, hA, hAJ, rfl⟩
      rw [hcar]
      exact WAYBEL_0.uparrow_sub _ _
  have hxN : x ∈ N.carrier := hcar ▸ hx
  refine ⟨hK, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨A, hA, hAJ, rfl⟩ := (hmem U).mp hU
    have ho := th15 h hA rfl (YELLOW_8.th12 hJ hAJ).1
    rwa [hSN] at ho
  · apply (SETFAM_1.th43 hK (hcar.symm ▸ hxN)).mpr
    intro U hU
    obtain ⟨A, hA, hAJ, rfl⟩ := (hmem U).mp hU
    exact (WAYBEL_0.th16 hP.1 hA).2 x (YELLOW_8.th12 hJ hAJ).2
  · intro U hU hUo hxU
    have hUN : U ⊆ N.carrier := hcar ▸ hU
    have hupper : WAYBEL_0.isUpper N.toRelStr U := by
      have := ((h.2.2.2.2.2.2.2 U hU).mp hUo).2
      rwa [hSN] at this
    obtain ⟨V, hVJ, hVU⟩ := hJ.2.2.2 U hUN (pair_open_transfer h hUo) hxU
    have hVN : V ⊆ N.carrier := (ZFMISC_1.def1 _ _).mp (hJ.1 V hVJ)
    refine ⟨WAYBEL_0.uparrow N.toRelStr V, (hmem _).mpr ⟨V, hVN, hVJ, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨hzN, a, haN, haz, haV⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    exact hupper a z haN hzN (hVU a haV) haz

theorem th17 {N S : WAYBEL_9.TopRelStr.{u}} {X Y : TarskiSet.{u}}
    (h : isMeetContinuousLawsonPair N S) (hX : X ⊆ N.carrier)
    (hXu : WAYBEL_0.isUpper N.toRelStr X) (hXY : X = Y) :
    TOPS_1.Int N.toTopStruct X = TOPS_1.Int S.toTopStruct Y := by
  subst Y
  have hSN : S.toRelStr = N.toRelStr := h.2.2.2.2.2.2.1
  have hcar : S.carrier = N.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hSN
  have hNt := h.2.2.1.2
  have hP := h.2.2.1.1.2.2
  have hSt : PRE_TOPC.isTopSpace S.toTopStruct := by
    have hs : PRE_TOPC.isTopSpace (WAYBEL26.scottAug S.toRelStr).toTopStruct :=
      WAYBEL11.th16 (T := S.toRelStr)
    have he : S.topology = (WAYBEL26.scottAug S.toRelStr).topology := by
      apply TARSKI.th1
      intro U
      constructor
      · intro hu
        have hsub : U ⊆ S.carrier := (ZFMISC_1.def1 _ _).mp (S.topology_family U hu)
        exact ((WAYBEL26.scottAug_isScott S.toRelStr) U hsub).mpr
          ((h.2.2.2.2.2.2.2 U hsub).mp hu)
      · intro hu
        have hsub : U ⊆ S.carrier :=
          (ZFMISC_1.def1 _ _).mp ((WAYBEL26.scottAug S.toRelStr).topology_family U hu)
        exact (h.2.2.2.2.2.2.2 U hsub).mpr
          (((WAYBEL26.scottAug_isScott S.toRelStr) U hsub).mp hu)
    unfold PRE_TOPC.isTopSpace at hs ⊢
    change S.carrier ∈ S.topology ∧ _
    rw [he]
    exact hs
  let I := TOPS_1.Int N.toTopStruct X
  have hIN : I ⊆ N.carrier := TOPS_1.Int_isSubset _ _
  have hIX : I ⊆ X := TOPS_1.th16 hX
  have hUI : WAYBEL_0.uparrow N.toRelStr I ⊆ X := by
    intro z hz
    obtain ⟨hzN, a, haN, haz, haI⟩ := (AXIOMS.sep_iff _ _ _).mp hz
    exact hXu a z haN hzN (hIX a haI) haz
  have hUopen := th15 h hIN rfl (TOPS_1.Int_isOpen hNt X)
  rw [hSN] at hUopen
  have hUS : WAYBEL_0.uparrow N.toRelStr I ⊆ S.carrier := by
    rw [hcar]; exact WAYBEL_0.uparrow_sub _ _
  apply TARSKI.th1
  intro z
  constructor
  · intro hz
    exact TOPS_1.th24 hSt hUS hUopen hUI z ((WAYBEL_0.th16 hP.1 hIN).2 z hz)
  · intro hz
    have hJS : TOPS_1.Int S.toTopStruct X ⊆ S.carrier := TOPS_1.Int_isSubset _ _
    have hJN : TOPS_1.Int S.toTopStruct X ⊆ N.carrier := hcar ▸ hJS
    exact TOPS_1.th24 hNt hJN
      (pair_open_transfer h (TOPS_1.Int_isOpen hSt X))
      (TOPS_1.th16 (hcar.symm ▸ hX)) z hz

private theorem mem_compl {T : STRUCT_0.OneSorted.{u}} {A x : TarskiSet.{u}} :
    x ∈ PRE_TOPC.compl T A ↔ x ∈ T.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff T.carrier A x

theorem th18 {N S : WAYBEL_9.TopRelStr.{u}} {X Y : TarskiSet.{u}}
    (h : isMeetContinuousLawsonPair N S) (hX : X ⊆ N.carrier)
    (hXl : WAYBEL_0.isLower N.toRelStr X)
    (hXY : X = Y) :
    PRE_TOPC.Cl N.toTopStruct X = PRE_TOPC.Cl S.toTopStruct Y := by
  subst Y
  have hSN : S.toRelStr = N.toRelStr := h.2.2.2.2.2.2.1
  have hcar : S.carrier = N.carrier := congrArg (fun R : ORDERS_2.RelStr.{u} => R.carrier) hSN
  let Xc := PRE_TOPC.compl N.toOneSorted X
  have hXc : Xc ⊆ N.carrier := fun z hz => (mem_compl.mp hz).1
  have hXcu : WAYBEL_0.isUpper N.toRelStr Xc := by
    intro a b ha hb haX hab
    refine mem_compl.mpr ⟨hb, ?_⟩
    intro hbX
    exact (mem_compl.mp haX).2 (hXl b a hb ha hbX hab)
  have hcomp : Xc = PRE_TOPC.compl S.toOneSorted X := by
    apply TARSKI.th1
    intro z
    change z ∈ PRE_TOPC.compl N.toOneSorted X ↔ _
    rw [mem_compl, mem_compl]
    change (z ∈ N.carrier ∧ z ∉ X) ↔ (z ∈ S.carrier ∧ z ∉ X)
    rw [hcar]
  have hi := th17 h hXc hXcu hcomp
  have hNcl : PRE_TOPC.Cl N.toTopStruct X ⊆ N.carrier := PRE_TOPC.Cl_isSubset _ _
  have hScl : PRE_TOPC.Cl S.toTopStruct X ⊆ S.carrier := PRE_TOPC.Cl_isSubset _ _
  calc
    PRE_TOPC.Cl N.toTopStruct X =
        PRE_TOPC.compl N.toOneSorted (TOPS_1.Int N.toTopStruct Xc) := by
      unfold TOPS_1.Int
      change PRE_TOPC.Cl N.toTopStruct X = PRE_TOPC.compl N.toOneSorted
        (PRE_TOPC.compl N.toOneSorted (PRE_TOPC.Cl N.toTopStruct
          (PRE_TOPC.compl N.toOneSorted (PRE_TOPC.compl N.toOneSorted X))))
      rw [PRE_TOPC.th3 hX, PRE_TOPC.th3 hNcl]
    _ = PRE_TOPC.compl S.toOneSorted
        (TOPS_1.Int S.toTopStruct (PRE_TOPC.compl S.toOneSorted X)) := by
      rw [hi]
      apply TARSKI.th1
      intro z
      rw [mem_compl, mem_compl]
      change (z ∈ N.carrier ∧ _) ↔ (z ∈ S.carrier ∧ _)
      rw [hcar]
    _ = PRE_TOPC.Cl S.toTopStruct X := by
      unfold TOPS_1.Int
      rw [PRE_TOPC.th3 (show STRUCT_0.isSubset X S.toOneSorted from fun z hz => hcar.symm ▸ hX z hz),
        PRE_TOPC.th3 hScl]

private theorem prod_lattice {M N : ORDERS_2.RelStr.{u}}
    (hM : WAYBEL_0.isLATTICE M) (hN : WAYBEL_0.isLATTICE N) :
    WAYBEL_0.isLATTICE (YELLOW_3.prodRelStr M N) :=
  ⟨YELLOW_3.prodRelStr_withInfima hM.1 hN.1,
   YELLOW_3.prodRelStr_withSuprema hM.2.1 hN.2.1,
   YELLOW_3.prodRelStr_reflexive hM.2.2.1 hN.2.2.1,
   YELLOW_3.prodRelStr_transitive hM.2.2.2.1 hN.2.2.2.1,
   YELLOW_3.prodRelStr_antisymmetric hM.2.2.2.2 hN.2.2.2.2⟩

private theorem carrier_eq {R : ORDERS_2.RelStr.{u}} {T : WAYBEL_9.TopRelStr.{u}}
    (h : YELLOW_9.isTopAugmentation R T) : T.carrier = R.carrier :=
  congrArg (fun Q : ORDERS_2.RelStr.{u} => Q.carrier) h

theorem th19 {M N : ORDERS_2.RelStr.{u}} {LM LN : WAYBEL_9.TopRelStr.{u}}
    (hMn : M.carrier ≠ (∅ : TarskiSet.{u})) (hNn : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hM : WAYBEL_0.isLATTICE M) (hN : WAYBEL_0.isLATTICE N)
    (hMc : LATTICE3.isCompletePoset M) (hNc : LATTICE3.isCompletePoset N)
    (hExM : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf M.carrier))
    (hExN : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S N).carrier))
    (hLM : YELLOW_9.isTopAugmentation M LM) (hLMt : PRE_TOPC.isTopSpace LM.toTopStruct)
    (hLMl : WAYBEL19.isLawson LM)
    (hLN : YELLOW_9.isTopAugmentation N LN) (hLNt : PRE_TOPC.isTopSpace LN.toTopStruct)
    (hLNl : WAYBEL19.isLawson LN)
    (hcont : WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma N))) :
    (BORSUK_1.prodTop LM.toTopStruct LN.toTopStruct).topology =
      WAYBEL19.lambda (YELLOW_3.prodRelStr M N) := by
  let P := YELLOW_3.prodRelStr M N
  have hPn : P.carrier ≠ (∅ : TarskiSet.{u}) := YELLOW_3.prodRelStr_nonempty hMn hNn
  have hPl : WAYBEL_0.isLATTICE P := prod_lattice hM hN
  have hPc : LATTICE3.isCompletePoset P :=
    YELLOW_3.prodRelStr_complete hMn hNn hMc hNc hM.2.2.2.2 hN.2.2.2.2
  obtain ⟨lM, hlM, hlMt, hlMl⟩ := WAYBEL19.th1 M hMn
  obtain ⟨lN, hlN, hlNt, hlNl⟩ := WAYBEL19.th1 N hNn
  obtain ⟨LP, hLP, hLPt, hLPl⟩ := WAYBEL19.exists_Lawson_TopAugmentation (R := P)
  let SM := WAYBEL29.Sigma M
  let SN := WAYBEL29.Sigma N
  let SP := WAYBEL29.Sigma P
  have hSMt : PRE_TOPC.isTopSpace SM.toTopStruct := WAYBEL11.th16 (T := M)
  have hSNt : PRE_TOPC.isTopSpace SN.toTopStruct := WAYBEL11.th16 (T := N)
  have hRM := (WAYBEL19.th29 hExM hMn hM hMc hlMt hlM hlMl (S := WAYBEL26.scottAug M) rfl
    (WAYBEL26.scottAug_isScott M) hLMt hLM).mp hLMl
  have hRN := (WAYBEL19.th29 hExN hNn hN hNc hlNt hlN hlNl (S := WAYBEL26.scottAug N) rfl
    (WAYBEL26.scottAug_isScott N) hLNt hLN).mp hLNl
  have hSM : SM.toTopStruct.carrier = lM.toTopStruct.carrier := (carrier_eq hlM).symm
  have hSN : SN.toTopStruct.carrier = lN.toTopStruct.carrier := (carrier_eq hlN).symm
  have hlow := WAYBEL19.th15 hMn hNn hM.2.2 hN.2.2
    (YELLOW_0.complete_isBounded hMc).1 (YELLOW_0.complete_isBounded hNc).1
    hlMt hlNt hlM hlN hlMl hlNl
  have hsig := (WAYBEL29.th30 hN hNc hExN hExP).mp hcont M hM hMc
  have hSPe : SP.topology = WAYBEL11.sigma P :=
    YELLOW_9.th51 (hExP M hM hMc) hPn hPl.2.2 hPc rfl (WAYBEL26.scottAug_isScott P)
  have hLPe : LP.topology = WAYBEL19.lambda P := (WAYBEL19.def4 hLP hLPt hLPl).symm
  obtain ⟨lP, hlP, hlPt, hlPl⟩ := WAYBEL19.th1 P hPn
  have hRP := (WAYBEL19.th29 (hExP M hM hMc) hPn hPl hPc hlPt hlP hlPl (S := WAYBEL26.scottAug P) rfl
    (WAYBEL26.scottAug_isScott P) hLPt hLP).mp hLPl
  have hlPe : lP.topology = WAYBEL19.omega P := (WAYBEL19.def2 hlP hlPt hlPl).symm
  have hRef : YELLOW_9.isRefinement
      (BORSUK_1.prodTop SM.toTopStruct SN.toTopStruct)
      (BORSUK_1.prodTop lM.toTopStruct lN.toTopStruct) LP.toTopStruct := by
    refine ⟨hLPt, ?_, ?_⟩
    · have h1 : (BORSUK_1.prodTop SM.toTopStruct SN.toTopStruct).carrier = P.carrier := rfl
      have h2 : (BORSUK_1.prodTop lM.toTopStruct lN.toTopStruct).carrier = P.carrier := by
        change ZFMISC_1.product lM.carrier lN.carrier = ZFMISC_1.product M.carrier N.carrier
        rw [carrier_eq hlM, carrier_eq hlN]
      rw [h1, h2]
      change LP.carrier = P.carrier ∪ P.carrier
      rw [carrier_eq hLP]
      exact TARSKI.th1 fun z => by rw [XBOOLE_0.def3]; exact ⟨Or.inl, fun h => h.elim id id⟩
    · have hp := hRP.2.2
      change CANTOR_1.isPrebasis LP.toTopStruct (SP.topology ∪ lP.topology) at hp
      change CANTOR_1.isPrebasis LP.toTopStruct
        ((BORSUK_1.prodTop SM.toTopStruct SN.toTopStruct).topology ∪
          (BORSUK_1.prodTop lM.toTopStruct lN.toTopStruct).topology)
      rw [← hsig, ← hlow, ← hSPe, ← hlPe]
      exact hp
  have he := YELLOW12.th49 hSMt hlMt hSNt hlNt hSM hSN hRef hRM hRN
  exact he.2.trans hLPe

private theorem top_ext {A B : PRE_TOPC.TopStruct.{u}}
    (hc : A.carrier = B.carrier) (ht : A.topology = B.topology) : A = B := by
  cases A with
  | mk ao atp am =>
    cases B with
    | mk bo btp bm =>
      cases ao
      cases bo
      cases hc
      cases ht
      rfl

theorem th20 {M N : ORDERS_2.RelStr.{u}} {P Q R : WAYBEL_9.TopRelStr.{u}}
    (hMn : M.carrier ≠ (∅ : TarskiSet.{u})) (hNn : N.carrier ≠ (∅ : TarskiSet.{u}))
    (hM : WAYBEL_0.isLATTICE M) (hN : WAYBEL_0.isLATTICE N)
    (hMc : LATTICE3.isCompletePoset M) (hNc : LATTICE3.isCompletePoset N)
    (hExM : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf M.carrier))
    (hExN : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S N).carrier))
    (hP : YELLOW_9.isTopAugmentation (YELLOW_3.prodRelStr M N) P)
    (hPt : PRE_TOPC.isTopSpace P.toTopStruct) (hPl : WAYBEL19.isLawson P)
    (hQ : YELLOW_9.isTopAugmentation M Q) (hQt : PRE_TOPC.isTopSpace Q.toTopStruct)
    (hQl : WAYBEL19.isLawson Q)
    (hR : YELLOW_9.isTopAugmentation N R) (hRt : PRE_TOPC.isTopSpace R.toTopStruct)
    (hRl : WAYBEL19.isLawson R)
    (hcont : WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma N))) :
    P.toTopStruct = BORSUK_1.prodTop Q.toTopStruct R.toTopStruct := by
  apply top_ext
  · change P.carrier = ZFMISC_1.product Q.carrier R.carrier
    rw [carrier_eq hP, carrier_eq hQ, carrier_eq hR]
    rfl
  · exact (WAYBEL19.def4 hP hPt hPl).symm.trans
      (th19 hMn hNn hM hN hMc hNc hExM hExN hExP hQ hQt hQl hR hRt hRl hcont).symm

/-- A nonempty complete meet-continuous Lawson topological lattice. -/
def isMeetContinuousLawsonLattice (N : WAYBEL_9.TopRelStr.{u}) : Prop :=
  CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier) ∧
  N.carrier ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_9.isTopLattice N ∧
  LATTICE3.isCompletePoset N.toRelStr ∧ WAYBEL_2.isMeetContinuous N.toRelStr ∧
  WAYBEL19.isLawson N

theorem th21 {N : WAYBEL_9.TopRelStr.{u}} {x : TarskiSet.{u}}
    (h : isMeetContinuousLawsonLattice N) (hx : x ∈ N.carrier) :
    PRE_TOPC.isContinuous N.toTopStruct N.toTopStruct (WAYBEL_1.meetMap N.toRelStr x) := by
  obtain ⟨hEx, hn, hN, hc, hmc, hl⟩ := h
  exact (WAYBEL21.th45 hEx hEx hn hn hN.2 hN.2 hN.1 hN.1 hc hc hl hl
    (WAYBEL_1.meetMap_isFunctionOf hN.1.1 hx) (YELLOW13.th12 (N := N.toRelStr) hn hN.1.2.2 hc hx)).mpr
    ⟨WAYBEL_2.reg_meetMap_directed_sups_preserving ⟨hN.1.1, hN.1.2.2⟩ hmc hx,
      fun _ hX hXn => YELLOW13.th11 (N := N.toRelStr) hn hN.1.2.2 hc hx hX hXn⟩

/-- Cluster registration: meeting with a fixed element is continuous in the Lawson topology. -/
theorem reg_meetMap_continuous {N : WAYBEL_9.TopRelStr.{u}} {x : TarskiSet.{u}}
    (h : isMeetContinuousLawsonLattice N) (hx : x ∈ N.carrier) :
    PRE_TOPC.isContinuous N.toTopStruct N.toTopStruct (WAYBEL_1.meetMap N.toRelStr x) :=
  th21 h hx

theorem th22 {N : WAYBEL_9.TopRelStr.{u}}
    (h : isMeetContinuousLawsonLattice N)
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S N.toRelStr).carrier))
    (hcont : WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr))) :
    YELLOW13.isTopologicalSemilattice N := by
  obtain ⟨hEx, hn, hN, hc, hmc, hl⟩ := h
  let P := YELLOW_3.prodRelStr N.toRelStr N.toRelStr
  obtain ⟨NN, hNN, hNNt, hNNl⟩ := WAYBEL19.exists_Lawson_TopAugmentation (R := P)
  have heq := th20 hn hn hN.1 hN.1 hc hc hEx hEx hExP hNN hNNt hNNl
    (YELLOW_9.th44 N) hN.2 hl (YELLOW_9.th44 N) hN.2 hl hcont
  have hNN' : NN.toRelStr = P := hNN
  have hPl : WAYBEL_0.isLATTICE P := prod_lattice hN.1 hN.1
  have hPc : LATTICE3.isCompletePoset P :=
    YELLOW_3.prodRelStr_complete hn hn hc hc hN.1.2.2.2.2 hN.1.2.2.2.2
  have hPn : P.carrier ≠ (∅ : TarskiSet.{u}) := YELLOW_3.prodRelStr_nonempty hn hn
  have hsemi : WAYBEL_0.isSemilattice N.toRelStr := ⟨hN.1.1, hN.1.2.2⟩
  have hinf := YELLOW12.inf_op_isInfsPreserving hsemi hc
  have hdir := WAYBEL_2.reg_inf_op_directed_sups_preserving hsemi hmc
  have hf : FUNCT_2.isFunctionOf (WAYBEL_2.inf_op N.toRelStr) NN.carrier N.carrier := by
    rw [carrier_eq hNN]
    exact WAYBEL_2.inf_op_isFunctionOf hN.1.1
  have hinf' : WAYBEL_0.isInfsPreserving NN.toRelStr N.toRelStr (WAYBEL_2.inf_op N.toRelStr) :=
    hNN'.symm ▸ hinf
  have hdir' : WAYBEL_0.isDirectedSupsPreserving NN.toRelStr N.toRelStr
      (WAYBEL_2.inf_op N.toRelStr) := hNN'.symm ▸ hdir
  have hcNN := (WAYBEL21.th46
    (show CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf NN.carrier) from
      (carrier_eq hNN).symm ▸ hExP N.toRelStr hN.1 hc)
    hEx (show NN.carrier ≠ (∅ : TarskiSet.{u}) from (carrier_eq hNN).symm ▸ hPn) hn
    hNNt hN.2 (hNN'.symm ▸ hPl) hN.1 (hNN'.symm ▸ hPc) hc hNNl hl hf
    (WAYBEL21.th5 hf hinf')).mpr ⟨hinf', hdir'⟩
  exact YELLOW12.th36 heq rfl rfl hcNN

theorem lm3 {S T x1 x2 : TarskiSet.{u}} (h1 : x1 ∈ S) (h2 : x2 ∈ T) :
    FUNCT_1.apply (FUNCT_3.complex (FUNCT_3.pr2 S T) (FUNCT_3.pr1 S T))
      (TARSKI.pair x1 x2) = TARSKI.pair x2 x1 := by
  rw [FUNCT_3.th49 (FUNCT_3.pr2_dom S T) (FUNCT_3.pr1_dom S T)
    (ZFMISC_1.th87.mpr ⟨h1, h2⟩)]
  change TARSKI.pair (BINOP_1.apply2 (FUNCT_3.pr2 S T) x1 x2)
    (BINOP_1.apply2 (FUNCT_3.pr1 S T) x1 x2) = _
  rw [FUNCT_3.def5 h1 h2, FUNCT_3.def4 h1 h2]

theorem th23 {N : WAYBEL_9.TopRelStr.{u}}
    (h : isMeetContinuousLawsonLattice N)
    (hExP : ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
      CLASSES1.hasTarskiClass
        (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S N.toRelStr).carrier))
    (hcont : WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr))) :
    PRE_TOPC.isT2 N.toTopStruct ↔
      PRE_TOPC.isClosed (BORSUK_1.prodTop N.toTopStruct N.toTopStruct) N.InternalRel := by
  have hsemi := th22 h hExP hcont
  obtain ⟨_, hn, hN, _, _, _⟩ := h
  let PP := BORSUK_1.prodTop N.toTopStruct N.toTopStruct
  have hPP : PRE_TOPC.isTopSpace PP := BORSUK_1.prodTop_isTopSpace hN.2 hN.2
  have hPPn : PP.carrier ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_3.prodRelStr_nonempty (X := N.toRelStr) (Y := N.toRelStr) hn hn
  have hP := hN.1.2.2
  have hrel : N.InternalRel ⊆ PP.carrier := N.internalRel_rel
  have hdiag : RELAT_1.id N.carrier ⊆ PP.carrier := by
    intro p hp
    have := YELLOW12.th22 hP.1 p hp
    exact hrel p ((XBOOLE_0.def4 _ _ _).mp this).1
  rw [YELLOW12.th46 hN.2 hn]
  constructor
  · intro hD
    let f := FUNCT_3.complex (FUNCT_3.pr1 N.carrier N.carrier) (WAYBEL_2.inf_op N.toRelStr)
    have hpr := YELLOW12.th39 hN.2 hN.2 hn
    have hinf := WAYBEL_2.inf_op_isFunctionOf hN.1.1
    have hf := YELLOW12.th41 hPP hN.2 hN.2 hn hn hpr.1 hpr.2 hinf hsemi
    have hinfdom : RELAT_1.dom (WAYBEL_2.inf_op N.toRelStr) = PP.carrier := hinf.2.1 hn
    have hfdom : RELAT_1.dom f = PP.carrier := hf.1.2.1 hPPn
    have happ : ∀ x y, x ∈ N.carrier → y ∈ N.carrier →
        FUNCT_1.apply f (TARSKI.pair x y) =
          TARSKI.pair x (LATTICE3.posetMeet N.toRelStr x y) := by
      intro x y hx hy
      change FUNCT_1.apply (FUNCT_3.complex _ _) _ = _
      rw [FUNCT_3.th49 (FUNCT_3.pr1_dom N.carrier N.carrier) hinfdom
        (ZFMISC_1.th87.mpr ⟨hx, hy⟩), WAYBEL_2.inf_op_apply hN.1.1 hx hy]
      change TARSKI.pair (BINOP_1.apply2 (FUNCT_3.pr1 N.carrier N.carrier) x y) _ = _
      rw [FUNCT_3.def4 hx hy]
    have heq : N.InternalRel = RELAT_1.invimage f (RELAT_1.id N.carrier) := by
      apply TARSKI.th1
      intro p
      rw [FUNCT_1.def7 hf.1.1.1.2, hfdom]
      constructor
      · intro hp
        have hpP := hrel p hp
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpP
        refine ⟨hpP, ?_⟩
        rw [happ x y hx hy, RELAT_1.def10]
        exact ⟨hx, (YELLOW_0.th25 hP.2.2 hP.1 hN.1.1 hx hy).mpr hp⟩
      · rintro ⟨hpP, hpD⟩
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpP
        rw [happ x y hx hy, RELAT_1.def10] at hpD
        exact (YELLOW_0.th25 hP.2.2 hP.1 hN.1.1 hx hy).mp hpD.2
    change PRE_TOPC.isClosed PP N.InternalRel
    rw [heq]
    exact hf.2 _ hdiag hD
  · intro hclosed
    let g := FUNCT_3.complex (FUNCT_3.pr2 N.carrier N.carrier) (FUNCT_3.pr1 N.carrier N.carrier)
    have hg := YELLOW12.th42 hN.2 hN.2 hn hn
    have hgdom : RELAT_1.dom g = PP.carrier := (YELLOW12.th4 N.carrier N.carrier).1
    have hconv : RELAT_1.converse N.InternalRel = RELAT_1.invimage g N.InternalRel := by
      apply TARSKI.th1
      intro p
      rw [FUNCT_1.def7 hg.1.1.1.2, hgdom]
      constructor
      · intro hp
        have hsub : RELAT_1.converse N.InternalRel ⊆ PP.carrier := by
          intro q hq
          obtain ⟨x, y, rfl⟩ := RELAT_1.converse_isRelation N.InternalRel q hq
          have hyx := hrel _ ((RELAT_1.def7 _ _ _).mp hq)
          obtain ⟨hy, hx⟩ := ZFMISC_1.th87.mp hyx
          exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
        have hpP := hsub p hp
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpP
        refine ⟨hpP, ?_⟩
        change FUNCT_1.apply (FUNCT_3.complex _ _) _ ∈ N.InternalRel
        rw [lm3 hx hy]
        exact (RELAT_1.def7 _ _ _).mp hp
      · rintro ⟨hpP, hpR⟩
        obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpP
        change FUNCT_1.apply (FUNCT_3.complex _ _) _ ∈ N.InternalRel at hpR
        rw [lm3 hx hy] at hpR
        exact (RELAT_1.def7 _ _ _).mpr hpR
    have hconvClosed : PRE_TOPC.isClosed PP (RELAT_1.converse N.InternalRel) := by
      rw [hconv]
      exact hg.2 _ hrel hclosed
    have heq : RELAT_1.id N.carrier = N.InternalRel ∩ RELAT_1.converse N.InternalRel :=
      TARSKI.th1 fun p => ⟨YELLOW12.th22 hP.1 p, YELLOW12.th23 hP.2.2 p⟩
    change PRE_TOPC.isClosed PP (RELAT_1.id N.carrier)
    rw [heq]
    exact TOPS_1.th8 hPP hclosed hconvClosed

/-- WAYBEL30:def 1 — X^0, the elements for which every directed set with supremum above them meets X. -/
noncomputable def directedKernel (N : ORDERS_2.RelStr.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep N.carrier (fun u =>
    ∀ D, D ⊆ N.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected N D →
      ORDERS_2.le N u (YELLOW_0.sup D N) → XBOOLE_0.meets X D)

theorem def1 (N : ORDERS_2.RelStr.{u}) (X u : TarskiSet.{u}) :
    u ∈ directedKernel N X ↔ u ∈ N.carrier ∧
      ∀ D, D ⊆ N.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected N D →
        ORDERS_2.le N u (YELLOW_0.sup D N) → XBOOLE_0.meets X D :=
  AXIOMS.sep_iff _ _ _

theorem directedKernel_sub (N : ORDERS_2.RelStr.{u}) (X : TarskiSet.{u}) :
    directedKernel N X ⊆ N.carrier :=
  fun u hu => ((def1 N X u).mp hu).1

/-- Cluster registration: the directed kernel of the empty set is empty. -/
theorem reg_directedKernel_empty {N : ORDERS_2.RelStr.{u}} {X : TarskiSet.{u}}
    (hr : ORDERS_2.isReflexive N) (ha : ORDERS_2.isAntisymmetric N)
    (hX : X = (∅ : TarskiSet.{u})) : directedKernel N X = (∅ : TarskiSet.{u}) := by
  apply TARSKI.th1
  intro u
  constructor
  · intro hu
    obtain ⟨huN, hall⟩ := (def1 N X u).mp hu
    have hsing : TARSKI.singleton u ⊆ N.carrier :=
      fun z hz => ((TARSKI.def1 u z).mp hz).symm ▸ huN
    have hs : TARSKI.singleton u ≠ (∅ : TarskiSet.{u}) :=
      mem_ne ((TARSKI.def1 u u).mpr rfl)
    obtain ⟨z, hzX, _⟩ := (XBOOLE_0.th3 _ _).mp
      (hall _ hsing hs (WAYBEL_0.th5 hr huN).1
        (by rw [(YELLOW_0.th39 hr ha huN).1]; exact hr u huN))
    rw [hX] at hzX
    exact False.elim (not_mem_empty z hzX)
  · intro hu
    exact False.elim (not_mem_empty u hu)

theorem th24 {N : ORDERS_2.RelStr.{u}} {A J : TarskiSet.{u}} (hAJ : A ⊆ J) :
    directedKernel N A ⊆ directedKernel N J := by
  intro u hu
  obtain ⟨huN, hall⟩ := (def1 N A u).mp hu
  refine (def1 N J u).mpr ⟨huN, ?_⟩
  intro D hD hn hd hle
  obtain ⟨z, hzA, hzD⟩ := (XBOOLE_0.th3 _ _).mp (hall D hD hn hd hle)
  exact (XBOOLE_0.th3 _ _).mpr ⟨z, hAJ z hzA, hzD⟩

theorem th25 {N : ORDERS_2.RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ N.carrier) :
    directedKernel N (WAYBEL_0.uparrowPt N x) = WAYBEL_3.wayabove N x := by
  apply TARSKI.th1
  intro u
  rw [def1]
  unfold WAYBEL_3.wayabove
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hu, hall⟩
    refine ⟨hu, ?_⟩
    intro D hD hn hd hle
    obtain ⟨d, hdx, hdD⟩ := (XBOOLE_0.th3 _ _).mp (hall D hD hn hd hle)
    exact ⟨d, hD d hdD, hdD, (WAYBEL_0.th18 hx (hD d hdD)).mp hdx⟩
  · rintro ⟨hu, hall⟩
    refine ⟨hu, ?_⟩
    intro D hD hn hd hle
    obtain ⟨d, hdN, hdD, hxd⟩ := hall D hD hn hd hle
    exact (XBOOLE_0.th3 _ _).mpr ⟨d, (WAYBEL_0.th18 hx hdN).mpr hxd, hdD⟩

private theorem le_right {N : ORDERS_2.RelStr.{u}} {a b : TarskiSet.{u}}
    (h : ORDERS_2.le N a b) : b ∈ N.carrier :=
  ((ZFMISC_1.th87 (x := a) (y := b)).mp (N.internalRel_rel _ h)).2

theorem th26 {N : WAYBEL_9.TopRelStr.{u}} {X : TarskiSet.{u}}
    (hNt : PRE_TOPC.isTopSpace N.toTopStruct)
    (hN : WAYBEL11.isScott N) (hX : X ⊆ N.carrier) :
    TOPS_1.Int N.toTopStruct X ⊆ directedKernel N.toRelStr X := by
  intro x hx
  have hIN : TOPS_1.Int N.toTopStruct X ⊆ N.carrier := TOPS_1.Int_isSubset _ _
  obtain ⟨hin, hup⟩ := (hN _ hIN).mp (TOPS_1.Int_isOpen hNt X)
  refine (def1 _ _ _).mpr ⟨hIN x hx, ?_⟩
  intro D hD hn hd hle
  obtain ⟨d, hdD, hdI⟩ := (XBOOLE_0.th3 _ _).mp
    (hin D hD hn hd (hup x _ (hIN x hx) (le_right hle) hx hle))
  exact (XBOOLE_0.th3 _ _).mpr ⟨d, TOPS_1.th16 hX d hdI, hdD⟩

theorem th27 {N : ORDERS_2.RelStr.{u}} {X Y : TarskiSet.{u}} :
    directedKernel N X ∪ directedKernel N Y ⊆ directedKernel N (X ∪ Y) := by
  intro u hu
  rcases (XBOOLE_0.def3 _ _ _).mp hu with h | h
  · exact th24 (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)) u h
  · exact th24 (fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)) u h

theorem th28 {N : ORDERS_2.RelStr.{u}} {X Y : TarskiSet.{u}}
    (hN : WAYBEL_0.isLATTICE N) (hmc : WAYBEL_2.isMeetContinuous N)
    (hX : WAYBEL_0.isUpper N X) (hY : WAYBEL_0.isUpper N Y) :
    directedKernel N X ∪ directedKernel N Y = directedKernel N (X ∪ Y) := by
  apply TARSKI.th1
  intro s
  refine ⟨th27 s, ?_⟩
  intro hs
  apply Classical.byContradiction
  intro hnot
  obtain ⟨hsN, hall⟩ := (def1 N (X ∪ Y) s).mp hs
  have hsX : s ∉ directedKernel N X :=
    fun h => hnot ((XBOOLE_0.def3 _ _ _).mpr (Or.inl h))
  have hsY : s ∉ directedKernel N Y :=
    fun h => hnot ((XBOOLE_0.def3 _ _ _).mpr (Or.inr h))
  have witness : ∀ Z, s ∉ directedKernel N Z →
      ∃ D, D ⊆ N.carrier ∧ D ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected N D ∧
        ORDERS_2.le N s (YELLOW_0.sup D N) ∧ ¬ XBOOLE_0.meets Z D := by
    intro Z hZ
    apply Classical.byContradiction
    intro hnone
    apply hZ
    refine (def1 N Z s).mpr ⟨hsN, ?_⟩
    intro D hD hn hd hle
    exact Classical.byContradiction fun hm => hnone ⟨D, hD, hn, hd, hle, hm⟩
  obtain ⟨D, hD, hDn, hDd, hsD, hXD⟩ := witness X hsX
  obtain ⟨E, hE, hEn, hEd, hsE, hYE⟩ := witness Y hsY
  let M := YELLOW_4.subsetMeet N D E
  have hM : M ⊆ N.carrier := YELLOW_4.subsetMeet_sub _ _ _
  have hMn : M ≠ (∅ : TarskiSet.{u}) := YELLOW_4.subsetMeet_nonempty hN.1 hD hE hDn hEn
  have hMd : WAYBEL_0.isDirected N M := YELLOW_4.subsetMeet_directed hN.2.2.2.1 hN.1 hDd hEd
  have hsM : ORDERS_2.le N s (YELLOW_0.sup M N) := by
    change ORDERS_2.le N s (YELLOW_0.sup (YELLOW_4.subsetMeet N D E) N)
    rw [← (WAYBEL_2.th51 hN hmc.1).mp hmc D E hD hE hDn hEn hDd hEd]
    exact (LATTICE3.posetMeet_spec hN.1 (le_right hsD) (le_right hsE)).2.2.2 s hsN hsD hsE
  obtain ⟨z, hzXY, hzM⟩ := (XBOOLE_0.th3 _ _).mp (hall M hM hMn hMd hsM)
  obtain ⟨a, b, ha, hb, haD, hbE, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hN.1).mp hzM
  have hm := LATTICE3.posetMeet_spec hN.1 ha hb
  rcases (XBOOLE_0.def3 _ _ _).mp hzXY with hzX | hzY
  · exact hXD ((XBOOLE_0.th3 _ _).mpr ⟨a, hX _ a hm.1 ha hzX hm.2.1, haD⟩)
  · exact hYE ((XBOOLE_0.th3 _ _).mpr ⟨b, hY _ b hm.1 hb hzY hm.2.2.1, hbE⟩)

theorem th29 {S : WAYBEL_9.TopRelStr.{u}} {F : TarskiSet.{u}}
    (hSt : PRE_TOPC.isTopSpace S.toTopStruct) (hS : WAYBEL_0.isLATTICE S.toRelStr)
    (hmc : WAYBEL_2.isMeetContinuous S.toRelStr) (hSc : WAYBEL11.isScott S)
    (hF : F ⊆ S.carrier) (hFin : FINSET_1.isFinite F) :
    TOPS_1.Int S.toTopStruct (WAYBEL_0.uparrow S.toRelStr F) ⊆
      TARSKI.union (AXIOMS.sep (ZFMISC_1.bool S.carrier)
        (fun U => ∃ x, x ∈ S.carrier ∧ x ∈ F ∧ U = WAYBEL_3.wayabove S.toRelStr x)) := by
  let L := S.toRelStr
  have hP := hS.2.2
  have ind : ∀ J, J ⊆ F → ∀ u, u ∈ directedKernel L (WAYBEL_0.uparrow L J) →
      ∃ x, x ∈ F ∧ u ∈ WAYBEL_3.wayabove L x := by
    intro J hJ
    refine FINSET_1.sch_Finite (A := J)
      (fun K => K ⊆ F → ∀ u, u ∈ directedKernel L (WAYBEL_0.uparrow L K) →
        ∃ x, x ∈ F ∧ u ∈ WAYBEL_3.wayabove L x)
      ?_ ?_ ?_ hJ
    · exact FINSET_1.subset_isFinite hJ hFin
    · intro _ u hu
      have he : WAYBEL_0.uparrow L (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.th1
        intro z
        constructor
        · intro hz
          obtain ⟨_, y, _, _, hy⟩ := (AXIOMS.sep_iff _ _ _).mp hz
          exact False.elim (not_mem_empty y hy)
        · intro hz; exact False.elim (not_mem_empty z hz)
      rw [he, reg_directedKernel_empty hP.1 hP.2.2 rfl] at hu
      exact False.elim (not_mem_empty u hu)
    · intro b K _ _ ih hsub u hu
      have hKF : K ⊆ F := fun z hz => hsub z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
      have hbF : b ∈ F := hsub b ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
      have hbL : b ∈ L.carrier := hF b hbF
      have he : WAYBEL_0.uparrow L (K ∪ TARSKI.singleton b) =
          WAYBEL_0.uparrow L K ∪ WAYBEL_0.uparrowPt L b := by
        apply TARSKI.th1
        intro z
        unfold WAYBEL_0.uparrowPt WAYBEL_0.uparrow
        rw [XBOOLE_0.def3, AXIOMS.sep_iff, AXIOMS.sep_iff, AXIOMS.sep_iff]
        constructor
        · rintro ⟨hz, y, hyL, hyz, hy⟩
          rcases (XBOOLE_0.def3 _ _ _).mp hy with h | h
          · exact Or.inl ⟨hz, y, hyL, hyz, h⟩
          · exact Or.inr ⟨hz, y, hyL, hyz, h⟩
        · rintro (⟨hz, y, hyL, hyz, hy⟩ | ⟨hz, y, hyL, hyz, hy⟩)
          · exact ⟨hz, y, hyL, hyz, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)⟩
          · exact ⟨hz, y, hyL, hyz, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hy)⟩
      rw [he] at hu
      unfold WAYBEL_0.uparrowPt at hu
      rw [← th28 hS hmc (WAYBEL_0.uparrow_isUpper hP.2.1 K)
        (WAYBEL_0.uparrow_isUpper hP.2.1 (TARSKI.singleton b))] at hu
      rcases (XBOOLE_0.def3 _ _ _).mp hu with h | h
      · exact ih hKF u h
      · exact ⟨b, hbF, (th25 hbL) ▸ h⟩
  intro u hu
  have hk := th26 hSt hSc (WAYBEL_0.uparrow_sub L F) u hu
  obtain ⟨x, hxF, hux⟩ := ind F (fun _ h => h) u hk
  refine (TARSKI.def4 _ _).mpr ⟨WAYBEL_3.wayabove L x, hux, ?_⟩
  exact (AXIOMS.sep_iff _ _ _).mpr
    ⟨(ZFMISC_1.def1 _ _).mpr (fun z hz => ((AXIOMS.sep_iff _ _ _).mp hz).1),
      x, hF x hxF, hxF, rfl⟩

theorem th30 {N : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_9.isTopLattice N)
    (hc : LATTICE3.isCompletePoset N.toRelStr) (hl : WAYBEL19.isLawson N) :
    WAYBEL_3.isContinuous N.toRelStr ↔
      WAYBEL_2.isMeetContinuous N.toRelStr ∧ PRE_TOPC.isT2 N.toTopStruct := by
  constructor
  · intro hcont
    exact ⟨WAYBEL_4.th38 hN.1 hcont,
      WAYBEL19.Lawson_isHausdorff hEx hn hN.2 hN.1 hc hcont hl⟩
  · rintro ⟨hmc, hT2⟩
    let L := N.toRelStr
    let S := WAYBEL29.Sigma L
    have hP : ORDERS_2.isPoset L := hN.1.2.2
    have hup : WAYBEL_0.isUpComplete L :=
      (WAYBEL_0.th75 hP.1 hP.2.2).mpr fun D _ _ _ => (YELLOW_0.th17 hc hP.2.2 D).1
    have hwb : ∀ x, x ∈ L.carrier →
        WAYBEL_3.waybelow L x ≠ (∅ : TarskiSet.{u}) ∧
          WAYBEL_0.isDirected L (WAYBEL_3.waybelow L x) :=
      fun x hx => ⟨WAYBEL_3.reg_waybelow_nonempty hP.2.2 (YELLOW_0.complete_isBounded hc).1 x,
        WAYBEL_3.reg_waybelow_directed hP (Or.inl hN.1.2.1) hx⟩
    have hSs : WAYBEL11.isScott S := WAYBEL26.scottAug_isScott L
    have hSt : PRE_TOPC.isTopSpace S.toTopStruct := WAYBEL11.th16 (T := L)
    have hpair : isMeetContinuousLawsonPair N S := ⟨hEx, hn, hN, hc, hmc, hl, rfl, hSs⟩
    have hsig : WAYBEL11.sigma L = S.topology := pair_scott_topology hpair
    refine ⟨hwb, hup, (WAYBEL_3.th24 ⟨hN.1.1, hP⟩ hup hwb).mpr ?_⟩
    intro x y hx hy hxy
    let m := LATTICE3.posetMeet L x y
    have hm := LATTICE3.posetMeet_spec hN.1.1 hx hy
    have hmN : m ∈ L.carrier := hm.1
    have hne : x ≠ m := fun he => hxy ((YELLOW_0.th25 hP.2.2 hP.1 hN.1.1 hx hy).mp he)
    have point : ∀ z, z ∈ N.carrier → PRE_TOPC.isPoint z N.toOneSorted := by
      intro z hz
      exact Or.inr ⟨fun he => he ⟨z, hz⟩, hz⟩
    obtain ⟨W, V, hWN, hVN, hWo, hVo, hxW, hmV, hWV⟩ :=
      hT2 x m (point x hx) (point m hmN) hne
    have hbasis := WAYBEL19.th32 hEx hn hN.2 hN.1 hc hl
    have hmUnion : m ∈ TARSKI.union (AXIOMS.sep (ZFMISC_1.bool N.carrier)
        (fun G => G ∈ WAYBEL19.lawsonBasis L ∧ G ⊆ V)) := by
      rw [← YELLOW_8.th9 hbasis hVo]
      exact hmV
    obtain ⟨K, hmK, hK⟩ := (TARSKI.def4 _ _).mp hmUnion
    obtain ⟨_, hKB, hKV⟩ := (AXIOMS.sep_iff _ _ _).mp hK
    obtain ⟨_, U, F, hU, hF, hFin, hKe⟩ := (AXIOMS.sep_iff _ _ _).mp hKB
    have hUS : PRE_TOPC.isOpen S.toTopStruct U := by
      change U ∈ S.topology
      rw [← hsig]
      exact hU
    have hUN : U ⊆ N.carrier := (ZFMISC_1.def1 _ _).mp (S.topology_family U hUS)
    have hUupper : WAYBEL_0.isUpper L U := ((hSs U hUN).mp hUS).2
    have hmU : m ∈ U := ((XBOOLE_0.def5 _ _ _).mp (hKe ▸ hmK)).1
    have hmF : m ∉ WAYBEL_0.uparrow L F := ((XBOOLE_0.def5 _ _ _).mp (hKe ▸ hmK)).2
    have hxU : x ∈ U := hUupper m x hmN hx hmU hm.2.1
    let W1 := W ∩ U
    have hW1N : W1 ⊆ N.carrier := fun z hz => hWN z ((XBOOLE_0.def4 _ _ _).mp hz).1
    have hUNo : PRE_TOPC.isOpen N.toTopStruct U := pair_open_transfer hpair hUS
    have hW1o : PRE_TOPC.isOpen N.toTopStruct W1 := hN.2.2.2 W U hWN hUN hWo hUNo
    have hW1F : W1 ⊆ WAYBEL_0.uparrow L F := by
      intro z hz
      obtain ⟨hzW, hzU⟩ := (XBOOLE_0.def4 _ _ _).mp hz
      apply Classical.byContradiction
      intro hzF
      have hzK : z ∈ K := hKe.symm ▸ (XBOOLE_0.def5 _ _ _).mpr ⟨hzU, hzF⟩
      have hzI : z ∈ W ∩ V := (XBOOLE_0.def4 _ _ _).mpr ⟨hzW, hKV z hzK⟩
      rw [show W ∩ V = (∅ : TarskiSet.{u}) from hWV] at hzI
      exact not_mem_empty z hzI
    have hupW : WAYBEL_0.uparrow L W1 ⊆ WAYBEL_0.uparrow L F := by
      intro z hz
      obtain ⟨hzN, a, haN, haz, haW⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      obtain ⟨_, b, hbN, hba, hbF⟩ := (AXIOMS.sep_iff _ _ _).mp (hW1F a haW)
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨hzN, b, hbN, hP.2.1 b a z hbN haN hzN hba haz, hbF⟩
    have hopen := th15 hpair hW1N rfl hW1o
    have hxW1 : x ∈ W1 := (XBOOLE_0.def4 _ _ _).mpr ⟨hxW, hxU⟩
    have hxup : x ∈ WAYBEL_0.uparrow L W1 := (WAYBEL_0.th16 hP.1 hW1N).2 x hxW1
    have hxInt : x ∈ TOPS_1.Int S.toTopStruct (WAYBEL_0.uparrow S.toRelStr F) :=
      TOPS_1.th24 hSt (WAYBEL_0.uparrow_sub L W1) hopen hupW x hxup
    obtain ⟨A, hxA, hA⟩ := (TARSKI.def4 _ _).mp
      (th29 hSt hN.1 hmc hSs hF hFin x hxInt)
    obtain ⟨_, u, huN, huF, hAu⟩ := (AXIOMS.sep_iff _ _ _).mp hA
    have hux : WAYBEL_3.isWayBelow L u x := (WAYBEL_3.th8 hx).mp (hAu ▸ hxA)
    refine ⟨u, huN, hux, ?_⟩
    intro huy
    have huxle : ORDERS_2.le L u x := WAYBEL_3.th1 hP.1 hP.2.2 hx hux
    have hum : ORDERS_2.le L u m := hm.2.2.2 u huN huxle huy
    exact hmF ((AXIOMS.sep_iff _ _ _).mpr ⟨hmN, u, huN, hum, huF⟩)

/-- Cluster registration: a continuous complete Lawson lattice is Hausdorff. -/
theorem reg_continuous_Lawson_Hausdorff {N : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_9.isTopLattice N)
    (hc : LATTICE3.isCompletePoset N.toRelStr) (hl : WAYBEL19.isLawson N)
    (hcont : WAYBEL_3.isContinuous N.toRelStr) : PRE_TOPC.isT2 N.toTopStruct :=
  ((th30 hEx hn hN hc hl).mp hcont).2

/-- Cluster registration: a meet-continuous Hausdorff complete Lawson lattice is continuous. -/
theorem reg_meetContinuous_Lawson_Hausdorff_continuous {N : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_9.isTopLattice N)
    (hc : LATTICE3.isCompletePoset N.toRelStr) (hl : WAYBEL19.isLawson N)
    (hmc : WAYBEL_2.isMeetContinuous N.toRelStr) (hT2 : PRE_TOPC.isT2 N.toTopStruct) :
    WAYBEL_3.isContinuous N.toRelStr :=
  (th30 hEx hn hN hc hl).mpr ⟨hmc, hT2⟩

/-- WAYBEL30:def 2 — every point has a neighborhood basis consisting of meet-inheriting subsets. -/
def isWithSmallSemilattices (N : WAYBEL_9.TopRelStr.{u}) : Prop :=
  ∀ x, x ∈ N.carrier → ∃ J, YELLOW13.isLocalBasis N.toTopStruct x J ∧
    ∀ A, A ⊆ N.carrier → A ∈ J →
      YELLOW_0.isMeetInheriting N.toRelStr (YELLOW_0.subrelstr N.toRelStr A)

/-- WAYBEL30:def 3 — every point has a neighborhood basis consisting of compact meet-inheriting subsets. -/
def isWithCompactSemilattices (N : WAYBEL_9.TopRelStr.{u}) : Prop :=
  ∀ x, x ∈ N.carrier → ∃ J, YELLOW13.isLocalBasis N.toTopStruct x J ∧
    ∀ A, A ⊆ N.carrier → A ∈ J →
      YELLOW_0.isMeetInheriting N.toRelStr (YELLOW_0.subrelstr N.toRelStr A) ∧
        COMPTS_1.isCompactSubset N.toTopStruct A

/-- WAYBEL30:def 4 — every point has an open neighborhood basis consisting of meet-inheriting subsets. -/
def isWithOpenSemilattices (N : WAYBEL_9.TopRelStr.{u}) : Prop :=
  ∀ x, x ∈ N.carrier → ∃ J, YELLOW_8.isBasisAt N.toTopStruct x J ∧
    ∀ A, A ⊆ N.carrier → A ∈ J →
      YELLOW_0.isMeetInheriting N.toRelStr (YELLOW_0.subrelstr N.toRelStr A)

/-- Cluster registration: open semilattice bases give small semilattice bases. -/
theorem reg_openSemilattices_small {N : WAYBEL_9.TopRelStr.{u}}
    (hN : PRE_TOPC.isTopSpace N.toTopStruct) (h : isWithOpenSemilattices N) :
    isWithSmallSemilattices N := by
  intro x hx
  obtain ⟨J, hJ, hall⟩ := h x hx
  exact ⟨J, YELLOW13.th23 hN hJ, hall⟩

/-- Cluster registration: compact semilattice bases give small semilattice bases. -/
theorem reg_compactSemilattices_small {N : WAYBEL_9.TopRelStr.{u}}
    (h : isWithCompactSemilattices N) : isWithSmallSemilattices N := by
  intro x hx
  obtain ⟨J, hJ, hall⟩ := h x hx
  exact ⟨J, hJ, fun A hA hAJ => (hall A hA hAJ).1⟩

private theorem whole_meetInheriting (N : ORDERS_2.RelStr.{u}) :
    YELLOW_0.isMeetInheriting N (YELLOW_0.subrelstr N N.carrier) :=
  fun _ _ _ _ hex => (YELLOW_0.def10 hex).1

/-- Cluster registration: an anti-discrete space has small and open semilattice bases. -/
theorem reg_antiDiscrete_semilattices {T : WAYBEL_9.TopRelStr.{u}}
    (hT : PRE_TOPC.isTopSpace T.toTopStruct) (hAD : TDLAT_3.isAntiDiscrete T.toTopStruct) :
    isWithSmallSemilattices T ∧ isWithOpenSemilattices T := by
  have ho : isWithOpenSemilattices T := by
    intro x hx
    refine ⟨TARSKI.singleton T.carrier, YELLOW13.th13 hAD hx, ?_⟩
    intro A _ hA
    rw [(TARSKI.def1 _ _).mp hA]
    exact whole_meetInheriting T.toRelStr
  exact ⟨reg_openSemilattices_small hT ho, ho⟩

/-- Cluster registration: a one-element topological space has compact semilattice bases. -/
theorem reg_oneElement_compactSemilattices {T : WAYBEL_9.TopRelStr.{u}} {x0 : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T.toTopStruct) (h1 : T.carrier = TARSKI.singleton x0) :
    isWithCompactSemilattices T := by
  have hAD : TDLAT_3.isAntiDiscrete T.toTopStruct := by
    change T.topology = TARSKI.upair (∅ : TarskiSet.{u}) T.carrier
    rw [(YELLOW_9.th9 hT h1).2]
    exact congrArg (TARSKI.upair (∅ : TarskiSet.{u})) h1.symm
  intro x hx
  refine ⟨TARSKI.singleton T.carrier, (YELLOW13.th21 hT hAD hx).1, ?_⟩
  intro A _ hA
  rw [(TARSKI.def1 _ _).mp hA]
  refine ⟨whole_meetInheriting T.toRelStr, ?_⟩
  intro F hF hcov _
  have hx0 : x0 ∈ T.carrier := h1.symm ▸ (TARSKI.def1 x0 x0).mpr rfl
  obtain ⟨U, hxU, hUF⟩ := (TARSKI.def4 _ _).mp (hcov x0 hx0)
  refine ⟨TARSKI.singleton U, ?_, ?_, ?_, FINSET_1.singleton_isFinite U⟩
  · intro V hV
    rw [(TARSKI.def1 _ _).mp hV]
    exact hF U hUF
  · intro V hV
    rw [(TARSKI.def1 _ _).mp hV]
    exact hUF
  · intro z hz
    have he : z = x0 := (TARSKI.def1 _ _).mp (h1 ▸ hz)
    exact (TARSKI.def4 _ _).mpr ⟨U, he.symm ▸ hxU, (TARSKI.def1 _ _).mpr rfl⟩

/-- Cluster registration: there exists a trivial lower topological lattice. -/
theorem reg_exists_trivial_lower_TopLattice :
    ∃ T : WAYBEL_9.TopRelStr.{u}, T.carrier ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_9.isTopLattice T ∧ STRUCT_0.isTrivial T.toOneSorted ∧ WAYBEL19.isLower T := by
  obtain ⟨L, hn, htr, hl, _, _, _⟩ := exists_trivial_continuous_complete
  obtain ⟨T, hA, hT, hlo⟩ := WAYBEL19.th1 L hn
  have hc := carrier_eq hA
  refine ⟨T, hc.symm ▸ hn, ⟨hA.symm ▸ hl, hT⟩, ?_, hlo⟩
  intro a b ha hb
  exact htr a b (hc ▸ ha) (hc ▸ hb)

private theorem closure_open_meets {T : PRE_TOPC.TopStruct.{u}} {A p O : TarskiSet.{u}}
    (hT : PRE_TOPC.isTopSpace T) (hA : A ⊆ T.carrier) (hp : p ∈ T.carrier)
    (hpA : p ∈ PRE_TOPC.Cl T A) (hO : O ⊆ T.carrier)
    (hOo : PRE_TOPC.isOpen T O) (hpO : p ∈ O) : ∃ z, z ∈ O ∧ z ∈ A :=
  (XBOOLE_0.th3 _ _).mp ((CONNSP_2.th27 hT hA hp).mp hpA O
    ⟨hO, (TOPS_1.th23 hT hO).1 hOo |>.symm ▸ hpO⟩)

theorem th31 {N : WAYBEL_9.TopRelStr.{u}} {C : TarskiSet.{u}}
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL19.isTopPoset N)
    (hI : LATTICE3.withInfima N.toRelStr) (hsemi : YELLOW13.isTopologicalSemilattice N)
    (hC : C ⊆ N.carrier)
    (hCm : YELLOW_0.isMeetInheriting N.toRelStr (YELLOW_0.subrelstr N.toRelStr C)) :
    YELLOW_0.isMeetInheriting N.toRelStr
      (YELLOW_0.subrelstr N.toRelStr (PRE_TOPC.Cl N.toTopStruct C)) := by
  intro x y hx hy _
  let L := N.toRelStr
  have hP : ORDERS_2.isPoset L := hN.2
  have hxN : x ∈ N.carrier := PRE_TOPC.Cl_isSubset _ _ x hx
  have hyN : y ∈ N.carrier := PRE_TOPC.Cl_isSubset _ _ y hy
  let m := LATTICE3.posetMeet L x y
  have hmN : m ∈ N.carrier := (LATTICE3.posetMeet_spec hI hxN hyN).1
  change YELLOW_0.inf (TARSKI.upair x y) L ∈ PRE_TOPC.Cl N.toTopStruct C
  rw [YELLOW_0.th40 hP.2.2 hI hxN hyN]
  apply (CONNSP_2.th27 hN.1 hC hmN).mpr
  intro V hV
  let O := TOPS_1.Int N.toTopStruct V
  have hON : O ⊆ N.carrier := TOPS_1.Int_isSubset _ _
  have hOo : PRE_TOPC.isOpen N.toTopStruct O := TOPS_1.Int_isOpen hN.1 V
  let PP := BORSUK_1.prodTop N.toTopStruct N.toTopStruct
  let f := WAYBEL_2.inf_op L
  have hf : FUNCT_2.isFunctionOf f PP.carrier N.carrier := WAYBEL_2.inf_op_isFunctionOf hI
  have hpre : PRE_TOPC.isOpen PP (RELAT_1.invimage f O) :=
    (TOPS_2.th43 hf (fun he => False.elim (hn he))).mp hsemi O hON hOo
  have hpresub : RELAT_1.invimage f O ⊆ PP.carrier := by
    intro p hp
    have hd := ((FUNCT_1.def7 hf.1.1.2).mp hp).1
    rwa [hf.2.1 hn] at hd
  obtain ⟨A, _, hAeq, hA⟩ := (BORSUK_1.th5 hN.1 hN.1 hpresub).mp hpre
  have hxy : TARSKI.pair x y ∈ RELAT_1.invimage f O := by
    apply (FUNCT_1.def7 hf.1.1.2).mpr
    refine ⟨?_, ?_⟩
    · rw [hf.2.1 hn]
      exact ZFMISC_1.th87.mpr ⟨hxN, hyN⟩
    · change FUNCT_1.apply (WAYBEL_2.inf_op L) (TARSKI.pair x y) ∈ O
      rw [WAYBEL_2.inf_op_apply hI hxN hyN]
      exact hV.2
  rw [hAeq] at hxy
  obtain ⟨K, hxyK, hKA⟩ := (TARSKI.def4 _ _).mp hxy
  obtain ⟨Ix, Iy, hIx, hIy, hKe, hIxo, hIyo⟩ := hA K hKA
  have hxy' : x ∈ Ix ∧ y ∈ Iy := ZFMISC_1.th87.mp (hKe ▸ hxyK)
  obtain ⟨a, haI, haC⟩ := closure_open_meets hN.1 hC hxN hx hIx hIxo hxy'.1
  obtain ⟨b, hbI, hbC⟩ := closure_open_meets hN.1 hC hyN hy hIy hIyo hxy'.2
  have haN := hIx a haI
  have hbN := hIy b hbI
  have hab : TARSKI.pair a b ∈ RELAT_1.invimage f O := by
    rw [hAeq]
    exact (TARSKI.def4 _ _).mpr ⟨K, hKe.symm ▸ ZFMISC_1.th87.mpr ⟨haI, hbI⟩, hKA⟩
  have hmeetO := ((FUNCT_1.def7 hf.1.1.2).mp hab).2
  change FUNCT_1.apply (WAYBEL_2.inf_op L) (TARSKI.pair a b) ∈ O at hmeetO
  rw [WAYBEL_2.inf_op_apply hI haN hbN] at hmeetO
  have hmeetC : LATTICE3.posetMeet L a b ∈ C := by
    rw [← YELLOW_0.th40 hP.2.2 hI haN hbN]
    exact hCm a b haC hbC ((YELLOW_0.th21 (L := L) hn hP.2.2).mp hI a b haN hbN)
  exact (XBOOLE_0.th3 _ _).mpr
    ⟨LATTICE3.posetMeet L a b, TOPS_1.th16 hV.1 _ hmeetO, hmeetC⟩

/-- Every point has a Scott neighborhood basis consisting of filters. -/
def hasFilterBasis (S : WAYBEL_9.TopRelStr.{u}) : Prop :=
  ∀ x, x ∈ S.carrier → ∃ J, YELLOW_8.isBasisAt S.toTopStruct x J ∧
    ∀ W, W ⊆ S.carrier → W ∈ J → WAYBEL_0.isFilter S.toRelStr W

theorem th32 {N S : WAYBEL_9.TopRelStr.{u}} (h : isMeetContinuousLawsonPair N S) :
    hasFilterBasis S ↔ isWithOpenSemilattices N := by
  have hSN : S.toRelStr = N.toRelStr := h.2.2.2.2.2.2.1
  have hcar : S.carrier = N.carrier := carrier_eq h.2.2.2.2.2.2.1
  have hsig := pair_scott_topology h
  obtain ⟨hEx, hn, hN, hc, hmc, hl, hS, hSs⟩ := h
  have hP := hN.1.2.2
  constructor
  · intro hF x hx
    let B := AXIOMS.sep (ZFMISC_1.bool N.carrier) (fun W =>
      ∃ U F, WAYBEL_0.isFilter N.toRelStr U ∧ F ⊆ N.carrier ∧ FINSET_1.isFinite F ∧
        W = U \ WAYBEL_0.uparrow N.toRelStr F ∧ x ∈ W ∧ PRE_TOPC.isOpen N.toTopStruct W)
    have hB : B ⊆ ZFMISC_1.bool N.carrier := fun W hW => ((AXIOMS.sep_iff _ _ _).mp hW).1
    have hbasis := WAYBEL19.th32 hEx hn hN.2 hN.1 hc hl
    refine ⟨B, ⟨hB, ?_, ?_, ?_⟩, ?_⟩
    · intro W hW
      obtain ⟨_, _, _, _, _, _, _, _, ho⟩ := (AXIOMS.sep_iff _ _ _).mp hW
      exact ho
    · apply (SETFAM_1.th43 hB hx).mpr
      intro W hW
      obtain ⟨_, _, _, _, _, _, _, hxW, _⟩ := (AXIOMS.sep_iff _ _ _).mp hW
      exact hxW
    · intro W _ hWo hxW
      have hxU : x ∈ TARSKI.union (AXIOMS.sep (ZFMISC_1.bool N.carrier)
          (fun G => G ∈ WAYBEL19.lawsonBasis N.toRelStr ∧ G ⊆ W)) := by
        rw [← YELLOW_8.th9 hbasis hWo]
        exact hxW
      obtain ⟨K, hxK, hK⟩ := (TARSKI.def4 _ _).mp hxU
      obtain ⟨_, hKB, hKW⟩ := (AXIOMS.sep_iff _ _ _).mp hK
      obtain ⟨_, V, F, hV, hFN, hFin, hKe⟩ := (AXIOMS.sep_iff _ _ _).mp hKB
      have hxV : x ∈ V := ((XBOOLE_0.def5 _ _ _).mp (hKe ▸ hxK)).1
      have hxF : x ∉ WAYBEL_0.uparrow N.toRelStr F :=
        ((XBOOLE_0.def5 _ _ _).mp (hKe ▸ hxK)).2
      have hVS : PRE_TOPC.isOpen S.toTopStruct V := by
        change V ∈ S.topology
        rw [← hsig, hSN]
        exact hV
      have hVsub : V ⊆ S.carrier := (ZFMISC_1.def1 _ _).mp (S.topology_family V hVS)
      obtain ⟨J, hJ, hJF⟩ := hF x (hcar.symm ▸ hx)
      obtain ⟨U, hUJ, hUV⟩ := hJ.2.2.2 V hVsub hVS hxV
      have hUS : U ⊆ S.carrier := (ZFMISC_1.def1 _ _).mp (hJ.1 U hUJ)
      have hUN : U ⊆ N.carrier := hcar ▸ hUS
      have hUo := YELLOW_8.th12 hJ hUJ
      have hUfilter : WAYBEL_0.isFilter N.toRelStr U := hSN ▸ hJF U hUS hUJ
      have hUsig : U ∈ WAYBEL11.sigma N.toRelStr := by
        rw [← hSN, hsig]
        exact hUo.1
      let W1 := U \ WAYBEL_0.uparrow N.toRelStr F
      have hW1sub : W1 ⊆ N.carrier := fun z hz => hUN z ((XBOOLE_0.def5 _ _ _).mp hz).1
      have hW1L : W1 ∈ WAYBEL19.lawsonBasis N.toRelStr :=
        (AXIOMS.sep_iff _ _ _).mpr
          ⟨(ZFMISC_1.def1 _ _).mpr hW1sub, U, F, hUsig, hFN, hFin, rfl⟩
      have hxW1 : x ∈ W1 := (XBOOLE_0.def5 _ _ _).mpr ⟨hUo.2, hxF⟩
      refine ⟨W1, (AXIOMS.sep_iff _ _ _).mpr
        ⟨(ZFMISC_1.def1 _ _).mpr hW1sub, U, F, hUfilter, hFN, hFin, rfl, hxW1,
          hbasis.2.1 W1 hW1L⟩, ?_⟩
      intro z hz
      obtain ⟨hzU, hzF⟩ := (XBOOLE_0.def5 _ _ _).mp hz
      apply hKW z
      rw [hKe]
      exact (XBOOLE_0.def5 _ _ _).mpr ⟨hUV z hzU, hzF⟩
    · intro W _ hW
      obtain ⟨_, U, F, hU, _, _, hWe, _, _⟩ := (AXIOMS.sep_iff _ _ _).mp hW
      intro a b ha hb _
      change a ∈ W at ha
      change b ∈ W at hb
      change YELLOW_0.inf (TARSKI.upair a b) N.toRelStr ∈ W
      rw [hWe] at ha hb ⊢
      obtain ⟨haU, haF⟩ := (XBOOLE_0.def5 _ _ _).mp ha
      obtain ⟨hbU, _⟩ := (XBOOLE_0.def5 _ _ _).mp hb
      have haN := hU.1 a haU
      have hbN := hU.1 b hbU
      rw [YELLOW_0.th40 hP.2.2 hN.1.1 haN hbN]
      let m := LATTICE3.posetMeet N.toRelStr a b
      have hm := LATTICE3.posetMeet_spec hN.1.1 haN hbN
      obtain ⟨z, hzN, hzU, hza, hzb⟩ := hU.2.2.2 a b haN hbN haU hbU
      have hzm : ORDERS_2.le N.toRelStr z m := hm.2.2.2 z hzN hza hzb
      apply (XBOOLE_0.def5 _ _ _).mpr
      refine ⟨hU.2.2.1 z m hzN hm.1 hzU hzm, ?_⟩
      intro hmF
      obtain ⟨_, c, hcN, hcm, hcF⟩ := (AXIOMS.sep_iff _ _ _).mp hmF
      exact haF ((AXIOMS.sep_iff _ _ _).mpr
        ⟨haN, c, hcN, hP.2.1 c m a hcN hm.1 haN hcm hm.2.1, hcF⟩)
  · intro hopen x hx
    have hxN : x ∈ N.carrier := hcar ▸ hx
    obtain ⟨J, hJ, hJm⟩ := hopen x hxN
    refine ⟨_, th16 ⟨hEx, hn, hN, hc, hmc, hl, hS, hSs⟩ hx rfl hJ, ?_⟩
    intro W _ hW
    obtain ⟨_, V, hVN, hVJ, hWV⟩ := (AXIOMS.sep_iff _ _ _).mp hW
    rw [hWV, hSN]
    have hxV : x ∈ V := (YELLOW_8.th12 hJ hVJ).2
    have hVup : V ⊆ WAYBEL_0.uparrow N.toRelStr V := (WAYBEL_0.th16 hP.1 hVN).2
    have hfilt := YELLOW12.th26 ⟨hN.1.1, hP⟩ hVN (hJm V hVN hVJ)
    refine ⟨WAYBEL_0.uparrow_sub _ _, mem_ne (hVup x hxV),
      WAYBEL_0.uparrow_isUpper hP.2.1 V, ?_⟩
    intro a b ha hb hau hbu
    obtain ⟨_, c, hcN, hca, hcV⟩ := (AXIOMS.sep_iff _ _ _).mp hau
    obtain ⟨_, d, hdN, hdb, hdV⟩ := (AXIOMS.sep_iff _ _ _).mp hbu
    obtain ⟨z, hzN, hzV, hzc, hzd⟩ := hfilt c d hcN hdN hcV hdV
    exact ⟨z, hzN, hVup z hzV, hP.2.1 z c a hzN hcN ha hzc hca,
      hP.2.1 z d b hzN hdN hb hzd hdb⟩

/-- Infima of the members of a family of sets that contain a given point. -/
noncomputable def infimaAt (L : ORDERS_2.RelStr.{u}) (F x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun k => ∃ A, A ⊆ L.carrier ∧ x ∈ A ∧ A ∈ F ∧ k = YELLOW_0.inf A L)

theorem th33 {N S : WAYBEL_9.TopRelStr.{u}} {x : TarskiSet.{u}}
    (hN : PRE_TOPC.isTopSpace N.toTopStruct) (hl : WAYBEL19.isLawson N)
    (hS : YELLOW_9.isTopAugmentation N.toRelStr S) :
    infimaAt S.toRelStr (WAYBEL11.sigma S.toRelStr) x ⊆
      infimaAt N.toRelStr (WAYBEL19.lambda N.toRelStr) x := by
  have hSN : S.toRelStr = N.toRelStr := hS
  rw [hSN]
  intro k hk
  obtain ⟨hkN, A, hA, hxA, hAs, hke⟩ := (AXIOMS.sep_iff _ _ _).mp hk
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hkN, A, hA, hxA, th10 hN hl A hAs, hke⟩

theorem th34 {N S : WAYBEL_9.TopRelStr.{u}} {x : TarskiSet.{u}}
    (h : isMeetContinuousLawsonPair N S) :
    infimaAt S.toRelStr (WAYBEL11.sigma S.toRelStr) x =
      infimaAt N.toRelStr (WAYBEL19.lambda N.toRelStr) x := by
  apply TARSKI.th1
  intro k
  refine ⟨th33 h.2.2.1.2 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 k, ?_⟩
  intro hk
  obtain ⟨hkN, A, hA, hxA, hAl, hke⟩ := (AXIOMS.sep_iff _ _ _).mp hk
  have hup := th14 h hA hAl
  have hSN : S.toRelStr = N.toRelStr := h.2.2.2.2.2.2.1
  have hP := h.2.2.1.1.2.2
  have hc := h.2.2.2.1
  rw [hSN]
  refine (AXIOMS.sep_iff _ _ _).mpr ⟨hkN, WAYBEL_0.uparrow N.toRelStr A,
    WAYBEL_0.uparrow_sub _ _, (WAYBEL_0.th16 hP.1 hA).2 x hxA, hSN ▸ hup, ?_⟩
  rw [hke]
  exact WAYBEL_0.th38 hP.1 hP.2.1 hA (YELLOW_0.th17 hc hP.2.2 A).2

theorem th35 {N : WAYBEL_9.TopRelStr.{u}} (h : isMeetContinuousLawsonLattice N) :
    WAYBEL_3.isContinuous N.toRelStr ↔
      isWithOpenSemilattices N ∧
        WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr)) := by
  let S := WAYBEL29.Sigma N.toRelStr
  have hSs : WAYBEL11.isScott S := WAYBEL26.scottAug_isScott N.toRelStr
  have hSt : PRE_TOPC.isTopSpace S.toTopStruct := WAYBEL11.th16 (T := N.toRelStr)
  have hp : isMeetContinuousLawsonPair N S :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl, hSs⟩
  obtain ⟨hEx, hn, hN, hc, _, _⟩ := h
  constructor
  · intro hcont
    have hfb : hasFilterBasis S := by
      intro x hx
      obtain ⟨B, hB, hall⟩ := WAYBEL14.th35 (L := S) hN.1 hc hSs hcont hx
      refine ⟨B, hB, ?_⟩
      intro W hWS hWB
      obtain ⟨hWo, hWf⟩ := hall W hWB
      exact ⟨hWS, mem_ne (YELLOW_8.th12 hB hWB).2, ((hSs W hWS).mp hWo).2, hWf⟩
    exact ⟨(th32 hp).mp hfb, WAYBEL14.th36 (L := S) hEx hn hSt hN.1 hc hSs hcont⟩
  · rintro ⟨ho, hsig⟩
    have hfb := (th32 hp).mpr ho
    apply WAYBEL14.th38 (L := S) hEx hn hN.1 hc hSs
    intro x hx
    apply WAYBEL14.th37 (L := S) hEx hn hSt hN.1.2.2 hc hSs ?_ hsig hx
    intro y hy
    obtain ⟨B, hB, hall⟩ := hfb y hy
    refine ⟨B, hB, ?_⟩
    intro Y hY
    have hYS : Y ⊆ S.carrier := (ZFMISC_1.def1 _ _).mp (hB.1 Y hY)
    exact ⟨(YELLOW_8.th12 hB hY).1, (hall Y hYS hY).2.2.2⟩

/-- Cluster registration: a continuous complete Lawson lattice has open semilattice bases. -/
theorem reg_continuous_Lawson_openSemilattices {N : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_9.isTopLattice N)
    (hc : LATTICE3.isCompletePoset N.toRelStr) (hl : WAYBEL19.isLawson N)
    (hcont : WAYBEL_3.isContinuous N.toRelStr) : isWithOpenSemilattices N :=
  ((th35 ⟨hEx, hn, hN, hc, WAYBEL_4.th38 hN.1 hcont, hl⟩).mp hcont).1

/-- Cluster registration: the Scott topology of a continuous complete Lawson lattice is continuous. -/
theorem reg_continuous_Lawson_sigma_continuous {N : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_9.isTopLattice N)
    (hc : LATTICE3.isCompletePoset N.toRelStr) (hl : WAYBEL19.isLawson N)
    (hcont : WAYBEL_3.isContinuous N.toRelStr) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr)) :=
  ((th35 ⟨hEx, hn, hN, hc, WAYBEL_4.th38 hN.1 hcont, hl⟩).mp hcont).2

/-- Common existence condition for the Tarski classes of products. -/
def hasProductTarskiClasses (N : ORDERS_2.RelStr.{u}) : Prop :=
  ∀ S : ORDERS_2.RelStr.{u}, WAYBEL_0.isLATTICE S → LATTICE3.isCompletePoset S →
    CLASSES1.hasTarskiClass
      (CLASSES1.theTransitiveClosureOf (YELLOW_3.prodRelStr S N).carrier)

theorem th36 {N : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_9.isTopLattice N)
    (hc : LATTICE3.isCompletePoset N.toRelStr) (hl : WAYBEL19.isLawson N)
    (hExP : hasProductTarskiClasses N.toRelStr)
    (hcont : WAYBEL_3.isContinuous N.toRelStr) :
    COMPTS_1.isCompact N.toTopStruct ∧ PRE_TOPC.isT2 N.toTopStruct ∧
      YELLOW13.isTopologicalSemilattice N ∧ isWithOpenSemilattices N :=
  ⟨(WAYBEL19.Lawson_isT1_isCompact hEx hn hN.2 hN.1 hc hl).2,
   reg_continuous_Lawson_Hausdorff hEx hn hN hc hl hcont,
   th22 ⟨hEx, hn, hN, hc, WAYBEL_4.th38 hN.1 hcont, hl⟩ hExP
     (reg_continuous_Lawson_sigma_continuous hEx hn hN hc hl hcont),
   reg_continuous_Lawson_openSemilattices hEx hn hN hc hl hcont⟩

theorem th37 {N : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf N.carrier))
    (hn : N.carrier ≠ (∅ : TarskiSet.{u})) (hN : WAYBEL_9.isTopLattice N)
    (hc : LATTICE3.isCompletePoset N.toRelStr) (hl : WAYBEL19.isLawson N)
    (hT2 : PRE_TOPC.isT2 N.toTopStruct) (hsemi : YELLOW13.isTopologicalSemilattice N)
    (ho : isWithOpenSemilattices N) : isWithCompactSemilattices N := by
  intro x hx
  obtain ⟨BO, hBO, hBOm⟩ := ho x hx
  have hcomp := (WAYBEL19.Lawson_isT1_isCompact hEx hn hN.2 hN.1 hc hl).2
  have hnormal := COMPTS_1.th13 hn hN.2 hT2 hcomp
  let BC := AXIOMS.sep (ZFMISC_1.bool N.carrier)
    (fun K => ∃ A, A ⊆ N.carrier ∧ A ∈ BO ∧ K = PRE_TOPC.Cl N.toTopStruct A)
  have hBC : ∀ A, A ∈ BO → PRE_TOPC.Cl N.toTopStruct A ∈ BC := by
    intro A hA
    exact (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 _ _).mpr (PRE_TOPC.Cl_isSubset _ _), A,
        (ZFMISC_1.def1 _ _).mp (hBO.1 A hA), hA, rfl⟩
  refine ⟨BC, ⟨fun K hK => ((AXIOMS.sep_iff _ _ _).mp hK).1, ?_⟩, ?_⟩
  · intro V hV hxV
    let O := TOPS_1.Int N.toTopStruct V
    have hON : O ⊆ N.carrier := TOPS_1.Int_isSubset _ _
    obtain ⟨W, hWB, hWO⟩ := YELLOW_8.th13 hBO hON hxV (TOPS_1.Int_isOpen hN.2 V)
    have hWN : W ⊆ N.carrier := (ZFMISC_1.def1 _ _).mp (hBO.1 W hWB)
    obtain ⟨hWo, hxW⟩ := YELLOW_8.th12 hBO hWB
    by_cases hWe : W = N.carrier
    · refine ⟨W, hWN, ?_, ?_, fun z hz => TOPS_1.th16 hV z (hWO z hz)⟩
      · have := hBC W hWB
        rw [hWe, TOPS_1.th2] at this
        rwa [hWe]
      · rw [(TOPS_1.th23 hN.2 hWN).1 hWo]
        exact hxW
    · have hsing : TARSKI.singleton x ⊆ N.carrier :=
        fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hx
      have hsingW : TARSKI.singleton x ⊆ W :=
        fun z hz => ((TARSKI.def1 x z).mp hz).symm ▸ hxW
      have hsingC : PRE_TOPC.isClosed N.toTopStruct (TARSKI.singleton x) := by
        change PRE_TOPC.isOpen N.toTopStruct
          (PRE_TOPC.compl N.toOneSorted (TARSKI.singleton x))
        have he : PRE_TOPC.compl N.toOneSorted (TARSKI.singleton x) =
            N.carrier \ TARSKI.singleton x := by
          apply TARSKI.th1
          intro z
          rw [mem_compl, XBOOLE_0.def5]
        rw [he]
        exact (WAYBEL19.th39 hEx hn hN.2 hN.1 hc hl hx).2.2
      obtain ⟨G, hGN, hGo, hxG, hGW⟩ := (CONNSP_2.th20 hN.2).mp hnormal
        (TARSKI.singleton x) W (mem_ne ((TARSKI.def1 x x).mpr rfl)) hWe
        hsing hWN hsingW hsingC hWo
      obtain ⟨K, hKB, hKG⟩ :=
        YELLOW_8.th13 hBO hGN (hxG x ((TARSKI.def1 x x).mpr rfl)) hGo
      have hKN : K ⊆ N.carrier := (ZFMISC_1.def1 _ _).mp (hBO.1 K hKB)
      obtain ⟨hKo, hxK⟩ := YELLOW_8.th12 hBO hKB
      refine ⟨PRE_TOPC.Cl N.toTopStruct K, PRE_TOPC.Cl_isSubset _ _, hBC K hKB, ?_, ?_⟩
      · apply TOPS_1.th19 (PRE_TOPC.th18 hKN) x
        rw [(TOPS_1.th23 hN.2 hKN).1 hKo]
        exact hxK
      · intro z hz
        exact TOPS_1.th16 hV z (hWO z (hGW z (PRE_TOPC.th19 hKG z hz)))
  · intro A _ hA
    obtain ⟨_, C, hCN, hCB, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hA
    refine ⟨th31 hn ⟨hN.2, hN.1.2.2⟩ hN.1.1 hsemi hCN (hBOm C hCN hCB), ?_⟩
    exact COMPTS_1.th8 hcomp (PRE_TOPC.Cl_isSubset _ _)
      ((PRE_TOPC.th22 (PRE_TOPC.Cl_isSubset _ _)).2 hN.2 PRE_TOPC.Cl_idempotent)

private theorem infimaAt_scott_eq {N : WAYBEL_9.TopRelStr.{u}} (x : TarskiSet.{u}) :
    infimaAt N.toRelStr (WAYBEL11.sigma N.toRelStr) x =
      AXIOMS.sep N.carrier (fun y => ∃ X, x ∈ X ∧ X ∈ WAYBEL11.sigma N.toRelStr ∧
        y = YELLOW_0.inf X N.toRelStr) := by
  apply TARSKI.th1
  intro y
  unfold infimaAt
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hy, A, _, hxA, hA, he⟩
    exact ⟨hy, A, hxA, hA, he⟩
  · rintro ⟨hy, A, hxA, hA, he⟩
    have hAN : A ⊆ N.carrier := (ZFMISC_1.def1 _ _).mp
      ((YELLOW_6.ConvergenceSpace N.toOneSorted
        (WAYBEL11.ScottConvergence N.toRelStr)).topology_family A hA)
    exact ⟨hy, A, hAN, hxA, hA, he⟩

private theorem continuous_infima {N : WAYBEL_9.TopRelStr.{u}}
    (h : isMeetContinuousLawsonLattice N) (hcont : WAYBEL_3.isContinuous N.toRelStr)
    {x : TarskiSet.{u}} (hx : x ∈ N.carrier) :
    x = YELLOW_0.sup (infimaAt N.toRelStr (WAYBEL19.lambda N.toRelStr) x) N.toRelStr := by
  let S := WAYBEL29.Sigma N.toRelStr
  have hSs : WAYBEL11.isScott S := WAYBEL26.scottAug_isScott N.toRelStr
  have hSt : PRE_TOPC.isTopSpace S.toTopStruct := WAYBEL11.th16 (T := N.toRelStr)
  have hp : isMeetContinuousLawsonPair N S :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl, hSs⟩
  obtain ⟨hEx, hn, hN, hc, _, _⟩ := h
  rw [← th34 hp]
  change x = YELLOW_0.sup (infimaAt N.toRelStr (WAYBEL11.sigma N.toRelStr) x) N.toRelStr
  rw [infimaAt_scott_eq (N := N) x]
  exact WAYBEL14.th37 (L := S) hEx hn hSt hN.1.2.2 hc hSs
    (fun _ hy => WAYBEL14.th35 (L := S) hN.1 hc hSs hcont hy)
    (WAYBEL14.th36 (L := S) hEx hn hSt hN.1 hc hSs hcont) hx

theorem th38 {N : WAYBEL_9.TopRelStr.{u}} {x : TarskiSet.{u}}
    (h : isMeetContinuousLawsonLattice N) (hT2 : PRE_TOPC.isT2 N.toTopStruct)
    (hx : x ∈ N.carrier) :
    x = YELLOW_0.sup (infimaAt N.toRelStr (WAYBEL19.lambda N.toRelStr) x) N.toRelStr :=
  continuous_infima h
    ((th30 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.2).mpr ⟨h.2.2.2.2.1, hT2⟩) hx

theorem th39 {N : WAYBEL_9.TopRelStr.{u}} (h : isMeetContinuousLawsonLattice N) :
    WAYBEL_3.isContinuous N.toRelStr ↔
      ∀ x, x ∈ N.carrier →
        x = YELLOW_0.sup (infimaAt N.toRelStr (WAYBEL19.lambda N.toRelStr) x) N.toRelStr := by
  constructor
  · intro hcont x hx
    exact continuous_infima h hcont hx
  · intro hall
    let S := WAYBEL29.Sigma N.toRelStr
    have hSs : WAYBEL11.isScott S := WAYBEL26.scottAug_isScott N.toRelStr
    have hp : isMeetContinuousLawsonPair N S :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl, hSs⟩
    obtain ⟨hEx, hn, hN, hc, _, _⟩ := h
    apply WAYBEL14.th38 (L := S) hEx hn hN.1 hc hSs
    intro x hx
    change x = YELLOW_0.sup (AXIOMS.sep N.carrier
      (fun y => ∃ X, x ∈ X ∧ X ∈ WAYBEL11.sigma N.toRelStr ∧
        y = YELLOW_0.inf X N.toRelStr)) N.toRelStr
    rw [← infimaAt_scott_eq (N := N) x]
    change x = YELLOW_0.sup (infimaAt S.toRelStr (WAYBEL11.sigma S.toRelStr) x) N.toRelStr
    rw [th34 hp]
    exact hall x hx

theorem th40 {N : WAYBEL_9.TopRelStr.{u}} (h : isMeetContinuousLawsonLattice N) :
    WAYBEL_8.isAlgebraic N.toRelStr ↔
      isWithOpenSemilattices N ∧
        WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr)) := by
  let S := WAYBEL29.Sigma N.toRelStr
  have hSs : WAYBEL11.isScott S := WAYBEL26.scottAug_isScott N.toRelStr
  have hSt : PRE_TOPC.isTopSpace S.toTopStruct := WAYBEL11.th16 (T := N.toRelStr)
  have h35 := th35 h
  obtain ⟨hEx, hn, hN, hc, _, _⟩ := h
  constructor
  · intro halg
    have hcont := WAYBEL_8.algebraic_isContinuous hN.1 halg
    exact ⟨(h35.mp hcont).1,
      (WAYBEL14.th43 (L := S) hEx hn hSt hN.1.2.2 hc hSs
        (WAYBEL14.th42 (L := S) hN.1 hc hSs halg)).1⟩
  · rintro ⟨ho, halg⟩
    have hsigP := YELLOW_1.InclPoset_poset (WAYBEL11.sigma N.toRelStr)
    have hsigL : WAYBEL_0.isLATTICE (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr)) :=
      WAYBEL26.complete_isLATTICE
        (mem_ne (show N.carrier ∈ WAYBEL11.sigma N.toRelStr from
          (YELLOW_6.ConvergenceSpace_isTopSpace (S := N.toOneSorted)
            (C := WAYBEL11.ScottConvergence N.toRelStr) hn).1))
        hsigP (reg_Scott_sigma_complete (S := N) hn).1
    have hcont := h35.mpr ⟨ho, WAYBEL_8.algebraic_isContinuous hsigL halg⟩
    have hcop := (WAYBEL14.th39 (L := S) hEx hn hSt hN.1.2.2 hc hSs).mp
      (fun _ hy => WAYBEL14.th35 (L := S) hN.1 hc hSs hcont hy)
    exact WAYBEL14.th45 (L := S) hn hN.1 hc hSs
      (WAYBEL14.th44 (L := S) hEx hn hSt hN.1 hc hSs halg hcop)

/-- Cluster registration: the Scott topology of an algebraic meet-continuous Lawson lattice is algebraic. -/
theorem reg_algebraic_Lawson_sigma_algebraic {N : WAYBEL_9.TopRelStr.{u}}
    (h : isMeetContinuousLawsonLattice N) (halg : WAYBEL_8.isAlgebraic N.toRelStr) :
    WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL11.sigma N.toRelStr)) :=
  ((th40 h).mp halg).2

end WAYBEL30
