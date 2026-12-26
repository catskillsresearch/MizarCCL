/-
Copyright (c) 1998-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/yellow13.miz.
Authors: Artur Kornilowicz (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.COMPTS_1
public import MizarCCL.CANTOR_1
public import MizarCCL.CONNSP_2
public import MizarCCL.TDLAT_2
public import MizarCCL.TDLAT_3
public import MizarCCL.BORSUK_1
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_8
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_9
public import MizarCCL.YELLOW11

@[expose] public section

universe u

namespace YELLOW13

open PRE_TOPC ORDERS_2 LATTICE3

/-! ## Local Helpers -/

private theorem mem_singleton_iff {a x : TarskiSet.{u}} :
    x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem mem_upair_iff {a b x : TarskiSet.{u}} :
    x ∈ TARSKI.upair a b ↔ x = a ∨ x = b :=
  TARSKI.def2 a b x

private theorem isClosed_iff_compl_open {T : TopStruct.{u}} {A : TarskiSet.{u}} :
    isClosed T A ↔ isOpen T (compl T.toOneSorted A) :=
  Iff.rfl

private theorem isPoint_of_mem {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    isPoint x S :=
  Or.inr ⟨fun h0 => h0 ⟨x, hx⟩, hx⟩

private theorem mem_of_isPoint {S : STRUCT_0.OneSorted.{u}} (hne : ¬ STRUCT_0.isEmpty S)
    {x : TarskiSet.{u}} (hx : isPoint x S) : x ∈ S.carrier :=
  hx.elim (fun h => absurd (TARSKI.th1 fun z => ⟨fun hz => absurd ⟨z, hz⟩ h.1, fun hz => absurd hz (XBOOLE_0.empty_iff z).mp⟩) hne) (fun h => h.2)

private theorem mem_compl_iff {T : STRUCT_0.OneSorted.{u}} {A x : TarskiSet.{u}} :
    x ∈ compl T A ↔ x ∈ T.carrier ∧ x ∉ A :=
  XBOOLE_0.sdiffSet_iff _ _ _

private theorem compl_invol {T : STRUCT_0.OneSorted.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    compl T (compl T A) = A := by
  apply TARSKI.th1; intro x
  rw [mem_compl_iff, mem_compl_iff]
  exact ⟨fun ⟨hxT, hnot⟩ => Classical.byContradiction fun hxA => hnot ⟨hxT, hxA⟩,
         fun hxA => ⟨hA x hxA, fun ⟨_, hnot⟩ => hnot hxA⟩⟩

private theorem isOpen_iff_compl_closed {T : TopStruct.{u}} {A : TarskiSet.{u}} (hA : A ⊆ T.carrier) :
    isOpen T A ↔ isClosed T (compl T.toOneSorted A) := by
  rw [isClosed_iff_compl_open, compl_invol hA]

private theorem singleton_isClosed_of_T1 {T : TopStruct.{u}} (hT : isTopSpace T) (hT1 : isT1 T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    isClosed T (TARSKI.singleton x) := by
  rw [isClosed_iff_compl_open]
  let F := AXIOMS.sep T.topology (fun G => x ∉ G)
  have hFsub : F ⊆ T.topology := fun G hG => ((AXIOMS.sep_iff _ _ _).mp hG).1
  have hFfam : F ⊆ ZFMISC_1.bool T.carrier := fun G hG => T.topology_family G (hFsub G hG)
  have heq : compl T.toOneSorted (TARSKI.singleton x) = TARSKI.union F := by
    apply TARSKI.th1; intro y
    rw [mem_compl_iff, mem_singleton_iff, TARSKI.def4]
    constructor
    · rintro ⟨hyT, hyx⟩
      obtain ⟨G, _, hGop, hyG, hxcG⟩ := hT1 y x (isPoint_of_mem hyT) (isPoint_of_mem hx) hyx
      have hxnotG : x ∉ G := (mem_compl_iff.mp hxcG).2
      exact ⟨G, hyG, (AXIOMS.sep_iff _ _ _).mpr ⟨hGop, hxnotG⟩⟩
    · rintro ⟨G, hyG, hGF⟩
      obtain ⟨hGop, hxnotG⟩ := (AXIOMS.sep_iff _ _ _).mp hGF
      have hyT : y ∈ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family G hGop) y hyG
      exact ⟨hyT, fun hyx => hxnotG (hyx ▸ hyG)⟩
  rw [heq]; exact hT.2.1 F hFfam hFsub

private theorem empty_isOpen {T : TopStruct.{u}} (hT : isTopSpace T) :
    isOpen T (∅ : TarskiSet.{u}) := by
  have h := hT.2.1 (∅ : TarskiSet.{u}) XBOOLE_1.th2 XBOOLE_1.th2
  have hu : TARSKI.union (∅ : TarskiSet.{u}) = ∅ := by
    apply TARSKI.th1; intro x; rw [TARSKI.def4]
    exact ⟨fun ⟨_, _, h⟩ => absurd h (XBOOLE_0.empty_iff _).mp, fun h => absurd h (XBOOLE_0.empty_iff _).mp⟩
  exact hu ▸ h

private theorem empty_isClosed {T : TopStruct.{u}} (hT : isTopSpace T) :
    isClosed T (∅ : TarskiSet.{u}) := by
  rw [isClosed_iff_compl_open]
  have hc : compl T.toOneSorted (∅ : TarskiSet.{u}) = T.carrier := by
    apply TARSKI.th1; intro x; rw [mem_compl_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, (XBOOLE_0.empty_iff _).mp⟩⟩
  rw [hc]; exact hT.1

private theorem union_isClosed {T : TopStruct.{u}} (hT : isTopSpace T)
    {A B : TarskiSet.{u}} (_hA : A ⊆ T.carrier) (_hB : B ⊆ T.carrier)
    (hAc : isClosed T A) (hBc : isClosed T B) :
    isClosed T (A ∪ B) := by
  rw [isClosed_iff_compl_open]
  have hc : compl T.toOneSorted (A ∪ B) = compl T.toOneSorted A ∩ compl T.toOneSorted B := by
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def4, mem_compl_iff, mem_compl_iff, mem_compl_iff, XBOOLE_0.def3]
    exact ⟨fun ⟨hx, h⟩ => ⟨⟨hx, fun ha => h (Or.inl ha)⟩, ⟨hx, fun hb => h (Or.inr hb)⟩⟩,
           fun ⟨⟨hx, ha⟩, ⟨_, hb⟩⟩ => ⟨hx, fun h => h.elim ha hb⟩⟩
  rw [hc]
  exact hT.2.2 _ _ (fun _ h => (mem_compl_iff.mp h).1) (fun _ h => (mem_compl_iff.mp h).1) hAc hBc

/-! ## Separation Axioms & Finite/Discrete Spaces (`th1`–`th5` + registrations) -/

/-- `YELLOW13:1` (`Th1`): every finite subset of a `T_1` non-empty `TopSpace` is closed. -/
theorem th1 {T : TopStruct.{u}} (hT : isTopSpace T) (hT1 : isT1 T)
    {A : TarskiSet.{u}} (hAsub : A ⊆ T.carrier) (hAfin : FINSET_1.isFinite A) :
    isClosed T A := by
  let P : TarskiSet.{u} → Prop := fun B => B ⊆ T.carrier ∧ isClosed T B
  have h0 : P (∅ : TarskiSet.{u}) := ⟨XBOOLE_1.th2, empty_isClosed hT⟩
  have hs : ∀ x C, x ∈ A → C ⊆ A → P C → P (C ∪ TARSKI.singleton x) := by
    intro x C hxA _ ⟨hCsub, hCc⟩
    have hxT : x ∈ T.carrier := hAsub x hxA
    have hxsub : TARSKI.singleton x ⊆ T.carrier := fun y hy => mem_singleton_iff.mp hy ▸ hxT
    refine ⟨fun y hy => ((XBOOLE_0.def3 _ _ _).mp hy).elim (hCsub y) (hxsub y), ?_⟩
    exact union_isClosed hT hCsub hxsub hCc (singleton_isClosed_of_T1 hT hT1 hxT)
  exact (FINSET_1.sch_Finite P hAfin h0 hs).2

/-- Cluster registration: `[#]T` is compact when `T` is compact. -/
theorem carrier_isCompactSubset {T : TopStruct.{u}} (hC : COMPTS_1.isCompact T) :
    COMPTS_1.isCompactSubset T T.carrier :=
  hC

/-- Cluster registration: every finite `T_1` non-empty `TopSpace` is discrete. -/
theorem finite_T1_isDiscrete {T : TopStruct.{u}} (hT : isTopSpace T) (hT1 : isT1 T)
    (hfin : FINSET_1.isFinite T.carrier) : TDLAT_3.isDiscrete T := by
  apply TARSKI.th1; intro A
  constructor
  · exact T.topology_family A
  · intro hA
    have hAsub : A ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp hA
    have hcsub : compl T.toOneSorted A ⊆ T.carrier := fun _ h => (mem_compl_iff.mp h).1
    have hcfin : FINSET_1.isFinite (compl T.toOneSorted A) := FINSET_1.th1 hcsub hfin
    exact (isOpen_iff_compl_closed hAsub).mpr (th1 hT hT1 hcsub hcfin)

/-- Cluster registration: every finite `TopSpace` is compact. -/
theorem finite_isCompact {T : TopStruct.{u}} (hfin : FINSET_1.isFinite T.carrier) :
    COMPTS_1.isCompact T := by
  intro F hFfam hFcov _
  have hboolfin : FINSET_1.isFinite (ZFMISC_1.bool T.carrier) := FINSET_1.bool_isFinite hfin
  exact ⟨F, hFfam, fun _ h => h, hFcov, FINSET_1.th1 hFfam hboolfin⟩

/-- `YELLOW13:2` (`Th2`): every discrete `TopSpace` is normal. -/
theorem th2 {T : TopStruct.{u}} (hD : TDLAT_3.isDiscrete T) : isNormal T := by
  intro F1 F2 h1 h2 _ _ hmiss
  exact ⟨F1, F2, h1, h2, by rw [isOpen, hD]; exact (ZFMISC_1.def1 _ _).mpr h1,
    by rw [isOpen, hD]; exact (ZFMISC_1.def1 _ _).mpr h2, fun _ h => h, fun _ h => h, hmiss⟩

/-- `YELLOW13:3` (`Th3`): every discrete `TopSpace` is regular. -/
theorem th3 {T : TopStruct.{u}} (hne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hD : TDLAT_3.isDiscrete T) : isRegular T := by
  intro p F hp hF _ hpcF
  have hpT : p ∈ T.carrier := mem_of_isPoint hne hp
  have hpnotF : p ∉ F := (mem_compl_iff.mp hpcF).2
  have hpsub : TARSKI.singleton p ⊆ T.carrier := fun x hx => mem_singleton_iff.mp hx ▸ hpT
  refine ⟨TARSKI.singleton p, F, hpsub, hF,
    by rw [isOpen, hD]; exact (ZFMISC_1.def1 _ _).mpr hpsub,
    by rw [isOpen, hD]; exact (ZFMISC_1.def1 _ _).mpr hF,
    mem_singleton_iff.mpr rfl, fun _ h => h, ?_⟩
  apply TARSKI.th1; intro x; rw [XBOOLE_0.def4]
  exact ⟨fun ⟨hx1, hxF⟩ => absurd (mem_singleton_iff.mp hx1 ▸ hxF) hpnotF, fun h => absurd h (XBOOLE_0.empty_iff _).mp⟩

/-- `YELLOW13:4` (`Th4`): every discrete `TopSpace` is `T_2`. -/
theorem th4 {T : TopStruct.{u}} (hne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hD : TDLAT_3.isDiscrete T) : isT2 T := by
  intro p q hp hq hpq
  have hpT : p ∈ T.carrier := mem_of_isPoint hne hp
  have hqT : q ∈ T.carrier := mem_of_isPoint hne hq
  have hpsub : TARSKI.singleton p ⊆ T.carrier := fun x hx => mem_singleton_iff.mp hx ▸ hpT
  have hqsub : TARSKI.singleton q ⊆ T.carrier := fun x hx => mem_singleton_iff.mp hx ▸ hqT
  refine ⟨TARSKI.singleton p, TARSKI.singleton q, hpsub, hqsub,
    by rw [isOpen, hD]; exact (ZFMISC_1.def1 _ _).mpr hpsub,
    by rw [isOpen, hD]; exact (ZFMISC_1.def1 _ _).mpr hqsub,
    mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl, ?_⟩
  apply TARSKI.th1; intro x; rw [XBOOLE_0.def4]
  exact ⟨fun ⟨hxp, hxq⟩ => absurd ((mem_singleton_iff.mp hxp).symm.trans (mem_singleton_iff.mp hxq)) hpq,
         fun h => absurd h (XBOOLE_0.empty_iff _).mp⟩

/-- `YELLOW13:5` (`Th5`): every discrete `TopSpace` is `T_1`. -/
theorem th5 {T : TopStruct.{u}} (hne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hD : TDLAT_3.isDiscrete T) : isT1 T := by
  intro p q hp hq hpq
  have hpT : p ∈ T.carrier := mem_of_isPoint hne hp
  have hqT : q ∈ T.carrier := mem_of_isPoint hne hq
  have hpsub : TARSKI.singleton p ⊆ T.carrier := fun x hx => mem_singleton_iff.mp hx ▸ hpT
  refine ⟨TARSKI.singleton p, hpsub, by rw [isOpen, hD]; exact (ZFMISC_1.def1 _ _).mpr hpsub,
    mem_singleton_iff.mpr rfl, ?_⟩
  rw [mem_compl_iff, mem_singleton_iff]; exact ⟨hqT, hpq.symm⟩

/-- Cluster registration: every `T_4` `TopSpace` is regular. -/
theorem T4_isRegular {T : TopStruct.{u}} (hne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hT : isTopSpace T) (hT4 : isT4 T) : isRegular T := by
  intro p F hp hF hFc hpcF
  have hpT : p ∈ T.carrier := mem_of_isPoint hne hp
  have hpnotF : p ∉ F := (mem_compl_iff.mp hpcF).2
  have hpsub : TARSKI.singleton p ⊆ T.carrier := fun x hx => mem_singleton_iff.mp hx ▸ hpT
  have hpc : isClosed T (TARSKI.singleton p) := singleton_isClosed_of_T1 hT hT4.1 hpT
  have hmiss : XBOOLE_0.misses (TARSKI.singleton p) F := by
    apply TARSKI.th1; intro x; rw [XBOOLE_0.def4]
    exact ⟨fun ⟨h1, h2⟩ => absurd (mem_singleton_iff.mp h1 ▸ h2) hpnotF, fun h => absurd h (XBOOLE_0.empty_iff _).mp⟩
  obtain ⟨G1, G2, hG1s, hG2s, hG1o, hG2o, hpG1, hFG2, hGmiss⟩ := hT4.2 _ F hpsub hF hpc hFc hmiss
  exact ⟨G1, G2, hG1s, hG2s, hG1o, hG2o, hpG1 p (mem_singleton_iff.mpr rfl), hFG2, hGmiss⟩

/-- Cluster registration: every `T_3` `TopSpace` is `T_2`. -/
theorem T3_isT2 {T : TopStruct.{u}} (hne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hT : isTopSpace T) (hT3 : isT3 T) : isT2 T := by
  intro p q hp hq hpq
  have hpT : p ∈ T.carrier := mem_of_isPoint hne hp
  have hqT : q ∈ T.carrier := mem_of_isPoint hne hq
  have hqsub : TARSKI.singleton q ⊆ T.carrier := fun x hx => mem_singleton_iff.mp hx ▸ hqT
  have hqc : isClosed T (TARSKI.singleton q) := singleton_isClosed_of_T1 hT hT3.1 hqT
  have hpcq : p ∈ compl T.toOneSorted (TARSKI.singleton q) := by
    rw [mem_compl_iff, mem_singleton_iff]; exact ⟨hpT, hpq⟩
  obtain ⟨G1, G2, hG1s, hG2s, hG1o, hG2o, hpG1, hqG2, hGmiss⟩ := hT3.2 p _ hp hqsub hqc hpcq
  exact ⟨G1, G2, hG1s, hG2s, hG1o, hG2o, hpG1, hqG2 q (mem_singleton_iff.mpr rfl), hGmiss⟩

/-! ## Order-Theoretic Preliminaries (`th6`–`th12`) -/

/-- `YELLOW13:6` (`Th6`): `downarrow (f .: X) ⊆ downarrow (f .: downarrow X)`. -/
theorem th6 {S T : RelStr.{u}} (hSr : isReflexive S)
    {f X : TarskiSet.{u}} (hX : X ⊆ S.carrier) :
    WAYBEL_0.downarrow T (RELAT_1.image f X) ⊆ WAYBEL_0.downarrow T (RELAT_1.image f (WAYBEL_0.downarrow S X)) := by
  intro y hy
  have hyT : y ∈ T.carrier := ((AXIOMS.sep_iff _ _ _).mp hy).1
  obtain ⟨z, hzT, hyz, hzIm⟩ := (WAYBEL_0.def15 hyT).mp hy
  obtain ⟨x, hpxz, hxX⟩ := (RELAT_1.def13 _ _ _).mp hzIm
  have hxDown : x ∈ WAYBEL_0.downarrow S X := (WAYBEL_0.def15 (hX x hxX)).mpr ⟨x, hX x hxX, hSr x (hX x hxX), hxX⟩
  exact (WAYBEL_0.def15 hyT).mpr ⟨z, hzT, hyz, (RELAT_1.def13 _ _ _).mpr ⟨x, hpxz, hxDown⟩⟩

/-- `YELLOW13:7`: if `f` is monotone then `downarrow (f .: X) = downarrow (f .: downarrow X)`. -/
theorem th7 {S T : RelStr.{u}} (hSr : isReflexive S) (hTt : isTransitive T)
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {f X : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f) (hX : X ⊆ S.carrier) :
    WAYBEL_0.downarrow T (RELAT_1.image f X) = WAYBEL_0.downarrow T (RELAT_1.image f (WAYBEL_0.downarrow S X)) := by
  apply XBOOLE_0.def10.mpr; refine ⟨th6 hSr hX, fun y hy => ?_⟩
  have hyT : y ∈ T.carrier := ((AXIOMS.sep_iff _ _ _).mp hy).1
  obtain ⟨z, hzT, hyz, hzIm⟩ := (WAYBEL_0.def15 hyT).mp hy
  obtain ⟨x, hpxz, hxDown⟩ := (RELAT_1.def13 _ _ _).mp hzIm
  have hxS : x ∈ S.carrier := ((AXIOMS.sep_iff _ _ _).mp hxDown).1
  obtain ⟨w, hwS, hxw, hwX⟩ := (WAYBEL_0.def15 hxS).mp hxDown
  have hfz : z = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hpxz).2
  have hfwT : FUNCT_1.apply f w ∈ T.carrier := FUNCT_2.th5 hf hTne hwS
  have hfx_fw : le T z (FUNCT_1.apply f w) := hfz ▸ hmon x w hxS hwS hxw
  have hy_fw : le T y (FUNCT_1.apply f w) := hTt y z (FUNCT_1.apply f w) hyT hzT hfwT hyz hfx_fw
  have hfw_im : FUNCT_1.apply f w ∈ RELAT_1.image f X := by
    rw [RELAT_1.def13]
    exact ⟨w, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(hf.2.1 hTne).symm ▸ hwS, rfl⟩, hwX⟩
  exact (WAYBEL_0.def15 hyT).mpr ⟨FUNCT_1.apply f w, hfwT, hy_fw, hfw_im⟩

/-- `YELLOW13:8` (`Th8`): `IdsMap N` is one-to-one for every non-empty Poset `N`. -/
theorem th8 {N : RelStr.{u}} (hNne : ¬ STRUCT_0.isEmpty N.toOneSorted) (hP : isPoset N) :
    FUNCT_1.isOneToOne (YELLOW_2.IdsMap N) := by
  have hf := YELLOW_2.IdsMap_isFunctionOf hP
  have hIds_ne : WAYBEL_0.Ids N ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hNne
    intro h0
    have hmem : WAYBEL_0.downarrowPt N a ∈ WAYBEL_0.Ids N := YELLOW_2.th41.mpr
      ⟨fun z hz => ((AXIOMS.sep_iff _ _ _).mp hz).1,
       fun h => (XBOOLE_0.empty_iff a).mp (h ▸ (WAYBEL_0.th17 ha ha).mpr (hP.1 a ha)),
       fun x y hx hy hxI hyx => (WAYBEL_0.th17 ha hy).mpr (hP.2.1 y x a hy hx ha hyx ((WAYBEL_0.th17 ha hx).mp hxI)),
       fun x y hx hy hxI hyI => ⟨a, ha, (WAYBEL_0.th17 ha ha).mpr (hP.1 a ha), (WAYBEL_0.th17 ha hx).mp hxI, (WAYBEL_0.th17 ha hy).mp hyI⟩⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  have hdom : RELAT_1.dom (YELLOW_2.IdsMap N) = N.carrier := hf.2.1 hIds_ne
  refine (FUNCT_1.def4 _).mpr fun x y hx hy heq => ?_
  rw [hdom] at hx hy
  rw [YELLOW_2.IdsMap_apply hNne hP hx, YELLOW_2.IdsMap_apply hNne hP hy] at heq
  have hx_in : x ∈ WAYBEL_0.downarrowPt N y := heq ▸ (WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)
  have hy_in : y ∈ WAYBEL_0.downarrowPt N x := heq.symm ▸ (WAYBEL_0.th17 hy hy).mpr (hP.1 y hy)
  exact hP.2.2 x y hx hy ((WAYBEL_0.th17 hy hx).mp hx_in) ((WAYBEL_0.th17 hx hy).mp hy_in)

/-- Helper: in a finite LATTICE, every ideal `I` is principal: `I = downarrow (sup I)`. -/
private theorem finite_ideal_eq_downarrow_sup {N : RelStr.{u}}
    (hNne : ¬ STRUCT_0.isEmpty N.toOneSorted) (hL : WAYBEL_0.isLATTICE N)
    (hfin : FINSET_1.isFinite N.carrier) {I : TarskiSet.{u}} (hI : I ∈ WAYBEL_0.Ids N) :
    YELLOW_0.sup I N ∈ I ∧ I = WAYBEL_0.downarrowPt N (YELLOW_0.sup I N) := by
  have hP := hL.2.2
  have hcomp : isCompletePoset N := YELLOW11.finite_LATTICE_isComplete hNne hL hfin
  obtain ⟨hIsub, hIne, hIlow, hIdir⟩ := YELLOW_2.th41.mp hI
  have hIfin : FINSET_1.isFinite I := FINSET_1.th1 hIsub hfin
  -- By finite induction, every non-empty finite subset B ⊆ I has an upper bound in I
  let Q : TarskiSet.{u} → Prop := fun B => B = (∅ : TarskiSet.{u}) ∨ ∃ m, m ∈ I ∧ ∀ x, x ∈ B → le N x m
  have hQ0 : Q (∅ : TarskiSet.{u}) := Or.inl rfl
  have hQs : ∀ x B, x ∈ I → B ⊆ I → Q B → Q (B ∪ TARSKI.singleton x) := by
    intro x B hxI _ hQB
    rcases hQB with rfl | ⟨m, hmI, hmB⟩
    · refine Or.inr ⟨x, hxI, fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hy0 | hyx
      · exact absurd hy0 (XBOOLE_0.empty_iff _).mp
      · rw [mem_singleton_iff.mp hyx]; exact hP.1 x (hIsub x hxI)
    · obtain ⟨z, _, hzI, hmz, hxz⟩ := hIdir m x (hIsub m hmI) (hIsub x hxI) hmI hxI
      refine Or.inr ⟨z, hzI, fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hyB | hyx
      · exact hP.2.1 y m z (hIsub y (by exact ‹B ⊆ I› y hyB)) (hIsub m hmI) (hIsub z hzI) (hmB y hyB) hmz
      · rw [mem_singleton_iff.mp hyx]; exact hxz
  rcases FINSET_1.sch_Finite Q hIfin hQ0 hQs with hI0 | ⟨m, hmI, hmub⟩
  · exact absurd hI0 hIne
  · have hmN : m ∈ N.carrier := hIsub m hmI
    have hsup_eq : YELLOW_0.sup I N = m := by
      have h1 := YELLOW_0.th30 hP.2.2 hmN I
      exact (h1.mpr ⟨fun x hx hxI => hmub x hxI, fun b hb hbub => hbub m hmN hmI⟩).1.symm
    refine ⟨hsup_eq ▸ hmI, ?_⟩
    rw [hsup_eq]; apply TARSKI.th1; intro x
    constructor
    · intro hxI; exact (WAYBEL_0.th17 hmN (hIsub x hxI)).mpr (hmub x hxI)
    · intro hxd
      have hxN : x ∈ N.carrier := ((AXIOMS.sep_iff _ _ _).mp hxd).1
      exact hIlow m x hmN hxN hmI ((WAYBEL_0.th17 hmN hxN).mp hxd)

/-- `YELLOW13:9` (`Th9`): `SupMap N` is one-to-one for every finite `LATTICE` `N`. -/
theorem th9 {N : RelStr.{u}} (hNne : ¬ STRUCT_0.isEmpty N.toOneSorted)
    (hL : WAYBEL_0.isLATTICE N) (hfin : FINSET_1.isFinite N.carrier) :
    FUNCT_1.isOneToOne (YELLOW_2.SupMap N) := by
  have hcomp := YELLOW11.finite_LATTICE_isComplete hNne hL hfin
  have hup : WAYBEL_0.isUpComplete N := fun X _ _ _ => hcomp X
  have hf := YELLOW_2.SupMap_isFunctionOf hNne hL.2.2 hup
  have hdom : RELAT_1.dom (YELLOW_2.SupMap N) = WAYBEL_0.Ids N := hf.2.1 hNne
  refine (FUNCT_1.def4 _).mpr fun I J hI hJ heq => ?_
  rw [hdom] at hI hJ
  rw [YELLOW_2.SupMap_apply hNne hL.2.2 hup (YELLOW_2.th41.mp hI),
      YELLOW_2.SupMap_apply hNne hL.2.2 hup (YELLOW_2.th41.mp hJ)] at heq
  rw [(finite_ideal_eq_downarrow_sup hNne hL hfin hI).2,
      (finite_ideal_eq_downarrow_sup hNne hL hfin hJ).2, heq]

/-- `YELLOW13:10`: every finite `LATTICE` `N` is isomorphic to `InclPoset (Ids N)`. -/
theorem th10 {N : RelStr.{u}} (hNne : ¬ STRUCT_0.isEmpty N.toOneSorted)
    (hL : WAYBEL_0.isLATTICE N) (hfin : FINSET_1.isFinite N.carrier) :
    WAYBEL_1.areIsomorphic N (YELLOW_1.InclPoset (WAYBEL_0.Ids N)) := by
  have hP := hL.2.2
  have hIds_ne' : WAYBEL_0.Ids N ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hNne
    intro h0
    have hmem : WAYBEL_0.downarrowPt N a ∈ WAYBEL_0.Ids N := YELLOW_2.th41.mpr
      ⟨fun z hz => ((AXIOMS.sep_iff _ _ _).mp hz).1,
       fun h => (XBOOLE_0.empty_iff a).mp (h ▸ (WAYBEL_0.th17 ha ha).mpr (hP.1 a ha)),
       fun x y hx hy hxI hyx => (WAYBEL_0.th17 ha hy).mpr (hP.2.1 y x a hy hx ha hyx ((WAYBEL_0.th17 ha hx).mp hxI)),
       fun x y hx hy hxI hyI => ⟨a, ha, (WAYBEL_0.th17 ha ha).mpr (hP.1 a ha), (WAYBEL_0.th17 ha hx).mp hxI, (WAYBEL_0.th17 ha hy).mp hyI⟩⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hmem)
  have hIds_ne : ¬ STRUCT_0.isEmpty (YELLOW_1.InclPoset (WAYBEL_0.Ids N)).toOneSorted := hIds_ne'
  have hf := YELLOW_2.IdsMap_isFunctionOf hP
  have h11 := th8 hNne hP
  have hdom : RELAT_1.dom (YELLOW_2.IdsMap N) = N.carrier := hf.2.1 hIds_ne
  have hrng : RELAT_1.rng (YELLOW_2.IdsMap N) = (YELLOW_1.InclPoset (WAYBEL_0.Ids N)).carrier := by
    apply TARSKI.th1; intro I
    rw [FUNCT_1.def3 hf.1.1.2, hdom]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact FUNCT_2.th5 hf hIds_ne hx
    · intro hI
      have hsup_mem := (finite_ideal_eq_downarrow_sup hNne hL hfin hI).1
      have hsupN : YELLOW_0.sup I N ∈ N.carrier := (YELLOW_2.th41.mp hI).1 _ hsup_mem
      refine ⟨YELLOW_0.sup I N, hsupN, ?_⟩
      rw [YELLOW_2.IdsMap_apply hNne hP hsupN]
      exact (finite_ideal_eq_downarrow_sup hNne hL hfin hI).2
  refine ⟨YELLOW_2.IdsMap N, hf, (WAYBEL_0.th66 hNne hIds_ne hf).mpr ⟨h11, hrng, fun x y hx hy => ?_⟩⟩
  rw [YELLOW_1.th3 hIds_ne' (FUNCT_2.th5 hf hIds_ne hx) (FUNCT_2.th5 hf hIds_ne hy),
      YELLOW_2.IdsMap_apply hNne hP hx, YELLOW_2.IdsMap_apply hNne hP hy]
  constructor
  · intro hxy z hz
    have hzN : z ∈ N.carrier := ((AXIOMS.sep_iff _ _ _).mp hz).1
    exact (WAYBEL_0.th17 hy hzN).mpr (hP.2.1 z x y hzN hx hy ((WAYBEL_0.th17 hx hzN).mp hz) hxy)
  · intro hsub
    exact (WAYBEL_0.th17 hy hx).mp (hsub x ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)))

/-- `YELLOW13:11` (`Th11`): in a complete non-empty Poset, `x "/"` preserves inf of any non-empty subset `X`. -/
theorem th11 {N : RelStr.{u}} (hNne : ¬ STRUCT_0.isEmpty N.toOneSorted)
    (hP : isPoset N) (hcomp : isCompletePoset N)
    {x X : TarskiSet.{u}} (hx : x ∈ N.carrier) (hX : X ⊆ N.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.preservesInfOf N N (WAYBEL_1.meetMap N x) X := by
  have hI : withInfima N := ⟨hNne, fun a b ha hb => by
    have hex2 : YELLOW_0.exInfOf (TARSKI.upair a b) N := (YELLOW_0.th17 hcomp hP.2.2 (TARSKI.upair a b)).2
    obtain ⟨m, hm, hlb, hgl⟩ := (YELLOW_0.th16 hP.2.2 (TARSKI.upair a b)).mp hex2
    exact ⟨m, hm, hlb a ha (mem_upair_iff.mpr (Or.inl rfl)), hlb b hb (mem_upair_iff.mpr (Or.inr rfl)),
      fun z hz hza hzb => hgl z hz (fun w hw hw2 => (mem_upair_iff.mp hw2).elim (· ▸ hza) (· ▸ hzb))⟩⟩
  have hf := WAYBEL_1.meetMap_isFunctionOf hI hx
  intro hexX
  have hexIm : YELLOW_0.exInfOf (RELAT_1.image (WAYBEL_1.meetMap N x) X) N :=
    (YELLOW_0.th17 hcomp hP.2.2 _).2
  refine ⟨hexIm, ?_⟩
  have hinfX_N : YELLOW_0.inf X N ∈ N.carrier := (YELLOW_0.def10 hexX).1
  have hinfX_spec := (YELLOW_0.th31 hP.2.2 hinfX_N X).mp ⟨rfl, hexX⟩
  rw [WAYBEL_1.meetMap_apply hI hx hinfX_N]
  have hm := posetMeet_spec hI hx hinfX_N
  refine ((YELLOW_0.th31 hP.2.2 hm.1 (RELAT_1.image (WAYBEL_1.meetMap N x) X)).mpr ⟨?_, ?_⟩).1.symm
  · intro y hyN hyIm
    obtain ⟨z, hp, hzX⟩ := (RELAT_1.def13 _ _ _).mp hyIm
    have hzN : z ∈ N.carrier := hX z hzX
    have hy_eq : y = posetMeet N x z := by
      rw [((FUNCT_1.th1 hf.1.1.2).mp hp).2, WAYBEL_1.meetMap_apply hI hx hzN]
    rw [hy_eq]
    exact (posetMeet_spec hI hx hzN).2.2.2 _ hm.1 hm.2.1 (hP.2.1 _ _ _ hm.1 hinfX_N hzN hm.2.2.1 (hinfX_spec.1 z hzN hzX))
  · intro b hbN hblb
    obtain ⟨z0, hz0X⟩ := XBOOLE_0.th7 hXne
    have hz0N : z0 ∈ N.carrier := hX z0 hz0X
    have hfz0_im : posetMeet N x z0 ∈ RELAT_1.image (WAYBEL_1.meetMap N x) X := by
      rw [RELAT_1.def13]
      refine ⟨z0, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(hf.2.1 hNne).symm ▸ hz0N, (WAYBEL_1.meetMap_apply hI hx hz0N).symm⟩, hz0X⟩
    have hbx : le N b x :=
      hP.2.1 b (posetMeet N x z0) x hbN (posetMeet_spec hI hx hz0N).1 hx
        (hblb _ (posetMeet_spec hI hx hz0N).1 hfz0_im) (posetMeet_spec hI hx hz0N).2.1
    have hb_infX : le N b (YELLOW_0.inf X N) := hinfX_spec.2 b hbN fun z hzN hzX => by
      have hfz_im : posetMeet N x z ∈ RELAT_1.image (WAYBEL_1.meetMap N x) X := by
        rw [RELAT_1.def13]
        refine ⟨z, (FUNCT_1.th1 hf.1.1.2).mpr ⟨(hf.2.1 hNne).symm ▸ hzN, (WAYBEL_1.meetMap_apply hI hx hzN).symm⟩, hzX⟩
      exact hP.2.1 b (posetMeet N x z) z hbN (posetMeet_spec hI hx hzN).1 hzN
        (hblb _ (posetMeet_spec hI hx hzN).1 hfz_im) (posetMeet_spec hI hx hzN).2.2.1
    exact hm.2.2.2 b hbN hbx hb_infX

/-- `YELLOW13:12` (`Th12`): in a complete non-empty Poset, `x "/"` is meet-preserving. -/
theorem th12 {N : RelStr.{u}} (hNne : ¬ STRUCT_0.isEmpty N.toOneSorted)
    (hP : isPoset N) (hcomp : isCompletePoset N)
    {x : TarskiSet.{u}} (hx : x ∈ N.carrier) :
    WAYBEL_0.isMeetPreserving N N (WAYBEL_1.meetMap N x) := by
  intro a b ha hb
  have hsub : TARSKI.upair a b ⊆ N.carrier := fun w hw => (mem_upair_iff.mp hw).elim (· ▸ ha) (· ▸ hb)
  have hne : TARSKI.upair a b ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    (XBOOLE_0.empty_iff a).mp (h0 ▸ mem_upair_iff.mpr (Or.inl rfl))
  exact th11 hNne hP hcomp hx hsub hne

/-! ## Bases and Neighborhood Bases (`th13`–`th27`, `Def1`–`Def4`, `lm1`–`lm5`) -/

/-- `YELLOW13:13`: in an anti-discrete non-empty `TopStruct`, `{T.carrier}` is a `Basis of p`. -/
theorem th13 {T : TopStruct.{u}} (hAD : TDLAT_3.isAntiDiscrete T)
    {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    YELLOW_8.isBasisAt T p (TARSKI.singleton T.carrier) := by
  refine ⟨fun V hV => (ZFMISC_1.def1 _ _).mpr (mem_singleton_iff.mp hV ▸ fun _ h => h),
    fun V hV => by rw [mem_singleton_iff.mp hV, isOpen, hAD]; exact mem_upair_iff.mpr (Or.inr rfl),
    ⟨(SETFAM_1.th43 (fun V hV => (ZFMISC_1.def1 _ _).mpr (mem_singleton_iff.mp hV ▸ fun _ h => h)) hp).mpr (fun V hV => mem_singleton_iff.mp hV ▸ hp), fun S _ hSop hpS => ?_⟩⟩
  rw [isOpen, hAD, mem_upair_iff] at hSop
  rcases hSop with rfl | rfl
  · exact absurd hpS (XBOOLE_0.empty_iff _).mp
  · exact ⟨T.carrier, mem_singleton_iff.mpr rfl, fun _ h => h⟩

/-- `YELLOW13:14`: in an anti-discrete non-empty `TopStruct`, `{T.carrier}` is the unique `Basis of p`. -/
theorem th14 {T : TopStruct.{u}} (hAD : TDLAT_3.isAntiDiscrete T)
    {p D : TarskiSet.{u}} (hp : p ∈ T.carrier) (hD : YELLOW_8.isBasisAt T p D) :
    D = TARSKI.singleton T.carrier := by
  apply TARSKI.th1; intro V
  rw [mem_singleton_iff]
  constructor
  · intro hVD
    have hVop : isOpen T V := hD.2.1 V hVD
    have hpV : p ∈ V := (SETFAM_1.th43 hD.1 hp).mp hD.2.2.1 V hVD
    rw [isOpen, hAD, mem_upair_iff] at hVop
    rcases hVop with rfl | rfl
    · exact absurd hpV (XBOOLE_0.empty_iff _).mp
    · rfl
  · rintro rfl
    have hTop : isOpen T T.carrier := by rw [isOpen, hAD]; exact mem_upair_iff.mpr (Or.inr rfl)
    obtain ⟨V, hVD, hVsub⟩ := hD.2.2.2 T.carrier (fun _ h => h) hTop hp
    have hVop : isOpen T V := hD.2.1 V hVD
    have hpV : p ∈ V := (SETFAM_1.th43 hD.1 hp).mp hD.2.2.1 V hVD
    rw [isOpen, hAD, mem_upair_iff] at hVop
    rcases hVop with rfl | rfl
    · exact absurd hpV (XBOOLE_0.empty_iff _).mp
    · exact hVD

/-- `YELLOW13:15`: if `P` is a `Basis of T`, then `{A ∈ P | p ∈ A}` is a `Basis of p`. -/
theorem th15 {T : TopStruct.{u}} {P p : TarskiSet.{u}}
    (hP : CANTOR_1.isBasis T P) (hp : p ∈ T.carrier) :
    YELLOW_8.isBasisAt T p (AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => A ∈ P ∧ p ∈ A)) := by
  refine ⟨fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).1,
    fun A hA => hP.2.1 A ((AXIOMS.sep_iff _ _ _).mp hA).2.1,
    ⟨(SETFAM_1.th43 (fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).1) hp).mpr (fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).2.2), fun S _ hSop hpS => ?_⟩⟩
  have hSin : S ∈ CANTOR_1.UniCl T.carrier P := hP.2.2 S hSop
  obtain ⟨Y, _, hYP, hSY⟩ := (CANTOR_1.def1 hP.1).mp hSin
  rw [hSY] at hpS
  obtain ⟨A, hpA, hAY⟩ := (TARSKI.def4 Y p).mp hpS
  have hAP : A ∈ P := hYP A hAY
  refine ⟨A, (AXIOMS.sep_iff _ _ _).mpr ⟨hP.1 A hAP, hAP, hpA⟩, fun x hxA => ?_⟩
  rw [hSY]; exact (TARSKI.def4 Y x).mpr ⟨A, hxA, hAY⟩

/-- `YELLOW13:Lm1`: if `p ∈ Cl A` then `A` meets every member of every `Basis of p`. -/
theorem lm1 {T : TopStruct.{u}} {A p : TarskiSet.{u}}
    (_hA : A ⊆ T.carrier) (hp : p ∈ T.carrier) (hpCl : p ∈ Cl T A)
    {K Q : TarskiSet.{u}} (hK : YELLOW_8.isBasisAt T p K) (hQK : Q ∈ K) :
    XBOOLE_0.meets A Q := by
  have hQsub : Q ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (hK.1 Q hQK)
  have hQop : isOpen T Q := hK.2.1 Q hQK
  have hpQ : p ∈ Q := (SETFAM_1.th43 hK.1 hp).mp hK.2.2.1 Q hQK
  exact (PRE_TOPC.def7 hp).mp hpCl Q hQsub hQop hpQ

/-- `YELLOW13:Lm2`: if `A` meets every member of every `Basis of p`, then there exists a `Basis of p` whose members all meet `A`. -/
theorem lm2 {T : TopStruct.{u}} (_hT : isTopSpace T) {A p : TarskiSet.{u}} (hp : p ∈ T.carrier)
    (hall : ∀ K, YELLOW_8.isBasisAt T p K → ∀ Q, Q ∈ K → XBOOLE_0.meets A Q) :
    ∃ K, YELLOW_8.isBasisAt T p K ∧ ∀ Q, Q ∈ K → XBOOLE_0.meets A Q := by
  let K0 := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun G => isOpen T G ∧ p ∈ G)
  have hK0 : YELLOW_8.isBasisAt T p K0 :=
    ⟨fun G hG => ((AXIOMS.sep_iff _ _ _).mp hG).1,
     fun G hG => ((AXIOMS.sep_iff _ _ _).mp hG).2.1,
     ⟨(SETFAM_1.th43 (fun G hG => ((AXIOMS.sep_iff _ _ _).mp hG).1) hp).mpr (fun G hG => ((AXIOMS.sep_iff _ _ _).mp hG).2.2),
      fun S hS hSop hpS => ⟨S, (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hS, hSop, hpS⟩, fun _ h => h⟩⟩⟩
  exact ⟨K0, hK0, hall K0 hK0⟩

/-- `YELLOW13:Lm3`: if there is a `Basis of p` whose members all meet `A`, then `p ∈ Cl A`. -/
theorem lm3 {T : TopStruct.{u}} {A p : TarskiSet.{u}} (_hA : A ⊆ T.carrier) (hp : p ∈ T.carrier)
    (hex : ∃ K, YELLOW_8.isBasisAt T p K ∧ ∀ Q, Q ∈ K → XBOOLE_0.meets A Q) :
    p ∈ Cl T A := by
  obtain ⟨K, hK, hmeet⟩ := hex
  refine (PRE_TOPC.def7 hp).mpr fun G hG hGop hpG => ?_
  obtain ⟨Q, hQK, hQG⟩ := hK.2.2.2 G hG hGop hpG
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 (hmeet Q hQK)
  obtain ⟨hxA, hxQ⟩ := (XBOOLE_0.def4 _ _ _).mp hx
  exact fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ (XBOOLE_0.def4 _ _ _).mpr ⟨hxA, hQG x hxQ⟩)

/-- `YELLOW13:16`: `p ∈ Cl A ↔ ∀ K Basis of p, ∀ Q ∈ K, A meets Q`. -/
theorem th16 {T : TopStruct.{u}} (hT : isTopSpace T) {A p : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hp : p ∈ T.carrier) :
    p ∈ Cl T A ↔ ∀ K, YELLOW_8.isBasisAt T p K → ∀ Q, Q ∈ K → XBOOLE_0.meets A Q :=
  ⟨fun hpCl _ hK _ hQ => lm1 hA hp hpCl hK hQ, fun hall => lm3 hA hp (lm2 hT hp hall)⟩

/-- `YELLOW13:17`: `p ∈ Cl A ↔ ∃ K Basis of p, ∀ Q ∈ K, A meets Q`. -/
theorem th17 {T : TopStruct.{u}} (hT : isTopSpace T) {A p : TarskiSet.{u}}
    (hA : A ⊆ T.carrier) (hp : p ∈ T.carrier) :
    p ∈ Cl T A ↔ ∃ K, YELLOW_8.isBasisAt T p K ∧ ∀ Q, Q ∈ K → XBOOLE_0.meets A Q :=
  ⟨fun hpCl => lm2 hT hp (fun _ hK _ hQ => lm1 hA hp hpCl hK hQ), lm3 hA hp⟩

/-- `YELLOW13:def 1` (`Def1`): neighborhood `basis of p`. -/
def isLocalBasis (T : TopStruct.{u}) (p F : TarskiSet.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool T.carrier ∧
    ∀ A, A ⊆ T.carrier → p ∈ TOPS_1.Int T A → ∃ P, P ⊆ T.carrier ∧ P ∈ F ∧ p ∈ TOPS_1.Int T P ∧ P ⊆ A

/-- `YELLOW13:def 2`: compatibility of `isLocalBasis` with `a_neighborhood of p`. -/
theorem def2 {T : TopStruct.{u}} {p F : TarskiSet.{u}} (_hp : p ∈ T.carrier) :
    isLocalBasis T p F ↔
      F ⊆ ZFMISC_1.bool T.carrier ∧
        ∀ A, CONNSP_2.isNeighborhoodOfPoint T p A → ∃ P, CONNSP_2.isNeighborhoodOfPoint T p P ∧ P ∈ F ∧ P ⊆ A := by
  unfold isLocalBasis CONNSP_2.isNeighborhoodOfPoint
  constructor
  · rintro ⟨hF, hall⟩; refine ⟨hF, fun A ⟨hAsub, hpInt⟩ => ?_⟩
    obtain ⟨P, hPsub, hPF, hpP, hPA⟩ := hall A hAsub hpInt
    exact ⟨P, ⟨hPsub, hpP⟩, hPF, hPA⟩
  · rintro ⟨hF, hall⟩; refine ⟨hF, fun A hAsub hpInt => ?_⟩
    obtain ⟨P, ⟨hPsub, hpP⟩, hPF, hPA⟩ := hall A ⟨hAsub, hpInt⟩
    exact ⟨P, hPsub, hPF, hpP, hPA⟩

/-- `YELLOW13:18` (`Th18`): `bool T.carrier` is a `basis of p`. -/
theorem th18 (T : TopStruct.{u}) (p : TarskiSet.{u}) :
    isLocalBasis T p (ZFMISC_1.bool T.carrier) :=
  ⟨fun _ h => h, fun A hA hpA => ⟨A, hA, (ZFMISC_1.def1 _ _).mpr hA, hpA, fun _ h => h⟩⟩

/-- `YELLOW13:19` (`Th19`): every `basis of p` in a non-empty `TopSpace` is non-empty. -/
theorem th19 {T : TopStruct.{u}} (hT : isTopSpace T) {p P : TarskiSet.{u}}
    (hp : p ∈ T.carrier) (hP : isLocalBasis T p P) : P ≠ (∅ : TarskiSet.{u}) := by
  have hIntT : TOPS_1.Int T T.carrier = T.carrier := (TOPS_1.th23 hT (fun _ h => h)).1 hT.1
  obtain ⟨Q, _, hQP, _, _⟩ := hP.2 T.carrier (fun _ h => h) (hIntT.symm ▸ hp)
  exact fun h0 => (XBOOLE_0.empty_iff Q).mp (h0 ▸ hQP)

/-- `YELLOW13:def 3` (`Def3`): `P is correct` (contains exactly the neighborhoods of `p`). -/
def isCorrectBasis (T : TopStruct.{u}) (p P : TarskiSet.{u}) : Prop :=
  isLocalBasis T p P ∧ ∀ A, A ⊆ T.carrier → (A ∈ P ↔ p ∈ TOPS_1.Int T A)

/-- `YELLOW13:Lm4` / `Lm5` / `YELLOW13:20`: `{A ⊆ T | p ∈ Int A}` is a correct `basis of p`. -/
theorem th20 (T : TopStruct.{u}) (p : TarskiSet.{u}) :
    isCorrectBasis T p (AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A => p ∈ TOPS_1.Int T A)) := by
  refine ⟨⟨fun A hA => ((AXIOMS.sep_iff _ _ _).mp hA).1,
    fun A hA hpA => ⟨A, hA, (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hA, hpA⟩, hpA, fun _ h => h⟩⟩,
    fun A hA => ?_⟩
  rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨(ZFMISC_1.def1 _ _).mpr hA, h⟩⟩

/-- `YELLOW13:21`: in an anti-discrete non-empty `TopStruct`, `{T.carrier}` is a correct `basis of p`. -/
theorem th21 {T : TopStruct.{u}} (hT : isTopSpace T) (hAD : TDLAT_3.isAntiDiscrete T)
    {p : TarskiSet.{u}} (hp : p ∈ T.carrier) :
    isCorrectBasis T p (TARSKI.singleton T.carrier) := by
  have hIntT : TOPS_1.Int T T.carrier = T.carrier := (TOPS_1.th23 hT (fun _ h => h)).1 hT.1
  have hInt_eq : ∀ A, A ⊆ T.carrier → p ∈ TOPS_1.Int T A → A = T.carrier := by
    intro A hA hpInt
    have hIntOpen : isOpen T (TOPS_1.Int T A) := TOPS_1.Int_isOpen hT A
    rw [isOpen, hAD, mem_upair_iff] at hIntOpen
    rcases hIntOpen with h0 | hfull
    · exact absurd (h0 ▸ hpInt) (XBOOLE_0.empty_iff _).mp
    · exact XBOOLE_0.def10.mpr ⟨hA, hfull ▸ TOPS_1.th16 hA⟩
  refine ⟨⟨fun V hV => (ZFMISC_1.def1 _ _).mpr (mem_singleton_iff.mp hV ▸ fun _ h => h),
    fun A hA hpInt => ⟨T.carrier, fun _ h => h, mem_singleton_iff.mpr rfl, hIntT.symm ▸ hp, (hInt_eq A hA hpInt).symm ▸ fun _ h => h⟩⟩,
    fun A hA => ?_⟩
  rw [mem_singleton_iff]
  exact ⟨fun h => h.symm ▸ (hIntT.symm ▸ hp), hInt_eq A hA⟩

/-- `YELLOW13:22`: in an anti-discrete non-empty `TopStruct`, `{T.carrier}` is the unique correct `basis of p`. -/
theorem th22 {T : TopStruct.{u}} (hT : isTopSpace T) (hAD : TDLAT_3.isAntiDiscrete T)
    {p D : TarskiSet.{u}} (hp : p ∈ T.carrier) (hD : isCorrectBasis T p D) :
    D = TARSKI.singleton T.carrier := by
  have h21 := th21 hT hAD hp
  apply TARSKI.th1; intro A
  constructor
  · intro hADm
    have hAsub : A ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (hD.1.1 A hADm)
    exact (h21.2 A hAsub).mpr ((hD.2 A hAsub).mp hADm)
  · intro hAm
    have hAsub : A ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (h21.1.1 A hAm)
    exact (hD.2 A hAsub).mpr ((h21.2 A hAsub).mp hAm)

/-- `YELLOW13:23`: every `Basis of p` is a `basis of p`. -/
theorem th23 {T : TopStruct.{u}} (hT : isTopSpace T) {p P : TarskiSet.{u}}
    (hP : YELLOW_8.isBasisAt T p P) : isLocalBasis T p P := by
  refine ⟨hP.1, fun A hA hpInt => ?_⟩
  have hIntSub : TOPS_1.Int T A ⊆ T.carrier := XBOOLE_1.th1 (TOPS_1.th16 hA) hA
  have hpT : p ∈ T.carrier := hIntSub p hpInt
  obtain ⟨V, hVP, hVsub⟩ := hP.2.2.2 (TOPS_1.Int T A) hIntSub (TOPS_1.Int_isOpen hT A) hpInt
  have hVsubT : V ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (hP.1 V hVP)
  have hIntV : TOPS_1.Int T V = V := (TOPS_1.th23 hT hVsubT).1 (hP.2.1 V hVP)
  exact ⟨V, hVsubT, hVP, hIntV.symm ▸ (SETFAM_1.th43 hP.1 hpT).mp hP.2.2.1 V hVP, XBOOLE_1.th1 hVsub (TOPS_1.th16 hA)⟩

/-- `YELLOW13:def 4` (`Def4`): `basis of T`. -/
def isSpaceBasis (T : TopStruct.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ ZFMISC_1.bool T.carrier ∧ ∀ p, p ∈ T.carrier → isLocalBasis T p F

/-- `YELLOW13:24` (`Th24`): `bool T.carrier` is a `basis of T`. -/
theorem th24 (T : TopStruct.{u}) : isSpaceBasis T (ZFMISC_1.bool T.carrier) :=
  ⟨fun _ h => h, fun p _ => th18 T p⟩

/-- `YELLOW13:25` (`Th25`): every `basis of T` in a non-empty `TopSpace` is non-empty. -/
theorem th25 {T : TopStruct.{u}} (hT : isTopSpace T) (hne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {P : TarskiSet.{u}} (hP : isSpaceBasis T P) : P ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨p, hp⟩ := XBOOLE_0.th7 hne
  exact th19 hT hp (hP.2 p hp)

/-- `YELLOW13:26`: for any `basis of T`, `T.topology ⊆ UniCl (IntFam T P)`. -/
theorem th26 {T : TopStruct.{u}} (hT : isTopSpace T) {P : TarskiSet.{u}} (hP : isSpaceBasis T P) :
    T.topology ⊆ CANTOR_1.UniCl T.carrier (TDLAT_2.IntFam T P) := by
  have hIntFamSub : TDLAT_2.IntFam T P ⊆ ZFMISC_1.bool T.carrier := by
    intro B hB; exact ((AXIOMS.sep_iff _ _ _).mp hB).1
  intro U hU
  have hUsub : U ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family U hU)
  have hIntU : TOPS_1.Int T U = U := (TOPS_1.th23 hT hUsub).1 hU
  let Y := AXIOMS.sep (TDLAT_2.IntFam T P) (fun B => B ⊆ U)
  have hYsub : Y ⊆ TDLAT_2.IntFam T P := fun B hB => ((AXIOMS.sep_iff _ _ _).mp hB).1
  have hYfam : Y ⊆ ZFMISC_1.bool T.carrier := XBOOLE_1.th1 hYsub hIntFamSub
  have hUeq : U = TARSKI.union Y := by
    apply TARSKI.th1; intro p
    rw [TARSKI.def4]
    constructor
    · intro hpU
      have hpT : p ∈ T.carrier := hUsub p hpU
      obtain ⟨Q, hQsub, hQP, hpIntQ, hQU⟩ := (hP.2 p hpT).2 U hUsub (hIntU.symm ▸ hpU)
      have hIntQ_in : TOPS_1.Int T Q ∈ TDLAT_2.IntFam T P :=
        TDLAT_2.mem_IntFam_iff.mpr ⟨Q, hQsub, rfl, hQP⟩
      have hIntQ_sub : TOPS_1.Int T Q ⊆ U := XBOOLE_1.th1 (TOPS_1.th16 hQsub) hQU
      exact ⟨TOPS_1.Int T Q, hpIntQ, (AXIOMS.sep_iff _ _ _).mpr ⟨hIntQ_in, hIntQ_sub⟩⟩
    · rintro ⟨B, hpB, hBY⟩
      exact ((AXIOMS.sep_iff _ _ _).mp hBY).2 p hpB
  exact (CANTOR_1.def1 hIntFamSub).mpr ⟨Y, hYfam, hYsub, hUeq⟩

/-- `YELLOW13:27`: every `Basis of T` is a `basis of T`. -/
theorem th27 {T : TopStruct.{u}} (hT : isTopSpace T) {P : TarskiSet.{u}} (hP : CANTOR_1.isBasis T P) :
    isSpaceBasis T P := by
  refine ⟨hP.1, fun p hp => ?_⟩
  have hBp := th15 hP hp
  have hloc := th23 hT hBp
  refine ⟨hP.1, fun A hA hpInt => ?_⟩
  obtain ⟨Q, hQsub, hQmem, hpQ, hQA⟩ := hloc.2 A hA hpInt
  exact ⟨Q, hQsub, ((AXIOMS.sep_iff _ _ _).mp hQmem).2.1, hpQ, hQA⟩

/-! ## Topological Semilattices (`Def5`, `th28`) -/

/-- `YELLOW13:def 5` (`Def5`): `T is topological_semilattice` iff `inf_op T` is continuous `[:T, T:] → T`. -/
def isTopologicalSemilattice (T : WAYBEL_9.TopRelStr.{u}) : Prop :=
  isContinuous (BORSUK_1.prodTop T.toTopStruct T.toTopStruct) T.toTopStruct (WAYBEL_2.inf_op T.toRelStr)

/-- Cluster registration: every reflexive 1-element `TopSpace`-like `TopRelStr` is a topological semilattice. -/
theorem trivial_reflexive_isTopologicalSemilattice {T : WAYBEL_9.TopRelStr.{u}}
    (hT : isTopSpace T.toTopStruct) (hRefl : isReflexive T.toRelStr)
    (h1 : ∃ x0, T.carrier = TARSKI.singleton x0) :
    isTopologicalSemilattice T := by
  obtain ⟨x0, hx0⟩ := h1
  have hx0_mem : x0 ∈ T.carrier := hx0.symm ▸ mem_singleton_iff.mpr rfl
  have hI : withInfima T.toRelStr := ⟨fun h0 => (XBOOLE_0.empty_iff x0).mp (h0 ▸ hx0_mem),
    fun a b ha hb => by
      have ha0 : a = x0 := mem_singleton_iff.mp (hx0 ▸ ha)
      have hb0 : b = x0 := mem_singleton_iff.mp (hx0 ▸ hb)
      rw [ha0, hb0]; exact ⟨x0, hx0_mem, hRefl x0 hx0_mem, hRefl x0 hx0_mem, fun z hz h _ => h⟩⟩
  have hP := BORSUK_1.prodTop_isTopSpace hT hT
  have hinf_fn := WAYBEL_2.inf_op_isFunctionOf hI
  have hdom : RELAT_1.dom (WAYBEL_2.inf_op T.toRelStr) = (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).carrier :=
    hinf_fn.2.1 (fun h0 => (XBOOLE_0.empty_iff x0).mp (h0 ▸ hx0_mem))
  intro P hPsub hPcl
  by_cases hP0 : P = (∅ : TarskiSet.{u})
  · have hpre0 : RELAT_1.invimage (WAYBEL_2.inf_op T.toRelStr) P = ∅ := by
      rw [hP0]; apply TARSKI.th1; intro w; rw [RELAT_1.def14]
      exact ⟨fun ⟨_, _, h⟩ => absurd h (XBOOLE_0.empty_iff _).mp, fun h => absurd h (XBOOLE_0.empty_iff _).mp⟩
    rw [hpre0]; exact empty_isClosed hP
  · obtain ⟨y, hyP⟩ := XBOOLE_0.th7 hP0
    have hy0 : y = x0 := mem_singleton_iff.mp (hx0 ▸ hPsub y hyP)
    have hPx0 : x0 ∈ P := hy0 ▸ hyP
    have hprefull : RELAT_1.invimage (WAYBEL_2.inf_op T.toRelStr) P = (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).carrier := by
      apply TARSKI.th1; intro w; rw [RELAT_1.def14]
      constructor
      · rintro ⟨z, hwz, _⟩; exact hdom ▸ ((FUNCT_1.th1 hinf_fn.1.1.2).mp hwz).1
      · intro hw
        obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hw
        have hmem : posetMeet T.toRelStr a b ∈ T.carrier := (posetMeet_spec hI ha hb).1
        have heq0 : posetMeet T.toRelStr a b = x0 := mem_singleton_iff.mp (hx0 ▸ hmem)
        refine ⟨x0, ?_, hPx0⟩
        rw [← heq0, ← WAYBEL_2.inf_op_apply hI ha hb]
        exact (FUNCT_1.th1 hinf_fn.1.1.2).mpr ⟨hdom.symm ▸ hw, rfl⟩
    rw [hprefull, isClosed_iff_compl_open]
    have hc : compl (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).toOneSorted
        (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).carrier = ∅ := by
      apply TARSKI.th1; intro w; rw [mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ => absurd h1 h2, fun h => absurd h (XBOOLE_0.empty_iff _).mp⟩
    rw [hc]; exact empty_isOpen hP

/-- `YELLOW13:28` (`Th28`): in a topological semilattice `T`, `x "/"` (`meetMap`) is continuous. -/
theorem th28 {T : WAYBEL_9.TopRelStr.{u}} (hT : isTopSpace T.toTopStruct)
    (hI : withInfima T.toRelStr) (hTS : isTopologicalSemilattice T)
    {x : TarskiSet.{u}} (hx : x ∈ T.carrier) :
    isContinuous T.toTopStruct T.toTopStruct (WAYBEL_1.meetMap T.toRelStr x) := by
  have hTne : ¬ STRUCT_0.isEmpty T.toOneSorted := fun h0 => (XBOOLE_0.empty_iff x).mp (h0 ▸ hx)
  have hinf_fn := WAYBEL_2.inf_op_isFunctionOf hI
  have hm_fn := WAYBEL_1.meetMap_isFunctionOf hI hx
  have hinf_dom : RELAT_1.dom (WAYBEL_2.inf_op T.toRelStr) = (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).carrier :=
    hinf_fn.2.1 hTne
  have hm_dom : RELAT_1.dom (WAYBEL_1.meetMap T.toRelStr x) = T.carrier := hm_fn.2.1 hTne
  intro P hPsub hPcl
  have hU_cl : isClosed (BORSUK_1.prodTop T.toTopStruct T.toTopStruct)
      (RELAT_1.invimage (WAYBEL_2.inf_op T.toRelStr) P) := hTS P hPsub hPcl
  -- Preimage of P under meetMap x is the slice {y ∈ T | (x, y) ∈ preimage inf_op P}
  -- Its complement in T is {y ∈ T | (x, y) ∈ compl (preimage inf_op P)}, which is open!
  rw [isClosed_iff_compl_open]
  have hU_open : isOpen (BORSUK_1.prodTop T.toTopStruct T.toTopStruct)
      (compl (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).toOneSorted
        (RELAT_1.invimage (WAYBEL_2.inf_op T.toRelStr) P)) := hU_cl
  obtain ⟨A, hAsub, hUeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hU_open).2
  -- Collect all open V2 ⊆ T such that ∃ V1 open with x ∈ V1 and V1 × V2 ∈ A
  let F := AXIOMS.sep T.topology (fun V2 => ∃ V1, isOpen T.toTopStruct V1 ∧ x ∈ V1 ∧ ZFMISC_1.product V1 V2 ∈ A)
  have hFsub : F ⊆ T.topology := fun V hV => ((AXIOMS.sep_iff _ _ _).mp hV).1
  have hFfam : F ⊆ ZFMISC_1.bool T.carrier := fun V hV => T.topology_family V (hFsub V hV)
  have hslice_eq : compl T.toOneSorted (RELAT_1.invimage (WAYBEL_1.meetMap T.toRelStr x) P) = TARSKI.union F := by
    apply TARSKI.th1; intro y
    rw [mem_compl_iff, TARSKI.def4]
    constructor
    · rintro ⟨hyT, hynot⟩
      have hxy_in : TARSKI.pair x y ∈ compl (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).toOneSorted
          (RELAT_1.invimage (WAYBEL_2.inf_op T.toRelStr) P) := by
        rw [mem_compl_iff]
        refine ⟨ZFMISC_1.th87.mpr ⟨hx, hyT⟩, fun hpre => hynot ?_⟩
        obtain ⟨z, hxz, hzP⟩ := (RELAT_1.def14 _ _ _).mp hpre
        have hz_eq : z = posetMeet T.toRelStr x y := by
          rw [((FUNCT_1.th1 hinf_fn.1.1.2).mp hxz).2, WAYBEL_2.inf_op_apply hI hx hyT]
        rw [RELAT_1.def14]
        refine ⟨z, (FUNCT_1.th1 hm_fn.1.1.2).mpr ⟨hm_dom.symm ▸ hyT, ?_⟩, hzP⟩
        rw [WAYBEL_1.meetMap_apply hI hx hyT, hz_eq]
      rw [hUeq, TARSKI.def4] at hxy_in
      obtain ⟨R, hxyR, hRA⟩ := hxy_in
      obtain ⟨V1, V2, hV1op, hV2op, rfl⟩ := (BORSUK_1.mem_prodRects hT hT).mp (hAsub R hRA)
      obtain ⟨hxV1, hyV2⟩ := ZFMISC_1.th87.mp hxyR
      exact ⟨V2, hyV2, (AXIOMS.sep_iff _ _ _).mpr ⟨hV2op, V1, hV1op, hxV1, hRA⟩⟩
    · rintro ⟨V2, hyV2, hV2F⟩
      obtain ⟨hV2op, V1, _, hxV1, hRA⟩ := (AXIOMS.sep_iff _ _ _).mp hV2F
      have hyT : y ∈ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family V2 hV2op) y hyV2
      have hxyU : TARSKI.pair x y ∈ compl (BORSUK_1.prodTop T.toTopStruct T.toTopStruct).toOneSorted
          (RELAT_1.invimage (WAYBEL_2.inf_op T.toRelStr) P) := by
        rw [hUeq, TARSKI.def4]; exact ⟨ZFMISC_1.product V1 V2, ZFMISC_1.th87.mpr ⟨hxV1, hyV2⟩, hRA⟩
      have hxy_not : TARSKI.pair x y ∉ RELAT_1.invimage (WAYBEL_2.inf_op T.toRelStr) P :=
        (mem_compl_iff.mp hxyU).2
      refine ⟨hyT, fun hpre => hxy_not ?_⟩
      obtain ⟨z, hyz, hzP⟩ := (RELAT_1.def14 _ _ _).mp hpre
      have hz_eq : z = posetMeet T.toRelStr x y := by
        rw [((FUNCT_1.th1 hm_fn.1.1.2).mp hyz).2, WAYBEL_1.meetMap_apply hI hx hyT]
      rw [RELAT_1.def14]
      refine ⟨z, (FUNCT_1.th1 hinf_fn.1.1.2).mpr ⟨hinf_dom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hyT⟩, ?_⟩, hzP⟩
      rw [WAYBEL_2.inf_op_apply hI hx hyT, hz_eq]
  rw [hslice_eq]; exact hT.2.1 F hFfam hFsub

end YELLOW13
