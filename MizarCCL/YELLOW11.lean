/-
Copyright (c) 1998-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/yellow11.miz.
Authors: Adam Naumowicz (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.WELLORD1
public import MizarCCL.WELLORD2
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_5
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1

@[expose] public section

universe u

namespace YELLOW11

open ORDERS_2 LATTICE3

/-! ## Local Lattice & Set Helpers -/

private theorem mem_upair_iff {a b x : TarskiSet.{u}} :
    x ∈ TARSKI.upair a b ↔ x = a ∨ x = b :=
  TARSKI.def2 a b x

private theorem mem_singleton_iff {a x : TarskiSet.{u}} :
    x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem num0_ne_num1 : (CARD_1.num0 : TarskiSet.{u}) ≠ CARD_1.num1 := by
  intro h
  have h0 : (CARD_1.num0 : TarskiSet.{u}) ∈ CARD_1.num1 := by
    rw [CARD_1.th49]; exact (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h0
  exact (XBOOLE_0.empty_iff CARD_1.num0).mp h0

private theorem num0_ne_num2 : (CARD_1.num0 : TarskiSet.{u}) ≠ CARD_1.num2 := by
  intro h
  have h0 : (CARD_1.num0 : TarskiSet.{u}) ∈ CARD_1.num2 := by
    rw [CARD_1.th50]; exact (TARSKI.def2 _ _ _).mpr (Or.inl rfl)
  rw [← h] at h0
  exact (XBOOLE_0.empty_iff CARD_1.num0).mp h0

private theorem num1_ne_num2 : (CARD_1.num1 : TarskiSet.{u}) ≠ CARD_1.num2 := by
  intro h
  have h1 : (CARD_1.num1 : TarskiSet.{u}) ∈ CARD_1.num2 := by
    rw [CARD_1.th50]; exact (TARSKI.def2 _ _ _).mpr (Or.inr rfl)
  rw [← h] at h1
  have h1' : (CARD_1.num1 : TarskiSet.{u}) ∈ TARSKI.singleton CARD_1.num0 := CARD_1.th49 ▸ h1
  exact num0_ne_num1 ((TARSKI.def1 _ _).mp h1').symm

private theorem join_mem {L : RelStr.{u}} (hS : withSuprema L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    posetJoin L a b ∈ L.carrier :=
  (posetJoin_spec hS ha hb).1

private theorem meet_mem {L : RelStr.{u}} (hI : withInfima L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    posetMeet L a b ∈ L.carrier :=
  (posetMeet_spec hI ha hb).1

private theorem join_comm {L : RelStr.{u}} (ha : isAntisymmetric L) (hS : withSuprema L)
    {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    posetJoin L a b = posetJoin L b a := by
  have hab := posetJoin_spec hS ham hbm
  have hba := posetJoin_spec hS hbm ham
  exact ha _ _ hab.1 hba.1 (hab.2.2.2 _ hba.1 hba.2.2.1 hba.2.1) (hba.2.2.2 _ hab.1 hab.2.2.1 hab.2.1)

private theorem meet_comm {L : RelStr.{u}} (ha : isAntisymmetric L) (hI : withInfima L)
    {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    posetMeet L a b = posetMeet L b a := by
  have hab := posetMeet_spec hI ham hbm
  have hba := posetMeet_spec hI hbm ham
  exact ha _ _ hab.1 hba.1 (hba.2.2.2 _ hab.1 hab.2.2.1 hab.2.1) (hab.2.2.2 _ hba.1 hba.2.2.1 hba.2.1)

private theorem join_assoc {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hS : withSuprema L) {a b c : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) :
    posetJoin L (posetJoin L a b) c = posetJoin L a (posetJoin L b c) := by
  have hab := posetJoin_spec hS ham hbm
  have hbc := posetJoin_spec hS hbm hcm
  have hl := posetJoin_spec hS hab.1 hcm
  have hr := posetJoin_spec hS ham hbc.1
  have h1 : le L (posetJoin L (posetJoin L a b) c) (posetJoin L a (posetJoin L b c)) :=
    hl.2.2.2 _ hr.1
      (hab.2.2.2 _ hr.1 hr.2.1 (ht _ _ _ hbm hbc.1 hr.1 hbc.2.1 hr.2.2.1))
      (ht _ _ _ hcm hbc.1 hr.1 hbc.2.2.1 hr.2.2.1)
  have h2 : le L (posetJoin L a (posetJoin L b c)) (posetJoin L (posetJoin L a b) c) :=
    hr.2.2.2 _ hl.1
      (ht _ _ _ ham hab.1 hl.1 hab.2.1 hl.2.1)
      (hbc.2.2.2 _ hl.1 (ht _ _ _ hbm hab.1 hl.1 hab.2.2.1 hl.2.1) hl.2.2.1)
  exact ha _ _ hl.1 hr.1 h1 h2

private theorem meet_assoc {L : RelStr.{u}} (ht : isTransitive L) (ha : isAntisymmetric L)
    (hI : withInfima L) {a b c : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) :
    posetMeet L (posetMeet L a b) c = posetMeet L a (posetMeet L b c) := by
  have hab := posetMeet_spec hI ham hbm
  have hbc := posetMeet_spec hI hbm hcm
  have hl := posetMeet_spec hI hab.1 hcm
  have hr := posetMeet_spec hI ham hbc.1
  have h1 : le L (posetMeet L (posetMeet L a b) c) (posetMeet L a (posetMeet L b c)) :=
    hr.2.2.2 _ hl.1
      (ht _ _ _ hl.1 hab.1 ham hl.2.1 hab.2.1)
      (hbc.2.2.2 _ hl.1 (ht _ _ _ hl.1 hab.1 hbm hl.2.1 hab.2.2.1) hl.2.2.1)
  have h2 : le L (posetMeet L a (posetMeet L b c)) (posetMeet L (posetMeet L a b) c) :=
    hl.2.2.2 _ hr.1
      (hab.2.2.2 _ hr.1 hr.2.1 (ht _ _ _ hr.1 hbc.1 hbm hr.2.2.1 hbc.2.1))
      (ht _ _ _ hr.1 hbc.1 hcm hr.2.2.1 hbc.2.2.1)
  exact ha _ _ hl.1 hr.1 h1 h2

private theorem absorb_join_meet {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hS : withSuprema L) (hI : withInfima L) {a b : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    posetJoin L a (posetMeet L a b) = a := by
  have hab := posetMeet_spec hI ham hbm
  exact ((YELLOW_0.th24 ha hr hS ham hab.1).mpr hab.2.1).symm

private theorem absorb_meet_join {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hS : withSuprema L) (hI : withInfima L) {a b : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    posetMeet L a (posetJoin L a b) = a := by
  have hab := posetJoin_spec hS ham hbm
  exact ((YELLOW_0.th23 ha hI ham hab.1 ham).mpr ⟨hr a ham, hab.2.1, fun _ _ h _ => h⟩).symm

private theorem meet_eq_left_iff {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hI : withInfima L) {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    posetMeet L a b = a ↔ le L a b := by
  constructor
  · intro h
    have hm := posetMeet_spec hI ham hbm
    rw [h] at hm; exact hm.2.2.1
  · intro hle
    exact ((YELLOW_0.th23 ha hI ham hbm ham).mpr ⟨hr a ham, hle, fun _ _ h _ => h⟩).symm

private theorem join_eq_right_iff {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hS : withSuprema L) {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    posetJoin L a b = b ↔ le L a b := by
  rw [join_comm ha hS ham hbm]
  exact ⟨fun h => (YELLOW_0.th24 ha hr hS hbm ham).mp h.symm,
         fun h => ((YELLOW_0.th24 ha hr hS hbm ham).mpr h).symm⟩

private theorem join_mono {L : RelStr.{u}} (ht : isTransitive L) (hS : withSuprema L)
    {a b c d : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hc : c ∈ L.carrier) (hd : d ∈ L.carrier) (hac : le L a c) (hbd : le L b d) :
    le L (posetJoin L a b) (posetJoin L c d) := by
  have hab := posetJoin_spec hS ha hb
  have hcd := posetJoin_spec hS hc hd
  exact hab.2.2.2 _ hcd.1 (ht _ _ _ ha hc hcd.1 hac hcd.2.1) (ht _ _ _ hb hd hcd.1 hbd hcd.2.2.1)

private theorem meet_mono {L : RelStr.{u}} (ht : isTransitive L) (hI : withInfima L)
    {a b c d : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hc : c ∈ L.carrier) (hd : d ∈ L.carrier) (hac : le L a c) (hbd : le L b d) :
    le L (posetMeet L a b) (posetMeet L c d) := by
  have hab := posetMeet_spec hI ha hb
  have hcd := posetMeet_spec hI hc hd
  exact hcd.2.2.2 _ hab.1 (ht _ _ _ hab.1 ha hc hab.2.1 hac) (ht _ _ _ hab.1 hb hd hab.2.2.1 hbd)

/-! ## Preliminaries (`th1`–`th8`, `lm1`) -/

/-- `YELLOW11:1`: `3 = {0, 1, 2}`. -/
theorem th1 :
    (CARD_1.num3 : TarskiSet.{u}) = ENUMSET1.enumset3 CARD_1.num0 CARD_1.num1 CARD_1.num2 :=
  CARD_1.th51

/-- `YELLOW11:2` (`Th2`): `2 \ 1 = {1}`. -/
theorem th2 :
    (CARD_1.num2 : TarskiSet.{u}) \ CARD_1.num1 = TARSKI.singleton CARD_1.num1 := by
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def5, mem_singleton_iff]
  constructor
  · rintro ⟨h2, h1⟩
    rw [CARD_1.th50, mem_upair_iff] at h2
    rw [CARD_1.th49, mem_singleton_iff] at h1
    rcases h2 with rfl | rfl
    · exact absurd rfl h1
    · rfl
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [CARD_1.th50]; exact mem_upair_iff.mpr (Or.inr rfl)
    · intro h1; have h1' : (CARD_1.num1 : TarskiSet.{u}) ∈ TARSKI.singleton CARD_1.num0 := CARD_1.th49 ▸ h1
      exact num0_ne_num1 (mem_singleton_iff.mp h1').symm

/-- `YELLOW11:3` (`Th3`): `3 \ 1 = {1, 2}`. -/
theorem th3 :
    (CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num1 = TARSKI.upair CARD_1.num1 CARD_1.num2 := by
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def5, mem_upair_iff]
  constructor
  · rintro ⟨h3, h1⟩
    rw [CARD_1.th51, ENUMSET1.def1] at h3
    rw [CARD_1.th49, mem_singleton_iff] at h1
    rcases h3 with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [CARD_1.th51]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl))
      · intro h1; have h1' : (CARD_1.num1 : TarskiSet.{u}) ∈ TARSKI.singleton CARD_1.num0 := CARD_1.th49 ▸ h1
        exact num0_ne_num1 (mem_singleton_iff.mp h1').symm
    · refine ⟨?_, ?_⟩
      · rw [CARD_1.th51]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl))
      · rw [CARD_1.th49, mem_singleton_iff]; exact num0_ne_num2.symm

/-- `YELLOW11:4` (`Th4`): `3 \ 2 = {2}`. -/
theorem th4 :
    (CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2 = TARSKI.singleton CARD_1.num2 := by
  apply TARSKI.th1; intro x
  rw [XBOOLE_0.def5, mem_singleton_iff]
  constructor
  · rintro ⟨h3, h2⟩
    rw [CARD_1.th51, ENUMSET1.def1] at h3
    rw [CARD_1.th50, mem_upair_iff] at h2
    rcases h3 with rfl | rfl | rfl
    · exact absurd (Or.inl rfl) h2
    · exact absurd (Or.inr rfl) h2
    · rfl
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [CARD_1.th51]; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inr rfl))
    · intro h2; have h2' : (CARD_1.num2 : TarskiSet.{u}) ∈ TARSKI.upair CARD_1.num0 CARD_1.num1 := CARD_1.th50 ▸ h2
      rcases mem_upair_iff.mp h2' with h | h
      · exact num0_ne_num2 h.symm
      · exact num1_ne_num2 h.symm

/-- `YELLOW11:Lm1`: `3 \ 2 ⊆ 3 \ 1`. -/
theorem lm1 :
    ((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2) ⊆ (CARD_1.num3 \ CARD_1.num1) := by
  rw [th4, th3]
  intro x hx
  rw [mem_singleton_iff] at hx
  exact mem_upair_iff.mpr (Or.inr hx)

/-- `YELLOW11:5` (`Th5`): `a ⊓ b = b ↔ a ⊔ b = a`. -/
theorem th5 {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hS : withSuprema L) {a b : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    posetMeet L a b = b ↔ posetJoin L a b = a := by
  rw [meet_comm ha hI ham hbm, meet_eq_left_iff hr ha hI hbm ham]
  exact ⟨fun h => ((YELLOW_0.th24 ha hr hS ham hbm).mpr h).symm,
         fun h => (YELLOW_0.th24 ha hr hS ham hbm).mp h.symm⟩

/-- `YELLOW11:6` (`Th6`): `(a ⊓ b) ⊔ (a ⊓ c) ≤ a ⊓ (b ⊔ c)`. -/
theorem th6 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    le L (posetJoin L (posetMeet L a b) (posetMeet L a c)) (posetMeet L a (posetJoin L b c)) := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1
  have hab := posetMeet_spec hI ha hb
  have hac := posetMeet_spec hI ha hc
  have hbc := posetJoin_spec hS hb hc
  have hl := posetJoin_spec hS hab.1 hac.1
  have hr_spec := posetMeet_spec hI ha hbc.1
  exact hl.2.2.2 _ hr_spec.1
    (meet_mono ht hI ha hb ha hbc.1 (hr a ha) hbc.2.1)
    (meet_mono ht hI ha hc ha hbc.1 (hr a ha) hbc.2.2.1)

/-- `YELLOW11:7` (`Th7`): `a ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ (a ⊔ c)`. -/
theorem th7 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    le L (posetJoin L a (posetMeet L b c)) (posetMeet L (posetJoin L a b) (posetJoin L a c)) := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1
  have hbc := posetMeet_spec hI hb hc
  have hab := posetJoin_spec hS ha hb
  have hac := posetJoin_spec hS ha hc
  have hl := posetJoin_spec hS ha hbc.1
  have hr_spec := posetMeet_spec hI hab.1 hac.1
  exact hr_spec.2.2.2 _ hl.1
    (join_mono ht hS ha hbc.1 ha hb (hr a ha) hbc.2.1)
    (join_mono ht hS ha hbc.1 ha hc (hr a ha) hbc.2.2.1)

/-- `YELLOW11:8` (`Th8`): modular inequality: `a ≤ c → a ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c`. -/
theorem th8 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {a b c : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) (hac : le L a c) :
    le L (posetJoin L a (posetMeet L b c)) (posetMeet L (posetJoin L a b) c) := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1
  have hbc := posetMeet_spec hI hb hc
  have hab := posetJoin_spec hS ha hb
  have hl := posetJoin_spec hS ha hbc.1
  have hr_spec := posetMeet_spec hI hab.1 hc
  exact hr_spec.2.2.2 _ hl.1
    (join_mono ht hS ha hbc.1 ha hb (hr a ha) hbc.2.1)
    (hl.2.2.2 _ hc hac hbc.2.2.1)

/-! ## Pentagon Lattice `N_5` and Diamond Lattice `M_3` (`Def1`–`Def2`, `th9`–`th10`) -/

/-- Full sublattice predicate (`full Sublattice of L` in Mizar). -/
def isFullSublattice (L K : RelStr.{u}) : Prop :=
  YELLOW_0.isSubRelStr L K ∧ YELLOW_0.isFull L K ∧
    YELLOW_0.isMeetInheriting L K ∧ YELLOW_0.isJoinInheriting L K

/-- `YELLOW11:def 1`: the pentagon lattice `N_5 = InclPoset {0, 3 \ 1, 2, 3 \ 2, 3}`. -/
noncomputable def N_5 : RelStr.{u} :=
  YELLOW_1.InclPoset
    (ENUMSET1.enumset5 CARD_1.num0 (CARD_1.num3 \ CARD_1.num1) CARD_1.num2
      (CARD_1.num3 \ CARD_1.num2) CARD_1.num3)

/-- `YELLOW11:def 2`: the diamond lattice `M_3 = InclPoset {0, 1, 2 \ 1, 3 \ 2, 3}`. -/
noncomputable def M_3 : RelStr.{u} :=
  YELLOW_1.InclPoset
    (ENUMSET1.enumset5 CARD_1.num0 CARD_1.num1 (CARD_1.num2 \ CARD_1.num1)
      (CARD_1.num3 \ CARD_1.num2) CARD_1.num3)

private theorem N_5_nonEmpty : ¬ STRUCT_0.isEmpty (N_5.{u}).toOneSorted := by
  intro he
  exact (XBOOLE_0.empty_iff (CARD_1.num0 : TarskiSet.{u})).mp
    (he ▸ (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl))

private theorem M_3_nonEmpty : ¬ STRUCT_0.isEmpty (M_3.{u}).toOneSorted := by
  intro he
  exact (XBOOLE_0.empty_iff (CARD_1.num0 : TarskiSet.{u})).mp
    (he ▸ (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl))

private theorem inclPoset_isPoset (X : TarskiSet.{u}) :
    isPoset (YELLOW_1.InclPoset X) := by
  have h1 := YELLOW_1.th1 X
  refine ⟨fun x hx => ?_, fun x y z hx hy hz hxy hyz => ?_, fun x y hx hy hxy hyx => ?_⟩
  · have hne : X ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      (XBOOLE_0.empty_iff x).mp (h0 ▸ h1.1 ▸ hx)
    exact (YELLOW_1.th3 hne hx hx).mpr (fun _ hw => hw)
  · have hne : X ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      (XBOOLE_0.empty_iff x).mp (h0 ▸ h1.1 ▸ hx)
    exact (YELLOW_1.th3 hne hx hz).mpr (XBOOLE_1.th1 ((YELLOW_1.th3 hne hx hy).mp hxy) ((YELLOW_1.th3 hne hy hz).mp hyz))
  · have hne : X ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      (XBOOLE_0.empty_iff x).mp (h0 ▸ h1.1 ▸ hx)
    exact XBOOLE_0.def10.mpr ⟨(YELLOW_1.th3 hne hx hy).mp hxy, (YELLOW_1.th3 hne hy hx).mp hyx⟩

/-- Cluster registration: `N_5` is a Poset. -/
theorem N_5_isPoset : isPoset (N_5.{u}) := inclPoset_isPoset _

/-- Cluster registration: `M_3` is a Poset. -/
theorem M_3_isPoset : isPoset (M_3.{u}) := inclPoset_isPoset _

private theorem N_5_le_iff {x y : TarskiSet.{u}}
    (hx : x ∈ (N_5.{u}).carrier) (hy : y ∈ (N_5.{u}).carrier) :
    le N_5 x y ↔ x ⊆ y :=
  YELLOW_1.th3 N_5_nonEmpty hx hy

private theorem M_3_le_iff {x y : TarskiSet.{u}}
    (hx : x ∈ (M_3.{u}).carrier) (hy : y ∈ (M_3.{u}).carrier) :
    le M_3 x y ↔ x ⊆ y :=
  YELLOW_1.th3 M_3_nonEmpty hx hy

private theorem num0_sub (X : TarskiSet.{u}) : (CARD_1.num0 : TarskiSet.{u}) ⊆ X := XBOOLE_1.th2
private theorem num1_sub_num3 : (CARD_1.num1 : TarskiSet.{u}) ⊆ CARD_1.num3 := by
  rw [CARD_1.th49, CARD_1.th51]; intro w hw
  rw [mem_singleton_iff] at hw; exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inl hw)
private theorem num2_sub_num3 : (CARD_1.num2 : TarskiSet.{u}) ⊆ CARD_1.num3 := by
  rw [CARD_1.th50, CARD_1.th51]; intro w hw
  rcases mem_upair_iff.mp hw with rfl | rfl
  · exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inl rfl)
  · exact (ENUMSET1.def1 _ _ _ _).mpr (Or.inr (Or.inl rfl))
private theorem diff_sub_num3 (A : TarskiSet.{u}) : (CARD_1.num3 \ A) ⊆ CARD_1.num3 := XBOOLE_1.th36
private theorem num2_diff_num1_sub_num3 : ((CARD_1.num2 : TarskiSet.{u}) \ CARD_1.num1) ⊆ CARD_1.num3 :=
  XBOOLE_1.th1 XBOOLE_1.th36 num2_sub_num3

private theorem N_5_mem_0 : (CARD_1.num0 : TarskiSet.{u}) ∈ (N_5.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl)
private theorem N_5_mem_31 : ((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num1) ∈ (N_5.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl))
private theorem N_5_mem_2 : (CARD_1.num2 : TarskiSet.{u}) ∈ (N_5.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
private theorem N_5_mem_32 : ((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2) ∈ (N_5.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
private theorem N_5_mem_3 : (CARD_1.num3 : TarskiSet.{u}) ∈ (N_5.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem M_3_mem_0 : (CARD_1.num0 : TarskiSet.{u}) ∈ (M_3.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl)
private theorem M_3_mem_1 : (CARD_1.num1 : TarskiSet.{u}) ∈ (M_3.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl))
private theorem M_3_mem_21 : ((CARD_1.num2 : TarskiSet.{u}) \ CARD_1.num1) ∈ (M_3.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
private theorem M_3_mem_32 : ((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2) ∈ (M_3.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
private theorem M_3_mem_3 : (CARD_1.num3 : TarskiSet.{u}) ∈ (M_3.{u}).carrier :=
  (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem incl_inf_of_sub {P : RelStr.{u}} (hP : ∀ a b, a ∈ P.carrier → b ∈ P.carrier → (le P a b ↔ a ⊆ b))
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) (hxy : x ⊆ y) :
    ∃ z, z ∈ P.carrier ∧ le P z x ∧ le P z y ∧ ∀ z', z' ∈ P.carrier → le P z' x → le P z' y → le P z' z :=
  ⟨x, hx, (hP x x hx hx).mpr (fun _ h => h), (hP x y hx hy).mpr hxy, fun _ _ h _ => h⟩

private theorem incl_sup_of_sub {P : RelStr.{u}} (hP : ∀ a b, a ∈ P.carrier → b ∈ P.carrier → (le P a b ↔ a ⊆ b))
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) (hxy : x ⊆ y) :
    ∃ z, z ∈ P.carrier ∧ le P x z ∧ le P y z ∧ ∀ z', z' ∈ P.carrier → le P x z' → le P y z' → le P z z' :=
  ⟨y, hy, (hP x y hx hy).mpr hxy, (hP y y hy hy).mpr (fun _ h => h), fun _ _ _ h => h⟩

private theorem not_sub_31_2 : ¬ (((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num1) ⊆ CARD_1.num2) := by
  intro h
  have h2 : (CARD_1.num2 : TarskiSet.{u}) ∈ TARSKI.upair CARD_1.num0 CARD_1.num1 :=
    CARD_1.th50 ▸ h _ (by rw [th3]; exact mem_upair_iff.mpr (Or.inr rfl))
  rw [mem_upair_iff] at h2
  rcases h2 with h0 | h1
  · exact num0_ne_num2 h0.symm
  · exact num1_ne_num2 h1.symm

private theorem not_sub_2_31 : ¬ ((CARD_1.num2 : TarskiSet.{u}) ⊆ (CARD_1.num3 \ CARD_1.num1)) := by
  intro h
  have h0 : (CARD_1.num0 : TarskiSet.{u}) ∈ (CARD_1.num3 \ CARD_1.num1) := by
    apply h; rw [CARD_1.th50]; exact mem_upair_iff.mpr (Or.inl rfl)
  rw [th3, mem_upair_iff] at h0
  rcases h0 with h1 | h2
  · exact num0_ne_num1 h1
  · exact num0_ne_num2 h2

private theorem not_sub_32_2 : ¬ (((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2) ⊆ CARD_1.num2) := by
  intro h
  have h2 : (CARD_1.num2 : TarskiSet.{u}) ∈ TARSKI.upair CARD_1.num0 CARD_1.num1 :=
    CARD_1.th50 ▸ h _ (by rw [th4]; exact mem_singleton_iff.mpr rfl)
  rw [mem_upair_iff] at h2
  rcases h2 with h0 | h1
  · exact num0_ne_num2 h0.symm
  · exact num1_ne_num2 h1.symm

private theorem not_sub_2_32 : ¬ ((CARD_1.num2 : TarskiSet.{u}) ⊆ (CARD_1.num3 \ CARD_1.num2)) := by
  intro h; exact not_sub_2_31 (XBOOLE_1.th1 h lm1)

private theorem not_sub_31_32 : ¬ (((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num1) ⊆ (CARD_1.num3 \ CARD_1.num2)) := by
  intro h
  have h1 : (CARD_1.num1 : TarskiSet.{u}) ∈ (CARD_1.num3 \ CARD_1.num2) := by
    apply h; rw [th3]; exact mem_upair_iff.mpr (Or.inl rfl)
  rw [th4, mem_singleton_iff] at h1
  exact num1_ne_num2 h1

private theorem not_sub_3_31 : ¬ ((CARD_1.num3 : TarskiSet.{u}) ⊆ (CARD_1.num3 \ CARD_1.num1)) := fun h =>
  not_sub_2_31 (XBOOLE_1.th1 num2_sub_num3 h)

private theorem not_sub_3_2 : ¬ ((CARD_1.num3 : TarskiSet.{u}) ⊆ CARD_1.num2) := fun h =>
  not_sub_31_2 (XBOOLE_1.th1 (diff_sub_num3 _) h)

private theorem not_sub_3_32 : ¬ ((CARD_1.num3 : TarskiSet.{u}) ⊆ (CARD_1.num3 \ CARD_1.num2)) := fun h =>
  not_sub_31_32 (XBOOLE_1.th1 (diff_sub_num3 _) h)

private theorem not_sub_32_0 : ¬ (((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2) ⊆ CARD_1.num0) := by
  intro h
  exact (XBOOLE_0.empty_iff CARD_1.num2).mp (h _ (by rw [th4]; exact mem_singleton_iff.mpr rfl))

private theorem not_sub_2_0 : ¬ ((CARD_1.num2 : TarskiSet.{u}) ⊆ CARD_1.num0) := by
  intro h
  exact (XBOOLE_0.empty_iff CARD_1.num0).mp (h _ (by rw [CARD_1.th50]; exact mem_upair_iff.mpr (Or.inl rfl)))

private theorem not_sub_31_0 : ¬ (((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num1) ⊆ CARD_1.num0) := fun h =>
  not_sub_32_0 (XBOOLE_1.th1 lm1 h)

private theorem not_sub_3_0 : ¬ ((CARD_1.num3 : TarskiSet.{u}) ⊆ CARD_1.num0) := fun h =>
  not_sub_2_0 (XBOOLE_1.th1 num2_sub_num3 h)

private theorem N_5_inf_2_31 :
    ∀ z', z' ∈ (N_5.{u}).carrier → z' ⊆ CARD_1.num2 → z' ⊆ (CARD_1.num3 \ CARD_1.num1) → z' ⊆ CARD_1.num0 := by
  intro z' hz' h1 h2
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hz' with rfl | rfl | rfl | rfl | rfl
  · exact num0_sub _
  · exact absurd h1 not_sub_31_2
  · exact absurd h2 not_sub_2_31
  · exact absurd h1 not_sub_32_2
  · exact absurd h1 not_sub_3_2

private theorem N_5_sup_2_32 :
    ∀ z', z' ∈ (N_5.{u}).carrier → CARD_1.num2 ⊆ z' → (CARD_1.num3 \ CARD_1.num2) ⊆ z' → CARD_1.num3 ⊆ z' := by
  intro z' hz' h1 h2
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hz' with rfl | rfl | rfl | rfl | rfl
  · exact absurd h1 not_sub_2_0
  · exact absurd h1 not_sub_2_31
  · exact absurd h2 not_sub_32_2
  · exact absurd h1 not_sub_2_32
  · exact fun _ h => h

/-- Cluster registration: `N_5` has infima. -/
theorem N_5_withInfima : withInfima (N_5.{u}) := by
  refine ⟨N_5_nonEmpty, fun x y hx hy => ?_⟩
  have hle : ∀ a b, a ∈ (N_5.{u}).carrier → b ∈ (N_5.{u}).carrier → (le N_5 a b ↔ a ⊆ b) := fun _ _ ha hb => N_5_le_iff ha hb
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact incl_inf_of_sub hle hx hy (num0_sub _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx (num0_sub _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_inf_of_sub hle hx hy (fun _ h => h)
    | exact incl_inf_of_sub hle hx hy (diff_sub_num3 _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx (diff_sub_num3 _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_inf_of_sub hle hx hy num2_sub_num3
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx num2_sub_num3; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_inf_of_sub hle hx hy lm1
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx lm1; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact ⟨CARD_1.num0, N_5_mem_0, (hle _ _ N_5_mem_0 hx).mpr (num0_sub _), (hle _ _ N_5_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' N_5_mem_0).mpr (N_5_inf_2_31 z' hz' ((hle _ _ hz' hy).mp h2) ((hle _ _ hz' hx).mp h1))⟩
    | exact ⟨CARD_1.num0, N_5_mem_0, (hle _ _ N_5_mem_0 hx).mpr (num0_sub _), (hle _ _ N_5_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' N_5_mem_0).mpr (N_5_inf_2_31 z' hz' ((hle _ _ hz' hx).mp h1) ((hle _ _ hz' hy).mp h2))⟩
    | exact ⟨CARD_1.num0, N_5_mem_0, (hle _ _ N_5_mem_0 hx).mpr (num0_sub _), (hle _ _ N_5_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' N_5_mem_0).mpr (N_5_inf_2_31 z' hz' ((hle _ _ hz' hx).mp h1) (XBOOLE_1.th1 ((hle _ _ hz' hy).mp h2) lm1))⟩
    | exact ⟨CARD_1.num0, N_5_mem_0, (hle _ _ N_5_mem_0 hx).mpr (num0_sub _), (hle _ _ N_5_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' N_5_mem_0).mpr (N_5_inf_2_31 z' hz' ((hle _ _ hz' hy).mp h2) (XBOOLE_1.th1 ((hle _ _ hz' hx).mp h1) lm1))⟩

/-- Cluster registration: `N_5` has suprema. -/
theorem N_5_withSuprema : withSuprema (N_5.{u}) := by
  refine ⟨N_5_nonEmpty, fun x y hx hy => ?_⟩
  have hle : ∀ a b, a ∈ (N_5.{u}).carrier → b ∈ (N_5.{u}).carrier → (le N_5 a b ↔ a ⊆ b) := fun _ _ ha hb => N_5_le_iff ha hb
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact incl_sup_of_sub hle hx hy (num0_sub _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx (num0_sub _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_sup_of_sub hle hx hy (fun _ h => h)
    | exact incl_sup_of_sub hle hx hy (diff_sub_num3 _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx (diff_sub_num3 _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_sup_of_sub hle hx hy num2_sub_num3
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx num2_sub_num3; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_sup_of_sub hle hx hy lm1
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx lm1; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact ⟨CARD_1.num3, N_5_mem_3, (hle _ _ hx N_5_mem_3).mpr (diff_sub_num3 _), (hle _ _ hy N_5_mem_3).mpr num2_sub_num3,
        fun z' hz' h1 h2 => (hle _ _ N_5_mem_3 hz').mpr (N_5_sup_2_32 z' hz' ((hle _ _ hy hz').mp h2) (XBOOLE_1.th1 lm1 ((hle _ _ hx hz').mp h1)))⟩
    | exact ⟨CARD_1.num3, N_5_mem_3, (hle _ _ hx N_5_mem_3).mpr num2_sub_num3, (hle _ _ hy N_5_mem_3).mpr (diff_sub_num3 _),
        fun z' hz' h1 h2 => (hle _ _ N_5_mem_3 hz').mpr (N_5_sup_2_32 z' hz' ((hle _ _ hx hz').mp h1) (XBOOLE_1.th1 lm1 ((hle _ _ hy hz').mp h2)))⟩
    | exact ⟨CARD_1.num3, N_5_mem_3, (hle _ _ hx N_5_mem_3).mpr (diff_sub_num3 _), (hle _ _ hy N_5_mem_3).mpr num2_sub_num3,
        fun z' hz' h1 h2 => (hle _ _ N_5_mem_3 hz').mpr (N_5_sup_2_32 z' hz' ((hle _ _ hy hz').mp h2) ((hle _ _ hx hz').mp h1))⟩
    | exact ⟨CARD_1.num3, N_5_mem_3, (hle _ _ hx N_5_mem_3).mpr num2_sub_num3, (hle _ _ hy N_5_mem_3).mpr (diff_sub_num3 _),
        fun z' hz' h1 h2 => (hle _ _ N_5_mem_3 hz').mpr (N_5_sup_2_32 z' hz' ((hle _ _ hx hz').mp h1) ((hle _ _ hy hz').mp h2))⟩

theorem N_5_isLATTICE : WAYBEL_0.isLATTICE (N_5.{u}) :=
  ⟨N_5_withInfima, N_5_withSuprema, N_5_isPoset⟩

private theorem M_3_atom_disjoint {a b : TarskiSet.{u}} (hab : a ≠ b) :
    ¬ (TARSKI.singleton a ⊆ TARSKI.singleton b) := fun h =>
  hab (mem_singleton_iff.mp (h a (mem_singleton_iff.mpr rfl)))

private theorem M_3_not_sub_1_0 : ¬ ((CARD_1.num1 : TarskiSet.{u}) ⊆ CARD_1.num0) := by
  intro h; exact (XBOOLE_0.empty_iff CARD_1.num0).mp (h _ (by rw [CARD_1.th49]; exact mem_singleton_iff.mpr rfl))
private theorem M_3_not_sub_21_0 : ¬ (((CARD_1.num2 : TarskiSet.{u}) \ CARD_1.num1) ⊆ CARD_1.num0) := by
  intro h; exact (XBOOLE_0.empty_iff CARD_1.num1).mp (h _ (by rw [th2]; exact mem_singleton_iff.mpr rfl))
private theorem M_3_not_sub_1_21 : ¬ ((CARD_1.num1 : TarskiSet.{u}) ⊆ (CARD_1.num2 \ CARD_1.num1)) := by
  rw [th2]; intro h; exact M_3_atom_disjoint num0_ne_num1 (CARD_1.th49 ▸ h)
private theorem M_3_not_sub_21_1 : ¬ (((CARD_1.num2 : TarskiSet.{u}) \ CARD_1.num1) ⊆ CARD_1.num1) := by
  rw [th2]; intro h; exact M_3_atom_disjoint num0_ne_num1.symm (CARD_1.th49 ▸ h)
private theorem M_3_not_sub_1_32 : ¬ ((CARD_1.num1 : TarskiSet.{u}) ⊆ (CARD_1.num3 \ CARD_1.num2)) := by
  rw [CARD_1.th49, th4]; exact M_3_atom_disjoint num0_ne_num2
private theorem M_3_not_sub_32_1 : ¬ (((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2) ⊆ CARD_1.num1) := by
  rw [CARD_1.th49, th4]; exact M_3_atom_disjoint num0_ne_num2.symm
private theorem M_3_not_sub_21_32 : ¬ (((CARD_1.num2 : TarskiSet.{u}) \ CARD_1.num1) ⊆ (CARD_1.num3 \ CARD_1.num2)) := by
  rw [th2, th4]; exact M_3_atom_disjoint num1_ne_num2
private theorem M_3_not_sub_32_21 : ¬ (((CARD_1.num3 : TarskiSet.{u}) \ CARD_1.num2) ⊆ (CARD_1.num2 \ CARD_1.num1)) := by
  rw [th2, th4]; exact M_3_atom_disjoint num1_ne_num2.symm

private theorem M_3_not_sub_3_1 : ¬ ((CARD_1.num3 : TarskiSet.{u}) ⊆ CARD_1.num1) := fun h =>
  M_3_not_sub_21_1 (XBOOLE_1.th1 num2_diff_num1_sub_num3 h)
private theorem M_3_not_sub_3_21 : ¬ ((CARD_1.num3 : TarskiSet.{u}) ⊆ (CARD_1.num2 \ CARD_1.num1)) := fun h =>
  M_3_not_sub_1_21 (XBOOLE_1.th1 num1_sub_num3 h)

private theorem M_3_inf_atoms {a b : TarskiSet.{u}}
    (hab : ¬ (a ⊆ b)) (_hba : ¬ (b ⊆ a))
    (ha : a = CARD_1.num1 ∨ a = CARD_1.num2 \ CARD_1.num1 ∨ a = CARD_1.num3 \ CARD_1.num2)
    (hb : b = CARD_1.num1 ∨ b = CARD_1.num2 \ CARD_1.num1 ∨ b = CARD_1.num3 \ CARD_1.num2) :
    ∀ z', z' ∈ (M_3.{u}).carrier → z' ⊆ a → z' ⊆ b → z' ⊆ CARD_1.num0 := by
  intro z' hz' h1 h2
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hz' with rfl | rfl | rfl | rfl | rfl
  · exact num0_sub _
  · rcases ha with rfl | rfl | rfl
    · exact absurd h2 hab
    · exact absurd h1 M_3_not_sub_1_21
    · exact absurd h1 M_3_not_sub_1_32
  · rcases ha with rfl | rfl | rfl
    · exact absurd h1 M_3_not_sub_21_1
    · exact absurd h2 hab
    · exact absurd h1 M_3_not_sub_21_32
  · rcases ha with rfl | rfl | rfl
    · exact absurd h1 M_3_not_sub_32_1
    · exact absurd h1 M_3_not_sub_32_21
    · exact absurd h2 hab
  · rcases hb with rfl | rfl | rfl
    · exact absurd h2 M_3_not_sub_3_1
    · exact absurd h2 M_3_not_sub_3_21
    · exact absurd h2 not_sub_3_32

private theorem M_3_sup_atoms {a b : TarskiSet.{u}}
    (_hab : ¬ (a ⊆ b)) (hba : ¬ (b ⊆ a))
    (ha : a = CARD_1.num1 ∨ a = CARD_1.num2 \ CARD_1.num1 ∨ a = CARD_1.num3 \ CARD_1.num2)
    (_hb : b = CARD_1.num1 ∨ b = CARD_1.num2 \ CARD_1.num1 ∨ b = CARD_1.num3 \ CARD_1.num2) :
    ∀ z', z' ∈ (M_3.{u}).carrier → a ⊆ z' → b ⊆ z' → CARD_1.num3 ⊆ z' := by
  intro z' hz' h1 h2
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hz' with rfl | rfl | rfl | rfl | rfl
  · rcases ha with rfl | rfl | rfl
    · exact absurd h1 M_3_not_sub_1_0
    · exact absurd h1 M_3_not_sub_21_0
    · exact absurd h1 not_sub_32_0
  · rcases ha with rfl | rfl | rfl
    · exact absurd h2 hba
    · exact absurd h1 M_3_not_sub_21_1
    · exact absurd h1 M_3_not_sub_32_1
  · rcases ha with rfl | rfl | rfl
    · exact absurd h1 M_3_not_sub_1_21
    · exact absurd h2 hba
    · exact absurd h1 M_3_not_sub_32_21
  · rcases ha with rfl | rfl | rfl
    · exact absurd h1 M_3_not_sub_1_32
    · exact absurd h1 M_3_not_sub_21_32
    · exact absurd h2 hba
  · exact fun _ h => h

/-- Cluster registration: `M_3` has infima. -/
theorem M_3_withInfima : withInfima (M_3.{u}) := by
  refine ⟨M_3_nonEmpty, fun x y hx hy => ?_⟩
  have hle : ∀ a b, a ∈ (M_3.{u}).carrier → b ∈ (M_3.{u}).carrier → (le M_3 a b ↔ a ⊆ b) := fun _ _ ha hb => M_3_le_iff ha hb
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact incl_inf_of_sub hle hx hy (num0_sub _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx (num0_sub _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_inf_of_sub hle hx hy (fun _ h => h)
    | exact incl_inf_of_sub hle hx hy num1_sub_num3
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx num1_sub_num3; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_inf_of_sub hle hx hy num2_diff_num1_sub_num3
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx num2_diff_num1_sub_num3; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_inf_of_sub hle hx hy (diff_sub_num3 _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_inf_of_sub hle hy hx (diff_sub_num3 _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact ⟨CARD_1.num0, M_3_mem_0, (hle _ _ M_3_mem_0 hx).mpr (num0_sub _), (hle _ _ M_3_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' M_3_mem_0).mpr (M_3_inf_atoms M_3_not_sub_1_21 M_3_not_sub_21_1 (Or.inl rfl) (Or.inr (Or.inl rfl)) z' hz' ((hle _ _ hz' hx).mp h1) ((hle _ _ hz' hy).mp h2))⟩
    | exact ⟨CARD_1.num0, M_3_mem_0, (hle _ _ M_3_mem_0 hx).mpr (num0_sub _), (hle _ _ M_3_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' M_3_mem_0).mpr (M_3_inf_atoms M_3_not_sub_1_32 M_3_not_sub_32_1 (Or.inl rfl) (Or.inr (Or.inr rfl)) z' hz' ((hle _ _ hz' hx).mp h1) ((hle _ _ hz' hy).mp h2))⟩
    | exact ⟨CARD_1.num0, M_3_mem_0, (hle _ _ M_3_mem_0 hx).mpr (num0_sub _), (hle _ _ M_3_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' M_3_mem_0).mpr (M_3_inf_atoms M_3_not_sub_21_1 M_3_not_sub_1_21 (Or.inr (Or.inl rfl)) (Or.inl rfl) z' hz' ((hle _ _ hz' hx).mp h1) ((hle _ _ hz' hy).mp h2))⟩
    | exact ⟨CARD_1.num0, M_3_mem_0, (hle _ _ M_3_mem_0 hx).mpr (num0_sub _), (hle _ _ M_3_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' M_3_mem_0).mpr (M_3_inf_atoms M_3_not_sub_21_32 M_3_not_sub_32_21 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) z' hz' ((hle _ _ hz' hx).mp h1) ((hle _ _ hz' hy).mp h2))⟩
    | exact ⟨CARD_1.num0, M_3_mem_0, (hle _ _ M_3_mem_0 hx).mpr (num0_sub _), (hle _ _ M_3_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' M_3_mem_0).mpr (M_3_inf_atoms M_3_not_sub_32_1 M_3_not_sub_1_32 (Or.inr (Or.inr rfl)) (Or.inl rfl) z' hz' ((hle _ _ hz' hx).mp h1) ((hle _ _ hz' hy).mp h2))⟩
    | exact ⟨CARD_1.num0, M_3_mem_0, (hle _ _ M_3_mem_0 hx).mpr (num0_sub _), (hle _ _ M_3_mem_0 hy).mpr (num0_sub _),
        fun z' hz' h1 h2 => (hle _ _ hz' M_3_mem_0).mpr (M_3_inf_atoms M_3_not_sub_32_21 M_3_not_sub_21_32 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) z' hz' ((hle _ _ hz' hx).mp h1) ((hle _ _ hz' hy).mp h2))⟩

/-- Cluster registration: `M_3` has suprema. -/
theorem M_3_withSuprema : withSuprema (M_3.{u}) := by
  refine ⟨M_3_nonEmpty, fun x y hx hy => ?_⟩
  have hle : ∀ a b, a ∈ (M_3.{u}).carrier → b ∈ (M_3.{u}).carrier → (le M_3 a b ↔ a ⊆ b) := fun _ _ ha hb => M_3_le_iff ha hb
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact incl_sup_of_sub hle hx hy (num0_sub _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx (num0_sub _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_sup_of_sub hle hx hy (fun _ h => h)
    | exact incl_sup_of_sub hle hx hy num1_sub_num3
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx num1_sub_num3; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_sup_of_sub hle hx hy num2_diff_num1_sub_num3
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx num2_diff_num1_sub_num3; exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact incl_sup_of_sub hle hx hy (diff_sub_num3 _)
    | exact (by obtain ⟨z, hz, h1, h2, h3⟩ := incl_sup_of_sub hle hy hx (diff_sub_num3 _); exact ⟨z, hz, h2, h1, fun w hw ha hb => h3 w hw hb ha⟩)
    | exact ⟨CARD_1.num3, M_3_mem_3, (hle _ _ hx M_3_mem_3).mpr num1_sub_num3, (hle _ _ hy M_3_mem_3).mpr num2_diff_num1_sub_num3,
        fun z' hz' h1 h2 => (hle _ _ M_3_mem_3 hz').mpr (M_3_sup_atoms M_3_not_sub_1_21 M_3_not_sub_21_1 (Or.inl rfl) (Or.inr (Or.inl rfl)) z' hz' ((hle _ _ hx hz').mp h1) ((hle _ _ hy hz').mp h2))⟩
    | exact ⟨CARD_1.num3, M_3_mem_3, (hle _ _ hx M_3_mem_3).mpr num1_sub_num3, (hle _ _ hy M_3_mem_3).mpr (diff_sub_num3 _),
        fun z' hz' h1 h2 => (hle _ _ M_3_mem_3 hz').mpr (M_3_sup_atoms M_3_not_sub_1_32 M_3_not_sub_32_1 (Or.inl rfl) (Or.inr (Or.inr rfl)) z' hz' ((hle _ _ hx hz').mp h1) ((hle _ _ hy hz').mp h2))⟩
    | exact ⟨CARD_1.num3, M_3_mem_3, (hle _ _ hx M_3_mem_3).mpr num2_diff_num1_sub_num3, (hle _ _ hy M_3_mem_3).mpr num1_sub_num3,
        fun z' hz' h1 h2 => (hle _ _ M_3_mem_3 hz').mpr (M_3_sup_atoms M_3_not_sub_21_1 M_3_not_sub_1_21 (Or.inr (Or.inl rfl)) (Or.inl rfl) z' hz' ((hle _ _ hx hz').mp h1) ((hle _ _ hy hz').mp h2))⟩
    | exact ⟨CARD_1.num3, M_3_mem_3, (hle _ _ hx M_3_mem_3).mpr num2_diff_num1_sub_num3, (hle _ _ hy M_3_mem_3).mpr (diff_sub_num3 _),
        fun z' hz' h1 h2 => (hle _ _ M_3_mem_3 hz').mpr (M_3_sup_atoms M_3_not_sub_21_32 M_3_not_sub_32_21 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) z' hz' ((hle _ _ hx hz').mp h1) ((hle _ _ hy hz').mp h2))⟩
    | exact ⟨CARD_1.num3, M_3_mem_3, (hle _ _ hx M_3_mem_3).mpr (diff_sub_num3 _), (hle _ _ hy M_3_mem_3).mpr num1_sub_num3,
        fun z' hz' h1 h2 => (hle _ _ M_3_mem_3 hz').mpr (M_3_sup_atoms M_3_not_sub_32_1 M_3_not_sub_1_32 (Or.inr (Or.inr rfl)) (Or.inl rfl) z' hz' ((hle _ _ hx hz').mp h1) ((hle _ _ hy hz').mp h2))⟩
    | exact ⟨CARD_1.num3, M_3_mem_3, (hle _ _ hx M_3_mem_3).mpr (diff_sub_num3 _), (hle _ _ hy M_3_mem_3).mpr num2_diff_num1_sub_num3,
        fun z' hz' h1 h2 => (hle _ _ M_3_mem_3 hz').mpr (M_3_sup_atoms M_3_not_sub_32_21 M_3_not_sub_21_32 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) z' hz' ((hle _ _ hx hz').mp h1) ((hle _ _ hy hz').mp h2))⟩

theorem M_3_isLATTICE : WAYBEL_0.isLATTICE (M_3.{u}) :=
  ⟨M_3_withInfima, M_3_withSuprema, M_3_isPoset⟩

/-! ## Helper: Order Isomorphism into a Full Sublattice Preserves Meets and Joins -/

private theorem subrelstr_le_iff {L : RelStr.{u}} {X x y : TarskiSet.{u}}
    (hx : x ∈ X) (hy : y ∈ X) :
    le (YELLOW_0.subrelstr L X) x y ↔ le L x y := by
  change TARSKI.pair x y ∈ WELLORD1.restrict2 L.InternalRel X ↔ TARSKI.pair x y ∈ L.InternalRel
  unfold WELLORD1.restrict2; rw [XBOOLE_0.def4, ZFMISC_1.th87]
  exact ⟨fun h => h.1, fun h => ⟨h, hx, hy⟩⟩

private theorem fullSublattice_le_iff {L K : RelStr.{u}} (hK : isFullSublattice L K)
    {x y : TarskiSet.{u}} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    le K x y ↔ le L x y := by
  change TARSKI.pair x y ∈ K.InternalRel ↔ TARSKI.pair x y ∈ L.InternalRel
  rw [hK.2.1]; unfold WELLORD1.restrict2; rw [XBOOLE_0.def4, ZFMISC_1.th87]
  exact ⟨fun h => h.1, fun h => ⟨h, hx, hy⟩⟩

private theorem iso_preserves_meet {P L K : RelStr.{u}}
    (hP : WAYBEL_0.isLATTICE P) (hL : WAYBEL_0.isLATTICE L) (hK : isFullSublattice L K)
    (hPne : ¬ STRUCT_0.isEmpty P.toOneSorted) (hKne : ¬ STRUCT_0.isEmpty K.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f P.carrier K.carrier)
    (hiso : WAYBEL_0.isIsomorphic P K f)
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
    FUNCT_1.apply f (posetMeet P x y) = posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have h66 := (WAYBEL_0.th66 hPne hKne hf).mp hiso
  have hfxK : FUNCT_1.apply f x ∈ K.carrier := FUNCT_2.th5 hf hKne hx
  have hfyK : FUNCT_1.apply f y ∈ K.carrier := FUNCT_2.th5 hf hKne hy
  have hfxL : FUNCT_1.apply f x ∈ L.carrier := hK.1.1 _ hfxK
  have hfyL : FUNCT_1.apply f y ∈ L.carrier := hK.1.1 _ hfyK
  have hmP := posetMeet_spec hP.1 hx hy
  have hfmK : FUNCT_1.apply f (posetMeet P x y) ∈ K.carrier := FUNCT_2.th5 hf hKne hmP.1
  have hfmL : FUNCT_1.apply f (posetMeet P x y) ∈ L.carrier := hK.1.1 _ hfmK
  have hL_ex : YELLOW_0.exInfOf (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) L :=
    (YELLOW_0.th19 hL.2.2.2.2 hfxL hfyL (meet_mem hL.1 hfxL hfyL)).mpr
      ((YELLOW_0.th23 hL.2.2.2.2 hL.1 hfxL hfyL (meet_mem hL.1 hfxL hfyL)).mp rfl) |>.2
  have hinfEq : YELLOW_0.inf (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) L =
      posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y) :=
    YELLOW_0.th40 hL.2.2.2.2 hL.1 hfxL hfyL
  have hmLK : posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ K.carrier :=
    hinfEq ▸ hK.2.2.1 _ _ hfxK hfyK hL_ex
  have hmL := posetMeet_spec hL.1 hfxL hfyL
  have hle1 : le L (FUNCT_1.apply f (posetMeet P x y)) (posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y)) :=
    hmL.2.2.2 _ hfmL ((fullSublattice_le_iff hK hfmK hfxK).mp ((h66.2.2 _ _ hmP.1 hx).mp hmP.2.1))
      ((fullSublattice_le_iff hK hfmK hfyK).mp ((h66.2.2 _ _ hmP.1 hy).mp hmP.2.2.1))
  have hm_rng : posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ RELAT_1.rng f := h66.2.1.symm ▸ hmLK
  obtain ⟨z, hzdom, hfz⟩ := (FUNCT_1.def3 hf.1.1.2).mp hm_rng
  have hzP : z ∈ P.carrier := (hf.2.1 hKne) ▸ hzdom
  have hzx : le P z x := (h66.2.2 z x hzP hx).mpr ((fullSublattice_le_iff hK (hfz.symm ▸ hmLK) hfxK).mpr (hfz ▸ hmL.2.1))
  have hzy : le P z y := (h66.2.2 z y hzP hy).mpr ((fullSublattice_le_iff hK (hfz.symm ▸ hmLK) hfyK).mpr (hfz ▸ hmL.2.2.1))
  have hle2 : le L (posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y)) (FUNCT_1.apply f (posetMeet P x y)) :=
    hfz ▸ (fullSublattice_le_iff hK (hfz.symm ▸ hmLK) hfmK).mp ((h66.2.2 z _ hzP hmP.1).mp (hmP.2.2.2 z hzP hzx hzy))
  exact hL.2.2.2.2 _ _ hfmL hmL.1 hle1 hle2

private theorem iso_preserves_join {P L K : RelStr.{u}}
    (hP : WAYBEL_0.isLATTICE P) (hL : WAYBEL_0.isLATTICE L) (hK : isFullSublattice L K)
    (hPne : ¬ STRUCT_0.isEmpty P.toOneSorted) (hKne : ¬ STRUCT_0.isEmpty K.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f P.carrier K.carrier)
    (hiso : WAYBEL_0.isIsomorphic P K f)
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
    FUNCT_1.apply f (posetJoin P x y) = posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have h66 := (WAYBEL_0.th66 hPne hKne hf).mp hiso
  have hfxK : FUNCT_1.apply f x ∈ K.carrier := FUNCT_2.th5 hf hKne hx
  have hfyK : FUNCT_1.apply f y ∈ K.carrier := FUNCT_2.th5 hf hKne hy
  have hfxL : FUNCT_1.apply f x ∈ L.carrier := hK.1.1 _ hfxK
  have hfyL : FUNCT_1.apply f y ∈ L.carrier := hK.1.1 _ hfyK
  have hjP := posetJoin_spec hP.2.1 hx hy
  have hfjK : FUNCT_1.apply f (posetJoin P x y) ∈ K.carrier := FUNCT_2.th5 hf hKne hjP.1
  have hfjL : FUNCT_1.apply f (posetJoin P x y) ∈ L.carrier := hK.1.1 _ hfjK
  have hL_ex : YELLOW_0.exSupOf (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) L :=
    (YELLOW_0.th18 hL.2.2.2.2 hfxL hfyL (join_mem hL.2.1 hfxL hfyL)).mpr
      ((YELLOW_0.th22 hL.2.2.2.2 hL.2.1 hfxL hfyL (join_mem hL.2.1 hfxL hfyL)).mp rfl) |>.2
  have hsupEq : YELLOW_0.sup (TARSKI.upair (FUNCT_1.apply f x) (FUNCT_1.apply f y)) L =
      posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y) :=
    YELLOW_0.th41 hL.2.2.2.2 hL.2.1 hfxL hfyL
  have hjLK : posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ K.carrier :=
    hsupEq ▸ hK.2.2.2 _ _ hfxK hfyK hL_ex
  have hjL := posetJoin_spec hL.2.1 hfxL hfyL
  have hle1 : le L (posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y)) (FUNCT_1.apply f (posetJoin P x y)) :=
    hjL.2.2.2 _ hfjL ((fullSublattice_le_iff hK hfxK hfjK).mp ((h66.2.2 _ _ hx hjP.1).mp hjP.2.1))
      ((fullSublattice_le_iff hK hfyK hfjK).mp ((h66.2.2 _ _ hy hjP.1).mp hjP.2.2.1))
  have hj_rng : posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y) ∈ RELAT_1.rng f := h66.2.1.symm ▸ hjLK
  obtain ⟨z, hzdom, hfz⟩ := (FUNCT_1.def3 hf.1.1.2).mp hj_rng
  have hzP : z ∈ P.carrier := (hf.2.1 hKne) ▸ hzdom
  have hxz : le P x z := (h66.2.2 x z hx hzP).mpr ((fullSublattice_le_iff hK hfxK (hfz.symm ▸ hjLK)).mpr (hfz ▸ hjL.2.1))
  have hyz : le P y z := (h66.2.2 y z hy hzP).mpr ((fullSublattice_le_iff hK hfyK (hfz.symm ▸ hjLK)).mpr (hfz ▸ hjL.2.2.1))
  have hle2 : le L (FUNCT_1.apply f (posetJoin P x y)) (posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y)) :=
    hfz ▸ (fullSublattice_le_iff hK hfjK (hfz.symm ▸ hjLK)).mp ((h66.2.2 _ z hjP.1 hzP).mp (hjP.2.2.2 z hzP hxz hyz))
  exact hL.2.2.2.2 _ _ hfjL hjL.1 hle2 hle1

-- Build a 5-element bijection from a 5-element set {p0,p1,p2,p3,p4} to {q0,q1,q2,q3,q4}
private theorem mk_five_bij {p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : TarskiSet.{u}}
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp03 : p0 ≠ p3) (hp04 : p0 ≠ p4)
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq03 : q0 ≠ q3) (hq04 : q0 ≠ q4)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq14 : q1 ≠ q4)
    (hq23 : q2 ≠ q3) (hq24 : q2 ≠ q4) (hq34 : q3 ≠ q4) :
    ∃ f, FUNCT_2.isFunctionOf f (ENUMSET1.enumset5 p0 p1 p2 p3 p4) (ENUMSET1.enumset5 q0 q1 q2 q3 q4) ∧
      FUNCT_1.isOneToOne f ∧ RELAT_1.rng f = ENUMSET1.enumset5 q0 q1 q2 q3 q4 ∧
      FUNCT_1.apply f p0 = q0 ∧ FUNCT_1.apply f p1 = q1 ∧ FUNCT_1.apply f p2 = q2 ∧
      FUNCT_1.apply f p3 = q3 ∧ FUNCT_1.apply f p4 = q4 := by
  let P := ENUMSET1.enumset5 p0 p1 p2 p3 p4
  let Q := ENUMSET1.enumset5 q0 q1 q2 q3 q4
  open Classical in
  let F : TarskiSet.{u} → TarskiSet.{u} := fun x =>
    if x = p0 then q0 else if x = p1 then q1 else if x = p2 then q2 else if x = p3 then q3 else q4
  obtain ⟨f, hfn, hdom, happ⟩ := FUNCT_1.sch_Lambda P F
  have hf0 : FUNCT_1.apply f p0 = q0 := by
    rw [happ p0 ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl))]; simp [F]
  have hf1 : FUNCT_1.apply f p1 = q1 := by
    rw [happ p1 ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl)))]; simp [F, hp01.symm]
  have hf2 : FUNCT_1.apply f p2 = q2 := by
    rw [happ p2 ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))))]; simp [F, hp02.symm, hp12.symm]
  have hf3 : FUNCT_1.apply f p3 = q3 := by
    rw [happ p3 ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; simp [F, hp03.symm, hp13.symm, hp23.symm]
  have hf4 : FUNCT_1.apply f p4 = q4 := by
    rw [happ p4 ((ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; simp [F, hp04.symm, hp14.symm, hp24.symm, hp34.symm]
  have hrng : RELAT_1.rng f = Q := by
    apply TARSKI.th1; intro y; rw [FUNCT_1.def3 hfn.2, hdom, ENUMSET1.def3]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hf0
      · exact Or.inr (Or.inl hf1)
      · exact Or.inr (Or.inr (Or.inl hf2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hf3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hf4)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨p0, (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl), hf0.symm⟩
      · exact ⟨p1, (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl)), hf1.symm⟩
      · exact ⟨p2, (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl))), hf2.symm⟩
      · exact ⟨p3, (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hf3.symm⟩
      · exact ⟨p4, (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hf4.symm⟩
  have h11 : FUNCT_1.isOneToOne f := (FUNCT_1.def4 f).mpr fun x y hx hy heq => by
    rw [hdom, ENUMSET1.def3] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      simp only [hf0, hf1, hf2, hf3, hf4] at heq
    all_goals first
      | rfl | exact absurd heq hq01 | exact absurd heq hq02 | exact absurd heq hq03 | exact absurd heq hq04
      | exact absurd heq hq12 | exact absurd heq hq13 | exact absurd heq hq14 | exact absurd heq hq23
      | exact absurd heq hq24 | exact absurd heq hq34
      | exact absurd heq.symm hq01 | exact absurd heq.symm hq02 | exact absurd heq.symm hq03 | exact absurd heq.symm hq04
      | exact absurd heq.symm hq12 | exact absurd heq.symm hq13 | exact absurd heq.symm hq14 | exact absurd heq.symm hq23
      | exact absurd heq.symm hq24 | exact absurd heq.symm hq34
  have hfnOf : FUNCT_2.isFunctionOf f P Q :=
    ⟨⟨hfn, fun p hp => by
        obtain ⟨x, y, rfl⟩ := hfn.1 p hp
        have h1 := (FUNCT_1.th1 hfn.2).mp hp
        have hxd : x ∈ P := hdom ▸ h1.1
        have hyd : y ∈ Q := hrng ▸ (FUNCT_1.def3 hfn.2).mpr ⟨x, h1.1, h1.2⟩
        exact ZFMISC_1.th87.mpr ⟨hxd, hyd⟩⟩,
      fun _ => hdom, fun hQ => absurd (hQ ▸ (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl)) (XBOOLE_0.empty_iff q0).mp⟩
  exact ⟨f, hfnOf, h11, hrng, hf0, hf1, hf2, hf3, hf4⟩

private theorem subrelstr_isFullSublattice {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (hM : ∀ x y, x ∈ X → y ∈ X → posetMeet L x y ∈ X)
    (hJ : ∀ x y, x ∈ X → y ∈ X → posetJoin L x y ∈ X) :
    isFullSublattice L (YELLOW_0.subrelstr L X) := by
  refine ⟨⟨hX, XBOOLE_1.th17⟩, rfl, fun x y hx hy _ => ?_, fun x y hx hy _ => ?_⟩
  · rw [YELLOW_0.th40 hL.2.2.2.2 hL.1 (hX _ hx) (hX _ hy)]; exact hM x y hx hy
  · rw [YELLOW_0.th41 hL.2.2.2.2 hL.2.1 (hX _ hx) (hX _ hy)]; exact hJ x y hx hy

/-- `YELLOW11:9` (`Th9`): `L` has a full sublattice isomorphic to `N_5` iff `L` has 5 distinct elements satisfying the pentagon equations. -/
theorem th9 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    (∃ K, isFullSublattice L K ∧ WAYBEL_1.areIsomorphic N_5 K) ↔
      ∃ a b c d e, a ∈ L.carrier ∧ b ∈ L.carrier ∧ c ∈ L.carrier ∧ d ∈ L.carrier ∧ e ∈ L.carrier ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
        posetMeet L a b = a ∧ posetMeet L a c = a ∧ posetMeet L c e = c ∧ posetMeet L d e = d ∧
        posetMeet L b c = a ∧ posetMeet L b d = b ∧ posetMeet L c d = a ∧
        posetJoin L b c = e ∧ posetJoin L c d = e := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1; have ha := hL.2.2.2.2
  constructor
  · rintro ⟨K, hK, f, hf, hiso⟩
    have hKne : ¬ STRUCT_0.isEmpty K.toOneSorted := by
      rcases hiso with ⟨_, hKne, _⟩ | ⟨he, _⟩
      · exact hKne
      · exact absurd he N_5_nonEmpty
    have h66 := (WAYBEL_0.th66 N_5_nonEmpty hKne hf).mp hiso
    have hdom : RELAT_1.dom f = (N_5.{u}).carrier := hf.2.1 hKne
    let a := FUNCT_1.apply f CARD_1.num0
    let b := FUNCT_1.apply f (CARD_1.num3 \ CARD_1.num2)
    let c := FUNCT_1.apply f CARD_1.num2
    let d := FUNCT_1.apply f (CARD_1.num3 \ CARD_1.num1)
    let e := FUNCT_1.apply f CARD_1.num3
    have haL : a ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne N_5_mem_0)
    have hbL : b ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne N_5_mem_32)
    have hcL : c ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne N_5_mem_2)
    have hdL : d ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne N_5_mem_31)
    have heL : e ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne N_5_mem_3)
    have hinj : ∀ x y, x ∈ (N_5.{u}).carrier → y ∈ (N_5.{u}).carrier → ¬ (x ⊆ y) →
        FUNCT_1.apply f x ≠ FUNCT_1.apply f y := fun x y hx hy hns heq =>
      hns ((FUNCT_1.def4 f).mp h66.1 x y (hdom.symm ▸ hx) (hdom.symm ▸ hy) heq ▸ fun _ h => h)
    have hm : ∀ x y, x ∈ (N_5.{u}).carrier → y ∈ (N_5.{u}).carrier →
        FUNCT_1.apply f (posetMeet N_5 x y) = posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y) :=
      fun _ _ hx hy => iso_preserves_meet N_5_isLATTICE hL hK N_5_nonEmpty hKne hf hiso hx hy
    have hj : ∀ x y, x ∈ (N_5.{u}).carrier → y ∈ (N_5.{u}).carrier →
        FUNCT_1.apply f (posetJoin N_5 x y) = posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y) :=
      fun _ _ hx hy => iso_preserves_join N_5_isLATTICE hL hK N_5_nonEmpty hKne hf hiso hx hy
    have hN5_le : ∀ x y, x ∈ (N_5.{u}).carrier → y ∈ (N_5.{u}).carrier → x ⊆ y → posetMeet N_5 x y = x :=
      fun x y hx hy hsub => (meet_eq_left_iff N_5_isPoset.1 N_5_isPoset.2.2 N_5_withInfima hx hy).mpr ((N_5_le_iff hx hy).mpr hsub)
    have hN5_inf2 : posetMeet N_5 (CARD_1.num3 \ CARD_1.num2) CARD_1.num2 = CARD_1.num0 := by
      exact ((YELLOW_0.th23 N_5_isPoset.2.2 N_5_withInfima N_5_mem_32 N_5_mem_2 N_5_mem_0).mpr
        ⟨(N_5_le_iff N_5_mem_0 N_5_mem_32).mpr (num0_sub _), (N_5_le_iff N_5_mem_0 N_5_mem_2).mpr (num0_sub _),
         fun z' hz' h1 h2 => (N_5_le_iff hz' N_5_mem_0).mpr (N_5_inf_2_31 z' hz' ((N_5_le_iff hz' N_5_mem_2).mp h2) (XBOOLE_1.th1 ((N_5_le_iff hz' N_5_mem_32).mp h1) lm1))⟩).symm
    have hN5_inf3 : posetMeet N_5 CARD_1.num2 (CARD_1.num3 \ CARD_1.num1) = CARD_1.num0 := by
      exact ((YELLOW_0.th23 N_5_isPoset.2.2 N_5_withInfima N_5_mem_2 N_5_mem_31 N_5_mem_0).mpr
        ⟨(N_5_le_iff N_5_mem_0 N_5_mem_2).mpr (num0_sub _), (N_5_le_iff N_5_mem_0 N_5_mem_31).mpr (num0_sub _),
         fun z' hz' h1 h2 => (N_5_le_iff hz' N_5_mem_0).mpr (N_5_inf_2_31 z' hz' ((N_5_le_iff hz' N_5_mem_2).mp h1) ((N_5_le_iff hz' N_5_mem_31).mp h2))⟩).symm
    have hN5_sup1 : posetJoin N_5 (CARD_1.num3 \ CARD_1.num2) CARD_1.num2 = CARD_1.num3 := by
      exact ((YELLOW_0.th22 N_5_isPoset.2.2 N_5_withSuprema N_5_mem_32 N_5_mem_2 N_5_mem_3).mpr
        ⟨(N_5_le_iff N_5_mem_32 N_5_mem_3).mpr (diff_sub_num3 _), (N_5_le_iff N_5_mem_2 N_5_mem_3).mpr num2_sub_num3,
         fun z' hz' h1 h2 => (N_5_le_iff N_5_mem_3 hz').mpr (N_5_sup_2_32 z' hz' ((N_5_le_iff N_5_mem_2 hz').mp h2) ((N_5_le_iff N_5_mem_32 hz').mp h1))⟩).symm
    have hN5_sup2 : posetJoin N_5 CARD_1.num2 (CARD_1.num3 \ CARD_1.num1) = CARD_1.num3 := by
      exact ((YELLOW_0.th22 N_5_isPoset.2.2 N_5_withSuprema N_5_mem_2 N_5_mem_31 N_5_mem_3).mpr
        ⟨(N_5_le_iff N_5_mem_2 N_5_mem_3).mpr num2_sub_num3, (N_5_le_iff N_5_mem_31 N_5_mem_3).mpr (diff_sub_num3 _),
         fun z' hz' h1 h2 => (N_5_le_iff N_5_mem_3 hz').mpr (N_5_sup_2_32 z' hz' ((N_5_le_iff N_5_mem_2 hz').mp h1) (XBOOLE_1.th1 lm1 ((N_5_le_iff N_5_mem_31 hz').mp h2)))⟩).symm
    refine ⟨a, b, c, d, e, haL, hbL, hcL, hdL, heL,
      (hinj _ _ N_5_mem_32 N_5_mem_0 not_sub_32_0).symm,
      (hinj _ _ N_5_mem_2 N_5_mem_0 not_sub_2_0).symm,
      (hinj _ _ N_5_mem_31 N_5_mem_0 not_sub_31_0).symm,
      (hinj _ _ N_5_mem_3 N_5_mem_0 not_sub_3_0).symm,
      hinj _ _ N_5_mem_32 N_5_mem_2 not_sub_32_2,
      (hinj _ _ N_5_mem_31 N_5_mem_32 not_sub_31_32).symm,
      (hinj _ _ N_5_mem_3 N_5_mem_32 not_sub_3_32).symm,
      hinj _ _ N_5_mem_2 N_5_mem_31 not_sub_2_31,
      (hinj _ _ N_5_mem_3 N_5_mem_2 not_sub_3_2).symm,
      (hinj _ _ N_5_mem_3 N_5_mem_31 not_sub_3_31).symm,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hm _ _ N_5_mem_0 N_5_mem_32, hN5_le _ _ N_5_mem_0 N_5_mem_32 (num0_sub _)]
    · rw [← hm _ _ N_5_mem_0 N_5_mem_2, hN5_le _ _ N_5_mem_0 N_5_mem_2 (num0_sub _)]
    · rw [← hm _ _ N_5_mem_2 N_5_mem_3, hN5_le _ _ N_5_mem_2 N_5_mem_3 num2_sub_num3]
    · rw [← hm _ _ N_5_mem_31 N_5_mem_3, hN5_le _ _ N_5_mem_31 N_5_mem_3 (diff_sub_num3 _)]
    · rw [← hm _ _ N_5_mem_32 N_5_mem_2, hN5_inf2]
    · rw [← hm _ _ N_5_mem_32 N_5_mem_31, hN5_le _ _ N_5_mem_32 N_5_mem_31 lm1]
    · rw [← hm _ _ N_5_mem_2 N_5_mem_31, hN5_inf3]
    · rw [← hj _ _ N_5_mem_32 N_5_mem_2, hN5_sup1]
    · rw [← hj _ _ N_5_mem_2 N_5_mem_31, hN5_sup2]
  · rintro ⟨a, b, c, d, e, haL, hbL, hcL, hdL, heL,
      hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
      hm_ab, hm_ac, hm_ce, hm_de, hm_bc, hm_bd, hm_cd, hj_bc, hj_cd⟩
    have hle_ab : le L a b := (meet_eq_left_iff hr ha hI haL hbL).mp hm_ab
    have hle_ac : le L a c := (meet_eq_left_iff hr ha hI haL hcL).mp hm_ac
    have hle_bd : le L b d := (meet_eq_left_iff hr ha hI hbL hdL).mp hm_bd
    have hle_ce : le L c e := (meet_eq_left_iff hr ha hI hcL heL).mp hm_ce
    have hle_de : le L d e := (meet_eq_left_iff hr ha hI hdL heL).mp hm_de
    have hle_ad : le L a d := ht _ _ _ haL hbL hdL hle_ab hle_bd
    have hle_ae : le L a e := ht _ _ _ haL hcL heL hle_ac hle_ce
    have hle_be : le L b e := ht _ _ _ hbL hdL heL hle_bd hle_de
    have hXsub : ENUMSET1.enumset5 a d c b e ⊆ L.carrier := fun x hx => by
      rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    let X := ENUMSET1.enumset5 a d c b e
    let K := YELLOW_0.subrelstr L X
    have hmem_a : a ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl)
    have hmem_d : d ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl))
    have hmem_c : c ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hmem_b : b ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hmem_e : e ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hKne : ¬ STRUCT_0.isEmpty K.toOneSorted := fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ hmem_a)
    have hK_full : isFullSublattice L K := subrelstr_isFullSublattice hL hXsub
      (fun x y hx hy => by
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (rw [YELLOW_5.th2 hr ha hI ‹_›]; assumption)
          | (rw [(meet_eq_left_iff hr ha hI ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [meet_comm ha hI ‹_› ‹_›, (meet_eq_left_iff hr ha hI ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [hm_bc]; exact hmem_a) | (rw [meet_comm ha hI hcL hbL, hm_bc]; exact hmem_a)
          | (rw [hm_cd]; exact hmem_a) | (rw [meet_comm ha hI hdL hcL, hm_cd]; exact hmem_a))
      (fun x y hx hy => by
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (rw [YELLOW_5.th1 hr ha hS ‹_›]; assumption)
          | (rw [(join_eq_right_iff hr ha hS ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [join_comm ha hS ‹_› ‹_›, (join_eq_right_iff hr ha hS ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [hj_bc]; exact hmem_e) | (rw [join_comm ha hS hcL hbL, hj_bc]; exact hmem_e)
          | (rw [hj_cd]; exact hmem_e) | (rw [join_comm ha hS hdL hcL, hj_cd]; exact hmem_e))
    have hne : ∀ x y : TarskiSet.{u}, ¬ (x ⊆ y) → x ≠ y := fun x y hns h => hns (h ▸ fun _ w => w)
    obtain ⟨f, hf, h11, hrng, hf0, hf31, hf2, hf32, hf3⟩ := mk_five_bij
      (hne _ _ not_sub_31_0).symm (hne _ _ not_sub_2_0).symm (hne _ _ not_sub_32_0).symm (hne _ _ not_sub_3_0).symm
      (hne _ _ not_sub_31_2) (hne _ _ not_sub_31_32) (hne _ _ not_sub_3_31).symm
      (hne _ _ not_sub_2_32) (hne _ _ not_sub_3_2).symm (hne _ _ not_sub_3_32).symm
      had hac hab hae hcd.symm hbd.symm hde hbc.symm hce hbe
    refine ⟨K, hK_full, f, hf, (WAYBEL_0.th66 N_5_nonEmpty hKne hf).mpr ⟨h11, hrng, fun x y hx hy => ?_⟩⟩
    rw [N_5_le_iff hx hy, subrelstr_le_iff (FUNCT_2.th5 hf hKne hx) (FUNCT_2.th5 hf hKne hy)]
    have hns31_0 := @not_sub_31_0.{u}; have hns2_0 := @not_sub_2_0.{u}
    have hns32_0 := @not_sub_32_0.{u}; have hns3_0 := @not_sub_3_0.{u}
    have hns31_32 := @not_sub_31_32.{u}; have hns3_31 := @not_sub_3_31.{u}
    have hns3_2 := @not_sub_3_2.{u}; have hns3_32 := @not_sub_3_32.{u}
    rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl <;>
      simp only [hf0, hf31, hf2, hf32, hf3]
    all_goals first
      | exact ⟨fun _ => hr _ ‹_›, fun _ _ w => w⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => num0_sub _⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => diff_sub_num3 _⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => num2_sub_num3⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => lm1⟩
      | exact ⟨fun h => absurd h ‹¬ (_ ⊆ _)›, fun h => absurd (ha _ _ ‹_› ‹_› h ‹_›) ‹_ ≠ _›⟩
      | exact ⟨fun h => absurd h ‹¬ (_ ⊆ _)›, fun h => absurd (ha _ _ ‹_› ‹_› ‹_› h) ‹_ ≠ _›⟩
      | exact ⟨fun h => absurd h not_sub_31_2, fun h => absurd (((meet_eq_left_iff hr ha hI hdL hcL).mpr h).symm.trans (meet_comm ha hI hdL hcL ▸ hm_cd)) had.symm⟩
      | exact ⟨fun h => absurd h not_sub_2_31, fun h => absurd (((meet_eq_left_iff hr ha hI hcL hdL).mpr h).symm.trans hm_cd) hac.symm⟩
      | exact ⟨fun h => absurd h not_sub_2_32, fun h => absurd (((meet_eq_left_iff hr ha hI hcL hbL).mpr h).symm.trans (meet_comm ha hI hcL hbL ▸ hm_bc)) hac.symm⟩
      | exact ⟨fun h => absurd h not_sub_32_2, fun h => absurd (((meet_eq_left_iff hr ha hI hbL hcL).mpr h).symm.trans hm_bc) hab.symm⟩

/-- `YELLOW11:10` (`Th10`): `L` has a full sublattice isomorphic to `M_3` iff `L` has 5 distinct elements satisfying the diamond equations. -/
theorem th10 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    (∃ K, isFullSublattice L K ∧ WAYBEL_1.areIsomorphic M_3 K) ↔
      ∃ a b c d e, a ∈ L.carrier ∧ b ∈ L.carrier ∧ c ∈ L.carrier ∧ d ∈ L.carrier ∧ e ∈ L.carrier ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
        posetMeet L a b = a ∧ posetMeet L a c = a ∧ posetMeet L a d = a ∧
        posetMeet L b e = b ∧ posetMeet L c e = c ∧ posetMeet L d e = d ∧
        posetMeet L b c = a ∧ posetMeet L b d = a ∧ posetMeet L c d = a ∧
        posetJoin L b c = e ∧ posetJoin L b d = e ∧ posetJoin L c d = e := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1; have ha := hL.2.2.2.2
  constructor
  · rintro ⟨K, hK, f, hf, hiso⟩
    have hKne : ¬ STRUCT_0.isEmpty K.toOneSorted := by
      rcases hiso with ⟨_, hKne, _⟩ | ⟨he, _⟩
      · exact hKne
      · exact absurd he M_3_nonEmpty
    have h66 := (WAYBEL_0.th66 M_3_nonEmpty hKne hf).mp hiso
    have hdom : RELAT_1.dom f = (M_3.{u}).carrier := hf.2.1 hKne
    let a := FUNCT_1.apply f CARD_1.num0
    let b := FUNCT_1.apply f CARD_1.num1
    let c := FUNCT_1.apply f (CARD_1.num2 \ CARD_1.num1)
    let d := FUNCT_1.apply f (CARD_1.num3 \ CARD_1.num2)
    let e := FUNCT_1.apply f CARD_1.num3
    have haL : a ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne M_3_mem_0)
    have hbL : b ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne M_3_mem_1)
    have hcL : c ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne M_3_mem_21)
    have hdL : d ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne M_3_mem_32)
    have heL : e ∈ L.carrier := hK.1.1 _ (FUNCT_2.th5 hf hKne M_3_mem_3)
    have hinj : ∀ x y, x ∈ (M_3.{u}).carrier → y ∈ (M_3.{u}).carrier → ¬ (x ⊆ y) →
        FUNCT_1.apply f x ≠ FUNCT_1.apply f y := fun x y hx hy hns heq =>
      hns ((FUNCT_1.def4 f).mp h66.1 x y (hdom.symm ▸ hx) (hdom.symm ▸ hy) heq ▸ fun _ h => h)
    have hm : ∀ x y, x ∈ (M_3.{u}).carrier → y ∈ (M_3.{u}).carrier →
        FUNCT_1.apply f (posetMeet M_3 x y) = posetMeet L (FUNCT_1.apply f x) (FUNCT_1.apply f y) :=
      fun _ _ hx hy => iso_preserves_meet M_3_isLATTICE hL hK M_3_nonEmpty hKne hf hiso hx hy
    have hj : ∀ x y, x ∈ (M_3.{u}).carrier → y ∈ (M_3.{u}).carrier →
        FUNCT_1.apply f (posetJoin M_3 x y) = posetJoin L (FUNCT_1.apply f x) (FUNCT_1.apply f y) :=
      fun _ _ hx hy => iso_preserves_join M_3_isLATTICE hL hK M_3_nonEmpty hKne hf hiso hx hy
    have hM3_le : ∀ x y, x ∈ (M_3.{u}).carrier → y ∈ (M_3.{u}).carrier → x ⊆ y → posetMeet M_3 x y = x :=
      fun x y hx hy hsub => (meet_eq_left_iff M_3_isPoset.1 M_3_isPoset.2.2 M_3_withInfima hx hy).mpr ((M_3_le_iff hx hy).mpr hsub)
    have hM3_inf : ∀ x y, x ∈ (M_3.{u}).carrier → y ∈ (M_3.{u}).carrier →
        ¬ (x ⊆ y) → ¬ (y ⊆ x) →
        (x = CARD_1.num1 ∨ x = CARD_1.num2 \ CARD_1.num1 ∨ x = CARD_1.num3 \ CARD_1.num2) →
        (y = CARD_1.num1 ∨ y = CARD_1.num2 \ CARD_1.num1 ∨ y = CARD_1.num3 \ CARD_1.num2) →
        posetMeet M_3 x y = CARD_1.num0 := fun x y hx hy hxy hyx hxa hya =>
      ((YELLOW_0.th23 M_3_isPoset.2.2 M_3_withInfima hx hy M_3_mem_0).mpr
        ⟨(M_3_le_iff M_3_mem_0 hx).mpr (num0_sub _), (M_3_le_iff M_3_mem_0 hy).mpr (num0_sub _),
         fun z' hz' h1 h2 => (M_3_le_iff hz' M_3_mem_0).mpr (M_3_inf_atoms hxy hyx hxa hya z' hz' ((M_3_le_iff hz' hx).mp h1) ((M_3_le_iff hz' hy).mp h2))⟩).symm
    have hM3_sup : ∀ x y, x ∈ (M_3.{u}).carrier → y ∈ (M_3.{u}).carrier →
        x ⊆ CARD_1.num3 → y ⊆ CARD_1.num3 → ¬ (x ⊆ y) → ¬ (y ⊆ x) →
        (x = CARD_1.num1 ∨ x = CARD_1.num2 \ CARD_1.num1 ∨ x = CARD_1.num3 \ CARD_1.num2) →
        (y = CARD_1.num1 ∨ y = CARD_1.num2 \ CARD_1.num1 ∨ y = CARD_1.num3 \ CARD_1.num2) →
        posetJoin M_3 x y = CARD_1.num3 := fun x y hx hy hx3 hy3 hxy hyx hxa hya =>
      ((YELLOW_0.th22 M_3_isPoset.2.2 M_3_withSuprema hx hy M_3_mem_3).mpr
        ⟨(M_3_le_iff hx M_3_mem_3).mpr hx3, (M_3_le_iff hy M_3_mem_3).mpr hy3,
         fun z' hz' h1 h2 => (M_3_le_iff M_3_mem_3 hz').mpr (M_3_sup_atoms hxy hyx hxa hya z' hz' ((M_3_le_iff hx hz').mp h1) ((M_3_le_iff hy hz').mp h2))⟩).symm
    refine ⟨a, b, c, d, e, haL, hbL, hcL, hdL, heL,
      (hinj _ _ M_3_mem_1 M_3_mem_0 M_3_not_sub_1_0).symm,
      (hinj _ _ M_3_mem_21 M_3_mem_0 M_3_not_sub_21_0).symm,
      (hinj _ _ M_3_mem_32 M_3_mem_0 not_sub_32_0).symm,
      (hinj _ _ M_3_mem_3 M_3_mem_0 not_sub_3_0).symm,
      hinj _ _ M_3_mem_1 M_3_mem_21 M_3_not_sub_1_21,
      hinj _ _ M_3_mem_1 M_3_mem_32 M_3_not_sub_1_32,
      (hinj _ _ M_3_mem_3 M_3_mem_1 M_3_not_sub_3_1).symm,
      hinj _ _ M_3_mem_21 M_3_mem_32 M_3_not_sub_21_32,
      (hinj _ _ M_3_mem_3 M_3_mem_21 M_3_not_sub_3_21).symm,
      (hinj _ _ M_3_mem_3 M_3_mem_32 not_sub_3_32).symm,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hm _ _ M_3_mem_0 M_3_mem_1, hM3_le _ _ M_3_mem_0 M_3_mem_1 (num0_sub _)]
    · rw [← hm _ _ M_3_mem_0 M_3_mem_21, hM3_le _ _ M_3_mem_0 M_3_mem_21 (num0_sub _)]
    · rw [← hm _ _ M_3_mem_0 M_3_mem_32, hM3_le _ _ M_3_mem_0 M_3_mem_32 (num0_sub _)]
    · rw [← hm _ _ M_3_mem_1 M_3_mem_3, hM3_le _ _ M_3_mem_1 M_3_mem_3 num1_sub_num3]
    · rw [← hm _ _ M_3_mem_21 M_3_mem_3, hM3_le _ _ M_3_mem_21 M_3_mem_3 num2_diff_num1_sub_num3]
    · rw [← hm _ _ M_3_mem_32 M_3_mem_3, hM3_le _ _ M_3_mem_32 M_3_mem_3 (diff_sub_num3 _)]
    · rw [← hm _ _ M_3_mem_1 M_3_mem_21, hM3_inf _ _ M_3_mem_1 M_3_mem_21 M_3_not_sub_1_21 M_3_not_sub_21_1 (Or.inl rfl) (Or.inr (Or.inl rfl))]
    · rw [← hm _ _ M_3_mem_1 M_3_mem_32, hM3_inf _ _ M_3_mem_1 M_3_mem_32 M_3_not_sub_1_32 M_3_not_sub_32_1 (Or.inl rfl) (Or.inr (Or.inr rfl))]
    · rw [← hm _ _ M_3_mem_21 M_3_mem_32, hM3_inf _ _ M_3_mem_21 M_3_mem_32 M_3_not_sub_21_32 M_3_not_sub_32_21 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]
    · rw [← hj _ _ M_3_mem_1 M_3_mem_21, hM3_sup _ _ M_3_mem_1 M_3_mem_21 num1_sub_num3 num2_diff_num1_sub_num3 M_3_not_sub_1_21 M_3_not_sub_21_1 (Or.inl rfl) (Or.inr (Or.inl rfl))]
    · rw [← hj _ _ M_3_mem_1 M_3_mem_32, hM3_sup _ _ M_3_mem_1 M_3_mem_32 num1_sub_num3 (diff_sub_num3 _) M_3_not_sub_1_32 M_3_not_sub_32_1 (Or.inl rfl) (Or.inr (Or.inr rfl))]
    · rw [← hj _ _ M_3_mem_21 M_3_mem_32, hM3_sup _ _ M_3_mem_21 M_3_mem_32 num2_diff_num1_sub_num3 (diff_sub_num3 _) M_3_not_sub_21_32 M_3_not_sub_32_21 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]
  · rintro ⟨a, b, c, d, e, haL, hbL, hcL, hdL, heL,
      hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
      hm_ab, hm_ac, hm_ad, hm_be, hm_ce, hm_de, hm_bc, hm_bd, hm_cd, hj_bc, hj_bd, hj_cd⟩
    have hle_ab : le L a b := (meet_eq_left_iff hr ha hI haL hbL).mp hm_ab
    have hle_ac : le L a c := (meet_eq_left_iff hr ha hI haL hcL).mp hm_ac
    have hle_ad : le L a d := (meet_eq_left_iff hr ha hI haL hdL).mp hm_ad
    have hle_be : le L b e := (meet_eq_left_iff hr ha hI hbL heL).mp hm_be
    have hle_ce : le L c e := (meet_eq_left_iff hr ha hI hcL heL).mp hm_ce
    have hle_de : le L d e := (meet_eq_left_iff hr ha hI hdL heL).mp hm_de
    have hle_ae : le L a e := ht _ _ _ haL hbL heL hle_ab hle_be
    have hXsub : ENUMSET1.enumset5 a b c d e ⊆ L.carrier := fun x hx => by
      rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    let X := ENUMSET1.enumset5 a b c d e
    let K := YELLOW_0.subrelstr L X
    have hmem_a : a ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inl rfl)
    have hmem_b : b ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl))
    have hmem_c : c ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hmem_d : d ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hmem_e : e ∈ X := (ENUMSET1.def3 _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hKne : ¬ STRUCT_0.isEmpty K.toOneSorted := fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ hmem_a)
    have hK_full : isFullSublattice L K := subrelstr_isFullSublattice hL hXsub
      (fun x y hx hy => by
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (rw [YELLOW_5.th2 hr ha hI ‹_›]; assumption)
          | (rw [(meet_eq_left_iff hr ha hI ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [meet_comm ha hI ‹_› ‹_›, (meet_eq_left_iff hr ha hI ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [hm_bc]; exact hmem_a) | (rw [meet_comm ha hI hcL hbL, hm_bc]; exact hmem_a)
          | (rw [hm_bd]; exact hmem_a) | (rw [meet_comm ha hI hdL hbL, hm_bd]; exact hmem_a)
          | (rw [hm_cd]; exact hmem_a) | (rw [meet_comm ha hI hdL hcL, hm_cd]; exact hmem_a))
      (fun x y hx hy => by
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
        rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | (rw [YELLOW_5.th1 hr ha hS ‹_›]; assumption)
          | (rw [(join_eq_right_iff hr ha hS ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [join_comm ha hS ‹_› ‹_›, (join_eq_right_iff hr ha hS ‹_› ‹_›).mpr ‹_›]; assumption)
          | (rw [hj_bc]; exact hmem_e) | (rw [join_comm ha hS hcL hbL, hj_bc]; exact hmem_e)
          | (rw [hj_bd]; exact hmem_e) | (rw [join_comm ha hS hdL hbL, hj_bd]; exact hmem_e)
          | (rw [hj_cd]; exact hmem_e) | (rw [join_comm ha hS hdL hcL, hj_cd]; exact hmem_e))
    have hne : ∀ x y : TarskiSet.{u}, ¬ (x ⊆ y) → x ≠ y := fun x y hns h => hns (h ▸ fun _ w => w)
    obtain ⟨f, hf, h11, hrng, hf0, hf1, hf21, hf32, hf3⟩ := mk_five_bij
      (hne _ _ M_3_not_sub_1_0).symm (hne _ _ M_3_not_sub_21_0).symm (hne _ _ not_sub_32_0).symm (hne _ _ not_sub_3_0).symm
      (hne _ _ M_3_not_sub_1_21) (hne _ _ M_3_not_sub_1_32) (hne _ _ M_3_not_sub_3_1).symm
      (hne _ _ M_3_not_sub_21_32) (hne _ _ M_3_not_sub_3_21).symm (hne _ _ not_sub_3_32).symm
      hab hac had hae hbc hbd hbe hcd hce hde
    refine ⟨K, hK_full, f, hf, (WAYBEL_0.th66 M_3_nonEmpty hKne hf).mpr ⟨h11, hrng, fun x y hx hy => ?_⟩⟩
    rw [M_3_le_iff hx hy, subrelstr_le_iff (FUNCT_2.th5 hf hKne hx) (FUNCT_2.th5 hf hKne hy)]
    have hns1_0 := @M_3_not_sub_1_0.{u}; have hns21_0 := @M_3_not_sub_21_0.{u}
    have hns32_0 := @not_sub_32_0.{u}; have hns3_0 := @not_sub_3_0.{u}
    have hns3_1 := @M_3_not_sub_3_1.{u}; have hns3_21 := @M_3_not_sub_3_21.{u}
    have hns3_32 := @not_sub_3_32.{u}
    rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases (ENUMSET1.def3 _ _ _ _ _ _).mp hy with rfl | rfl | rfl | rfl | rfl <;>
      simp only [hf0, hf1, hf21, hf32, hf3]
    all_goals first
      | exact ⟨fun _ => hr _ ‹_›, fun _ _ w => w⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => num0_sub _⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => num1_sub_num3⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => num2_diff_num1_sub_num3⟩
      | exact ⟨fun _ => ‹le L _ _›, fun _ => diff_sub_num3 _⟩
      | exact ⟨fun h => absurd h ‹¬ (_ ⊆ _)›, fun h => absurd (ha _ _ ‹_› ‹_› h ‹_›) ‹_ ≠ _›⟩
      | exact ⟨fun h => absurd h ‹¬ (_ ⊆ _)›, fun h => absurd (ha _ _ ‹_› ‹_› ‹_› h) ‹_ ≠ _›⟩
      | exact ⟨fun h => absurd h M_3_not_sub_1_21, fun h => absurd (((meet_eq_left_iff hr ha hI hbL hcL).mpr h).symm.trans hm_bc) hab.symm⟩
      | exact ⟨fun h => absurd h M_3_not_sub_21_1, fun h => absurd (((meet_eq_left_iff hr ha hI hcL hbL).mpr h).symm.trans (meet_comm ha hI hcL hbL ▸ hm_bc)) hac.symm⟩
      | exact ⟨fun h => absurd h M_3_not_sub_1_32, fun h => absurd (((meet_eq_left_iff hr ha hI hbL hdL).mpr h).symm.trans hm_bd) hab.symm⟩
      | exact ⟨fun h => absurd h M_3_not_sub_32_1, fun h => absurd (((meet_eq_left_iff hr ha hI hdL hbL).mpr h).symm.trans (meet_comm ha hI hdL hbL ▸ hm_bd)) had.symm⟩
      | exact ⟨fun h => absurd h M_3_not_sub_21_32, fun h => absurd (((meet_eq_left_iff hr ha hI hcL hdL).mpr h).symm.trans hm_cd) hac.symm⟩
      | exact ⟨fun h => absurd h M_3_not_sub_32_21, fun h => absurd (((meet_eq_left_iff hr ha hI hdL hcL).mpr h).symm.trans (meet_comm ha hI hdL hcL ▸ hm_cd)) had.symm⟩

/-! ## Modularity and Distributivity (`Def3`, `lm2`, `th11`, `lm3`, `th12`) -/

/-- `YELLOW11:def 3` (`Def3`): `L is modular`. -/
def isModular (L : RelStr.{u}) : Prop :=
  ∀ a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
    le L a c → posetJoin L a (posetMeet L b c) = posetMeet L (posetJoin L a b) c

/-- Cluster registration: every distributive antisymmetric reflexive `with_infima` `RelStr` is modular. -/
theorem distributive_isModular {L : RelStr.{u}} (hr : isReflexive L) (ha : isAntisymmetric L)
    (hI : withInfima L) (hS : withSuprema L) (hD : WAYBEL_1.isDistributive L) :
    isModular L := by
  intro a b c ham hbm hcm hac
  have hd : posetMeet L c (posetJoin L a b) = posetJoin L (posetMeet L c a) (posetMeet L c b) :=
    hD c a b hcm ham hbm
  rw [meet_comm ha hI (join_mem hS ham hbm) hcm, hd,
      meet_comm ha hI hcm ham, (meet_eq_left_iff hr ha hI ham hcm).mpr hac,
      meet_comm ha hI hcm hbm]

/-- `YELLOW11:Lm2`: `L` is modular iff `L` has no pentagon 5-tuple. -/
theorem lm2 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    isModular L ↔
      ¬ ∃ a b c d e, a ∈ L.carrier ∧ b ∈ L.carrier ∧ c ∈ L.carrier ∧ d ∈ L.carrier ∧ e ∈ L.carrier ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
        posetMeet L a b = a ∧ posetMeet L a c = a ∧ posetMeet L c e = c ∧ posetMeet L d e = d ∧
        posetMeet L b c = a ∧ posetMeet L b d = b ∧ posetMeet L c d = a ∧
        posetJoin L b c = e ∧ posetJoin L c d = e := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1; have ha := hL.2.2.2.2
  constructor
  · rintro hmod ⟨a, b, c, d, e, haL, hbL, hcL, hdL, heL,
      _, _, _, _, _, hbd, _, _, _, _, hm_ab, _, _, hm_de, _, hm_bd, hm_cd, hj_bc, _⟩
    have hle_bd : le L b d := (meet_eq_left_iff hr ha hI hbL hdL).mp hm_bd
    have hmod_eq := hmod b c d hbL hcL hdL hle_bd
    rw [hm_cd, hj_bc, meet_comm ha hI heL hdL, hm_de] at hmod_eq
    have hba : posetJoin L b a = b := (th5 hr ha hI hS hbL haL).mp (meet_comm ha hI hbL haL ▸ hm_ab)
    exact hbd (hba.symm.trans hmod_eq)
  · intro hno
    intro x y z hx hy hz hxz
    apply Classical.byContradiction; intro hne
    let b := posetMeet L y z
    let x1 := posetJoin L x (posetMeet L y z)
    let y1 := y
    let z1 := posetMeet L (posetJoin L x y) z
    let t := posetJoin L x y
    have hbL : b ∈ L.carrier := meet_mem hI hy hz
    have hx1L : x1 ∈ L.carrier := join_mem hS hx hbL
    have htL : t ∈ L.carrier := join_mem hS hx hy
    have hz1L : z1 ∈ L.carrier := meet_mem hI htL hz
    have hle_x1_z1 : le L x1 z1 := th8 hL hx hy hz hxz
    have hle_b_x1 : le L b x1 := (posetJoin_spec hS hx hbL).2.2.1
    have hle_b_y1 : le L b y1 := (posetMeet_spec hI hy hz).2.1
    have hle_y1_t : le L y1 t := (posetJoin_spec hS hx hy).2.2.1
    have hle_z1_t : le L z1 t := (posetMeet_spec hI htL hz).2.1
    have hle_x1_z : le L x1 z := ht _ _ _ hx1L hz1L hz hle_x1_z1 (posetMeet_spec hI htL hz).2.2.1
    have hle_x_z1 : le L x z1 := (posetMeet_spec hI htL hz).2.2.2 _ hx (posetJoin_spec hS hx hy).2.1 hxz
    have hm_x1_y1 : posetMeet L x1 y1 = b := by
      have h1 : le L (posetMeet L x1 y1) b := by
        change le L (posetMeet L x1 y) (posetMeet L y z)
        rw [meet_comm ha hI hy hz]
        exact meet_mono ht hI hx1L hy hz hy hle_x1_z (hr y hy)
      have h2 : le L b (posetMeet L x1 y1) := (posetMeet_spec hI hx1L hy).2.2.2 _ hbL hle_b_x1 hle_b_y1
      exact ha _ _ (meet_mem hI hx1L hy) hbL h1 h2
    have hm_y1_z1 : posetMeet L y1 z1 = b := by
      have h1 : le L (posetMeet L y1 z1) b := meet_mono ht hI hy hz1L hy hz (hr y hy) (posetMeet_spec hI htL hz).2.2.1
      have h2 : le L b (posetMeet L y1 z1) :=
        (posetMeet_spec hI hy hz1L).2.2.2 _ hbL hle_b_y1 (ht _ _ _ hbL hx1L hz1L hle_b_x1 hle_x1_z1)
      exact ha _ _ (meet_mem hI hy hz1L) hbL h1 h2
    have hj_x1_y1 : posetJoin L x1 y1 = t := by
      have h1 : posetJoin L x1 y1 = posetJoin L x (posetJoin L b y) := join_assoc ht ha hS hx hbL hy
      have h2 : posetJoin L b y = y := (join_eq_right_iff hr ha hS hbL hy).mpr hle_b_y1
      rw [h1, h2]
    have hj_y1_z1 : posetJoin L y1 z1 = t := by
      have h1 : le L (posetJoin L y1 z1) t := (posetJoin_spec hS hy hz1L).2.2.2 _ htL hle_y1_t hle_z1_t
      have h2 : le L t (posetJoin L y1 z1) :=
        (posetJoin_spec hS hx hy).2.2.2 _ (join_mem hS hy hz1L)
          (ht _ _ _ hx hz1L (join_mem hS hy hz1L) hle_x_z1 (posetJoin_spec hS hy hz1L).2.2.1)
          (posetJoin_spec hS hy hz1L).2.1
      exact ha _ _ (join_mem hS hy hz1L) htL h1 h2
    -- Distinctness of b, x1, y1, z1, t
    have h_b_x1 : b ≠ x1 := by
      intro heq
      have hle_xy : le L x y := ht _ _ _ hx hbL hy (heq ▸ (posetJoin_spec hS hx hbL).2.1) hle_b_y1
      have hxy_eq : posetJoin L x y = y := (join_eq_right_iff hr ha hS hx hy).mpr hle_xy
      exact hne (heq.symm.trans (by change b = posetMeet L (posetJoin L x y) z; rw [hxy_eq]))
    have h_b_y1 : b ≠ y1 := by
      intro heq
      have hle_yz : le L y z := (meet_eq_left_iff hr ha hI hy hz).mp (show posetMeet L y z = y from heq)
      have hxy_le_z : le L (posetJoin L x y) z := (posetJoin_spec hS hx hy).2.2.2 _ hz hxz hle_yz
      have h1 : x1 = posetJoin L x y := by change posetJoin L x b = posetJoin L x y; rw [heq]
      have h2 : z1 = posetJoin L x y := (meet_eq_left_iff hr ha hI htL hz).mpr hxy_le_z
      exact hne (h1.trans h2.symm)
    have h_b_z1 : b ≠ z1 := fun heq => h_b_x1 (ha _ _ hbL hx1L hle_b_x1 (heq ▸ hle_x1_z1))
    have h_b_t : b ≠ t := fun heq => h_b_y1 (ha _ _ hbL hy hle_b_y1 (heq ▸ hle_y1_t))
    have h_x1_y1 : x1 ≠ y1 := fun heq => h_b_y1 (by rw [← hm_x1_y1, heq, YELLOW_5.th2 hr ha hI hy])
    have h_x1_z1 : x1 ≠ z1 := hne
    have h_x1_t : x1 ≠ t := fun heq => h_x1_z1 (ha _ _ hx1L hz1L hle_x1_z1 (heq ▸ hle_z1_t))
    have h_y1_z1 : y1 ≠ z1 := fun heq => h_b_y1 (by rw [← hm_y1_z1, heq, YELLOW_5.th2 hr ha hI hz1L, ← heq])
    have h_y1_t : y1 ≠ t := fun heq => h_b_z1 (by rw [← hm_y1_z1, heq, meet_comm ha hI htL hz1L, (meet_eq_left_iff hr ha hI hz1L htL).mpr hle_z1_t])
    have h_z1_t : z1 ≠ t := fun heq => by
      have hle_tz : le L t z := heq ▸ (posetMeet_spec hI htL hz).2.2.1
      have hle_yz : le L y z := ht _ _ _ hy htL hz hle_y1_t hle_tz
      exact h_b_y1 ((meet_eq_left_iff hr ha hI hy hz).mpr hle_yz)
    exact hno ⟨b, x1, y1, z1, t, hbL, hx1L, hy, hz1L, htL,
      h_b_x1, h_b_y1, h_b_z1, h_b_t, h_x1_y1, h_x1_z1, h_x1_t, h_y1_z1, h_y1_t, h_z1_t,
      (meet_eq_left_iff hr ha hI hbL hx1L).mpr hle_b_x1,
      (meet_eq_left_iff hr ha hI hbL hy).mpr hle_b_y1,
      (meet_eq_left_iff hr ha hI hy htL).mpr hle_y1_t,
      (meet_eq_left_iff hr ha hI hz1L htL).mpr hle_z1_t,
      hm_x1_y1,
      (meet_eq_left_iff hr ha hI hx1L hz1L).mpr hle_x1_z1,
      hm_y1_z1, hj_x1_y1, hj_y1_z1⟩

/-- `YELLOW11:11`: Dedekind-Birkhoff theorem: `L` is modular iff `L` has no full sublattice isomorphic to `N_5`. -/
theorem th11 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    isModular L ↔ ¬ ∃ K, isFullSublattice L K ∧ WAYBEL_1.areIsomorphic N_5 K := by
  rw [lm2 hL, th9 hL]

-- Symmetric helper for Birkhoff's M_3 construction in Lm3
private theorem m3_step_sym {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hmod : isModular L)
    {u v w : TarskiSet.{u}} (hu : u ∈ L.carrier) (hv : v ∈ L.carrier) (hw : w ∈ L.carrier) :
    let b := posetJoin L (posetJoin L (posetMeet L u v) (posetMeet L v w)) (posetMeet L w u)
    let t := posetMeet L (posetMeet L (posetJoin L u v) (posetJoin L v w)) (posetJoin L w u)
    let u1 := posetMeet L (posetJoin L u b) t
    let v1 := posetMeet L (posetJoin L v b) t
    le L b t ∧ posetMeet L u t = posetMeet L u (posetJoin L v w) ∧
      posetJoin L u b = posetJoin L u (posetMeet L v w) ∧
      posetMeet L u1 v1 = b ∧ posetJoin L u1 v1 = t := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1; have ha := hL.2.2.2.2
  intro b t u1 v1
  have huv_m : posetMeet L u v ∈ L.carrier := meet_mem hI hu hv
  have hvw_m : posetMeet L v w ∈ L.carrier := meet_mem hI hv hw
  have hwu_m : posetMeet L w u ∈ L.carrier := meet_mem hI hw hu
  have huv_j : posetJoin L u v ∈ L.carrier := join_mem hS hu hv
  have hvw_j : posetJoin L v w ∈ L.carrier := join_mem hS hv hw
  have hwu_j : posetJoin L w u ∈ L.carrier := join_mem hS hw hu
  have hbL : b ∈ L.carrier := join_mem hS (join_mem hS huv_m hvw_m) hwu_m
  have htL : t ∈ L.carrier := meet_mem hI (meet_mem hI huv_j hvw_j) hwu_j
  have hle_m_j : ∀ p q r s, p ∈ L.carrier → q ∈ L.carrier → r ∈ L.carrier → s ∈ L.carrier →
      (p = r ∨ p = s ∨ q = r ∨ q = s) → le L (posetMeet L p q) (posetJoin L r s) := by
    intro p q r s hp hq hr_m hs hdisj
    have hm := posetMeet_spec hI hp hq
    have hj := posetJoin_spec hS hr_m hs
    rcases hdisj with rfl | rfl | rfl | rfl
    · exact ht _ _ _ hm.1 hp hj.1 hm.2.1 hj.2.1
    · exact ht _ _ _ hm.1 hp hj.1 hm.2.1 hj.2.2.1
    · exact ht _ _ _ hm.1 hq hj.1 hm.2.2.1 hj.2.1
    · exact ht _ _ _ hm.1 hq hj.1 hm.2.2.1 hj.2.2.1
  have hle_bt : le L b t := by
    have h1 : ∀ m, m ∈ L.carrier → le L m (posetJoin L u v) → le L m (posetJoin L v w) → le L m (posetJoin L w u) → le L m t :=
      fun m hm h1 h2 h3 => (posetMeet_spec hI (meet_mem hI huv_j hvw_j) hwu_j).2.2.2 m hm
        ((posetMeet_spec hI huv_j hvw_j).2.2.2 m hm h1 h2) h3
    exact (posetJoin_spec hS (join_mem hS huv_m hvw_m) hwu_m).2.2.2 t htL
      ((posetJoin_spec hS huv_m hvw_m).2.2.2 t htL
        (h1 _ huv_m (hle_m_j _ _ _ _ hu hv hu hv (Or.inl rfl)) (hle_m_j _ _ _ _ hu hv hv hw (Or.inr (Or.inr (Or.inl rfl)))) (hle_m_j _ _ _ _ hu hv hw hu (Or.inr (Or.inl rfl))))
        (h1 _ hvw_m (hle_m_j _ _ _ _ hv hw hu hv (Or.inr (Or.inl rfl))) (hle_m_j _ _ _ _ hv hw hv hw (Or.inl rfl)) (hle_m_j _ _ _ _ hv hw hw hu (Or.inr (Or.inr (Or.inl rfl))))))
      (h1 _ hwu_m (hle_m_j _ _ _ _ hw hu hu hv (Or.inr (Or.inr (Or.inl rfl)))) (hle_m_j _ _ _ _ hw hu hv hw (Or.inr (Or.inl rfl))) (hle_m_j _ _ _ _ hw hu hw hu (Or.inl rfl)))
  have hut : posetMeet L u t = posetMeet L u (posetJoin L v w) := by
    change posetMeet L u (posetMeet L (posetMeet L (posetJoin L u v) (posetJoin L v w)) (posetJoin L w u)) = _
    rw [← meet_assoc ht ha hI hu (meet_mem hI huv_j hvw_j) hwu_j,
        ← meet_assoc ht ha hI hu huv_j hvw_j,
        absorb_meet_join hr ha hS hI hu hv,
        meet_comm ha hI (meet_mem hI hu hvw_j) hwu_j,
        ← meet_assoc ht ha hI hwu_j hu hvw_j,
        meet_comm ha hI hwu_j hu, join_comm ha hS hw hu,
        absorb_meet_join hr ha hS hI hu hw]
  have hub : posetJoin L u b = posetJoin L u (posetMeet L v w) := by
    change posetJoin L u (posetJoin L (posetJoin L (posetMeet L u v) (posetMeet L v w)) (posetMeet L w u)) = _
    rw [← join_assoc ht ha hS hu (join_mem hS huv_m hvw_m) hwu_m,
        ← join_assoc ht ha hS hu huv_m hvw_m,
        absorb_join_meet hr ha hS hI hu hv,
        join_comm ha hS (join_mem hS hu hvw_m) hwu_m,
        ← join_assoc ht ha hS hwu_m hu hvw_m,
        join_comm ha hS hwu_m hu, meet_comm ha hI hw hu,
        absorb_join_meet hr ha hS hI hu hw]
  have hvb : posetJoin L v b = posetJoin L v (posetMeet L w u) := by
    have hb_rot : b = posetJoin L (posetJoin L (posetMeet L v w) (posetMeet L w u)) (posetMeet L u v) := by
      change posetJoin L (posetJoin L (posetMeet L u v) (posetMeet L v w)) (posetMeet L w u) = _
      rw [join_assoc ht ha hS huv_m hvw_m hwu_m, join_comm ha hS huv_m (join_mem hS hvw_m hwu_m)]
    rw [hb_rot, ← join_assoc ht ha hS hv (join_mem hS hvw_m hwu_m) huv_m,
        ← join_assoc ht ha hS hv hvw_m hwu_m,
        absorb_join_meet hr ha hS hI hv hw,
        join_comm ha hS (join_mem hS hv hwu_m) huv_m,
        ← join_assoc ht ha hS huv_m hv hwu_m,
        join_comm ha hS huv_m hv, meet_comm ha hI hu hv,
        absorb_join_meet hr ha hS hI hv hu]
  have hu1_alt : u1 = posetJoin L b (posetMeet L u t) := by
    change posetMeet L (posetJoin L u b) t = _
    rw [join_comm ha hS hu hbL]
    exact (hmod b u t hbL hu htL hle_bt).symm
  have hvt : posetMeet L v t = posetMeet L v (posetJoin L w u) := by
    have ht_rot : t = posetMeet L (posetMeet L (posetJoin L v w) (posetJoin L w u)) (posetJoin L u v) := by
      change posetMeet L (posetMeet L (posetJoin L u v) (posetJoin L v w)) (posetJoin L w u) = _
      rw [meet_assoc ht ha hI huv_j hvw_j hwu_j, meet_comm ha hI huv_j (meet_mem hI hvw_j hwu_j)]
    rw [ht_rot, ← meet_assoc ht ha hI hv (meet_mem hI hvw_j hwu_j) huv_j,
        ← meet_assoc ht ha hI hv hvw_j hwu_j,
        absorb_meet_join hr ha hS hI hv hw,
        meet_comm ha hI (meet_mem hI hv hwu_j) huv_j,
        ← meet_assoc ht ha hI huv_j hv hwu_j,
        meet_comm ha hI huv_j hv, join_comm ha hS hu hv,
        absorb_meet_join hr ha hS hI hv hu]
  have hv1_alt : v1 = posetJoin L b (posetMeet L v t) := by
    change posetMeet L (posetJoin L v b) t = _
    rw [join_comm ha hS hv hbL]
    exact (hmod b v t hbL hv htL hle_bt).symm
  have hle_b_u1 : le L b u1 := by rw [hu1_alt]; exact (posetJoin_spec hS hbL (meet_mem hI hu htL)).2.1
  have hle_b_v1 : le L b v1 := by rw [hv1_alt]; exact (posetJoin_spec hS hbL (meet_mem hI hv htL)).2.1
  have hle_u1_t : le L u1 t := (posetMeet_spec hI (join_mem hS hu hbL) htL).2.2.1
  have hle_v1_t : le L v1 t := (posetMeet_spec hI (join_mem hS hv hbL) htL).2.2.1
  have hu1v1_m : posetMeet L u1 v1 = b := by
    -- u1 ⊓ v1 = (b ⊔ (u ⊓ t)) ⊓ ((v ⊔ b) ⊓ t) = (b ⊔ (u ⊓ (v ⊔ w))) ⊓ (v ⊔ (w ⊓ u)) ⊓ t
    -- Actually simpler: u1 ⊓ v1 = ((u ⊔ b) ⊓ t) ⊓ ((v ⊔ b) ⊓ t) = ((u ⊔ b) ⊓ (v ⊔ b)) ⊓ t
    -- Use modularity on b ≤ v ⊔ b: (b ⊔ (u ⊓ t)) ⊓ (v ⊔ b) = b ⊔ ((u ⊓ t) ⊓ (v ⊔ b))
    -- Wait: u1 ⊓ v1 = (b ⊔ (u ⊓ t)) ⊓ (v ⊔ b) ⊓ t! Wait: u1 ≤ t so u1 ⊓ v1 = u1 ⊓ (v ⊔ b)!
    have hu1_v1 : posetMeet L u1 v1 = posetMeet L u1 (posetJoin L v b) := by
      change posetMeet L u1 (posetMeet L (posetJoin L v b) t) = _
      rw [← meet_assoc ht ha hI (meet_mem hI (join_mem hS hu hbL) htL) (join_mem hS hv hbL) htL,
          meet_comm ha hI (meet_mem hI (join_mem hS hu hbL) htL) (join_mem hS hv hbL),
          meet_assoc ht ha hI (join_mem hS hv hbL) (meet_mem hI (join_mem hS hu hbL) htL) htL,
          (meet_eq_left_iff hr ha hI (meet_mem hI (join_mem hS hu hbL) htL) htL).mpr hle_u1_t,
          meet_comm ha hI (join_mem hS hv hbL) (meet_mem hI (join_mem hS hu hbL) htL)]
    rw [hu1_v1, hu1_alt, ← hmod b (posetMeet L u t) (posetJoin L v b) hbL (meet_mem hI hu htL) (join_mem hS hv hbL) (posetJoin_spec hS hv hbL).2.2.1]
    -- Show (u ⊓ t) ⊓ (v ⊔ b) ≤ b: actually (u ⊓ t) ⊓ (v ⊔ (w ⊓ u)) ≤ u ⊓ (v ⊔ (w ⊓ u)) = (w ⊓ u) ⊔ (u ⊓ v) ≤ b!
    have hle1 : le L (posetMeet L (posetMeet L u t) (posetJoin L v b)) b := by
      rw [hvb]
      have hle_ut_u : le L (posetMeet L u t) u := (posetMeet_spec hI hu htL).2.1
      have hstep1 : le L (posetMeet L (posetMeet L u t) (posetJoin L v (posetMeet L w u)))
          (posetMeet L u (posetJoin L v (posetMeet L w u))) :=
        meet_mono ht hI (meet_mem hI hu htL) (join_mem hS hv hwu_m) hu (join_mem hS hv hwu_m) hle_ut_u (hr _ (join_mem hS hv hwu_m))
      have hwu_le_u : le L (posetMeet L w u) u := (posetMeet_spec hI hw hu).2.2.1
      have hmod2 : posetMeet L u (posetJoin L v (posetMeet L w u)) = posetJoin L (posetMeet L w u) (posetMeet L v u) := by
        rw [meet_comm ha hI hu (join_mem hS hv hwu_m), join_comm ha hS hv hwu_m,
            ← hmod (posetMeet L w u) v u hwu_m hv hu hwu_le_u]
      have hstep2 : le L (posetJoin L (posetMeet L w u) (posetMeet L v u)) b :=
        (posetJoin_spec hS hwu_m (meet_mem hI hv hu)).2.2.2 _ hbL
          (posetJoin_spec hS (join_mem hS huv_m hvw_m) hwu_m).2.2.1
          (ht _ _ _ (meet_mem hI hv hu) (join_mem hS huv_m hvw_m) hbL
            (meet_comm ha hI hv hu ▸ (posetJoin_spec hS huv_m hvw_m).2.1)
            (posetJoin_spec hS (join_mem hS huv_m hvw_m) hwu_m).2.1)
      exact ht _ _ _ (meet_mem hI (meet_mem hI hu htL) (join_mem hS hv hwu_m)) (meet_mem hI hu (join_mem hS hv hwu_m)) hbL hstep1 (hmod2 ▸ hstep2)
    exact ((YELLOW_0.th24 ha hr hS hbL (meet_mem hI (meet_mem hI hu htL) (join_mem hS hv hbL))).mpr hle1).symm
  have hu1v1_j : posetJoin L u1 v1 = t := by
    -- Dual: u1 ⊔ v1 = u1 ⊔ (b ⊔ (v ⊓ t)) = u1 ⊔ (v ⊓ t) = ((u ⊔ b) ⊓ t) ⊔ (v ⊓ t) = ((u ⊔ b) ⊔ (v ⊓ t)) ⊓ t
    have hu1_v1 : posetJoin L u1 v1 = posetJoin L u1 (posetMeet L v t) := by
      rw [hv1_alt, ← join_assoc ht ha hS (meet_mem hI (join_mem hS hu hbL) htL) hbL (meet_mem hI hv htL),
          ((YELLOW_0.th24 ha hr hS (meet_mem hI (join_mem hS hu hbL) htL) hbL).mpr hle_b_u1).symm]
    rw [hu1_v1, join_comm ha hS (meet_mem hI (join_mem hS hu hbL) htL) (meet_mem hI hv htL)]
    change posetJoin L (posetMeet L v t) (posetMeet L (posetJoin L u b) t) = t
    rw [hmod (posetMeet L v t) (posetJoin L u b) t (meet_mem hI hv htL) (join_mem hS hu hbL) htL (posetMeet_spec hI hv htL).2.2.1]
    have hle1 : le L t (posetJoin L (posetMeet L v t) (posetJoin L u b)) := by
      rw [hvt]
      have hle_u_ub : le L u (posetJoin L u b) := (posetJoin_spec hS hu hbL).2.1
      have hstep1 : le L (posetJoin L (posetMeet L v (posetJoin L w u)) u)
          (posetJoin L (posetMeet L v (posetJoin L w u)) (posetJoin L u b)) :=
        join_mono ht hS (meet_mem hI hv hwu_j) hu (meet_mem hI hv hwu_j) (join_mem hS hu hbL) (hr _ (meet_mem hI hv hwu_j)) hle_u_ub
      have hu_le_wu : le L u (posetJoin L w u) := (posetJoin_spec hS hw hu).2.2.1
      have hmod2 : posetJoin L (posetMeet L v (posetJoin L w u)) u = posetMeet L (posetJoin L u v) (posetJoin L w u) := by
        rw [join_comm ha hS (meet_mem hI hv hwu_j) hu, hmod u v (posetJoin L w u) hu hv hwu_j hu_le_wu]
      have hstep2 : le L t (posetMeet L (posetJoin L u v) (posetJoin L w u)) :=
        (posetMeet_spec hI huv_j hwu_j).2.2.2 _ htL
          (ht _ _ _ htL (meet_mem hI huv_j hvw_j) huv_j (posetMeet_spec hI (meet_mem hI huv_j hvw_j) hwu_j).2.1 (posetMeet_spec hI huv_j hvw_j).2.1)
          (posetMeet_spec hI (meet_mem hI huv_j hvw_j) hwu_j).2.2.1
      exact ht _ _ _ htL (join_mem hS (meet_mem hI hv hwu_j) hu) (join_mem hS (meet_mem hI hv hwu_j) (join_mem hS hu hbL)) (hmod2 ▸ hstep2) hstep1
    rw [meet_comm ha hI (join_mem hS (meet_mem hI hv htL) (join_mem hS hu hbL)) htL]
    exact (meet_eq_left_iff hr ha hI htL (join_mem hS (meet_mem hI hv htL) (join_mem hS hu hbL))).mpr hle1
  exact ⟨hle_bt, hut, hub, hu1v1_m, hu1v1_j⟩

/-- `YELLOW11:Lm3`: a modular lattice is distributive iff it has no diamond 5-tuple. -/
theorem lm3 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hmod : isModular L) :
    WAYBEL_1.isDistributive L ↔
      ¬ ∃ a b c d e, a ∈ L.carrier ∧ b ∈ L.carrier ∧ c ∈ L.carrier ∧ d ∈ L.carrier ∧ e ∈ L.carrier ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
        posetMeet L a b = a ∧ posetMeet L a c = a ∧ posetMeet L a d = a ∧
        posetMeet L b e = b ∧ posetMeet L c e = c ∧ posetMeet L d e = d ∧
        posetMeet L b c = a ∧ posetMeet L b d = a ∧ posetMeet L c d = a ∧
        posetJoin L b c = e ∧ posetJoin L b d = e ∧ posetJoin L c d = e := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1; have ha := hL.2.2.2.2
  constructor
  · rintro hdist ⟨a, b, c, d, e, haL, hbL, hcL, hdL, heL,
      _, _, had, _, _, _, _, _, _, _, _, _, _, _, _, hm_de, _, hm_bd, hm_cd, hj_bc, _, _⟩
    have h := hdist d b c hdL hbL hcL
    rw [hj_bc, hm_de, meet_comm ha hI hdL hbL, hm_bd, meet_comm ha hI hdL hcL, hm_cd, YELLOW_5.th1 hr ha hS haL] at h
    exact had h.symm
  · intro hno x y z hx hy hz
    apply Classical.byContradiction; intro hne
    let b := posetJoin L (posetJoin L (posetMeet L x y) (posetMeet L y z)) (posetMeet L z x)
    let t := posetMeet L (posetMeet L (posetJoin L x y) (posetJoin L y z)) (posetJoin L z x)
    let x1 := posetMeet L (posetJoin L x b) t
    let y1 := posetMeet L (posetJoin L y b) t
    let z1 := posetMeet L (posetJoin L z b) t
    have hbL : b ∈ L.carrier := join_mem hS (join_mem hS (meet_mem hI hx hy) (meet_mem hI hy hz)) (meet_mem hI hz hx)
    have htL : t ∈ L.carrier := meet_mem hI (meet_mem hI (join_mem hS hx hy) (join_mem hS hy hz)) (join_mem hS hz hx)
    have hx1L : x1 ∈ L.carrier := meet_mem hI (join_mem hS hx hbL) htL
    have hy1L : y1 ∈ L.carrier := meet_mem hI (join_mem hS hy hbL) htL
    have hz1L : z1 ∈ L.carrier := meet_mem hI (join_mem hS hz hbL) htL
    have s1 := m3_step_sym hL hmod hx hy hz
    have hb_rot1 : posetJoin L (posetJoin L (posetMeet L y z) (posetMeet L z x)) (posetMeet L x y) = b := by
      change _ = posetJoin L (posetJoin L (posetMeet L x y) (posetMeet L y z)) (posetMeet L z x)
      rw [join_assoc ht ha hS (meet_mem hI hx hy) (meet_mem hI hy hz) (meet_mem hI hz hx),
          join_comm ha hS (meet_mem hI hx hy) (join_mem hS (meet_mem hI hy hz) (meet_mem hI hz hx))]
    have ht_rot1 : posetMeet L (posetMeet L (posetJoin L y z) (posetJoin L z x)) (posetJoin L x y) = t := by
      change _ = posetMeet L (posetMeet L (posetJoin L x y) (posetJoin L y z)) (posetJoin L z x)
      rw [meet_assoc ht ha hI (join_mem hS hx hy) (join_mem hS hy hz) (join_mem hS hz hx),
          meet_comm ha hI (join_mem hS hx hy) (meet_mem hI (join_mem hS hy hz) (join_mem hS hz hx))]
    have hb_rot2 : posetJoin L (posetJoin L (posetMeet L z x) (posetMeet L x y)) (posetMeet L y z) = b := by
      rw [← hb_rot1, join_assoc ht ha hS (meet_mem hI hy hz) (meet_mem hI hz hx) (meet_mem hI hx hy),
          join_comm ha hS (meet_mem hI hy hz) (join_mem hS (meet_mem hI hz hx) (meet_mem hI hx hy))]
    have ht_rot2 : posetMeet L (posetMeet L (posetJoin L z x) (posetJoin L x y)) (posetJoin L y z) = t := by
      rw [← ht_rot1, meet_assoc ht ha hI (join_mem hS hy hz) (join_mem hS hz hx) (join_mem hS hx hy),
          meet_comm ha hI (join_mem hS hy hz) (meet_mem hI (join_mem hS hz hx) (join_mem hS hx hy))]
    have s2 := m3_step_sym hL hmod hy hz hx
    have s3 := m3_step_sym hL hmod hz hx hy
    rw [hb_rot1, ht_rot1] at s2
    rw [hb_rot2, ht_rot2] at s3
    have hbt : b ≠ t := by
      intro heq
      have h1 : posetMeet L x (posetJoin L y z) = posetMeet L x b := s1.2.1.symm.trans (heq ▸ rfl)
      have h2 : posetMeet L x b = posetJoin L (posetMeet L x y) (posetMeet L x z) := by
        change posetMeet L x (posetJoin L (posetJoin L (posetMeet L x y) (posetMeet L y z)) (posetMeet L z x)) = _
        rw [join_assoc ht ha hS (meet_mem hI hx hy) (meet_mem hI hy hz) (meet_mem hI hz hx),
            meet_comm ha hI hx (join_mem hS (meet_mem hI hx hy) (join_mem hS (meet_mem hI hy hz) (meet_mem hI hz hx))),
            ← hmod (posetMeet L x y) (posetJoin L (posetMeet L y z) (posetMeet L z x)) x (meet_mem hI hx hy) (join_mem hS (meet_mem hI hy hz) (meet_mem hI hz hx)) hx (posetMeet_spec hI hx hy).2.1,
            join_comm ha hS (meet_mem hI hy hz) (meet_mem hI hz hx),
            ← hmod (posetMeet L z x) (posetMeet L y z) x (meet_mem hI hz hx) (meet_mem hI hy hz) hx (posetMeet_spec hI hz hx).2.2.1]
        have hle_yzx : le L (posetMeet L (posetMeet L y z) x) (posetMeet L z x) :=
          meet_mono ht hI (meet_mem hI hy hz) hx hz hx (posetMeet_spec hI hy hz).2.2.1 (hr x hx)
        rw [((YELLOW_0.th24 ha hr hS (meet_mem hI hz hx) (meet_mem hI (meet_mem hI hy hz) hx)).mpr hle_yzx).symm,
            meet_comm ha hI hz hx]
      exact hne (h1.trans h2)
    have hle_b_x1 : le L b x1 := (posetMeet_spec hI (join_mem hS hx hbL) htL).2.2.2 _ hbL (posetJoin_spec hS hx hbL).2.2.1 s1.1
    have hle_b_y1 : le L b y1 := (posetMeet_spec hI (join_mem hS hy hbL) htL).2.2.2 _ hbL (posetJoin_spec hS hy hbL).2.2.1 s1.1
    have hle_b_z1 : le L b z1 := (posetMeet_spec hI (join_mem hS hz hbL) htL).2.2.2 _ hbL (posetJoin_spec hS hz hbL).2.2.1 s1.1
    have hle_x1_t : le L x1 t := (posetMeet_spec hI (join_mem hS hx hbL) htL).2.2.1
    have hle_y1_t : le L y1 t := (posetMeet_spec hI (join_mem hS hy hbL) htL).2.2.1
    have hle_z1_t : le L z1 t := (posetMeet_spec hI (join_mem hS hz hbL) htL).2.2.1
    have hm_xy : posetMeet L x1 y1 = b := s1.2.2.2.1
    have hj_xy : posetJoin L x1 y1 = t := s1.2.2.2.2
    have hm_yz : posetMeet L y1 z1 = b := s2.2.2.2.1
    have hj_yz : posetJoin L y1 z1 = t := s2.2.2.2.2
    have hm_xz : posetMeet L x1 z1 = b := meet_comm ha hI hx1L hz1L ▸ s3.2.2.2.1
    have hj_xz : posetJoin L x1 z1 = t := join_comm ha hS hx1L hz1L ▸ s3.2.2.2.2
    -- Distinctness follows immediately from b ≠ t and pairwise meet=b, join=t!
    have hbx1 : b ≠ x1 := fun h => hbt (by rw [← hm_yz, ← hj_xy, ← h, (join_eq_right_iff hr ha hS hbL hy1L).mpr hle_b_y1]; exact hbt (by
      have hy1t : y1 = t := by rw [← hj_xy, ← h, (join_eq_right_iff hr ha hS hbL hy1L).mpr hle_b_y1]
      have hz1t : z1 = t := by rw [← hj_xz, ← h, (join_eq_right_iff hr ha hS hbL hz1L).mpr hle_b_z1]
      rw [← hm_yz, hy1t, hz1t, YELLOW_5.th2 hr ha hI htL]) |>.elim)
    have hby1 : b ≠ y1 := fun h => hbt (by
      have hx1t : x1 = t := by rw [← hj_xy, ← h, join_comm ha hS hx1L hbL, (join_eq_right_iff hr ha hS hbL hx1L).mpr hle_b_x1]
      have hz1t : z1 = t := by rw [← hj_yz, ← h, (join_eq_right_iff hr ha hS hbL hz1L).mpr hle_b_z1]
      rw [← hm_xz, hx1t, hz1t, YELLOW_5.th2 hr ha hI htL])
    have hbz1 : b ≠ z1 := fun h => hbt (by
      have hx1t : x1 = t := by rw [← hj_xz, ← h, join_comm ha hS hx1L hbL, (join_eq_right_iff hr ha hS hbL hx1L).mpr hle_b_x1]
      have hy1t : y1 = t := by rw [← hj_yz, ← h, join_comm ha hS hy1L hbL, (join_eq_right_iff hr ha hS hbL hy1L).mpr hle_b_y1]
      rw [← hm_xy, hx1t, hy1t, YELLOW_5.th2 hr ha hI htL])
    have hx1t : x1 ≠ t := fun h => hby1 (by rw [← hm_xy, h, meet_comm ha hI htL hy1L, (meet_eq_left_iff hr ha hI hy1L htL).mpr hle_y1_t])
    have hy1t : y1 ≠ t := fun h => hbx1 (by rw [← hm_xy, h, (meet_eq_left_iff hr ha hI hx1L htL).mpr hle_x1_t])
    have hz1t : z1 ≠ t := fun h => hbx1 (by rw [← hm_xz, h, (meet_eq_left_iff hr ha hI hx1L htL).mpr hle_x1_t])
    have hx1y1 : x1 ≠ y1 := fun h => hbx1 (by rw [← hm_xy, h, YELLOW_5.th2 hr ha hI hy1L, ← h])
    have hx1z1 : x1 ≠ z1 := fun h => hbx1 (by rw [← hm_xz, h, YELLOW_5.th2 hr ha hI hz1L, ← h])
    have hy1z1 : y1 ≠ z1 := fun h => hby1 (by rw [← hm_yz, h, YELLOW_5.th2 hr ha hI hz1L, ← h])
    exact hno ⟨b, x1, y1, z1, t, hbL, hx1L, hy1L, hz1L, htL,
      hbx1, hby1, hbz1, hbt, hx1y1, hx1z1, hx1t, hy1z1, hy1t, hz1t,
      (meet_eq_left_iff hr ha hI hbL hx1L).mpr hle_b_x1,
      (meet_eq_left_iff hr ha hI hbL hy1L).mpr hle_b_y1,
      (meet_eq_left_iff hr ha hI hbL hz1L).mpr hle_b_z1,
      (meet_eq_left_iff hr ha hI hx1L htL).mpr hle_x1_t,
      (meet_eq_left_iff hr ha hI hy1L htL).mpr hle_y1_t,
      (meet_eq_left_iff hr ha hI hz1L htL).mpr hle_z1_t,
      hm_xy, hm_xz, hm_yz, hj_xy, hj_xz, hj_yz⟩

/-- `YELLOW11:12`: Birkhoff's theorem: a modular lattice is distributive iff it has no full sublattice isomorphic to `M_3`. -/
theorem th12 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hmod : isModular L) :
    WAYBEL_1.isDistributive L ↔ ¬ ∃ K, isFullSublattice L K ∧ WAYBEL_1.areIsomorphic M_3 K := by
  rw [lm3 hL hmod, th10 hL]

/-! ## Intervals and the Diamond Isomorphism Theorem (`Def4`–`Def5`, `th13`–`th14`) -/

/-- `YELLOW11:def 4` (`Def4`): closed interval `[#a, b#] = {c ∈ L | a ≤ c ∧ c ≤ b}`. -/
noncomputable def intervalSet (L : RelStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun c => le L a c ∧ le L c b)

theorem def4 {L : RelStr.{u}} {a b c : TarskiSet.{u}} (hc : c ∈ L.carrier) :
    c ∈ intervalSet L a b ↔ le L a c ∧ le L c b := by
  unfold intervalSet; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

theorem intervalSet_subset (L : RelStr.{u}) (a b : TarskiSet.{u}) :
    intervalSet L a b ⊆ L.carrier := fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

/-- `YELLOW11:def 5` (`Def5`): `X is interval`. -/
def isInterval (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∃ a b, a ∈ L.carrier ∧ b ∈ L.carrier ∧ X = intervalSet L a b

/-- Cluster registration: `[#a, b#]` is an interval. -/
theorem intervalSet_isInterval {L : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    isInterval L (intervalSet L a b) :=
  ⟨a, b, ha, hb, rfl⟩

/-- Cluster registration: every non-empty interval in a reflexive transitive `RelStr` is directed. -/
theorem interval_isDirected {L : RelStr.{u}} (hr : isReflexive L) (ht : isTransitive L)
    {X : TarskiSet.{u}} (hXne : X ≠ (∅ : TarskiSet.{u})) (hX : isInterval L X) :
    WAYBEL_0.isDirected L X := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hX
  obtain ⟨w, hw⟩ := XBOOLE_0.th7 hXne
  have hw_spec := (AXIOMS.sep_iff _ _ _).mp hw
  have hab : le L a b := ht a w b ha hw_spec.1 hb hw_spec.2.1 hw_spec.2.2
  have hb_mem : b ∈ intervalSet L a b := (def4 hb).mpr ⟨hab, hr b hb⟩
  intro x y hx hy hxI hyI
  exact ⟨b, hb, hb_mem, ((def4 hx).mp hxI).2, ((def4 hy).mp hyI).2⟩

/-- `YELLOW11:13`: `[#a, b#] = uparrow a ∩ downarrow b`. -/
theorem th13 {L : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    intervalSet L a b = WAYBEL_0.uparrowPt L a ∩ WAYBEL_0.downarrowPt L b := by
  apply TARSKI.th1; intro c
  rw [XBOOLE_0.def4]
  constructor
  · intro hc
    have hcL : c ∈ L.carrier := intervalSet_subset L a b c hc
    obtain ⟨hac, hcb⟩ := (def4 hcL).mp hc
    exact ⟨(WAYBEL_0.th18 ha hcL).mpr hac, (WAYBEL_0.th17 hb hcL).mpr hcb⟩
  · rintro ⟨hu, hd⟩
    have hcL : c ∈ L.carrier := ((AXIOMS.sep_iff _ _ _).mp hu).1
    exact (def4 hcL).mpr ⟨(WAYBEL_0.th18 ha hcL).mp hu, (WAYBEL_0.th17 hb hcL).mp hd⟩

/-- Cluster registration: `subrelstr [#a, b#]` is meet-inheriting in a `with_infima` Poset. -/
theorem subrelstr_interval_isMeetInheriting {L : RelStr.{u}} (hP : isPoset L) (hI : withInfima L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    YELLOW_0.isMeetInheriting L (YELLOW_0.subrelstr L (intervalSet L a b)) := by
  intro x y hx hy _
  have hxL := intervalSet_subset L a b x hx
  have hyL := intervalSet_subset L a b y hy
  rw [YELLOW_0.th40 hP.2.2 hI hxL hyL]
  have hm := posetMeet_spec hI hxL hyL
  obtain ⟨hax, hxb⟩ := (def4 hxL).mp hx
  obtain ⟨hay, _⟩ := (def4 hyL).mp hy
  exact (def4 hm.1).mpr ⟨hm.2.2.2 a ha hax hay, hP.2.1 _ _ _ hm.1 hxL hb hm.2.1 hxb⟩

/-- Cluster registration: `subrelstr [#a, b#]` is join-inheriting in a `with_suprema` Poset. -/
theorem subrelstr_interval_isJoinInheriting {L : RelStr.{u}} (hP : isPoset L) (hS : withSuprema L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    YELLOW_0.isJoinInheriting L (YELLOW_0.subrelstr L (intervalSet L a b)) := by
  intro x y hx hy _
  have hxL := intervalSet_subset L a b x hx
  have hyL := intervalSet_subset L a b y hy
  rw [YELLOW_0.th41 hP.2.2 hS hxL hyL]
  have hj := posetJoin_spec hS hxL hyL
  obtain ⟨hax, hxb⟩ := (def4 hxL).mp hx
  obtain ⟨_, hyb⟩ := (def4 hyL).mp hy
  exact (def4 hj.1).mpr ⟨hP.2.1 _ _ _ ha hxL hj.1 hax hj.2.1, hj.2.2.2 b hb hxb hyb⟩

/-- `YELLOW11:14`: Diamond Isomorphism Theorem for modular lattices:
    `subrelstr [#b, a ⊔ b#]` and `subrelstr [#a ⊓ b, a#]` are isomorphic. -/
theorem th14 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hmod : isModular L)
    {a b : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier) :
    WAYBEL_1.areIsomorphic
      (YELLOW_0.subrelstr L (intervalSet L b (posetJoin L a b)))
      (YELLOW_0.subrelstr L (intervalSet L (posetMeet L a b) a)) := by
  have hI := hL.1; have hS := hL.2.1; have hr := hL.2.2.1; have ht := hL.2.2.2.1; have ha := hL.2.2.2.2
  let S1 := YELLOW_0.subrelstr L (intervalSet L b (posetJoin L a b))
  let S2 := YELLOW_0.subrelstr L (intervalSet L (posetMeet L a b) a)
  have hS1_ne : ¬ STRUCT_0.isEmpty S1.toOneSorted := fun h0 =>
    (XBOOLE_0.empty_iff b).mp (h0 ▸ (def4 hbL).mpr ⟨hr b hbL, (posetJoin_spec hS haL hbL).2.2.1⟩)
  have hS2_ne : ¬ STRUCT_0.isEmpty S2.toOneSorted := fun h0 =>
    (XBOOLE_0.empty_iff a).mp (h0 ▸ (def4 haL).mpr ⟨(posetMeet_spec hI haL hbL).2.1, hr a haL⟩)
  obtain ⟨f, hfn, hdom, happ⟩ := FUNCT_1.sch_Lambda S1.carrier (fun x => posetMeet L a x)
  have hmaps : ∀ x, x ∈ S1.carrier → posetMeet L a x ∈ S2.carrier := by
    intro x hx
    have hxL := intervalSet_subset L _ _ x hx
    obtain ⟨hbx, hxab⟩ := (def4 hxL).mp hx
    have hle1 : le L (posetMeet L a b) (posetMeet L a x) := meet_mono ht hI haL hbL haL hxL (hr a haL) hbx
    have hle2 : le L (posetMeet L a x) a := (posetMeet_spec hI haL hxL).2.1
    exact (def4 (meet_mem hI haL hxL)).mpr ⟨hle1, hle2⟩
  have hf_fnOf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier :=
    ⟨⟨hfn, fun p hp => by
        obtain ⟨x, y, rfl⟩ := hfn.1 p hp
        have h1 := (FUNCT_1.th1 hfn.2).mp hp
        have hx1 : x ∈ S1.carrier := hdom ▸ h1.1
        exact ZFMISC_1.th87.mpr ⟨hx1, h1.2 ▸ happ x hx1 ▸ hmaps x hx1⟩⟩,
      fun _ => hdom, fun h0 => absurd h0 hS2_ne⟩
  have hrng : RELAT_1.rng f = S2.carrier := by
    apply TARSKI.th1; intro y
    rw [FUNCT_1.def3 hfn.2, hdom]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [happ x hx]; exact hmaps x hx
    · intro hy
      have hyL := intervalSet_subset L _ _ y hy
      obtain ⟨haby, hya⟩ := (def4 hyL).mp hy
      have hyb_mem : posetJoin L y b ∈ S1.carrier := by
        have hle1 : le L b (posetJoin L y b) := (posetJoin_spec hS hyL hbL).2.2.1
        have hle2 : le L (posetJoin L y b) (posetJoin L a b) := join_mono ht hS hyL hbL haL hbL hya (hr b hbL)
        exact (def4 (join_mem hS hyL hbL)).mpr ⟨hle1, hle2⟩
      refine ⟨posetJoin L y b, hyb_mem, ?_⟩
      rw [happ _ hyb_mem, meet_comm ha hI haL (join_mem hS hyL hbL),
          ← hmod y b a hyL hbL haL hya, meet_comm ha hI hbL haL]
      exact ((YELLOW_0.th24 ha hr hS hyL (meet_mem hI haL hbL)).mpr haby)
  have hord : ∀ x y, x ∈ S1.carrier → y ∈ S1.carrier →
      (le S1 x y ↔ le S2 (FUNCT_1.apply f x) (FUNCT_1.apply f y)) := by
    intro x y hx hy
    have hxL := intervalSet_subset L _ _ x hx
    have hyL := intervalSet_subset L _ _ y hy
    have hx' : x ∈ intervalSet L b (posetJoin L a b) := hx
    have hy' : y ∈ intervalSet L b (posetJoin L a b) := hy
    have hfx' : FUNCT_1.apply f x ∈ intervalSet L (posetMeet L a b) a := FUNCT_2.th5 hf_fnOf hS2_ne hx
    have hfy' : FUNCT_1.apply f y ∈ intervalSet L (posetMeet L a b) a := FUNCT_2.th5 hf_fnOf hS2_ne hy
    change le (YELLOW_0.subrelstr L (intervalSet L b (posetJoin L a b))) x y ↔
      le (YELLOW_0.subrelstr L (intervalSet L (posetMeet L a b) a)) (FUNCT_1.apply f x) (FUNCT_1.apply f y)
    rw [subrelstr_le_iff hx' hy', subrelstr_le_iff hfx' hfy', happ x hx, happ y hy]
    constructor
    · intro hxy; exact meet_mono ht hI haL hxL haL hyL (hr a haL) hxy
    · intro hax_ay
      obtain ⟨hbx, hxab⟩ := (def4 hxL).mp hx
      obtain ⟨hby, hyab⟩ := (def4 hyL).mp hy
      have hx_rec : posetJoin L b (posetMeet L a x) = x := by
        rw [hmod b a x hbL haL hxL hbx, join_comm ha hS hbL haL,
            meet_comm ha hI (join_mem hS haL hbL) hxL,
            (meet_eq_left_iff hr ha hI hxL (join_mem hS haL hbL)).mpr hxab]
      have hy_rec : posetJoin L b (posetMeet L a y) = y := by
        rw [hmod b a y hbL haL hyL hby, join_comm ha hS hbL haL,
            meet_comm ha hI (join_mem hS haL hbL) hyL,
            (meet_eq_left_iff hr ha hI hyL (join_mem hS haL hbL)).mpr hyab]
      rw [← hx_rec, ← hy_rec]
      exact join_mono ht hS hbL (meet_mem hI haL hxL) hbL (meet_mem hI haL hyL) (hr b hbL) hax_ay
  have h11 : FUNCT_1.isOneToOne f := (FUNCT_1.def4 f).mpr fun x y hx hy heq => by
    rw [hdom] at hx hy
    have hxL := intervalSet_subset L _ _ x hx
    have hyL := intervalSet_subset L _ _ y hy
    have hfxL := intervalSet_subset L _ _ _ (FUNCT_2.th5 hf_fnOf hS2_ne hx)
    have hx' : x ∈ intervalSet L b (posetJoin L a b) := hx
    have hy' : y ∈ intervalSet L b (posetJoin L a b) := hy
    have hfy' : FUNCT_1.apply f y ∈ intervalSet L (posetMeet L a b) a := FUNCT_2.th5 hf_fnOf hS2_ne hy
    have href : le S2 (FUNCT_1.apply f y) (FUNCT_1.apply f y) :=
      (subrelstr_le_iff hfy' hfy').mpr (hr _ (heq ▸ hfxL))
    have h1 : le S1 x y := (hord x y hx hy).mpr (by rw [heq]; exact href)
    have h2 : le S1 y x := (hord y x hy hx).mpr (by rw [heq]; exact href)
    exact ha x y hxL hyL ((subrelstr_le_iff hx' hy').mp h1) ((subrelstr_le_iff hy' hx').mp h2)
  exact ⟨f, hf_fnOf, (WAYBEL_0.th66 hS1_ne hS2_ne hf_fnOf).mpr ⟨h11, hrng, hord⟩⟩

/-! ## Finite Lattice Registrations -/

/-- Cluster registration: there exists a finite non-empty `LATTICE`. -/
theorem exists_finite_nonEmpty_LATTICE :
    ∃ L : RelStr.{u}, FINSET_1.isFinite L.carrier ∧ ¬ STRUCT_0.isEmpty L.toOneSorted ∧ WAYBEL_0.isLATTICE L := by
  let D : TarskiSet.{u} := TARSKI.singleton (∅ : TarskiSet.{u})
  let L : RelStr.{u} := YELLOW_1.InclPoset D
  have hne : ¬ STRUCT_0.isEmpty L.toOneSorted := fun h0 => by
    have h0m : (∅ : TarskiSet.{u}) ∈ L.carrier := mem_singleton_iff.mpr rfl
    exact (XBOOLE_0.empty_iff (∅ : TarskiSet.{u})).mp (h0 ▸ h0m)
  have hfin : FINSET_1.isFinite L.carrier := by
    change FINSET_1.isFinite (TARSKI.singleton (∅ : TarskiSet.{u}))
    exact FINSET_1.singleton_isFinite (∅ : TarskiSet.{u})
  have hI : withInfima L := ⟨hne, fun x y hx hy => by
    have hx0 := mem_singleton_iff.mp hx; have hy0 := mem_singleton_iff.mp hy
    rw [hx0, hy0]
    exact ⟨∅, mem_singleton_iff.mpr rfl, (inclPoset_isPoset D).1 _ (mem_singleton_iff.mpr rfl),
      (inclPoset_isPoset D).1 _ (mem_singleton_iff.mpr rfl), fun z hz h _ => h⟩⟩
  have hS : withSuprema L := ⟨hne, fun x y hx hy => by
    have hx0 := mem_singleton_iff.mp hx; have hy0 := mem_singleton_iff.mp hy
    rw [hx0, hy0]
    exact ⟨∅, mem_singleton_iff.mpr rfl, (inclPoset_isPoset D).1 _ (mem_singleton_iff.mpr rfl),
      (inclPoset_isPoset D).1 _ (mem_singleton_iff.mpr rfl), fun z hz h _ => h⟩⟩
  exact ⟨L, hfin, hne, hI, hS, inclPoset_isPoset D⟩

/-- Cluster registration: every finite non-empty Semilattice is lower-bounded. -/
theorem finite_semilattice_isLowerBounded {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hL : WAYBEL_0.isSemilattice L)
    (hfin : FINSET_1.isFinite L.carrier) :
    YELLOW_0.isLowerBounded L := by
  have hI := hL.1; have ht := hL.2.2.1
  obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hne
  let P : TarskiSet.{u} → Prop := fun B => ∃ a, a ∈ L.carrier ∧ ∀ c, c ∈ L.carrier → c ∈ B → le L a c
  have h0 : P (∅ : TarskiSet.{u}) := ⟨a0, ha0, fun _ _ h => absurd h (XBOOLE_0.empty_iff _).mp⟩
  have hs : ∀ x B, x ∈ L.carrier → B ⊆ L.carrier → P B → P (B ∪ TARSKI.singleton x) := by
    intro x B hx _ ⟨a, ha, haB⟩
    have hm := posetMeet_spec hI ha hx
    refine ⟨posetMeet L a x, hm.1, fun c hc hcU => ?_⟩
    rcases (XBOOLE_0.def3 B (TARSKI.singleton x) c).mp hcU with hcB | hcx
    · exact ht _ _ _ hm.1 ha hc hm.2.1 (haB c hc hcB)
    · rw [mem_singleton_iff.mp hcx]; exact hm.2.2.1
  exact FINSET_1.sch_Finite P hfin h0 hs

/-- Cluster registration: every finite non-empty LATTICE is complete. -/
theorem finite_LATTICE_isComplete {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hL : WAYBEL_0.isLATTICE L)
    (hfin : FINSET_1.isFinite L.carrier) :
    isCompletePoset L := by
  apply YELLOW_0.th53; intro X hX
  by_cases hX0 : X = (∅ : TarskiSet.{u})
  · rw [hX0]
    exact (YELLOW_0.th42 (finite_semilattice_isLowerBounded hne ⟨hL.1, hL.2.2⟩ hfin) hL.2.2.2.2).1
  · have hXfin : FINSET_1.isFinite X := FINSET_1.th1 hX hfin
    exact (YELLOW_0.th54 hne hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2).mp hL.2.1 X hXfin hX0 hX

end YELLOW11
