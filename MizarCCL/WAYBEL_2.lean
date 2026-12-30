module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FINSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.XTUPLE_0
public import MizarCCL.WELLORD2
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.ORDERS_3
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_1
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_4

/-
Copyright (c) 1996-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# WAYBEL_2 — Meet-continuous Lattices

1-1 Lean 4 translation of `vendor/mml/waybel_2.miz`
(Artur Korniłowicz, *Meet-continuous Lattices*).
-/

@[expose] public section

namespace WAYBEL_2

open ORDERS_2 (RelStr)

universe u

/-! ## Local Helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

theorem nonempty_exists {A : TarskiSet.{u}} (h : A ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ A :=
  Classical.byContradiction fun hne => h (TARSKI.extensionality fun w =>
    ⟨fun hw => (hne ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

private theorem sup_mem {L : RelStr.{u}} {X : TarskiSet.{u}}
    (hex : YELLOW_0.exSupOf X L) : YELLOW_0.sup X L ∈ L.carrier :=
  (YELLOW_0.def9 hex).1

private theorem inf_mem {L : RelStr.{u}} {X : TarskiSet.{u}}
    (hex : YELLOW_0.exInfOf X L) : YELLOW_0.inf X L ∈ L.carrier :=
  (YELLOW_0.def10 hex).1

private theorem join_mem {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetJoin L a b ∈ L.carrier :=
  (LATTICE3.posetJoin_spec hS ha hb).1

private theorem meet_mem {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetMeet L a b ∈ L.carrier :=
  (LATTICE3.posetMeet_spec hI ha hb).1

private theorem mem_singleton_iff {a x : TarskiSet.{u}} :
    x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem singleton_sub {X a : TarskiSet.{u}} (ha : a ∈ X) :
    TARSKI.singleton a ⊆ X :=
  fun _ hx => (mem_singleton_iff.mp hx) ▸ ha

private theorem singleton_nonempty (a : TarskiSet.{u}) :
    TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) := fun h => by
  have hm : a ∈ TARSKI.singleton a := mem_singleton_iff.mpr rfl
  rw [h] at hm
  exact not_mem_empty a hm

private theorem singleton_directed {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isDirected L (TARSKI.singleton x) := by
  intro a b _ _ ha hb
  have ha' : a = x := mem_singleton_iff.mp ha
  have hb' : b = x := mem_singleton_iff.mp hb
  rw [ha', hb']
  exact ⟨x, hx, mem_singleton_iff.mpr rfl, hr x hx, hr x hx⟩

private theorem singleton_filtered {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isFiltered L (TARSKI.singleton x) := by
  intro a b _ _ ha hb
  have ha' : a = x := mem_singleton_iff.mp ha
  have hb' : b = x := mem_singleton_iff.mp hb
  rw [ha', hb']
  exact ⟨x, hx, mem_singleton_iff.mpr rfl, hr x hx, hr x hx⟩

private theorem fun_dom_eq {f X Y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hYne : Y ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom f = X :=
  ((FUNCT_2.def1 f X Y).mp hf.2).1 hYne

private theorem fun_apply_mem {f X Y x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hYne : Y ≠ (∅ : TarskiSet.{u})) (hx : x ∈ X) :
    FUNCT_1.apply f x ∈ Y :=
  FUNCT_2.th5 hf hYne hx

private theorem fun_image_iff {f X Y A y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f X Y) (hYne : Y ≠ (∅ : TarskiSet.{u})) :
    y ∈ RELAT_1.image f A ↔ ∃ x, x ∈ X ∧ x ∈ A ∧ y = FUNCT_1.apply f x := by
  rw [RELAT_1.def13]
  constructor
  · rintro ⟨x, hp, hxA⟩
    have hxdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hp⟩
    have hxX : x ∈ X := (fun_dom_eq hf hYne) ▸ hxdom
    have hp2 : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
      (FUNCT_1.def2 (f := f) (x := x)).1 hxdom
    have heq : y = FUNCT_1.apply f x := hf.1.1.2 x y (FUNCT_1.apply f x) hp hp2
    exact ⟨x, hxX, hxA, heq⟩
  · rintro ⟨x, hxX, hxA, rfl⟩
    have hxdom : x ∈ RELAT_1.dom f := (fun_dom_eq hf hYne) ▸ hxX
    exact ⟨x, (FUNCT_1.def2 (f := f) (x := x)).1 hxdom, hxA⟩

private theorem upComplete_exSup {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ha : ORDERS_2.isAntisymmetric L) (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected L D) : YELLOW_0.exSupOf D L :=
  (WAYBEL_0.th75 hr ha).mp hup D hDsub hDne hDdir

/-! ## Preliminaries (Registrations and `Th1`–`Th17`) -/

/-- Mizar `WAYBEL_2` registration: `f.:Z` is non-empty for non-empty `Z ⊆ X`. -/
theorem reg_image_nonempty {X Y f Z : TarskiSet.{u}}
    (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hZsub : Z ⊆ X) (hZne : Z ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.image f Z ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hxZ⟩ := nonempty_exists hZne
  intro hemp
  have hm : FUNCT_1.apply f x ∈ RELAT_1.image f Z :=
    (fun_image_iff hf hYne).mpr ⟨x, hZsub x hxZ, hxZ, rfl⟩
  rw [hemp] at hm
  exact not_mem_empty _ hm

/-- Mizar `WAYBEL_2` registration: reflexive connected non-empty `RelStr` has infima and suprema. -/
theorem reg_connected_with_infima_suprema {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) (hc : WAYBEL_0.isConnected L) :
    LATTICE3.withInfima L ∧ LATTICE3.withSuprema L := by
  constructor
  · refine ⟨hLne, fun x y hx hy => ?_⟩
    rcases hc x y hx hy with hxy | hyx
    · exact ⟨x, hx, hr x hx, hxy, fun z _ hzx _ => hzx⟩
    · exact ⟨y, hy, hyx, hr y hy, fun z _ _ hzy => hzy⟩
  · refine ⟨hLne, fun x y hx hy => ?_⟩
    rcases hc x y hx hy with hxy | hyx
    · exact ⟨y, hy, hxy, hr y hy, fun z _ _ hyz => hyz⟩
    · exact ⟨x, hx, hr x hx, hyx, fun z _ hxz _ => hxz⟩

/-- Mizar `WAYBEL_2` registration: `[#]C` is directed for any chain `C`. -/
theorem reg_chain_directed {C : RelStr.{u}} (hC : WAYBEL_0.isChain C) :
    WAYBEL_0.isDirected C C.carrier := by
  intro x y hx hy _ _
  rcases hC.1 x y hx hy with hxy | hyx
  · exact ⟨y, hy, hy, hxy, hC.2.2.1 y hy⟩
  · exact ⟨x, hx, hx, hC.2.2.1 x hx, hyx⟩

/-- Mizar `WAYBEL_2:1` (`Th1`): `ex_sup_of {x} "/\" D, L`. -/
theorem th1 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {D x : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected L D) (hx : x ∈ L.carrier) :
    YELLOW_0.exSupOf (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L := by
  have hsub := YELLOW_4.subsetMeet_sub L (TARSKI.singleton x) D
  have hne := YELLOW_4.subsetMeet_nonempty hS.1 (singleton_sub hx) hDsub (singleton_nonempty x) hDne
  have hdir := YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1
    (singleton_directed hS.2.1 hx) hDdir
  exact upComplete_exSup hS.2.1 hS.2.2.2 hup hsub hne hdir

/-- Mizar `WAYBEL_2:2` (unlabeled): `ex_sup_of {x} "\/" D, L`. -/
theorem th2 {L : RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {D x : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected L D) (hx : x ∈ L.carrier) :
    YELLOW_0.exSupOf (YELLOW_4.subsetJoin L (TARSKI.singleton x) D) L := by
  have hsub := YELLOW_4.subsetJoin_sub L (TARSKI.singleton x) D
  have hne := YELLOW_4.subsetJoin_nonempty hS.1 (singleton_sub hx) hDsub (singleton_nonempty x) hDne
  have hdir := YELLOW_4.subsetJoin_directed hS.2.2.1 hS.1
    (singleton_directed hS.2.1 hx) hDdir
  exact upComplete_exSup hS.2.1 hS.2.2.2 hup hsub hne hdir

/-- Mizar `WAYBEL_2:3` (`Th3`): `A is_<=_than sup (A "\/" B)`. -/
theorem th3 {L : RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {A B : TarskiSet.{u}} (hAsub : A ⊆ L.carrier) (hBsub : B ⊆ L.carrier)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u}))
    (hAdir : WAYBEL_0.isDirected L A) (hBdir : WAYBEL_0.isDirected L B) :
    LATTICE3.isSetLEThan L A (YELLOW_0.sup (YELLOW_4.subsetJoin L A B) L) := by
  have hABsub := YELLOW_4.subsetJoin_sub L A B
  have hABne := YELLOW_4.subsetJoin_nonempty hS.1 hAsub hBsub hAne hBne
  have hABdir := YELLOW_4.subsetJoin_directed hS.2.2.1 hS.1 hAdir hBdir
  have hexAB := upComplete_exSup hS.2.1 hS.2.2.2 hup hABsub hABne hABdir
  have hsupAB := (YELLOW_0.def9 hexAB).2.1
  obtain ⟨b, hbB⟩ := nonempty_exists hBne
  intro a haL haA
  have hbL := hBsub b hbB
  have habm : LATTICE3.posetJoin L a b ∈ YELLOW_4.subsetJoin L A B :=
    (YELLOW_4.mem_subsetJoin_iff hS.1).mpr ⟨a, b, haL, hbL, haA, hbB, rfl⟩
  have hjs := LATTICE3.posetJoin_spec hS.1 haL hbL
  exact hS.2.2.1 a (LATTICE3.posetJoin L a b) _ haL hjs.1 (sup_mem hexAB)
    hjs.2.1 (hsupAB _ hjs.1 habm)

/-- Mizar `WAYBEL_2:4` (`Th4`): `sup (A "\/" B) = sup A "\/" sup B`. -/
theorem th4 {L : RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {A B : TarskiSet.{u}} (hAsub : A ⊆ L.carrier) (hBsub : B ⊆ L.carrier)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u}))
    (hAdir : WAYBEL_0.isDirected L A) (hBdir : WAYBEL_0.isDirected L B) :
    YELLOW_0.sup (YELLOW_4.subsetJoin L A B) L =
      LATTICE3.posetJoin L (YELLOW_0.sup A L) (YELLOW_0.sup B L) := by
  have hexA := upComplete_exSup hS.2.1 hS.2.2.2 hup hAsub hAne hAdir
  have hexB := upComplete_exSup hS.2.1 hS.2.2.2 hup hBsub hBne hBdir
  have hABsub := YELLOW_4.subsetJoin_sub L A B
  have hABne := YELLOW_4.subsetJoin_nonempty hS.1 hAsub hBsub hAne hBne
  have hABdir := YELLOW_4.subsetJoin_directed hS.2.2.1 hS.1 hAdir hBdir
  have hexAB := upComplete_exSup hS.2.1 hS.2.2.2 hup hABsub hABne hABdir
  have hspA := YELLOW_0.def9 hexA
  have hspB := YELLOW_0.def9 hexB
  have hspAB := YELLOW_0.def9 hexAB
  have hj := LATTICE3.posetJoin_spec hS.1 hspA.1 hspB.1
  have hle1 : ORDERS_2.le L (YELLOW_0.sup (YELLOW_4.subsetJoin L A B) L)
      (LATTICE3.posetJoin L (YELLOW_0.sup A L) (YELLOW_0.sup B L)) := by
    apply hspAB.2.2.1 _ hj.1
    intro c _ hcAB
    obtain ⟨a, b, haL, hbL, haA, hbB, rfl⟩ := (YELLOW_4.mem_subsetJoin_iff hS.1).mp hcAB
    exact YELLOW_4.posetJoin_mono hS.2.2.1 hS.1 haL hbL hspA.1 hspB.1
      (hspA.2.1 a haL haA) (hspB.2.1 b hbL hbB)
  have hleA : ORDERS_2.le L (YELLOW_0.sup A L) (YELLOW_0.sup (YELLOW_4.subsetJoin L A B) L) :=
    hspA.2.2.1 _ hspAB.1 (th3 hS hup hAsub hBsub hAne hBne hAdir hBdir)
  have hleB : ORDERS_2.le L (YELLOW_0.sup B L) (YELLOW_0.sup (YELLOW_4.subsetJoin L A B) L) := by
    have hcomm := YELLOW_4.subsetJoin_comm hS.2.2.2 hS.1 A B
    have h3B := th3 hS hup hBsub hAsub hBne hAne hBdir hAdir
    rw [← hcomm] at h3B
    exact hspB.2.2.1 _ hspAB.1 h3B
  have hle2 : ORDERS_2.le L (LATTICE3.posetJoin L (YELLOW_0.sup A L) (YELLOW_0.sup B L))
      (YELLOW_0.sup (YELLOW_4.subsetJoin L A B) L) :=
    hj.2.2.2 _ hspAB.1 hleA hleB
  exact hS.2.2.2 _ _ hspAB.1 hj.1 hle1 hle2

/-- Helper family for `Th5`–`Th10`:
    `{ X ⊆ L : X ≠ ∅ ∧ directed X ∧ ∃ x ∈ proj1 D, X = {x} "/\" proj2 D }`. -/
noncomputable def meetSliceFamily (L D : TarskiSet.{u}) (R : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool L)
    (fun X => X ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected R X ∧
      ∃ x, x ∈ R.carrier ∧ x ∈ XTUPLE_0.proj1 D ∧
        X = YELLOW_4.subsetMeet R (TARSKI.singleton x) (XTUPLE_0.proj2 D))

/-- Helper sup-set for `Th5`, `Th8`–`Th10`:
    `{ sup X : X ∈ meetSliceFamily }`. -/
noncomputable def meetSliceSups (R : RelStr.{u}) (D : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep R.carrier
    (fun s => ∃ X, X ∈ meetSliceFamily R.carrier D R ∧ s = YELLOW_0.sup X R)

/-- Mizar `WAYBEL_2:5` (`Th5`):
    `{ sup ({x} "/\" proj2 D) : x ∈ proj1 D } = { sup X : X ∈ meetSliceFamily }`. -/
theorem th5 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {D : TarskiSet.{u}}
    (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    AXIOMS.sep L.carrier
        (fun s => ∃ x, x ∈ L.carrier ∧ x ∈ XTUPLE_0.proj1 D ∧
          s = YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (XTUPLE_0.proj2 D)) L) =
      meetSliceSups L D := by
  have hp2sub : XTUPLE_0.proj2 D ⊆ L.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  apply TARSKI.extensionality
  intro s
  unfold meetSliceSups meetSliceFamily
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hsL, x, hxL, hxp1, rfl⟩
    refine ⟨hsL, YELLOW_4.subsetMeet L (TARSKI.singleton x) (XTUPLE_0.proj2 D), ?_, rfl⟩
    rw [AXIOMS.sep_iff]
    refine ⟨(ZFMISC_1.def1 _ _).mpr (YELLOW_4.subsetMeet_sub L _ _),
      YELLOW_4.subsetMeet_nonempty hS.1 (singleton_sub hxL) hp2sub (singleton_nonempty x) hpne.2,
      YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1 (singleton_directed hS.2.1 hxL) hpdir.2,
      x, hxL, hxp1, rfl⟩
  · rintro ⟨hsL, X, hXfam, rfl⟩
    obtain ⟨_, _, _, x, hxL, hxp1, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hXfam
    exact ⟨hsL, x, hxL, hxp1, rfl⟩

/-- Mizar `WAYBEL_2:6` (`Th6`):
    `union (meetSliceFamily L.carrier D L) = proj1 D "/\" proj2 D`. -/
theorem th6 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {D : TarskiSet.{u}}
    (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    TARSKI.union (meetSliceFamily L.carrier D L) =
      YELLOW_4.subsetMeet L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) := by
  have hp2sub : XTUPLE_0.proj2 D ⊆ L.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  apply TARSKI.extensionality
  intro z
  rw [TARSKI.def4, YELLOW_4.mem_subsetMeet_iff hS.1]
  constructor
  · rintro ⟨X, hzX, hXfam⟩
    obtain ⟨_, _, _, x, hxL, hxp1, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hXfam
    obtain ⟨a, b, _, hbL, hax, hbp2, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hzX
    rw [mem_singleton_iff.mp hax]
    exact ⟨x, b, hxL, hbL, hxp1, hbp2, rfl⟩
  · rintro ⟨x, y, hxL, hyL, hxp1, hyp2, rfl⟩
    refine ⟨YELLOW_4.subsetMeet L (TARSKI.singleton x) (XTUPLE_0.proj2 D),
      (YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨x, y, hxL, hyL, mem_singleton_iff.mpr rfl, hyp2, rfl⟩,
      ?_⟩
    unfold meetSliceFamily
    rw [AXIOMS.sep_iff]
    exact ⟨(ZFMISC_1.def1 _ _).mpr (YELLOW_4.subsetMeet_sub L _ _),
      YELLOW_4.subsetMeet_nonempty hS.1 (singleton_sub hxL) hp2sub (singleton_nonempty x) hpne.2,
      YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1 (singleton_directed hS.2.1 hxL) hpdir.2,
      x, hxL, hxp1, rfl⟩

/-- Mizar `WAYBEL_2:7` (`Th7`): `ex_sup_of union (meetSliceFamily L.carrier D L), L`. -/
theorem th7 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}}
    (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    YELLOW_0.exSupOf (TARSKI.union (meetSliceFamily L.carrier D L)) L := by
  rw [th6 hS hDsub hDne hDdir]
  have hp1sub : XTUPLE_0.proj1 D ⊆ L.carrier := fun a ha => by
    obtain ⟨b, hp⟩ := (RELAT_1.dom_iff D a).mp ha
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ L.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  exact upComplete_exSup hS.2.1 hS.2.2.2 hup
    (YELLOW_4.subsetMeet_sub L _ _)
    (YELLOW_4.subsetMeet_nonempty hS.1 hp1sub hp2sub hpne.1 hpne.2)
    (YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1 hpdir.1 hpdir.2)

/-- Mizar `WAYBEL_2:8` (`Th8`): `ex_sup_of (meetSliceSups L D), L`. -/
theorem th8 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}}
    (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    YELLOW_0.exSupOf (meetSliceSups L D) L := by
  have hp1sub : XTUPLE_0.proj1 D ⊆ L.carrier := fun a ha => by
    obtain ⟨b, hp⟩ := (RELAT_1.dom_iff D a).mp ha
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ L.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  have hsub : meetSliceSups L D ⊆ L.carrier := fun _ hs => ((AXIOMS.sep_iff _ _ _).mp hs).1
  have hne : meetSliceSups L D ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hxp1⟩ := nonempty_exists hpne.1
    have hxL := hp1sub x hxp1
    have hex := th1 hS hup hp2sub hpne.2 hpdir.2 hxL
    intro hemp
    have hm : YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (XTUPLE_0.proj2 D)) L ∈
        meetSliceSups L D := by
      unfold meetSliceSups meetSliceFamily
      rw [AXIOMS.sep_iff]
      refine ⟨sup_mem hex, YELLOW_4.subsetMeet L (TARSKI.singleton x) (XTUPLE_0.proj2 D), ?_, rfl⟩
      rw [AXIOMS.sep_iff]
      exact ⟨(ZFMISC_1.def1 _ _).mpr (YELLOW_4.subsetMeet_sub L _ _),
        YELLOW_4.subsetMeet_nonempty hS.1 (singleton_sub hxL) hp2sub (singleton_nonempty x) hpne.2,
        YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1 (singleton_directed hS.2.1 hxL) hpdir.2,
        x, hxL, hxp1, rfl⟩
    rw [hemp] at hm
    exact not_mem_empty _ hm
  have hdir : WAYBEL_0.isDirected L (meetSliceSups L D) := by
    intro s1 s2 _ _ hs1 hs2
    obtain ⟨_, X1, hX1fam, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hs1
    obtain ⟨_, X2, hX2fam, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hs2
    obtain ⟨_, _, _, x1, hx1L, hx1p1, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hX1fam
    obtain ⟨_, _, _, x2, hx2L, hx2p1, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hX2fam
    obtain ⟨x3, hx3L, hx3p1, hx13, hx23⟩ := hpdir.1 x1 x2 hx1L hx2L hx1p1 hx2p1
    have hex1 := th1 hS hup hp2sub hpne.2 hpdir.2 hx1L
    have hex2 := th1 hS hup hp2sub hpne.2 hpdir.2 hx2L
    have hex3 := th1 hS hup hp2sub hpne.2 hpdir.2 hx3L
    have hsp1 := YELLOW_0.def9 hex1
    have hsp2 := YELLOW_0.def9 hex2
    have hsp3 := YELLOW_0.def9 hex3
    have hs3mem : YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x3) (XTUPLE_0.proj2 D)) L ∈
        meetSliceSups L D := by
      unfold meetSliceSups meetSliceFamily
      rw [AXIOMS.sep_iff]
      refine ⟨hsp3.1, YELLOW_4.subsetMeet L (TARSKI.singleton x3) (XTUPLE_0.proj2 D), ?_, rfl⟩
      rw [AXIOMS.sep_iff]
      exact ⟨(ZFMISC_1.def1 _ _).mpr (YELLOW_4.subsetMeet_sub L _ _),
        YELLOW_4.subsetMeet_nonempty hS.1 (singleton_sub hx3L) hp2sub (singleton_nonempty x3) hpne.2,
        YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1 (singleton_directed hS.2.1 hx3L) hpdir.2,
        x3, hx3L, hx3p1, rfl⟩
    have hle13 : ORDERS_2.le L
        (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x1) (XTUPLE_0.proj2 D)) L)
        (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x3) (XTUPLE_0.proj2 D)) L) := by
      apply hsp1.2.2.1 _ hsp3.1
      intro c hcL hc1
      obtain ⟨a, b, _, hbL, hax1, hbp2, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hc1
      have ha1 : a = x1 := mem_singleton_iff.mp hax1
      rw [ha1] at hcL ⊢
      have hmb : LATTICE3.posetMeet L x3 b ∈
          YELLOW_4.subsetMeet L (TARSKI.singleton x3) (XTUPLE_0.proj2 D) :=
        (YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨x3, b, hx3L, hbL, mem_singleton_iff.mpr rfl, hbp2, rfl⟩
      have hle_m := YELLOW_4.posetMeet_mono hS.2.2.1 hS.1 hx1L hbL hx3L hbL hx13 (hS.2.1 b hbL)
      exact hS.2.2.1 _ _ _ hcL (meet_mem hS.1 hx3L hbL) hsp3.1 hle_m
        (hsp3.2.1 _ (meet_mem hS.1 hx3L hbL) hmb)
    have hle23 : ORDERS_2.le L
        (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x2) (XTUPLE_0.proj2 D)) L)
        (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x3) (XTUPLE_0.proj2 D)) L) := by
      apply hsp2.2.2.1 _ hsp3.1
      intro c hcL hc2
      obtain ⟨a, b, _, hbL, hax2, hbp2, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hc2
      have ha2 : a = x2 := mem_singleton_iff.mp hax2
      rw [ha2] at hcL ⊢
      have hmb : LATTICE3.posetMeet L x3 b ∈
          YELLOW_4.subsetMeet L (TARSKI.singleton x3) (XTUPLE_0.proj2 D) :=
        (YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨x3, b, hx3L, hbL, mem_singleton_iff.mpr rfl, hbp2, rfl⟩
      have hle_m := YELLOW_4.posetMeet_mono hS.2.2.1 hS.1 hx2L hbL hx3L hbL hx23 (hS.2.1 b hbL)
      exact hS.2.2.1 _ _ _ hcL (meet_mem hS.1 hx3L hbL) hsp3.1 hle_m
        (hsp3.2.1 _ (meet_mem hS.1 hx3L hbL) hmb)
    exact ⟨_, hsp3.1, hs3mem, hle13, hle23⟩
  exact upComplete_exSup hS.2.1 hS.2.2.2 hup hsub hne hdir

/-- Mizar `WAYBEL_2:9` (`Th9`): `sup (meetSliceSups L D) ≤ sup (union (meetSliceFamily ...))`. -/
theorem th9 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}}
    (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    ORDERS_2.le L (YELLOW_0.sup (meetSliceSups L D) L)
      (YELLOW_0.sup (TARSKI.union (meetSliceFamily L.carrier D L)) L) := by
  have hexU := th7 hS hup hDsub hDne hDdir
  have hexS := th8 hS hup hDsub hDne hDdir
  have hspU := YELLOW_0.def9 hexU
  have hspS := YELLOW_0.def9 hexS
  apply hspS.2.2.1 _ hspU.1
  intro s _ hsM
  obtain ⟨_, X, hXfam, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hsM
  obtain ⟨hXpow, hXne, hXdir, _⟩ := (AXIOMS.sep_iff _ _ _).mp hXfam
  have hXsub : X ⊆ L.carrier := (ZFMISC_1.def1 _ _).mp hXpow
  have hexX := upComplete_exSup hS.2.1 hS.2.2.2 hup hXsub hXne hXdir
  have hspX := YELLOW_0.def9 hexX
  apply hspX.2.2.1 _ hspU.1
  intro c hcL hcX
  exact hspU.2.1 c hcL ((TARSKI.def4 _ c).mpr ⟨X, hcX, hXfam⟩)

/-- Mizar `WAYBEL_2:10` (`Th10`): `sup (meetSliceSups L D) = sup (union (meetSliceFamily ...))`. -/
theorem th10 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}}
    (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    YELLOW_0.sup (meetSliceSups L D) L =
      YELLOW_0.sup (TARSKI.union (meetSliceFamily L.carrier D L)) L := by
  have hexU := th7 hS hup hDsub hDne hDdir
  have hexS := th8 hS hup hDsub hDne hDdir
  have hspU := YELLOW_0.def9 hexU
  have hspS := YELLOW_0.def9 hexS
  have hle1 := th9 hS hup hDsub hDne hDdir
  have hle2 : ORDERS_2.le L (YELLOW_0.sup (TARSKI.union (meetSliceFamily L.carrier D L)) L)
      (YELLOW_0.sup (meetSliceSups L D) L) := by
    apply hspU.2.2.1 _ hspS.1
    intro c hcL hcU
    obtain ⟨X, hcX, hXfam⟩ := (TARSKI.def4 _ c).mp hcU
    obtain ⟨hXpow, hXne, hXdir, _⟩ := (AXIOMS.sep_iff _ _ _).mp hXfam
    have hXsub : X ⊆ L.carrier := (ZFMISC_1.def1 _ _).mp hXpow
    have hexX := upComplete_exSup hS.2.1 hS.2.2.2 hup hXsub hXne hXdir
    have hspX := YELLOW_0.def9 hexX
    have hsupXmem : YELLOW_0.sup X L ∈ meetSliceSups L D :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hspX.1, X, hXfam, rfl⟩
    exact hS.2.2.1 c (YELLOW_0.sup X L) _ hcL hspX.1 hspS.1
      (hspX.2.1 c hcL hcX) (hspS.2.1 _ hspX.1 hsupXmem)
  exact hS.2.2.2 _ _ hspS.1 hspU.1 hle1 hle2

/-- Mizar `WAYBEL_2` registration: `[:S, T:]` is up-complete for up-complete reflexive `S, T`. -/
theorem reg_prod_up_complete {S T : RelStr.{u}}
    (hupS : WAYBEL_0.isUpComplete S) (hupT : WAYBEL_0.isUpComplete T) :
    WAYBEL_0.isUpComplete (YELLOW_3.prodRelStr S T) := by
  intro D hDsub hDne hDdir
  have hp1sub : XTUPLE_0.proj1 D ⊆ S.carrier := fun a ha => by
    obtain ⟨b, hp⟩ := (RELAT_1.dom_iff D a).mp ha
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ T.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  obtain ⟨s, hsS, hsubS, hslubS⟩ := hupS (XTUPLE_0.proj1 D) hp1sub hpne.1 hpdir.1
  obtain ⟨t, htT, hsubT, hslubT⟩ := hupT (XTUPLE_0.proj2 D) hp2sub hpne.2 hpdir.2
  refine ⟨TARSKI.pair s t, ZFMISC_1.th87.mpr ⟨hsS, htT⟩, ?_, ?_⟩
  · exact (YELLOW_3.th31 hDsub).mpr ⟨hsubS, hsubT⟩
  · intro b hbST hbu
    obtain ⟨b1, b2, hb1S, hb2T, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hbST
    have hbu' := (YELLOW_3.th31 hDsub).mp hbu
    exact YELLOW_3.th11.mp
      ⟨hslubS b1 hb1S hbu'.1, hslubT b2 hb2T hbu'.2⟩

/-- Mizar `WAYBEL_2:11` (unlabeled): if `[:S, T:]` is up-complete, then `S` and `T` are up-complete. -/
theorem th11 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hrS : ORDERS_2.isReflexive S) (hrT : ORDERS_2.isReflexive T)
    (haS : ORDERS_2.isAntisymmetric S) (haT : ORDERS_2.isAntisymmetric T)
    (hup : WAYBEL_0.isUpComplete (YELLOW_3.prodRelStr S T)) :
    WAYBEL_0.isUpComplete S ∧ WAYBEL_0.isUpComplete T := by
  have hrST : ORDERS_2.isReflexive (YELLOW_3.prodRelStr S T) := fun p hp => by
    obtain ⟨a, b, haS', hbT', rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    exact YELLOW_3.th11.mp ⟨hrS a haS', hrT b hbT'⟩
  have haST : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr S T) := fun p q hp hq hpq hqp => by
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
    have h1 := YELLOW_3.th11.mpr hpq
    have h2 := YELLOW_3.th11.mpr hqp
    rw [haS a1 a2 ha1 ha2 h1.1 h2.1, haT b1 b2 hb1 hb2 h1.2 h2.2]
  constructor
  · apply (WAYBEL_0.th75 hrS haS).mpr
    intro D hDsub hDne hDdir
    obtain ⟨t, htT⟩ := nonempty_exists hTne
    let P := ZFMISC_1.product D (TARSKI.singleton t)
    have hPsub : P ⊆ (YELLOW_3.prodRelStr S T).carrier := fun p hp => by
      obtain ⟨a, b, haD, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact ZFMISC_1.th87.mpr ⟨hDsub a haD, (mem_singleton_iff.mp hb) ▸ htT⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := fun hemp => by
      obtain ⟨d, hdD⟩ := nonempty_exists hDne
      have hm : TARSKI.pair d t ∈ P := ZFMISC_1.th87.mpr ⟨hdD, mem_singleton_iff.mpr rfl⟩
      rw [hemp] at hm
      exact not_mem_empty _ hm
    have hPdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr S T) P := by
      intro p q _ _ hp hq
      obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
      have hb1' : b1 = t := mem_singleton_iff.mp hb1
      have hb2' : b2 = t := mem_singleton_iff.mp hb2
      rw [hb1', hb2']
      obtain ⟨a3, ha3S, ha3D, h13, h23⟩ := hDdir a1 a2 (hDsub a1 ha1) (hDsub a2 ha2) ha1 ha2
      exact ⟨TARSKI.pair a3 t, ZFMISC_1.th87.mpr ⟨ha3S, htT⟩,
        ZFMISC_1.th87.mpr ⟨ha3D, mem_singleton_iff.mpr rfl⟩,
        YELLOW_3.th11.mp ⟨h13, hrT t htT⟩,
        YELLOW_3.th11.mp ⟨h23, hrT t htT⟩⟩
    have hexP := upComplete_exSup hrST haST hup hPsub hPne hPdir
    have hp1eq : XTUPLE_0.proj1 P = D := by
      apply TARSKI.extensionality
      intro a
      constructor
      · intro h; obtain ⟨b, hp⟩ := (RELAT_1.dom_iff P a).mp h; exact (ZFMISC_1.th87.mp hp).1
      · intro haD; exact (RELAT_1.dom_iff P a).mpr ⟨t, ZFMISC_1.th87.mpr ⟨haD, mem_singleton_iff.mpr rfl⟩⟩

    have h41 := (YELLOW_3.th41 haS haT hPsub).mpr hexP
    rw [hp1eq] at h41
    exact h41.1
  · apply (WAYBEL_0.th75 hrT haT).mpr
    intro D hDsub hDne hDdir
    obtain ⟨s, hsS⟩ := nonempty_exists hSne
    let P := ZFMISC_1.product (TARSKI.singleton s) D
    have hPsub : P ⊆ (YELLOW_3.prodRelStr S T).carrier := fun p hp => by
      obtain ⟨a, b, ha, hbD, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      exact ZFMISC_1.th87.mpr ⟨(mem_singleton_iff.mp ha) ▸ hsS, hDsub b hbD⟩
    have hPne : P ≠ (∅ : TarskiSet.{u}) := fun hemp => by
      obtain ⟨d, hdD⟩ := nonempty_exists hDne
      have hm : TARSKI.pair s d ∈ P := ZFMISC_1.th87.mpr ⟨mem_singleton_iff.mpr rfl, hdD⟩
      rw [hemp] at hm
      exact not_mem_empty _ hm
    have hPdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr S T) P := by
      intro p q _ _ hp hq
      obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
      obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
      have ha1' : a1 = s := mem_singleton_iff.mp ha1
      have ha2' : a2 = s := mem_singleton_iff.mp ha2
      rw [ha1', ha2']
      obtain ⟨b3, hb3T, hb3D, h13, h23⟩ := hDdir b1 b2 (hDsub b1 hb1) (hDsub b2 hb2) hb1 hb2
      exact ⟨TARSKI.pair s b3, ZFMISC_1.th87.mpr ⟨hsS, hb3T⟩,
        ZFMISC_1.th87.mpr ⟨mem_singleton_iff.mpr rfl, hb3D⟩,
        YELLOW_3.th11.mp ⟨hrS s hsS, h13⟩,
        YELLOW_3.th11.mp ⟨hrS s hsS, h23⟩⟩
    have hexP := upComplete_exSup hrST haST hup hPsub hPne hPdir
    have hp2eq : XTUPLE_0.proj2 P = D := by
      apply TARSKI.extensionality
      intro b
      constructor
      · intro h; obtain ⟨a, hp⟩ := (RELAT_1.rng_iff P b).mp h; exact (ZFMISC_1.th87.mp hp).2
      · intro hbD; exact (RELAT_1.rng_iff P b).mpr ⟨s, ZFMISC_1.th87.mpr ⟨mem_singleton_iff.mpr rfl, hbD⟩⟩

    have h41 := (YELLOW_3.th41 haS haT hPsub).mpr hexP
    rw [hp2eq] at h41
    exact h41.2

/-- Mizar `WAYBEL_2:12` (`Th12`): `sup D = [sup proj1 D, sup proj2 D]`. -/
theorem th12 {L : RelStr.{u}}
    (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}}
    (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    YELLOW_0.sup D (YELLOW_3.prodRelStr L L) =
      TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) L) (YELLOW_0.sup (XTUPLE_0.proj2 D) L) := by
  have hp1sub : XTUPLE_0.proj1 D ⊆ L.carrier := fun a ha' => by
    obtain ⟨b, hp⟩ := (RELAT_1.dom_iff D a).mp ha'
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ L.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  have hex1 := upComplete_exSup hr ha hup hp1sub hpne.1 hpdir.1
  have hex2 := upComplete_exSup hr ha hup hp2sub hpne.2 hpdir.2
  have hupProd := reg_prod_up_complete hup hup
  have hrProd : ORDERS_2.isReflexive (YELLOW_3.prodRelStr L L) := fun p hp => by
    obtain ⟨a, b, haL, hbL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    exact YELLOW_3.th11.mp ⟨hr a haL, hr b hbL⟩
  have haProd : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr L L) := fun p q hp hq hpq hqp => by
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
    have h1 := YELLOW_3.th11.mpr hpq
    have h2 := YELLOW_3.th11.mpr hqp
    rw [ha a1 a2 ha1 ha2 h1.1 h2.1, ha b1 b2 hb1 hb2 h1.2 h2.2]
  have hexD := upComplete_exSup hrProd haProd hupProd hDsub hDne hDdir
  have hsp1 := YELLOW_0.def9 hex1
  have hsp2 := YELLOW_0.def9 hex2
  have hspD := YELLOW_0.def9 hexD
  have hpairm : TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) L) (YELLOW_0.sup (XTUPLE_0.proj2 D) L) ∈
      (YELLOW_3.prodRelStr L L).carrier := ZFMISC_1.th87.mpr ⟨hsp1.1, hsp2.1⟩
  have hpairub : LATTICE3.isSetLEThan (YELLOW_3.prodRelStr L L) D
      (TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) L) (YELLOW_0.sup (XTUPLE_0.proj2 D) L)) :=
    (YELLOW_3.th31 hDsub).mpr ⟨hsp1.2.1, hsp2.2.1⟩
  have hpairlub : ∀ b, b ∈ (YELLOW_3.prodRelStr L L).carrier →
      LATTICE3.isSetLEThan (YELLOW_3.prodRelStr L L) D b →
      ORDERS_2.le (YELLOW_3.prodRelStr L L)
        (TARSKI.pair (YELLOW_0.sup (XTUPLE_0.proj1 D) L) (YELLOW_0.sup (XTUPLE_0.proj2 D) L)) b := by
    intro b hb hbu
    obtain ⟨b1, b2, hb1, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hb
    have hbu' := (YELLOW_3.th31 hDsub).mp hbu
    exact YELLOW_3.th11.mp ⟨hsp1.2.2.1 b1 hb1 hbu'.1, hsp2.2.2.1 b2 hb2 hbu'.2⟩
  exact haProd _ _ hspD.1 hpairm (hspD.2.2.1 _ hpairm hpairub) (hpairlub _ hspD.1 hspD.2.1)

/-- Mizar `WAYBEL_2:13` (`Th13`): `f.:(downarrow D) ⊆ downarrow (f.:D)` for monotone `f`. -/
theorem th13 {S1 S2 : RelStr.{u}} {D f : TarskiSet.{u}}
    (hS2ne : ¬ STRUCT_0.isEmpty S2.toOneSorted)
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hmon : ORDERS_3.isMonotone S1 S2 f) :
    RELAT_1.image f (WAYBEL_0.downarrow S1 D) ⊆ WAYBEL_0.downarrow S2 (RELAT_1.image f D) := by
  intro y hy
  obtain ⟨x, hx1, hxdown, rfl⟩ := (fun_image_iff hf hS2ne).mp hy
  obtain ⟨_, d, hd1, hxd, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp hxdown
  have hfx2 := fun_apply_mem hf hS2ne hx1
  have hfd2 := fun_apply_mem hf hS2ne hd1
  have hfdIm : FUNCT_1.apply f d ∈ RELAT_1.image f D :=
    (fun_image_iff hf hS2ne).mpr ⟨d, hd1, hdD, rfl⟩
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hfx2, FUNCT_1.apply f d, hfd2, hmon x d hx1 hd1 hxd, hfdIm⟩

/-- Mizar `WAYBEL_2:14` (`Th14`): `f.:(uparrow D) ⊆ uparrow (f.:D)` for monotone `f`. -/
theorem th14 {S1 S2 : RelStr.{u}} {D f : TarskiSet.{u}}
    (hS2ne : ¬ STRUCT_0.isEmpty S2.toOneSorted)
    (hf : FUNCT_2.isFunctionOf f S1.carrier S2.carrier)
    (hmon : ORDERS_3.isMonotone S1 S2 f) :
    RELAT_1.image f (WAYBEL_0.uparrow S1 D) ⊆ WAYBEL_0.uparrow S2 (RELAT_1.image f D) := by
  intro y hy
  obtain ⟨x, hx1, hxup, rfl⟩ := (fun_image_iff hf hS2ne).mp hy
  obtain ⟨_, d, hd1, hdx, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp hxup
  have hfx2 := fun_apply_mem hf hS2ne hx1
  have hfd2 := fun_apply_mem hf hS2ne hd1
  have hfdIm : FUNCT_1.apply f d ∈ RELAT_1.image f D :=
    (fun_image_iff hf hS2ne).mpr ⟨d, hd1, hdD, rfl⟩
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hfx2, FUNCT_1.apply f d, hfd2, hmon d x hd1 hx1 hdx, hfdIm⟩

/-- Mizar `WAYBEL_2` registration: 1-element reflexive `RelStr` is distributive and complemented. -/
theorem reg_1element_distributive_complemented {L : RelStr.{u}}
    (h1 : STRUCT_0.isTrivial L.toOneSorted) (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) :
    WAYBEL_1.isDistributive L ∧ WAYBEL_1.isComplemented L := by
  have hall : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x = y := fun x y hx hy => h1 x y hx hy
  have hS : LATTICE3.withSuprema L := ⟨hLne, fun a b ha hb =>
    ⟨a, ha, hr a ha, (hall b a hb ha) ▸ hr a ha,
      fun c hc _ _ => (hall a c ha hc) ▸ hr c hc⟩⟩
  have hI : LATTICE3.withInfima L := ⟨hLne, fun a b ha hb =>
    ⟨a, ha, hr a ha, (hall a b ha hb) ▸ hr a ha,
      fun c hc _ _ => (hall c a hc ha) ▸ hr a ha⟩⟩
  constructor
  · intro x y z hx hy hz
    exact hall _ _ (meet_mem hI hx (join_mem hS hy hz))
      (join_mem hS (meet_mem hI hx hy) (meet_mem hI hx hz))
  · intro x hx
    refine ⟨x, hx, ?_, ?_⟩
    · have hexT : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) L := by
        refine ⟨x, hx, fun _ _ hc => (not_mem_empty _ hc).elim,
          fun b hb _ => (hall b x hb hx) ▸ hr x hx, fun u hu _ _ => hall u x hu hx⟩
      exact hall _ _ (join_mem hS hx hx) (inf_mem hexT)
    · have hexB : YELLOW_0.exSupOf (∅ : TarskiSet.{u}) L := by
        refine ⟨x, hx, fun _ _ hc => (not_mem_empty _ hc).elim,
          fun b hb _ => (hall x b hx hb) ▸ hr b hb, fun u hu _ _ => hall u x hu hx⟩
      exact hall _ _ (meet_mem hI hx hx) (sup_mem hexB)

/-- Mizar `WAYBEL_2` registration: existence of a 1-element `LATTICE`. -/
theorem reg_strict_1element_LATTICE :
    ∃ L : RelStr.{u}, ¬ STRUCT_0.isEmpty L.toOneSorted ∧ STRUCT_0.isTrivial L.toOneSorted ∧
      WAYBEL_0.isLATTICE L := by
  let e : TarskiSet.{u} := ∅
  let c : TarskiSet.{u} := TARSKI.singleton e
  let r : TarskiSet.{u} := TARSKI.singleton (TARSKI.pair e e)
  let L : RelStr.{u} := {
    carrier := c
    InternalRel := r
    internalRel_rel := fun p hp => by
      rw [mem_singleton_iff.mp hp]
      exact ZFMISC_1.th87.mpr ⟨mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl⟩
  }
  have hne : ¬ STRUCT_0.isEmpty L.toOneSorted := singleton_nonempty e
  have h1 : STRUCT_0.isTrivial L.toOneSorted := fun x y hx hy => by
    rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
  have hle : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ORDERS_2.le L x y := fun x y hx hy => by
    rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
    exact mem_singleton_iff.mpr rfl
  refine ⟨L, hne, h1, ?_, ?_, fun x hx => hle x x hx hx, fun x y z hx _ hz _ _ => hle x z hx hz,
    fun x y hx hy _ _ => h1 x y hx hy⟩
  · exact ⟨hne, fun a b ha hb => ⟨a, ha, hle a a ha ha, hle a b ha hb,
      fun z hz _ _ => hle z a hz ha⟩⟩
  · exact ⟨hne, fun a b ha hb => ⟨a, ha, hle a a ha ha, hle b a hb ha,
      fun z hz _ _ => hle a z ha hz⟩⟩

/-- Mizar `WAYBEL_2:15` (`Th15`): for distributive complete `H` and finite `X ⊆ H`,
    `sup ({a} "/\" X) = a "/\" sup X`. -/
theorem th15 {H : RelStr.{u}} (hL : WAYBEL_0.isLATTICE H)
    (hc : LATTICE3.isCompletePoset H) (hd : WAYBEL_1.isDistributive H)
    {a X : TarskiSet.{u}} (ha : a ∈ H.carrier) (hXsub : X ⊆ H.carrier) (hXfin : FINSET_1.isFinite X) :
    YELLOW_0.sup (YELLOW_4.subsetMeet H (TARSKI.singleton a) X) H =
      LATTICE3.posetMeet H a (YELLOW_0.sup X H) := by
  have ht := hL.2.2.2.1
  have ha' := hL.2.2.2.2
  have hP : YELLOW_0.sup (YELLOW_4.subsetMeet H (TARSKI.singleton a) X) H =
      LATTICE3.posetMeet H a (YELLOW_0.sup X H) := by
    apply FINSET_1.sch_Finite (A := X) (P := fun B =>
      YELLOW_0.sup (YELLOW_4.subsetMeet H (TARSKI.singleton a) B) H =
        LATTICE3.posetMeet H a (YELLOW_0.sup B H)) hXfin
    · have hem : YELLOW_4.subsetMeet H (TARSKI.singleton a) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
        apply TARSKI.extensionality
        intro z
        constructor
        · intro hz
          obtain ⟨_, _, _, _, _, hye, _⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hz
          exact (not_mem_empty _ hye).elim
        · intro hz; exact (not_mem_empty _ hz).elim
      rw [hem]
      have hexB := (YELLOW_0.th17 hc ha' (∅ : TarskiSet.{u})).1
      have hbotm := sup_mem hexB
      have hbotle : ORDERS_2.le H (YELLOW_0.sup (∅ : TarskiSet.{u}) H)
          (LATTICE3.posetMeet H a (YELLOW_0.sup (∅ : TarskiSet.{u}) H)) :=
        (YELLOW_0.def9 hexB).2.2.1 _ (meet_mem hL.1 ha hbotm)
          (fun _ _ hc' => (not_mem_empty _ hc').elim)
      have hmle := (LATTICE3.posetMeet_spec hL.1 ha hbotm).2.2.1
      exact ha' _ _ hbotm (meet_mem hL.1 ha hbotm) hbotle hmle
    · intro x B hxX _ hih
      have hxH : x ∈ H.carrier := hXsub x hxX
      have hexB := (YELLOW_0.th17 hc ha' B).1
      have hexBx := (YELLOW_0.th17 hc ha' ((B ∪ TARSKI.singleton x))).1
      have hspB := YELLOW_0.def9 hexB
      have hspBx := YELLOW_0.def9 hexBx
      have hsupBx : YELLOW_0.sup ((B ∪ TARSKI.singleton x)) H =
          LATTICE3.posetJoin H (YELLOW_0.sup B H) x := by
        have hjm := LATTICE3.posetJoin_spec hL.2.1 hspB.1 hxH
        have h1 : ORDERS_2.le H (YELLOW_0.sup ((B ∪ TARSKI.singleton x)) H)
            (LATTICE3.posetJoin H (YELLOW_0.sup B H) x) := by
          apply hspBx.2.2.1 _ hjm.1
          intro c hcH hcBx
          rcases (XBOOLE_0.def3 _ _ _).mp hcBx with hcB | hcx
          · exact ht c (YELLOW_0.sup B H) _ hcH hspB.1 hjm.1 (hspB.2.1 c hcH hcB) hjm.2.1
          · rw [mem_singleton_iff.mp hcx]; exact hjm.2.2.1
        have h2 : ORDERS_2.le H (LATTICE3.posetJoin H (YELLOW_0.sup B H) x)
            (YELLOW_0.sup ((B ∪ TARSKI.singleton x)) H) := by
          apply hjm.2.2.2 _ hspBx.1
          · exact hspB.2.2.1 _ hspBx.1 (fun c hcH hcB =>
              hspBx.2.1 c hcH ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hcB)))
          · exact hspBx.2.1 x hxH ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
        exact ha' _ _ hspBx.1 hjm.1 h1 h2
      have hset : YELLOW_4.subsetMeet H (TARSKI.singleton a) ((B ∪ TARSKI.singleton x)) =
          (YELLOW_4.subsetMeet H (TARSKI.singleton a) B ∪ TARSKI.singleton (LATTICE3.posetMeet H a x)) := by
        apply TARSKI.extensionality
        intro z
        rw [YELLOW_4.mem_subsetMeet_iff hL.1, XBOOLE_0.def3, YELLOW_4.mem_subsetMeet_iff hL.1,
          mem_singleton_iff]
        constructor
        · rintro ⟨u, v, _, hvH, hua, hvBx, rfl⟩
          rw [mem_singleton_iff.mp hua]
          rcases (XBOOLE_0.def3 _ _ _).mp hvBx with hvB | hvx
          · exact Or.inl ⟨a, v, ha, hvH, mem_singleton_iff.mpr rfl, hvB, rfl⟩
          · rw [mem_singleton_iff.mp hvx]; exact Or.inr rfl
        · rintro (⟨u, v, huH, hvH, hua, hvB, rfl⟩ | rfl)
          · exact ⟨u, v, huH, hvH, hua, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hvB), rfl⟩
          · exact ⟨a, x, ha, hxH, mem_singleton_iff.mpr rfl,
              (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)), rfl⟩
      rw [hset, hsupBx, hd a (YELLOW_0.sup B H) x ha hspB.1 hxH, ← hih]
      have hexMB := (YELLOW_0.th17 hc ha' (YELLOW_4.subsetMeet H (TARSKI.singleton a) B)).1
      have hexMBx := (YELLOW_0.th17 hc ha' ((YELLOW_4.subsetMeet H (TARSKI.singleton a) B ∪ TARSKI.singleton (LATTICE3.posetMeet H a x)))).1
      have hspMB := YELLOW_0.def9 hexMB
      have hspMBx := YELLOW_0.def9 hexMBx
      have haxm := meet_mem hL.1 ha hxH
      have hjm2 := LATTICE3.posetJoin_spec hL.2.1 hspMB.1 haxm
      apply ha' _ _ hspMBx.1 hjm2.1
      · apply hspMBx.2.2.1 _ hjm2.1
        intro c hcH hcU
        rcases (XBOOLE_0.def3 _ _ _).mp hcU with hc1 | hc2
        · exact ht c _ _ hcH hspMB.1 hjm2.1 (hspMB.2.1 c hcH hc1) hjm2.2.1
        · rw [mem_singleton_iff.mp hc2]; exact hjm2.2.2.1
      · apply hjm2.2.2.2 _ hspMBx.1
        · exact hspMB.2.2.1 _ hspMBx.1 (fun c hcH hc1 =>
            hspMBx.2.1 c hcH ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hc1)))
        · exact hspMBx.2.1 _ haxm ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
  exact hP

/-- Mizar `WAYBEL_2:16` (unlabeled): for distributive complete `H` and finite `X ⊆ H`,
    `inf ({a} "\/" X) = a "\/" inf X`. -/
theorem th16 {H : RelStr.{u}} (hL : WAYBEL_0.isLATTICE H)
    (hc : LATTICE3.isCompletePoset H) (hd : WAYBEL_1.isDistributive H)
    {a X : TarskiSet.{u}} (ha : a ∈ H.carrier) (hXsub : X ⊆ H.carrier) (hXfin : FINSET_1.isFinite X) :
    YELLOW_0.inf (YELLOW_4.subsetJoin H (TARSKI.singleton a) X) H =
      LATTICE3.posetJoin H a (YELLOW_0.inf X H) := by
  have ht := hL.2.2.2.1
  have ha' := hL.2.2.2.2
  have hdDual : ∀ x y z, x ∈ H.carrier → y ∈ H.carrier → z ∈ H.carrier →
      LATTICE3.posetJoin H x (LATTICE3.posetMeet H y z) =
        LATTICE3.posetMeet H (LATTICE3.posetJoin H x y) (LATTICE3.posetJoin H x z) :=
    fun x y z hx hy hz => (WAYBEL_1.th5 hL).mp hd x y z hx hy hz
  apply FINSET_1.sch_Finite (A := X) (P := fun B =>
    YELLOW_0.inf (YELLOW_4.subsetJoin H (TARSKI.singleton a) B) H =
      LATTICE3.posetJoin H a (YELLOW_0.inf B H)) hXfin
  · have hem : YELLOW_4.subsetJoin H (TARSKI.singleton a) (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality
      intro z
      constructor
      · intro hz
        obtain ⟨_, _, _, _, _, hye, _⟩ := (YELLOW_4.mem_subsetJoin_iff hL.2.1).mp hz
        exact (not_mem_empty _ hye).elim
      · intro hz; exact (not_mem_empty _ hz).elim
    rw [hem]
    have hexT := (YELLOW_0.th17 hc ha' (∅ : TarskiSet.{u})).2
    have htopm := inf_mem hexT
    have hle1 : ORDERS_2.le H (LATTICE3.posetJoin H a (YELLOW_0.inf (∅ : TarskiSet.{u}) H))
        (YELLOW_0.inf (∅ : TarskiSet.{u}) H) :=
      (YELLOW_0.def10 hexT).2.2.1 _ (join_mem hL.2.1 ha htopm)
        (fun _ _ hc' => (not_mem_empty _ hc').elim)
    have hle2 := (LATTICE3.posetJoin_spec hL.2.1 ha htopm).2.2.1
    exact ha' _ _ htopm (join_mem hL.2.1 ha htopm) hle2 hle1
  · intro x B hxX _ hih
    have hxH : x ∈ H.carrier := hXsub x hxX
    have hexB := (YELLOW_0.th17 hc ha' B).2
    have hexBx := (YELLOW_0.th17 hc ha' ((B ∪ TARSKI.singleton x))).2
    have hspB := YELLOW_0.def10 hexB
    have hspBx := YELLOW_0.def10 hexBx
    have hinfBx : YELLOW_0.inf ((B ∪ TARSKI.singleton x)) H =
        LATTICE3.posetMeet H (YELLOW_0.inf B H) x := by
      have hmm := LATTICE3.posetMeet_spec hL.1 hspB.1 hxH
      have h1 : ORDERS_2.le H (LATTICE3.posetMeet H (YELLOW_0.inf B H) x)
          (YELLOW_0.inf ((B ∪ TARSKI.singleton x)) H) := by
        apply hspBx.2.2.1 _ hmm.1
        intro c hcH hcBx
        rcases (XBOOLE_0.def3 _ _ _).mp hcBx with hcB | hcx
        · exact ht _ (YELLOW_0.inf B H) c hmm.1 hspB.1 hcH hmm.2.1 (hspB.2.1 c hcH hcB)
        · rw [mem_singleton_iff.mp hcx]; exact hmm.2.2.1
      have h2 : ORDERS_2.le H (YELLOW_0.inf ((B ∪ TARSKI.singleton x)) H)
          (LATTICE3.posetMeet H (YELLOW_0.inf B H) x) := by
        apply hmm.2.2.2 _ hspBx.1
        · exact hspB.2.2.1 _ hspBx.1 (fun c hcH hcB =>
            hspBx.2.1 c hcH ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hcB)))
        · exact hspBx.2.1 x hxH ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
      exact ha' _ _ hspBx.1 hmm.1 h2 h1
    have hset : YELLOW_4.subsetJoin H (TARSKI.singleton a) ((B ∪ TARSKI.singleton x)) =
        (YELLOW_4.subsetJoin H (TARSKI.singleton a) B ∪ TARSKI.singleton (LATTICE3.posetJoin H a x)) := by
      apply TARSKI.extensionality
      intro z
      rw [YELLOW_4.mem_subsetJoin_iff hL.2.1, XBOOLE_0.def3, YELLOW_4.mem_subsetJoin_iff hL.2.1,
        mem_singleton_iff]
      constructor
      · rintro ⟨u, v, _, hvH, hua, hvBx, rfl⟩
        rw [mem_singleton_iff.mp hua]
        rcases (XBOOLE_0.def3 _ _ _).mp hvBx with hvB | hvx
        · exact Or.inl ⟨a, v, ha, hvH, mem_singleton_iff.mpr rfl, hvB, rfl⟩
        · rw [mem_singleton_iff.mp hvx]; exact Or.inr rfl
      · rintro (⟨u, v, huH, hvH, hua, hvB, rfl⟩ | rfl)
        · exact ⟨u, v, huH, hvH, hua, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hvB), rfl⟩
        · exact ⟨a, x, ha, hxH, mem_singleton_iff.mpr rfl,
            (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)), rfl⟩
    rw [hset, hinfBx, hdDual a (YELLOW_0.inf B H) x ha hspB.1 hxH, ← hih]
    have hexJB := (YELLOW_0.th17 hc ha' (YELLOW_4.subsetJoin H (TARSKI.singleton a) B)).2
    have hexJBx := (YELLOW_0.th17 hc ha' ((YELLOW_4.subsetJoin H (TARSKI.singleton a) B ∪ TARSKI.singleton (LATTICE3.posetJoin H a x)))).2
    have hspJB := YELLOW_0.def10 hexJB
    have hspJBx := YELLOW_0.def10 hexJBx
    have haxj := join_mem hL.2.1 ha hxH
    have hmm2 := LATTICE3.posetMeet_spec hL.1 hspJB.1 haxj
    apply ha' _ _ hspJBx.1 hmm2.1
    · apply hmm2.2.2.2 _ hspJBx.1
      · exact hspJB.2.2.1 _ hspJBx.1 (fun c hcH hc1 =>
          hspJBx.2.1 c hcH ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hc1)))
      · exact hspJBx.2.1 _ haxj ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
    · apply hspJBx.2.2.1 _ hmm2.1
      intro c hcH hcU
      rcases (XBOOLE_0.def3 _ _ _).mp hcU with hc1 | hc2
      · exact ht _ _ c hmm2.1 hspJB.1 hcH hmm2.2.1 (hspJB.2.1 c hcH hc1)
      · rw [mem_singleton_iff.mp hc2]; exact hmm2.2.2.1

/-- Mizar `WAYBEL_2:17` (`Th17`): `a "/\"` preserves the supremum of any finite subset `X`. -/
theorem th17 {H : RelStr.{u}} (hL : WAYBEL_0.isLATTICE H)
    (hc : LATTICE3.isCompletePoset H) (hd : WAYBEL_1.isDistributive H)
    {a X : TarskiSet.{u}} (ha : a ∈ H.carrier) (hXsub : X ⊆ H.carrier) (hXfin : FINSET_1.isFinite X) :
    WAYBEL_0.preservesSupOf H H (WAYBEL_1.meetMap H a) X := by
  intro hexX
  have him : RELAT_1.image (WAYBEL_1.meetMap H a) X =
      YELLOW_4.subsetMeet H (TARSKI.singleton a) X := by
    apply TARSKI.extensionality
    intro z
    rw [fun_image_iff (WAYBEL_1.meetMap_isFunctionOf hL.1 ha) hL.1.1,
      YELLOW_4.mem_subsetMeet_iff hL.1]
    constructor
    · rintro ⟨x, hxH, hxX, rfl⟩
      rw [WAYBEL_1.meetMap_apply hL.1 ha hxH]
      exact ⟨a, x, ha, hxH, mem_singleton_iff.mpr rfl, hxX, rfl⟩
    · rintro ⟨u, v, _, hvH, hua, hvX, rfl⟩
      rw [mem_singleton_iff.mp hua]
      exact ⟨v, hvH, hvX, (WAYBEL_1.meetMap_apply hL.1 ha hvH).symm⟩
  refine ⟨(YELLOW_0.th17 hc hL.2.2.2.2 _).1, ?_⟩
  rw [him, WAYBEL_1.meetMap_apply hL.1 ha (sup_mem hexX)]
  exact th15 hL hc hd ha hXsub hXfin


/-! ## The Properties of Nets (`ExNet`, `Def1`–`Def3`, `Th18`–`Th30`) -/

/-- Helper: construct a total function `X → Y` from a Lean map `F : TarskiSet → TarskiSet`. -/
noncomputable def mkFunc (X Y : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product X Y) (fun p => ∃ x, x ∈ X ∧ p = TARSKI.pair x (F x))

theorem mkFunc_isFunctionOf {X Y : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, x ∈ X → F x ∈ Y) :
    FUNCT_2.isFunctionOf (mkFunc X Y F) X Y := by
  have hrel : RELAT_1.isRelation (mkFunc X Y F) := fun p hp => by
    obtain ⟨x, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨x, F x, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (mkFunc X Y F) := fun a y1 y2 h1 h2 => by
    obtain ⟨x1, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
    obtain ⟨hx, rfl⟩ := XTUPLE_0.th1 hp2
    rw [hx]
  have hdom : RELAT_1.dom (mkFunc X Y F) = X := by
    apply TARSKI.extensionality
    intro x
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨_, hp⟩
      obtain ⟨x', hx', hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hx'
    · intro hx
      exact ⟨F x, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hF x hx⟩, x, hx, rfl⟩⟩
  refine ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩,
    (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hdom, fun hemp => ?_⟩⟩
  apply TARSKI.extensionality
  intro p
  exact ⟨fun hp => by
    obtain ⟨x, hx, _⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact (not_mem_empty _ (hemp ▸ hF x hx)).elim,
    fun hp => (not_mem_empty p hp).elim⟩

theorem mkFunc_apply {X Y : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hF : ∀ x, x ∈ X → F x ∈ Y) {x : TarskiSet.{u}} (hx : x ∈ X) :
    FUNCT_1.apply (mkFunc X Y F) x = F x := by
  have hf := mkFunc_isFunctionOf hF
  have hYne : Y ≠ (∅ : TarskiSet.{u}) := fun hemp => by
    have hm := hF x hx; rw [hemp] at hm; exact not_mem_empty _ hm
  have hdom : RELAT_1.dom (mkFunc X Y F) = X := fun_dom_eq hf hYne
  have hxdom : x ∈ RELAT_1.dom (mkFunc X Y F) := by rw [hdom]; exact hx
  have hp1 : TARSKI.pair x (FUNCT_1.apply (mkFunc X Y F) x) ∈ mkFunc X Y F :=
    (FUNCT_1.def2 (f := mkFunc X Y F) (x := x)).1 hxdom
  have hp2 : TARSKI.pair x (F x) ∈ mkFunc X Y F :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hF x hx⟩, x, hx, rfl⟩
  exact hf.1.1.2 x _ _ hp1 hp2

noncomputable def elemOrDefault {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (v : TarskiSet.{u}) : TarskiSet.{u} :=
  open Classical in
  if v ∈ L.carrier then v else Classical.choose (nonempty_exists hLne)

theorem elemOrDefault_mem {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (v : TarskiSet.{u}) :
    elemOrDefault hLne v ∈ L.carrier := by
  classical
  unfold elemOrDefault
  split
  · assumption
  · exact Classical.choose_spec (nonempty_exists hLne)

theorem elemOrDefault_of_mem {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) {v : TarskiSet.{u}} (hv : v ∈ L.carrier) :
    elemOrDefault hLne v = v := by
  classical
  unfold elemOrDefault
  rw [ite_eq_left hv]

/-- Mizar `WAYBEL_2:sch 1` (`ExNet`): pointwise image of a prenet under `F`. -/
theorem sch_ExNet {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (N : WAYBEL_0.NetStr L.toOneSorted) (hN : WAYBEL_0.isPrenet N)
    (F : TarskiSet.{u} → TarskiSet.{u}) (hF : ∀ x, x ∈ L.carrier → F x ∈ L.carrier) :
    ∃ M : WAYBEL_0.NetStr L.toOneSorted,
      WAYBEL_0.isPrenet M ∧ M.toRelStr = N.toRelStr ∧
        ∀ i, i ∈ M.carrier → FUNCT_1.apply M.mapping i = F (FUNCT_1.apply N.mapping i) := by
  let G := fun i => F (FUNCT_1.apply N.mapping i)
  have hG : ∀ i, i ∈ N.carrier → G i ∈ L.carrier :=
    fun i hi => hF _ (fun_apply_mem N.mapping_fn hLne hi)
  let M : WAYBEL_0.NetStr L.toOneSorted := {
    toRelStr := N.toRelStr
    mapping := mkFunc N.carrier L.carrier G
    mapping_fn := mkFunc_isFunctionOf hG
  }
  exact ⟨M, hN, rfl, fun i hi => mkFunc_apply hG hi⟩

/-- Mizar `WAYBEL_2:18` (`Th18`): if `N` is an eventually-directed prenet of `L`,
    then `rng netmap(N, L)` is directed. -/
theorem th18 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {N : WAYBEL_0.NetStr L.toOneSorted} (hN : WAYBEL_0.isPrenet N)
    (hed : WAYBEL_0.isEventuallyDirected N) :
    WAYBEL_0.isDirected L (RELAT_1.rng (WAYBEL_0.netmap N)) := by
  intro x y _ _ hx hy
  obtain ⟨i, hpi⟩ := (RELAT_1.rng_iff _ x).mp hx
  obtain ⟨j, hpj⟩ := (RELAT_1.rng_iff _ y).mp hy
  have hiN : i ∈ N.carrier := (fun_dom_eq N.mapping_fn hLne) ▸ ((RELAT_1.dom_iff _ i).mpr ⟨x, hpi⟩)
  have hjN : j ∈ N.carrier := (fun_dom_eq N.mapping_fn hLne) ▸ ((RELAT_1.dom_iff _ j).mpr ⟨y, hpj⟩)
  have hxe : FUNCT_1.apply N.mapping i = x :=
    N.mapping_fn.1.1.2 i _ x ((FUNCT_1.def2 (f := N.mapping) (x := i)).1
      ((fun_dom_eq N.mapping_fn hLne) ▸ hiN)) hpi
  have hye : FUNCT_1.apply N.mapping j = y :=
    N.mapping_fn.1.1.2 j _ y ((FUNCT_1.def2 (f := N.mapping) (x := j)).1
      ((fun_dom_eq N.mapping_fn hLne) ▸ hjN)) hpj
  obtain ⟨k1, hk1N, hk1⟩ := hed i hiN
  obtain ⟨k2, hk2N, hk2⟩ := hed j hjN
  obtain ⟨k, hkN, _, hk1k, hk2k⟩ := hN.1 k1 k2 hk1N hk2N hk1N hk2N
  have hxk : ORDERS_2.le L x (FUNCT_1.apply N.mapping k) := by
    obtain ⟨_, _, _, heq, hle⟩ := (AXIOMS.sep_iff _ _ _).mp (hk1 k hkN hk1k)
    rw [← hxe]; change ORDERS_2.le L (WAYBEL_0.netApply N i) (WAYBEL_0.netApply N k)
    rw [heq]; exact hle
  have hyk : ORDERS_2.le L y (FUNCT_1.apply N.mapping k) := by
    obtain ⟨_, _, _, heq, hle⟩ := (AXIOMS.sep_iff _ _ _).mp (hk2 k hkN hk2k)
    rw [← hye]; change ORDERS_2.le L (WAYBEL_0.netApply N j) (WAYBEL_0.netApply N k)
    rw [heq]; exact hle
  have hkmL : FUNCT_1.apply N.mapping k ∈ L.carrier := fun_apply_mem N.mapping_fn hLne hkN
  have hkrng : FUNCT_1.apply N.mapping k ∈ RELAT_1.rng (WAYBEL_0.netmap N) :=
    (RELAT_1.rng_iff _ _).mpr ⟨k, (FUNCT_1.def2 (f := N.mapping) (x := k)).1
      ((fun_dom_eq N.mapping_fn hLne) ▸ hkN)⟩
  exact ⟨FUNCT_1.apply N.mapping k, hkmL, hkrng, hxk, hyk⟩

/-- Mizar `WAYBEL_2:19` (`Th19`): a directed non-empty subset `D ⊆ L` with induced order
    and any map `n : D → L` forms a prenet of `L`. -/
theorem th19 {L : RelStr.{u}} {D n : TarskiSet.{u}}
    (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected L D) (hn : FUNCT_2.isFunctionOf n D L.carrier) :
    WAYBEL_0.isPrenet ({
      toRelStr := YELLOW_0.subrelstr L D
      mapping := n
      mapping_fn := hn
    } : WAYBEL_0.NetStr L.toOneSorted) := by
  refine ⟨fun x y hx hy _ _ => ?_, hDne⟩
  obtain ⟨z, _, hzD, hxz, hyz⟩ := hDdir x y (hDsub x hx) (hDsub y hy) hx hy
  exact ⟨z, hzD, hzD,
    (XBOOLE_0.def4 _ _ _).mpr ⟨hxz, ZFMISC_1.th87.mpr ⟨hx, hzD⟩⟩,
    (XBOOLE_0.def4 _ _ _).mpr ⟨hyz, ZFMISC_1.th87.mpr ⟨hy, hzD⟩⟩⟩

/-- Mizar `WAYBEL_2:20` (`Th20`): the canonical net on a directed non-empty subset `D ⊆ L`
    with `n = id D` is eventually-directed. -/
theorem th20 {L : RelStr.{u}} {D : TarskiSet.{u}}
    (hn : FUNCT_2.isFunctionOf (RELAT_1.id D) D L.carrier) :
    WAYBEL_0.isEventuallyDirected ({
      toRelStr := YELLOW_0.subrelstr L D
      mapping := RELAT_1.id D
      mapping_fn := hn
    } : WAYBEL_0.NetStr L.toOneSorted) := by
  intro i hi
  refine ⟨i, hi, fun j hj hij => ?_⟩
  have hijL : ORDERS_2.le L i j := ((XBOOLE_0.def4 _ _ _).mp hij).1
  have hpi : FUNCT_1.apply (RELAT_1.id D) i = i := FUNCT_1.th18 hi
  have hpj : FUNCT_1.apply (RELAT_1.id D) j = j := FUNCT_1.th18 hj
  have hle' : ORDERS_2.le L (FUNCT_1.apply (RELAT_1.id D) i) (FUNCT_1.apply (RELAT_1.id D) j) := by
    rw [hpi, hpj]; exact hijL
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨by
    show FUNCT_1.apply (RELAT_1.id D) j ∈ L.carrier
    rw [hpj]; exact ((ZFMISC_1.th87.mp (L.internalRel_rel _ hijL)).2), j, hj, rfl, hle'⟩

/-- Mizar `WAYBEL_2:def 1` (`Def1`): `sup N := Sup (the mapping of N)`. -/
noncomputable def supNet {L : RelStr.{u}} (N : WAYBEL_0.NetStr L.toOneSorted) : TarskiSet.{u} :=
  YELLOW_2.relSup N.mapping L

/-- Mizar `WAYBEL_2:def 2` (`Def2`): `FinSups f`, the prenet of finite suprema of `f : J → L`. -/
noncomputable def FinSups {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (J f : TarskiSet.{u}) : WAYBEL_0.NetStr L.toOneSorted :=
  let FJ := FINSUB_1.Fin J
  let g := mkFunc FJ L.carrier (fun x => elemOrDefault hLne (YELLOW_0.sup (RELAT_1.image f x) L))
  {
    carrier := FJ
    InternalRel := WELLORD2.RelIncl FJ
    internalRel_rel := fun p hp => by
      obtain ⟨a, b, rfl⟩ := WELLORD2.RelIncl_isRelation FJ p hp
      have hc := (WELLORD2.RelIncl_char FJ a b).mp hp
      exact ZFMISC_1.th87.mpr ⟨hc.1, hc.2.1⟩
    mapping := g
    mapping_fn := mkFunc_isFunctionOf (fun _ _ => elemOrDefault_mem hLne _)
  }

theorem FinSups_isPrenet {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (J f : TarskiSet.{u}) : WAYBEL_0.isPrenet (FinSups hLne J f) := by
  refine ⟨fun x y hx hy _ _ => ?_, ?_⟩
  · have hx' := (FINSUB_1.def5 J x).mp hx
    have hy' := (FINSUB_1.def5 J y).mp hy
    have hxy : x ∪ y ∈ FINSUB_1.Fin J :=
      (FINSUB_1.def5 J (x ∪ y)).mpr
        ⟨fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (hx'.1 z) (hy'.1 z),
         FINSET_1.union_isFinite hx'.2 hy'.2⟩
    have hsub1 : x ⊆ x ∪ y := fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hz)
    have hsub2 : y ⊆ x ∪ y := fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hz)
    exact ⟨x ∪ y, hxy, hxy,
      (WELLORD2.RelIncl_char (FINSUB_1.Fin J) x (x ∪ y)).mpr ⟨hx, hxy, hsub1⟩,
      (WELLORD2.RelIncl_char (FINSUB_1.Fin J) y (x ∪ y)).mpr ⟨hy, hxy, hsub2⟩⟩
  · intro hemp
    have hm : (∅ : TarskiSet.{u}) ∈ (FinSups hLne J f).carrier :=
      (FINSUB_1.def5 J (∅ : TarskiSet.{u})).mpr
        ⟨fun z hz => (not_mem_empty z hz).elim, FINSET_1.empty_isFinite⟩
    rw [hemp] at hm
    exact not_mem_empty _ hm

theorem FinSups_apply {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {J f x : TarskiSet.{u}} (hx : x ∈ FINSUB_1.Fin J)
    (hex : YELLOW_0.exSupOf (RELAT_1.image f x) L) :
    FUNCT_1.apply (FinSups hLne J f).mapping x = YELLOW_0.sup (RELAT_1.image f x) L := by
  show FUNCT_1.apply (mkFunc (FINSUB_1.Fin J) L.carrier _) x = _
  rw [mkFunc_apply (fun _ _ => elemOrDefault_mem hLne _) hx]
  exact elemOrDefault_of_mem hLne (sup_mem hex)

/-- Mizar `WAYBEL_2:21` (unlabeled): `x ∈ (FinSups f).carrier ↔ x ∈ Fin J`. -/
theorem th21 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (J f x : TarskiSet.{u}) :
    x ∈ (FinSups hLne J f).carrier ↔ x ∈ FINSUB_1.Fin J :=
  Iff.rfl

/-- Mizar `WAYBEL_2` registration: `FinSups f` is monotone when `L` is complete antisymmetric. -/
theorem reg_FinSups_monotone {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    (J f : TarskiSet.{u}) :
    WAYBEL_0.isMonotoneNet (FinSups hLne J f) := by
  intro x y hx hy hxy
  have hsub : x ⊆ y := ((WELLORD2.RelIncl_char (FINSUB_1.Fin J) x y).mp hxy).2.2
  have hexX := (YELLOW_0.th17 hc ha (RELAT_1.image f x)).1
  have hexY := (YELLOW_0.th17 hc ha (RELAT_1.image f y)).1
  rw [WAYBEL_0.netmap, FinSups_apply hLne hx hexX, FinSups_apply hLne hy hexY]
  have hspX := YELLOW_0.def9 hexX
  have hspY := YELLOW_0.def9 hexY
  apply hspX.2.2.1 _ hspY.1
  intro c hcL hcX
  obtain ⟨a, hp, hax⟩ := (RELAT_1.def13 _ _ _).mp hcX
  exact hspY.2.1 c hcL ((RELAT_1.def13 _ _ _).mpr ⟨a, hp, hsub a hax⟩)

/-- Mizar `WAYBEL_2:def 3` (`Def3`): `x "/\" N`, pointwise meet of `x` with a net `N`. -/
noncomputable def infNet {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (x : TarskiSet.{u}) (N : WAYBEL_0.NetStr L.toOneSorted) :
    WAYBEL_0.NetStr L.toOneSorted :=
  {
    toRelStr := N.toRelStr
    mapping := mkFunc N.carrier L.carrier
      (fun i => elemOrDefault hLne (LATTICE3.posetMeet L x (FUNCT_1.apply N.mapping i)))
    mapping_fn := mkFunc_isFunctionOf (fun _ _ => elemOrDefault_mem hLne _)
  }

theorem infNet_apply {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (N : WAYBEL_0.NetStr L.toOneSorted) {i : TarskiSet.{u}} (hi : i ∈ N.carrier) :
    FUNCT_1.apply (infNet hI.1 x N).mapping i =
      LATTICE3.posetMeet L x (FUNCT_1.apply N.mapping i) := by
  show FUNCT_1.apply (mkFunc N.carrier L.carrier _) i = _
  rw [mkFunc_apply (fun _ _ => elemOrDefault_mem hI.1 _) hi]
  exact elemOrDefault_of_mem hI.1 (meet_mem hI hx (fun_apply_mem N.mapping_fn hI.1 hi))

/-- Mizar `WAYBEL_2:22` (`Th22`): `y ∈ N.carrier ↔ y ∈ (x "/\" N).carrier`. -/
theorem th22 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (x y : TarskiSet.{u}) (N : WAYBEL_0.NetStr L.toOneSorted) :
    y ∈ N.carrier ↔ y ∈ (infNet hLne x N).carrier :=
  Iff.rfl

/-- Mizar `WAYBEL_2` registration: `x "/\" N` is non-empty when `N` is non-empty. -/
theorem reg_infNet_nonempty {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (x : TarskiSet.{u}) {N : WAYBEL_0.NetStr L.toOneSorted}
    (hNne : ¬ STRUCT_0.isEmpty N.toOneSorted) :
    ¬ STRUCT_0.isEmpty (infNet hLne x N).toOneSorted :=
  hNne

/-- Mizar `WAYBEL_2` registration: `x "/\" N` is directed when `N` is a prenet. -/
theorem reg_infNet_directed {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (x : TarskiSet.{u}) {N : WAYBEL_0.NetStr L.toOneSorted} (hN : WAYBEL_0.isPrenet N) :
    WAYBEL_0.isDirectedRelStr (infNet hLne x N).toRelStr :=
  hN.1

/-- Mizar `WAYBEL_2:23` (`Th23`): `rng (the mapping of x "/\" F) = {x} "/\" rng (the mapping of F)`. -/
theorem th23 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) (F : WAYBEL_0.NetStr L.toOneSorted) :
    RELAT_1.rng (infNet hI.1 x F).mapping =
      YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng F.mapping) := by
  apply TARSKI.extensionality
  intro z
  rw [RELAT_1.rng_iff, YELLOW_4.mem_subsetMeet_iff hI]
  constructor
  · rintro ⟨i, hp⟩
    have hiF : i ∈ F.carrier :=
      (fun_dom_eq (infNet hI.1 x F).mapping_fn hI.1) ▸ ((RELAT_1.dom_iff _ i).mpr ⟨z, hp⟩)
    have hzeq : z = FUNCT_1.apply (infNet hI.1 x F).mapping i :=
      (infNet hI.1 x F).mapping_fn.1.1.2 i z _ hp
        ((FUNCT_1.def2 (f := (infNet hI.1 x F).mapping) (x := i)).1
          ((fun_dom_eq (infNet hI.1 x F).mapping_fn hI.1) ▸ hiF))
    rw [infNet_apply hI hx F hiF] at hzeq
    have hFiL := fun_apply_mem F.mapping_fn hI.1 hiF
    have hFirng : FUNCT_1.apply F.mapping i ∈ RELAT_1.rng F.mapping :=
      (RELAT_1.rng_iff _ _).mpr ⟨i, (FUNCT_1.def2 (f := F.mapping) (x := i)).1
        ((fun_dom_eq F.mapping_fn hI.1) ▸ hiF)⟩
    exact ⟨x, FUNCT_1.apply F.mapping i, hx, hFiL, mem_singleton_iff.mpr rfl, hFirng, hzeq⟩
  · rintro ⟨u, y, _, _, hux, hyrng, rfl⟩
    rw [mem_singleton_iff.mp hux]
    obtain ⟨i, hpi⟩ := (RELAT_1.rng_iff _ y).mp hyrng
    have hiF : i ∈ F.carrier := (fun_dom_eq F.mapping_fn hI.1) ▸ ((RELAT_1.dom_iff _ i).mpr ⟨y, hpi⟩)
    have hyeq : FUNCT_1.apply F.mapping i = y :=
      F.mapping_fn.1.1.2 i _ y
        ((FUNCT_1.def2 (f := F.mapping) (x := i)).1 ((fun_dom_eq F.mapping_fn hI.1) ▸ hiF)) hpi
    refine ⟨i, ?_⟩
    rw [← hyeq, ← infNet_apply hI hx F hiF]
    exact (FUNCT_1.def2 (f := (infNet hI.1 x F).mapping) (x := i)).1
      ((fun_dom_eq (infNet hI.1 x F).mapping_fn hI.1) ▸ hiF)

/-- Mizar `WAYBEL_2:24` (`Th24`): `rng netmap(FinSups f, L) ⊆ finsups (rng f)`. -/
theorem th24 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {J f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f J L.carrier)
    (hex : ∀ x, x ∈ FINSUB_1.Fin J → YELLOW_0.exSupOf (RELAT_1.image f x) L) :
    RELAT_1.rng (WAYBEL_0.netmap (FinSups hLne J f)) ⊆ WAYBEL_0.finsups L (RELAT_1.rng f) := by
  intro z hz
  obtain ⟨x, hp⟩ := (RELAT_1.rng_iff _ z).mp hz
  have hxFJ : x ∈ FINSUB_1.Fin J := by
    have hdom := fun_dom_eq (FinSups hLne J f).mapping_fn hLne
    have hm : x ∈ RELAT_1.dom (FinSups hLne J f).mapping := (RELAT_1.dom_iff _ x).mpr ⟨z, hp⟩
    rw [hdom] at hm; exact hm
  have hzeq : z = FUNCT_1.apply (FinSups hLne J f).mapping x :=
    (FinSups hLne J f).mapping_fn.1.1.2 x z _ hp
      ((FUNCT_1.def2 (f := (FinSups hLne J f).mapping) (x := x)).1
        ((fun_dom_eq (FinSups hLne J f).mapping_fn hLne) ▸ hxFJ))
  rw [FinSups_apply hLne hxFJ (hex x hxFJ)] at hzeq
  have hxfin : FINSET_1.isFinite x := (FINSUB_1.def5 J x).mp hxFJ |>.2
  have himfin : FINSET_1.isFinite (RELAT_1.image f x) :=
    FINSET_1.image_isFinite hf.1.1 hxfin
  have himsub : RELAT_1.image f x ⊆ RELAT_1.rng f := fun y hy => by
    obtain ⟨a, hpa, _⟩ := (RELAT_1.def13 _ _ _).mp hy
    exact (RELAT_1.rng_iff f y).mpr ⟨a, hpa⟩
  exact WAYBEL_0.mem_finsups_iff.mpr ⟨RELAT_1.image f x, himfin, himsub, hex x hxFJ, hzeq⟩

/-- Mizar `WAYBEL_2:25` (`Th25`): `rng f ⊆ rng netmap(FinSups f, L)`. -/
theorem th25 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {J f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f J L.carrier) :
    RELAT_1.rng f ⊆ RELAT_1.rng (WAYBEL_0.netmap (FinSups hLne J f)) := by
  intro y hy
  obtain ⟨j, hpj⟩ := (RELAT_1.rng_iff f y).mp hy
  have hjJ : j ∈ J := (fun_dom_eq hf hLne) ▸ ((RELAT_1.dom_iff f j).mpr ⟨y, hpj⟩)
  have hyL : y ∈ L.carrier := (ZFMISC_1.th87.mp (hf.1.2 _ hpj)).2
  have hyeq : FUNCT_1.apply f j = y :=
    hf.1.1.2 j _ y ((FUNCT_1.def2 (f := f) (x := j)).1 ((fun_dom_eq hf hLne) ▸ hjJ)) hpj
  have hsFJ : TARSKI.singleton j ∈ FINSUB_1.Fin J :=
    (FINSUB_1.def5 J _).mpr ⟨singleton_sub hjJ, FINSET_1.singleton_isFinite j⟩
  have him : RELAT_1.image f (TARSKI.singleton j) = TARSKI.singleton y := by
    apply TARSKI.extensionality
    intro z
    rw [fun_image_iff hf hLne, mem_singleton_iff]
    constructor
    · rintro ⟨a, _, haj, rfl⟩
      rw [mem_singleton_iff.mp haj, hyeq]
    · rintro rfl
      exact ⟨j, hjJ, mem_singleton_iff.mpr rfl, hyeq.symm⟩
  have hsup : y = YELLOW_0.sup (TARSKI.singleton y) L ∧ YELLOW_0.exSupOf (TARSKI.singleton y) L :=
    (YELLOW_0.th30 ha hyL (TARSKI.singleton y)).mpr
      ⟨fun c _ hc => (mem_singleton_iff.mp hc) ▸ hr y hyL,
       fun b _ hbu => hbu y hyL (mem_singleton_iff.mpr rfl)⟩
  have hex : YELLOW_0.exSupOf (RELAT_1.image f (TARSKI.singleton j)) L := him ▸ hsup.2
  have happ : FUNCT_1.apply (FinSups hLne J f).mapping (TARSKI.singleton j) = y := by
    rw [FinSups_apply hLne hsFJ hex, him, ← hsup.1]
  rw [← happ]
  exact (RELAT_1.rng_iff _ _).mpr ⟨TARSKI.singleton j,
    (FUNCT_1.def2 (f := (FinSups hLne J f).mapping) (x := TARSKI.singleton j)).1
      ((fun_dom_eq (FinSups hLne J f).mapping_fn hLne) ▸ hsFJ)⟩

/-- Mizar `WAYBEL_2:26` (`Th26`): `Sup f = sup (FinSups f)`. -/
theorem th26 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {J f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f J L.carrier)
    (hexF : YELLOW_0.exSupOf (RELAT_1.rng f) L)
    (hexN : YELLOW_0.exSupOf (RELAT_1.rng (WAYBEL_0.netmap (FinSups hLne J f))) L)
    (hexX : ∀ x, x ∈ FINSUB_1.Fin J → YELLOW_0.exSupOf (RELAT_1.image f x) L) :
    YELLOW_2.relSup f L = supNet (FinSups hLne J f) := by
  unfold supNet YELLOW_2.relSup
  have hspF := YELLOW_0.def9 hexF
  have hspN := YELLOW_0.def9 hexN
  have hsub1 : RELAT_1.rng f ⊆ RELAT_1.rng (WAYBEL_0.netmap (FinSups hLne J f)) :=
    th25 hLne hr ha hf
  have hle1 : ORDERS_2.le L (YELLOW_0.sup (RELAT_1.rng f) L)
      (YELLOW_0.sup (RELAT_1.rng (FinSups hLne J f).mapping) L) :=
    hspF.2.2.1 _ hspN.1 (fun c hcL hcF => hspN.2.1 c hcL (hsub1 c hcF))
  have hle2 : ORDERS_2.le L (YELLOW_0.sup (RELAT_1.rng (FinSups hLne J f).mapping) L)
      (YELLOW_0.sup (RELAT_1.rng f) L) := by
    apply hspN.2.2.1 _ hspF.1
    intro c _ hcN
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff _ c).mp hcN
    have hxFJ : x ∈ FINSUB_1.Fin J := by
      have hdom := fun_dom_eq (FinSups hLne J f).mapping_fn hLne
      have hm : x ∈ RELAT_1.dom (FinSups hLne J f).mapping := (RELAT_1.dom_iff _ x).mpr ⟨c, hp⟩
      rw [hdom] at hm; exact hm
    have hceq : c = FUNCT_1.apply (FinSups hLne J f).mapping x :=
      (FinSups hLne J f).mapping_fn.1.1.2 x c _ hp
        ((FUNCT_1.def2 (f := (FinSups hLne J f).mapping) (x := x)).1
          ((fun_dom_eq (FinSups hLne J f).mapping_fn hLne) ▸ hxFJ))
    rw [hceq, FinSups_apply hLne hxFJ (hexX x hxFJ)]
    have hspX := YELLOW_0.def9 (hexX x hxFJ)
    apply hspX.2.2.1 _ hspF.1
    intro d hdL hdIm
    obtain ⟨a, hpa, _⟩ := (RELAT_1.def13 _ _ _).mp hdIm
    exact hspF.2.1 d hdL ((RELAT_1.rng_iff f d).mpr ⟨a, hpa⟩)
  exact ha _ _ hspF.1 hspN.1 hle1 hle2

/-- Mizar `WAYBEL_2:27` (`Th27`): if `N` is eventually-directed, so is `x "/\" N`. -/
theorem th27 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (ht : ORDERS_2.isTransitive L) (hr : ORDERS_2.isReflexive L)
    {N : WAYBEL_0.NetStr L.toOneSorted} {x : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hed : WAYBEL_0.isEventuallyDirected N) :
    WAYBEL_0.isEventuallyDirected (infNet hI.1 x N) := by
  intro i hi
  obtain ⟨k, hkN, hk⟩ := hed i hi
  refine ⟨k, hkN, fun j hj hkj => ?_⟩
  have hleij : ORDERS_2.le L (FUNCT_1.apply N.mapping i) (FUNCT_1.apply N.mapping j) := by
    obtain ⟨_, _, _, heq, hle⟩ := (AXIOMS.sep_iff _ _ _).mp (hk j hj hkj)
    change ORDERS_2.le L (WAYBEL_0.netApply N i) (WAYBEL_0.netApply N j)
    rw [heq]; exact hle
  have hle' : ORDERS_2.le L (FUNCT_1.apply (infNet hI.1 x N).mapping i)
      (FUNCT_1.apply (infNet hI.1 x N).mapping j) := by
    rw [infNet_apply hI hx N hi, infNet_apply hI hx N hj]
    exact YELLOW_4.posetMeet_mono ht hI hx (fun_apply_mem N.mapping_fn hI.1 hi)
      hx (fun_apply_mem N.mapping_fn hI.1 hj) (hr x hx) hleij
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨fun_apply_mem (infNet hI.1 x N).mapping_fn hI.1 hj, j, hj, rfl, hle'⟩

/-- Mizar `WAYBEL_2:28` (`Th28`): in an up-complete semilattice, if
    `∀ x E, x ≤ sup E → x ≤ sup ({x} "/\" E)`, then `x "/\" sup D = sup ({x} "/\" D)`. -/
theorem th28 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    (hcond : ∀ x E, x ∈ L.carrier → E ⊆ L.carrier → E ≠ (∅ : TarskiSet.{u}) →
      WAYBEL_0.isDirected L E → ORDERS_2.le L x (YELLOW_0.sup E L) →
      ORDERS_2.le L x (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) E) L))
    {D x : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected L D) (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L x (YELLOW_0.sup D L) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L := by
  have hexD := upComplete_exSup hS.2.1 hS.2.2.2 hup hDsub hDne hDdir
  have hexM := th1 hS hup hDsub hDne hDdir hx
  have hspD := YELLOW_0.def9 hexD
  have hspM := YELLOW_0.def9 hexM
  have hmm := LATTICE3.posetMeet_spec hS.1 hx hspD.1
  have hle1 : ORDERS_2.le L (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L)
      (LATTICE3.posetMeet L x (YELLOW_0.sup D L)) := by
    apply hspM.2.2.1 _ hmm.1
    intro c _ hcM
    obtain ⟨u, d, _, hdL, hux, hdD, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hcM
    rw [mem_singleton_iff.mp hux]
    exact YELLOW_4.posetMeet_mono hS.2.2.1 hS.1 hx hdL hx hspD.1 (hS.2.1 x hx) (hspD.2.1 d hdL hdD)
  have hle2 : ORDERS_2.le L (LATTICE3.posetMeet L x (YELLOW_0.sup D L))
      (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L) := by
    have h1 := hcond (LATTICE3.posetMeet L x (YELLOW_0.sup D L)) D hmm.1 hDsub hDne hDdir hmm.2.2.1
    have hexM2 := th1 hS hup hDsub hDne hDdir hmm.1
    have hspM2 := YELLOW_0.def9 hexM2
    have h2 : ORDERS_2.le L
        (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton (LATTICE3.posetMeet L x (YELLOW_0.sup D L))) D) L)
        (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L) := by
      apply hspM2.2.2.1 _ hspM.1
      intro c hcL hcM2
      obtain ⟨u, d, _, hdL, hu, hdD, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hcM2
      have hueq : u = LATTICE3.posetMeet L x (YELLOW_0.sup D L) := mem_singleton_iff.mp hu
      rw [hueq] at hcL ⊢
      have hmxd : LATTICE3.posetMeet L x d ∈ YELLOW_4.subsetMeet L (TARSKI.singleton x) D :=
        (YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨x, d, hx, hdL, mem_singleton_iff.mpr rfl, hdD, rfl⟩
      have hle_m := YELLOW_4.posetMeet_mono hS.2.2.1 hS.1 hmm.1 hdL hx hdL hmm.2.1 (hS.2.1 d hdL)
      exact hS.2.2.1 _ _ _ hcL (meet_mem hS.1 hx hdL) hspM.1 hle_m
        (hspM.2.1 _ (meet_mem hS.1 hx hdL) hmxd)
    exact hS.2.2.1 _ _ _ hmm.1 hspM2.1 hspM.1 h1 h2
  exact hS.2.2.2 _ _ hmm.1 hspM.1 hle2 hle1

/-- Mizar `WAYBEL_2:29` (unlabeled): if `x "/\" sup D = sup ({x} "/\" D)` for directed `D`,
    then `x "/\" sup X = sup ({x} "/\" finsups X)` whenever `ex_sup_of X, L`. -/
theorem th29 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hdir : ∀ D x, D ⊆ L.carrier → WAYBEL_0.isDirected L D → x ∈ L.carrier →
      LATTICE3.posetMeet L x (YELLOW_0.sup D L) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L)
    {X x : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) (hexX : YELLOW_0.exSupOf X L)
    (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L x (YELLOW_0.sup X L) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (WAYBEL_0.finsups L X)) L := by
  have hfsub : WAYBEL_0.finsups L X ⊆ L.carrier := WAYBEL_0.finsups_sub L X
  have hfdir : WAYBEL_0.isDirected L (WAYBEL_0.finsups L X) := by
    intro a b haL hbL haF hbF
    obtain ⟨Y1, hY1f, hY1X, hex1, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp haF
    obtain ⟨Y2, hY2f, hY2X, hex2, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hbF
    have hsp1 := YELLOW_0.def9 hex1
    have hsp2 := YELLOW_0.def9 hex2
    have hjm := LATTICE3.posetJoin_spec hL.2.1 hsp1.1 hsp2.1
    have hY12f : FINSET_1.isFinite (Y1 ∪ Y2) := FINSET_1.union_isFinite hY1f hY2f
    have hY12X : Y1 ∪ Y2 ⊆ X := fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (hY1X z) (hY2X z)
    have hsup12 : LATTICE3.posetJoin L (YELLOW_0.sup Y1 L) (YELLOW_0.sup Y2 L) =
        YELLOW_0.sup (Y1 ∪ Y2) L ∧ YELLOW_0.exSupOf (Y1 ∪ Y2) L := by
      refine (YELLOW_0.th30 hL.2.2.2.2 hjm.1 (Y1 ∪ Y2)).mpr ⟨?_, ?_⟩
      · intro c hcL hcU
        rcases (XBOOLE_0.def3 _ _ _).mp hcU with hc1 | hc2
        · exact hL.2.2.2.1 c _ _ hcL hsp1.1 hjm.1 (hsp1.2.1 c hcL hc1) hjm.2.1
        · exact hL.2.2.2.1 c _ _ hcL hsp2.1 hjm.1 (hsp2.2.1 c hcL hc2) hjm.2.2.1
      · intro c hcL hcu
        exact hjm.2.2.2 c hcL
          (hsp1.2.2.1 c hcL fun d hdL hd1 => hcu d hdL ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hd1)))
          (hsp2.2.2.1 c hcL fun d hdL hd2 => hcu d hdL ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hd2)))
    have hmem : LATTICE3.posetJoin L (YELLOW_0.sup Y1 L) (YELLOW_0.sup Y2 L) ∈ WAYBEL_0.finsups L X :=
      WAYBEL_0.mem_finsups_iff.mpr ⟨Y1 ∪ Y2, hY12f, hY12X, hsup12.2, hsup12.1⟩
    exact ⟨_, hjm.1, hmem, hjm.2.1, hjm.2.2.1⟩
  have hsupeq : YELLOW_0.sup X L = YELLOW_0.sup (WAYBEL_0.finsups L X) L := by
    have hspX := YELLOW_0.def9 hexX
    have h30 : YELLOW_0.sup X L = YELLOW_0.sup (WAYBEL_0.finsups L X) L ∧
        YELLOW_0.exSupOf (WAYBEL_0.finsups L X) L := by
      refine (YELLOW_0.th30 hL.2.2.2.2 hspX.1 (WAYBEL_0.finsups L X)).mpr ⟨?_, ?_⟩
      · intro c _ hcF
        obtain ⟨Y, _, hYX, hexY, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hcF
        exact (YELLOW_0.def9 hexY).2.2.1 _ hspX.1 (fun d hdL hdY => hspX.2.1 d hdL (hYX d hdY))
      · intro b hbL hbu
        apply hspX.2.2.1 b hbL
        intro c hcL hcX
        have hsc : c = YELLOW_0.sup (TARSKI.singleton c) L ∧ YELLOW_0.exSupOf (TARSKI.singleton c) L :=
          (YELLOW_0.th30 hL.2.2.2.2 hcL _).mpr
            ⟨fun d _ hd => (mem_singleton_iff.mp hd) ▸ hL.2.2.1 c hcL,
             fun e _ heu => heu c hcL (mem_singleton_iff.mpr rfl)⟩
        have hcF : c ∈ WAYBEL_0.finsups L X :=
          WAYBEL_0.mem_finsups_iff.mpr ⟨TARSKI.singleton c, FINSET_1.singleton_isFinite c,
            singleton_sub hcX, hsc.2, hsc.1⟩
        exact hbu c hcL hcF
    exact h30.1
  have _ := hXsub
  rw [hsupeq]
  exact hdir (WAYBEL_0.finsups L X) x hfsub hfdir hx

/-- Mizar `WAYBEL_2:30` (unlabeled): converse of `Th29` in an up-complete `LATTICE`. -/
theorem th30 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hup : WAYBEL_0.isUpComplete L)
    (hfin : ∀ X x, X ⊆ L.carrier → x ∈ L.carrier →
      LATTICE3.posetMeet L x (YELLOW_0.sup X L) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (WAYBEL_0.finsups L X)) L)
    {X x : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hXdir : WAYBEL_0.isDirected L X) (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L x (YELLOW_0.sup X L) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) X) L := by
  have hexX := upComplete_exSup hL.2.2.1 hL.2.2.2.2 hup hXsub hXne hXdir
  have hexM := th1 ⟨hL.1, hL.2.2⟩ hup hXsub hXne hXdir hx
  have hspX := YELLOW_0.def9 hexX
  have hspM := YELLOW_0.def9 hexM
  have hmm := LATTICE3.posetMeet_spec hL.1 hx hspX.1
  rw [hfin X x hXsub hx]
  -- Show sup ({x} / finsups X) = sup ({x} / X)
  have hle_back : ∀ y, y ∈ WAYBEL_0.finsups L X → y ∈ L.carrier →
      ORDERS_2.le L (LATTICE3.posetMeet L x y)
        (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) X) L) := by
    intro y hyF hyL
    obtain ⟨Y, hYf, hYX, hexY, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hyF
    -- Since Y is finite and Y ⊆ X and X is non-empty directed, ∃ d ∈ X, Y is_<=_than d
    have hbd : ∃ d, d ∈ L.carrier ∧ d ∈ X ∧ LATTICE3.isSetLEThan L Y d := by
      apply FINSET_1.sch_Finite (A := Y) (P := fun B =>
        B ⊆ X → ∃ d, d ∈ L.carrier ∧ d ∈ X ∧ LATTICE3.isSetLEThan L B d) hYf
      · intro _
        obtain ⟨d, hdX⟩ := nonempty_exists hXne
        exact ⟨d, hXsub d hdX, hdX, fun _ _ hc => (not_mem_empty _ hc).elim⟩
      · intro a B haY hBsub hih hBaX
        have haX : a ∈ X := hBaX a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
        have hBX : B ⊆ X := fun z hz => hBaX z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
        obtain ⟨d1, hd1L, hd1X, hleB⟩ := hih hBX
        obtain ⟨d2, hd2L, hd2X, ha2, hd12⟩ := hXdir a d1 (hXsub a haX) hd1L haX hd1X
        refine ⟨d2, hd2L, hd2X, fun c hcL hcU => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hcU with hcB | hca
        · exact hL.2.2.2.1 c d1 d2 hcL hd1L hd2L (hleB c hcL hcB) hd12
        · rw [mem_singleton_iff.mp hca]; exact ha2
      · exact hYX
    obtain ⟨d, hdL, hdX, hYd⟩ := hbd
    have hsupYd : ORDERS_2.le L (YELLOW_0.sup Y L) d := (YELLOW_0.def9 hexY).2.2.1 d hdL hYd
    have hmxd : LATTICE3.posetMeet L x d ∈ YELLOW_4.subsetMeet L (TARSKI.singleton x) X :=
      (YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨x, d, hx, hdL, mem_singleton_iff.mpr rfl, hdX, rfl⟩
    have hle1 := YELLOW_4.posetMeet_mono hL.2.2.2.1 hL.1 hx hyL hx hdL (hL.2.2.1 x hx) hsupYd
    exact hL.2.2.2.1 _ _ _ (meet_mem hL.1 hx hyL) (meet_mem hL.1 hx hdL) hspM.1 hle1
      (hspM.2.1 _ (meet_mem hL.1 hx hdL) hmxd)
  have h30 : YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) X) L =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (WAYBEL_0.finsups L X)) L ∧
      YELLOW_0.exSupOf (YELLOW_4.subsetMeet L (TARSKI.singleton x) (WAYBEL_0.finsups L X)) L := by
    refine (YELLOW_0.th30 hL.2.2.2.2 hspM.1 _).mpr ⟨?_, ?_⟩
    · intro c _ hcFM
      obtain ⟨u, y, _, hyL, hux, hyF, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hcFM
      rw [mem_singleton_iff.mp hux]
      exact hle_back y hyF hyL
    · intro b hbL hbu
      apply hspM.2.2.1 b hbL
      intro c hcL hcM
      obtain ⟨u, d, _, hdL, hux, hdX, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hcM
      rw [mem_singleton_iff.mp hux] at hcL ⊢
      have hsc : d = YELLOW_0.sup (TARSKI.singleton d) L ∧ YELLOW_0.exSupOf (TARSKI.singleton d) L :=
        (YELLOW_0.th30 hL.2.2.2.2 hdL _).mpr
          ⟨fun e _ he => (mem_singleton_iff.mp he) ▸ hL.2.2.1 d hdL,
           fun e _ heu => heu d hdL (mem_singleton_iff.mpr rfl)⟩
      have hdF : d ∈ WAYBEL_0.finsups L X :=
        WAYBEL_0.mem_finsups_iff.mpr ⟨TARSKI.singleton d, FINSET_1.singleton_isFinite d,
          singleton_sub hdX, hsc.2, hsc.1⟩
      exact hbu _ hcL ((YELLOW_4.mem_subsetMeet_iff hL.1).mpr
        ⟨x, d, hx, hdL, mem_singleton_iff.mpr rfl, hdF, rfl⟩)
  have _ := hmm
  exact h30.1.symm

/-! ## On the `inf_op` and `sup_op` Operations (`Def4`–`Def5`, `Th31`–`Th36`) -/

/-- Mizar `WAYBEL_2:def 4` (`Def4`): `inf_op L : [:L, L:] → L`, `[x, y] ↦ x "/\" y`. -/
noncomputable def inf_op (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (YELLOW_3.prodRelStr L L).carrier L.carrier)
    (fun p => ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧
      p = TARSKI.pair (TARSKI.pair x y) (LATTICE3.posetMeet L x y))

theorem inf_op_isFunctionOf {L : RelStr.{u}} (hI : LATTICE3.withInfima L) :
    FUNCT_2.isFunctionOf (inf_op L) (YELLOW_3.prodRelStr L L).carrier L.carrier := by
  have hrel : RELAT_1.isRelation (inf_op L) := fun p hp => by
    obtain ⟨x, y, _, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨TARSKI.pair x y, LATTICE3.posetMeet L x y, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (inf_op L) := fun a y1 y2 h1 h2 => by
    obtain ⟨x1, z1, _, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, z2, _, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
    obtain ⟨heq, rfl⟩ := XTUPLE_0.th1 hp2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
    rfl
  have hdom : RELAT_1.dom (inf_op L) = (YELLOW_3.prodRelStr L L).carrier := by
    apply TARSKI.extensionality
    intro a
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨_, hp⟩
      exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hp).1).1
    · intro ha
      obtain ⟨x, y, hxL, hyL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ha
      exact ⟨LATTICE3.posetMeet L x y, (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hxL, hyL⟩, meet_mem hI hxL hyL⟩, x, y, hxL, hyL, rfl⟩⟩
  refine ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩,
    (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hdom, fun hemp => (hI.1 hemp).elim⟩⟩

theorem inf_op_apply {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    FUNCT_1.apply (inf_op L) (TARSKI.pair x y) = LATTICE3.posetMeet L x y := by
  have hf := inf_op_isFunctionOf hI
  have hdom : TARSKI.pair x y ∈ RELAT_1.dom (inf_op L) :=
    (fun_dom_eq hf hI.1) ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hp1 := (FUNCT_1.def2 (f := inf_op L) (x := TARSKI.pair x y)).1 hdom
  have hp2 : TARSKI.pair (TARSKI.pair x y) (LATTICE3.posetMeet L x y) ∈ inf_op L :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, meet_mem hI hx hy⟩, x, y, hx, hy, rfl⟩
  exact hf.1.1.2 _ _ _ hp1 hp2

/-- Mizar `WAYBEL_2:31` (`Th31`): `(inf_op L).p = p`1 "/\" p`2`. -/
theorem th31 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {p : TarskiSet.{u}} (hp : p ∈ (YELLOW_3.prodRelStr L L).carrier) :
    FUNCT_1.apply (inf_op L) p = LATTICE3.posetMeet L (XTUPLE_0.fst p) (XTUPLE_0.snd p) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact inf_op_apply hI hx hy

/-- Mizar `WAYBEL_2` registration: `inf_op L` is monotone. -/
theorem reg_inf_op_monotone {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (ht : ORDERS_2.isTransitive L) :
    ORDERS_3.isMonotone (YELLOW_3.prodRelStr L L) L (inf_op L) := by
  intro p q hp hq hpq
  obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have h1 := YELLOW_3.th11.mpr hpq
  rw [inf_op_apply hI hx1 hy1, inf_op_apply hI hx2 hy2]
  exact YELLOW_4.posetMeet_mono ht hI hx1 hy1 hx2 hy2 h1.1 h1.2

/-- Mizar `WAYBEL_2:32` (`Th32`): `(inf_op S).:[:D1, D2:] = D1 "/\" D2`. -/
theorem th32 {S : RelStr.{u}} (hI : LATTICE3.withInfima S)
    {D1 D2 : TarskiSet.{u}} (hD1 : D1 ⊆ S.carrier) (hD2 : D2 ⊆ S.carrier) :
    RELAT_1.image (inf_op S) (ZFMISC_1.product D1 D2) = YELLOW_4.subsetMeet S D1 D2 := by
  apply TARSKI.extensionality
  intro z
  rw [fun_image_iff (inf_op_isFunctionOf hI) hI.1, YELLOW_4.mem_subsetMeet_iff hI]
  constructor
  · rintro ⟨p, _, hpD, rfl⟩
    obtain ⟨x, y, hx1, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpD
    rw [inf_op_apply hI (hD1 x hx1) (hD2 y hy2)]
    exact ⟨x, y, hD1 x hx1, hD2 y hy2, hx1, hy2, rfl⟩
  · rintro ⟨x, y, hxS, hyS, hx1, hy2, rfl⟩
    exact ⟨TARSKI.pair x y, ZFMISC_1.th87.mpr ⟨hxS, hyS⟩, ZFMISC_1.th87.mpr ⟨hx1, hy2⟩,
      (inf_op_apply hI hxS hyS).symm⟩

/-- Mizar `WAYBEL_2:33` (`Th33`): `sup ((inf_op L).:D) = sup (proj1 D "/\" proj2 D)`. -/
theorem th33 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}} (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) D) :
    YELLOW_0.sup (RELAT_1.image (inf_op L) D) L =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D)) L := by
  have hp1sub : XTUPLE_0.proj1 D ⊆ L.carrier := fun a ha => by
    obtain ⟨b, hp⟩ := (RELAT_1.dom_iff D a).mp ha
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ L.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  have hexP := upComplete_exSup hS.2.1 hS.2.2.2 hup
    (YELLOW_4.subsetMeet_sub L _ _)
    (YELLOW_4.subsetMeet_nonempty hS.1 hp1sub hp2sub hpne.1 hpne.2)
    (YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1 hpdir.1 hpdir.2)
  have hspP := YELLOW_0.def9 hexP
  have hmon := reg_inf_op_monotone hS.1 hS.2.2.1
  have hf := inf_op_isFunctionOf hS.1
  have himSub : RELAT_1.image (inf_op L) D ⊆ YELLOW_4.subsetMeet L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) := by
    intro z hz
    obtain ⟨p, hpC, hpD, rfl⟩ := (fun_image_iff hf hS.1.1).mp hz
    obtain ⟨x, y, hxL, hyL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpC
    rw [inf_op_apply hS.1 hxL hyL]
    exact (YELLOW_4.mem_subsetMeet_iff hS.1).mpr
      ⟨x, y, hxL, hyL, (RELAT_1.dom_iff D x).mpr ⟨y, hpD⟩, (RELAT_1.rng_iff D y).mpr ⟨x, hpD⟩, rfl⟩
  have h30 : YELLOW_0.sup (YELLOW_4.subsetMeet L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D)) L =
      YELLOW_0.sup (RELAT_1.image (inf_op L) D) L ∧
      YELLOW_0.exSupOf (RELAT_1.image (inf_op L) D) L := by
    refine (YELLOW_0.th30 hS.2.2.2 hspP.1 _).mpr ⟨fun c hcL hcI => hspP.2.1 c hcL (himSub c hcI), ?_⟩
    intro b hbL hbu
    apply hspP.2.2.1 b hbL
    intro c hcL hcM
    obtain ⟨x, y, hxL, hyL, hxp1, hyp2, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hcM
    obtain ⟨y', hxy'⟩ := (RELAT_1.dom_iff D x).mp hxp1
    obtain ⟨x', hx'y⟩ := (RELAT_1.rng_iff D y).mp hyp2
    obtain ⟨p, hpC, hpD, h1, h2⟩ := hDdir _ _ (hDsub _ hxy') (hDsub _ hx'y) hxy' hx'y
    obtain ⟨u, v, huL, hvL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpC
    have hx_u : ORDERS_2.le L x u := (YELLOW_3.th11.mpr h1).1
    have hy_v : ORDERS_2.le L y v := (YELLOW_3.th11.mpr h2).2
    have hle_uv : ORDERS_2.le L (LATTICE3.posetMeet L x y) (LATTICE3.posetMeet L u v) :=
      YELLOW_4.posetMeet_mono hS.2.2.1 hS.1 hxL hyL huL hvL hx_u hy_v
    have huvIm : LATTICE3.posetMeet L u v ∈ RELAT_1.image (inf_op L) D :=
      (fun_image_iff hf hS.1.1).mpr
        ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨huL, hvL⟩, hpD, (inf_op_apply hS.1 huL hvL).symm⟩
    have _ := hmon
    exact hS.2.2.1 _ _ _ hcL (meet_mem hS.1 huL hvL) hbL hle_uv
      (hbu _ (meet_mem hS.1 huL hvL) huvIm)
  exact h30.1.symm

/-- Mizar `WAYBEL_2:def 5` (`Def5`): `sup_op L : [:L, L:] → L`, `[x, y] ↦ x "\/" y`. -/
noncomputable def sup_op (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (YELLOW_3.prodRelStr L L).carrier L.carrier)
    (fun p => ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧
      p = TARSKI.pair (TARSKI.pair x y) (LATTICE3.posetJoin L x y))

theorem sup_op_isFunctionOf {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) :
    FUNCT_2.isFunctionOf (sup_op L) (YELLOW_3.prodRelStr L L).carrier L.carrier := by
  have hrel : RELAT_1.isRelation (sup_op L) := fun p hp => by
    obtain ⟨x, y, _, _, rfl⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
    exact ⟨TARSKI.pair x y, LATTICE3.posetJoin L x y, rfl⟩
  have hfl : FUNCT_1.isFunctionLike (sup_op L) := fun a y1 y2 h1 h2 => by
    obtain ⟨x1, z1, _, _, hp1⟩ := ((AXIOMS.sep_iff _ _ _).mp h1).2
    obtain ⟨x2, z2, _, _, hp2⟩ := ((AXIOMS.sep_iff _ _ _).mp h2).2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 hp1
    obtain ⟨heq, rfl⟩ := XTUPLE_0.th1 hp2
    obtain ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
    rfl
  have hdom : RELAT_1.dom (sup_op L) = (YELLOW_3.prodRelStr L L).carrier := by
    apply TARSKI.extensionality
    intro a
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨_, hp⟩
      exact (ZFMISC_1.th87.mp ((AXIOMS.sep_iff _ _ _).mp hp).1).1
    · intro ha
      obtain ⟨x, y, hxL, hyL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ha
      exact ⟨LATTICE3.posetJoin L x y, (AXIOMS.sep_iff _ _ _).mpr
        ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hxL, hyL⟩, join_mem hS hxL hyL⟩, x, y, hxL, hyL, rfl⟩⟩
  refine ⟨⟨⟨hrel, hfl⟩, fun p hp => ((AXIOMS.sep_iff _ _ _).mp hp).1⟩,
    (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hdom, fun hemp => (hS.1 hemp).elim⟩⟩

theorem sup_op_apply {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    FUNCT_1.apply (sup_op L) (TARSKI.pair x y) = LATTICE3.posetJoin L x y := by
  have hf := sup_op_isFunctionOf hS
  have hdom : TARSKI.pair x y ∈ RELAT_1.dom (sup_op L) :=
    (fun_dom_eq hf hS.1) ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩
  have hp1 := (FUNCT_1.def2 (f := sup_op L) (x := TARSKI.pair x y)).1 hdom
  have hp2 : TARSKI.pair (TARSKI.pair x y) (LATTICE3.posetJoin L x y) ∈ sup_op L :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, join_mem hS hx hy⟩, x, y, hx, hy, rfl⟩
  exact hf.1.1.2 _ _ _ hp1 hp2

/-- Mizar `WAYBEL_2:34` (`Th34`): `(sup_op L).p = p`1 "\/" p`2`. -/
theorem th34 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {p : TarskiSet.{u}} (hp : p ∈ (YELLOW_3.prodRelStr L L).carrier) :
    FUNCT_1.apply (sup_op L) p = LATTICE3.posetJoin L (XTUPLE_0.fst p) (XTUPLE_0.snd p) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  rw [XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact sup_op_apply hS hx hy

/-- Mizar `WAYBEL_2` registration: `sup_op L` is monotone. -/
theorem reg_sup_op_monotone {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    (ht : ORDERS_2.isTransitive L) :
    ORDERS_3.isMonotone (YELLOW_3.prodRelStr L L) L (sup_op L) := by
  intro p q hp hq hpq
  obtain ⟨x1, y1, hx1, hy1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
  obtain ⟨x2, y2, hx2, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
  have h1 := YELLOW_3.th11.mpr hpq
  rw [sup_op_apply hS hx1 hy1, sup_op_apply hS hx2 hy2]
  exact YELLOW_4.posetJoin_mono ht hS hx1 hy1 hx2 hy2 h1.1 h1.2

/-- Mizar `WAYBEL_2:35` (`Th35`): `(sup_op S).:[:D1, D2:] = D1 "\/" D2`. -/
theorem th35 {S : RelStr.{u}} (hS : LATTICE3.withSuprema S)
    {D1 D2 : TarskiSet.{u}} (hD1 : D1 ⊆ S.carrier) (hD2 : D2 ⊆ S.carrier) :
    RELAT_1.image (sup_op S) (ZFMISC_1.product D1 D2) = YELLOW_4.subsetJoin S D1 D2 := by
  apply TARSKI.extensionality
  intro z
  rw [fun_image_iff (sup_op_isFunctionOf hS) hS.1, YELLOW_4.mem_subsetJoin_iff hS]
  constructor
  · rintro ⟨p, _, hpD, rfl⟩
    obtain ⟨x, y, hx1, hy2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpD
    rw [sup_op_apply hS (hD1 x hx1) (hD2 y hy2)]
    exact ⟨x, y, hD1 x hx1, hD2 y hy2, hx1, hy2, rfl⟩
  · rintro ⟨x, y, hxS, hyS, hx1, hy2, rfl⟩
    exact ⟨TARSKI.pair x y, ZFMISC_1.th87.mpr ⟨hxS, hyS⟩, ZFMISC_1.th87.mpr ⟨hx1, hy2⟩,
      (sup_op_apply hS hxS hyS).symm⟩

/-- Mizar `WAYBEL_2:36` (unlabeled): `inf ((sup_op L).:D) = inf (proj1 D "\/" proj2 D)`. -/
theorem th36 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hc : LATTICE3.isCompletePoset L)
    {D : TarskiSet.{u}} (hDsub : D ⊆ (YELLOW_3.prodRelStr L L).carrier)
    (hDfil : WAYBEL_0.isFiltered (YELLOW_3.prodRelStr L L) D) :
    YELLOW_0.inf (RELAT_1.image (sup_op L) D) L =
      YELLOW_0.inf (YELLOW_4.subsetJoin L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D)) L := by
  have hS : LATTICE3.withSuprema L := ⟨hLne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair a b)).1
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hcL hac hbc => hgr c hcL fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hac) (· ▸ hbc)⟩⟩
  have hf := sup_op_isFunctionOf hS
  have hexP := (YELLOW_0.th17 hc hP.2.2 (YELLOW_4.subsetJoin L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D))).2
  have hspP := YELLOW_0.def10 hexP
  have himSub : RELAT_1.image (sup_op L) D ⊆ YELLOW_4.subsetJoin L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) := by
    intro z hz
    obtain ⟨p, hpC, hpD, rfl⟩ := (fun_image_iff hf hLne).mp hz
    obtain ⟨x, y, hxL, hyL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpC
    rw [sup_op_apply hS hxL hyL]
    exact (YELLOW_4.mem_subsetJoin_iff hS).mpr
      ⟨x, y, hxL, hyL, (RELAT_1.dom_iff D x).mpr ⟨y, hpD⟩, (RELAT_1.rng_iff D y).mpr ⟨x, hpD⟩, rfl⟩
  have h31 : YELLOW_0.inf (YELLOW_4.subsetJoin L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D)) L =
      YELLOW_0.inf (RELAT_1.image (sup_op L) D) L ∧
      YELLOW_0.exInfOf (RELAT_1.image (sup_op L) D) L := by
    refine (YELLOW_0.th31 hP.2.2 hspP.1 _).mpr ⟨fun c hcL hcI => hspP.2.1 c hcL (himSub c hcI), ?_⟩
    intro b hbL hbl
    apply hspP.2.2.1 b hbL
    intro c hcL hcJ
    obtain ⟨x, y, hxL, hyL, hxp1, hyp2, rfl⟩ := (YELLOW_4.mem_subsetJoin_iff hS).mp hcJ
    obtain ⟨y', hxy'⟩ := (RELAT_1.dom_iff D x).mp hxp1
    obtain ⟨x', hx'y⟩ := (RELAT_1.rng_iff D y).mp hyp2
    obtain ⟨p, hpC, hpD, h1, h2⟩ := hDfil _ _ (hDsub _ hxy') (hDsub _ hx'y) hxy' hx'y
    obtain ⟨u, v, huL, hvL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpC
    have hu_x : ORDERS_2.le L u x := (YELLOW_3.th11.mpr h1).1
    have hv_y : ORDERS_2.le L v y := (YELLOW_3.th11.mpr h2).2
    have hle_uv : ORDERS_2.le L (LATTICE3.posetJoin L u v) (LATTICE3.posetJoin L x y) :=
      YELLOW_4.posetJoin_mono hP.2.1 hS huL hvL hxL hyL hu_x hv_y
    have huvIm : LATTICE3.posetJoin L u v ∈ RELAT_1.image (sup_op L) D :=
      (fun_image_iff hf hLne).mpr
        ⟨TARSKI.pair u v, ZFMISC_1.th87.mpr ⟨huL, hvL⟩, hpD, (sup_op_apply hS huL hvL).symm⟩
    exact hP.2.1 _ _ _ hbL (join_mem hS huL hvL) hcL
      (hbl _ (join_mem hS huL hvL) huvIm) hle_uv
  exact h31.1.symm


/-! ## Meet-continuous Lattices (`Def6`–`Def7`, `Th37`–`Th56`, `Lm1`) -/

/-- Mizar `WAYBEL_2:def 6` (`Def6`): `R is satisfying_MC`. -/
def isSatisfyingMC (R : RelStr.{u}) : Prop :=
  ∀ x D, x ∈ R.carrier → D ⊆ R.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected R D →
    LATTICE3.posetMeet R x (YELLOW_0.sup D R) =
      YELLOW_0.sup (YELLOW_4.subsetMeet R (TARSKI.singleton x) D) R

/-- Mizar `WAYBEL_2:def 7` (`Def7`): `R is meet-continuous`. -/
def isMeetContinuous (R : RelStr.{u}) : Prop :=
  WAYBEL_0.isUpComplete R ∧ isSatisfyingMC R

/-- Mizar `WAYBEL_2` registration: 1-element reflexive `RelStr` satisfies MC. -/
theorem reg_1element_satisfying_MC {R : RelStr.{u}}
    (h1 : STRUCT_0.isTrivial R.toOneSorted) (hRne : ¬ STRUCT_0.isEmpty R.toOneSorted)
    (hr : ORDERS_2.isReflexive R) :
    isSatisfyingMC R := by
  have hall : ∀ x y, x ∈ R.carrier → y ∈ R.carrier → x = y := fun x y hx hy => h1 x y hx hy
  have hI : LATTICE3.withInfima R := ⟨hRne, fun a b ha hb =>
    ⟨a, ha, hr a ha, (hall a b ha hb) ▸ hr a ha, fun c hc _ _ => (hall c a hc ha) ▸ hr a ha⟩⟩
  have hexAll : ∀ X, YELLOW_0.exSupOf X R := fun X => by
    obtain ⟨e, heR⟩ := nonempty_exists hRne
    exact ⟨e, heR, fun c hc _ => (hall c e hc heR) ▸ hr e heR,
      fun b hb _ => (hall e b heR hb) ▸ hr b hb, fun u hu _ _ => hall u e hu heR⟩
  intro x D hx _ _ _
  exact hall _ _ (meet_mem hI hx (sup_mem (hexAll D))) (sup_mem (hexAll _))

/-- Mizar `WAYBEL_2` registration: `meet-continuous ↔ up-complete ∧ satisfying_MC`. -/
theorem reg_meet_continuous_iff (R : RelStr.{u}) :
    isMeetContinuous R ↔ WAYBEL_0.isUpComplete R ∧ isSatisfyingMC R :=
  Iff.rfl

/-- Mizar `WAYBEL_2:37` (`Th37`): infinite distributivity implies `satisfying_MC`. -/
theorem th37 {S : RelStr.{u}} (hI : LATTICE3.withInfima S)
    (hinfd : ∀ X x, X ⊆ S.carrier → x ∈ S.carrier →
      LATTICE3.posetMeet S x (YELLOW_0.sup X S) =
        YELLOW_0.sup (AXIOMS.sep S.carrier (fun z => ∃ y, y ∈ S.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet S x y)) S) :
    isSatisfyingMC S := by
  intro x D hx hDsub _ _
  have hset : AXIOMS.sep S.carrier (fun z => ∃ y, y ∈ S.carrier ∧ y ∈ D ∧ z = LATTICE3.posetMeet S x y) =
      YELLOW_4.subsetMeet S (TARSKI.singleton x) D := by
    apply TARSKI.extensionality
    intro z
    rw [AXIOMS.sep_iff, YELLOW_4.mem_subsetMeet_iff hI]
    constructor
    · rintro ⟨_, y, hyS, hyD, rfl⟩
      exact ⟨x, y, hx, hyS, mem_singleton_iff.mpr rfl, hyD, rfl⟩
    · rintro ⟨u, y, _, hyS, hux, hyD, rfl⟩
      rw [mem_singleton_iff.mp hux]
      exact ⟨meet_mem hI hx hyS, y, hyS, hyD, rfl⟩
  rw [← hset]
  exact hinfd D x hDsub hx

/-- Helper: in a semilattice `L`, `I1 "/\" I2 = I1 ∩ I2` and is an ideal for ideals `I1, I2`. -/
private theorem ideal_subsetMeet_eq_inter {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {I1 I2 : TarskiSet.{u}} (hI1 : WAYBEL_0.isIdeal L I1) (hI2 : WAYBEL_0.isIdeal L I2) :
    YELLOW_4.subsetMeet L I1 I2 = I1 ∩ I2 ∧ WAYBEL_0.isIdeal L (I1 ∩ I2) := by
  have heq : YELLOW_4.subsetMeet L I1 I2 = I1 ∩ I2 := by
    apply TARSKI.extensionality
    intro z
    rw [YELLOW_4.mem_subsetMeet_iff hS.1, XBOOLE_0.def4]
    constructor
    · rintro ⟨x, y, hxL, hyL, hx1, hy2, rfl⟩
      have hm := LATTICE3.posetMeet_spec hS.1 hxL hyL
      exact ⟨hI1.2.2.1 x _ hxL hm.1 hx1 hm.2.1, hI2.2.2.1 y _ hyL hm.1 hy2 hm.2.2.1⟩
    · rintro ⟨hz1, hz2⟩
      have hzL := hI1.1 z hz1
      exact ⟨z, z, hzL, hzL, hz1, hz2,
        (YELLOW_4.posetMeet_idem hS.2.1 hS.2.2.2 hS.1 hzL).symm⟩
  have hsub : I1 ∩ I2 ⊆ L.carrier := fun z hz => hI1.1 z ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hne : I1 ∩ I2 ≠ (∅ : TarskiSet.{u}) := by
    rw [← heq]
    exact YELLOW_4.subsetMeet_nonempty hS.1 hI1.1 hI2.1 hI1.2.1 hI2.2.1
  have hlow : WAYBEL_0.isLower L (I1 ∩ I2) := fun x y hxL hyL hx12 hyx =>
    (XBOOLE_0.def4 _ _ _).mpr
      ⟨hI1.2.2.1 x y hxL hyL ((XBOOLE_0.def4 _ _ _).mp hx12).1 hyx,
       hI2.2.2.1 x y hxL hyL ((XBOOLE_0.def4 _ _ _).mp hx12).2 hyx⟩
  have hdir : WAYBEL_0.isDirected L (I1 ∩ I2) := by
    intro x y hxL hyL hx12 hy12
    obtain ⟨z1, hz1L, hz1I1, hxz1, hyz1⟩ :=
      hI1.2.2.2 x y hxL hyL ((XBOOLE_0.def4 _ _ _).mp hx12).1 ((XBOOLE_0.def4 _ _ _).mp hy12).1
    obtain ⟨z2, hz2L, hz2I2, hxz2, hyz2⟩ :=
      hI2.2.2.2 x y hxL hyL ((XBOOLE_0.def4 _ _ _).mp hx12).2 ((XBOOLE_0.def4 _ _ _).mp hy12).2
    have hm := LATTICE3.posetMeet_spec hS.1 hz1L hz2L
    have hm12 : LATTICE3.posetMeet L z1 z2 ∈ I1 ∩ I2 :=
      (XBOOLE_0.def4 _ _ _).mpr
        ⟨hI1.2.2.1 z1 _ hz1L hm.1 hz1I1 hm.2.1, hI2.2.2.1 z2 _ hz2L hm.1 hz2I2 hm.2.2.1⟩
    exact ⟨_, hm.1, hm12, hm.2.2.2 x hxL hxz1 hxz2, hm.2.2.2 y hyL hyz1 hyz2⟩
  exact ⟨heq, hsub, hne, hlow, hdir⟩

/-- Mizar `WAYBEL_2:38` (`Th38`): if `SupMap L` is meet-preserving,
    then `(sup I1) "/\" (sup I2) = sup (I1 "/\" I2)` for all ideals `I1, I2`. -/
theorem th38 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    (hmp : WAYBEL_0.isMeetPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L))
    {I1 I2 : TarskiSet.{u}} (hI1 : WAYBEL_0.isIdeal L I1) (hI2 : WAYBEL_0.isIdeal L I2) :
    LATTICE3.posetMeet L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L I1 I2) L := by
  have hPids := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have hI1m : I1 ∈ WAYBEL_0.Ids L := YELLOW_2.th41.mpr hI1
  have hI2m : I2 ∈ WAYBEL_0.Ids L := YELLOW_2.th41.mpr hI2
  have ⟨heq, hI12⟩ := ideal_subsetMeet_eq_inter hS hI1 hI2
  have hI12m : I1 ∩ I2 ∈ WAYBEL_0.Ids L := YELLOW_2.th41.mpr hI12
  have hinf : I1 ∩ I2 = YELLOW_0.inf (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
      YELLOW_0.exInfOf (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
    refine (YELLOW_0.th31 hPids.2.2 hI12m (TARSKI.upair I1 I2)).mpr ⟨?_, ?_⟩
    · intro J hJ hJ12
      rcases (TARSKI.def2 I1 I2 J).mp hJ12 with rfl | rfl
      · exact YELLOW_1.InclPoset_le.mpr ⟨hI12m, hI1m, fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).1⟩
      · exact YELLOW_1.InclPoset_le.mpr ⟨hI12m, hI2m, fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2⟩
    · intro B hB hB12
      have hB1 := (YELLOW_1.InclPoset_le.mp (hB12 I1 hI1m ((TARSKI.def2 I1 I2 I1).mpr (Or.inl rfl)))).2.2
      have hB2 := (YELLOW_1.InclPoset_le.mp (hB12 I2 hI2m ((TARSKI.def2 I1 I2 I2).mpr (Or.inr rfl)))).2.2
      exact YELLOW_1.InclPoset_le.mpr ⟨hB, hI12m, fun z hz => (XBOOLE_0.def4 _ _ _).mpr ⟨hB1 z hz, hB2 z hz⟩⟩
  have hpres := hmp I1 I2 hI1m hI2m hinf.2
  have hfn := YELLOW_2.SupMap_isFunctionOf hS.1.1 hS.2 hup
  have him : RELAT_1.image (YELLOW_2.SupMap L) (TARSKI.upair I1 I2) =
      TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) := by
    apply TARSKI.extensionality
    intro z
    rw [fun_image_iff hfn hS.1.1, TARSKI.def2]
    constructor
    · rintro ⟨J, hJm, hJ12, rfl⟩
      rw [YELLOW_2.SupMap_apply hS.1.1 hS.2 hup (YELLOW_2.th41.mp hJm)]
      rcases (TARSKI.def2 I1 I2 J).mp hJ12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨I1, hI1m, (TARSKI.def2 I1 I2 I1).mpr (Or.inl rfl),
          (YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI1).symm⟩
      · exact ⟨I2, hI2m, (TARSKI.def2 I1 I2 I2).mpr (Or.inr rfl),
          (YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI2).symm⟩
  have h1 := hpres.2
  rw [him, ← hinf.1, YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI12] at h1
  have hex1 := upComplete_exSup hS.2.1 hS.2.2.2 hup hI1.1 hI1.2.1 hI1.2.2.2
  have hex2 := upComplete_exSup hS.2.1 hS.2.2.2 hup hI2.1 hI2.2.1 hI2.2.2.2
  have hmeq : LATTICE3.posetMeet L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) =
      YELLOW_0.inf (TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L)) L := by
    have hm := LATTICE3.posetMeet_spec hS.1 (sup_mem hex1) (sup_mem hex2)
    have h31 := (YELLOW_0.th31 hS.2.2.2 hm.1 (TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L))).mpr
      ⟨fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm.2.1) (· ▸ hm.2.2.1),
       fun b hb hbl => hm.2.2.2 b hb
         (hbl _ (sup_mem hex1) ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
         (hbl _ (sup_mem hex2) ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))⟩
    exact h31.1
  rw [hmeq, heq]
  exact h1

/-- Mizar `WAYBEL_2` registration: `SupMap L` is join-preserving for an up-complete sup-semilattice. -/
theorem reg_SupMap_join_preserving {L : RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    (hup : WAYBEL_0.isUpComplete L) :
    WAYBEL_0.isJoinPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) := by
  intro I1 I2 hI1m hI2m hex
  have hI1 := YELLOW_2.th41.mp hI1m
  have hI2 := YELLOW_2.th41.mp hI2m
  have hfn := YELLOW_2.SupMap_isFunctionOf hS.1.1 hS.2 hup
  have him : RELAT_1.image (YELLOW_2.SupMap L) (TARSKI.upair I1 I2) =
      TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) := by
    apply TARSKI.extensionality
    intro z
    rw [fun_image_iff hfn hS.1.1, TARSKI.def2]
    constructor
    · rintro ⟨J, hJm, hJ12, rfl⟩
      rw [YELLOW_2.SupMap_apply hS.1.1 hS.2 hup (YELLOW_2.th41.mp hJm)]
      rcases (TARSKI.def2 I1 I2 J).mp hJ12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨I1, hI1m, (TARSKI.def2 I1 I2 I1).mpr (Or.inl rfl),
          (YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI1).symm⟩
      · exact ⟨I2, hI2m, (TARSKI.def2 I1 I2 I2).mpr (Or.inr rfl),
          (YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI2).symm⟩
  have hex1 := upComplete_exSup hS.2.1 hS.2.2.2 hup hI1.1 hI1.2.1 hI1.2.2.2
  have hex2 := upComplete_exSup hS.2.1 hS.2.2.2 hup hI2.1 hI2.2.1 hI2.2.2.2
  have hj := LATTICE3.posetJoin_spec hS.1 (sup_mem hex1) (sup_mem hex2)
  have hsupPair : LATTICE3.posetJoin L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) =
      YELLOW_0.sup (TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L)) L ∧
      YELLOW_0.exSupOf (TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L)) L :=
    (YELLOW_0.th30 hS.2.2.2 hj.1 _).mpr
      ⟨fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
       fun b hb hbu => hj.2.2.2 b hb
         (hbu _ (sup_mem hex1) ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
         (hbu _ (sup_mem hex2) ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))⟩
  rw [him]
  refine ⟨hsupPair.2, ?_⟩
  have hJm := sup_mem hex
  rw [YELLOW_2.SupMap_apply hS.1.1 hS.2 hup (YELLOW_2.th41.mp hJm), ← hsupPair.1]
  have hJ := YELLOW_2.th41.mp hJm
  have hexJ := upComplete_exSup hS.2.1 hS.2.2.2 hup hJ.1 hJ.2.1 hJ.2.2.2
  have hspJ := YELLOW_0.def9 hexJ
  have hspIds := YELLOW_0.def9 hex
  have hI1J : I1 ⊆ YELLOW_0.sup (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) :=
    (YELLOW_1.InclPoset_le.mp (hspIds.2.1 I1 hI1m ((TARSKI.def2 I1 I2 I1).mpr (Or.inl rfl)))).2.2
  have hI2J : I2 ⊆ YELLOW_0.sup (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) :=
    (YELLOW_1.InclPoset_le.mp (hspIds.2.1 I2 hI2m ((TARSKI.def2 I1 I2 I2).mpr (Or.inr rfl)))).2.2
  have hle1 : ORDERS_2.le L (LATTICE3.posetJoin L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L))
      (YELLOW_0.sup (YELLOW_0.sup (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L))) L) :=
    hj.2.2.2 _ hspJ.1
      ((YELLOW_0.def9 hex1).2.2.1 _ hspJ.1 (fun c hcL hc1 => hspJ.2.1 c hcL (hI1J c hc1)))
      ((YELLOW_0.def9 hex2).2.2.1 _ hspJ.1 (fun c hcL hc2 => hspJ.2.1 c hcL (hI2J c hc2)))
  have hDsub := YELLOW_4.subsetJoin_sub L I1 I2
  have hDne := YELLOW_4.subsetJoin_nonempty hS.1 hI1.1 hI2.1 hI1.2.1 hI2.2.1
  have hDdir := YELLOW_4.subsetJoin_directed hS.2.2.1 hS.1 hI1.2.2.2 hI2.2.2.2
  have hDownId : WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L (YELLOW_4.subsetJoin L I1 I2)) := by
    refine ⟨fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1, ?_, ?_, ?_⟩
    · obtain ⟨d, hd⟩ := nonempty_exists hDne
      intro hemp
      have hm : d ∈ WAYBEL_0.downarrow L (YELLOW_4.subsetJoin L I1 I2) :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hDsub d hd, d, hDsub d hd, hS.2.1 d (hDsub d hd), hd⟩
      rw [hemp] at hm; exact not_mem_empty _ hm
    · intro x y hxL hyL hxD hyx
      obtain ⟨_, d, hdL, hxd, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp hxD
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hyL, d, hdL, hS.2.2.1 y x d hyL hxL hdL hyx hxd, hdD⟩
    · intro x y hxL hyL hxD hyD
      obtain ⟨_, d1, hd1L, hxd1, hd1D⟩ := (AXIOMS.sep_iff _ _ _).mp hxD
      obtain ⟨_, d2, hd2L, hyd2, hd2D⟩ := (AXIOMS.sep_iff _ _ _).mp hyD
      obtain ⟨d3, hd3L, hd3D, h13, h23⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
      exact ⟨d3, hd3L, (AXIOMS.sep_iff _ _ _).mpr ⟨hd3L, d3, hd3L, hS.2.1 d3 hd3L, hd3D⟩,
        hS.2.2.1 x d1 d3 hxL hd1L hd3L hxd1 h13,
        hS.2.2.1 y d2 d3 hyL hd2L hd3L hyd2 h23⟩
  have hDownM : WAYBEL_0.downarrow L (YELLOW_4.subsetJoin L I1 I2) ∈ WAYBEL_0.Ids L :=
    YELLOW_2.th41.mpr hDownId
  have hJsubDown : YELLOW_0.sup (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ⊆
      WAYBEL_0.downarrow L (YELLOW_4.subsetJoin L I1 I2) := by
    have hleIds : ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
        (YELLOW_0.sup (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)))
        (WAYBEL_0.downarrow L (YELLOW_4.subsetJoin L I1 I2)) := by
      apply hspIds.2.2.1 _ hDownM
      intro K _ hK12
      rcases (TARSKI.def2 I1 I2 K).mp hK12 with rfl | rfl
      · refine YELLOW_1.InclPoset_le.mpr ⟨hI1m, hDownM, fun a ha1 => ?_⟩
        obtain ⟨b, hb2⟩ := nonempty_exists hI2.2.1
        have hjm := LATTICE3.posetJoin_spec hS.1 (hI1.1 a ha1) (hI2.1 b hb2)
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hI1.1 a ha1, _, hjm.1, hjm.2.1,
          (YELLOW_4.mem_subsetJoin_iff hS.1).mpr ⟨a, b, hI1.1 a ha1, hI2.1 b hb2, ha1, hb2, rfl⟩⟩
      · refine YELLOW_1.InclPoset_le.mpr ⟨hI2m, hDownM, fun b hb2 => ?_⟩
        obtain ⟨a, ha1⟩ := nonempty_exists hI1.2.1
        have hjm := LATTICE3.posetJoin_spec hS.1 (hI1.1 a ha1) (hI2.1 b hb2)
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hI2.1 b hb2, _, hjm.1, hjm.2.2.1,
          (YELLOW_4.mem_subsetJoin_iff hS.1).mpr ⟨a, b, hI1.1 a ha1, hI2.1 b hb2, ha1, hb2, rfl⟩⟩
    exact (YELLOW_1.InclPoset_le.mp hleIds).2.2
  have hle2 : ORDERS_2.le L
      (YELLOW_0.sup (YELLOW_0.sup (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L))) L)
      (LATTICE3.posetJoin L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L)) := by
    apply hspJ.2.2.1 _ hj.1
    intro c hcL hcJ
    obtain ⟨_, d, hdL, hcd, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp (hJsubDown c hcJ)
    obtain ⟨a, b, haL, hbL, ha1, hb2, rfl⟩ := (YELLOW_4.mem_subsetJoin_iff hS.1).mp hdD
    have hleab : ORDERS_2.le L (LATTICE3.posetJoin L a b)
        (LATTICE3.posetJoin L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L)) :=
      YELLOW_4.posetJoin_mono hS.2.2.1 hS.1 haL hbL (sup_mem hex1) (sup_mem hex2)
        ((YELLOW_0.def9 hex1).2.1 a haL ha1) ((YELLOW_0.def9 hex2).2.1 b hbL hb2)
    exact hS.2.2.1 c _ _ hcL hdL hj.1 hcd hleab
  exact hS.2.2.2 _ _ hj.1 hspJ.1 hle1 hle2

/-- Mizar `WAYBEL_2:39` (`Th39`): converse of `Th38`: if `sup I1 "/\" sup I2 = sup (I1 "/\" I2)`
    for all ideals `I1, I2`, then `SupMap L` is meet-preserving. -/
theorem th39 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    (hideal : ∀ I1 I2, WAYBEL_0.isIdeal L I1 → WAYBEL_0.isIdeal L I2 →
      LATTICE3.posetMeet L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L I1 I2) L) :
    WAYBEL_0.isMeetPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) := by
  intro I1 I2 hI1m hI2m hex
  have hI1 := YELLOW_2.th41.mp hI1m
  have hI2 := YELLOW_2.th41.mp hI2m
  have hPids := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have ⟨heq, hI12⟩ := ideal_subsetMeet_eq_inter hS hI1 hI2
  have hI12m : I1 ∩ I2 ∈ WAYBEL_0.Ids L := YELLOW_2.th41.mpr hI12
  have hinf : I1 ∩ I2 = YELLOW_0.inf (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
      YELLOW_0.exInfOf (TARSKI.upair I1 I2) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
    refine (YELLOW_0.th31 hPids.2.2 hI12m (TARSKI.upair I1 I2)).mpr ⟨?_, ?_⟩
    · intro J _ hJ12
      rcases (TARSKI.def2 I1 I2 J).mp hJ12 with rfl | rfl
      · exact YELLOW_1.InclPoset_le.mpr ⟨hI12m, hI1m, fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).1⟩
      · exact YELLOW_1.InclPoset_le.mpr ⟨hI12m, hI2m, fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2⟩
    · intro B hB hB12
      have hB1 := (YELLOW_1.InclPoset_le.mp (hB12 I1 hI1m ((TARSKI.def2 I1 I2 I1).mpr (Or.inl rfl)))).2.2
      have hB2 := (YELLOW_1.InclPoset_le.mp (hB12 I2 hI2m ((TARSKI.def2 I1 I2 I2).mpr (Or.inr rfl)))).2.2
      exact YELLOW_1.InclPoset_le.mpr ⟨hB, hI12m, fun z hz => (XBOOLE_0.def4 _ _ _).mpr ⟨hB1 z hz, hB2 z hz⟩⟩
  have hfn := YELLOW_2.SupMap_isFunctionOf hS.1.1 hS.2 hup
  have him : RELAT_1.image (YELLOW_2.SupMap L) (TARSKI.upair I1 I2) =
      TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) := by
    apply TARSKI.extensionality
    intro z
    rw [fun_image_iff hfn hS.1.1, TARSKI.def2]
    constructor
    · rintro ⟨J, hJm, hJ12, rfl⟩
      rw [YELLOW_2.SupMap_apply hS.1.1 hS.2 hup (YELLOW_2.th41.mp hJm)]
      rcases (TARSKI.def2 I1 I2 J).mp hJ12 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨I1, hI1m, (TARSKI.def2 I1 I2 I1).mpr (Or.inl rfl),
          (YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI1).symm⟩
      · exact ⟨I2, hI2m, (TARSKI.def2 I1 I2 I2).mpr (Or.inr rfl),
          (YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI2).symm⟩
  have hex1 := upComplete_exSup hS.2.1 hS.2.2.2 hup hI1.1 hI1.2.1 hI1.2.2.2
  have hex2 := upComplete_exSup hS.2.1 hS.2.2.2 hup hI2.1 hI2.2.1 hI2.2.2.2
  have hm := LATTICE3.posetMeet_spec hS.1 (sup_mem hex1) (sup_mem hex2)
  have hinfPair : LATTICE3.posetMeet L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) =
      YELLOW_0.inf (TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L)) L ∧
      YELLOW_0.exInfOf (TARSKI.upair (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L)) L :=
    (YELLOW_0.th31 hS.2.2.2 hm.1 _).mpr
      ⟨fun z _ hz => ((TARSKI.def2 _ _ z).mp hz).elim (· ▸ hm.2.1) (· ▸ hm.2.2.1),
       fun b hb hbl => hm.2.2.2 b hb
         (hbl _ (sup_mem hex1) ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))
         (hbl _ (sup_mem hex2) ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))⟩
  have _ := hex
  rw [him, ← hinf.1, YELLOW_2.SupMap_apply hS.1.1 hS.2 hup hI12, ← hinfPair.1, ← heq]
  exact ⟨hinfPair.2, hideal I1 I2 hI1 hI2⟩

/-- Helper: `downarrow D` is an ideal and has the same supremum as `D`. -/
private theorem downarrow_ideal_sup {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hup : WAYBEL_0.isUpComplete L) {D : TarskiSet.{u}}
    (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) (hDdir : WAYBEL_0.isDirected L D) :
    WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L D) ∧
      YELLOW_0.sup (WAYBEL_0.downarrow L D) L = YELLOW_0.sup D L := by
  have hId : WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L D) := by
    refine ⟨fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1, ?_, ?_, ?_⟩
    · obtain ⟨d, hd⟩ := nonempty_exists hDne
      intro hemp
      have hm : d ∈ WAYBEL_0.downarrow L D :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hDsub d hd, d, hDsub d hd, hP.1 d (hDsub d hd), hd⟩
      rw [hemp] at hm; exact not_mem_empty _ hm
    · intro x y hxL hyL hxD hyx
      obtain ⟨_, d, hdL, hxd, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp hxD
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hyL, d, hdL, hP.2.1 y x d hyL hxL hdL hyx hxd, hdD⟩
    · intro x y hxL hyL hxD hyD
      obtain ⟨_, d1, hd1L, hxd1, hd1D⟩ := (AXIOMS.sep_iff _ _ _).mp hxD
      obtain ⟨_, d2, hd2L, hyd2, hd2D⟩ := (AXIOMS.sep_iff _ _ _).mp hyD
      obtain ⟨d3, hd3L, hd3D, h13, h23⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
      exact ⟨d3, hd3L, (AXIOMS.sep_iff _ _ _).mpr ⟨hd3L, d3, hd3L, hP.1 d3 hd3L, hd3D⟩,
        hP.2.1 x d1 d3 hxL hd1L hd3L hxd1 h13, hP.2.1 y d2 d3 hyL hd2L hd3L hyd2 h23⟩
  have hexD := upComplete_exSup hP.1 hP.2.2 hup hDsub hDne hDdir
  have hspD := YELLOW_0.def9 hexD
  have h30 : YELLOW_0.sup D L = YELLOW_0.sup (WAYBEL_0.downarrow L D) L ∧
      YELLOW_0.exSupOf (WAYBEL_0.downarrow L D) L :=
    (YELLOW_0.th30 hP.2.2 hspD.1 _).mpr
      ⟨fun c hcL hcDown => by
        obtain ⟨_, d, hdL, hcd, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp hcDown
        exact hP.2.1 c d _ hcL hdL hspD.1 hcd (hspD.2.1 d hdL hdD),
       fun b hbL hbu => hspD.2.2.1 b hbL fun d hdL hdD =>
        hbu d hdL ((AXIOMS.sep_iff _ _ _).mpr ⟨hdL, d, hdL, hP.1 d hdL, hdD⟩)⟩
  exact ⟨hId, h30.1.symm⟩

/-- Mizar `WAYBEL_2:40` (`Th40`): if `sup I1 "/\" sup I2 = sup (I1 "/\" I2)` for all ideals,
    then `sup D1 "/\" sup D2 = sup (D1 "/\" D2)` for all non-empty directed `D1, D2`. -/
theorem th40 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    (hideal : ∀ I1 I2, WAYBEL_0.isIdeal L I1 → WAYBEL_0.isIdeal L I2 →
      LATTICE3.posetMeet L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L I1 I2) L)
    {D1 D2 : TarskiSet.{u}} (hD1sub : D1 ⊆ L.carrier) (hD2sub : D2 ⊆ L.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hD1dir : WAYBEL_0.isDirected L D1) (hD2dir : WAYBEL_0.isDirected L D2) :
    LATTICE3.posetMeet L (YELLOW_0.sup D1 L) (YELLOW_0.sup D2 L) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L D1 D2) L := by
  have ⟨hI1, hs1⟩ := downarrow_ideal_sup hS.2 hup hD1sub hD1ne hD1dir
  have ⟨hI2, hs2⟩ := downarrow_ideal_sup hS.2 hup hD2sub hD2ne hD2dir
  rw [← hs1, ← hs2, hideal _ _ hI1 hI2]
  have hexM := upComplete_exSup hS.2.1 hS.2.2.2 hup
    (YELLOW_4.subsetMeet_sub L D1 D2)
    (YELLOW_4.subsetMeet_nonempty hS.1 hD1sub hD2sub hD1ne hD2ne)
    (YELLOW_4.subsetMeet_directed hS.2.2.1 hS.1 hD1dir hD2dir)
  have hspM := YELLOW_0.def9 hexM
  have h30 : YELLOW_0.sup (YELLOW_4.subsetMeet L D1 D2) L =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2)) L ∧
      YELLOW_0.exSupOf (YELLOW_4.subsetMeet L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2)) L := by
    refine (YELLOW_0.th30 hS.2.2.2 hspM.1 _).mpr ⟨?_, ?_⟩
    · intro c hcL hcM
      obtain ⟨x, y, hxL, hyL, hx1, hy2, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hcM
      obtain ⟨_, d1, hd1L, hxd1, hd1D⟩ := (AXIOMS.sep_iff _ _ _).mp hx1
      obtain ⟨_, d2, hd2L, hyd2, hd2D⟩ := (AXIOMS.sep_iff _ _ _).mp hy2
      have hmd : LATTICE3.posetMeet L d1 d2 ∈ YELLOW_4.subsetMeet L D1 D2 :=
        (YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨d1, d2, hd1L, hd2L, hd1D, hd2D, rfl⟩
      have hle := YELLOW_4.posetMeet_mono hS.2.2.1 hS.1 hxL hyL hd1L hd2L hxd1 hyd2
      exact hS.2.2.1 _ _ _ hcL (meet_mem hS.1 hd1L hd2L) hspM.1 hle
        (hspM.2.1 _ (meet_mem hS.1 hd1L hd2L) hmd)
    · intro b hbL hbu
      apply hspM.2.2.1 b hbL
      intro c hcL hcM
      obtain ⟨d1, d2, hd1L, hd2L, hd1D, hd2D, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hcM
      have h1d : d1 ∈ WAYBEL_0.downarrow L D1 :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hd1L, d1, hd1L, hS.2.1 d1 hd1L, hd1D⟩
      have h2d : d2 ∈ WAYBEL_0.downarrow L D2 :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hd2L, d2, hd2L, hS.2.1 d2 hd2L, hd2D⟩
      exact hbu _ hcL ((YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨d1, d2, hd1L, hd2L, h1d, h2d, rfl⟩)
  exact h30.1.symm

/-- Mizar `WAYBEL_2:41` (`Th41`): if `L` is `satisfying_MC`, then for any eventually-directed
    prenet `N`, `x "/\" sup N = sup ({x} "/\" rng netmap(N, L))`. -/
theorem th41 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hmc : isSatisfyingMC L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    {N : WAYBEL_0.NetStr L.toOneSorted} (hN : WAYBEL_0.isPrenet N)
    (hed : WAYBEL_0.isEventuallyDirected N) :
    LATTICE3.posetMeet L x (supNet N) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (WAYBEL_0.netmap N))) L := by
  have hrngSub : RELAT_1.rng (WAYBEL_0.netmap N) ⊆ L.carrier := fun y hy => by
    obtain ⟨i, hp⟩ := (RELAT_1.rng_iff _ y).mp hy
    exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hp)).2
  have hrngNe : RELAT_1.rng (WAYBEL_0.netmap N) ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨i, hiN⟩ := nonempty_exists hN.2
    intro hemp
    have hm : FUNCT_1.apply N.mapping i ∈ RELAT_1.rng (WAYBEL_0.netmap N) :=
      (RELAT_1.rng_iff _ _).mpr ⟨i, (FUNCT_1.def2 (f := N.mapping) (x := i)).1
        ((fun_dom_eq N.mapping_fn hLne) ▸ hiN)⟩
    rw [hemp] at hm; exact not_mem_empty _ hm
  have hrngDir := th18 hLne hN hed
  exact hmc x (RELAT_1.rng (WAYBEL_0.netmap N)) hx hrngSub hrngNe hrngDir

/-- Mizar `WAYBEL_2:42` (`Th42`): converse of `Th41`: the eventually-directed net condition
    implies `satisfying_MC`. -/
theorem th42 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hnet : ∀ x (N : WAYBEL_0.NetStr L.toOneSorted), x ∈ L.carrier → WAYBEL_0.isPrenet N →
      WAYBEL_0.isEventuallyDirected N →
      LATTICE3.posetMeet L x (supNet N) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (WAYBEL_0.netmap N))) L) :
    isSatisfyingMC L := by
  intro x D hx hDsub hDne hDdir
  have hidFn : FUNCT_2.isFunctionOf (RELAT_1.id D) D L.carrier := by
    have hrel : RELAT_1.isRelation (RELAT_1.id D) := RELAT_1.id_isRelation D
    have hfl : FUNCT_1.isFunctionLike (RELAT_1.id D) := FUNCT_1.id_isFunctionLike D
    have hdom : RELAT_1.dom (RELAT_1.id D) = D := by
      apply TARSKI.extensionality
      intro a
      rw [RELAT_1.dom_iff]
      exact ⟨fun ⟨b, hp⟩ => ((RELAT_1.def10 D a b).mp hp).1,
        fun haD => ⟨a, (RELAT_1.def10 D a a).mpr ⟨haD, rfl⟩⟩⟩
    refine ⟨⟨⟨hrel, hfl⟩, fun p hp => ?_⟩,
      (FUNCT_2.def1 _ _ _).mpr ⟨fun _ => hdom, fun hemp => (hLne hemp).elim⟩⟩
    obtain ⟨a, b, rfl⟩ := hrel p hp
    obtain ⟨haD, rfl⟩ := (RELAT_1.def10 D a b).mp hp
    exact ZFMISC_1.th87.mpr ⟨haD, hDsub a haD⟩
  let N : WAYBEL_0.NetStr L.toOneSorted := {
    toRelStr := YELLOW_0.subrelstr L D
    mapping := RELAT_1.id D
    mapping_fn := hidFn
  }
  have hNp : WAYBEL_0.isPrenet N := th19 hDsub hDne hDdir hidFn
  have hNed : WAYBEL_0.isEventuallyDirected N := th20 hidFn
  have hrng : RELAT_1.rng (RELAT_1.id D) = D := by
    apply TARSKI.extensionality
    intro b
    rw [RELAT_1.rng_iff]
    exact ⟨fun ⟨a, hp⟩ => by obtain ⟨haD, rfl⟩ := (RELAT_1.def10 D a b).mp hp; exact haD,
      fun hbD => ⟨b, (RELAT_1.def10 D b b).mpr ⟨hbD, rfl⟩⟩⟩
  have h := hnet x N hx hNp hNed
  unfold supNet YELLOW_2.relSup at h
  change LATTICE3.posetMeet L x (YELLOW_0.sup (RELAT_1.rng (RELAT_1.id D)) L) =
    YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (RELAT_1.id D))) L at h
  rw [hrng] at h
  exact h

/-- Mizar `WAYBEL_2:43` (`Th43`): if `inf_op L` is directed-sups-preserving, then
    `(sup D1) "/\" (sup D2) = sup (D1 "/\" D2)` for non-empty directed `D1, D2`. -/
theorem th43 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hup : WAYBEL_0.isUpComplete L)
    (hdsp : WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr L L) L (inf_op L))
    {D1 D2 : TarskiSet.{u}} (hD1sub : D1 ⊆ L.carrier) (hD2sub : D2 ⊆ L.carrier)
    (hD1ne : D1 ≠ (∅ : TarskiSet.{u})) (hD2ne : D2 ≠ (∅ : TarskiSet.{u}))
    (hD1dir : WAYBEL_0.isDirected L D1) (hD2dir : WAYBEL_0.isDirected L D2) :
    LATTICE3.posetMeet L (YELLOW_0.sup D1 L) (YELLOW_0.sup D2 L) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L D1 D2) L := by
  let P := ZFMISC_1.product D1 D2
  have hPsub : P ⊆ (YELLOW_3.prodRelStr L L).carrier := fun p hp => by
    obtain ⟨a, b, ha1, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    exact ZFMISC_1.th87.mpr ⟨hD1sub a ha1, hD2sub b hb2⟩
  have hPne : P ≠ (∅ : TarskiSet.{u}) := fun hemp => by
    obtain ⟨a, ha1⟩ := nonempty_exists hD1ne
    obtain ⟨b, hb2⟩ := nonempty_exists hD2ne
    have hm : TARSKI.pair a b ∈ P := ZFMISC_1.th87.mpr ⟨ha1, hb2⟩
    rw [hemp] at hm; exact not_mem_empty _ hm
  have hPdir : WAYBEL_0.isDirected (YELLOW_3.prodRelStr L L) P := by
    intro p q _ _ hp hq
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
    obtain ⟨a3, ha3L, ha3, h1a, h2a⟩ := hD1dir a1 a2 (hD1sub a1 ha1) (hD1sub a2 ha2) ha1 ha2
    obtain ⟨b3, hb3L, hb3, h1b, h2b⟩ := hD2dir b1 b2 (hD2sub b1 hb1) (hD2sub b2 hb2) hb1 hb2
    exact ⟨TARSKI.pair a3 b3, ZFMISC_1.th87.mpr ⟨ha3L, hb3L⟩, ZFMISC_1.th87.mpr ⟨ha3, hb3⟩,
      YELLOW_3.th11.mp ⟨h1a, h1b⟩, YELLOW_3.th11.mp ⟨h2a, h2b⟩⟩
  have hrProd : ORDERS_2.isReflexive (YELLOW_3.prodRelStr L L) := fun p hp => by
    obtain ⟨a, b, haL, hbL, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    exact YELLOW_3.th11.mp ⟨hr a haL, hr b hbL⟩
  have haProd : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr L L) := fun p q hp hq hpq hqp => by
    obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hp
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hq
    have h1 := YELLOW_3.th11.mpr hpq
    have h2 := YELLOW_3.th11.mpr hqp
    rw [ha a1 a2 ha1 ha2 h1.1 h2.1, ha b1 b2 hb1 hb2 h1.2 h2.2]
  have hexP := upComplete_exSup hrProd haProd (reg_prod_up_complete hup hup) hPsub hPne hPdir
  have hpres := (hdsp P hPsub hPne hPdir hexP).2
  have hp1 : XTUPLE_0.proj1 P = D1 := by
    apply TARSKI.extensionality
    intro a
    constructor
    · intro h; obtain ⟨b, hp⟩ := (RELAT_1.dom_iff P a).mp h; exact (ZFMISC_1.th87.mp hp).1
    · intro ha1; obtain ⟨b, hb2⟩ := nonempty_exists hD2ne
      exact (RELAT_1.dom_iff P a).mpr ⟨b, ZFMISC_1.th87.mpr ⟨ha1, hb2⟩⟩
  have hp2 : XTUPLE_0.proj2 P = D2 := by
    apply TARSKI.extensionality
    intro b
    constructor
    · intro h; obtain ⟨a, hp⟩ := (RELAT_1.rng_iff P b).mp h; exact (ZFMISC_1.th87.mp hp).2
    · intro hb2; obtain ⟨a, ha1⟩ := nonempty_exists hD1ne
      exact (RELAT_1.rng_iff P b).mpr ⟨a, ZFMISC_1.th87.mpr ⟨ha1, hb2⟩⟩
  have hsupP := th12 hr ha hup hPsub hPne hPdir
  rw [hp1, hp2] at hsupP
  have hex1 := upComplete_exSup hr ha hup hD1sub hD1ne hD1dir
  have hex2 := upComplete_exSup hr ha hup hD2sub hD2ne hD2dir
  rw [hsupP, inf_op_apply hI (sup_mem hex1) (sup_mem hex2), th32 hI hD1sub hD2sub] at hpres
  exact hpres.symm

/-- Mizar `WAYBEL_2:44` (`Th44`): if `sup D1 "/\" sup D2 = sup (D1 "/\" D2)` for all non-empty
    directed `D1, D2`, then `L` is `satisfying_MC`. -/
theorem th44 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hprod : ∀ D1 D2, D1 ⊆ L.carrier → D2 ⊆ L.carrier →
      D1 ≠ (∅ : TarskiSet.{u}) → D2 ≠ (∅ : TarskiSet.{u}) →
      WAYBEL_0.isDirected L D1 → WAYBEL_0.isDirected L D2 →
      LATTICE3.posetMeet L (YELLOW_0.sup D1 L) (YELLOW_0.sup D2 L) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L D1 D2) L) :
    isSatisfyingMC L := by
  intro x D hx hDsub hDne hDdir
  have hsx : x = YELLOW_0.sup (TARSKI.singleton x) L ∧ YELLOW_0.exSupOf (TARSKI.singleton x) L :=
    (YELLOW_0.th30 ha hx (TARSKI.singleton x)).mpr
      ⟨fun c _ hc => (mem_singleton_iff.mp hc) ▸ hr x hx,
       fun b _ hbu => hbu x hx (mem_singleton_iff.mpr rfl)⟩
  have hp := hprod (TARSKI.singleton x) D (singleton_sub hx) hDsub (singleton_nonempty x) hDne
    (singleton_directed hr hx) hDdir
  rw [← hsx.1] at hp
  exact hp

/-- Mizar `WAYBEL_2:45` (`Th45`): in a `satisfying_MC` with-infima antisymmetric reflexive `RelStr`,
    `x ≤ sup D → x = sup ({x} "/\" D)`. -/
theorem th45 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hmc : isSatisfyingMC L)
    {x D : TarskiSet.{u}} (hx : x ∈ L.carrier) (hDsub : D ⊆ L.carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u})) (hDdir : WAYBEL_0.isDirected L D)
    (hsupm : YELLOW_0.sup D L ∈ L.carrier)
    (hle : ORDERS_2.le L x (YELLOW_0.sup D L)) :
    x = YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L := by
  have hm : x = LATTICE3.posetMeet L x (YELLOW_0.sup D L) :=
    (YELLOW_0.th25 ha hr hI hx hsupm).mpr hle
  exact hm.trans (hmc x D hx hDsub hDne hDdir)

/-- Mizar `WAYBEL_2:46` (`Th46`): in an up-complete semilattice, if
    `∀ x E, x ≤ sup E → x ≤ sup ({x} "/\" E)`, then `inf_op L` is directed-sups-preserving. -/
theorem th46 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hup : WAYBEL_0.isUpComplete L)
    (hcond : ∀ x E, x ∈ L.carrier → E ⊆ L.carrier → E ≠ (∅ : TarskiSet.{u}) →
      WAYBEL_0.isDirected L E → ORDERS_2.le L x (YELLOW_0.sup E L) →
      ORDERS_2.le L x (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) E) L)) :
    WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr L L) L (inf_op L) := by
  have hmc : isSatisfyingMC L := fun x D hx hDsub hDne hDdir =>
    th28 hS hup hcond hDsub hDne hDdir hx
  intro D hDsub hDne hDdir hexD
  have hp1sub : XTUPLE_0.proj1 D ⊆ L.carrier := fun a ha => by
    obtain ⟨b, hp⟩ := (RELAT_1.dom_iff D a).mp ha
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).1
  have hp2sub : XTUPLE_0.proj2 D ⊆ L.carrier := fun b hb => by
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff D b).mp hb
    exact (ZFMISC_1.th87.mp (hDsub _ hp)).2
  have hpne := YELLOW_3.th21 hDsub hDne
  have hpdir := YELLOW_3.th22 hDsub hDdir
  have hex1 := upComplete_exSup hS.2.1 hS.2.2.2 hup hp1sub hpne.1 hpdir.1
  have hex2 := upComplete_exSup hS.2.1 hS.2.2.2 hup hp2sub hpne.2 hpdir.2
  have hImSub : RELAT_1.image (inf_op L) D ⊆ L.carrier := fun y hy => by
    obtain ⟨_, _, _, rfl⟩ := (fun_image_iff (inf_op_isFunctionOf hS.1) hS.1.1).mp hy
    exact fun_apply_mem (inf_op_isFunctionOf hS.1) hS.1.1 (by assumption)
  have hImNe : RELAT_1.image (inf_op L) D ≠ (∅ : TarskiSet.{u}) :=
    reg_image_nonempty hS.1.1 (inf_op_isFunctionOf hS.1) hDsub hDne
  have hImDir : WAYBEL_0.isDirected L (RELAT_1.image (inf_op L) D) := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨p1, hp1C, hp1D, rfl⟩ := (fun_image_iff (inf_op_isFunctionOf hS.1) hS.1.1).mp hy1
    obtain ⟨p2, hp2C, hp2D, rfl⟩ := (fun_image_iff (inf_op_isFunctionOf hS.1) hS.1.1).mp hy2
    obtain ⟨p3, hp3C, hp3D, h13, h23⟩ := hDdir p1 p2 hp1C hp2C hp1D hp2D
    have hmon := reg_inf_op_monotone hS.1 hS.2.2.1
    exact ⟨FUNCT_1.apply (inf_op L) p3,
      fun_apply_mem (inf_op_isFunctionOf hS.1) hS.1.1 hp3C,
      (fun_image_iff (inf_op_isFunctionOf hS.1) hS.1.1).mpr ⟨p3, hp3C, hp3D, rfl⟩,
      hmon p1 p3 hp1C hp3C h13, hmon p2 p3 hp2C hp3C h23⟩
  refine ⟨upComplete_exSup hS.2.1 hS.2.2.2 hup hImSub hImNe hImDir, ?_⟩
  rw [th33 hS hup hDsub hDne hDdir, th12 hS.2.1 hS.2.2.2 hup hDsub hDne hDdir,
    inf_op_apply hS.1 (sup_mem hex1) (sup_mem hex2)]
  -- Show sup (proj1 D / proj2 D) = sup (proj1 D) / sup (proj2 D) using MC twice + Th5, Th6, Th10
  have hstep1 : LATTICE3.posetMeet L (YELLOW_0.sup (XTUPLE_0.proj1 D) L) (YELLOW_0.sup (XTUPLE_0.proj2 D) L) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton (YELLOW_0.sup (XTUPLE_0.proj2 D) L)) (XTUPLE_0.proj1 D)) L := by
    rw [YELLOW_4.posetMeet_comm hS.2.2.2 hS.1 (sup_mem hex1) (sup_mem hex2)]
    exact hmc (YELLOW_0.sup (XTUPLE_0.proj2 D) L) (XTUPLE_0.proj1 D) (sup_mem hex2) hp1sub hpne.1 hpdir.1
  have hsetEq : YELLOW_4.subsetMeet L (TARSKI.singleton (YELLOW_0.sup (XTUPLE_0.proj2 D) L)) (XTUPLE_0.proj1 D) =
      meetSliceSups L D := by
    rw [← th5 hS hDsub hDne hDdir]
    apply TARSKI.extensionality
    intro s
    rw [YELLOW_4.mem_subsetMeet_iff hS.1, AXIOMS.sep_iff]
    constructor
    · rintro ⟨u, x, _, hxL, hu, hxp1, rfl⟩
      rw [mem_singleton_iff.mp hu, YELLOW_4.posetMeet_comm hS.2.2.2 hS.1 (sup_mem hex2) hxL]
      exact ⟨meet_mem hS.1 hxL (sup_mem hex2), x, hxL, hxp1,
        hmc x (XTUPLE_0.proj2 D) hxL hp2sub hpne.2 hpdir.2⟩
    · rintro ⟨_, x, hxL, hxp1, rfl⟩
      rw [← hmc x (XTUPLE_0.proj2 D) hxL hp2sub hpne.2 hpdir.2,
        YELLOW_4.posetMeet_comm hS.2.2.2 hS.1 hxL (sup_mem hex2)]
      exact ⟨YELLOW_0.sup (XTUPLE_0.proj2 D) L, x, sup_mem hex2, hxL, mem_singleton_iff.mpr rfl, hxp1, rfl⟩
  have _ := hexD
  rw [hstep1, hsetEq, th10 hS hup hDsub hDne hDdir, th6 hS hDsub hDne hDdir]

/-- Mizar `WAYBEL_2:47` (`Th47`): in a complete antisymmetric reflexive `RelStr`,
    the net MC condition implies `x "/\" Sup f = sup (x "/\" FinSups f)`. -/
theorem th47 {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hc : LATTICE3.isCompletePoset L)
    (hnet : ∀ x (N : WAYBEL_0.NetStr L.toOneSorted), x ∈ L.carrier → WAYBEL_0.isPrenet N →
      WAYBEL_0.isEventuallyDirected N →
      LATTICE3.posetMeet L x (supNet N) =
        YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (WAYBEL_0.netmap N))) L)
    {x J f : TarskiSet.{u}} (hx : x ∈ L.carrier) (hf : FUNCT_2.isFunctionOf f J L.carrier) :
    LATTICE3.posetMeet L x (YELLOW_2.relSup f L) = supNet (infNet hI.1 x (FinSups hI.1 J f)) := by
  have h26 := th26 hI.1 hr ha hf
    (YELLOW_0.th17 hc ha (RELAT_1.rng f)).1
    (YELLOW_0.th17 hc ha (RELAT_1.rng (WAYBEL_0.netmap (FinSups hI.1 J f)))).1
    (fun y _ => (YELLOW_0.th17 hc ha (RELAT_1.image f y)).1)
  have hmon := reg_FinSups_monotone hI.1 hc ha J f
  have hed : WAYBEL_0.isEventuallyDirected (FinSups hI.1 J f) := fun i hi =>
    ⟨i, hi, fun j hj hij => (AXIOMS.sep_iff _ _ _).mpr
      ⟨fun_apply_mem (FinSups hI.1 J f).mapping_fn hI.1 hj, j, hj, rfl, hmon i j hi hj hij⟩⟩
  rw [h26, hnet x (FinSups hI.1 J f) hx (FinSups_isPrenet hI.1 J f) hed]
  unfold supNet YELLOW_2.relSup
  rw [th23 hI hx (FinSups hI.1 J f)]
  rfl

/-- Mizar `WAYBEL_2:48` (`Th48`): converse of `Th47` in a complete semilattice. -/
theorem th48 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hc : LATTICE3.isCompletePoset L)
    (hfins : ∀ x J f, x ∈ L.carrier → FUNCT_2.isFunctionOf f J L.carrier →
      LATTICE3.posetMeet L x (YELLOW_2.relSup f L) = supNet (infNet hS.1.1 x (FinSups hS.1.1 J f)))
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    {N : WAYBEL_0.NetStr L.toOneSorted} (hN : WAYBEL_0.isPrenet N)
    (hed : WAYBEL_0.isEventuallyDirected N) :
    LATTICE3.posetMeet L x (supNet N) =
      YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (WAYBEL_0.netmap N))) L := by
  have h1 := hfins x N.carrier N.mapping hx N.mapping_fn
  unfold supNet YELLOW_2.relSup at h1 ⊢
  rw [h1, th23 hS.1 hx (FinSups hS.1.1 N.carrier N.mapping)]
  -- Show sup ({x} / rng (FinSups N.mapping)) = sup ({x} / rng N.mapping)
  have hDsub : RELAT_1.rng (WAYBEL_0.netmap N) ⊆ L.carrier := fun y hy => by
    obtain ⟨i, hp⟩ := (RELAT_1.rng_iff _ y).mp hy
    exact (ZFMISC_1.th87.mp (N.mapping_fn.1.2 _ hp)).2
  have hDne : RELAT_1.rng (WAYBEL_0.netmap N) ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨i, hiN⟩ := nonempty_exists hN.2
    intro hemp
    have hm : FUNCT_1.apply N.mapping i ∈ RELAT_1.rng (WAYBEL_0.netmap N) :=
      (RELAT_1.rng_iff _ _).mpr ⟨i, (FUNCT_1.def2 (f := N.mapping) (x := i)).1
        ((fun_dom_eq N.mapping_fn hS.1.1) ▸ hiN)⟩
    rw [hemp] at hm; exact not_mem_empty _ hm
  have hDdir := th18 hS.1.1 hN hed
  have hexR := (YELLOW_0.th17 hc hS.2.2.2 (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng N.mapping))).1
  have hexL := (YELLOW_0.th17 hc hS.2.2.2
    (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (FinSups hS.1.1 N.carrier N.mapping).mapping))).1
  have hspR := YELLOW_0.def9 hexR
  have hspL := YELLOW_0.def9 hexL
  have hsub25 : RELAT_1.rng N.mapping ⊆ RELAT_1.rng (FinSups hS.1.1 N.carrier N.mapping).mapping :=
    th25 hS.1.1 hS.2.1 hS.2.2.2 N.mapping_fn
  have hle1 : ORDERS_2.le L
      (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng N.mapping)) L)
      (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (FinSups hS.1.1 N.carrier N.mapping).mapping)) L) := by
    apply hspR.2.2.1 _ hspL.1
    intro c hcL hcR
    obtain ⟨u, y, _, hyL, hux, hyN, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hcR
    rw [mem_singleton_iff.mp hux] at hcL ⊢
    exact hspL.2.1 _ hcL ((YELLOW_4.mem_subsetMeet_iff hS.1).mpr
      ⟨x, y, hx, hyL, mem_singleton_iff.mpr rfl, hsub25 y hyN, rfl⟩)
  have hle2 : ORDERS_2.le L
      (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (FinSups hS.1.1 N.carrier N.mapping).mapping)) L)
      (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng N.mapping)) L) := by
    apply hspL.2.2.1 _ hspR.1
    intro c hcL hcLset
    obtain ⟨u, y, _, hyL, hux, hyFS, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hS.1).mp hcLset
    rw [mem_singleton_iff.mp hux] at hcL ⊢
    have hyFins : y ∈ WAYBEL_0.finsups L (RELAT_1.rng N.mapping) :=
      th24 hS.1.1 N.mapping_fn (fun a _ => (YELLOW_0.th17 hc hS.2.2.2 _).1) y hyFS
    obtain ⟨Y, hYf, hYD, hexY, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hyFins
    have hbd : ∃ d, d ∈ L.carrier ∧ d ∈ RELAT_1.rng N.mapping ∧ LATTICE3.isSetLEThan L Y d := by
      apply FINSET_1.sch_Finite (A := Y) (P := fun B =>
        B ⊆ RELAT_1.rng N.mapping →
          ∃ d, d ∈ L.carrier ∧ d ∈ RELAT_1.rng N.mapping ∧ LATTICE3.isSetLEThan L B d) hYf
      · intro _
        obtain ⟨d, hd⟩ := nonempty_exists hDne
        exact ⟨d, hDsub d hd, hd, fun _ _ h => (not_mem_empty _ h).elim⟩
      · intro a B _ _ hih hBaD
        have haD : a ∈ RELAT_1.rng N.mapping :=
          hBaD a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
        have hBD : B ⊆ RELAT_1.rng N.mapping :=
          fun z hz => hBaD z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
        obtain ⟨d1, hd1L, hd1D, hleB⟩ := hih hBD
        obtain ⟨d2, hd2L, hd2D, ha2, hd12⟩ := hDdir a d1 (hDsub a haD) hd1L haD hd1D
        refine ⟨d2, hd2L, hd2D, fun z hzL hzU => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hzU with hzB | hza
        · exact hS.2.2.1 z d1 d2 hzL hd1L hd2L (hleB z hzL hzB) hd12
        · rw [mem_singleton_iff.mp hza]; exact ha2
      · exact hYD
    obtain ⟨d, hdL, hdD, hYd⟩ := hbd
    have hsupYd : ORDERS_2.le L (YELLOW_0.sup Y L) d := (YELLOW_0.def9 hexY).2.2.1 d hdL hYd
    have hle_m := YELLOW_4.posetMeet_mono hS.2.2.1 hS.1 hx hyL hx hdL (hS.2.1 x hx) hsupYd
    have hmxd : LATTICE3.posetMeet L x d ∈
        YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng N.mapping) :=
      (YELLOW_4.mem_subsetMeet_iff hS.1).mpr ⟨x, d, hx, hdL, mem_singleton_iff.mpr rfl, hdD, rfl⟩
    exact hS.2.2.1 _ _ _ hcL (meet_mem hS.1 hx hdL) hspR.1 hle_m
      (hspR.2.1 _ (meet_mem hS.1 hx hdL) hmxd)
  exact hS.2.2.2 _ _ hspL.1 hspR.1 hle2 hle1

/-- Mizar `WAYBEL_2:49` (`Th49`): an up-complete `LATTICE` is meet-continuous iff
    `SupMap L` is meet-preserving and join-preserving. -/
theorem th49 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hup : WAYBEL_0.isUpComplete L) :
    isMeetContinuous L ↔
      WAYBEL_0.isMeetPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) ∧
        WAYBEL_0.isJoinPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) := by
  have hSemi : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
  have hSupSemi : WAYBEL_0.isSupSemilattice L := ⟨hL.2.1, hL.2.2⟩
  constructor
  · intro hmc
    refine ⟨th39 hSemi hup (fun I1 I2 hI1 hI2 => ?_), reg_SupMap_join_preserving hSupSemi hup⟩
    have hcond : ∀ x E, x ∈ L.carrier → E ⊆ L.carrier → E ≠ (∅ : TarskiSet.{u}) →
        WAYBEL_0.isDirected L E → ORDERS_2.le L x (YELLOW_0.sup E L) →
        ORDERS_2.le L x (YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) E) L) := by
      intro x E hx hEsub hEne hEdir hle
      have hexE := upComplete_exSup hL.2.2.1 hL.2.2.2.2 hup hEsub hEne hEdir
      rw [← th45 hL.1 hL.2.2.1 hL.2.2.2.2 hmc.2 hx hEsub hEne hEdir (sup_mem hexE) hle]
      exact hL.2.2.1 x hx
    exact th43 hL.1 hL.2.2.1 hL.2.2.2.2 hup (th46 hSemi hup hcond)
      hI1.1 hI2.1 hI1.2.1 hI2.2.1 hI1.2.2.2 hI2.2.2.2
  · rintro ⟨hmp, _⟩
    exact ⟨hup, th44 hL.2.2.1 hL.2.2.2.2 (fun D1 D2 h1 h2 hn1 hn2 hd1 hd2 =>
      th40 hSemi hup (fun I1 I2 hI1 hI2 => th38 hSemi hup hmp hI1 hI2) h1 h2 hn1 hn2 hd1 hd2)⟩

/-- Mizar `WAYBEL_2` registration: `SupMap L` is meet-preserving and join-preserving for
    meet-continuous `LATTICE L`. -/
theorem reg_SupMap_meet_join_preserving {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hmc : isMeetContinuous L) :
    WAYBEL_0.isMeetPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) ∧
      WAYBEL_0.isJoinPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) :=
  (th49 hL hmc.1).mp hmc

/-- Mizar `WAYBEL_2:50` (`Th50`): `L` is meet-continuous iff
    `∀ I1 I2 : Ideal, sup I1 "/\" sup I2 = sup (I1 "/\" I2)`. -/
theorem th50 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hup : WAYBEL_0.isUpComplete L) :
    isMeetContinuous L ↔
      ∀ I1 I2, WAYBEL_0.isIdeal L I1 → WAYBEL_0.isIdeal L I2 →
        LATTICE3.posetMeet L (YELLOW_0.sup I1 L) (YELLOW_0.sup I2 L) =
          YELLOW_0.sup (YELLOW_4.subsetMeet L I1 I2) L := by
  have hSemi : WAYBEL_0.isSemilattice L := ⟨hL.1, hL.2.2⟩
  constructor
  · intro hmc I1 I2 hI1 hI2
    exact th38 hSemi hup ((th49 hL hup).mp hmc).1 hI1 hI2
  · intro hideal
    exact (th49 hL hup).mpr ⟨th39 hSemi hup hideal, reg_SupMap_join_preserving ⟨hL.2.1, hL.2.2⟩ hup⟩

/-- Mizar `WAYBEL_2:51` (`Th51`): `L` is meet-continuous iff
    `∀ D1 D2 : non-empty directed, sup D1 "/\" sup D2 = sup (D1 "/\" D2)`. -/
theorem th51 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hup : WAYBEL_0.isUpComplete L) :
    isMeetContinuous L ↔
      ∀ D1 D2, D1 ⊆ L.carrier → D2 ⊆ L.carrier →
        D1 ≠ (∅ : TarskiSet.{u}) → D2 ≠ (∅ : TarskiSet.{u}) →
        WAYBEL_0.isDirected L D1 → WAYBEL_0.isDirected L D2 →
        LATTICE3.posetMeet L (YELLOW_0.sup D1 L) (YELLOW_0.sup D2 L) =
          YELLOW_0.sup (YELLOW_4.subsetMeet L D1 D2) L := by
  constructor
  · intro hmc D1 D2 h1 h2 hn1 hn2 hd1 hd2
    exact th40 ⟨hL.1, hL.2.2⟩ hup ((th50 hL hup).mp hmc) h1 h2 hn1 hn2 hd1 hd2
  · intro hprod
    exact ⟨hup, th44 hL.2.2.1 hL.2.2.2.2 hprod⟩

/-- Mizar `WAYBEL_2:52` (unlabeled): `L` is meet-continuous iff
    `∀ x D, x ≤ sup D → x = sup ({x} "/\" D)`. -/
theorem th52 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hup : WAYBEL_0.isUpComplete L) :
    isMeetContinuous L ↔
      ∀ x D, x ∈ L.carrier → D ⊆ L.carrier → D ≠ (∅ : TarskiSet.{u}) →
        WAYBEL_0.isDirected L D → ORDERS_2.le L x (YELLOW_0.sup D L) →
        x = YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) L := by
  constructor
  · intro hmc x D hx hDsub hDne hDdir hle
    have hexD := upComplete_exSup hL.2.2.1 hL.2.2.2.2 hup hDsub hDne hDdir
    exact th45 hL.1 hL.2.2.1 hL.2.2.2.2 hmc.2 hx hDsub hDne hDdir (sup_mem hexD) hle
  · intro hcond
    refine ⟨hup, fun x D hx hDsub hDne hDdir =>
      th28 ⟨hL.1, hL.2.2⟩ hup (fun y E hy hEsub hEne hEdir hle => ?_) hDsub hDne hDdir hx⟩
    rw [← hcond y E hy hEsub hEne hEdir hle]
    exact hL.2.2.1 y hy

/-- Mizar `WAYBEL_2:53` (`Th53`): an up-complete semilattice `L` is meet-continuous iff
    `inf_op L` is directed-sups-preserving. -/
theorem th53 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L) (hup : WAYBEL_0.isUpComplete L) :
    isMeetContinuous L ↔
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr L L) L (inf_op L) := by
  constructor
  · intro hmc
    refine th46 hS hup (fun x E hx hEsub hEne hEdir hle => ?_)
    have hexE := upComplete_exSup hS.2.1 hS.2.2.2 hup hEsub hEne hEdir
    rw [← th45 hS.1 hS.2.1 hS.2.2.2 hmc.2 hx hEsub hEne hEdir (sup_mem hexE) hle]
    exact hS.2.1 x hx
  · intro hdsp
    exact ⟨hup, th44 hS.2.1 hS.2.2.2 (fun D1 D2 h1 h2 hn1 hn2 hd1 hd2 =>
      th43 hS.1 hS.2.1 hS.2.2.2 hup hdsp h1 h2 hn1 hn2 hd1 hd2)⟩

/-- Mizar `WAYBEL_2` registration: `inf_op L` is directed-sups-preserving for meet-continuous semilattice. -/
theorem reg_inf_op_directed_sups_preserving {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hmc : isMeetContinuous L) :
    WAYBEL_0.isDirectedSupsPreserving (YELLOW_3.prodRelStr L L) L (inf_op L) :=
  (th53 hS hmc.1).mp hmc

/-- Mizar `WAYBEL_2:54` (`Th54`): an up-complete semilattice is meet-continuous iff
    the eventually-directed prenet condition holds. -/
theorem th54 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L) (hup : WAYBEL_0.isUpComplete L) :
    isMeetContinuous L ↔
      ∀ x (N : WAYBEL_0.NetStr L.toOneSorted), x ∈ L.carrier → WAYBEL_0.isPrenet N →
        WAYBEL_0.isEventuallyDirected N →
        LATTICE3.posetMeet L x (supNet N) =
          YELLOW_0.sup (YELLOW_4.subsetMeet L (TARSKI.singleton x) (RELAT_1.rng (WAYBEL_0.netmap N))) L :=
  ⟨fun hmc _ _ hx hN hed => th41 hS.1.1 hmc.2 hx hN hed,
   fun hnet => ⟨hup, th42 hS.1.1 hnet⟩⟩

/-- Mizar `WAYBEL_2:55` (unlabeled): a complete semilattice is meet-continuous iff
    `x "/\" Sup f = sup (x "/\" FinSups f)` for all `x, J, f`. -/
theorem th55 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L) (hc : LATTICE3.isCompletePoset L) :
    isMeetContinuous L ↔
      ∀ x J f, x ∈ L.carrier → FUNCT_2.isFunctionOf f J L.carrier →
        LATTICE3.posetMeet L x (YELLOW_2.relSup f L) = supNet (infNet hS.1.1 x (FinSups hS.1.1 J f)) := by
  have hup : WAYBEL_0.isUpComplete L := (WAYBEL_0.th75 hS.2.1 hS.2.2.2).mpr
    (fun D _ _ _ => (YELLOW_0.th17 hc hS.2.2.2 D).1)
  constructor
  · intro hmc x J f hx hf
    exact th47 hS.1 hS.2.1 hS.2.2.2 hc (fun y N hy hN hed => th41 hS.1.1 hmc.2 hy hN hed) hx hf
  · intro hfins
    exact (th54 hS hup).mpr (fun _ _ hx hN hed => th48 hS hc hfins hx hN hed)

/-- Mizar `WAYBEL_2:Lm1`: in a meet-continuous semilattice, `x "/\"` is directed-sups-preserving. -/
theorem lm1 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L) (hmc : isMeetContinuous L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isDirectedSupsPreserving L L (WAYBEL_1.meetMap L x) := by
  intro D hDsub hDne hDdir hexD
  have him : RELAT_1.image (WAYBEL_1.meetMap L x) D =
      YELLOW_4.subsetMeet L (TARSKI.singleton x) D := by
    apply TARSKI.extensionality
    intro z
    rw [fun_image_iff (WAYBEL_1.meetMap_isFunctionOf hS.1 hx) hS.1.1,
      YELLOW_4.mem_subsetMeet_iff hS.1]
    constructor
    · rintro ⟨y, hyL, hyD, rfl⟩
      rw [WAYBEL_1.meetMap_apply hS.1 hx hyL]
      exact ⟨x, y, hx, hyL, mem_singleton_iff.mpr rfl, hyD, rfl⟩
    · rintro ⟨u, y, _, hyL, hux, hyD, rfl⟩
      rw [mem_singleton_iff.mp hux]
      exact ⟨y, hyL, hyD, (WAYBEL_1.meetMap_apply hS.1 hx hyL).symm⟩
  refine ⟨him ▸ th1 hS hmc.1 hDsub hDne hDdir hx, ?_⟩
  rw [him, WAYBEL_1.meetMap_apply hS.1 hx (sup_mem hexD)]
  exact (hmc.2 x D hx hDsub hDne hDdir).symm

/-- Mizar `WAYBEL_2` registration: `x "/\"` is directed-sups-preserving. -/
theorem reg_meetMap_directed_sups_preserving {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hmc : isMeetContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isDirectedSupsPreserving L L (WAYBEL_1.meetMap L x) :=
  lm1 hS hmc hx

/-- Mizar `WAYBEL_2:56` (`Th56`): a complete non-empty poset is Heyting iff it is
    meet-continuous and distributive. -/
theorem th56 {H : RelStr.{u}} (hHne : ¬ STRUCT_0.isEmpty H.toOneSorted)
    (hP : ORDERS_2.isPoset H) (hc : LATTICE3.isCompletePoset H) :
    WAYBEL_1.isHeyting H ↔ isMeetContinuous H ∧ WAYBEL_1.isDistributive H := by
  have hI : LATTICE3.withInfima H := ⟨hHne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair a b)).2
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hcL hca hcb => hgr c hcL fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hca) (· ▸ hcb)⟩⟩
  have hS : LATTICE3.withSuprema H := ⟨hHne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hc hP.2.2 (TARSKI.upair a b)).1
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hcL hac hbc => hgr c hcL fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hac) (· ▸ hbc)⟩⟩
  have hL : WAYBEL_0.isLATTICE H := ⟨hI, hS, hP⟩
  have hup : WAYBEL_0.isUpComplete H := (WAYBEL_0.th75 hP.1 hP.2.2).mpr
    (fun D _ _ _ => (YELLOW_0.th17 hc hP.2.2 D).1)
  constructor
  · intro hHeyt
    have hinfd := (WAYBEL_1.th64 hHne hP hc).mp hHeyt.2
    exact ⟨⟨hup, th37 hI hinfd⟩, WAYBEL_1.th66 hHeyt⟩
  · rintro ⟨hmc, hdist⟩
    refine ⟨hL, (WAYBEL_1.th64 hHne hP hc).mpr fun X x hXsub hx => ?_⟩
    -- Use th29 + th15 to prove x / sup X = sup {x / y : y ∈ X}
    have hsetEq : AXIOMS.sep H.carrier (fun z => ∃ y, y ∈ H.carrier ∧ y ∈ X ∧ z = LATTICE3.posetMeet H x y) =
        YELLOW_4.subsetMeet H (TARSKI.singleton x) X := by
      apply TARSKI.extensionality
      intro z
      rw [AXIOMS.sep_iff, YELLOW_4.mem_subsetMeet_iff hI]
      constructor
      · rintro ⟨_, y, hyH, hyX, rfl⟩; exact ⟨x, y, hx, hyH, mem_singleton_iff.mpr rfl, hyX, rfl⟩
      · rintro ⟨u, y, _, hyH, hux, hyX, rfl⟩
        rw [mem_singleton_iff.mp hux]; exact ⟨meet_mem hI hx hyH, y, hyH, hyX, rfl⟩
    rw [hsetEq]
    have hexX := (YELLOW_0.th17 hc hP.2.2 X).1
    have h29 : LATTICE3.posetMeet H x (YELLOW_0.sup X H) =
        YELLOW_0.sup (YELLOW_4.subsetMeet H (TARSKI.singleton x) (WAYBEL_0.finsups H X)) H := by
      -- finsups H X is non-empty (contains ⊥ = sup ∅) and directed!
      have hfsub : WAYBEL_0.finsups H X ⊆ H.carrier := WAYBEL_0.finsups_sub H X
      have hfne : WAYBEL_0.finsups H X ≠ (∅ : TarskiSet.{u}) := fun hemp => by
        have hm : YELLOW_0.sup (∅ : TarskiSet.{u}) H ∈ WAYBEL_0.finsups H X :=
          WAYBEL_0.mem_finsups_iff.mpr ⟨(∅ : TarskiSet.{u}), FINSET_1.empty_isFinite,
            fun _ h => (not_mem_empty _ h).elim, (YELLOW_0.th17 hc hP.2.2 (∅ : TarskiSet.{u})).1, rfl⟩
        rw [hemp] at hm; exact not_mem_empty _ hm
      have hfdir : WAYBEL_0.isDirected H (WAYBEL_0.finsups H X) := by
        intro a b _ _ haF hbF
        obtain ⟨Y1, hY1f, hY1X, hex1, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp haF
        obtain ⟨Y2, hY2f, hY2X, hex2, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hbF
        have hsp1 := YELLOW_0.def9 hex1
        have hsp2 := YELLOW_0.def9 hex2
        have hjm := LATTICE3.posetJoin_spec hS hsp1.1 hsp2.1
        have hsup12 : LATTICE3.posetJoin H (YELLOW_0.sup Y1 H) (YELLOW_0.sup Y2 H) =
            YELLOW_0.sup (Y1 ∪ Y2) H ∧ YELLOW_0.exSupOf (Y1 ∪ Y2) H :=
          (YELLOW_0.th30 hP.2.2 hjm.1 (Y1 ∪ Y2)).mpr
            ⟨fun c hcL hcU => ((XBOOLE_0.def3 _ _ _).mp hcU).elim
              (fun h1 => hP.2.1 c _ _ hcL hsp1.1 hjm.1 (hsp1.2.1 c hcL h1) hjm.2.1)
              (fun h2 => hP.2.1 c _ _ hcL hsp2.1 hjm.1 (hsp2.2.1 c hcL h2) hjm.2.2.1),
             fun c hcL hcu => hjm.2.2.2 c hcL
              (hsp1.2.2.1 c hcL fun d hdL hd1 => hcu d hdL ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hd1)))
              (hsp2.2.2.1 c hcL fun d hdL hd2 => hcu d hdL ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hd2)))⟩
        exact ⟨_, hjm.1, WAYBEL_0.mem_finsups_iff.mpr
          ⟨Y1 ∪ Y2, FINSET_1.union_isFinite hY1f hY2f,
           fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (hY1X z) (hY2X z),
           hsup12.2, hsup12.1⟩, hjm.2.1, hjm.2.2.1⟩
      have hsupeq : YELLOW_0.sup X H = YELLOW_0.sup (WAYBEL_0.finsups H X) H := by
        have hspX := YELLOW_0.def9 hexX
        exact ((YELLOW_0.th30 hP.2.2 hspX.1 (WAYBEL_0.finsups H X)).mpr
          ⟨fun c _ hcF => by
            obtain ⟨Y, _, hYX, hexY, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hcF
            exact (YELLOW_0.def9 hexY).2.2.1 _ hspX.1 (fun d hdL hdY => hspX.2.1 d hdL (hYX d hdY)),
           fun b hbL hbu => hspX.2.2.1 b hbL fun c hcL hcX => by
            have hsc : c = YELLOW_0.sup (TARSKI.singleton c) H ∧ YELLOW_0.exSupOf (TARSKI.singleton c) H :=
              (YELLOW_0.th30 hP.2.2 hcL _).mpr
                ⟨fun d _ hd => (mem_singleton_iff.mp hd) ▸ hP.1 c hcL,
                 fun e _ heu => heu c hcL (mem_singleton_iff.mpr rfl)⟩
            exact hbu c hcL (WAYBEL_0.mem_finsups_iff.mpr
              ⟨TARSKI.singleton c, FINSET_1.singleton_isFinite c, singleton_sub hcX, hsc.2, hsc.1⟩)⟩).1
      rw [hsupeq]
      exact hmc.2 x (WAYBEL_0.finsups H X) hx hfsub hfne hfdir
    rw [h29]
    have hexL := (YELLOW_0.th17 hc hP.2.2 (YELLOW_4.subsetMeet H (TARSKI.singleton x) (WAYBEL_0.finsups H X))).1
    have hexR := (YELLOW_0.th17 hc hP.2.2 (YELLOW_4.subsetMeet H (TARSKI.singleton x) X)).1
    have hspL := YELLOW_0.def9 hexL
    have hspR := YELLOW_0.def9 hexR
    apply hP.2.2 _ _ hspL.1 hspR.1
    · apply hspL.2.2.1 _ hspR.1
      intro c _ hcL
      obtain ⟨u, y, _, _, hux, hyF, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hI).mp hcL
      rw [mem_singleton_iff.mp hux]
      obtain ⟨Y, hYf, hYX, _, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hyF
      rw [← th15 hL hc hdist hx (fun z hz => hXsub z (hYX z hz)) hYf]
      have hexMY := (YELLOW_0.th17 hc hP.2.2 (YELLOW_4.subsetMeet H (TARSKI.singleton x) Y)).1
      apply (YELLOW_0.def9 hexMY).2.2.1 _ hspR.1
      intro d hdL hdMY
      obtain ⟨v, w, _, hwH, hvx, hwY, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hI).mp hdMY
      rw [mem_singleton_iff.mp hvx] at hdL ⊢
      exact hspR.2.1 _ hdL ((YELLOW_4.mem_subsetMeet_iff hI).mpr
        ⟨x, w, hx, hwH, mem_singleton_iff.mpr rfl, hYX w hwY, rfl⟩)
    · apply hspR.2.2.1 _ hspL.1
      intro c hcL hcR
      obtain ⟨u, y, _, hyH, hux, hyX, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hI).mp hcR
      rw [mem_singleton_iff.mp hux] at hcL ⊢
      have hsy : y = YELLOW_0.sup (TARSKI.singleton y) H ∧ YELLOW_0.exSupOf (TARSKI.singleton y) H :=
        (YELLOW_0.th30 hP.2.2 hyH _).mpr
          ⟨fun d _ hd => (mem_singleton_iff.mp hd) ▸ hP.1 y hyH,
           fun e _ heu => heu y hyH (mem_singleton_iff.mpr rfl)⟩
      have hyF : y ∈ WAYBEL_0.finsups H X :=
        WAYBEL_0.mem_finsups_iff.mpr
          ⟨TARSKI.singleton y, FINSET_1.singleton_isFinite y, singleton_sub hyX, hsy.2, hsy.1⟩
      exact hspL.2.1 _ hcL ((YELLOW_4.mem_subsetMeet_iff hI).mpr
        ⟨x, y, hx, hyH, mem_singleton_iff.mpr rfl, hyF, rfl⟩)

/-- Mizar `WAYBEL_2` registration: complete Heyting poset ↔ complete meet-continuous distributive poset. -/
theorem reg_complete_heyting_iff_mc_distributive {H : RelStr.{u}}
    (hHne : ¬ STRUCT_0.isEmpty H.toOneSorted)
    (hP : ORDERS_2.isPoset H) (hc : LATTICE3.isCompletePoset H) :
    WAYBEL_1.isHeyting H ↔ isMeetContinuous H ∧ WAYBEL_1.isDistributive H :=
  th56 hHne hP hc

end WAYBEL_2
