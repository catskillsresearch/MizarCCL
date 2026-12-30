/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/yellow_1.miz.
Authors: Czeslaw Bylinski (Mizar), Lars Warren Ericson (Lean 4).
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
public import MizarCCL.FUNCOP_1
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.STRUCT_0
public import MizarCCL.WELLORD1
public import MizarCCL.WELLORD2
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_2
public import MizarCCL.PRALG_1
public import MizarCCL.YELLOW_0
public import MizarCCL.ORDERS_3

@[expose] public section

universe u

namespace YELLOW_1

theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

/-! ## Boolean Posets and Posets under Inclusion -/

/-- Cluster registration: `LattPOSet L` has suprema and infima. -/
theorem LattPOSet_withSuprema_withInfima {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    LATTICE3.withSuprema (LATTICE3.LattPOSet L) ∧ LATTICE3.withInfima (LATTICE3.LattPOSet L) :=
  LATTICE3.th11 hL

/-- Cluster registration: `LattPOSet L` is upper-bounded when `L` is an upper-bounded lattice. -/
theorem LattPOSet_isUpperBounded {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    YELLOW_0.isUpperBounded (LATTICE3.LattPOSet L) := by
  have htop := LATTICES.Top_spec hUB
  refine ⟨LATTICES.Top L.toJoinSemiLattStr, htop.1, fun b hb _ => ?_⟩
  have hle : LATTICES.le L.toJoinSemiLattStr b (LATTICES.Top L.toJoinSemiLattStr) := by
    change LATTICES.join L.toJoinSemiLattStr b (LATTICES.Top L.toJoinSemiLattStr) =
      LATTICES.Top L.toJoinSemiLattStr
    exact (htop.2 b hb).2
  exact (LATTICE3.th7 hb htop.1).mp hle

/-- Cluster registration: `LattPOSet L` is lower-bounded when `L` is a lower-bounded lattice. -/
theorem LattPOSet_isLowerBounded {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    YELLOW_0.isLowerBounded (LATTICE3.LattPOSet L) := by
  have hbot := LATTICES.Bottom_spec hLB
  refine ⟨LATTICES.Bottom L.toMeetSemiLattStr, hbot.1, fun b hb _ => ?_⟩
  have hle : LATTICES.le L.toJoinSemiLattStr (LATTICES.Bottom L.toMeetSemiLattStr) b := by
    have hm : LATTICES.meet L.toMeetSemiLattStr (LATTICES.Bottom L.toMeetSemiLattStr) b =
        LATTICES.Bottom L.toMeetSemiLattStr := (hbot.2 b hb).1
    have habs := hL.2.2.2.1 (LATTICES.Bottom L.toMeetSemiLattStr) b hbot.1 hb
    change LATTICES.join L.toJoinSemiLattStr (LATTICES.Bottom L.toMeetSemiLattStr) b = b
    rw [← hm]; exact habs
  exact (LATTICE3.th7 hbot.1 hb).mp hle

/-- Cluster registration: `LattPOSet L` is complete when `L` is a complete lattice. -/
theorem LattPOSet_isComplete {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) :
    LATTICE3.isCompletePoset (LATTICE3.LattPOSet L) := by
  intro X
  obtain ⟨p, hp, hless, hleast⟩ := hC X
  refine ⟨p, hp, ?_, ?_⟩
  · intro q hq hqX
    exact (LATTICE3.th7 hq hp).mp (hless q hq hqX)
  · intro b hb hXb
    have hless' : LATTICE3.isSetLessThan L X b := fun q hq hqX =>
      (LATTICE3.th7 hq hb).mpr (hXb q hq hqX)
    exact (LATTICE3.th7 hp hb).mp (hleast b hb hless')

theorem RelIncl_relationOf (X : TarskiSet.{u}) :
    RELSET_1.isRelationOf (WELLORD2.RelIncl X) X X := by
  intro p hp
  obtain ⟨Y, Z, rfl⟩ := WELLORD2.RelIncl_isRelation X p hp
  obtain ⟨hY, hZ, _⟩ := (WELLORD2.RelIncl_char X Y Z).mp hp
  exact ZFMISC_1.th87.mpr ⟨hY, hZ⟩

/-- Mizar `YELLOW_1:def 1`: `InclPoset X`. -/
noncomputable def InclPoset (X : TarskiSet.{u}) : ORDERS_2.RelStr.{u} where
  carrier := X
  InternalRel := WELLORD2.RelIncl X
  internalRel_rel := RelIncl_relationOf X

/-- Mizar `YELLOW_1:1`: carrier and internal relation of `InclPoset X`. -/
theorem th1 (X : TarskiSet.{u}) :
    (InclPoset X).carrier = X ∧ (InclPoset X).InternalRel = WELLORD2.RelIncl X :=
  ⟨rfl, rfl⟩

theorem InclPoset_carrier (X : TarskiSet.{u}) : (InclPoset X).carrier = X := rfl
theorem InclPoset_rel (X : TarskiSet.{u}) : (InclPoset X).InternalRel = WELLORD2.RelIncl X := rfl

theorem InclPoset_le {X x y : TarskiSet.{u}} :
    ORDERS_2.le (InclPoset X) x y ↔ x ∈ X ∧ y ∈ X ∧ x ⊆ y :=
  WELLORD2.RelIncl_char X x y

/-- Cluster registration: `InclPoset X` is reflexive, antisymmetric, and transitive. -/
theorem InclPoset_poset (X : TarskiSet.{u}) : ORDERS_2.isPoset (InclPoset X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact InclPoset_le.mpr ⟨hx, hx, fun _ h => h⟩
  · intro x y z hx hy hz hxy hyz
    obtain ⟨_, _, s1⟩ := InclPoset_le.mp hxy
    obtain ⟨_, _, s2⟩ := InclPoset_le.mp hyz
    exact InclPoset_le.mpr ⟨hx, hz, fun w hw => s2 _ (s1 _ hw)⟩
  · intro x y hx hy hxy hyx
    obtain ⟨_, _, s1⟩ := InclPoset_le.mp hxy
    obtain ⟨_, _, s2⟩ := InclPoset_le.mp hyx
    exact TARSKI.extensionality fun w => ⟨fun hw => s1 _ hw, fun hw => s2 _ hw⟩

/-- Cluster registration: `InclPoset X` is non-empty for non-empty `X`. -/
theorem InclPoset_nonempty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u})) :
    ¬ STRUCT_0.isEmpty (InclPoset X).toOneSorted := hX

/-- Mizar `YELLOW_1:def 2`: `BoolePoset X`. -/
noncomputable def BoolePoset (X : TarskiSet.{u}) : ORDERS_2.RelStr.{u} :=
  LATTICE3.LattPOSet (LATTICE3.BooleLatt X)

theorem BoolePoset_carrier (X : TarskiSet.{u}) :
    (BoolePoset X).carrier = ZFMISC_1.bool X := rfl

/-- Mizar `YELLOW_1:2`: order in `BoolePoset X` is inclusion. -/
theorem th2 {X x y : TarskiSet.{u}}
    (hx : x ∈ (BoolePoset X).carrier) (hy : y ∈ (BoolePoset X).carrier) :
    ORDERS_2.le (BoolePoset X) x y ↔ x ⊆ y := by
  have hx' : x ∈ (LATTICE3.BooleLatt X).carrier := hx
  have hy' : y ∈ (LATTICE3.BooleLatt X).carrier := hy
  have h7 := LATTICE3.th7 (L := LATTICE3.BooleLatt X) hx' hy'
  have h2 := LATTICE3.th2 (X := X) hx' hy'
  exact h7.symm.trans h2

/-- Mizar `YELLOW_1:3`: order in `InclPoset X` is inclusion. -/
theorem th3 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ (InclPoset X).carrier) (hy : y ∈ (InclPoset X).carrier) :
    ORDERS_2.le (InclPoset X) x y ↔ x ⊆ y := by
  rw [InclPoset_le]
  exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩

/-- Mizar `YELLOW_1:4`: `BoolePoset X = InclPoset (bool X)`. -/
theorem th4 (X : TarskiSet.{u}) : BoolePoset X = InclPoset (ZFMISC_1.bool X) := by
  have hrel : (BoolePoset X).InternalRel = WELLORD2.RelIncl (ZFMISC_1.bool X) := by
    apply TARSKI.extensionality
    intro p
    constructor
    · intro hp
      have hsub : (BoolePoset X).InternalRel ⊆
          ZFMISC_1.product (BoolePoset X).carrier (BoolePoset X).carrier :=
        (BoolePoset X).internalRel_rel
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (hsub _ hp)
      have hle : ORDERS_2.le (BoolePoset X) x y := hp
      have := (th2 hx hy).mp hle
      exact (WELLORD2.RelIncl_char _ x y).mpr ⟨hx, hy, this⟩
    · intro hp
      obtain ⟨x, y, rfl⟩ := WELLORD2.RelIncl_isRelation (ZFMISC_1.bool X) p hp
      obtain ⟨hx, hy, hsub⟩ := (WELLORD2.RelIncl_char _ x y).mp hp
      exact (th2 hx hy).mpr hsub
  apply ORDERS_3.encodeRelStr_inj
  unfold ORDERS_3.encodeRelStr
  rw [BoolePoset_carrier, hrel]
  rfl

/-- Cluster registration: `BoolePoset X` is non-empty and a poset. -/
theorem BoolePoset_nonempty_poset (X : TarskiSet.{u}) :
    ¬ STRUCT_0.isEmpty (BoolePoset X).toOneSorted ∧ ORDERS_2.isPoset (BoolePoset X) := by
  rw [th4 X]
  refine ⟨?_, InclPoset_poset _⟩
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 X (∅ : TarskiSet.{u})).mpr (fun _ hx => (not_mem_empty _ hx).elim)
  change ZFMISC_1.bool X = (∅ : TarskiSet.{u}) at h
  rw [h] at h0
  exact not_mem_empty _ h0

/-- Cluster registration: `BoolePoset X` is complete. -/
theorem BoolePoset_complete (X : TarskiSet.{u}) :
    LATTICE3.isCompletePoset (BoolePoset X) := by
  rw [th4 X]
  intro A
  let u := TARSKI.union (A ∩ ZFMISC_1.bool X)
  have hu : u ∈ ZFMISC_1.bool X := by
    refine (ZFMISC_1.def1 X u).mpr fun w hw => ?_
    obtain ⟨Y, hwY, hYA⟩ := (TARSKI.def4 _ w).mp hw
    have hYB : Y ∈ ZFMISC_1.bool X := ((XBOOLE_0.def4 _ _ _).mp hYA).2
    exact (ZFMISC_1.def1 X Y).mp hYB w hwY
  refine ⟨u, hu, ?_, ?_⟩
  · intro q hq hqA
    refine InclPoset_le.mpr ⟨hq, hu, fun w hw => ?_⟩
    exact (TARSKI.def4 _ w).mpr ⟨q, hw, (XBOOLE_0.def4 _ _ _).mpr ⟨hqA, hq⟩⟩
  · intro b hb hAb
    refine InclPoset_le.mpr ⟨hu, hb, fun w hw => ?_⟩
    obtain ⟨Y, hwY, hYA⟩ := (TARSKI.def4 _ w).mp hw
    obtain ⟨hY1, hY2⟩ := (XBOOLE_0.def4 _ _ _).mp hYA
    exact (InclPoset_le.mp (hAb Y hY2 hY1)).2.2 w hwY

theorem InclPoset_rel_eq_restrict {X Y : TarskiSet.{u}} (hY : Y ⊆ ZFMISC_1.bool X) :
    WELLORD2.RelIncl Y = WELLORD1.restrict2 (WELLORD2.RelIncl (ZFMISC_1.bool X)) Y := by
  apply TARSKI.extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨a, b, rfl⟩ := WELLORD2.RelIncl_isRelation Y p hp
    obtain ⟨ha, hb, hsub⟩ := (WELLORD2.RelIncl_char Y a b).mp hp
    refine (XBOOLE_0.def4 _ _ _).mpr ⟨?_, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩
    exact (WELLORD2.RelIncl_char _ a b).mpr ⟨hY _ ha, hY _ hb, hsub⟩
  · intro hp
    obtain ⟨hpR, hpP⟩ := (XBOOLE_0.def4 _ _ _).mp hp
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp hpP
    obtain ⟨_, _, hsub⟩ := (WELLORD2.RelIncl_char _ a b).mp hpR
    exact (WELLORD2.RelIncl_char Y a b).mpr ⟨ha, hb, hsub⟩

/-- Mizar `YELLOW_1:5`: inclusion poset of a subset family is a full substructure of `BoolePoset X`. -/
theorem th5 {X Y : TarskiSet.{u}} (hY : Y ⊆ ZFMISC_1.bool X) :
    YELLOW_0.isSubRelStr (BoolePoset X) (InclPoset Y) ∧
      YELLOW_0.isFull (BoolePoset X) (InclPoset Y) := by
  have hB := th4 X
  constructor
  · constructor
    · change Y ⊆ (BoolePoset X).carrier
      rw [BoolePoset_carrier]
      exact hY
    · change WELLORD2.RelIncl Y ⊆ (BoolePoset X).InternalRel
      rw [hB]
      intro p hp
      rw [InclPoset_rel_eq_restrict hY] at hp
      exact ((XBOOLE_0.def4 _ _ _).mp hp).1
  · change WELLORD2.RelIncl Y = WELLORD1.restrict2 (BoolePoset X).InternalRel Y
    rw [hB]
    exact InclPoset_rel_eq_restrict hY

/-- Mizar `YELLOW_1:6`: in `InclPoset X` with suprema, `x ∪ y ⊆ x ⊔ y`. -/
theorem th6 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (hS : LATTICE3.withSuprema (InclPoset X))
    {x y : TarskiSet.{u}} (hx : x ∈ (InclPoset X).carrier) (hy : y ∈ (InclPoset X).carrier) :
    x ∪ y ⊆ LATTICE3.posetJoin (InclPoset X) x y := by
  have hex := hS.2 x y hx hy
  have hch := hex.choose_spec
  have heq : LATTICE3.posetJoin (InclPoset X) x y = hex.choose := by
    unfold LATTICE3.posetJoin
    rw [dite_eq_left hex]
  rw [heq]
  intro w hw
  rcases (XBOOLE_0.def3 x y w).mp hw with h | h
  · exact (InclPoset_le.mp hch.2.1).2.2 w h
  · exact (InclPoset_le.mp hch.2.2.1).2.2 w h

/-- Mizar `YELLOW_1:7`: in `InclPoset X` with infima, `x ⊓ y ⊆ x ∩ y`. -/
theorem th7 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (hI : LATTICE3.withInfima (InclPoset X))
    {x y : TarskiSet.{u}} (hx : x ∈ (InclPoset X).carrier) (hy : y ∈ (InclPoset X).carrier) :
    LATTICE3.posetMeet (InclPoset X) x y ⊆ x ∩ y := by
  have hex := hI.2 x y hx hy
  have hch := hex.choose_spec
  have heq : LATTICE3.posetMeet (InclPoset X) x y = hex.choose := by
    unfold LATTICE3.posetMeet
    rw [dite_eq_left hex]
  rw [heq]
  intro w hw
  exact (XBOOLE_0.def4 x y w).mpr
    ⟨(InclPoset_le.mp hch.2.1).2.2 w hw, (InclPoset_le.mp hch.2.2.1).2.2 w hw⟩

/-- Least upper bound of a pair whose union belongs to the family. -/
theorem posetJoin_eq_union {X x y : TarskiSet.{u}}
    (hx : x ∈ X) (hy : y ∈ X) (hu : x ∪ y ∈ X) :
    LATTICE3.posetJoin (InclPoset X) x y = x ∪ y := by
  classical
  have hex : ∃ z, z ∈ (InclPoset X).carrier ∧ ORDERS_2.le (InclPoset X) x z ∧
      ORDERS_2.le (InclPoset X) y z ∧
      ∀ c, c ∈ (InclPoset X).carrier → ORDERS_2.le (InclPoset X) x c →
        ORDERS_2.le (InclPoset X) y c → ORDERS_2.le (InclPoset X) z c := by
    refine ⟨x ∪ y, hu, ?_, ?_, ?_⟩
    · exact InclPoset_le.mpr ⟨hx, hu, fun w hw => (XBOOLE_0.def3 x y w).mpr (Or.inl hw)⟩
    · exact InclPoset_le.mpr ⟨hy, hu, fun w hw => (XBOOLE_0.def3 x y w).mpr (Or.inr hw)⟩
    · intro c hc hxc hyc
      have s1 := (InclPoset_le.mp hxc).2.2
      have s2 := (InclPoset_le.mp hyc).2.2
      refine InclPoset_le.mpr ⟨hu, hc, fun w hw => ?_⟩
      rcases (XBOOLE_0.def3 x y w).mp hw with h | h
      · exact s1 _ h
      · exact s2 _ h
  have hch := hex.choose_spec
  unfold LATTICE3.posetJoin
  rw [dite_eq_left hex]
  have hanti := (InclPoset_poset X).2.2
  exact hanti _ _ hch.1 hu
    (hch.2.2.2 _ hu
      (InclPoset_le.mpr ⟨hx, hu, fun w hw => (XBOOLE_0.def3 x y w).mpr (Or.inl hw)⟩)
      (InclPoset_le.mpr ⟨hy, hu, fun w hw => (XBOOLE_0.def3 x y w).mpr (Or.inr hw)⟩))
    (InclPoset_le.mpr ⟨hu, hch.1, fun w hw => by
      rcases (XBOOLE_0.def3 x y w).mp hw with h | h
      · exact (InclPoset_le.mp hch.2.1).2.2 _ h
      · exact (InclPoset_le.mp hch.2.2.1).2.2 _ h⟩)

/-- Mizar `YELLOW_1:8`. -/
theorem th8 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ (InclPoset X).carrier) (hy : y ∈ (InclPoset X).carrier)
    (hu : x ∪ y ∈ X) :
    LATTICE3.posetJoin (InclPoset X) x y = x ∪ y :=
  posetJoin_eq_union hx hy hu

theorem posetMeet_eq_inter {X x y : TarskiSet.{u}}
    (hx : x ∈ X) (hy : y ∈ X) (hi : x ∩ y ∈ X) :
    LATTICE3.posetMeet (InclPoset X) x y = x ∩ y := by
  classical
  have hex : ∃ z, z ∈ (InclPoset X).carrier ∧ ORDERS_2.le (InclPoset X) z x ∧
      ORDERS_2.le (InclPoset X) z y ∧
      ∀ c, c ∈ (InclPoset X).carrier → ORDERS_2.le (InclPoset X) c x →
        ORDERS_2.le (InclPoset X) c y → ORDERS_2.le (InclPoset X) c z := by
    refine ⟨x ∩ y, hi, ?_, ?_, ?_⟩
    · exact InclPoset_le.mpr ⟨hi, hx, fun w hw => ((XBOOLE_0.def4 x y w).mp hw).1⟩
    · exact InclPoset_le.mpr ⟨hi, hy, fun w hw => ((XBOOLE_0.def4 x y w).mp hw).2⟩
    · intro c hc hcx hcy
      refine InclPoset_le.mpr ⟨hc, hi, fun w hw => (XBOOLE_0.def4 x y w).mpr
        ⟨(InclPoset_le.mp hcx).2.2 _ hw, (InclPoset_le.mp hcy).2.2 _ hw⟩⟩
  have hch := hex.choose_spec
  unfold LATTICE3.posetMeet
  rw [dite_eq_left hex]
  exact (InclPoset_poset X).2.2 _ _ hch.1 hi
    (InclPoset_le.mpr ⟨hch.1, hi, fun w hw => (XBOOLE_0.def4 x y w).mpr
      ⟨(InclPoset_le.mp hch.2.1).2.2 _ hw, (InclPoset_le.mp hch.2.2.1).2.2 _ hw⟩⟩)
    (hch.2.2.2 _ hi
      (InclPoset_le.mpr ⟨hi, hx, fun w hw => ((XBOOLE_0.def4 x y w).mp hw).1⟩)
      (InclPoset_le.mpr ⟨hi, hy, fun w hw => ((XBOOLE_0.def4 x y w).mp hw).2⟩))

/-- Mizar `YELLOW_1:9`. -/
theorem th9 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ (InclPoset X).carrier) (hy : y ∈ (InclPoset X).carrier)
    (hi : x ∩ y ∈ X) :
    LATTICE3.posetMeet (InclPoset X) x y = x ∩ y :=
  posetMeet_eq_inter hx hy hi

/-- Mizar `YELLOW_1:10`: if order in `L` coincides with inclusion, then `L.InternalRel = RelIncl L.carrier`. -/
theorem th10 {L : ORDERS_2.RelStr.{u}}
    (h : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → (ORDERS_2.le L x y ↔ x ⊆ y)) :
    L.InternalRel = WELLORD2.RelIncl L.carrier := by
  apply TARSKI.extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (L.internalRel_rel _ hp)
    exact (WELLORD2.RelIncl_char L.carrier x y).mpr ⟨hx, hy, (h x y hx hy).mp hp⟩
  · intro hp
    obtain ⟨x, y, rfl⟩ := WELLORD2.RelIncl_isRelation L.carrier p hp
    obtain ⟨hx, hy, hsub⟩ := (WELLORD2.RelIncl_char L.carrier x y).mp hp
    exact (h x y hx hy).mpr hsub

/-- Mizar `YELLOW_1:11`: a non-empty family closed under binary union yields `withSuprema (InclPoset X)`. -/
theorem th11 {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hU : ∀ x y, x ∈ X → y ∈ X → x ∪ y ∈ X) :
    LATTICE3.withSuprema (InclPoset X) := by
  refine ⟨hX, fun x y hx hy => ?_⟩
  have hu := hU x y hx hy
  refine ⟨x ∪ y, hu,
    InclPoset_le.mpr ⟨hx, hu, fun w hw => (XBOOLE_0.def3 x y w).mpr (Or.inl hw)⟩,
    InclPoset_le.mpr ⟨hy, hu, fun w hw => (XBOOLE_0.def3 x y w).mpr (Or.inr hw)⟩,
    fun z hz hxz hyz => InclPoset_le.mpr ⟨hu, hz, fun w hw => ?_⟩⟩
  rcases (XBOOLE_0.def3 x y w).mp hw with h | h
  · exact (InclPoset_le.mp hxz).2.2 w h
  · exact (InclPoset_le.mp hyz).2.2 w h

/-- Mizar `YELLOW_1:12`: a non-empty family closed under binary intersection yields `withInfima (InclPoset X)`. -/
theorem th12 {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hI : ∀ x y, x ∈ X → y ∈ X → x ∩ y ∈ X) :
    LATTICE3.withInfima (InclPoset X) := by
  refine ⟨hX, fun x y hx hy => ?_⟩
  have hi := hI x y hx hy
  refine ⟨x ∩ y, hi,
    InclPoset_le.mpr ⟨hi, hx, fun w hw => ((XBOOLE_0.def4 x y w).mp hw).1⟩,
    InclPoset_le.mpr ⟨hi, hy, fun w hw => ((XBOOLE_0.def4 x y w).mp hw).2⟩,
    fun z hz hzx hzy => InclPoset_le.mpr ⟨hz, hi, fun w hw =>
      (XBOOLE_0.def4 x y w).mpr ⟨(InclPoset_le.mp hzx).2.2 w hw, (InclPoset_le.mp hzy).2.2 w hw⟩⟩⟩

/-- Mizar `YELLOW_1:13`: if `∅ ∈ X` then `Bottom (InclPoset X) = ∅`. -/
theorem th13 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (h0 : (∅ : TarskiSet.{u}) ∈ X) :
    YELLOW_0.Bottom (InclPoset X) = (∅ : TarskiSet.{u}) := by
  have hlb : YELLOW_0.isLowerBounded (InclPoset X) :=
    ⟨∅, h0, fun b hb _ => InclPoset_le.mpr ⟨h0, hb, fun _ hw => (not_mem_empty _ hw).elim⟩⟩
  have hbot_mem : YELLOW_0.Bottom (InclPoset X) ∈ X :=
    (YELLOW_0.def9 (YELLOW_0.th42 hlb (InclPoset_poset X).2.2).1).1
  exact (InclPoset_poset X).2.2 _ _ hbot_mem h0
    (YELLOW_0.th44 hlb (InclPoset_poset X).2.2 h0)
    (InclPoset_le.mpr ⟨h0, hbot_mem, fun _ hw => (not_mem_empty _ hw).elim⟩)

/-- Mizar `YELLOW_1:14`: if `⋃ X ∈ X` then `Top (InclPoset X) = ⋃ X`. -/
theorem th14 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (hU : TARSKI.union X ∈ X) :
    YELLOW_0.Top (InclPoset X) = TARSKI.union X := by
  have hub : YELLOW_0.isUpperBounded (InclPoset X) :=
    ⟨TARSKI.union X, hU, fun b hb _ =>
      InclPoset_le.mpr ⟨hb, hU, fun w hw => (TARSKI.def4 X w).mpr ⟨b, hw, hb⟩⟩⟩
  have htop_mem : YELLOW_0.Top (InclPoset X) ∈ X :=
    (YELLOW_0.def10 (YELLOW_0.th43 hub (InclPoset_poset X).2.2).1).1
  exact (InclPoset_poset X).2.2 _ _ htop_mem hU
    (InclPoset_le.mpr ⟨htop_mem, hU, fun w hw => (TARSKI.def4 X w).mpr ⟨_, hw, htop_mem⟩⟩)
    (YELLOW_0.th45 hub (InclPoset_poset X).2.2 hU)

/-- Mizar `YELLOW_1:15`: if `InclPoset X` is upper-bounded then `⋃ X ∈ X`. -/
theorem th15 {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (hub : YELLOW_0.isUpperBounded (InclPoset X)) :
    TARSKI.union X ∈ X := by
  obtain ⟨x, hx, hbx⟩ := hub
  have heq : x = TARSKI.union X := by
    apply TARSKI.extensionality
    intro w
    constructor
    · intro hw
      exact (TARSKI.def4 X w).mpr ⟨x, hw, hx⟩
    · intro hw
      obtain ⟨Y, hwY, hYX⟩ := (TARSKI.def4 X w).mp hw
      exact (InclPoset_le.mp (hbx Y hYX hYX)).2.2 w hwY
  rw [← heq]
  exact hx

/-- Mizar `YELLOW_1:16`: if `InclPoset X` is lower-bounded then `⋂ X ∈ X`. -/
theorem th16 {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hlb : YELLOW_0.isLowerBounded (InclPoset X)) :
    SETFAM_1.meet X ∈ X := by
  obtain ⟨x, hx, hxb⟩ := hlb
  have heq : x = SETFAM_1.meet X := by
    apply TARSKI.extensionality
    intro w
    constructor
    · intro hw
      exact (SETFAM_1.def1 hX).mpr fun Y hYX => (InclPoset_le.mp (hxb Y hYX hYX)).2.2 w hw
    · intro hw
      exact (SETFAM_1.def1 hX).mp hw x hx
  rw [← heq]
  exact hx

/-- Mizar `YELLOW_1:Lm1`. -/
theorem lm1 {X x y : TarskiSet.{u}}
    (hx : x ∈ (BoolePoset X).carrier) (hy : y ∈ (BoolePoset X).carrier) :
    x ∩ y ∈ ZFMISC_1.bool X ∧ x ∪ y ∈ ZFMISC_1.bool X := by
  have sx := (ZFMISC_1.def1 X x).mp hx
  have sy := (ZFMISC_1.def1 X y).mp hy
  refine ⟨(ZFMISC_1.def1 X _).mpr fun w hw => sx w ((XBOOLE_0.def4 x y w).mp hw).1,
    (ZFMISC_1.def1 X _).mpr fun w hw => ?_⟩
  rcases (XBOOLE_0.def3 x y w).mp hw with h | h
  · exact sx w h
  · exact sy w h

/-- Mizar `YELLOW_1:17`: join and meet in `BoolePoset X` are union and intersection. -/
theorem th17 {X x y : TarskiSet.{u}}
    (hx : x ∈ (BoolePoset X).carrier) (hy : y ∈ (BoolePoset X).carrier) :
    LATTICE3.posetJoin (BoolePoset X) x y = x ∪ y ∧
      LATTICE3.posetMeet (BoolePoset X) x y = x ∩ y := by
  have h1 := lm1 hx hy
  rw [th4 X]
  exact ⟨posetJoin_eq_union hx hy h1.2, posetMeet_eq_inter hx hy h1.1⟩

/-- Mizar `YELLOW_1:18`: `Bottom (BoolePoset X) = ∅`. -/
theorem th18 (X : TarskiSet.{u}) :
    YELLOW_0.Bottom (BoolePoset X) = (∅ : TarskiSet.{u}) := by
  rw [th4 X]
  have h0 : (∅ : TarskiSet.{u}) ∈ ZFMISC_1.bool X :=
    (ZFMISC_1.def1 X _).mpr fun _ hw => (not_mem_empty _ hw).elim
  have hne : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := fun h => by
    rw [h] at h0; exact not_mem_empty _ h0
  exact th13 hne h0

/-- Mizar `YELLOW_1:19`: `Top (BoolePoset X) = X`. -/
theorem th19 (X : TarskiSet.{u}) :
    YELLOW_0.Top (BoolePoset X) = X := by
  rw [th4 X]
  have hX : X ∈ ZFMISC_1.bool X := (ZFMISC_1.def1 X X).mpr fun _ h => h
  have hU : TARSKI.union (ZFMISC_1.bool X) = X := by
    apply TARSKI.extensionality
    intro w
    constructor
    · intro hw
      obtain ⟨Y, hwY, hYB⟩ := (TARSKI.def4 _ w).mp hw
      exact (ZFMISC_1.def1 X Y).mp hYB w hwY
    · intro hw
      exact (TARSKI.def4 _ w).mpr ⟨X, hw, hX⟩
  have hne : ZFMISC_1.bool X ≠ (∅ : TarskiSet.{u}) := fun h => by
    rw [h] at hX; exact not_mem_empty _ hX
  exact (th14 hne (hU.symm ▸ hX)).trans hU

/-- Mizar `YELLOW_1:20`: for non-empty `Y ⊆ BoolePoset X`, `inf Y = meet Y`. -/
theorem th20 {X Y : TarskiSet.{u}} (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hY : Y ⊆ (BoolePoset X).carrier) :
    YELLOW_0.inf Y (BoolePoset X) = SETFAM_1.meet Y := by
  obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hYne
  have hm_mem : SETFAM_1.meet Y ∈ (BoolePoset X).carrier := by
    refine (ZFMISC_1.def1 X _).mpr fun w hw => ?_
    have hwy0 : w ∈ y0 := (SETFAM_1.def1 hYne).mp hw y0 hy0
    exact (ZFMISC_1.def1 X y0).mp (hY y0 hy0) w hwy0
  have hpos := (BoolePoset_nonempty_poset X).2
  have hex : YELLOW_0.exInfOf Y (BoolePoset X) :=
    YELLOW_0.th17 (BoolePoset_complete X) hpos.2.2 Y |>.2
  have hspec := YELLOW_0.def10 hex
  have hinf_mem : YELLOW_0.inf Y (BoolePoset X) ∈ (BoolePoset X).carrier := hspec.1
  have hlb : LATTICE3.isLEThan (BoolePoset X) (SETFAM_1.meet Y) Y := by
    intro b hb hbY
    exact (th2 hm_mem hb).mpr fun w hw => (SETFAM_1.def1 hYne).mp hw b hbY
  have hle1 : ORDERS_2.le (BoolePoset X) (SETFAM_1.meet Y) (YELLOW_0.inf Y (BoolePoset X)) :=
    hspec.2.2.1 _ hm_mem hlb
  have hle2 : ORDERS_2.le (BoolePoset X) (YELLOW_0.inf Y (BoolePoset X)) (SETFAM_1.meet Y) := by
    refine (th2 hinf_mem hm_mem).mpr fun w hw => ?_
    exact (SETFAM_1.def1 hYne).mpr fun b hbY =>
      (th2 hinf_mem (hY b hbY)).mp (hspec.2.1 b (hY b hbY) hbY) w hw
  exact hpos.2.2 _ _ hinf_mem hm_mem hle2 hle1

/-- Mizar `YELLOW_1:21`: for `Y ⊆ BoolePoset X`, `sup Y = ⋃ Y`. -/
theorem th21 {X Y : TarskiSet.{u}} (hY : Y ⊆ (BoolePoset X).carrier) :
    YELLOW_0.sup Y (BoolePoset X) = TARSKI.union Y := by
  have hu_mem : TARSKI.union Y ∈ (BoolePoset X).carrier := by
    refine (ZFMISC_1.def1 X _).mpr fun w hw => ?_
    obtain ⟨b, hwb, hbY⟩ := (TARSKI.def4 Y w).mp hw
    exact (ZFMISC_1.def1 X b).mp (hY b hbY) w hwb
  have hpos := (BoolePoset_nonempty_poset X).2
  have hex : YELLOW_0.exSupOf Y (BoolePoset X) :=
    (YELLOW_0.th17 (BoolePoset_complete X) hpos.2.2 Y).1
  have hspec := YELLOW_0.def9 hex
  have hsup_mem : YELLOW_0.sup Y (BoolePoset X) ∈ (BoolePoset X).carrier := hspec.1
  have hub : LATTICE3.isSetLEThan (BoolePoset X) Y (TARSKI.union Y) := by
    intro b hb hbY
    exact (th2 hb hu_mem).mpr fun w hw => (TARSKI.def4 Y w).mpr ⟨b, hw, hbY⟩
  have hle1 : ORDERS_2.le (BoolePoset X) (YELLOW_0.sup Y (BoolePoset X)) (TARSKI.union Y) :=
    hspec.2.2.1 _ hu_mem hub
  have hle2 : ORDERS_2.le (BoolePoset X) (TARSKI.union Y) (YELLOW_0.sup Y (BoolePoset X)) := by
    refine (th2 hu_mem hsup_mem).mpr fun w hw => ?_
    obtain ⟨b, hwb, hbY⟩ := (TARSKI.def4 Y w).mp hw
    exact (th2 (hY b hbY) hsup_mem).mp (hspec.2.1 b (hY b hbY) hbY) w hwb
  exact hpos.2.2 _ _ hsup_mem hu_mem hle1 hle2

/-- Mizar `YELLOW_1:22`: in `InclPoset T.topology`, `sup X = ⋃ X`. -/
theorem th22 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (_hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {X : TarskiSet.{u}} (hX : X ⊆ (InclPoset T.topology).carrier) :
    YELLOW_0.sup X (InclPoset T.topology) = TARSKI.union X := by
  have hu_mem : TARSKI.union X ∈ T.topology :=
    hT.2.1 X (fun Y hYX => T.topology_family _ (hX Y hYX)) hX
  have hub : LATTICE3.isSetLEThan (InclPoset T.topology) X (TARSKI.union X) := fun b hb hbX =>
    InclPoset_le.mpr ⟨hb, hu_mem, fun w hw => (TARSKI.def4 X w).mpr ⟨b, hw, hbX⟩⟩
  have hleast : ∀ c, c ∈ (InclPoset T.topology).carrier →
      LATTICE3.isSetLEThan (InclPoset T.topology) X c →
      ORDERS_2.le (InclPoset T.topology) (TARSKI.union X) c := fun c hc hXc =>
    InclPoset_le.mpr ⟨hu_mem, hc, fun w hw => by
      obtain ⟨b, hwb, hbX⟩ := (TARSKI.def4 X w).mp hw
      exact (InclPoset_le.mp (hXc b (hX b hbX) hbX)).2.2 w hwb⟩
  have hex : YELLOW_0.exSupOf X (InclPoset T.topology) :=
    ⟨TARSKI.union X, hu_mem, hub, hleast,
      fun c hc h1 h2 => (InclPoset_poset T.topology).2.2 _ _ hc hu_mem
        (h2 _ hu_mem hub) (hleast c hc h1)⟩
  have hspec := YELLOW_0.def9 hex
  exact (InclPoset_poset T.topology).2.2 _ _ hspec.1 hu_mem
    (hspec.2.2.1 _ hu_mem hub) (hleast _ hspec.1 hspec.2.1)

/-- Mizar `YELLOW_1:23`: `Bottom (InclPoset T.topology) = ∅`. -/
theorem th23 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (_hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) :
    YELLOW_0.Bottom (InclPoset T.topology) = (∅ : TarskiSet.{u}) := by
  have h0 : (∅ : TarskiSet.{u}) ∈ T.topology := PRE_TOPC.th1 hT
  have hne : T.topology ≠ (∅ : TarskiSet.{u}) := fun h => by
    rw [h] at h0; exact not_mem_empty _ h0
  exact th13 hne h0

/-- Mizar `YELLOW_1:Lm2`: `InclPoset T.topology` is lower-bounded. -/
theorem lm2 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (_hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) :
    YELLOW_0.isLowerBounded (InclPoset T.topology) := by
  have h0 : (∅ : TarskiSet.{u}) ∈ T.topology := PRE_TOPC.th1 hT
  exact ⟨∅, h0, fun b hb _ => InclPoset_le.mpr ⟨h0, hb, fun _ hw => (not_mem_empty _ hw).elim⟩⟩

/-- Mizar `YELLOW_1:24`: `Top (InclPoset T.topology) = T.carrier`. -/
theorem th24 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (_hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) :
    YELLOW_0.Top (InclPoset T.topology) = T.carrier := by
  have hC : T.carrier ∈ T.topology := hT.1
  have hU : TARSKI.union T.topology = T.carrier := by
    apply TARSKI.extensionality
    intro w
    constructor
    · intro hw
      obtain ⟨Y, hwY, hYT⟩ := (TARSKI.def4 T.topology w).mp hw
      exact (ZFMISC_1.def1 T.carrier Y).mp (T.topology_family Y hYT) w hwY
    · intro hw
      exact (TARSKI.def4 T.topology w).mpr ⟨T.carrier, hw, hC⟩
  have hne : T.topology ≠ (∅ : TarskiSet.{u}) := fun h => by
    rw [h] at hC; exact not_mem_empty _ hC
  rw [← hU]
  exact th14 hne (hU.symm ▸ hC)

/-- Mizar `YELLOW_1:Lm3`: `InclPoset T.topology` is complete. -/
theorem lm3 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (_hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) :
    LATTICE3.isCompletePoset (InclPoset T.topology) := by
  intro X
  let X' := X ∩ T.topology
  have hX' : X' ⊆ T.topology := fun Y hY => ((XBOOLE_0.def4 _ _ _).mp hY).2
  have hu : TARSKI.union X' ∈ T.topology :=
    hT.2.1 X' (fun Y hY => T.topology_family Y (hX' Y hY)) hX'
  refine ⟨TARSKI.union X', hu, ?_, ?_⟩
  · intro q hq hqX
    exact InclPoset_le.mpr ⟨hq, hu, fun w hw =>
      (TARSKI.def4 X' w).mpr ⟨q, hw, (XBOOLE_0.def4 _ _ _).mpr ⟨hqX, hq⟩⟩⟩
  · intro b hb hXb
    refine InclPoset_le.mpr ⟨hu, hb, fun w hw => ?_⟩
    obtain ⟨Y, hwY, hYX'⟩ := (TARSKI.def4 X' w).mp hw
    obtain ⟨hYX, hYT⟩ := (XBOOLE_0.def4 _ _ _).mp hYX'
    exact (InclPoset_le.mp (hXb Y hYT hYX)).2.2 w hwY

/-- Mizar `YELLOW_1:Lm4`: `InclPoset T.topology` is non-trivial for non-empty `T`. -/
theorem lm4 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) :
    ¬ STRUCT_0.isTrivial (InclPoset T.topology).toOneSorted := by
  intro htriv
  have h0 : (∅ : TarskiSet.{u}) ∈ T.topology := PRE_TOPC.th1 hT
  have hC : T.carrier ∈ T.topology := hT.1
  have heq : (∅ : TarskiSet.{u}) = T.carrier := htriv ∅ T.carrier h0 hC
  exact hTne heq.symm

/-- Cluster registration: `InclPoset T.topology` is complete and non-trivial. -/
theorem topInclPoset_complete_nonTrivial {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) :
    LATTICE3.isCompletePoset (InclPoset T.topology) ∧
      ¬ STRUCT_0.isTrivial (InclPoset T.topology).toOneSorted :=
  ⟨lm3 hT hTne, lm4 hT hTne⟩

/-- Mizar `YELLOW_1:25`: `F` is an open family of `T` iff `F ⊆ (InclPoset T.topology).carrier`. -/
theorem th25 {T : PRE_TOPC.TopStruct.{u}} (_hT : PRE_TOPC.isTopSpace T)
    {F : TarskiSet.{u}} (_hF : SETFAM_1.isSubsetFamily F T.carrier) :
    TOPS_2.isOpenFamily T F ↔ F ⊆ (InclPoset T.topology).carrier := by
  constructor
  · intro hopen P hPF
    exact hopen P hPF
  · intro hsub P hPF
    exact hsub P hPF

/-! ## Products of Relational Structures -/

/-- Mizar `YELLOW_1:def 3`: `R is RelStr-yielding`. -/
def isRelStrYielding (R : TarskiSet.{u}) : Prop :=
  ∀ v, v ∈ RELAT_1.rng R → ∃ P : ORDERS_2.RelStr.{u}, v = ORDERS_3.encodeRelStr P

/-- Cluster registration: a `RelStr`-yielding function is `1-sorted-yielding`. -/
theorem isRelStrYielding_to_isOneSortedYielding {f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hr : isRelStrYielding f) :
    PRALG_1.isOneSortedYielding f := by
  intro x hx
  have hv : FUNCT_1.apply f x ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hf.2).mpr ⟨x, hx, rfl⟩
  obtain ⟨P, hP⟩ := hr _ hv
  exact ⟨P.toOneSorted, P.InternalRel, hP⟩

/-- Existence registration: for any set `I`, there exists a `RelStr`-yielding `ManySortedSet of I`. -/
theorem isRelStrYielding_manySorted_exists (I : TarskiSet.{u}) :
    ∃ A : TarskiSet.{u}, PBOOLE.isManySortedSet I A ∧ isRelStrYielding A := by
  let R0 : ORDERS_2.RelStr.{u} := InclPoset (∅ : TarskiSet.{u})
  refine ⟨FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr R0),
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩, fun v hv => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hv
  have hxI : x ∈ I := (FUNCOP_1.th13 I _).1 ▸ hx
  exact ⟨R0, FUNCOP_1.th7 hxI⟩

/-- Redefinition: `A.j` for `j ∈ J` is an encoded `RelStr`. -/
theorem relStrYielding_apply {I A j : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hr : isRelStrYielding A) (hj : j ∈ I) :
    ∃ R : ORDERS_2.RelStr.{u}, FUNCT_1.apply A j = ORDERS_3.encodeRelStr R :=
  hr _ ((FUNCT_1.def3 hA.1.2).mpr ⟨j, hA.2.symm ▸ hj, rfl⟩)

/-- Pointwise order predicate on `CARD_3.product (PRALG_1.Carrier I J)`. -/
def productLePred (I J : TarskiSet.{u}) (p : TarskiSet.{u}) : Prop :=
  ∃ f g, p = TARSKI.pair f g ∧ FUNCT_1.isFunction f ∧ FUNCT_1.isFunction g ∧
    ∀ i, i ∈ I → ∃ R : ORDERS_2.RelStr.{u},
      FUNCT_1.apply J i = ORDERS_3.encodeRelStr R ∧
      FUNCT_1.apply f i ∈ R.carrier ∧ FUNCT_1.apply g i ∈ R.carrier ∧
      ORDERS_2.le R (FUNCT_1.apply f i) (FUNCT_1.apply g i)

/-- Mizar `YELLOW_1:def 4`: `product J`, the product of a family of relational structures. -/
noncomputable def product (I J : TarskiSet.{u}) : ORDERS_2.RelStr.{u} where
  carrier := CARD_3.product (PRALG_1.Carrier I J)
  InternalRel :=
    AXIOMS.sep
      (ZFMISC_1.product (CARD_3.product (PRALG_1.Carrier I J))
        (CARD_3.product (PRALG_1.Carrier I J)))
      (productLePred I J)
  internalRel_rel := fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1

theorem product_carrier (I J : TarskiSet.{u}) :
    (product I J).carrier = CARD_3.product (PRALG_1.Carrier I J) := rfl

/-- Characterization of order in `product I J` (Mizar `YELLOW_1:def 4`). -/
theorem def4 {I J x y : TarskiSet.{u}}
    (hx : x ∈ CARD_3.product (PRALG_1.Carrier I J))
    (hy : y ∈ CARD_3.product (PRALG_1.Carrier I J)) :
    ORDERS_2.le (product I J) x y ↔
      ∃ f g, FUNCT_1.isFunction f ∧ FUNCT_1.isFunction g ∧ f = x ∧ g = y ∧
        ∀ i, i ∈ I → ∃ R : ORDERS_2.RelStr.{u},
          FUNCT_1.apply J i = ORDERS_3.encodeRelStr R ∧
          FUNCT_1.apply f i ∈ R.carrier ∧ FUNCT_1.apply g i ∈ R.carrier ∧
          ORDERS_2.le R (FUNCT_1.apply f i) (FUNCT_1.apply g i) := by
  change TARSKI.pair x y ∈ (product I J).InternalRel ↔ _
  unfold product
  simp only [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, f, g, hp, hf, hg, hall⟩
    obtain ⟨h1, h2⟩ := XTUPLE_0.th1 hp
    exact ⟨f, g, hf, hg, h1.symm, h2.symm, hall⟩
  · rintro ⟨f, g, hf, hg, hfeq, hgeq, hall⟩
    exact ⟨ZFMISC_1.th87.mpr ⟨hx, hy⟩, f, g, by rw [hfeq, hgeq], hf, hg, hall⟩

/-- Uniqueness of `product I J` (Mizar `YELLOW_1:def 4`). -/
theorem product_uniq {I J : TarskiSet.{u}} {P : ORDERS_2.RelStr.{u}}
    (hC : P.carrier = CARD_3.product (PRALG_1.Carrier I J))
    (hL : ∀ x y, x ∈ CARD_3.product (PRALG_1.Carrier I J) →
      y ∈ CARD_3.product (PRALG_1.Carrier I J) →
      (ORDERS_2.le P x y ↔
        ∃ f g, FUNCT_1.isFunction f ∧ FUNCT_1.isFunction g ∧ f = x ∧ g = y ∧
          ∀ i, i ∈ I → ∃ R : ORDERS_2.RelStr.{u},
            FUNCT_1.apply J i = ORDERS_3.encodeRelStr R ∧
            FUNCT_1.apply f i ∈ R.carrier ∧ FUNCT_1.apply g i ∈ R.carrier ∧
            ORDERS_2.le R (FUNCT_1.apply f i) (FUNCT_1.apply g i))) :
    P = product I J := by
  have hrel : P.InternalRel = (product I J).InternalRel := by
    apply TARSKI.extensionality
    intro p
    constructor
    · intro hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp (P.internalRel_rel _ hp)
      rw [hC] at hx hy
      exact (def4 hx hy).mpr ((hL x y hx hy).mp hp)
    · intro hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ((product I J).internalRel_rel _ hp)
      exact (hL x y hx hy).mpr ((def4 hx hy).mp hp)
  apply ORDERS_3.encodeRelStr_inj
  unfold ORDERS_3.encodeRelStr
  rw [hC, hrel]
  rfl

/-- Cluster registration: `X --> encodeRelStr L` is `RelStr`-yielding. -/
theorem mapsTo_isRelStrYielding (X : TarskiSet.{u}) (L : ORDERS_2.RelStr.{u}) :
    isRelStrYielding (FUNCOP_1.mapsTo X (ORDERS_3.encodeRelStr L)) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X _).2).mp hv
  have hxX : x ∈ X := (FUNCOP_1.th13 X _).1 ▸ hx
  exact ⟨L, FUNCOP_1.th7 hxX⟩

/-- Mizar `YELLOW_1:def 5`: `T |^ I`, the power relational structure `product (I --> T)`. -/
noncomputable def powerRelStr (I : TarskiSet.{u}) (T : ORDERS_2.RelStr.{u}) : ORDERS_2.RelStr.{u} :=
  product I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr T))

/-- Helper: `Carrier (I --> encodeRelStr T) = I --> T.carrier`. -/
theorem Carrier_mapsTo (I : TarskiSet.{u}) (T : ORDERS_2.RelStr.{u}) :
    PRALG_1.Carrier I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr T)) =
      FUNCOP_1.mapsTo I T.carrier := by
  have hJ : PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr T)) :=
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have h1s : PRALG_1.isOneSortedYielding (FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr T)) :=
    isRelStrYielding_to_isOneSortedYielding hJ.1 (mapsTo_isRelStrYielding I T)
  have hd13 := PRALG_1.def13 hJ h1s
  refine FUNCT_1.th2 hd13.1.1 (FUNCOP_1.mapsTo_isFunction I T.carrier)
    (hd13.1.2.trans (FUNCOP_1.th13 I T.carrier).1.symm) fun j hj => ?_
  have hjI : j ∈ I := hd13.1.2 ▸ hj
  obtain ⟨R, tag, hpair, hcarr⟩ := hd13.2 j hjI
  rw [FUNCOP_1.th7 hjI] at hpair
  have hR : R.carrier = T.carrier := (XTUPLE_0.th1 hpair).1.symm
  rw [hcarr, hR, FUNCOP_1.th7 hjI]

/-- Helper: singleton relational structure `⟨{∅}, id {∅}⟩`. -/
noncomputable def emptyProdRelStr : ORDERS_2.RelStr.{u} where
  carrier := TARSKI.singleton (∅ : TarskiSet.{u})
  InternalRel := RELAT_1.id (TARSKI.singleton (∅ : TarskiSet.{u}))
  internalRel_rel := ORDERS_3.id_relationOf (TARSKI.singleton (∅ : TarskiSet.{u}))

/-- Mizar `YELLOW_1:26`: `product J = ⟨{∅}, id {∅}⟩` for `J` indexed by `∅`. -/
theorem th26 {J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet (∅ : TarskiSet.{u}) J)
    (hr : isRelStrYielding J) :
    product (∅ : TarskiSet.{u}) J = emptyProdRelStr := by
  have h1s := isRelStrYielding_to_isOneSortedYielding hJ.1 hr
  have hd13 := PRALG_1.def13 hJ h1s
  have hC_empty : PRALG_1.Carrier (∅ : TarskiSet.{u}) J = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality
    intro p
    constructor
    · intro hp
      obtain ⟨x, y, rfl⟩ := hd13.1.1.1 p hp
      have hx : x ∈ RELAT_1.dom (PRALG_1.Carrier (∅ : TarskiSet.{u}) J) :=
        (RELAT_1.dom_iff _ x).mpr ⟨y, hp⟩
      rw [hd13.1.2] at hx
      exact (not_mem_empty _ hx).elim
    · intro hp
      exact (not_mem_empty _ hp).elim
  have hcarr : (product (∅ : TarskiSet.{u}) J).carrier = TARSKI.singleton (∅ : TarskiSet.{u}) := by
    rw [product_carrier, hC_empty, CARD_3.th10]
  have hrel : (product (∅ : TarskiSet.{u}) J).InternalRel =
      RELAT_1.id (TARSKI.singleton (∅ : TarskiSet.{u})) := by
    apply TARSKI.extensionality
    intro p
    constructor
    · intro hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ _).mp ((product (∅ : TarskiSet.{u}) J).internalRel_rel _ hp)
      rw [hcarr] at hx hy
      have hx0 : x = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hx
      have hy0 : y = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hy
      rw [hx0, hy0]
      exact (RELAT_1.def10 _ _ _).mpr ⟨(TARSKI.def1 _ _).mpr rfl, rfl⟩
    · intro hp
      obtain ⟨x, y, rfl⟩ := RELAT_1.id_isRelation _ p hp
      obtain ⟨hx, rfl⟩ := (RELAT_1.def10 _ _ _).mp hp
      have hx0 : x = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hx
      subst hx0
      have h0mem : (∅ : TarskiSet.{u}) ∈ CARD_3.product (PRALG_1.Carrier (∅ : TarskiSet.{u}) J) := by
        rw [hC_empty, CARD_3.th10]
        exact (TARSKI.def1 _ _).mpr rfl
      exact (def4 h0mem h0mem).mpr
        ⟨∅, ∅, FUNCT_1.empty_isFunction, FUNCT_1.empty_isFunction, rfl, rfl,
          fun i hi => (not_mem_empty i hi).elim⟩
  apply ORDERS_3.encodeRelStr_inj
  unfold ORDERS_3.encodeRelStr
  rw [hcarr, hrel]
  rfl

/-- Mizar `YELLOW_1:27`: `Y |^ ∅ = ⟨{∅}, id {∅}⟩`. -/
theorem th27 (Y : ORDERS_2.RelStr.{u}) :
    powerRelStr (∅ : TarskiSet.{u}) Y = emptyProdRelStr :=
  th26 ⟨FUNCOP_1.mapsTo_isFunction _ _, (FUNCOP_1.th13 _ _).1⟩
    (mapsTo_isRelStrYielding (∅ : TarskiSet.{u}) Y)

/-- Mizar `YELLOW_1:28`: `Funcs(X, Y.carrier) = (Y |^ X).carrier`. -/
theorem th28 (X : TarskiSet.{u}) (Y : ORDERS_2.RelStr.{u}) :
    FUNCT_2.Funcs X Y.carrier = (powerRelStr X Y).carrier := by
  unfold powerRelStr
  rw [product_carrier, Carrier_mapsTo]
  apply TARSKI.extensionality
  intro x
  rw [FUNCT_2.def2, CARD_3.def5 (FUNCOP_1.mapsTo_isFunction X Y.carrier)]
  have hdom : RELAT_1.dom (FUNCOP_1.mapsTo X Y.carrier) = X := (FUNCOP_1.th13 X Y.carrier).1
  rw [hdom]
  constructor
  · rintro ⟨f, hf, hfeq, hfd, hfr⟩
    subst hfeq
    refine ⟨x, hf, rfl, hfd, fun i hi => ?_⟩
    rw [FUNCOP_1.th7 hi]
    exact hfr _ ((FUNCT_1.def3 hf.2).mpr ⟨i, hfd.symm ▸ hi, rfl⟩)
  · rintro ⟨g, hg, hgeq, hgd, hga⟩
    subst hgeq
    refine ⟨x, hg, rfl, hgd, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hg.2).mp hv
    have hiX : i ∈ X := hgd ▸ hi
    have hgi := hga i hiX
    rw [FUNCOP_1.th7 hiX] at hgi
    exact hgi

/-- Simplified order characterization in `powerRelStr X Y`. -/
theorem powerRelStr_le_iff {X : TarskiSet.{u}} {Y : ORDERS_2.RelStr.{u}}
    {x y : TarskiSet.{u}}
    (hx : x ∈ (powerRelStr X Y).carrier) (hy : y ∈ (powerRelStr X Y).carrier) :
    ORDERS_2.le (powerRelStr X Y) x y ↔
      ∀ i, i ∈ X → ORDERS_2.le Y (FUNCT_1.apply x i) (FUNCT_1.apply y i) := by
  have hxF : x ∈ FUNCT_2.Funcs X Y.carrier := (th28 X Y).symm ▸ hx
  have hyF : y ∈ FUNCT_2.Funcs X Y.carrier := (th28 X Y).symm ▸ hy
  obtain ⟨fx, hfx, hfx_eq, hxd, hxr⟩ := (FUNCT_2.def2 _ _ _).mp hxF
  subst hfx_eq
  obtain ⟨fy, hfy, hfy_eq, hyd, hyr⟩ := (FUNCT_2.def2 _ _ _).mp hyF
  subst hfy_eq
  unfold powerRelStr
  rw [def4 hx hy]
  constructor
  · rintro ⟨f, g, _, _, rfl, rfl, hall⟩ i hi
    obtain ⟨R, hR, _, _, hle⟩ := hall i hi
    rw [FUNCOP_1.th7 hi] at hR
    have hRY : R = Y := ORDERS_3.encodeRelStr_inj hR.symm
    subst hRY
    exact hle
  · intro hall
    refine ⟨x, y, hfx, hfy, rfl, rfl, fun i hi => ?_⟩
    exact ⟨Y, FUNCOP_1.th7 hi,
      hxr _ ((FUNCT_1.def3 hfx.2).mpr ⟨i, hxd.symm ▸ hi, rfl⟩),
      hyr _ ((FUNCT_1.def3 hfy.2).mpr ⟨i, hyd.symm ▸ hi, rfl⟩),
      hall i hi⟩

/-- Cluster registration: `Y |^ X` is non-empty when `Y` is non-empty. -/
theorem powerRelStr_nonempty (X : TarskiSet.{u}) {Y : ORDERS_2.RelStr.{u}}
    (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted) :
    ¬ STRUCT_0.isEmpty (powerRelStr X Y).toOneSorted := by
  obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hY
  have hf : FUNCOP_1.mapsTo X y0 ∈ (powerRelStr X Y).carrier := by
    rw [← th28 X Y]
    refine (FUNCT_2.def2 _ _ _).mpr ⟨FUNCOP_1.mapsTo X y0, FUNCOP_1.mapsTo_isFunction X y0,
      rfl, (FUNCOP_1.th13 X y0).1, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction X y0).2).mp hv
    have hiX : i ∈ X := (FUNCOP_1.th13 X y0).1 ▸ hi
    rw [FUNCOP_1.th7 hiX]
    exact hy0
  intro h
  change (powerRelStr X Y).carrier = (∅ : TarskiSet.{u}) at h
  rw [h] at hf
  exact not_mem_empty _ hf

/-- Mizar `YELLOW_1:Lm5`: elements of `Y |^ X` are functions from `X` to `Y.carrier`. -/
theorem lm5 {X : TarskiSet.{u}} {Y : ORDERS_2.RelStr.{u}}
    (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    {x : TarskiSet.{u}} (hx : x ∈ (powerRelStr X Y).carrier) :
    x ∈ (powerRelStr X Y).carrier ∧ FUNCT_2.isFunctionOf x X Y.carrier := by
  have hxF : x ∈ FUNCT_2.Funcs X Y.carrier := (th28 X Y).symm ▸ hx
  obtain ⟨f, hf, hfeq, hfd, hfr⟩ := (FUNCT_2.def2 _ _ _).mp hxF
  subst hfeq
  refine ⟨hx, ⟨hf, ?_⟩, fun _ => hfd, fun h => (hY h).elim⟩
  intro p hp
  obtain ⟨a, b, rfl⟩ := hf.1 p hp
  have ha : a ∈ X := hfd ▸ (RELAT_1.dom_iff x a).mpr ⟨b, hp⟩
  have hb : b ∈ Y.carrier := hfr b ((RELAT_1.rng_iff x b).mpr ⟨a, hp⟩)
  exact ZFMISC_1.th87.mpr ⟨ha, hb⟩

/-- Cluster registration: `Y |^ X` is reflexive when `Y` is reflexive and non-empty. -/
theorem powerRelStr_reflexive (X : TarskiSet.{u}) {Y : ORDERS_2.RelStr.{u}}
    (_hY : ¬ STRUCT_0.isEmpty Y.toOneSorted) (hr : ORDERS_2.isReflexive Y) :
    ORDERS_2.isReflexive (powerRelStr X Y) := by
  intro x hx
  have hxF : x ∈ FUNCT_2.Funcs X Y.carrier := (th28 X Y).symm ▸ hx
  obtain ⟨f, hf, hfeq, hfd, hfr⟩ := (FUNCT_2.def2 _ _ _).mp hxF
  subst hfeq
  refine (powerRelStr_le_iff hx hx).mpr fun i hi => ?_
  have hfi : FUNCT_1.apply x i ∈ Y.carrier :=
    hfr _ ((FUNCT_1.def3 hf.2).mpr ⟨i, hfd.symm ▸ hi, rfl⟩)
  exact hr _ hfi

/-- Cluster registration: `Y |^ ∅` is trivial (1-element). -/
theorem powerRelStr_empty_trivial {Y : ORDERS_2.RelStr.{u}}
    (_hY : ¬ STRUCT_0.isEmpty Y.toOneSorted) :
    STRUCT_0.isTrivial (powerRelStr (∅ : TarskiSet.{u}) Y).toOneSorted := by
  rw [th27 Y]
  intro a b ha hb
  have ha0 : a = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp ha
  have hb0 : b = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hb
  exact ha0.trans hb0.symm

/-- Cluster registration: `Y |^ ∅` has infima, suprema, and is antisymmetric. -/
theorem powerRelStr_empty_props {Y : ORDERS_2.RelStr.{u}}
    (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted) (_hr : ORDERS_2.isReflexive Y) :
    LATTICE3.withInfima (powerRelStr (∅ : TarskiSet.{u}) Y) ∧
      LATTICE3.withSuprema (powerRelStr (∅ : TarskiSet.{u}) Y) ∧
      ORDERS_2.isAntisymmetric (powerRelStr (∅ : TarskiSet.{u}) Y) := by
  have hne := powerRelStr_nonempty (∅ : TarskiSet.{u}) hY
  rw [th27 Y] at hne ⊢
  have hle00 : ORDERS_2.le emptyProdRelStr (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) :=
    (RELAT_1.def10 _ _ _).mpr ⟨(TARSKI.def1 _ _).mpr rfl, rfl⟩
  refine ⟨⟨hne, fun x y hx hy => ?_⟩, ⟨hne, fun x y hx hy => ?_⟩, ?_⟩
  · have hx0 : x = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hx
    have hy0 : y = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hy
    subst hx0; subst hy0
    refine ⟨∅, hx, hle00, hle00, fun z hz _ _ => ?_⟩
    have hz0 : z = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hz
    subst hz0; exact hle00
  · have hx0 : x = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hx
    have hy0 : y = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hy
    subst hx0; subst hy0
    refine ⟨∅, hx, hle00, hle00, fun z hz _ _ => ?_⟩
    have hz0 : z = (∅ : TarskiSet.{u}) := (TARSKI.def1 _ _).mp hz
    subst hz0; exact hle00
  · intro x y hx hy _ _
    exact ((TARSKI.def1 _ _).mp hx).trans ((TARSKI.def1 _ _).mp hy).symm

/-- Cluster registration: `Y |^ X` is transitive when `Y` is transitive and non-empty. -/
theorem powerRelStr_transitive (X : TarskiSet.{u}) {Y : ORDERS_2.RelStr.{u}}
    (_hY : ¬ STRUCT_0.isEmpty Y.toOneSorted) (ht : ORDERS_2.isTransitive Y) :
    ORDERS_2.isTransitive (powerRelStr X Y) := by
  intro x y z hx hy hz hxy hyz
  obtain ⟨fx, hfx, hfx_eq, hxd, hxr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hx)
  subst hfx_eq
  obtain ⟨fy, hfy, hfy_eq, hyd, hyr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hy)
  subst hfy_eq
  obtain ⟨fz, hfz, hfz_eq, hzd, hzr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hz)
  subst hfz_eq
  have h1 := (powerRelStr_le_iff hx hy).mp hxy
  have h2 := (powerRelStr_le_iff hy hz).mp hyz
  refine (powerRelStr_le_iff hx hz).mpr fun i hi => ?_
  exact ht _ _ _
    (hxr _ ((FUNCT_1.def3 hfx.2).mpr ⟨i, hxd.symm ▸ hi, rfl⟩))
    (hyr _ ((FUNCT_1.def3 hfy.2).mpr ⟨i, hyd.symm ▸ hi, rfl⟩))
    (hzr _ ((FUNCT_1.def3 hfz.2).mpr ⟨i, hzd.symm ▸ hi, rfl⟩))
    (h1 i hi) (h2 i hi)

/-- Cluster registration: `Y |^ X` is antisymmetric when `Y` is antisymmetric and non-empty. -/
theorem powerRelStr_antisymmetric (X : TarskiSet.{u}) {Y : ORDERS_2.RelStr.{u}}
    (_hY : ¬ STRUCT_0.isEmpty Y.toOneSorted) (ha : ORDERS_2.isAntisymmetric Y) :
    ORDERS_2.isAntisymmetric (powerRelStr X Y) := by
  intro x y hx hy hxy hyx
  obtain ⟨fx, hfx, hfx_eq, hxd, hxr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hx)
  subst hfx_eq
  obtain ⟨fy, hfy, hfy_eq, hyd, hyr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hy)
  subst hfy_eq
  have h1 := (powerRelStr_le_iff hx hy).mp hxy
  have h2 := (powerRelStr_le_iff hy hx).mp hyx
  refine FUNCT_1.th2 hfx hfy (hxd.trans hyd.symm) fun i hi => ?_
  have hiX : i ∈ X := hxd ▸ hi
  exact ha _ _
    (hxr _ ((FUNCT_1.def3 hfx.2).mpr ⟨i, hi, rfl⟩))
    (hyr _ ((FUNCT_1.def3 hfy.2).mpr ⟨i, hyd.symm ▸ hiX, rfl⟩))
    (h1 i hiX) (h2 i hiX)

/-- Cluster registration: `Y |^ X` has infima when `Y` has infima and is antisymmetric. -/
theorem powerRelStr_withInfima {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    {Y : ORDERS_2.RelStr.{u}} (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hI : LATTICE3.withInfima Y) (_ha : ORDERS_2.isAntisymmetric Y) :
    LATTICE3.withInfima (powerRelStr X Y) := by
  refine ⟨powerRelStr_nonempty X hY, fun x y hx hy => ?_⟩
  obtain ⟨fx, hfx, hfx_eq, hxd, hxr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hx)
  subst hfx_eq
  obtain ⟨fy, hfy, hfy_eq, hyd, hyr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hy)
  subst hfy_eq
  let hlam := FUNCT_1.sch_Lambda X (fun i =>
    LATTICE3.posetMeet Y (FUNCT_1.apply x i) (FUNCT_1.apply y i))
  let z := hlam.choose
  have hz_fn : FUNCT_1.isFunction z := hlam.choose_spec.1
  have hz_dom : RELAT_1.dom z = X := hlam.choose_spec.2.1
  have hz_app : ∀ i, i ∈ X →
      FUNCT_1.apply z i = LATTICE3.posetMeet Y (FUNCT_1.apply x i) (FUNCT_1.apply y i) :=
    hlam.choose_spec.2.2
  have hmeet : ∀ i, i ∈ X →
      let m := LATTICE3.posetMeet Y (FUNCT_1.apply x i) (FUNCT_1.apply y i)
      m ∈ Y.carrier ∧ ORDERS_2.le Y m (FUNCT_1.apply x i) ∧ ORDERS_2.le Y m (FUNCT_1.apply y i) ∧
      ∀ c, c ∈ Y.carrier → ORDERS_2.le Y c (FUNCT_1.apply x i) →
        ORDERS_2.le Y c (FUNCT_1.apply y i) → ORDERS_2.le Y c m := by
    intro i hi
    have hxi := hxr _ ((FUNCT_1.def3 hfx.2).mpr ⟨i, hxd.symm ▸ hi, rfl⟩)
    have hyi := hyr _ ((FUNCT_1.def3 hfy.2).mpr ⟨i, hyd.symm ▸ hi, rfl⟩)
    have hex := hI.2 _ _ hxi hyi
    have hch := hex.choose_spec
    have heq : LATTICE3.posetMeet Y (FUNCT_1.apply x i) (FUNCT_1.apply y i) = hex.choose := by
      unfold LATTICE3.posetMeet; rw [dite_eq_left hex]
    rw [heq]
    exact hch
  have hz_mem : z ∈ (powerRelStr X Y).carrier := by
    rw [← th28 X Y]
    refine (FUNCT_2.def2 _ _ _).mpr ⟨z, hz_fn, rfl, hz_dom, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hz_fn.2).mp hv
    have hiX : i ∈ X := hz_dom ▸ hi
    rw [hz_app i hiX]
    exact (hmeet i hiX).1
  refine ⟨z, hz_mem,
    (powerRelStr_le_iff hz_mem hx).mpr (fun i hi => by rw [hz_app i hi]; exact (hmeet i hi).2.1),
    (powerRelStr_le_iff hz_mem hy).mpr (fun i hi => by rw [hz_app i hi]; exact (hmeet i hi).2.2.1),
    fun w hw hwx hwy => ?_⟩
  obtain ⟨fw, hfw, hfw_eq, hwd, hwr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hw)
  subst hfw_eq
  have h1 := (powerRelStr_le_iff hw hx).mp hwx
  have h2 := (powerRelStr_le_iff hw hy).mp hwy
  refine (powerRelStr_le_iff hw hz_mem).mpr fun i hi => ?_
  rw [hz_app i hi]
  exact (hmeet i hi).2.2.2 _ (hwr _ ((FUNCT_1.def3 hfw.2).mpr ⟨i, hwd.symm ▸ hi, rfl⟩)) (h1 i hi) (h2 i hi)

/-- Cluster registration: `Y |^ X` has suprema when `Y` has suprema and is antisymmetric. -/
theorem powerRelStr_withSuprema {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    {Y : ORDERS_2.RelStr.{u}} (hY : ¬ STRUCT_0.isEmpty Y.toOneSorted)
    (hS : LATTICE3.withSuprema Y) (_ha : ORDERS_2.isAntisymmetric Y) :
    LATTICE3.withSuprema (powerRelStr X Y) := by
  refine ⟨powerRelStr_nonempty X hY, fun x y hx hy => ?_⟩
  obtain ⟨fx, hfx, hfx_eq, hxd, hxr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hx)
  subst hfx_eq
  obtain ⟨fy, hfy, hfy_eq, hyd, hyr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hy)
  subst hfy_eq
  let hlam := FUNCT_1.sch_Lambda X (fun i =>
    LATTICE3.posetJoin Y (FUNCT_1.apply x i) (FUNCT_1.apply y i))
  let z := hlam.choose
  have hz_fn : FUNCT_1.isFunction z := hlam.choose_spec.1
  have hz_dom : RELAT_1.dom z = X := hlam.choose_spec.2.1
  have hz_app : ∀ i, i ∈ X →
      FUNCT_1.apply z i = LATTICE3.posetJoin Y (FUNCT_1.apply x i) (FUNCT_1.apply y i) :=
    hlam.choose_spec.2.2
  have hjoin : ∀ i, i ∈ X →
      let j := LATTICE3.posetJoin Y (FUNCT_1.apply x i) (FUNCT_1.apply y i)
      j ∈ Y.carrier ∧ ORDERS_2.le Y (FUNCT_1.apply x i) j ∧ ORDERS_2.le Y (FUNCT_1.apply y i) j ∧
      ∀ c, c ∈ Y.carrier → ORDERS_2.le Y (FUNCT_1.apply x i) c →
        ORDERS_2.le Y (FUNCT_1.apply y i) c → ORDERS_2.le Y j c := by
    intro i hi
    have hxi := hxr _ ((FUNCT_1.def3 hfx.2).mpr ⟨i, hxd.symm ▸ hi, rfl⟩)
    have hyi := hyr _ ((FUNCT_1.def3 hfy.2).mpr ⟨i, hyd.symm ▸ hi, rfl⟩)
    have hex := hS.2 _ _ hxi hyi
    have hch := hex.choose_spec
    have heq : LATTICE3.posetJoin Y (FUNCT_1.apply x i) (FUNCT_1.apply y i) = hex.choose := by
      unfold LATTICE3.posetJoin; rw [dite_eq_left hex]
    rw [heq]
    exact hch
  have hz_mem : z ∈ (powerRelStr X Y).carrier := by
    rw [← th28 X Y]
    refine (FUNCT_2.def2 _ _ _).mpr ⟨z, hz_fn, rfl, hz_dom, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hz_fn.2).mp hv
    have hiX : i ∈ X := hz_dom ▸ hi
    rw [hz_app i hiX]
    exact (hjoin i hiX).1
  refine ⟨z, hz_mem,
    (powerRelStr_le_iff hx hz_mem).mpr (fun i hi => by rw [hz_app i hi]; exact (hjoin i hi).2.1),
    (powerRelStr_le_iff hy hz_mem).mpr (fun i hi => by rw [hz_app i hi]; exact (hjoin i hi).2.2.1),
    fun w hw hxw hyw => ?_⟩
  obtain ⟨fw, hfw, hfw_eq, hwd, hwr⟩ := (FUNCT_2.def2 _ _ _).mp ((th28 X Y).symm ▸ hw)
  subst hfw_eq
  have h1 := (powerRelStr_le_iff hx hw).mp hxw
  have h2 := (powerRelStr_le_iff hy hw).mp hyw
  refine (powerRelStr_le_iff hz_mem hw).mpr fun i hi => ?_
  rw [hz_app i hi]
  exact (hjoin i hi).2.2.2 _ (hwr _ ((FUNCT_1.def3 hfw.2).mpr ⟨i, hwd.symm ▸ hi, rfl⟩)) (h1 i hi) (h2 i hi)

/-- Mizar `YELLOW_1:def 6`: `MonMaps(S, T)`, the full substructure of `T |^ S.carrier`
consisting of monotone functions from `S` to `T`. -/
noncomputable def MonMaps (S T : ORDERS_2.RelStr.{u}) : ORDERS_2.RelStr.{u} :=
  YELLOW_0.subrelstr (powerRelStr S.carrier T) (ORDERS_3.MonFuncs S T)

/-- Characterization of `MonMaps(S, T)` (Mizar `YELLOW_1:def 6`). -/
theorem def6 (S T : ORDERS_2.RelStr.{u}) :
    YELLOW_0.isSubRelStr (powerRelStr S.carrier T) (MonMaps S T) ∧
      YELLOW_0.isFull (powerRelStr S.carrier T) (MonMaps S T) ∧
      ∀ f, f ∈ (MonMaps S T).carrier ↔
        f ∈ FUNCT_2.Funcs S.carrier T.carrier ∧ ORDERS_3.isMonotone S T f := by
  have hsub : ORDERS_3.MonFuncs S T ⊆ (powerRelStr S.carrier T).carrier := by
    rw [← th28 S.carrier T]
    intro f hf
    exact ((ORDERS_3.MonFuncs_mem S T f).mp hf).1
  refine ⟨⟨hsub, fun p hp => ((XBOOLE_0.def4 _ _ _).mp hp).1⟩, rfl,
    fun f => ORDERS_3.MonFuncs_mem S T f⟩

/-- Uniqueness of `MonMaps(S, T)` (Mizar `YELLOW_1:def 6`). -/
theorem MonMaps_uniq {S T M : ORDERS_2.RelStr.{u}}
    (hsub : YELLOW_0.isSubRelStr (powerRelStr S.carrier T) M)
    (hfull : YELLOW_0.isFull (powerRelStr S.carrier T) M)
    (hmem : ∀ f, f ∈ M.carrier ↔
      f ∈ FUNCT_2.Funcs S.carrier T.carrier ∧ ORDERS_3.isMonotone S T f) :
    M = MonMaps S T := by
  have hC : M.carrier = (MonMaps S T).carrier := by
    apply TARSKI.extensionality
    intro f
    rw [hmem f]
    exact (ORDERS_3.MonFuncs_mem S T f).symm
  have hR : M.InternalRel = (MonMaps S T).InternalRel := by
    rw [hfull, hC]
    rfl
  have _ := hsub
  apply ORDERS_3.encodeRelStr_inj
  unfold ORDERS_3.encodeRelStr
  rw [hC, hR]

end YELLOW_1
