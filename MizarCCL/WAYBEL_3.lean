module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.FINSUB_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FINSET_1
public import MizarCCL.FUNCT_2
public import MizarCCL.XTUPLE_0
public import MizarCCL.CARD_3
public import MizarCCL.STRUCT_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.COMPTS_1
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
public import MizarCCL.WAYBEL_2

/-
Copyright (c) 1996-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# WAYBEL_3 — The "Way-Below" Relation

1-1 Lean 4 translation of `vendor/mml/waybel_3.miz`
(Grzegorz Bancerek, *The "Way-Below" Relation*).
-/

@[expose] public section

namespace WAYBEL_3

open ORDERS_2 (RelStr)

universe u

/-! ## Local Helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nonempty_exists {A : TarskiSet.{u}} (h : A ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ A :=
  Classical.byContradiction fun hne => h (TARSKI.extensionality fun w =>
    ⟨fun hw => (hne ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

private theorem sup_mem {L : RelStr.{u}} {X : TarskiSet.{u}}
    (hex : YELLOW_0.exSupOf X L) : YELLOW_0.sup X L ∈ L.carrier :=
  (YELLOW_0.def9 hex).1

private theorem join_mem {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.posetJoin L a b ∈ L.carrier :=
  (LATTICE3.posetJoin_spec hS ha hb).1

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

private theorem upComplete_exSup {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ha : ORDERS_2.isAntisymmetric L) (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDdir : WAYBEL_0.isDirected L D) : YELLOW_0.exSupOf D L :=
  (WAYBEL_0.th75 hr ha).mp hup D hDsub hDne hDdir

private theorem sup_singleton {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ha : ORDERS_2.isAntisymmetric L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x = YELLOW_0.sup (TARSKI.singleton x) L ∧ YELLOW_0.exSupOf (TARSKI.singleton x) L :=
  (YELLOW_0.th30 ha hx (TARSKI.singleton x)).mpr
    ⟨fun _ _ hc => (mem_singleton_iff.mp hc) ▸ hr x hx,
     fun _ _ hbu => hbu x hx (mem_singleton_iff.mpr rfl)⟩

/-! ## 1. The "Way-Below" Relation (`Def1`–`Def4`, `Th1`–`Th17`) -/

/-- Mizar `WAYBEL_3:def 1` (`Def1`): `x is_way_below y` (`x << y`). -/
def isWayBelow (L : RelStr.{u}) (x y : TarskiSet.{u}) : Prop :=
  ∀ D, D ⊆ L.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected L D →
    ORDERS_2.le L y (YELLOW_0.sup D L) →
    ∃ d, d ∈ L.carrier ∧ d ∈ D ∧ ORDERS_2.le L x d

/-- Mizar `WAYBEL_3:def 2` (`Def2`): `x is compact` (`x << x`). -/
def isCompact (L : RelStr.{u}) (x : TarskiSet.{u}) : Prop :=
  isWayBelow L x x

/-- Mizar `WAYBEL_3:1` (`Th1`): `x << y → x ≤ y`. -/
theorem th1 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (hy : y ∈ L.carrier) (hxy : isWayBelow L x y) :
    ORDERS_2.le L x y := by
  have hs := sup_singleton hr ha hy
  have hle : ORDERS_2.le L y (YELLOW_0.sup (TARSKI.singleton y) L) := by
    rw [← hs.1]; exact hr y hy
  obtain ⟨d, _, hd, hxd⟩ :=
    hxy (TARSKI.singleton y) (singleton_sub hy) (singleton_nonempty y) (singleton_directed hr hy) hle
  rw [mem_singleton_iff.mp hd] at hxd
  exact hxd

/-- Mizar `WAYBEL_3:2` (`Th2`): `u ≤ x ∧ x << y ∧ y ≤ z → u << z`. -/
theorem th2 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {u x y z : TarskiSet.{u}} (hu : u ∈ L.carrier) (hx : x ∈ L.carrier)
    (hy : y ∈ L.carrier) (hz : z ∈ L.carrier)
    (hux : ORDERS_2.le L u x) (hxy : isWayBelow L x y) (hyz : ORDERS_2.le L y z) :
    isWayBelow L u z := by
  intro D hDsub hDne hDdir hzD
  have hsupm : YELLOW_0.sup D L ∈ L.carrier := (ZFMISC_1.th87.mp (L.internalRel_rel _ hzD)).2
  have hyD : ORDERS_2.le L y (YELLOW_0.sup D L) := ht y z _ hy hz hsupm hyz hzD
  obtain ⟨d, hdL, hdD, hxd⟩ := hxy D hDsub hDne hDdir hyD
  exact ⟨d, hdL, hdD, ht u x d hu hx hdL hux hxd⟩

/-- Mizar `WAYBEL_3:3` (`Th3`): in a `with_suprema` or `/\-complete` poset,
    `x << z ∧ y << z → ex_sup_of {x, y}, L ∧ x "\/" y << z`. -/
theorem th3 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hL : LATTICE3.withSuprema L ∨ WAYBEL_0.isMeetComplete L)
    {x y z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier)
    (hxz : isWayBelow L x z) (hyz : isWayBelow L y z) :
    YELLOW_0.exSupOf (TARSKI.upair x y) L ∧ isWayBelow L (YELLOW_0.sup (TARSKI.upair x y) L) z := by
  have hex : YELLOW_0.exSupOf (TARSKI.upair x y) L := by
    rcases hL with hS | hmc
    · have hj := LATTICE3.posetJoin_spec hS hx hy
      exact ((YELLOW_0.th30 hP.2.2 hj.1 (TARSKI.upair x y)).mpr
        ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
         fun b hb hbu => hj.2.2.2 b hb
           (hbu x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
           (hbu y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩).2
    · -- In a meet-complete poset, {x, y} is bounded above by z, so its upper bounds form a non-empty set whose inf is sup {x, y}
      have hxz' : ORDERS_2.le L x z := th1 hP.1 hP.2.2 hz hxz
      have hyz' : ORDERS_2.le L y z := th1 hP.1 hP.2.2 hz hyz
      let U := AXIOMS.sep L.carrier (fun b => LATTICE3.isSetLEThan L (TARSKI.upair x y) b)
      have hUsub : U ⊆ L.carrier := fun _ hb => ((AXIOMS.sep_iff _ _ _).mp hb).1
      have hzU : z ∈ U := (AXIOMS.sep_iff _ _ _).mpr ⟨hz, fun c _ hc =>
        ((TARSKI.def2 x y c).mp hc).elim (· ▸ hxz') (· ▸ hyz')⟩
      have hUne : U ≠ (∅ : TarskiSet.{u}) := fun hemp => by rw [hemp] at hzU; exact not_mem_empty _ hzU
      obtain ⟨m, hmL, hml, hmglb⟩ := hmc U hUsub hUne
      have hxy_m : LATTICE3.isSetLEThan L (TARSKI.upair x y) m := fun c _ hc => by
        rcases (TARSKI.def2 x y c).mp hc with rfl | rfl
        · exact hmglb c hx (fun b _ hbU => ((AXIOMS.sep_iff _ _ _).mp hbU).2 c hx ((TARSKI.def2 c y c).mpr (Or.inl rfl)))
        · exact hmglb c hy (fun b _ hbU => ((AXIOMS.sep_iff _ _ _).mp hbU).2 c hy ((TARSKI.def2 x c c).mpr (Or.inr rfl)))
      exact ((YELLOW_0.th30 hP.2.2 hmL (TARSKI.upair x y)).mpr
        ⟨hxy_m, fun b hb hbu => hml b hb ((AXIOMS.sep_iff _ _ _).mpr ⟨hb, hbu⟩)⟩).2
  refine ⟨hex, fun D hDsub hDne hDdir hzD => ?_⟩
  obtain ⟨d1, hd1L, hd1D, hxd1⟩ := hxz D hDsub hDne hDdir hzD
  obtain ⟨d2, hd2L, hd2D, hyd2⟩ := hyz D hDsub hDne hDdir hzD
  obtain ⟨d, hdL, hdD, h1d, h2d⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
  have hxd : ORDERS_2.le L x d := hP.2.1 x d1 d hx hd1L hdL hxd1 h1d
  have hyd : ORDERS_2.le L y d := hP.2.1 y d2 d hy hd2L hdL hyd2 h2d
  have hsp := YELLOW_0.def9 hex
  exact ⟨d, hdL, hdD, hsp.2.2.1 d hdL fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hxd) (· ▸ hyd)⟩

/-- Mizar `WAYBEL_3:4` (`Th4`): `Bottom L << x` in a lower-bounded antisymmetric reflexive `RelStr`. -/
theorem th4 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hlb : YELLOW_0.isLowerBounded L) (x : TarskiSet.{u}) :
    isWayBelow L (YELLOW_0.Bottom L) x := by
  intro D hDsub hDne _ _
  obtain ⟨d, hdD⟩ := nonempty_exists hDne
  exact ⟨d, hDsub d hdD, hdD, YELLOW_0.th44 hlb ha (hDsub d hdD)⟩

/-- Mizar `WAYBEL_3:5` (unlabeled): `x << y ∧ y << z → x << z`. -/
theorem th5 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {x y z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier)
    (hxy : isWayBelow L x y) (hyz : isWayBelow L y z) :
    isWayBelow L x z :=
  th2 hP.2.1 hx hx hy hz (hP.1 x hx) hxy (th1 hP.1 hP.2.2 hz hyz)

/-- Mizar `WAYBEL_3:6` (unlabeled): `x << y ∧ y << x → x = y`. -/
theorem th6 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : isWayBelow L x y) (hyx : isWayBelow L y x) :
    x = y :=
  ha x y hx hy (th1 hr ha hy hxy) (th1 hr ha hx hyx)

/-- Mizar `WAYBEL_3:def 3` (`Def3`): `waybelow x = { y ∈ L : y << x }`. -/
noncomputable def waybelow (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun y => isWayBelow L y x)

/-- Mizar `WAYBEL_3:def 4` (`Def4`): `wayabove x = { y ∈ L : x << y }`. -/
noncomputable def wayabove (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun y => isWayBelow L x y)

theorem waybelow_sub (L : RelStr.{u}) (x : TarskiSet.{u}) : waybelow L x ⊆ L.carrier :=
  fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1

theorem wayabove_sub (L : RelStr.{u}) (x : TarskiSet.{u}) : wayabove L x ⊆ L.carrier :=
  fun _ hy => ((AXIOMS.sep_iff _ _ _).mp hy).1

/-- Mizar `WAYBEL_3:7` (`Th7`): `x ∈ waybelow y ↔ x << y`. -/
theorem th7 {L : RelStr.{u}} {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x ∈ waybelow L y ↔ isWayBelow L x y := by
  unfold waybelow; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Mizar `WAYBEL_3:8` (`Th8`): `x ∈ wayabove y ↔ y << x`. -/
theorem th8 {L : RelStr.{u}} {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x ∈ wayabove L y ↔ isWayBelow L y x := by
  unfold wayabove; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Mizar `WAYBEL_3:9` (`Th9`): `x is_>=_than waybelow x`. -/
theorem th9 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    LATTICE3.isSetLEThan L (waybelow L x) x :=
  fun _ hyL hy => th1 hr ha hx ((th7 hyL).mp hy)

/-- Mizar `WAYBEL_3:10` (unlabeled): `x is_<=_than wayabove x`. -/
theorem th10 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} :
    LATTICE3.isLEThan L x (wayabove L x) :=
  fun _ hyL hy => th1 hr ha hyL ((th8 hyL).mp hy)

/-- Mizar `WAYBEL_3:11` (`Th11`): `waybelow x ⊆ downarrow x ∧ wayabove x ⊆ uparrow x`. -/
theorem th11 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    waybelow L x ⊆ WAYBEL_0.downarrowPt L x ∧ wayabove L x ⊆ WAYBEL_0.uparrowPt L x := by
  constructor
  · intro y hy
    have hyL := waybelow_sub L x y hy
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hyL, x, hx, th1 hr ha hx ((th7 hyL).mp hy), mem_singleton_iff.mpr rfl⟩
  · intro y hy
    have hyL := wayabove_sub L x y hy
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨hyL, x, hx, th1 hr ha hyL ((th8 hyL).mp hy), mem_singleton_iff.mpr rfl⟩

/-- Mizar `WAYBEL_3:12` (`Th12`): `x ≤ y → waybelow x ⊆ waybelow y ∧ wayabove y ⊆ wayabove x`. -/
theorem th12 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxy : ORDERS_2.le L x y) :
    waybelow L x ⊆ waybelow L y ∧ wayabove L y ⊆ wayabove L x := by
  constructor
  · intro u hu
    have huL := waybelow_sub L x u hu
    exact (th7 huL).mpr (th2 ht huL huL hx hy (hr u huL) ((th7 huL).mp hu) hxy)
  · intro u hu
    have huL := wayabove_sub L y u hu
    exact (th8 huL).mpr (th2 ht hx hy huL huL hxy ((th8 huL).mp hu) (hr u huL))

/-- Mizar `WAYBEL_3` registration: `waybelow x` is non-empty when `L` is lower-bounded. -/
theorem reg_waybelow_nonempty {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hlb : YELLOW_0.isLowerBounded L) (x : TarskiSet.{u}) :
    waybelow L x ≠ (∅ : TarskiSet.{u}) := by
  have hexB : YELLOW_0.exSupOf (∅ : TarskiSet.{u}) L := by
    obtain ⟨b, hbL, hble⟩ := hlb
    exact ⟨b, hbL, fun _ _ h => (not_mem_empty _ h).elim,
      fun c hc _ => hble c hc hc, fun d hd _ hdl => ha d b hd hbL (hdl b hbL fun _ _ h => (not_mem_empty _ h).elim) (hble d hd hd)⟩
  have hbm : YELLOW_0.Bottom L ∈ L.carrier := sup_mem hexB
  intro hemp
  have hm : YELLOW_0.Bottom L ∈ waybelow L x := (th7 hbm).mpr (th4 ha hlb x)
  rw [hemp] at hm; exact not_mem_empty _ hm

/-- Mizar `WAYBEL_3` registration: `waybelow x` is lower and `wayabove x` is upper. -/
theorem reg_waybelow_lower_wayabove_upper {L : RelStr.{u}}
    (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isLower L (waybelow L x) ∧ WAYBEL_0.isUpper L (wayabove L x) := by
  constructor
  · intro a b haL hbL haW hba
    exact (th7 hbL).mpr (th2 ht hbL haL hx hx hba ((th7 haL).mp haW) (hr x hx))
  · intro a b haL hbL haW hab
    exact (th8 hbL).mpr (th2 ht hx hx haL hbL (hr x hx) ((th8 haL).mp haW) hab)

/-- Mizar `WAYBEL_3` registration: `waybelow x` is directed in a sup-semilattice or `/\-complete` poset. -/
theorem reg_waybelow_directed {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hL : LATTICE3.withSuprema L ∨ WAYBEL_0.isMeetComplete L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isDirected L (waybelow L x) := by
  intro a b haL hbL haW hbW
  have ⟨hex, hwb⟩ := th3 hP hL haL hbL hx ((th7 haL).mp haW) ((th7 hbL).mp hbW)
  have hsp := YELLOW_0.def9 hex
  exact ⟨YELLOW_0.sup (TARSKI.upair a b) L, hsp.1, (th7 hsp.1).mpr hwb,
    hsp.2.1 a haL ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
    hsp.2.1 b hbL ((TARSKI.def2 a b b).mpr (Or.inr rfl))⟩

/-- Mizar `WAYBEL_3` registration: every subset of a connected `RelStr` is directed and filtered. -/
theorem reg_connected_subset_directed_filtered {L : RelStr.{u}} (hc : WAYBEL_0.isConnected L)
    (X : TarskiSet.{u}) :
    WAYBEL_0.isDirected L X ∧ WAYBEL_0.isFiltered L X := by
  constructor
  · intro a b haL hbL haX hbX
    rcases hc a b haL hbL with hab | hba
    · exact ⟨b, hbL, hbX, hab, by
        rcases hc b b hbL hbL with h | h <;> exact h⟩
    · exact ⟨a, haL, haX, by
        rcases hc a a haL haL with h | h <;> exact h, hba⟩
  · intro a b haL hbL haX hbX
    rcases hc a b haL hbL with hab | hba
    · exact ⟨a, haL, haX, by
        rcases hc a a haL haL with h | h <;> exact h, hab⟩
    · exact ⟨b, hbL, hbX, hba, by
        rcases hc b b hbL hbL with h | h <;> exact h⟩

/-- Mizar `WAYBEL_3` registration: an up-complete lower-bounded non-empty chain is complete. -/
theorem reg_chain_complete {L : RelStr.{u}} (hC : WAYBEL_0.isChain L)
    (hup : WAYBEL_0.isUpComplete L) (hlb : YELLOW_0.isLowerBounded L) :
    LATTICE3.isCompletePoset L := by
  intro X
  have hex : YELLOW_0.exSupOf X L := (YELLOW_2.th27 hC.2.1 (fun A hAsub => by
  by_cases hAne : A = (∅ : TarskiSet.{u})
  · rw [hAne]
    obtain ⟨b, hbL, hble⟩ := hlb
    exact ⟨b, hbL, fun _ _ h => (not_mem_empty _ h).elim,
      fun c hc _ => hble c hc hc, fun d hd _ hdl => hC.2.2.2.2 d b hd hbL
        (hdl b hbL fun _ _ h => (not_mem_empty _ h).elim) (hble d hd hd)⟩
  · exact upComplete_exSup hC.2.2.1 hC.2.2.2.2 hup hAsub hAne
      (reg_connected_subset_directed_filtered hC.1 A).1) X).1
  obtain ⟨s, hs, h1, h2, _⟩ := hex
  exact ⟨s, hs, h1, h2⟩

/-- Mizar `WAYBEL_3:13` (`Th13`): in an up-complete non-empty chain, `x < y → x << y`. -/
theorem th13 {L : RelStr.{u}} (hC : WAYBEL_0.isChain L) (hup : WAYBEL_0.isUpComplete L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : ORDERS_2.lt L x y) :
    isWayBelow L x y := by
  intro D hDsub hDne hDdir hyD
  have hexD := upComplete_exSup hC.2.2.1 hC.2.2.2.2 hup hDsub hDne hDdir
  have hspD := YELLOW_0.def9 hexD
  apply Classical.byContradiction
  intro hno
  have hle_x : LATTICE3.isSetLEThan L D x := by
    intro d hdL hdD
    rcases hC.1 x d hx hdL with hxd | hdx
    · exact (hno ⟨d, hdL, hdD, hxd⟩).elim
    · exact hdx
  have hsupx : ORDERS_2.le L (YELLOW_0.sup D L) x := hspD.2.2.1 x hx hle_x
  have hyx : ORDERS_2.le L y x := hC.2.2.2.1 y _ x hy hspD.1 hx hyD hsupx
  exact hxy.2 (hC.2.2.2.2 x y hx hy hxy.1 hyx)

/-- Mizar `WAYBEL_3:14` (unlabeled): if `x` is not compact and `x << y`, then `x < y`. -/
theorem th14 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (hy : y ∈ L.carrier)
    (hnc : ¬ isCompact L x) (hxy : isWayBelow L x y) :
    ORDERS_2.lt L x y :=
  ⟨th1 hr ha hy hxy, fun heq => hnc (heq ▸ hxy)⟩

/-- Mizar `WAYBEL_3:15` (unlabeled): `Bottom L` is compact. -/
theorem th15 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hlb : YELLOW_0.isLowerBounded L) :
    isCompact L (YELLOW_0.Bottom L) :=
  th4 ha hlb (YELLOW_0.Bottom L)

/-- Mizar `WAYBEL_3:16` (`Th16`): in an up-complete poset, `sup D ∈ D` for any non-empty finite directed `D`. -/
theorem th16 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    {D : TarskiSet.{u}} (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hDfin : FINSET_1.isFinite D) (hDdir : WAYBEL_0.isDirected L D) :
    YELLOW_0.sup D L ∈ D := by
  have hexD := upComplete_exSup hP.1 hP.2.2 hup hDsub hDne hDdir
  have hspD := YELLOW_0.def9 hexD
  have hmax : D ⊆ D → ∃ d, d ∈ L.carrier ∧ d ∈ D ∧ LATTICE3.isSetLEThan L D d := by
    apply FINSET_1.sch_Finite (A := D) (P := fun B =>
      B ⊆ D → ∃ d, d ∈ L.carrier ∧ d ∈ D ∧ LATTICE3.isSetLEThan L B d) hDfin
    · intro _
      obtain ⟨d, hdD⟩ := nonempty_exists hDne
      exact ⟨d, hDsub d hdD, hdD, fun _ _ h => (not_mem_empty _ h).elim⟩
    · intro a B _ _ hih hBaD
      have haD : a ∈ D := hBaD a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
      have hBD : B ⊆ D := fun z hz => hBaD z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
      obtain ⟨d1, hd1L, hd1D, hleB⟩ := hih hBD
      obtain ⟨d2, hd2L, hd2D, ha2, hd12⟩ := hDdir a d1 (hDsub a haD) hd1L haD hd1D
      refine ⟨d2, hd2L, hd2D, fun z hzL hzU => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hzU with hzB | hza
      · exact hP.2.1 z d1 d2 hzL hd1L hd2L (hleB z hzL hzB) hd12
      · rw [mem_singleton_iff.mp hza]; exact ha2
  obtain ⟨d, hdL, hdD, hDd⟩ := hmax (fun _ h => h)
  have heq : YELLOW_0.sup D L = d :=
    hP.2.2 _ d hspD.1 hdL (hspD.2.2.1 d hdL hDd) (hspD.2.1 d hdL hdD)
  rw [heq]; exact hdD

/-- Mizar `WAYBEL_3:17` (unlabeled): in a finite up-complete poset, every element is compact. -/
theorem th17 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    (hfin : FINSET_1.isFinite L.carrier) {x : TarskiSet.{u}} :
    isCompact L x := by
  intro D hDsub hDne hDdir hxD
  have hDfin : FINSET_1.isFinite D := FINSET_1.subset_isFinite hDsub hfin
  have hsupD : YELLOW_0.sup D L ∈ D := th16 hP hup hDsub hDne hDfin hDdir
  exact ⟨YELLOW_0.sup D L, hDsub _ hsupD, hsupD, hxD⟩

/-! ## The Way-Below Relation in Other Terms (`Th18`–`Th23`) -/

/-- Mizar `WAYBEL_3:18` (`Th18`): in a complete `LATTICE`, `x << y` implies every `X` with
    `y ≤ sup X` has a finite `A ⊆ X` with `x ≤ sup A`. -/
theorem th18 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    {x y X : TarskiSet.{u}} (hxy : isWayBelow L x y) (hXsub : X ⊆ L.carrier)
    (hyX : ORDERS_2.le L y (YELLOW_0.sup X L)) :
    ∃ A, FINSET_1.isFinite A ∧ A ⊆ X ∧ ORDERS_2.le L x (YELLOW_0.sup A L) := by
  have hfsub : WAYBEL_0.finsups L X ⊆ L.carrier := WAYBEL_0.finsups_sub L X
  have hfne : WAYBEL_0.finsups L X ≠ (∅ : TarskiSet.{u}) := fun hemp => by
    have hm : YELLOW_0.sup (∅ : TarskiSet.{u}) L ∈ WAYBEL_0.finsups L X :=
      WAYBEL_0.mem_finsups_iff.mpr ⟨(∅ : TarskiSet.{u}), FINSET_1.empty_isFinite,
        fun _ h => (not_mem_empty _ h).elim, (YELLOW_0.th17 hc hL.2.2.2.2 (∅ : TarskiSet.{u})).1, rfl⟩
    rw [hemp] at hm; exact not_mem_empty _ hm
  have hfdir : WAYBEL_0.isDirected L (WAYBEL_0.finsups L X) := by
    intro a b _ _ haF hbF
    obtain ⟨Y1, hY1f, hY1X, hex1, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp haF
    obtain ⟨Y2, hY2f, hY2X, hex2, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hbF
    have hsp1 := YELLOW_0.def9 hex1
    have hsp2 := YELLOW_0.def9 hex2
    have hjm := LATTICE3.posetJoin_spec hL.2.1 hsp1.1 hsp2.1
    have hsup12 : LATTICE3.posetJoin L (YELLOW_0.sup Y1 L) (YELLOW_0.sup Y2 L) =
        YELLOW_0.sup (Y1 ∪ Y2) L ∧ YELLOW_0.exSupOf (Y1 ∪ Y2) L :=
      (YELLOW_0.th30 hL.2.2.2.2 hjm.1 (Y1 ∪ Y2)).mpr
        ⟨fun c hcL hcU => ((XBOOLE_0.def3 _ _ _).mp hcU).elim
          (fun h1 => hL.2.2.2.1 c _ _ hcL hsp1.1 hjm.1 (hsp1.2.1 c hcL h1) hjm.2.1)
          (fun h2 => hL.2.2.2.1 c _ _ hcL hsp2.1 hjm.1 (hsp2.2.1 c hcL h2) hjm.2.2.1),
         fun c hcL hcu => hjm.2.2.2 c hcL
          (hsp1.2.2.1 c hcL fun d hdL hd1 => hcu d hdL ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hd1)))
          (hsp2.2.2.1 c hcL fun d hdL hd2 => hcu d hdL ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hd2)))⟩
    exact ⟨_, hjm.1, WAYBEL_0.mem_finsups_iff.mpr
      ⟨Y1 ∪ Y2, FINSET_1.union_isFinite hY1f hY2f,
       fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (hY1X z) (hY2X z),
       hsup12.2, hsup12.1⟩, hjm.2.1, hjm.2.2.1⟩
  have hsupeq : YELLOW_0.sup X L = YELLOW_0.sup (WAYBEL_0.finsups L X) L := by
    have hexX := (YELLOW_0.th17 hc hL.2.2.2.2 X).1
    have hspX := YELLOW_0.def9 hexX
    exact ((YELLOW_0.th30 hL.2.2.2.2 hspX.1 (WAYBEL_0.finsups L X)).mpr
      ⟨fun c _ hcF => by
        obtain ⟨Y, _, hYX, hexY, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hcF
        exact (YELLOW_0.def9 hexY).2.2.1 _ hspX.1 (fun d hdL hdY => hspX.2.1 d hdL (hYX d hdY)),
       fun b hbL hbu => hspX.2.2.1 b hbL fun c hcL hcX => by
        have hsc := sup_singleton hL.2.2.1 hL.2.2.2.2 hcL
        exact hbu c hcL (WAYBEL_0.mem_finsups_iff.mpr
          ⟨TARSKI.singleton c, FINSET_1.singleton_isFinite c, singleton_sub hcX, hsc.2, hsc.1⟩)⟩).1
  have _ := hXsub
  rw [hsupeq] at hyX
  obtain ⟨d, _, hdF, hxd⟩ := hxy (WAYBEL_0.finsups L X) hfsub hfne hfdir hyX
  obtain ⟨A, hAf, hAX, _, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hdF
  exact ⟨A, hAf, hAX, hxd⟩

/-- Mizar `WAYBEL_3:19` (unlabeled): converse of `Th18` in a complete `LATTICE`. -/
theorem th19 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hfin : ∀ X, X ⊆ L.carrier → ORDERS_2.le L y (YELLOW_0.sup X L) →
      ∃ A, FINSET_1.isFinite A ∧ A ⊆ X ∧ ORDERS_2.le L x (YELLOW_0.sup A L)) :
    isWayBelow L x y := by
  intro D hDsub hDne hDdir hyD
  obtain ⟨A, hAf, hAD, hxA⟩ := hfin D hDsub hyD
  have hbd : ∃ d, d ∈ L.carrier ∧ d ∈ D ∧ LATTICE3.isSetLEThan L A d := by
    apply FINSET_1.sch_Finite (A := A) (P := fun B =>
      B ⊆ D → ∃ d, d ∈ L.carrier ∧ d ∈ D ∧ LATTICE3.isSetLEThan L B d) hAf
    · intro _
      obtain ⟨d, hdD⟩ := nonempty_exists hDne
      exact ⟨d, hDsub d hdD, hdD, fun _ _ h => (not_mem_empty _ h).elim⟩
    · intro a B _ _ hih hBaD
      have haD : a ∈ D := hBaD a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
      have hBD : B ⊆ D := fun z hz => hBaD z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
      obtain ⟨d1, hd1L, hd1D, hleB⟩ := hih hBD
      obtain ⟨d2, hd2L, hd2D, ha2, hd12⟩ := hDdir a d1 (hDsub a haD) hd1L haD hd1D
      refine ⟨d2, hd2L, hd2D, fun z hzL hzU => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hzU with hzB | hza
      · exact hL.2.2.2.1 z d1 d2 hzL hd1L hd2L (hleB z hzL hzB) hd12
      · rw [mem_singleton_iff.mp hza]; exact ha2
    · exact hAD
  obtain ⟨d, hdL, hdD, hAd⟩ := hbd
  have hexA := (YELLOW_0.th17 hc hL.2.2.2.2 A).1
  have hsupAd : ORDERS_2.le L (YELLOW_0.sup A L) d := (YELLOW_0.def9 hexA).2.2.1 d hdL hAd
  exact ⟨d, hdL, hdD, hL.2.2.2.1 x _ d hx (sup_mem hexA) hdL hxA hsupAd⟩

/-- Mizar `WAYBEL_3:20` (unlabeled): `x << y` implies `∀ I : Ideal, y ≤ sup I → x ∈ I`. -/
theorem th20 {L : RelStr.{u}} {x y I : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hxy : isWayBelow L x y) (hI : WAYBEL_0.isIdeal L I)
    (hyI : ORDERS_2.le L y (YELLOW_0.sup I L)) :
    x ∈ I := by
  obtain ⟨d, hdL, hdI, hxd⟩ := hxy I hI.1 hI.2.1 hI.2.2.2 hyI
  exact hI.2.2.1 d x hdL hx hdI hxd

/-- Mizar `WAYBEL_3:21` (`Th21`): in an up-complete poset, `(∀ I : Ideal, y ≤ sup I → x ∈ I) → x << y`. -/
theorem th21 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L)
    {x y : TarskiSet.{u}}
    (hI : ∀ I, WAYBEL_0.isIdeal L I → ORDERS_2.le L y (YELLOW_0.sup I L) → x ∈ I) :
    isWayBelow L x y := by
  intro D hDsub hDne hDdir hyD
  have hDownId : WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L D) := by
    refine ⟨fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1, ?_, ?_, ?_⟩
    · obtain ⟨d, hd⟩ := nonempty_exists hDne
      intro hemp
      have hm : d ∈ WAYBEL_0.downarrow L D :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨hDsub d hd, d, hDsub d hd, hP.1 d (hDsub d hd), hd⟩
      rw [hemp] at hm; exact not_mem_empty _ hm
    · intro a b haL hbL haD hba
      obtain ⟨_, d, hdL, had, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp haD
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨hbL, d, hdL, hP.2.1 b a d hbL haL hdL hba had, hdD⟩
    · intro a b haL hbL haD hbD
      obtain ⟨_, d1, hd1L, had1, hd1D⟩ := (AXIOMS.sep_iff _ _ _).mp haD
      obtain ⟨_, d2, hd2L, hbd2, hd2D⟩ := (AXIOMS.sep_iff _ _ _).mp hbD
      obtain ⟨d3, hd3L, hd3D, h13, h23⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
      exact ⟨d3, hd3L, (AXIOMS.sep_iff _ _ _).mpr ⟨hd3L, d3, hd3L, hP.1 d3 hd3L, hd3D⟩,
        hP.2.1 a d1 d3 haL hd1L hd3L had1 h13, hP.2.1 b d2 d3 hbL hd2L hd3L hbd2 h23⟩
  have hexD := upComplete_exSup hP.1 hP.2.2 hup hDsub hDne hDdir
  have hspD := YELLOW_0.def9 hexD
  have hsupeq : YELLOW_0.sup D L = YELLOW_0.sup (WAYBEL_0.downarrow L D) L :=
    ((YELLOW_0.th30 hP.2.2 hspD.1 (WAYBEL_0.downarrow L D)).mpr
      ⟨fun c hcL hcDown => by
        obtain ⟨_, d, hdL, hcd, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp hcDown
        exact hP.2.1 c d _ hcL hdL hspD.1 hcd (hspD.2.1 d hdL hdD),
       fun b hbL hbu => hspD.2.2.1 b hbL fun d hdL hdD =>
        hbu d hdL ((AXIOMS.sep_iff _ _ _).mpr ⟨hdL, d, hdL, hP.1 d hdL, hdD⟩)⟩).1
  rw [hsupeq] at hyD
  have hxDown : x ∈ WAYBEL_0.downarrow L D := hI (WAYBEL_0.downarrow L D) hDownId hyD
  obtain ⟨_, d, hdL, hxd, hdD⟩ := (AXIOMS.sep_iff _ _ _).mp hxDown
  exact ⟨d, hdL, hdD, hxd⟩

/-- Mizar `WAYBEL_3:22` (unlabeled, Remark 1.5(ii)): in a meet-continuous lower-bounded `LATTICE`,
    `x << y ↔ ∀ I : Ideal, y = sup I → x ∈ I`. -/
theorem th22 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hmc : WAYBEL_2.isMeetContinuous L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    isWayBelow L x y ↔ ∀ I, WAYBEL_0.isIdeal L I → y = YELLOW_0.sup I L → x ∈ I := by
  constructor
  · intro hxy I hI heq
    have hyI : ORDERS_2.le L y (YELLOW_0.sup I L) := by rw [← heq]; exact hL.2.2.1 y hy
    exact th20 hx hxy hI hyI
  · intro hcond
    apply th21 hL.2.2 hmc.1
    intro I hI hyI
    -- Consider J = { y / a : a ∈ I }, which is an ideal with sup J = y / sup I = y
    let J := YELLOW_4.subsetMeet L (TARSKI.singleton y) I
    have hJsub : J ⊆ L.carrier := YELLOW_4.subsetMeet_sub L (TARSKI.singleton y) I
    have hJne : J ≠ (∅ : TarskiSet.{u}) :=
      YELLOW_4.subsetMeet_nonempty hL.1 (singleton_sub hy) hI.1 (singleton_nonempty y) hI.2.1
    have hJdir : WAYBEL_0.isDirected L J :=
      YELLOW_4.subsetMeet_directed hL.2.2.2.1 hL.1 (singleton_directed hL.2.2.1 hy) hI.2.2.2
    have hJlow : WAYBEL_0.isLower L J := by
      intro a b haL hbL haJ hba
      obtain ⟨u, d, _, hdL, huy, hdI, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp haJ
      rw [mem_singleton_iff.mp huy] at haL hba
      have hm := LATTICE3.posetMeet_spec hL.1 hy hdL
      have hby : ORDERS_2.le L b y := hL.2.2.2.1 b _ y hbL hm.1 hy hba hm.2.1
      have hbd : ORDERS_2.le L b d := hL.2.2.2.1 b _ d hbL hm.1 hdL hba hm.2.2.1
      have hbI : b ∈ I := hI.2.2.1 d b hdL hbL hdI hbd
      have hyb : b = LATTICE3.posetMeet L y b := by
        rw [YELLOW_4.posetMeet_comm hL.2.2.2.2 hL.1 hy hbL]
        exact (YELLOW_0.th25 hL.2.2.2.2 hL.2.2.1 hL.1 hbL hy).mpr hby
      exact (YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨y, b, hy, hbL, mem_singleton_iff.mpr rfl, hbI, hyb⟩
    have hJId : WAYBEL_0.isIdeal L J := ⟨hJsub, hJne, hJlow, hJdir⟩
    have hexI := upComplete_exSup hL.2.2.1 hL.2.2.2.2 hmc.1 hI.1 hI.2.1 hI.2.2.2
    have hsupJ : y = YELLOW_0.sup J L :=
      WAYBEL_2.th45 hL.1 hL.2.2.1 hL.2.2.2.2 hmc.2 hy hI.1 hI.2.1 hI.2.2.2 (sup_mem hexI) hyI
    have hxJ : x ∈ J := hcond J hJId hsupJ
    obtain ⟨u, d, _, hdL, huy, hdI, heqx⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hxJ
    rw [mem_singleton_iff.mp huy] at heqx
    have hxd : ORDERS_2.le L x d := by rw [heqx]; exact (LATTICE3.posetMeet_spec hL.1 hy hdL).2.2.1
    exact hI.2.2.1 d x hdL hx hdI hxd

/-- Mizar `WAYBEL_3:23` (unlabeled): in a complete `LATTICE`, every element is compact iff
    every non-empty subset has a maximal element (ACC). -/
theorem th23 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L) :
    (∀ x, x ∈ L.carrier → isCompact L x) ↔
      ∀ X, X ⊆ L.carrier → X ≠ (∅ : TarskiSet.{u}) →
        ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ ∀ y, y ∈ L.carrier → y ∈ X → ¬ ORDERS_2.lt L x y := by
  have hup : WAYBEL_0.isUpComplete L := (WAYBEL_0.th75 hL.2.2.1 hL.2.2.2.2).mpr
    (fun D _ _ _ => (YELLOW_0.th17 hc hL.2.2.2.2 D).1)
  constructor
  · intro hall X hXsub hXne
    -- Prove by contradiction: if X has no maximal element, build a strictly increasing chain via Choice?
    -- Easier: use Zorn / Hausdorff or direct transfinite / sup-of-chains? Wait: we don't need Zorn!
    -- Actually in Mizar, Th23 uses an ω-sequence: pick x_0 ∈ X, x_{n+1} ∈ X with x_n < x_{n+1};
    -- then D = {x_n : n ∈ ω} is a non-empty chain (hence directed!), let s = sup D; since s is compact,
    -- s ≤ x_k for some k, contradicting x_k < x_{k+1} ≤ s!
    apply Classical.byContradiction
    intro hno
    have hstep : ∀ x, x ∈ X → ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ ORDERS_2.lt L x y := fun x hxX =>
      Classical.byContradiction fun h => hno ⟨x, hXsub x hxX, hxX, fun y hyL hyX hlt => h ⟨y, hyL, hyX, hlt⟩⟩
    obtain ⟨x0, hx0X⟩ := nonempty_exists hXne
    let next : TarskiSet.{u} → TarskiSet.{u} := fun x =>
      open Classical in
      if hx : x ∈ X then Classical.choose (hstep x hx) else x0
    have hnext_spec : ∀ x, x ∈ X → next x ∈ L.carrier ∧ next x ∈ X ∧ ORDERS_2.lt L x (next x) := by
      intro x hx
      classical
      dsimp only [next]
      rw [dite_eq_left hx]
      exact Classical.choose_spec (hstep x hx)
    let seq : Nat → TarskiSet.{u} := fun n => Nat.rec x0 (fun _ prev => next prev) n
    have hseqX : ∀ n, seq n ∈ X := fun n => by
      induction n with
      | zero => exact hx0X
      | succ k ih => exact (hnext_spec (seq k) ih).2.1
    have hseq_lt : ∀ n, ORDERS_2.lt L (seq n) (seq (n + 1)) := fun n =>
      (hnext_spec (seq n) (hseqX n)).2.2
    have hseq_le : ∀ m n, m ≤ n → ORDERS_2.le L (seq m) (seq n) := by
      intro m n hmn
      induction n with
      | zero =>
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
        rw [hm0]; exact hL.2.2.1 (seq 0) (hXsub _ (hseqX 0))
      | succ k ih =>
        rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
        · exact hL.2.2.1 _ (hXsub _ (hseqX (k + 1)))
        · exact hL.2.2.2.1 (seq m) (seq k) (seq (k + 1))
            (hXsub _ (hseqX m)) (hXsub _ (hseqX k)) (hXsub _ (hseqX (k + 1)))
            (ih (Nat.le_of_lt_succ hlt)) (hseq_lt k).1
    let D := AXIOMS.sep L.carrier (fun z => ∃ n : Nat, z = seq n)
    have hDsub : D ⊆ L.carrier := fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
    have hDne : D ≠ (∅ : TarskiSet.{u}) := fun hemp => by
      have hm : seq 0 ∈ D := (AXIOMS.sep_iff _ _ _).mpr ⟨hXsub _ (hseqX 0), 0, rfl⟩
      rw [hemp] at hm; exact not_mem_empty _ hm
    have hDdir : WAYBEL_0.isDirected L D := by
      intro a b _ _ haD hbD
      obtain ⟨_, m, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp haD
      obtain ⟨_, n, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hbD
      refine ⟨seq (max m n), hXsub _ (hseqX (max m n)),
        (AXIOMS.sep_iff _ _ _).mpr ⟨hXsub _ (hseqX (max m n)), max m n, rfl⟩,
        hseq_le m (max m n) (Nat.le_max_left m n),
        hseq_le n (max m n) (Nat.le_max_right m n)⟩
    have hexD := upComplete_exSup hL.2.2.1 hL.2.2.2.2 hup hDsub hDne hDdir
    have hspD := YELLOW_0.def9 hexD
    obtain ⟨d, hdL, hdD, hsd⟩ := hall (YELLOW_0.sup D L) hspD.1 D hDsub hDne hDdir (hL.2.2.1 _ hspD.1)
    obtain ⟨_, k, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hdD
    have hsk1 : ORDERS_2.le L (seq (k + 1)) (YELLOW_0.sup D L) :=
      hspD.2.1 (seq (k + 1)) (hXsub _ (hseqX (k + 1)))
        ((AXIOMS.sep_iff _ _ _).mpr ⟨hXsub _ (hseqX (k + 1)), k + 1, rfl⟩)
    have hle_back : ORDERS_2.le L (seq (k + 1)) (seq k) :=
      hL.2.2.2.1 _ _ _ (hXsub _ (hseqX (k + 1))) hspD.1 hdL hsk1 hsd
    exact (hseq_lt k).2 (hL.2.2.2.2 (seq k) (seq (k + 1)) hdL (hXsub _ (hseqX (k + 1))) (hseq_lt k).1 hle_back)
  · intro hmax x hxL D hDsub hDne hDdir hxD
    obtain ⟨m, hmL, hmD, hmmax⟩ := hmax D hDsub hDne
    have hDm : LATTICE3.isSetLEThan L D m := by
      intro d hdL hdD
      obtain ⟨c, hcL, hcD, hmc, hdc⟩ := hDdir m d hmL hdL hmD hdD
      have hmeq : m = c := Classical.byContradiction fun hne => hmmax c hcL hcD ⟨hmc, hne⟩
      rw [hmeq]; exact hdc
    have hexD := upComplete_exSup hL.2.2.1 hL.2.2.2.2 hup hDsub hDne hDdir
    have hsupm : ORDERS_2.le L (YELLOW_0.sup D L) m := (YELLOW_0.def9 hexD).2.2.1 m hmL hDm
    exact ⟨m, hmL, hmD, hL.2.2.2.1 x _ m hxL (sup_mem hexD) hmL hxD hsupm⟩

/-! ## Continuous Lattices (`Def5`–`Def6`, `Th24`–`Th26`) -/

/-- Mizar `WAYBEL_3:def 5` (`Def5`): `L is satisfying_axiom_of_approximation`. -/
def isSatisfyingAxiomOfApproximation (L : RelStr.{u}) : Prop :=
  ∀ x, x ∈ L.carrier → x = YELLOW_0.sup (waybelow L x) L

/-- Mizar `WAYBEL_3` registration: 1-element reflexive `RelStr` satisfies the axiom of approximation. -/
theorem reg_1element_approx {L : RelStr.{u}}
    (h1 : STRUCT_0.isTrivial L.toOneSorted) (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) :
    isSatisfyingAxiomOfApproximation L := by
  intro x hx
  have hex : YELLOW_0.exSupOf (waybelow L x) L :=
    ⟨x, hx, fun y hyL _ => (h1 y x hyL hx) ▸ hr x hx,
     fun b hbL _ => (h1 x b hx hbL) ▸ hr b hbL,
     fun u huL _ _ => h1 u x huL hx⟩
  have _ := hLne
  exact h1 x _ hx (sup_mem hex)

/-- Mizar `WAYBEL_3:def 6` (`Def6`): `L is continuous`. -/
def isContinuous (L : RelStr.{u}) : Prop :=
  (∀ x, x ∈ L.carrier → waybelow L x ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L (waybelow L x)) ∧
    WAYBEL_0.isUpComplete L ∧ isSatisfyingAxiomOfApproximation L

/-- Mizar `WAYBEL_3` registration: in a lower-bounded sup-semilattice,
    `up-complete ∧ satisfying_axiom_of_approximation → continuous`. -/
theorem reg_continuous_of_approx {L : RelStr.{u}} (hS : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) (hup : WAYBEL_0.isUpComplete L)
    (happ : isSatisfyingAxiomOfApproximation L) :
    isContinuous L :=
  ⟨fun x hx => ⟨reg_waybelow_nonempty hS.2.2.2 hlb x, reg_waybelow_directed hS.2 (Or.inl hS.1) hx⟩,
   hup, happ⟩

/-- Mizar `WAYBEL_3` registration: existence of a continuous complete strict `LATTICE`. -/
theorem reg_exists_continuous_complete_LATTICE :
    ∃ L : RelStr.{u}, ¬ STRUCT_0.isEmpty L.toOneSorted ∧ WAYBEL_0.isLATTICE L ∧
      LATTICE3.isCompletePoset L ∧ isContinuous L := by
  obtain ⟨L, hne, h1, hL⟩ := WAYBEL_2.reg_strict_1element_LATTICE
  have hup : WAYBEL_0.isUpComplete L := fun D _ _ _ => by
    obtain ⟨e, heL⟩ := nonempty_exists hne
    exact ⟨e, heL, fun c hc _ => (h1 c e hc heL) ▸ hL.2.2.1 e heL,
      fun b hb _ => (h1 e b heL hb) ▸ hL.2.2.1 b hb⟩
  have hlb : YELLOW_0.isLowerBounded L := by
    obtain ⟨e, heL⟩ := nonempty_exists hne
    exact ⟨e, heL, fun c hc _ => (h1 e c heL hc) ▸ hL.2.2.1 c hc⟩
  have hc : LATTICE3.isCompletePoset L := by
    apply YELLOW_2.th28 hne
    intro A _
    obtain ⟨e, heL⟩ := nonempty_exists hne
    exact ⟨e, heL, fun c hc _ => (h1 c e hc heL) ▸ hL.2.2.1 e heL,
      fun b hb _ => (h1 e b heL hb) ▸ hL.2.2.1 b hb, fun u hu _ _ => h1 u e hu heL⟩
  exact ⟨L, hne, hL, hc, reg_continuous_of_approx ⟨hL.2.1, hL.2.2⟩ hlb hup (reg_1element_approx h1 hne hL.2.2.1)⟩

/-- Mizar `WAYBEL_3:24` (unlabeled): in an up-complete semilattice where each `waybelow x` is
    non-empty directed, `L` satisfies the axiom of approximation iff
    `∀ x y, ¬ x ≤ y → ∃ u, u << x ∧ ¬ u ≤ y`. -/
theorem th24 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L) (hup : WAYBEL_0.isUpComplete L)
    (hwb : ∀ x, x ∈ L.carrier → waybelow L x ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L (waybelow L x)) :
    isSatisfyingAxiomOfApproximation L ↔
      ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ¬ ORDERS_2.le L x y →
        ∃ u, u ∈ L.carrier ∧ isWayBelow L u x ∧ ¬ ORDERS_2.le L u y := by
  constructor
  · intro happ x y hx hy hnxy
    have hwx := hwb x hx
    have hex := upComplete_exSup hS.2.1 hS.2.2.2 hup (waybelow_sub L x) hwx.1 hwx.2
    have hsp := YELLOW_0.def9 hex
    apply Classical.byContradiction
    intro hno
    have hle : LATTICE3.isSetLEThan L (waybelow L x) y := fun u huL huW =>
      Classical.byContradiction fun hn => hno ⟨u, huL, (th7 huL).mp huW, hn⟩
    have hxy : ORDERS_2.le L x y := by
      rw [happ x hx]
      exact hsp.2.2.1 y hy hle
    exact hnxy hxy
  · intro hsep x hx
    have hwx := hwb x hx
    have hex := upComplete_exSup hS.2.1 hS.2.2.2 hup (waybelow_sub L x) hwx.1 hwx.2
    have hsp := YELLOW_0.def9 hex
    have hle1 : ORDERS_2.le L (YELLOW_0.sup (waybelow L x) L) x :=
      hsp.2.2.1 x hx (th9 hS.2.1 hS.2.2.2 hx)
    have hle2 : ORDERS_2.le L x (YELLOW_0.sup (waybelow L x) L) :=
      Classical.byContradiction fun hn => by
        obtain ⟨u, huL, hux, hnle⟩ := hsep x _ hx hsp.1 hn
        exact hnle (hsp.2.1 u huL ((th7 huL).mpr hux))
    exact hS.2.2.2 x _ hx hsp.1 hle2 hle1

/-- Mizar `WAYBEL_3:25` (unlabeled): in a continuous `LATTICE`, `x ≤ y ↔ waybelow x ⊆ waybelow y`. -/
theorem th25 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hcont : isContinuous L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    ORDERS_2.le L x y ↔ waybelow L x ⊆ waybelow L y := by
  constructor
  · intro hxy; exact (th12 hL.2.2.1 hL.2.2.2.1 hx hy hxy).1
  · intro hsub
    have hwx := hcont.1 x hx
    have hex := upComplete_exSup hL.2.2.1 hL.2.2.2.2 hcont.2.1 (waybelow_sub L x) hwx.1 hwx.2
    rw [hcont.2.2 x hx]
    exact (YELLOW_0.def9 hex).2.2.1 y hy fun u huL huW => th1 hL.2.2.1 hL.2.2.2.2 hy ((th7 huL).mp (hsub u huW))

/-- Mizar `WAYBEL_3` registration: a complete non-empty chain satisfies the axiom of approximation. -/
theorem reg_complete_chain_approx {L : RelStr.{u}} (hC : WAYBEL_0.isChain L)
    (hc : LATTICE3.isCompletePoset L) :
    isSatisfyingAxiomOfApproximation L := by
  have hup : WAYBEL_0.isUpComplete L := (WAYBEL_0.th75 hC.2.2.1 hC.2.2.2.2).mpr
    (fun D _ _ _ => (YELLOW_0.th17 hc hC.2.2.2.2 D).1)
  intro x hx
  have hex := (YELLOW_0.th17 hc hC.2.2.2.2 (waybelow L x)).1
  have hsp := YELLOW_0.def9 hex
  have hle1 : ORDERS_2.le L (YELLOW_0.sup (waybelow L x) L) x :=
    hsp.2.2.1 x hx (th9 hC.2.2.1 hC.2.2.2.2 hx)
  -- Either sup (waybelow x) = x, or sup (waybelow x) < x.
  -- In the latter case, let y = sup (waybelow x) < x. Then y << x (by Th13!), so y ∈ waybelow x.
  -- Wait: if y < x, is there any z with y < z < x? If so z ∈ waybelow x so z ≤ y, contradiction!
  -- If there is NO z with y < z < x, then x is compact! So x ∈ waybelow x, hence x ≤ y, contradiction!
  by_cases heq : x = YELLOW_0.sup (waybelow L x) L
  · exact heq
  · exfalso
    have hlt : ORDERS_2.lt L (YELLOW_0.sup (waybelow L x) L) x := ⟨hle1, fun h => heq h.symm⟩
    by_cases hmid : ∃ z, z ∈ L.carrier ∧ ORDERS_2.lt L (YELLOW_0.sup (waybelow L x) L) z ∧ ORDERS_2.lt L z x
    · obtain ⟨z, hzL, hsz, hzx⟩ := hmid
      have hzW : z ∈ waybelow L x := (th7 hzL).mpr (th13 hC hup hzL hx hzx)
      have hzs : ORDERS_2.le L z (YELLOW_0.sup (waybelow L x) L) := hsp.2.1 z hzL hzW
      exact hsz.2 (hC.2.2.2.2 _ z hsp.1 hzL hsz.1 hzs)
    · -- No element strictly between sup(waybelow x) and x, so x is compact!
      have hxcomp : isWayBelow L x x := by
        intro D hDsub hDne hDdir hxD
        have hexD := (YELLOW_0.th17 hc hC.2.2.2.2 D).1
        have hspD := YELLOW_0.def9 hexD
        apply Classical.byContradiction
        intro hno
        have hle_s : LATTICE3.isSetLEThan L D (YELLOW_0.sup (waybelow L x) L) := by
          intro d hdL hdD
          rcases hC.1 x d hx hdL with hxd | hdx
          · exact (hno ⟨d, hdL, hdD, hxd⟩).elim
          · have hdxlt : ORDERS_2.lt L d x := ⟨hdx, fun heq' => hno ⟨d, hdL, hdD, heq' ▸ hC.2.2.1 x hx⟩⟩
            rcases hC.1 (YELLOW_0.sup (waybelow L x) L) d hsp.1 hdL with hsd | hds
            · by_cases hdeq : YELLOW_0.sup (waybelow L x) L = d
              · rw [← hdeq]; exact hC.2.2.1 _ hsp.1
              · exact (hmid ⟨d, hdL, ⟨hsd, hdeq⟩, hdxlt⟩).elim
            · exact hds
        have hsupDs : ORDERS_2.le L (YELLOW_0.sup D L) (YELLOW_0.sup (waybelow L x) L) :=
          hspD.2.2.1 _ hsp.1 hle_s
        have hxs : ORDERS_2.le L x (YELLOW_0.sup (waybelow L x) L) :=
          hC.2.2.2.1 x _ _ hx hspD.1 hsp.1 hxD hsupDs
        exact heq (hC.2.2.2.2 x _ hx hsp.1 hxs hle1)
      have hxW : x ∈ waybelow L x := (th7 hx).mpr hxcomp
      have hxs : ORDERS_2.le L x (YELLOW_0.sup (waybelow L x) L) := hsp.2.1 x hx hxW
      exact heq (hC.2.2.2.2 x _ hx hsp.1 hxs hle1)

/-- Mizar `WAYBEL_3:26` (unlabeled): in a complete `LATTICE`, if every element is compact,
    then `L` satisfies the axiom of approximation. -/
theorem th26 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hc : LATTICE3.isCompletePoset L)
    (hall : ∀ x, x ∈ L.carrier → isCompact L x) :
    isSatisfyingAxiomOfApproximation L := by
  intro x hx
  have hex := (YELLOW_0.th17 hc hL.2.2.2.2 (waybelow L x)).1
  have hsp := YELLOW_0.def9 hex
  exact hL.2.2.2.2 x _ hx hsp.1
    (hsp.2.1 x hx ((th7 hx).mpr (hall x hx)))
    (hsp.2.2.1 x hx (th9 hL.2.2.1 hL.2.2.2.2 hx))


/-! ## The Way-Below Relation in Directed Powers (`Def7`–`Def8`, `Th27`–`Th33`) -/

/-- Mizar `WAYBEL_3:def 7` (`Def7`): `f is non-Empty`. -/
def isNonEmptyYielding (f : TarskiSet.{u}) : Prop :=
  ∀ v, v ∈ RELAT_1.rng f → ∀ R : RelStr.{u}, v = ORDERS_3.encodeRelStr R →
    ¬ STRUCT_0.isEmpty R.toOneSorted

/-- Mizar `WAYBEL_3:def 8` (`Def8`): `f is reflexive-yielding`. -/
def isReflexiveYielding (f : TarskiSet.{u}) : Prop :=
  ∀ v, v ∈ RELAT_1.rng f → ∀ R : RelStr.{u}, v = ORDERS_3.encodeRelStr R →
    ORDERS_2.isReflexive R

/-- Decode `J.i` as a `RelStr` when `J` is `RelStr`-yielding. -/
noncomputable def relAt (J i : TarskiSet.{u}) : RelStr.{u} :=
  open Classical in
  if h : ∃ R : RelStr.{u}, FUNCT_1.apply J i = ORDERS_3.encodeRelStr R
  then Classical.choose h
  else YELLOW_1.InclPoset (∅ : TarskiSet.{u})

theorem relAt_spec {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J) (hi : i ∈ I) :
    FUNCT_1.apply J i = ORDERS_3.encodeRelStr (relAt J i) := by
  classical
  have hex := YELLOW_1.relStrYielding_apply hJ hRY hi
  unfold relAt
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem relAt_nonempty {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : isNonEmptyYielding J) (hi : i ∈ I) :
    ¬ STRUCT_0.isEmpty (relAt J i).toOneSorted := by
  have hmem : FUNCT_1.apply J i ∈ RELAT_1.rng J :=
    (FUNCT_1.def3 hJ.1.2).mpr ⟨i, hJ.2.symm ▸ hi, rfl⟩
  exact hNE _ hmem (relAt J i) (relAt_spec hJ hRY hi)

theorem relAt_reflexive {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hRF : isReflexiveYielding J) (hi : i ∈ I) :
    ORDERS_2.isReflexive (relAt J i) := by
  have hmem : FUNCT_1.apply J i ∈ RELAT_1.rng J :=
    (FUNCT_1.def3 hJ.1.2).mpr ⟨i, hJ.2.symm ▸ hi, rfl⟩
  exact hRF _ hmem (relAt J i) (relAt_spec hJ hRY hi)

/-- Helper: `(PRALG_1.Carrier I J).i = (relAt J i).carrier`. -/
private theorem carrier_apply_eq {I J i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J) (hi : i ∈ I) :
    FUNCT_1.apply (PRALG_1.Carrier I J) i = (relAt J i).carrier := by
  have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hJ.1 hRY
  have hd := PRALG_1.def13 hJ h1s
  obtain ⟨R, tag, hEq, hCar⟩ := hd.2 i hi
  have h1 := (XTUPLE_0.th1 (hEq.symm.trans (relAt_spec hJ hRY hi))).1
  rw [hCar, h1]

/-- Helper: build a function `g ∈ product I J` from a Lean family `F : TarskiSet → TarskiSet`. -/
private theorem mkProdFunc_mem {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (F : TarskiSet.{u} → TarskiSet.{u})
    (hF : ∀ i, i ∈ I → F i ∈ (relAt J i).carrier) :
    ∃ f, f ∈ (YELLOW_1.product I J).carrier ∧ FUNCT_1.isFunction f ∧ RELAT_1.dom f = I ∧
      ∀ i, i ∈ I → FUNCT_1.apply f i = F i := by
  have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hJ.1 hRY
  have hC := (PRALG_1.def13 hJ h1s).1
  let U := TARSKI.union (RELAT_1.rng (PRALG_1.Carrier I J))
  let f := WAYBEL_2.mkFunc I U F
  have hFU : ∀ i, i ∈ I → F i ∈ U := fun i hi => by
    have hCi : FUNCT_1.apply (PRALG_1.Carrier I J) i ∈ RELAT_1.rng (PRALG_1.Carrier I J) :=
      (FUNCT_1.def3 hC.1.2).mpr ⟨i, hC.2.symm ▸ hi, rfl⟩
    exact (TARSKI.def4 _ _).mpr ⟨_, (carrier_apply_eq hJ hRY hi).symm ▸ hF i hi, hCi⟩
  have hffn := WAYBEL_2.mkFunc_isFunctionOf hFU
  have hdom : RELAT_1.dom f = I := by
    apply TARSKI.extensionality
    intro i
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨_, hp⟩
      obtain ⟨x, hxI, hpeq⟩ := ((AXIOMS.sep_iff _ _ _).mp hp).2
      rw [(XTUPLE_0.th1 hpeq).1]; exact hxI
    · intro hi
      exact ⟨F i, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hi, hFU i hi⟩, i, hi, rfl⟩⟩
  have hmem : f ∈ CARD_3.product (PRALG_1.Carrier I J) := by
    refine (CARD_3.th9 hC.1 hffn.1.1).mpr ⟨by rw [hdom, hC.2], fun i hi => ?_⟩
    rw [hC.2] at hi
    rw [WAYBEL_2.mkFunc_apply hFU hi, carrier_apply_eq hJ hRY hi]
    exact hF i hi
  exact ⟨f, hmem, hffn.1.1, hdom, fun i hi => WAYBEL_2.mkFunc_apply hFU hi⟩

/-- Mizar `WAYBEL_3` registration: existence of a `RelStr`-yielding non-Empty reflexive-yielding
    `ManySortedSet of I`. -/
theorem reg_exists_nonempty_reflexive_yielding (I : TarskiSet.{u}) :
    ∃ J : TarskiSet.{u}, PBOOLE.isManySortedSet I J ∧ YELLOW_1.isRelStrYielding J ∧
      isNonEmptyYielding J ∧ isReflexiveYielding J := by
  obtain ⟨L, hLne, _, hL⟩ := WAYBEL_2.reg_strict_1element_LATTICE
  refine ⟨FUNCOP_1.mapsTo I (ORDERS_3.encodeRelStr L),
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hv
    exact ⟨L, FUNCOP_1.th7 ((FUNCOP_1.th13 I _).1 ▸ hx)⟩
  · intro v hv R hR
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hv
    have hEq : ORDERS_3.encodeRelStr L = ORDERS_3.encodeRelStr R :=
      (FUNCOP_1.th7 ((FUNCOP_1.th13 I _).1 ▸ hx)).symm.trans hR
    rw [← ORDERS_3.encodeRelStr_inj hEq]; exact hLne
  · intro v hv R hR
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction I _).2).mp hv
    have hEq : ORDERS_3.encodeRelStr L = ORDERS_3.encodeRelStr R :=
      (FUNCOP_1.th7 ((FUNCOP_1.th13 I _).1 ▸ hx)).symm.trans hR
    rw [← ORDERS_3.encodeRelStr_inj hEq]; exact hL.2.2.1

/-- Mizar `WAYBEL_3` registration: `product I J` is non-empty for non-Empty `RelStr`-yielding `J`. -/
theorem reg_product_nonempty {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : isNonEmptyYielding J) :
    ¬ STRUCT_0.isEmpty (YELLOW_1.product I J).toOneSorted := by
  classical
  let F : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (nonempty_exists (relAt_nonempty hJ hRY hNE hi)) else (∅ : TarskiSet.{u})
  have hF : ∀ i, i ∈ I → F i ∈ (relAt J i).carrier := fun i hi => by
    dsimp only [F]; rw [dite_eq_left hi]
    exact Classical.choose_spec (nonempty_exists (relAt_nonempty hJ hRY hNE hi))
  obtain ⟨f, hfmem, _, _, _⟩ := mkProdFunc_mem hJ hRY F hF
  intro hemp
  rw [hemp] at hfmem
  exact not_mem_empty _ hfmem

/-- Mizar `WAYBEL_3:27` (`Th27`): `x ∈ (product I J).carrier ↔ dom x = I ∧ ∀ i ∈ I, x.i ∈ (J.i).carrier`. -/
theorem th27 {I J x : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J) :
    x ∈ (YELLOW_1.product I J).carrier ↔
      FUNCT_1.isFunction x ∧ RELAT_1.dom x = I ∧
        ∀ i, i ∈ I → FUNCT_1.apply x i ∈ (relAt J i).carrier := by
  have h1s := YELLOW_1.isRelStrYielding_to_isOneSortedYielding hJ.1 hRY
  have hC := (PRALG_1.def13 hJ h1s).1
  change x ∈ CARD_3.product (PRALG_1.Carrier I J) ↔ _
  rw [CARD_3.def5 hC.1]
  constructor
  · rintro ⟨g, hg, rfl, hdom, hall⟩
    rw [hC.2] at hdom
    exact ⟨hg, hdom, fun i hi => (carrier_apply_eq hJ hRY hi) ▸ hall i (hC.2.symm ▸ hi)⟩
  · rintro ⟨hx, hdom, hall⟩
    refine ⟨x, hx, rfl, by rw [hdom, hC.2], fun i hi => ?_⟩
    rw [hC.2] at hi
    exact (carrier_apply_eq hJ hRY hi).symm ▸ hall i hi

/-- Mizar `WAYBEL_3:28` (`Th28`): in `product I J`, `x ≤ y ↔ ∀ i ∈ I, x.i ≤ y.i`. -/
theorem th28 {I J x y : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hx : x ∈ (YELLOW_1.product I J).carrier) (hy : y ∈ (YELLOW_1.product I J).carrier) :
    ORDERS_2.le (YELLOW_1.product I J) x y ↔
      ∀ i, i ∈ I → ORDERS_2.le (relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply y i) := by
  have hx' := (th27 hJ hRY).mp hx
  have hy' := (th27 hJ hRY).mp hy
  rw [YELLOW_1.def4 hx hy]
  constructor
  · rintro ⟨f, g, _, _, rfl, rfl, hall⟩ i hi
    obtain ⟨R, hR, _, _, hle⟩ := hall i hi
    have hReq : R = relAt J i := ORDERS_3.encodeRelStr_inj (hR.symm.trans (relAt_spec hJ hRY hi))
    exact hReq ▸ hle
  · intro hall
    refine ⟨x, y, hx'.1, hy'.1, rfl, rfl, fun i hi =>
      ⟨relAt J i, relAt_spec hJ hRY hi, hx'.2.2 i hi, hy'.2.2 i hi, hall i hi⟩⟩

/-- Mizar `WAYBEL_3` registration: `product I J` is reflexive when `J` is reflexive-yielding. -/
theorem reg_product_reflexive {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hRF : isReflexiveYielding J) :
    ORDERS_2.isReflexive (YELLOW_1.product I J) := fun _ hx =>
  (th28 hJ hRY hx hx).mpr fun i hi =>
    relAt_reflexive hJ hRY hRF hi _ (((th27 hJ hRY).mp hx).2.2 i hi)

/-- Mizar `WAYBEL_3:29` (`Th29`): `product I J` is transitive if each `J.i` is transitive. -/
theorem th29 {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (ht : ∀ i, i ∈ I → ORDERS_2.isTransitive (relAt J i)) :
    ORDERS_2.isTransitive (YELLOW_1.product I J) := fun _ _ _ hx hy hz hxy hyz =>
  (th28 hJ hRY hx hz).mpr fun i hi =>
    ht i hi _ _ _ (((th27 hJ hRY).mp hx).2.2 i hi) (((th27 hJ hRY).mp hy).2.2 i hi)
      (((th27 hJ hRY).mp hz).2.2 i hi)
      ((th28 hJ hRY hx hy).mp hxy i hi) ((th28 hJ hRY hy hz).mp hyz i hi)

/-- Mizar `WAYBEL_3:30` (`Th30`): `product I J` is antisymmetric if each `J.i` is antisymmetric. -/
theorem th30 {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (ha : ∀ i, i ∈ I → ORDERS_2.isAntisymmetric (relAt J i)) :
    ORDERS_2.isAntisymmetric (YELLOW_1.product I J) := fun x y hx hy hxy hyx => by
  have hx' := (th27 hJ hRY).mp hx
  have hy' := (th27 hJ hRY).mp hy
  refine FUNCT_1.th2 hx'.1 hy'.1 (hx'.2.1.trans hy'.2.1.symm) fun i hi => ?_
  rw [hx'.2.1] at hi
  exact ha i hi _ _ (hx'.2.2 i hi) (hy'.2.2 i hi)
    ((th28 hJ hRY hx hy).mp hxy i hi) ((th28 hJ hRY hy hx).mp hyx i hi)

/-- Helper: membership in `CARD_3.pi X i` for `X ⊆ (product I J).carrier`. -/
private theorem mem_pi_iff {I J X i y : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier) :
    y ∈ CARD_3.pi X i ↔ ∃ f, f ∈ X ∧ y = FUNCT_1.apply f i := by
  rw [CARD_3.def6]
  constructor
  · rintro ⟨f, _, hfX, rfl⟩; exact ⟨f, hfX, rfl⟩
  · rintro ⟨f, hfX, rfl⟩; exact ⟨f, ((th27 hJ hRY).mp (hXsub f hfX)).1, hfX, rfl⟩

/-- Mizar `WAYBEL_3:31` (`Th31`): if each `J.i` is a complete `LATTICE`,
    then `product I J` is a complete `LATTICE`. -/
theorem th31 {I J : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : isNonEmptyYielding J) (hRF : isReflexiveYielding J)
    (hCL : ∀ i, i ∈ I → WAYBEL_0.isLATTICE (relAt J i) ∧ LATTICE3.isCompletePoset (relAt J i)) :
    WAYBEL_0.isLATTICE (YELLOW_1.product I J) ∧ LATTICE3.isCompletePoset (YELLOW_1.product I J) := by
  have hP : ORDERS_2.isPoset (YELLOW_1.product I J) :=
    ⟨reg_product_reflexive hJ hRY hRF,
     th29 hJ hRY (fun i hi => (hCL i hi).1.2.2.2.1),
     th30 hJ hRY (fun i hi => (hCL i hi).1.2.2.2.2)⟩
  have hne : ¬ STRUCT_0.isEmpty (YELLOW_1.product I J).toOneSorted :=
    reg_product_nonempty hJ hRY hNE
  have hcomp : LATTICE3.isCompletePoset (YELLOW_1.product I J) := by
    intro X
    let X' := X ∩ (YELLOW_1.product I J).carrier
    have hX'sub : X' ⊆ (YELLOW_1.product I J).carrier := fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
    let F : TarskiSet.{u} → TarskiSet.{u} := fun i => YELLOW_0.sup (CARD_3.pi X' i) (relAt J i)
    have hF : ∀ i, i ∈ I → F i ∈ (relAt J i).carrier := fun i hi =>
      sup_mem (YELLOW_0.th17 (hCL i hi).2 (hCL i hi).1.2.2.2.2 (CARD_3.pi X' i)).1
    obtain ⟨s, hsC, _, _, hsApp⟩ := mkProdFunc_mem hJ hRY F hF
    refine ⟨s, hsC, ?_, ?_⟩
    · intro x hxC hxX
      have hxX' : x ∈ X' := (XBOOLE_0.def4 _ _ _).mpr ⟨hxX, hxC⟩
      refine (th28 hJ hRY hxC hsC).mpr fun i hi => ?_
      rw [hsApp i hi]
      have hex := (YELLOW_0.th17 (hCL i hi).2 (hCL i hi).1.2.2.2.2 (CARD_3.pi X' i)).1
      exact (YELLOW_0.def9 hex).2.1 _ (((th27 hJ hRY).mp hxC).2.2 i hi)
        ((mem_pi_iff hJ hRY hX'sub).mpr ⟨x, hxX', rfl⟩)
    · intro b hbC hbu
      refine (th28 hJ hRY hsC hbC).mpr fun i hi => ?_
      rw [hsApp i hi]
      have hex := (YELLOW_0.th17 (hCL i hi).2 (hCL i hi).1.2.2.2.2 (CARD_3.pi X' i)).1
      apply (YELLOW_0.def9 hex).2.2.1 _ (((th27 hJ hRY).mp hbC).2.2 i hi)
      intro c _ hcpi
      obtain ⟨f, hfX', rfl⟩ := (mem_pi_iff hJ hRY hX'sub).mp hcpi
      obtain ⟨hfX, hfC⟩ := (XBOOLE_0.def4 _ _ _).mp hfX'
      exact (th28 hJ hRY hfC hbC).mp (hbu f hfC hfX) i hi
  have hI : LATTICE3.withInfima (YELLOW_1.product I J) := ⟨hne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hcomp hP.2.2 (TARSKI.upair a b)).2
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hc hca hcb => hgr c hc fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hca) (· ▸ hcb)⟩⟩
  have hS : LATTICE3.withSuprema (YELLOW_1.product I J) := ⟨hne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hcomp hP.2.2 (TARSKI.upair a b)).1
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hc hac hbc => hgr c hc fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hac) (· ▸ hbc)⟩⟩
  exact ⟨⟨hI, hS, hP⟩, hcomp⟩

/-- Mizar `WAYBEL_3:32` (`Th32`): in `product I J` of complete lattices, `(sup X).i = sup pi(X, i)`. -/
theorem th32 {I J X i : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : isNonEmptyYielding J) (hRF : isReflexiveYielding J)
    (hCL : ∀ j, j ∈ I → WAYBEL_0.isLATTICE (relAt J j) ∧ LATTICE3.isCompletePoset (relAt J j))
    (hXsub : X ⊆ (YELLOW_1.product I J).carrier) (hi : i ∈ I) :
    FUNCT_1.apply (YELLOW_0.sup X (YELLOW_1.product I J)) i = YELLOW_0.sup (CARD_3.pi X i) (relAt J i) := by
  have ⟨hL, hcomp⟩ := th31 hJ hRY hNE hRF hCL
  let F : TarskiSet.{u} → TarskiSet.{u} := fun j => YELLOW_0.sup (CARD_3.pi X j) (relAt J j)
  have hF : ∀ j, j ∈ I → F j ∈ (relAt J j).carrier := fun j hj =>
    sup_mem (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (CARD_3.pi X j)).1
  obtain ⟨s, hsC, _, _, hsApp⟩ := mkProdFunc_mem hJ hRY F hF
  have hsEq : s = YELLOW_0.sup X (YELLOW_1.product I J) := by
    refine ((YELLOW_0.th30 hL.2.2.2.2 hsC X).mpr ⟨?_, ?_⟩).1
    · intro x hxC hxX
      refine (th28 hJ hRY hxC hsC).mpr fun j hj => ?_
      rw [hsApp j hj]
      have hex := (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (CARD_3.pi X j)).1
      exact (YELLOW_0.def9 hex).2.1 _ (((th27 hJ hRY).mp hxC).2.2 j hj)
        ((mem_pi_iff hJ hRY hXsub).mpr ⟨x, hxX, rfl⟩)
    · intro b hbC hbu
      refine (th28 hJ hRY hsC hbC).mpr fun j hj => ?_
      rw [hsApp j hj]
      have hex := (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (CARD_3.pi X j)).1
      apply (YELLOW_0.def9 hex).2.2.1 _ (((th27 hJ hRY).mp hbC).2.2 j hj)
      intro c _ hcpi
      obtain ⟨f, hfX, rfl⟩ := (mem_pi_iff hJ hRY hXsub).mp hcpi
      exact (th28 hJ hRY (hXsub f hfX) hbC).mp (hbu f (hXsub f hfX) hfX) j hj
  have _ := hcomp
  rw [← hsEq, hsApp i hi]

/-- Mizar `WAYBEL_3:33` (unlabeled): characterization of `x << y` in `product I J` of complete lattices:
    `x << y ↔ (∀ i ∈ I, x.i << y.i) ∧ ∃ K ⊆ I finite, ∀ i ∈ I \ K, x.i = Bottom (J.i)`. -/
theorem th33 {I J x y : TarskiSet.{u}}
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : isNonEmptyYielding J) (hRF : isReflexiveYielding J)
    (hCL : ∀ i, i ∈ I → WAYBEL_0.isLATTICE (relAt J i) ∧ LATTICE3.isCompletePoset (relAt J i))
    (hx : x ∈ (YELLOW_1.product I J).carrier) (hy : y ∈ (YELLOW_1.product I J).carrier) :
    isWayBelow (YELLOW_1.product I J) x y ↔
      (∀ i, i ∈ I → isWayBelow (relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply y i)) ∧
        ∃ K, FINSET_1.isFinite K ∧ K ⊆ I ∧
          ∀ i, i ∈ I → i ∉ K → FUNCT_1.apply x i = YELLOW_0.Bottom (relAt J i) := by
  have ⟨hL, hcomp⟩ := th31 hJ hRY hNE hRF hCL
  have hBotMem : ∀ i, i ∈ I → YELLOW_0.Bottom (relAt J i) ∈ (relAt J i).carrier := fun i hi =>
    sup_mem (YELLOW_0.th17 (hCL i hi).2 (hCL i hi).1.2.2.2.2 (∅ : TarskiSet.{u})).1
  have hBotLe : ∀ i, i ∈ I → ∀ z, z ∈ (relAt J i).carrier →
      ORDERS_2.le (relAt J i) (YELLOW_0.Bottom (relAt J i)) z := fun i hi z hz =>
    (YELLOW_0.def9 (YELLOW_0.th17 (hCL i hi).2 (hCL i hi).1.2.2.2.2 (∅ : TarskiSet.{u})).1).2.2.1
      z hz (fun _ _ h => (not_mem_empty _ h).elim)
  constructor
  · intro hxy
    constructor
    · -- (1) For each i ∈ I, x.i << y.i
      intro i hi D hDsub hDne hDdir hyiD
      -- Define D' directly by separation over (product I J).carrier
      classical
      let D' := AXIOMS.sep (YELLOW_1.product I J).carrier
        (fun f => FUNCT_1.apply f i ∈ D ∧ ∀ j, j ∈ I → j ≠ i → FUNCT_1.apply f j = FUNCT_1.apply y j)
      have hD'sub : D' ⊆ (YELLOW_1.product I J).carrier := fun _ hf => ((AXIOMS.sep_iff _ _ _).mp hf).1
      have hmkD' : ∀ d, d ∈ D → ∃ f, f ∈ D' ∧ FUNCT_1.apply f i = d := fun d hdD => by
        obtain ⟨f, hfC, _, _, hfApp⟩ := mkProdFunc_mem hJ hRY
          (fun j => if j = i then d else FUNCT_1.apply y j)
          (fun j hj => by
            split
            · next heq => rw [heq]; exact hDsub d hdD
            · exact ((th27 hJ hRY).mp hy).2.2 j hj)
        refine ⟨f, (AXIOMS.sep_iff _ _ _).mpr ⟨hfC, ?_, ?_⟩, ?_⟩
        · rw [hfApp i hi, ite_eq_left rfl]; exact hdD
        · intro j hj hne; rw [hfApp j hj, ite_eq_right hne]
        · rw [hfApp i hi, ite_eq_left rfl]
      have hD'ne : D' ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨d, hdD⟩ := nonempty_exists hDne
        obtain ⟨f, hfD', _⟩ := hmkD' d hdD
        intro hemp; rw [hemp] at hfD'; exact not_mem_empty _ hfD'
      have hD'dir : WAYBEL_0.isDirected (YELLOW_1.product I J) D' := by
        intro f1 f2 hf1C hf2C hf1D' hf2D'
        obtain ⟨_, hf1i, hf1rest⟩ := (AXIOMS.sep_iff _ _ _).mp hf1D'
        obtain ⟨_, hf2i, hf2rest⟩ := (AXIOMS.sep_iff _ _ _).mp hf2D'
        obtain ⟨d3, _, hd3D, h13, h23⟩ :=
          hDdir _ _ (hDsub _ hf1i) (hDsub _ hf2i) hf1i hf2i
        obtain ⟨f3, hf3D', hf3i⟩ := hmkD' d3 hd3D
        have hf3C := hD'sub f3 hf3D'
        have hf3rest := ((AXIOMS.sep_iff _ _ _).mp hf3D').2.2
        refine ⟨f3, hf3C, hf3D', ?_, ?_⟩
        · refine (th28 hJ hRY hf1C hf3C).mpr fun j hj => ?_
          by_cases hji : j = i
          · rw [hji, hf3i]; exact h13
          · rw [hf1rest j hj hji, hf3rest j hj hji]
            exact (hCL j hj).1.2.2.1 _ (((th27 hJ hRY).mp hy).2.2 j hj)
        · refine (th28 hJ hRY hf2C hf3C).mpr fun j hj => ?_
          by_cases hji : j = i
          · rw [hji, hf3i]; exact h23
          · rw [hf2rest j hj hji, hf3rest j hj hji]
            exact (hCL j hj).1.2.2.1 _ (((th27 hJ hRY).mp hy).2.2 j hj)
      have hpiEq : CARD_3.pi D' i = D := by
        apply TARSKI.extensionality
        intro z
        rw [mem_pi_iff hJ hRY hD'sub]
        constructor
        · rintro ⟨f, hfD', rfl⟩; exact ((AXIOMS.sep_iff _ _ _).mp hfD').2.1
        · intro hzD; obtain ⟨f, hfD', hfi⟩ := hmkD' z hzD; exact ⟨f, hfD', hfi.symm⟩
      have hysup : ORDERS_2.le (YELLOW_1.product I J) y (YELLOW_0.sup D' (YELLOW_1.product I J)) := by
        have hsupC := sup_mem (YELLOW_0.th17 hcomp hL.2.2.2.2 D').1
        refine (th28 hJ hRY hy hsupC).mpr fun j hj => ?_
        rw [th32 hJ hRY hNE hRF hCL hD'sub hj]
        by_cases hji : j = i
        · rw [hji, hpiEq]; exact hyiD
        · obtain ⟨f, hfD'⟩ := nonempty_exists hD'ne
          have hfj : FUNCT_1.apply f j = FUNCT_1.apply y j := ((AXIOMS.sep_iff _ _ _).mp hfD').2.2 j hj hji
          have hexj := (YELLOW_0.th17 (hCL j hj).2 (hCL j hj).1.2.2.2.2 (CARD_3.pi D' j)).1
          exact (YELLOW_0.def9 hexj).2.1 _ (((th27 hJ hRY).mp hy).2.2 j hj)
            ((mem_pi_iff hJ hRY hD'sub).mpr ⟨f, hfD', hfj.symm⟩)
      obtain ⟨f, hfC, hfD', hxf⟩ := hxy D' hD'sub hD'ne hD'dir hysup
      exact ⟨FUNCT_1.apply f i, hDsub _ ((AXIOMS.sep_iff _ _ _).mp hfD').2.1,
        ((AXIOMS.sep_iff _ _ _).mp hfD').2.1, (th28 hJ hRY hx hfC).mp hxf i hi⟩
    · -- (2) Finite support K: consider D = { f_K : K ∈ Fin I } where f_K = y on K, Bottom outside K
      let D := AXIOMS.sep (YELLOW_1.product I J).carrier
        (fun f => ∃ K, K ∈ FINSUB_1.Fin I ∧
          (∀ i, i ∈ K → FUNCT_1.apply f i = FUNCT_1.apply y i) ∧
          (∀ i, i ∈ I → i ∉ K → FUNCT_1.apply f i = YELLOW_0.Bottom (relAt J i)))
      have hDsub : D ⊆ (YELLOW_1.product I J).carrier := fun _ hf => ((AXIOMS.sep_iff _ _ _).mp hf).1
      have hmkK : ∀ K, K ∈ FINSUB_1.Fin I → ∃ f, f ∈ D ∧
          (∀ i, i ∈ K → FUNCT_1.apply f i = FUNCT_1.apply y i) ∧
          (∀ i, i ∈ I → i ∉ K → FUNCT_1.apply f i = YELLOW_0.Bottom (relAt J i)) := fun K hK => by
        classical
        obtain ⟨f, hfC, _, _, hfApp⟩ := mkProdFunc_mem hJ hRY
          (fun i => if i ∈ K then FUNCT_1.apply y i else YELLOW_0.Bottom (relAt J i))
          (fun i hi => by
            split
            · exact ((th27 hJ hRY).mp hy).2.2 i hi
            · exact hBotMem i hi)
        have hKsub : K ⊆ I := ((FINSUB_1.def5 I K).mp hK).1
        have h1 : ∀ i, i ∈ K → FUNCT_1.apply f i = FUNCT_1.apply y i := fun i hiK => by
          rw [hfApp i (hKsub i hiK), ite_eq_left hiK]
        have h2 : ∀ i, i ∈ I → i ∉ K → FUNCT_1.apply f i = YELLOW_0.Bottom (relAt J i) := fun i hiI hniK => by
          rw [hfApp i hiI, ite_eq_right hniK]
        exact ⟨f, (AXIOMS.sep_iff _ _ _).mpr ⟨hfC, K, hK, h1, h2⟩, h1, h2⟩
      have hDne : D ≠ (∅ : TarskiSet.{u}) := by
        have h0 : (∅ : TarskiSet.{u}) ∈ FINSUB_1.Fin I :=
          (FINSUB_1.def5 I _).mpr ⟨fun _ h => (not_mem_empty _ h).elim, FINSET_1.empty_isFinite⟩
        obtain ⟨f, hfD, _, _⟩ := hmkK (∅ : TarskiSet.{u}) h0
        intro hemp; rw [hemp] at hfD; exact not_mem_empty _ hfD
      have hDdir : WAYBEL_0.isDirected (YELLOW_1.product I J) D := by
        intro f1 f2 hf1C hf2C hf1D hf2D
        obtain ⟨_, K1, hK1, h1on, h1off⟩ := (AXIOMS.sep_iff _ _ _).mp hf1D
        obtain ⟨_, K2, hK2, h2on, h2off⟩ := (AXIOMS.sep_iff _ _ _).mp hf2D
        have hK1' := (FINSUB_1.def5 I K1).mp hK1
        have hK2' := (FINSUB_1.def5 I K2).mp hK2
        have hK12 : K1 ∪ K2 ∈ FINSUB_1.Fin I :=
          (FINSUB_1.def5 I (K1 ∪ K2)).mpr
            ⟨fun z hz => ((XBOOLE_0.def3 _ _ _).mp hz).elim (hK1'.1 z) (hK2'.1 z),
             FINSET_1.union_isFinite hK1'.2 hK2'.2⟩
        obtain ⟨f3, hf3D, h3on, h3off⟩ := hmkK (K1 ∪ K2) hK12
        have hf3C := hDsub f3 hf3D
        refine ⟨f3, hf3C, hf3D, ?_, ?_⟩
        · refine (th28 hJ hRY hf1C hf3C).mpr fun i hi => ?_
          by_cases hi1 : i ∈ K1
          · rw [h1on i hi1, h3on i ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hi1))]
            exact (hCL i hi).1.2.2.1 _ (((th27 hJ hRY).mp hy).2.2 i hi)
          · rw [h1off i hi hi1]
            exact hBotLe i hi _ (((th27 hJ hRY).mp hf3C).2.2 i hi)
        · refine (th28 hJ hRY hf2C hf3C).mpr fun i hi => ?_
          by_cases hi2 : i ∈ K2
          · rw [h2on i hi2, h3on i ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hi2))]
            exact (hCL i hi).1.2.2.1 _ (((th27 hJ hRY).mp hy).2.2 i hi)
          · rw [h2off i hi hi2]
            exact hBotLe i hi _ (((th27 hJ hRY).mp hf3C).2.2 i hi)
      have hysup : ORDERS_2.le (YELLOW_1.product I J) y (YELLOW_0.sup D (YELLOW_1.product I J)) := by
        have hsupC := sup_mem (YELLOW_0.th17 hcomp hL.2.2.2.2 D).1
        refine (th28 hJ hRY hy hsupC).mpr fun i hi => ?_
        rw [th32 hJ hRY hNE hRF hCL hDsub hi]
        have hsI : TARSKI.singleton i ∈ FINSUB_1.Fin I :=
          (FINSUB_1.def5 I _).mpr ⟨singleton_sub hi, FINSET_1.singleton_isFinite i⟩
        obtain ⟨f, hfD, hfon, _⟩ := hmkK (TARSKI.singleton i) hsI
        have hex := (YELLOW_0.th17 (hCL i hi).2 (hCL i hi).1.2.2.2.2 (CARD_3.pi D i)).1
        exact (YELLOW_0.def9 hex).2.1 _ (((th27 hJ hRY).mp hy).2.2 i hi)
          ((mem_pi_iff hJ hRY hDsub).mpr ⟨f, hfD, (hfon i (mem_singleton_iff.mpr rfl)).symm⟩)
      obtain ⟨f, hfC, hfD, hxf⟩ := hxy D hDsub hDne hDdir hysup
      obtain ⟨_, K, hK, _, hfoff⟩ := (AXIOMS.sep_iff _ _ _).mp hfD
      have hK' := (FINSUB_1.def5 I K).mp hK
      refine ⟨K, hK'.2, hK'.1, fun i hiI hniK => ?_⟩
      have hle1 : ORDERS_2.le (relAt J i) (FUNCT_1.apply x i) (YELLOW_0.Bottom (relAt J i)) := by
        rw [← hfoff i hiI hniK]
        exact (th28 hJ hRY hx hfC).mp hxf i hiI
      exact (hCL i hiI).1.2.2.2.2 _ _ (((th27 hJ hRY).mp hx).2.2 i hiI) (hBotMem i hiI)
        hle1 (hBotLe i hiI _ (((th27 hJ hRY).mp hx).2.2 i hiI))
  · -- Converse: (∀ i, x.i << y.i) ∧ finite support K → x << y
    rintro ⟨hcoord, K, hKfin, hKsub, hKbot⟩ D hDsub hDne hDdir hyD
    have hsupC := sup_mem (YELLOW_0.th17 hcomp hL.2.2.2.2 D).1
    have hfind : ∀ i, i ∈ I → ∃ d, d ∈ D ∧ ORDERS_2.le (relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply d i) := by
      intro i hi
      have hpiSub : CARD_3.pi D i ⊆ (relAt J i).carrier := fun z hz => by
        obtain ⟨f, hfD, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp hz
        exact ((th27 hJ hRY).mp (hDsub f hfD)).2.2 i hi
      have hpiNe : CARD_3.pi D i ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨f, hfD⟩ := nonempty_exists hDne
        intro hemp
        have hm : FUNCT_1.apply f i ∈ CARD_3.pi D i := (mem_pi_iff hJ hRY hDsub).mpr ⟨f, hfD, rfl⟩
        rw [hemp] at hm; exact not_mem_empty _ hm
      have hpiDir : WAYBEL_0.isDirected (relAt J i) (CARD_3.pi D i) := by
        intro a b _ _ ha hb
        obtain ⟨f1, hf1D, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp ha
        obtain ⟨f2, hf2D, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp hb
        obtain ⟨f3, hf3C, hf3D, h13, h23⟩ := hDdir f1 f2 (hDsub f1 hf1D) (hDsub f2 hf2D) hf1D hf2D
        exact ⟨FUNCT_1.apply f3 i, ((th27 hJ hRY).mp hf3C).2.2 i hi,
          (mem_pi_iff hJ hRY hDsub).mpr ⟨f3, hf3D, rfl⟩,
          (th28 hJ hRY (hDsub f1 hf1D) hf3C).mp h13 i hi,
          (th28 hJ hRY (hDsub f2 hf2D) hf3C).mp h23 i hi⟩
      have hyiSup : ORDERS_2.le (relAt J i) (FUNCT_1.apply y i) (YELLOW_0.sup (CARD_3.pi D i) (relAt J i)) := by
        rw [← th32 hJ hRY hNE hRF hCL hDsub hi]
        exact (th28 hJ hRY hy hsupC).mp hyD i hi
      obtain ⟨c, _, hcpi, hxc⟩ := hcoord i hi (CARD_3.pi D i) hpiSub hpiNe hpiDir hyiSup
      obtain ⟨f, hfD, rfl⟩ := (mem_pi_iff hJ hRY hDsub).mp hcpi
      exact ⟨f, hfD, hxc⟩
    have hKdom : K ⊆ I → ∃ d, d ∈ (YELLOW_1.product I J).carrier ∧ d ∈ D ∧
        ∀ i, i ∈ K → ORDERS_2.le (relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply d i) := by
      apply FINSET_1.sch_Finite (A := K) (P := fun B =>
        B ⊆ I → ∃ d, d ∈ (YELLOW_1.product I J).carrier ∧ d ∈ D ∧
          ∀ i, i ∈ B → ORDERS_2.le (relAt J i) (FUNCT_1.apply x i) (FUNCT_1.apply d i)) hKfin
      · intro _
        obtain ⟨d, hdD⟩ := nonempty_exists hDne
        exact ⟨d, hDsub d hdD, hdD, fun _ h => (not_mem_empty _ h).elim⟩
      · intro a B _ _ hih hBaI
        have haI : a ∈ I := hBaI a ((XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl)))
        have hBI : B ⊆ I := fun z hz => hBaI z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
        obtain ⟨d1, hd1C, hd1D, hB1⟩ := hih hBI
        obtain ⟨d2, hd2D, ha2⟩ := hfind a haI
        obtain ⟨d3, hd3C, hd3D, h13, h23⟩ := hDdir d1 d2 hd1C (hDsub d2 hd2D) hd1D hd2D
        refine ⟨d3, hd3C, hd3D, fun i hiU => ?_⟩
        rcases (XBOOLE_0.def3 _ _ _).mp hiU with hiB | hia
        · have hiI := hBI i hiB
          exact (hCL i hiI).1.2.2.2.1 _ _ _ (((th27 hJ hRY).mp hx).2.2 i hiI)
            (((th27 hJ hRY).mp hd1C).2.2 i hiI) (((th27 hJ hRY).mp hd3C).2.2 i hiI)
            (hB1 i hiB) ((th28 hJ hRY hd1C hd3C).mp h13 i hiI)
        · rw [mem_singleton_iff.mp hia]
          exact (hCL a haI).1.2.2.2.1 _ _ _ (((th27 hJ hRY).mp hx).2.2 a haI)
            (((th27 hJ hRY).mp (hDsub d2 hd2D)).2.2 a haI) (((th27 hJ hRY).mp hd3C).2.2 a haI)
            ha2 ((th28 hJ hRY (hDsub d2 hd2D) hd3C).mp h23 a haI)
    obtain ⟨d, hdC, hdD, hKd⟩ := hKdom hKsub
    refine ⟨d, hdC, hdD, (th28 hJ hRY hx hdC).mpr fun i hiI => ?_⟩
    by_cases hiK : i ∈ K
    · exact hKd i hiK
    · rw [hKbot i hiI hiK]
      exact hBotLe i hiI _ (((th27 hJ hRY).mp hdC).2.2 i hiI)


/-! ## The Way-Below Relation in Topological Spaces (`Def9`, `Th34`–`Th42`) -/

private theorem sup_topology_eq_union {T : PRE_TOPC.TopStruct.{u}}
    (hT : PRE_TOPC.isTopSpace T) {X : TarskiSet.{u}}
    (hX : X ⊆ (YELLOW_1.InclPoset T.topology).carrier) :
    YELLOW_0.sup X (YELLOW_1.InclPoset T.topology) = TARSKI.union X := by
  have hu : TARSKI.union X ∈ T.topology :=
    hT.2.1 X (fun Y hY => T.topology_family _ (hX Y hY)) hX
  have hP := YELLOW_1.InclPoset_poset T.topology
  exact ((YELLOW_0.th30 hP.2.2 hu X).mpr
    ⟨fun A hAT hAX => YELLOW_1.InclPoset_le.mpr ⟨hAT, hu, fun z hz => (TARSKI.def4 X z).mpr ⟨A, hz, hAX⟩⟩,
     fun B hBT hBu => YELLOW_1.InclPoset_le.mpr ⟨hu, hBT, fun z hz => by
       obtain ⟨A, hzA, hAX⟩ := (TARSKI.def4 X z).mp hz
       exact (YELLOW_1.InclPoset_le.mp (hBu A (hX A hAX) hAX)).2.2 z hzA⟩⟩).1.symm

/-- Helper: `InclPoset T.topology` is a complete `LATTICE`. -/
private theorem topology_complete_LATTICE {T : PRE_TOPC.TopStruct.{u}}
    (hT : PRE_TOPC.isTopSpace T) :
    WAYBEL_0.isLATTICE (YELLOW_1.InclPoset T.topology) ∧
      LATTICE3.isCompletePoset (YELLOW_1.InclPoset T.topology) := by
  have hP := YELLOW_1.InclPoset_poset T.topology
  have h0 : (∅ : TarskiSet.{u}) ∈ T.topology := PRE_TOPC.th1 hT
  have hne : ¬ STRUCT_0.isEmpty (YELLOW_1.InclPoset T.topology).toOneSorted := fun hemp => by
    have hm : (∅ : TarskiSet.{u}) ∈ (YELLOW_1.InclPoset T.topology).carrier := h0
    rw [hemp] at hm; exact not_mem_empty _ hm
  have hcomp : LATTICE3.isCompletePoset (YELLOW_1.InclPoset T.topology) := by
    intro X
    let X' := X ∩ T.topology
    have hX'sub : X' ⊆ T.topology := fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
    have hu : TARSKI.union X' ∈ T.topology :=
      hT.2.1 X' (fun Y hY => T.topology_family _ (hX'sub Y hY)) hX'sub
    refine ⟨TARSKI.union X', hu, ?_, ?_⟩
    · intro A hAT hAX
      have hAX' : A ∈ X' := (XBOOLE_0.def4 _ _ _).mpr ⟨hAX, hAT⟩
      exact YELLOW_1.InclPoset_le.mpr ⟨hAT, hu, fun z hz => (TARSKI.def4 _ z).mpr ⟨A, hz, hAX'⟩⟩
    · intro B hBT hBu
      refine YELLOW_1.InclPoset_le.mpr ⟨hu, hBT, fun z hz => ?_⟩
      obtain ⟨A, hzA, hAX'⟩ := (TARSKI.def4 _ z).mp hz
      obtain ⟨hAX, hAT⟩ := (XBOOLE_0.def4 _ _ _).mp hAX'
      exact (YELLOW_1.InclPoset_le.mp (hBu A hAT hAX)).2.2 z hzA
  have hI : LATTICE3.withInfima (YELLOW_1.InclPoset T.topology) := ⟨hne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hcomp hP.2.2 (TARSKI.upair a b)).2
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hc hca hcb => hgr c hc fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hca) (· ▸ hcb)⟩⟩
  have hS : LATTICE3.withSuprema (YELLOW_1.InclPoset T.topology) := ⟨hne, fun a b ha hb => by
    obtain ⟨m, hm, hle, hgr, _⟩ := (YELLOW_0.th17 hcomp hP.2.2 (TARSKI.upair a b)).1
    exact ⟨m, hm, hle a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)),
      hle b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)),
      fun c hc hac hbc => hgr c hc fun z _ hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ hac) (· ▸ hbc)⟩⟩
  exact ⟨⟨hI, hS, hP⟩, hcomp⟩

/-- Mizar `WAYBEL_3:34` (`Th34`): in `InclPoset T.topology`, `x << y` implies every open cover
    `F` of `y` has a finite subcollection `G ⊆ F` covering `x`. -/
theorem th34 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x y F : TarskiSet.{u}}
    (hx : x ∈ T.topology) (hy : y ∈ T.topology)
    (hxy : isWayBelow (YELLOW_1.InclPoset T.topology) x y)
    (hFopen : TOPS_2.isOpenFamily T F) (hFcov : y ⊆ TARSKI.union F) :
    ∃ G, FINSET_1.isFinite G ∧ G ⊆ F ∧ x ⊆ TARSKI.union G := by
  have ⟨hL, hcomp⟩ := topology_complete_LATTICE hT
  have hFsub : F ⊆ (YELLOW_1.InclPoset T.topology).carrier := fun U hUF => hFopen U hUF
  have hySup : ORDERS_2.le (YELLOW_1.InclPoset T.topology) y
      (YELLOW_0.sup F (YELLOW_1.InclPoset T.topology)) := by
    rw [sup_topology_eq_union hT hFsub]
    exact YELLOW_1.InclPoset_le.mpr
      ⟨hy, hT.2.1 F (fun U hUF => T.topology_family _ (hFsub U hUF)) hFsub, hFcov⟩
  obtain ⟨G, hGfin, hGF, hxG⟩ := th18 hL hcomp hxy hFsub hySup
  have hGsub : G ⊆ (YELLOW_1.InclPoset T.topology).carrier := fun U hUG => hFsub U (hGF U hUG)
  rw [sup_topology_eq_union hT hGsub] at hxG
  have _ := hx
  exact ⟨G, hGfin, hGF, (YELLOW_1.InclPoset_le.mp hxG).2.2⟩

/-- Mizar `WAYBEL_3:35` (`Th35`): converse of `Th34`: if every open cover `F` of `y` has a
    finite subcollection covering `x`, then `x << y` in `InclPoset T.topology`. -/
theorem th35 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x y : TarskiSet.{u}} (hx : x ∈ T.topology)
    (hcov : ∀ F, TOPS_2.isOpenFamily T F → y ⊆ TARSKI.union F →
      ∃ G, FINSET_1.isFinite G ∧ G ⊆ F ∧ x ⊆ TARSKI.union G) :
    isWayBelow (YELLOW_1.InclPoset T.topology) x y := by
  have ⟨hL, hcomp⟩ := topology_complete_LATTICE hT
  apply th19 hL hcomp hx
  intro F hFsub hyF
  rw [sup_topology_eq_union hT hFsub] at hyF
  have hFopen : TOPS_2.isOpenFamily T F := fun U hUF => hFsub U hUF
  obtain ⟨G, hGfin, hGF, hxG⟩ := hcov F hFopen (YELLOW_1.InclPoset_le.mp hyF).2.2
  have hGsub : G ⊆ (YELLOW_1.InclPoset T.topology).carrier := fun U hUG => hFsub U (hGF U hUG)
  refine ⟨G, hGfin, hGF, ?_⟩
  rw [sup_topology_eq_union hT hGsub]
  exact YELLOW_1.InclPoset_le.mpr
    ⟨hx, hT.2.1 G (fun U hUG => T.topology_family _ (hGsub U hUG)) hGsub, hxG⟩

/-- Mizar `WAYBEL_3:36` (`Th36`): an open set `x ∈ T.topology` is compact in `InclPoset T.topology`
    iff it is a compact subset of `T`. -/
theorem th36 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x : TarskiSet.{u}} (hx : x ∈ T.topology) :
    isCompact (YELLOW_1.InclPoset T.topology) x ↔ COMPTS_1.isCompactSubset T x := by
  constructor
  · intro hcomp F hFfam hFcov hFopen
    obtain ⟨G, hGfin, hGF, hxG⟩ := th34 hT hx hx hcomp hFopen hFcov
    exact ⟨G, fun U hUG => hFfam U (hGF U hUG), hGF, hxG, hGfin⟩
  · intro hcomp
    apply th35 hT hx
    intro F hFopen hFcov
    have hFfam : SETFAM_1.isSubsetFamily F T.carrier := fun U hUF => T.topology_family U (hFopen U hUF)
    obtain ⟨G, _, hGF, hxG, hGfin⟩ := hcomp F hFfam hFcov hFopen
    exact ⟨G, hGfin, hGF, hxG⟩

/-- Mizar `WAYBEL_3:37` (unlabeled): `T.carrier` is compact in `InclPoset T.topology` iff `T` is compact. -/
theorem th37 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    isCompact (YELLOW_1.InclPoset T.topology) T.carrier ↔ COMPTS_1.isCompact T :=
  (th36 hT hT.1).trans COMPTS_1.th1.symm

/-- Mizar `WAYBEL_3:def 9` (`Def9`): `T is locally-compact`. -/
def isLocallyCompact (T : PRE_TOPC.TopStruct.{u}) : Prop :=
  ∀ x X, x ∈ T.carrier → X ⊆ T.carrier → PRE_TOPC.isOpen T X → x ∈ X →
    ∃ Y, Y ⊆ T.carrier ∧ x ∈ TOPS_1.Int T Y ∧ Y ⊆ X ∧ COMPTS_1.isCompactSubset T Y

/-- Helper: closed subset of a compact space is compact. -/
private theorem closed_subset_isCompact {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hcomp : COMPTS_1.isCompact T) {Y : TarskiSet.{u}} (hYsub : Y ⊆ T.carrier)
    (hYcl : PRE_TOPC.isClosed T Y) : COMPTS_1.isCompactSubset T Y := by
  intro F hFfam hFcov hFopen
  let U0 := PRE_TOPC.compl T.toOneSorted Y
  have hU0open : PRE_TOPC.isOpen T U0 := hYcl
  have hU0sub : U0 ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  let F' := F ∪ TARSKI.singleton U0
  have hF'fam : SETFAM_1.isSubsetFamily F' T.carrier := fun V hV =>
    ((XBOOLE_0.def3 _ _ _).mp hV).elim (hFfam V) (fun h => (mem_singleton_iff.mp h) ▸ (ZFMISC_1.def1 _ _).mpr hU0sub)
  have hF'open : TOPS_2.isOpenFamily T F' := fun V hV =>
    ((XBOOLE_0.def3 _ _ _).mp hV).elim (hFopen V) (fun h => (mem_singleton_iff.mp h) ▸ hU0open)
  have hF'cov : SETFAM_1.isCover F' T.carrier := fun z hz => by
    by_cases hzY : z ∈ Y
    · obtain ⟨V, hzV, hVF⟩ := (TARSKI.def4 F z).mp (hFcov z hzY)
      exact (TARSKI.def4 F' z).mpr ⟨V, hzV, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hVF)⟩
    · exact (TARSKI.def4 F' z).mpr
        ⟨U0, (XBOOLE_0.def5 _ _ z).mpr ⟨hz, hzY⟩, (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl))⟩
  obtain ⟨G', _, hG'sub, hG'cov, hG'fin⟩ := hcomp F' hF'fam hF'cov hF'open
  let G := G' ∩ F
  have hGfin : FINSET_1.isFinite G :=
    FINSET_1.subset_isFinite (fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).1) hG'fin
  have hGF : G ⊆ F := fun z hz => ((XBOOLE_0.def4 _ _ _).mp hz).2
  have hGfam : SETFAM_1.isSubsetFamily G T.carrier := fun V hVG => hFfam V (hGF V hVG)
  have hGcov : SETFAM_1.isCover G Y := fun z hzY => by
    obtain ⟨V, hzV, hVG'⟩ := (TARSKI.def4 G' z).mp (hG'cov z (hYsub z hzY))
    rcases (XBOOLE_0.def3 _ _ _).mp (hG'sub V hVG') with hVF | hVU0
    · exact (TARSKI.def4 G z).mpr ⟨V, hzV, (XBOOLE_0.def4 _ _ _).mpr ⟨hVG', hVF⟩⟩
    · rw [mem_singleton_iff.mp hVU0] at hzV
      exact (((XBOOLE_0.def5 _ _ z).mp hzV).2 hzY).elim
  have _ := hT
  exact ⟨G, hGfam, hGF, hGcov, hGfin⟩

/-- Mizar `WAYBEL_3` registration: compact T2 non-empty `TopSpace` is regular, normal, and locally-compact. -/
theorem reg_compact_T2_regular_normal_locally_compact {T : PRE_TOPC.TopStruct.{u}}
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted) (hT : PRE_TOPC.isTopSpace T)
    (hcomp : COMPTS_1.isCompact T) (hT2 : PRE_TOPC.isT2 T) :
    PRE_TOPC.isRegular T ∧ PRE_TOPC.isNormal T ∧ isLocallyCompact T := by
  have hreg : PRE_TOPC.isRegular T := COMPTS_1.th12 hTne hT hT2 hcomp
  have hnorm : PRE_TOPC.isNormal T := COMPTS_1.th13 hTne hT hT2 hcomp
  refine ⟨hreg, hnorm, fun x X hxT hXsub hXopen hxX => ?_⟩
  let P := PRE_TOPC.compl T.toOneSorted X
  have hPsub : P ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hPcl : PRE_TOPC.isClosed T P := by
    show PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (PRE_TOPC.compl T.toOneSorted X))
    rw [PRE_TOPC.th3 hXsub]; exact hXopen
  have hxc : x ∈ PRE_TOPC.compl T.toOneSorted P := by
    rw [PRE_TOPC.th3 hXsub]; exact hxX
  obtain ⟨W, V, hWsub, hVsub, hWopen, hVopen, hxW, hPV, hmiss⟩ :=
    hreg x P (Or.inr ⟨fun he => he ⟨x, hxT⟩, hxT⟩) hPsub hPcl hxc
  let Y := PRE_TOPC.compl T.toOneSorted V
  have hYsub : Y ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hYcl : PRE_TOPC.isClosed T Y := by
    show PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (PRE_TOPC.compl T.toOneSorted V))
    rw [PRE_TOPC.th3 hVsub]; exact hVopen
  have hWY : W ⊆ Y := fun z hzW => by
    refine (XBOOLE_0.def5 _ _ z).mpr ⟨hWsub z hzW, fun hzV => ?_⟩
    have hm : z ∈ W ∩ V := (XBOOLE_0.def4 _ _ z).mpr ⟨hzW, hzV⟩
    rw [hmiss] at hm; exact not_mem_empty z hm
  have hYX : Y ⊆ X := fun z hzY => by
    obtain ⟨hzT, hnzV⟩ := (XBOOLE_0.def5 _ _ z).mp hzY
    exact Classical.byContradiction fun hnzX => hnzV (hPV z ((XBOOLE_0.def5 _ _ z).mpr ⟨hzT, hnzX⟩))
  have hxInt : x ∈ TOPS_1.Int T Y :=
    TOPS_1.th24 hT hWsub hWopen hWY x hxW
  exact ⟨Y, hYsub, hxInt, hYX, closed_subset_isCompact hT hcomp hYsub hYcl⟩

/-- Mizar `WAYBEL_3` registration: existence of a compact T2 non-empty `TopSpace`. -/
theorem reg_exists_compact_T2 :
    ∃ T : PRE_TOPC.TopStruct.{u}, ¬ STRUCT_0.isEmpty T.toOneSorted ∧ PRE_TOPC.isTopSpace T ∧
      COMPTS_1.isCompact T ∧ PRE_TOPC.isT2 T := by
  let e : TarskiSet.{u} := ∅
  let c : TarskiSet.{u} := TARSKI.singleton e
  let T : PRE_TOPC.TopStruct.{u} := {
    carrier := c
    topology := ZFMISC_1.bool c
    topology_family := fun _ h => h
  }
  have hTne : ¬ STRUCT_0.isEmpty T.toOneSorted := singleton_nonempty e
  have hT : PRE_TOPC.isTopSpace T := by
    refine ⟨(ZFMISC_1.def1 _ _).mpr (fun _ h => h),
      fun F hF _ => (ZFMISC_1.def1 _ _).mpr fun z hz => by
        obtain ⟨U, hzU, hUF⟩ := (TARSKI.def4 F z).mp hz
        exact ((ZFMISC_1.def1 _ _).mp (hF U hUF)) z hzU,
      fun A B _ _ hA _ => (ZFMISC_1.def1 _ _).mpr fun z hz =>
        ((ZFMISC_1.def1 _ _).mp hA) z ((XBOOLE_0.def4 _ _ z).mp hz).1⟩
  have hcomp : COMPTS_1.isCompact T :=
    COMPTS_1.th18 (T := T) (FINSET_1.singleton_isFinite e)
  have hT2 : PRE_TOPC.isT2 T := fun p q hp hq hne => by
    have hp' : p ∈ c := hp.elim (fun h => (h.1 ⟨e, mem_singleton_iff.mpr rfl⟩).elim) (fun h => h.2)
    have hq' : q ∈ c := hq.elim (fun h => (h.1 ⟨e, mem_singleton_iff.mpr rfl⟩).elim) (fun h => h.2)
    exact (hne ((mem_singleton_iff.mp hp').trans (mem_singleton_iff.mp hq').symm)).elim
  exact ⟨T, hTne, hT, hcomp, hT2⟩

/-- Mizar `WAYBEL_3:38` (`Th38`): if there is a compact `Z` with `x ⊆ Z ⊆ y` for open `x, y`,
    then `x << y` in `InclPoset T.topology`. -/
theorem th38 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x y : TarskiSet.{u}} (hx : x ∈ T.topology)
    (hZ : ∃ Z, Z ⊆ T.carrier ∧ x ⊆ Z ∧ Z ⊆ y ∧ COMPTS_1.isCompactSubset T Z) :
    isWayBelow (YELLOW_1.InclPoset T.topology) x y := by
  obtain ⟨Z, _, hxZ, hZy, hZcomp⟩ := hZ
  apply th35 hT hx
  intro F hFopen hFcov
  have hFfam : SETFAM_1.isSubsetFamily F T.carrier := fun U hUF => T.topology_family U (hFopen U hUF)
  have hZcov : SETFAM_1.isCover F Z := fun z hzZ => hFcov z (hZy z hzZ)
  obtain ⟨G, _, hGF, hGcov, hGfin⟩ := hZcomp F hFfam hZcov hFopen
  exact ⟨G, hGfin, hGF, fun z hzx => hGcov z (hxZ z hzx)⟩

/-- Helper: finite union of compact subsets is compact. -/
private theorem finUnion_isCompact {T : PRE_TOPC.TopStruct.{u}}
    {A : TarskiSet.{u}} (hAfin : FINSET_1.isFinite A)
    (hAcomp : ∀ Y, Y ∈ A → COMPTS_1.isCompactSubset T Y) :
    COMPTS_1.isCompactSubset T (TARSKI.union A) := by
  have hP : A ⊆ A → COMPTS_1.isCompactSubset T (TARSKI.union A) := by
    apply FINSET_1.sch_Finite (A := A) (P := fun B =>
      B ⊆ A → COMPTS_1.isCompactSubset T (TARSKI.union B)) hAfin
    · intro _ F _ _ _
      refine ⟨(∅ : TarskiSet.{u}), fun _ h => (not_mem_empty _ h).elim,
        fun _ h => (not_mem_empty _ h).elim, fun z hz => ?_, FINSET_1.empty_isFinite⟩
      obtain ⟨_, _, h⟩ := (TARSKI.def4 _ z).mp hz
      exact (not_mem_empty _ h).elim
    · intro Y B hYA _ hih hYBA F hFfam hFcov hFopen
      have hBA : B ⊆ A := fun z hz => hYBA z ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hz))
      have hBcov : SETFAM_1.isCover F (TARSKI.union B) := fun z hz => by
        obtain ⟨W, hzW, hWB⟩ := (TARSKI.def4 B z).mp hz
        exact hFcov z ((TARSKI.def4 _ z).mpr ⟨W, hzW, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hWB)⟩)
      have hYcov : SETFAM_1.isCover F Y := fun z hz =>
        hFcov z ((TARSKI.def4 _ z).mpr ⟨Y, hz, (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl))⟩)
      obtain ⟨G1, _, hG1F, hG1cov, hG1fin⟩ := hih hBA F hFfam hBcov hFopen
      obtain ⟨G2, _, hG2F, hG2cov, hG2fin⟩ := hAcomp Y hYA F hFfam hYcov hFopen
      refine ⟨G1 ∪ G2, fun U hU => ((XBOOLE_0.def3 _ _ _).mp hU).elim (fun h => hFfam U (hG1F U h)) (fun h => hFfam U (hG2F U h)),
        fun U hU => ((XBOOLE_0.def3 _ _ _).mp hU).elim (hG1F U) (hG2F U), fun z hz => ?_,
        FINSET_1.union_isFinite hG1fin hG2fin⟩
      obtain ⟨W, hzW, hWU⟩ := (TARSKI.def4 _ z).mp hz
      rcases (XBOOLE_0.def3 _ _ _).mp hWU with hWB | hWY
      · obtain ⟨V, hzV, hVG1⟩ := (TARSKI.def4 G1 z).mp (hG1cov z ((TARSKI.def4 B z).mpr ⟨W, hzW, hWB⟩))
        exact (TARSKI.def4 _ z).mpr ⟨V, hzV, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hVG1)⟩
      · rw [mem_singleton_iff.mp hWY] at hzW
        obtain ⟨V, hzV, hVG2⟩ := (TARSKI.def4 G2 z).mp (hG2cov z hzW)
        exact (TARSKI.def4 _ z).mpr ⟨V, hzV, (XBOOLE_0.def3 _ _ _).mpr (Or.inr hVG2)⟩
  exact hP (fun _ h => h)

/-- Mizar `WAYBEL_3:39` (`Th39`): in a locally-compact `TopSpace`, `x << y` in `InclPoset T.topology`
    implies there exists a compact `Z` with `x ⊆ Z ⊆ y`. -/
theorem th39 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hlc : isLocallyCompact T) {x y : TarskiSet.{u}}
    (hx : x ∈ T.topology) (hy : y ∈ T.topology)
    (hxy : isWayBelow (YELLOW_1.InclPoset T.topology) x y) :
    ∃ Z, Z ⊆ T.carrier ∧ x ⊆ Z ∧ Z ⊆ y ∧ COMPTS_1.isCompactSubset T Z := by
  have hySub : y ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family y hy)
  let F := AXIOMS.sep T.topology (fun U => ∃ Y, Y ⊆ T.carrier ∧ U = TOPS_1.Int T Y ∧ Y ⊆ y ∧ COMPTS_1.isCompactSubset T Y)
  have hFopen : TOPS_2.isOpenFamily T F := fun U hUF => ((AXIOMS.sep_iff _ _ _).mp hUF).1
  have hFcov : y ⊆ TARSKI.union F := fun p hpy => by
    obtain ⟨Y, hYsub, hpInt, hYy, hYcomp⟩ := hlc p y (hySub p hpy) hySub hy hpy
    have hIntOpen : TOPS_1.Int T Y ∈ T.topology := TOPS_1.Int_isOpen hT Y
    have hUF : TOPS_1.Int T Y ∈ F := (AXIOMS.sep_iff _ _ _).mpr ⟨hIntOpen, Y, hYsub, rfl, hYy, hYcomp⟩
    exact (TARSKI.def4 F p).mpr ⟨TOPS_1.Int T Y, hpInt, hUF⟩
  obtain ⟨G, hGfin, hGF, hxG⟩ := th34 hT hx hy hxy hFopen hFcov
  classical
  -- For each U ∈ G, pick a witnessing compact Y_U with U = Int Y_U and Y_U ⊆ y
  let pickY : TarskiSet.{u} → TarskiSet.{u} := fun U =>
    if h : ∃ Y, Y ⊆ T.carrier ∧ U = TOPS_1.Int T Y ∧ Y ⊆ y ∧ COMPTS_1.isCompactSubset T Y
    then Classical.choose h else (∅ : TarskiSet.{u})
  have hpick : ∀ U, U ∈ G → pickY U ⊆ T.carrier ∧ U = TOPS_1.Int T (pickY U) ∧
      pickY U ⊆ y ∧ COMPTS_1.isCompactSubset T (pickY U) := fun U hUG => by
    have hex := ((AXIOMS.sep_iff _ _ _).mp (hGF U hUG)).2
    dsimp only [pickY]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  let A := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun Y => ∃ U, U ∈ G ∧ Y = pickY U)
  have hAfin : FINSET_1.isFinite A := by
    let f := WAYBEL_2.mkFunc G (ZFMISC_1.bool T.carrier) pickY
    have hf : ∀ U, U ∈ G → pickY U ∈ ZFMISC_1.bool T.carrier := fun U hUG =>
      (ZFMISC_1.def1 _ _).mpr (hpick U hUG).1
    have hffn := WAYBEL_2.mkFunc_isFunctionOf hf
    have hAeq : A = RELAT_1.image f G := by
      apply TARSKI.extensionality
      intro Y
      rw [AXIOMS.sep_iff, RELAT_1.def13]
      constructor
      · rintro ⟨_, U, hUG, rfl⟩
        have hUdom : U ∈ RELAT_1.dom f := by
          have hne : ZFMISC_1.bool T.carrier ≠ (∅ : TarskiSet.{u}) := fun hemp => by
            have hm := hf U hUG; rw [hemp] at hm; exact not_mem_empty _ hm
          rw [((FUNCT_2.def1 _ _ _).mp hffn.2).1 hne]; exact hUG
        have hp : TARSKI.pair U (pickY U) ∈ f := by
          rw [← WAYBEL_2.mkFunc_apply hf hUG]
          exact (FUNCT_1.def2 (f := f) (x := U)).1 hUdom
        exact ⟨U, hp, hUG⟩
      · rintro ⟨U, hp, hUG⟩
        have hUdom : U ∈ RELAT_1.dom f := (RELAT_1.dom_iff f U).mpr ⟨Y, hp⟩
        have hYeq : Y = FUNCT_1.apply f U :=
          hffn.1.1.2 U Y _ hp ((FUNCT_1.def2 (f := f) (x := U)).1 hUdom)
        rw [WAYBEL_2.mkFunc_apply hf hUG] at hYeq
        exact ⟨hYeq ▸ hf U hUG, U, hUG, hYeq⟩
    rw [hAeq]
    exact FINSET_1.image_isFinite hffn.1.1 hGfin
  let Z := TARSKI.union A
  have hZsub : Z ⊆ T.carrier := fun p hp => by
    obtain ⟨Y, hpY, hYA⟩ := (TARSKI.def4 A p).mp hp
    exact ((ZFMISC_1.def1 _ _).mp ((AXIOMS.sep_iff _ _ _).mp hYA).1) p hpY
  have hxZ : x ⊆ Z := fun p hpx => by
    obtain ⟨U, hpU, hUG⟩ := (TARSKI.def4 G p).mp (hxG p hpx)
    have hp := hpick U hUG
    have hpY : p ∈ pickY U := TOPS_1.th16 hp.1 p (hp.2.1 ▸ hpU)
    have hYA : pickY U ∈ A := (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 _ _).mpr hp.1, U, hUG, rfl⟩
    exact (TARSKI.def4 A p).mpr ⟨pickY U, hpY, hYA⟩
  have hZy : Z ⊆ y := fun p hp => by
    obtain ⟨Y, hpY, hYA⟩ := (TARSKI.def4 A p).mp hp
    obtain ⟨_, U, hUG, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hYA
    exact (hpick U hUG).2.2.1 p hpY
  have hZcomp : COMPTS_1.isCompactSubset T Z :=
    finUnion_isCompact hAfin fun Y hYA => by
      obtain ⟨_, U, hUG, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hYA
      exact (hpick U hUG).2.2.2
  exact ⟨Z, hZsub, hxZ, hZy, hZcomp⟩

/-- Mizar `WAYBEL_3:40` (unlabeled): in a locally-compact T2 `TopSpace`, `x << y` implies
    `Cl x ⊆ y ∧ Cl x is compact`. -/
theorem th40 {T : PRE_TOPC.TopStruct.{u}} (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hT : PRE_TOPC.isTopSpace T) (hlc : isLocallyCompact T) (hT2 : PRE_TOPC.isT2 T)
    {x y : TarskiSet.{u}} (hx : x ∈ T.topology) (hy : y ∈ T.topology)
    (hxy : isWayBelow (YELLOW_1.InclPoset T.topology) x y) :
    PRE_TOPC.Cl T x ⊆ y ∧ COMPTS_1.isCompactSubset T (PRE_TOPC.Cl T x) := by
  have hxSub : x ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family x hx)
  obtain ⟨Z, hZsub, hxZ, hZy, hZcomp⟩ := th39 hT hlc hx hy hxy
  have hZcl : PRE_TOPC.isClosed T Z := COMPTS_1.th7 hTne hT hT2 hZsub hZcomp
  have hClZ : PRE_TOPC.Cl T x ⊆ Z := by
    have h1 := PRE_TOPC.th19 (T := T) hxZ
    have h2 : PRE_TOPC.Cl T Z = Z := (PRE_TOPC.th22 hZsub).1 hZcl
    rw [h2] at h1; exact h1
  have hClSub : PRE_TOPC.Cl T x ⊆ T.carrier := PRE_TOPC.Cl_isSubset T x
  have hClCl : PRE_TOPC.isClosed T (PRE_TOPC.Cl T x) := (PRE_TOPC.th22 hClSub).2 hT PRE_TOPC.Cl_idempotent
  have hClComp : COMPTS_1.isCompactSubset T (PRE_TOPC.Cl T x) := by
    -- Closed subset of compact subset Z is compact
    intro F hFfam hFcov hFopen
    let U0 := PRE_TOPC.compl T.toOneSorted (PRE_TOPC.Cl T x)
    have hU0open : PRE_TOPC.isOpen T U0 := hClCl
    have hU0sub : U0 ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
    let F' := F ∪ TARSKI.singleton U0
    have hF'fam : SETFAM_1.isSubsetFamily F' T.carrier := fun V hV =>
      ((XBOOLE_0.def3 _ _ _).mp hV).elim (hFfam V) (fun h => (mem_singleton_iff.mp h) ▸ (ZFMISC_1.def1 _ _).mpr hU0sub)
    have hF'open : TOPS_2.isOpenFamily T F' := fun V hV =>
      ((XBOOLE_0.def3 _ _ _).mp hV).elim (hFopen V) (fun h => (mem_singleton_iff.mp h) ▸ hU0open)
    have hF'cov : SETFAM_1.isCover F' Z := fun z hzZ => by
      by_cases hzCl : z ∈ PRE_TOPC.Cl T x
      · obtain ⟨V, hzV, hVF⟩ := (TARSKI.def4 F z).mp (hFcov z hzCl)
        exact (TARSKI.def4 F' z).mpr ⟨V, hzV, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hVF)⟩
      · exact (TARSKI.def4 F' z).mpr
          ⟨U0, (XBOOLE_0.def5 _ _ z).mpr ⟨hZsub z hzZ, hzCl⟩, (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl))⟩
    obtain ⟨G', _, hG'sub, hG'cov, hG'fin⟩ := hZcomp F' hF'fam hF'cov hF'open
    let G := G' ∩ F
    refine ⟨G, fun V hV => hFfam V ((XBOOLE_0.def4 _ _ _).mp hV).2,
      fun V hV => ((XBOOLE_0.def4 _ _ _).mp hV).2, fun z hzCl => ?_,
      FINSET_1.subset_isFinite (fun V hV => ((XBOOLE_0.def4 _ _ _).mp hV).1) hG'fin⟩
    obtain ⟨V, hzV, hVG'⟩ := (TARSKI.def4 G' z).mp (hG'cov z (hClZ z hzCl))
    rcases (XBOOLE_0.def3 _ _ _).mp (hG'sub V hVG') with hVF | hVU0
    · exact (TARSKI.def4 G z).mpr ⟨V, hzV, (XBOOLE_0.def4 _ _ _).mpr ⟨hVG', hVF⟩⟩
    · rw [mem_singleton_iff.mp hVU0] at hzV
      exact (((XBOOLE_0.def5 _ _ z).mp hzV).2 hzCl).elim
  exact ⟨fun z hz => hZy z (hClZ z hz), hClComp⟩

/-- Mizar `WAYBEL_3:41` (unlabeled): if `T` is regular and `InclPoset T.topology` is continuous,
    then `T` is locally-compact. -/
theorem th41 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hreg : PRE_TOPC.isRegular T)
    (hcont : isContinuous (YELLOW_1.InclPoset T.topology)) :
    isLocallyCompact T := by
  intro x X hxT hXsub hXopen hxX
  -- Since InclPoset T.topology is continuous, X = sup (waybelow X) = ⋃ (waybelow X)
  have hXeq : X = TARSKI.union (waybelow (YELLOW_1.InclPoset T.topology) X) := by
    have h1 := hcont.2.2 X hXopen
    rw [sup_topology_eq_union hT (waybelow_sub (YELLOW_1.InclPoset T.topology) X)] at h1
    exact h1
  have hxU : x ∈ TARSKI.union (waybelow (YELLOW_1.InclPoset T.topology) X) := hXeq ▸ hxX
  obtain ⟨U, hxU', hUwb⟩ := (TARSKI.def4 _ x).mp hxU
  have hUopen : U ∈ T.topology := waybelow_sub (YELLOW_1.InclPoset T.topology) X U hUwb
  have hUsub : U ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family U hUopen)
  have hUX : isWayBelow (YELLOW_1.InclPoset T.topology) U X := (th7 hUopen).mp hUwb
  -- By regularity, find open W, V separating x and T  U; then x ∈ W ⊆ Cl W ⊆ U ⊆ X
  let P := PRE_TOPC.compl T.toOneSorted U
  have hPsub : P ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hPcl : PRE_TOPC.isClosed T P := by
    show PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (PRE_TOPC.compl T.toOneSorted U))
    rw [PRE_TOPC.th3 hUsub]; exact hUopen
  have hxc : x ∈ PRE_TOPC.compl T.toOneSorted P := by
    rw [PRE_TOPC.th3 hUsub]; exact hxU'
  obtain ⟨W, V, hWsub, hVsub, hWopen, hVopen, hxW, hPV, hmiss⟩ := hreg x P (Or.inr ⟨fun he => he ⟨x, hxT⟩, hxT⟩) hPsub hPcl hxc
  let Y := PRE_TOPC.compl T.toOneSorted V
  have hYsub : Y ⊆ T.carrier := fun z hz => ((XBOOLE_0.def5 _ _ z).mp hz).1
  have hYcl : PRE_TOPC.isClosed T Y := by
    show PRE_TOPC.isOpen T (PRE_TOPC.compl T.toOneSorted (PRE_TOPC.compl T.toOneSorted V))
    rw [PRE_TOPC.th3 hVsub]; exact hVopen
  have hWY : W ⊆ Y := fun z hzW => (XBOOLE_0.def5 _ _ z).mpr ⟨hWsub z hzW, fun hzV => by
    have hm : z ∈ W ∩ V := (XBOOLE_0.def4 _ _ z).mpr ⟨hzW, hzV⟩
    rw [hmiss] at hm; exact not_mem_empty z hm⟩
  have hYU : Y ⊆ U := fun z hzY => by
    obtain ⟨hzT, hnzV⟩ := (XBOOLE_0.def5 _ _ z).mp hzY
    exact Classical.byContradiction fun hnzU => hnzV (hPV z ((XBOOLE_0.def5 _ _ z).mpr ⟨hzT, hnzU⟩))
  have hUsubX : U ⊆ X := (YELLOW_1.InclPoset_le.mp (th1 (YELLOW_1.InclPoset_poset T.topology).1
    (YELLOW_1.InclPoset_poset T.topology).2.2 hXopen hUX)).2.2
  have hxInt : x ∈ TOPS_1.Int T Y := TOPS_1.th24 hT hWsub hWopen hWY x hxW
  have hYcomp : COMPTS_1.isCompactSubset T Y := by
    intro F hFfam hFcov hFopen
    let F' := F ∪ TARSKI.singleton V
    have hF'open : TOPS_2.isOpenFamily T F' := fun A hA =>
      ((XBOOLE_0.def3 _ _ _).mp hA).elim (hFopen A) (fun h => (mem_singleton_iff.mp h) ▸ hVopen)
    have hF'cov : X ⊆ TARSKI.union F' := fun z hzX => by
      by_cases hzY : z ∈ Y
      · obtain ⟨A, hzA, hAF⟩ := (TARSKI.def4 F z).mp (hFcov z hzY)
        exact (TARSKI.def4 F' z).mpr ⟨A, hzA, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hAF)⟩
      · have hzV : z ∈ V := Classical.byContradiction fun hnzV =>
          hzY ((XBOOLE_0.def5 _ _ z).mpr ⟨hXsub z hzX, hnzV⟩)
        exact (TARSKI.def4 F' z).mpr ⟨V, hzV, (XBOOLE_0.def3 _ _ _).mpr (Or.inr (mem_singleton_iff.mpr rfl))⟩
    obtain ⟨G', hG'fin, hG'sub, hUG'⟩ := th34 hT hUopen hXopen hUX hF'open hF'cov
    let G := G' ∩ F
    refine ⟨G, fun A hA => hFfam A ((XBOOLE_0.def4 _ _ _).mp hA).2,
      fun A hA => ((XBOOLE_0.def4 _ _ _).mp hA).2, fun z hzY => ?_,
      FINSET_1.subset_isFinite (fun A hA => ((XBOOLE_0.def4 _ _ _).mp hA).1) hG'fin⟩
    obtain ⟨A, hzA, hAG'⟩ := (TARSKI.def4 G' z).mp (hUG' z (hYU z hzY))
    rcases (XBOOLE_0.def3 _ _ _).mp (hG'sub A hAG') with hAF | hAV
    · exact (TARSKI.def4 G z).mpr ⟨A, hzA, (XBOOLE_0.def4 _ _ _).mpr ⟨hAG', hAF⟩⟩
    · rw [mem_singleton_iff.mp hAV] at hzA
      exact (((XBOOLE_0.def5 _ _ z).mp hzY).2 hzA).elim
  have _ := hYcl
  exact ⟨Y, hYsub, hxInt, fun z hz => hUsubX z (hYU z hz), hYcomp⟩

/-- Mizar `WAYBEL_3:42` (unlabeled): if `T` is locally-compact, then `InclPoset T.topology` is continuous. -/
theorem th42 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hlc : isLocallyCompact T) :
    isContinuous (YELLOW_1.InclPoset T.topology) := by
  have ⟨hL, hcomp⟩ := topology_complete_LATTICE hT
  have hup : WAYBEL_0.isUpComplete (YELLOW_1.InclPoset T.topology) :=
    (WAYBEL_0.th75 hL.2.2.1 hL.2.2.2.2).mpr
      (fun D _ _ _ => (YELLOW_0.th17 hcomp hL.2.2.2.2 D).1)
  have hlb : YELLOW_0.isLowerBounded (YELLOW_1.InclPoset T.topology) :=
    ⟨(∅ : TarskiSet.{u}), PRE_TOPC.th1 hT, fun U hU _ =>
      YELLOW_1.InclPoset_le.mpr ⟨PRE_TOPC.th1 hT, hU, fun _ h => (not_mem_empty _ h).elim⟩⟩
  apply reg_continuous_of_approx ⟨hL.2.1, hL.2.2⟩ hlb hup
  intro X hXopen
  have hXsub : X ⊆ T.carrier := (ZFMISC_1.def1 _ _).mp (T.topology_family X hXopen)
  rw [sup_topology_eq_union hT (waybelow_sub (YELLOW_1.InclPoset T.topology) X)]
  apply TARSKI.extensionality
  intro p
  rw [TARSKI.def4]
  constructor
  · intro hpX
    obtain ⟨Y, hYsub, hpInt, hYX, hYcomp⟩ := hlc p X (hXsub p hpX) hXsub hXopen hpX
    have hIntOpen : TOPS_1.Int T Y ∈ T.topology := TOPS_1.Int_isOpen hT Y
    have hIntSubY : TOPS_1.Int T Y ⊆ Y := TOPS_1.th16 hYsub
    have hwb : isWayBelow (YELLOW_1.InclPoset T.topology) (TOPS_1.Int T Y) X :=
      th38 hT hIntOpen ⟨Y, hYsub, hIntSubY, hYX, hYcomp⟩
    exact ⟨TOPS_1.Int T Y, hpInt, (th7 hIntOpen).mpr hwb⟩
  · rintro ⟨U, hpU, hUwb⟩
    have hUopen : U ∈ T.topology := waybelow_sub (YELLOW_1.InclPoset T.topology) X U hUwb
    have hUX : U ⊆ X := (YELLOW_1.InclPoset_le.mp (th1 hL.2.2.1 hL.2.2.2.2 hXopen ((th7 hUopen).mp hUwb))).2.2
    exact hUX p hpU

end WAYBEL_3
