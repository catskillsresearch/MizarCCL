/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/waybel_0.miz.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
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
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.WELLORD1
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.ORDERS_3
public import MizarCCL.YELLOW_1

@[expose] public section

universe u

namespace WAYBEL_0

open ORDERS_2

theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

/-! ## Directed and Filtered Subsets -/

/-- Mizar `WAYBEL_0:def 1`: `X is directed`. -/
def isDirected (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → y ∈ X →
    ∃ z, z ∈ L.carrier ∧ z ∈ X ∧ ORDERS_2.le L x z ∧ ORDERS_2.le L y z

/-- Mizar `WAYBEL_0:def 2`: `X is filtered`. -/
def isFiltered (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → y ∈ X →
    ∃ z, z ∈ L.carrier ∧ z ∈ X ∧ ORDERS_2.le L z x ∧ ORDERS_2.le L z y

/-- Mizar `WAYBEL_0:1`: `X` is non-empty directed iff every finite subset of `X` has an upper bound in `X`. -/
theorem th1 {L : RelStr.{u}} (_hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (ht : ORDERS_2.isTransitive L) {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    (X ≠ (∅ : TarskiSet.{u}) ∧ isDirected L X) ↔
      ∀ Y, FINSET_1.isFinite Y → Y ⊆ X →
        ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ LATTICE3.isSetLEThan L Y x := by
  constructor
  · rintro ⟨hXne, hdir⟩ Y hYfin hYX
    apply FINSET_1.sch_Finite (A := Y)
      (fun B => ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ LATTICE3.isSetLEThan L B x) hYfin
    · obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
      exact ⟨x0, hX x0 hx0, hx0, fun b _ hb => (not_mem_empty b hb).elim⟩
    · intro a B ha _ ih
      obtain ⟨x, hxL, hxX, hBx⟩ := ih
      have haX : a ∈ X := hYX a ha
      obtain ⟨z, hzL, hzX, hxz, haz⟩ := hdir x a hxL (hX a haX) hxX haX
      refine ⟨z, hzL, hzX, fun b hbL hb => ?_⟩
      rcases (XBOOLE_0.def3 _ _ b).mp hb with hbB | hba
      · exact ht b x z hbL hxL hzL (hBx b hbL hbB) hxz
      · have hbeq : b = a := (TARSKI.def1 a b).mp hba
        exact hbeq ▸ haz
  · intro hall
    constructor
    · obtain ⟨x, _, hxX, _⟩ := hall ∅ FINSET_1.empty_isFinite (fun _ h => (not_mem_empty _ h).elim)
      intro h; rw [h] at hxX; exact not_mem_empty x hxX
    · intro x y hxL hyL hxX hyX
      have hfin : FINSET_1.isFinite (TARSKI.upair x y) := by
        have heq : TARSKI.upair x y = TARSKI.singleton x ∪ TARSKI.singleton y := by
          apply TARSKI.extensionality; intro w
          rw [TARSKI.def2, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1]
        rw [heq]
        exact FINSET_1.union_isFinite (FINSET_1.singleton_isFinite x) (FINSET_1.singleton_isFinite y)
      have hsub : TARSKI.upair x y ⊆ X := fun w hw =>
        (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hxX) (· ▸ hyX)
      obtain ⟨z, hzL, hzX, hle⟩ := hall (TARSKI.upair x y) hfin hsub
      exact ⟨z, hzL, hzX,
        hle x hxL ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
        hle y hyL ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩

/-- Mizar `WAYBEL_0:2`: `X` is non-empty filtered iff every finite subset of `X` has a lower bound in `X`. -/
theorem th2 {L : RelStr.{u}} (_hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (ht : ORDERS_2.isTransitive L) {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    (X ≠ (∅ : TarskiSet.{u}) ∧ isFiltered L X) ↔
      ∀ Y, FINSET_1.isFinite Y → Y ⊆ X →
        ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ LATTICE3.isLEThan L x Y := by
  constructor
  · rintro ⟨hXne, hfil⟩ Y hYfin hYX
    apply FINSET_1.sch_Finite (A := Y)
      (fun B => ∃ x, x ∈ L.carrier ∧ x ∈ X ∧ LATTICE3.isLEThan L x B) hYfin
    · obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
      exact ⟨x0, hX x0 hx0, hx0, fun b _ hb => (not_mem_empty b hb).elim⟩
    · intro a B ha _ ih
      obtain ⟨x, hxL, hxX, hxB⟩ := ih
      have haX : a ∈ X := hYX a ha
      obtain ⟨z, hzL, hzX, hzx, hza⟩ := hfil x a hxL (hX a haX) hxX haX
      refine ⟨z, hzL, hzX, fun b hbL hb => ?_⟩
      rcases (XBOOLE_0.def3 _ _ b).mp hb with hbB | hba
      · exact ht z x b hzL hxL hbL hzx (hxB b hbL hbB)
      · have hbeq : b = a := (TARSKI.def1 a b).mp hba
        exact hbeq ▸ hza
  · intro hall
    constructor
    · obtain ⟨x, _, hxX, _⟩ := hall ∅ FINSET_1.empty_isFinite (fun _ h => (not_mem_empty _ h).elim)
      intro h; rw [h] at hxX; exact not_mem_empty x hxX
    · intro x y hxL hyL hxX hyX
      have hfin : FINSET_1.isFinite (TARSKI.upair x y) := by
        have heq : TARSKI.upair x y = TARSKI.singleton x ∪ TARSKI.singleton y := by
          apply TARSKI.extensionality; intro w
          rw [TARSKI.def2, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1]
        rw [heq]
        exact FINSET_1.union_isFinite (FINSET_1.singleton_isFinite x) (FINSET_1.singleton_isFinite y)
      have hsub : TARSKI.upair x y ⊆ X := fun w hw =>
        (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hxX) (· ▸ hyX)
      obtain ⟨z, hzL, hzX, hle⟩ := hall (TARSKI.upair x y) hfin hsub
      exact ⟨z, hzL, hzX,
        hle x hxL ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
        hle y hyL ((TARSKI.def2 x y y).mpr (Or.inr rfl))⟩

/-- Cluster registration: empty subset is directed and filtered. -/
theorem empty_isDirected_isFiltered (L : RelStr.{u}) :
    isDirected L (∅ : TarskiSet.{u}) ∧ isFiltered L (∅ : TarskiSet.{u}) :=
  ⟨fun _ _ _ _ hx => (not_mem_empty _ hx).elim,
   fun _ _ _ _ hx => (not_mem_empty _ hx).elim⟩

/-- Mizar `WAYBEL_0:3`: directedness depends only on the underlying `RelStr`. -/
theorem th3 {L1 L2 : RelStr.{u}} (hL : L1 = L2) {X1 X2 : TarskiSet.{u}}
    (hX : X1 = X2) (hd : isDirected L1 X1) : isDirected L2 X2 :=
  hL ▸ hX ▸ hd

/-- Mizar `WAYBEL_0:4`: filteredness depends only on the underlying `RelStr`. -/
theorem th4 {L1 L2 : RelStr.{u}} (hL : L1 = L2) {X1 X2 : TarskiSet.{u}}
    (hX : X1 = X2) (hf : isFiltered L1 X1) : isFiltered L2 X2 :=
  hL ▸ hX ▸ hf

/-- Mizar `WAYBEL_0:5`: `{x}` is directed and filtered in a reflexive `RelStr`. -/
theorem th5 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isDirected L (TARSKI.singleton x) ∧ isFiltered L (TARSKI.singleton x) := by
  constructor
  · intro a b _ _ ha hb
    rw [(TARSKI.def1 x a).mp ha, (TARSKI.def1 x b).mp hb]
    exact ⟨x, hx, (TARSKI.def1 x x).mpr rfl, hr x hx, hr x hx⟩
  · intro a b _ _ ha hb
    rw [(TARSKI.def1 x a).mp ha, (TARSKI.def1 x b).mp hb]
    exact ⟨x, hx, (TARSKI.def1 x x).mpr rfl, hr x hx, hr x hx⟩

/-- Cluster registrations: `L.carrier` is directed if `L` has suprema or is upper-bounded,
and filtered if `L` has infima or is lower-bounded. -/
theorem carrier_directed_of_withSuprema {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) :
    isDirected L L.carrier := fun x y hx hy _ _ => by
  obtain ⟨z, hz, hxz, hyz, _⟩ := hS.2 x y hx hy
  exact ⟨z, hz, hz, hxz, hyz⟩

theorem carrier_directed_of_upperBounded {L : RelStr.{u}} (hUB : YELLOW_0.isUpperBounded L) :
    isDirected L L.carrier := fun x y hx hy _ _ => by
  obtain ⟨z, hz, hle⟩ := hUB
  exact ⟨z, hz, hz, hle x hx hx, hle y hy hy⟩

theorem carrier_filtered_of_withInfima {L : RelStr.{u}} (hI : LATTICE3.withInfima L) :
    isFiltered L L.carrier := fun x y hx hy _ _ => by
  obtain ⟨z, hz, hzx, hzy, _⟩ := hI.2 x y hx hy
  exact ⟨z, hz, hz, hzx, hzy⟩

theorem carrier_filtered_of_lowerBounded {L : RelStr.{u}} (hLB : YELLOW_0.isLowerBounded L) :
    isFiltered L L.carrier := fun x y hx hy _ _ => by
  obtain ⟨z, hz, hle⟩ := hLB
  exact ⟨z, hz, hz, hle x hx hx, hle y hy hy⟩

/-- Mizar `WAYBEL_0:def 3`: `S is filtered-infs-inheriting`. -/
def isFilteredInfsInheriting (L S : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ S.carrier → isFiltered S X → X ≠ (∅ : TarskiSet.{u}) →
    YELLOW_0.exInfOf X L → YELLOW_0.inf X L ∈ S.carrier

/-- Mizar `WAYBEL_0:def 4`: `S is directed-sups-inheriting`. -/
def isDirectedSupsInheriting (L S : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ S.carrier → isDirected S X → X ≠ (∅ : TarskiSet.{u}) →
    YELLOW_0.exSupOf X L → YELLOW_0.sup X L ∈ S.carrier

/-- Cluster registrations: `infs-inheriting → filtered-infs-inheriting` and `sups-inheriting → directed-sups-inheriting`. -/
theorem infsInheriting_to_filtered {L S : RelStr.{u}} (h : YELLOW_0.isInfsInheriting L S) :
    isFilteredInfsInheriting L S := fun X hX _ _ hex => h X hX hex

theorem supsInheriting_to_directed {L S : RelStr.{u}} (h : YELLOW_0.isSupsInheriting L S) :
    isDirectedSupsInheriting L S := fun X hX _ _ hex => h X hX hex

/-- Mizar `WAYBEL_0:6`: filtered infs in a filtered-infs-inheriting full `SubRelStr`. -/
theorem th6 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hinh : isFilteredInfsInheriting L S)
    {X : TarskiSet.{u}} (hX : X ⊆ S.carrier) (hfil : isFiltered S X)
    (hXne : X ≠ (∅ : TarskiSet.{u})) (hex : YELLOW_0.exInfOf X L) :
    YELLOW_0.exInfOf X S ∧ YELLOW_0.inf X S = YELLOW_0.inf X L :=
  YELLOW_0.th63 ht hS hfull hX hex (hinh X hX hfil hXne hex)

/-- Mizar `WAYBEL_0:7`: directed sups in a directed-sups-inheriting full `SubRelStr`. -/
theorem th7 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : YELLOW_0.isSubRelStr L S) (hfull : YELLOW_0.isFull L S)
    (hinh : isDirectedSupsInheriting L S)
    {X : TarskiSet.{u}} (hX : X ⊆ S.carrier) (hdir : isDirected S X)
    (hXne : X ≠ (∅ : TarskiSet.{u})) (hex : YELLOW_0.exSupOf X L) :
    YELLOW_0.exSupOf X S ∧ YELLOW_0.sup X S = YELLOW_0.sup X L :=
  YELLOW_0.th64 ht hS hfull hX hex (hinh X hX hdir hXne hex)

/-! ## Nets -/

/-- Mizar `WAYBEL_0:def 5`: `f is antitone`. -/
def isAntitone (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L1.carrier → y ∈ L1.carrier → ORDERS_2.le L1 x y →
    ORDERS_2.le L2 (FUNCT_1.apply f y) (FUNCT_1.apply f x)

/-- Mizar `WAYBEL_0:struct NetStr over L`. -/
structure NetStr (L : STRUCT_0.OneSorted.{u}) extends RelStr.{u} where
  mapping : TarskiSet.{u}
  mapping_fn : FUNCT_2.isFunctionOf mapping carrier L.carrier

/-- Mizar `WAYBEL_0:def 6`: `N is directed` (for a `RelStr`). -/
def isDirectedRelStr (N : RelStr.{u}) : Prop :=
  isDirected N N.carrier

/-- Mizar `WAYBEL_0:mode prenet of L`. -/
def isPrenet {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) : Prop :=
  isDirectedRelStr N.toRelStr ∧ ¬ STRUCT_0.isEmpty N.toOneSorted

/-- Mizar `WAYBEL_0:mode net of L`. -/
def isNet {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) : Prop :=
  ORDERS_2.isTransitive N.toRelStr ∧ isPrenet N

/-- Mizar `WAYBEL_0:def 7`: `netmap(N, L)`. -/
def netmap {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) : TarskiSet.{u} :=
  N.mapping

/-- Mizar `WAYBEL_0:def 8`: `N.i`. -/
noncomputable def netApply {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) (i : TarskiSet.{u}) :
    TarskiSet.{u} :=
  FUNCT_1.apply N.mapping i

theorem netApply_mem {L : STRUCT_0.OneSorted.{u}} (hL : ¬ STRUCT_0.isEmpty L)
    (N : NetStr L) {i : TarskiSet.{u}} (hi : i ∈ N.carrier) :
    netApply N i ∈ L.carrier :=
  FUNCT_2.th5 N.mapping_fn hL hi

/-- Mizar `WAYBEL_0:def 9`: `N is monotone`. -/
def isMonotoneNet {L : RelStr.{u}} (N : NetStr L.toOneSorted) : Prop :=
  ORDERS_3.isMonotone N.toRelStr L (netmap N)

/-- Mizar `WAYBEL_0:def 10`: `N is antitone`. -/
def isAntitoneNet {L : RelStr.{u}} (N : NetStr L.toOneSorted) : Prop :=
  isAntitone N.toRelStr L (netmap N)

/-- Mizar `WAYBEL_0:def 11`: `N is_eventually_in X`. -/
def isEventuallyIn {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) (X : TarskiSet.{u}) : Prop :=
  ∃ i, i ∈ N.carrier ∧ ∀ j, j ∈ N.carrier → ORDERS_2.le N.toRelStr i j → netApply N j ∈ X

/-- Mizar `WAYBEL_0:def 12`: `N is_often_in X`. -/
def isOftenIn {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) (X : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ N.carrier → ∃ j, j ∈ N.carrier ∧ ORDERS_2.le N.toRelStr i j ∧ netApply N j ∈ X

/-- Mizar `WAYBEL_0:8`: monotonicity of `isEventuallyIn` and `isOftenIn`. -/
theorem th8 {L : STRUCT_0.OneSorted.{u}} (N : NetStr L) {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    (isEventuallyIn N X → isEventuallyIn N Y) ∧ (isOftenIn N X → isOftenIn N Y) :=
  ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, fun j hj hij => hXY _ (h j hj hij)⟩,
   fun h i hi => let ⟨j, hj, hij, hX⟩ := h i hi; ⟨j, hj, hij, hXY _ hX⟩⟩

/-- Mizar `WAYBEL_0:9`: `N is_eventually_in X ↔ ¬ N is_often_in L.carrier \ X`. -/
theorem th9 {L : STRUCT_0.OneSorted.{u}} (hL : ¬ STRUCT_0.isEmpty L)
    (N : NetStr L) (X : TarskiSet.{u}) :
    isEventuallyIn N X ↔ ¬ isOftenIn N (L.carrier \ X) := by
  constructor
  · rintro ⟨i, hi, h⟩ hoft
    obtain ⟨j, hj, hij, hdiff⟩ := hoft i hi
    exact ((XBOOLE_0.def5 _ _ _).mp hdiff).2 (h j hj hij)
  · intro hnoft
    exact Classical.byContradiction fun hnev => hnoft fun i hi =>
      Classical.byContradiction fun hnex =>
        hnev ⟨i, hi, fun j hj hij => Classical.byContradiction fun hnj =>
          hnex ⟨j, hj, hij, (XBOOLE_0.def5 _ _ _).mpr ⟨netApply_mem hL N hj, hnj⟩⟩⟩

/-- Mizar `WAYBEL_0:10`: `N is_often_in X ↔ ¬ N is_eventually_in L.carrier \ X`. -/
theorem th10 {L : STRUCT_0.OneSorted.{u}} (hL : ¬ STRUCT_0.isEmpty L)
    (N : NetStr L) (X : TarskiSet.{u}) :
    isOftenIn N X ↔ ¬ isEventuallyIn N (L.carrier \ X) := by
  constructor
  · rintro hoft ⟨i, hi, hev⟩
    obtain ⟨j, hj, hij, hjX⟩ := hoft i hi
    exact ((XBOOLE_0.def5 _ _ _).mp (hev j hj hij)).2 hjX
  · intro hnev i hi
    exact Classical.byContradiction fun hnex =>
      hnev ⟨i, hi, fun j hj hij =>
        (XBOOLE_0.def5 _ _ _).mpr ⟨netApply_mem hL N hj, fun hjX => hnex ⟨j, hj, hij, hjX⟩⟩⟩

/-- Helper: `{ N.k | k ∈ N.carrier ∧ P (N.k) }`. -/
noncomputable def netValuesWhere {L : STRUCT_0.OneSorted.{u}} (N : NetStr L)
    (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z => ∃ k, k ∈ N.carrier ∧ z = netApply N k ∧ P (netApply N k))

/-- Mizar `WAYBEL_0:sch HoldsEventually`. -/
theorem sch_HoldsEventually {L : RelStr.{u}} (hL : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (N : NetStr L.toOneSorted) (P : TarskiSet.{u} → Prop) :
    isEventuallyIn N (netValuesWhere N P) ↔
      ∃ i, i ∈ N.carrier ∧ ∀ j, j ∈ N.carrier → ORDERS_2.le N.toRelStr i j → P (netApply N j) := by
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, fun j hj hij => ?_⟩
    obtain ⟨_, k, _, heq, hPk⟩ := (AXIOMS.sep_iff _ _ _).mp (h j hj hij)
    exact heq ▸ hPk
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, fun j hj hij => (AXIOMS.sep_iff _ _ _).mpr ⟨netApply_mem hL N hj, j, hj, rfl, h j hj hij⟩⟩

/-- Mizar `WAYBEL_0:def 13`: `N is eventually-directed`. -/
def isEventuallyDirected {L : RelStr.{u}} (N : NetStr L.toOneSorted) : Prop :=
  ∀ i, i ∈ N.carrier → isEventuallyIn N (netValuesWhere N (fun z => ORDERS_2.le L (netApply N i) z))

/-- Mizar `WAYBEL_0:def 14`: `N is eventually-filtered`. -/
def isEventuallyFiltered {L : RelStr.{u}} (N : NetStr L.toOneSorted) : Prop :=
  ∀ i, i ∈ N.carrier → isEventuallyIn N (netValuesWhere N (fun z => ORDERS_2.le L z (netApply N i)))

/-- Mizar `WAYBEL_0:11`. -/
theorem th11 {L : RelStr.{u}} (hL : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (N : NetStr L.toOneSorted) :
    isEventuallyDirected N ↔
      ∀ i, i ∈ N.carrier → ∃ j, j ∈ N.carrier ∧
        ∀ k, k ∈ N.carrier → ORDERS_2.le N.toRelStr j k →
          ORDERS_2.le L (netApply N i) (netApply N k) :=
  ⟨fun h i hi => (sch_HoldsEventually hL N _).mp (h i hi),
   fun h i hi => (sch_HoldsEventually hL N _).mpr (h i hi)⟩

/-- Mizar `WAYBEL_0:12`. -/
theorem th12 {L : RelStr.{u}} (hL : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (N : NetStr L.toOneSorted) :
    isEventuallyFiltered N ↔
      ∀ i, i ∈ N.carrier → ∃ j, j ∈ N.carrier ∧
        ∀ k, k ∈ N.carrier → ORDERS_2.le N.toRelStr j k →
          ORDERS_2.le L (netApply N k) (netApply N i) :=
  ⟨fun h i hi => (sch_HoldsEventually hL N _).mp (h i hi),
   fun h i hi => (sch_HoldsEventually hL N _).mpr (h i hi)⟩

/-- Cluster registrations: monotone prenet is eventually-directed; antitone prenet is eventually-filtered. -/
theorem monotone_to_eventuallyDirected {L : RelStr.{u}} (hL : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {N : NetStr L.toOneSorted} (_hp : isPrenet N) (hm : isMonotoneNet N) :
    isEventuallyDirected N :=
  (th11 hL N).mpr fun i hi => ⟨i, hi, fun k hk hik => hm i k hi hk hik⟩

theorem antitone_to_eventuallyFiltered {L : RelStr.{u}} (hL : ¬ STRUCT_0.isEmpty L.toOneSorted)
    {N : NetStr L.toOneSorted} (_hp : isPrenet N) (ha : isAntitoneNet N) :
    isEventuallyFiltered N :=
  (th12 hL N).mpr fun i hi => ⟨i, hi, fun k hk hik => ha i k hi hk hik⟩

/-! ## Lower and Upper Closures (`downarrow`, `uparrow`) -/

/-- Mizar `WAYBEL_0:def 15`: `downarrow X`. -/
noncomputable def downarrow (L : RelStr.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun x => ∃ y, y ∈ L.carrier ∧ ORDERS_2.le L x y ∧ y ∈ X)

/-- Mizar `WAYBEL_0:def 16`: `uparrow X`. -/
noncomputable def uparrow (L : RelStr.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun x => ∃ y, y ∈ L.carrier ∧ ORDERS_2.le L y x ∧ y ∈ X)

theorem downarrow_sub (L : RelStr.{u}) (X : TarskiSet.{u}) : downarrow L X ⊆ L.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem uparrow_sub (L : RelStr.{u}) (X : TarskiSet.{u}) : uparrow L X ⊆ L.carrier :=
  fun _ hx => ((AXIOMS.sep_iff _ _ _).mp hx).1

theorem def15 {L : RelStr.{u}} {X x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x ∈ downarrow L X ↔ ∃ y, y ∈ L.carrier ∧ ORDERS_2.le L x y ∧ y ∈ X := by
  unfold downarrow; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

theorem def16 {L : RelStr.{u}} {X x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x ∈ uparrow L X ↔ ∃ y, y ∈ L.carrier ∧ ORDERS_2.le L y x ∧ y ∈ X := by
  unfold uparrow; rw [AXIOMS.sep_iff]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- Mizar `WAYBEL_0:13`: `downarrow` and `uparrow` depend only on the `RelStr`. -/
theorem th13 {L1 L2 : RelStr.{u}} (hL : L1 = L2) {X Y : TarskiSet.{u}} (hXY : X = Y) :
    downarrow L1 X = downarrow L2 Y ∧ uparrow L1 X = uparrow L2 Y :=
  ⟨hL ▸ hXY ▸ rfl, hL ▸ hXY ▸ rfl⟩

/-- Mizar `WAYBEL_0:14`. -/
theorem th14 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    downarrow L X = AXIOMS.sep L.carrier (fun x => ∃ y, y ∈ L.carrier ∧ ORDERS_2.le L x y ∧ y ∈ X) :=
  rfl

/-- Mizar `WAYBEL_0:15`. -/
theorem th15 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    uparrow L X = AXIOMS.sep L.carrier (fun x => ∃ y, y ∈ L.carrier ∧ ORDERS_2.le L y x ∧ y ∈ X) :=
  rfl

/-- Mizar `WAYBEL_0:16`: in a reflexive `RelStr`, `X ⊆ downarrow X` and `X ⊆ uparrow X`. -/
theorem th16 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    X ⊆ downarrow L X ∧ X ⊆ uparrow L X :=
  ⟨fun x hx => (def15 (hX x hx)).mpr ⟨x, hX x hx, hr x (hX x hx), hx⟩,
   fun x hx => (def16 (hX x hx)).mpr ⟨x, hX x hx, hr x (hX x hx), hx⟩⟩

/-- Cluster registrations: `downarrow X` and `uparrow X` are non-empty when `X` is non-empty. -/
theorem downarrow_nonempty {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hne : X ≠ (∅ : TarskiSet.{u})) :
    downarrow L X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  intro h; have h1 := (th16 hr hX).1 x hx; rw [h] at h1; exact not_mem_empty x h1

theorem uparrow_nonempty {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hne : X ≠ (∅ : TarskiSet.{u})) :
    uparrow L X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hne
  intro h; have h1 := (th16 hr hX).2 x hx; rw [h] at h1; exact not_mem_empty x h1

/-- Mizar `WAYBEL_0:def 17`: `downarrow x`. -/
noncomputable def downarrowPt (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  downarrow L (TARSKI.singleton x)

/-- Mizar `WAYBEL_0:def 18`: `uparrow x`. -/
noncomputable def uparrowPt (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  uparrow L (TARSKI.singleton x)

/-- Mizar `WAYBEL_0:17`: `y ∈ downarrow x ↔ y ≤ x`. -/
theorem th17 {L : RelStr.{u}} {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    y ∈ downarrowPt L x ↔ ORDERS_2.le L y x := by
  unfold downarrowPt
  rw [def15 hy]
  exact ⟨fun ⟨z, _, hyz, hz⟩ => (TARSKI.def1 x z).mp hz ▸ hyz,
         fun h => ⟨x, hx, h, (TARSKI.def1 x x).mpr rfl⟩⟩

/-- Mizar `WAYBEL_0:18`: `y ∈ uparrow x ↔ x ≤ y`. -/
theorem th18 {L : RelStr.{u}} {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    y ∈ uparrowPt L x ↔ ORDERS_2.le L x y := by
  unfold uparrowPt
  rw [def16 hy]
  exact ⟨fun ⟨z, _, hzy, hz⟩ => (TARSKI.def1 x z).mp hz ▸ hzy,
         fun h => ⟨x, hx, h, (TARSKI.def1 x x).mpr rfl⟩⟩

/-- Mizar `WAYBEL_0:19`: `downarrow x = downarrow y → x = y`. -/
theorem th19 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (heq : downarrowPt L x = downarrowPt L y) : x = y := by
  have hxy : ORDERS_2.le L x y := (th17 hy hx).mp (heq ▸ (th17 hx hx).mpr (hr x hx))
  have hyx : ORDERS_2.le L y x := (th17 hx hy).mp (heq.symm ▸ (th17 hy hy).mpr (hr y hy))
  exact ha x y hx hy hxy hyx

/-- Mizar `WAYBEL_0:20`: `uparrow x = uparrow y → x = y`. -/
theorem th20 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (heq : uparrowPt L x = uparrowPt L y) : x = y := by
  have hyx : ORDERS_2.le L y x := (th18 hy hx).mp (heq ▸ (th18 hx hx).mpr (hr x hx))
  have hxy : ORDERS_2.le L x y := (th18 hx hy).mp (heq.symm ▸ (th18 hy hy).mpr (hr y hy))
  exact ha x y hx hy hxy hyx

/-- Mizar `WAYBEL_0:21`: `x ≤ y → downarrow x ⊆ downarrow y`. -/
theorem th21 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : ORDERS_2.le L x y) : downarrowPt L x ⊆ downarrowPt L y := fun z hz => by
  have hzL : z ∈ L.carrier := downarrow_sub L _ z hz
  exact (th17 hy hzL).mpr (ht z x y hzL hx hy ((th17 hx hzL).mp hz) hxy)

/-- Mizar `WAYBEL_0:22`: `x ≤ y → uparrow y ⊆ uparrow x`. -/
theorem th22 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : ORDERS_2.le L x y) : uparrowPt L y ⊆ uparrowPt L x := fun z hz => by
  have hzL : z ∈ L.carrier := uparrow_sub L _ z hz
  exact (th18 hx hzL).mpr (ht x y z hx hy hzL hxy ((th18 hy hzL).mp hz))

/-- Cluster registrations: `downarrow x` is non-empty directed; `uparrow x` is non-empty filtered. -/
theorem downarrowPt_nonempty_directed {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    downarrowPt L x ≠ (∅ : TarskiSet.{u}) ∧ isDirected L (downarrowPt L x) := by
  have hxmem : x ∈ downarrowPt L x := (th17 hx hx).mpr (hr x hx)
  refine ⟨fun h => by rw [h] at hxmem; exact not_mem_empty x hxmem,
    fun a b ha hb haD hbD => ⟨x, hx, hxmem, (th17 hx ha).mp haD, (th17 hx hb).mp hbD⟩⟩

theorem uparrowPt_nonempty_filtered {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    uparrowPt L x ≠ (∅ : TarskiSet.{u}) ∧ isFiltered L (uparrowPt L x) := by
  have hxmem : x ∈ uparrowPt L x := (th18 hx hx).mpr (hr x hx)
  refine ⟨fun h => by rw [h] at hxmem; exact not_mem_empty x hxmem,
    fun a b ha hb haU hbU => ⟨x, hx, hxmem, (th18 hx ha).mp haU, (th18 hx hb).mp hbU⟩⟩

/-- Mizar `WAYBEL_0:def 19`: `X is lower`. -/
def isLower (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → ORDERS_2.le L y x → y ∈ X

/-- Mizar `WAYBEL_0:def 20`: `X is upper`. -/
def isUpper (L : RelStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → ORDERS_2.le L x y → y ∈ X

/-- Mizar `WAYBEL_0:23`: `X is lower ↔ downarrow X ⊆ X`. -/
theorem th23 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    isLower L X ↔ downarrow L X ⊆ X := by
  constructor
  · intro hlow y hy
    have hyL : y ∈ L.carrier := downarrow_sub L X y hy
    obtain ⟨x, hxL, hyx, hxX⟩ := (def15 hyL).mp hy
    exact hlow x y hxL hyL hxX hyx
  · intro hsub x y hxL hyL hxX hyx
    exact hsub y ((def15 hyL).mpr ⟨x, hxL, hyx, hxX⟩)

/-- Mizar `WAYBEL_0:24`: `X is upper ↔ uparrow X ⊆ X`. -/
theorem th24 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    isUpper L X ↔ uparrow L X ⊆ X := by
  constructor
  · intro hup y hy
    have hyL : y ∈ L.carrier := uparrow_sub L X y hy
    obtain ⟨x, hxL, hxy, hxX⟩ := (def16 hyL).mp hy
    exact hup x y hxL hyL hxX hxy
  · intro hsub x y hxL hyL hxX hxy
    exact hsub y ((def16 hyL).mpr ⟨x, hxL, hxy, hxX⟩)

/-- Mizar `WAYBEL_0:25`: `isLower` and `isUpper` depend only on the `RelStr`. -/
theorem th25 {L1 L2 : RelStr.{u}} (hL : L1 = L2) {X1 X2 : TarskiSet.{u}} (hX : X1 = X2) :
    (isLower L1 X1 → isLower L2 X2) ∧ (isUpper L1 X1 → isUpper L2 X2) :=
  ⟨fun h => hL ▸ hX ▸ h, fun h => hL ▸ hX ▸ h⟩

/-- Mizar `WAYBEL_0:26`: union of lower subsets is lower. -/
theorem th26 {L : RelStr.{u}} {A : TarskiSet.{u}}
    (hA : ∀ X, X ∈ A → isLower L X) : isLower L (TARSKI.union A) := by
  intro x y hxL hyL hxU hyx
  obtain ⟨X, hxX, hXA⟩ := (TARSKI.def4 A x).mp hxU
  exact (TARSKI.def4 A y).mpr ⟨X, hA X hXA x y hxL hyL hxX hyx, hXA⟩

/-- Mizar `WAYBEL_0:27`: intersection and union of lower subsets are lower. -/
theorem th27 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hX : isLower L X) (hY : isLower L Y) :
    isLower L (X ∩ Y) ∧ isLower L (X ∪ Y) := by
  refine ⟨fun x y hxL hyL hxy hyx => ?_, fun x y hxL hyL hxy hyx => ?_⟩
  · obtain ⟨hxX, hxY⟩ := (XBOOLE_0.def4 X Y x).mp hxy
    exact (XBOOLE_0.def4 X Y y).mpr ⟨hX x y hxL hyL hxX hyx, hY x y hxL hyL hxY hyx⟩
  · rcases (XBOOLE_0.def3 X Y x).mp hxy with hxX | hxY
    · exact (XBOOLE_0.def3 X Y y).mpr (Or.inl (hX x y hxL hyL hxX hyx))
    · exact (XBOOLE_0.def3 X Y y).mpr (Or.inr (hY x y hxL hyL hxY hyx))

/-- Mizar `WAYBEL_0:28`: union of upper subsets is upper. -/
theorem th28 {L : RelStr.{u}} {A : TarskiSet.{u}}
    (hA : ∀ X, X ∈ A → isUpper L X) : isUpper L (TARSKI.union A) := by
  intro x y hxL hyL hxU hxy
  obtain ⟨X, hxX, hXA⟩ := (TARSKI.def4 A x).mp hxU
  exact (TARSKI.def4 A y).mpr ⟨X, hA X hXA x y hxL hyL hxX hxy, hXA⟩

/-- Mizar `WAYBEL_0:29`: intersection and union of upper subsets are upper. -/
theorem th29 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hX : isUpper L X) (hY : isUpper L Y) :
    isUpper L (X ∩ Y) ∧ isUpper L (X ∪ Y) := by
  refine ⟨fun x y hxL hyL hxy hxy' => ?_, fun x y hxL hyL hxy hxy' => ?_⟩
  · obtain ⟨hxX, hxY⟩ := (XBOOLE_0.def4 X Y x).mp hxy
    exact (XBOOLE_0.def4 X Y y).mpr ⟨hX x y hxL hyL hxX hxy', hY x y hxL hyL hxY hxy'⟩
  · rcases (XBOOLE_0.def3 X Y x).mp hxy with hxX | hxY
    · exact (XBOOLE_0.def3 X Y y).mpr (Or.inl (hX x y hxL hyL hxX hxy'))
    · exact (XBOOLE_0.def3 X Y y).mpr (Or.inr (hY x y hxL hyL hxY hxy'))

/-- Cluster registrations: `downarrow X` is lower and `uparrow X` is upper in a transitive `RelStr`. -/
theorem downarrow_isLower {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (X : TarskiSet.{u}) :
    isLower L (downarrow L X) := by
  intro x y hxL hyL hxD hyx
  obtain ⟨z, hzL, hxz, hzX⟩ := (def15 hxL).mp hxD
  exact (def15 hyL).mpr ⟨z, hzL, ht y x z hyL hxL hzL hyx hxz, hzX⟩

theorem uparrow_isUpper {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (X : TarskiSet.{u}) :
    isUpper L (uparrow L X) := by
  intro x y hxL hyL hxU hxy
  obtain ⟨z, hzL, hzx, hzX⟩ := (def16 hxL).mp hxU
  exact (def16 hyL).mpr ⟨z, hzL, ht z x y hzL hxL hyL hzx hxy, hzX⟩

/-- Mizar `WAYBEL_0:30`: `X is directed ↔ downarrow X is directed`. -/
theorem th30 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    isDirected L X ↔ isDirected L (downarrow L X) := by
  constructor
  · intro hdir a b ha hb haD hbD
    obtain ⟨x, hxL, hax, hxX⟩ := (def15 ha).mp haD
    obtain ⟨y, hyL, hby, hyX⟩ := (def15 hb).mp hbD
    obtain ⟨z, hzL, hzX, hxz, hyz⟩ := hdir x y hxL hyL hxX hyX
    exact ⟨z, hzL, (th16 hr hX).1 z hzX,
      ht a x z ha hxL hzL hax hxz, ht b y z hb hyL hzL hby hyz⟩
  · intro hdir a b ha hb haX hbX
    obtain ⟨w, hwL, hwD, haw, hbw⟩ := hdir a b ha hb ((th16 hr hX).1 a haX) ((th16 hr hX).1 b hbX)
    obtain ⟨z, hzL, hwz, hzX⟩ := (def15 hwL).mp hwD
    exact ⟨z, hzL, hzX, ht a w z ha hwL hzL haw hwz, ht b w z hb hwL hzL hbw hwz⟩

/-- Mizar `WAYBEL_0:31`: upper bounds of `X` and `downarrow X` coincide. -/
theorem th31 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X x : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hx : x ∈ L.carrier) :
    LATTICE3.isSetLEThan L X x ↔ LATTICE3.isSetLEThan L (downarrow L X) x := by
  constructor
  · intro h a ha haD
    obtain ⟨y, hyL, hay, hyX⟩ := (def15 ha).mp haD
    exact ht a y x ha hyL hx hay (h y hyL hyX)
  · intro h a ha haX
    exact h a ha ((th16 hr hX).1 a haX)

/-- Mizar `WAYBEL_0:32`: `exSupOf X L ↔ exSupOf (downarrow X) L`. -/
theorem th32 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    YELLOW_0.exSupOf X L ↔ YELLOW_0.exSupOf (downarrow L X) L :=
  ⟨YELLOW_0.th46 (fun _ hx => th31 hr ht hX hx),
   YELLOW_0.th46 (fun _ hx => (th31 hr ht hX hx).symm)⟩

/-- Mizar `WAYBEL_0:33`: `sup X = sup (downarrow X)`. -/
theorem th33 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hex : YELLOW_0.exSupOf X L) :
    YELLOW_0.sup X L = YELLOW_0.sup (downarrow L X) L :=
  YELLOW_0.th47 hex (fun _ hx => th31 hr ht hX hx)

/-- Mizar `WAYBEL_0:34`: `exSupOf (downarrow x) L ∧ sup (downarrow x) = x`. -/
theorem th34 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    YELLOW_0.exSupOf (downarrowPt L x) L ∧ YELLOW_0.sup (downarrowPt L x) L = x := by
  have hsub : TARSKI.singleton x ⊆ L.carrier := fun w hw => (TARSKI.def1 x w).mp hw ▸ hx
  have h38 := YELLOW_0.th38 hP.1 hP.2.2 hx
  have h39 := YELLOW_0.th39 hP.1 hP.2.2 hx
  exact ⟨(th32 hP.1 hP.2.1 hsub).mp h38.1,
    (th33 hP.1 hP.2.1 hsub h38.1).symm.trans h39.1⟩

/-- Mizar `WAYBEL_0:35`: `X is filtered ↔ uparrow X is filtered`. -/
theorem th35 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    isFiltered L X ↔ isFiltered L (uparrow L X) := by
  constructor
  · intro hfil a b ha hb haU hbU
    obtain ⟨x, hxL, hxa, hxX⟩ := (def16 ha).mp haU
    obtain ⟨y, hyL, hyb, hyX⟩ := (def16 hb).mp hbU
    obtain ⟨z, hzL, hzX, hzx, hzy⟩ := hfil x y hxL hyL hxX hyX
    exact ⟨z, hzL, (th16 hr hX).2 z hzX,
      ht z x a hzL hxL ha hzx hxa, ht z y b hzL hyL hb hzy hyb⟩
  · intro hfil a b ha hb haX hbX
    obtain ⟨w, hwL, hwU, hwa, hwb⟩ := hfil a b ha hb ((th16 hr hX).2 a haX) ((th16 hr hX).2 b hbX)
    obtain ⟨z, hzL, hzw, hzX⟩ := (def16 hwL).mp hwU
    exact ⟨z, hzL, hzX, ht z w a hzL hwL ha hzw hwa, ht z w b hzL hwL hb hzw hwb⟩

/-- Mizar `WAYBEL_0:36`: lower bounds of `X` and `uparrow X` coincide. -/
theorem th36 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X x : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hx : x ∈ L.carrier) :
    LATTICE3.isLEThan L x X ↔ LATTICE3.isLEThan L x (uparrow L X) := by
  constructor
  · intro h a ha haU
    obtain ⟨y, hyL, hya, hyX⟩ := (def16 ha).mp haU
    exact ht x y a hx hyL ha (h y hyL hyX) hya
  · intro h a ha haX
    exact h a ha ((th16 hr hX).2 a haX)

/-- Mizar `WAYBEL_0:37`: `exInfOf X L ↔ exInfOf (uparrow X) L`. -/
theorem th37 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    YELLOW_0.exInfOf X L ↔ YELLOW_0.exInfOf (uparrow L X) L :=
  ⟨YELLOW_0.th48 (fun _ hx => th36 hr ht hX hx),
   YELLOW_0.th48 (fun _ hx => (th36 hr ht hX hx).symm)⟩

/-- Mizar `WAYBEL_0:38`: `inf X = inf (uparrow X)`. -/
theorem th38 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hex : YELLOW_0.exInfOf X L) :
    YELLOW_0.inf X L = YELLOW_0.inf (uparrow L X) L :=
  YELLOW_0.th49 hex (fun _ hx => th36 hr ht hX hx)

/-- Mizar `WAYBEL_0:39`: `exInfOf (uparrow x) L ∧ inf (uparrow x) = x`. -/
theorem th39 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    YELLOW_0.exInfOf (uparrowPt L x) L ∧ YELLOW_0.inf (uparrowPt L x) L = x := by
  have hsub : TARSKI.singleton x ⊆ L.carrier := fun w hw => (TARSKI.def1 x w).mp hw ▸ hx
  have h38 := YELLOW_0.th38 hP.1 hP.2.2 hx
  have h39 := YELLOW_0.th39 hP.1 hP.2.2 hx
  exact ⟨(th37 hP.1 hP.2.1 hsub).mp h38.2,
    (th38 hP.1 hP.2.1 hsub h38.2).symm.trans h39.2⟩

/-! ## Ideals and Filters -/

theorem posetJoin_spec {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x y ∈ L.carrier ∧
      ORDERS_2.le L x (LATTICE3.posetJoin L x y) ∧
      ORDERS_2.le L y (LATTICE3.posetJoin L x y) ∧
      ∀ c, c ∈ L.carrier → ORDERS_2.le L x c → ORDERS_2.le L y c →
        ORDERS_2.le L (LATTICE3.posetJoin L x y) c := by
  have hex := hS.2 x y hx hy
  unfold LATTICE3.posetJoin
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem posetMeet_spec {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetMeet L x y ∈ L.carrier ∧
      ORDERS_2.le L (LATTICE3.posetMeet L x y) x ∧
      ORDERS_2.le L (LATTICE3.posetMeet L x y) y ∧
      ∀ c, c ∈ L.carrier → ORDERS_2.le L c x → ORDERS_2.le L c y →
        ORDERS_2.le L c (LATTICE3.posetMeet L x y) := by
  have hex := hI.2 x y hx hy
  unfold LATTICE3.posetMeet
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Mizar `WAYBEL_0:mode Ideal of L`. -/
def isIdeal (L : RelStr.{u}) (I : TarskiSet.{u}) : Prop :=
  I ⊆ L.carrier ∧ I ≠ (∅ : TarskiSet.{u}) ∧ isLower L I ∧ isDirected L I

/-- Mizar `WAYBEL_0:mode Filter of L`. -/
def isFilter (L : RelStr.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ L.carrier ∧ F ≠ (∅ : TarskiSet.{u}) ∧ isUpper L F ∧ isFiltered L F

/-- Mizar `WAYBEL_0:40`: a lower subset of a `with_suprema` antisymmetric `RelStr` is directed iff closed under binary join. -/
theorem th40 {L : RelStr.{u}} (_ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L)
    {X : TarskiSet.{u}} (hlow : isLower L X) :
    isDirected L X ↔ ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → y ∈ X →
      LATTICE3.posetJoin L x y ∈ X := by
  constructor
  · intro hdir x y hx hy hxX hyX
    obtain ⟨z, hzL, hzX, hxz, hyz⟩ := hdir x y hx hy hxX hyX
    have h22 := posetJoin_spec hS hx hy
    exact hlow z _ hzL h22.1 hzX (h22.2.2.2 z hzL hxz hyz)
  · intro hcl x y hx hy hxX hyX
    have h22 := posetJoin_spec hS hx hy
    exact ⟨LATTICE3.posetJoin L x y, h22.1, hcl x y hx hy hxX hyX, h22.2.1, h22.2.2.1⟩

/-- Mizar `WAYBEL_0:41`: an upper subset of a `with_infima` antisymmetric `RelStr` is filtered iff closed under binary meet. -/
theorem th41 {L : RelStr.{u}} (_ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {X : TarskiSet.{u}} (hup : isUpper L X) :
    isFiltered L X ↔ ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → y ∈ X →
      LATTICE3.posetMeet L x y ∈ X := by
  constructor
  · intro hfil x y hx hy hxX hyX
    obtain ⟨z, hzL, hzX, hzx, hzy⟩ := hfil x y hx hy hxX hyX
    have h23 := posetMeet_spec hI hx hy
    exact hup z _ hzL h23.1 hzX (h23.2.2.2 z hzL hzx hzy)
  · intro hcl x y hx hy hxX hyX
    have h23 := posetMeet_spec hI hx hy
    exact ⟨LATTICE3.posetMeet L x y, h23.1, hcl x y hx hy hxX hyX, h23.2.1, h23.2.2.1⟩

/-- Mizar `WAYBEL_0:42`: a non-empty lower subset of a `with_suprema` poset is directed iff closed under non-empty finite sups. -/
theorem th42 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) (hlow : isLower L X) :
    isDirected L X ↔ ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) →
      YELLOW_0.sup Y L ∈ X := by
  constructor
  · intro hdir Y hYfin hYX hYne
    have hsub : Y ⊆ L.carrier := fun w hw => hX w (hYX w hw)
    have hex := (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYfin hYne hsub
    have hspec := YELLOW_0.def9 hex
    obtain ⟨x, hxL, hxX, hYx⟩ := (th1 hS.1 hP.2.1 hX).mp ⟨hXne, hdir⟩ Y hYfin hYX
    exact hlow x _ hxL hspec.1 hxX (hspec.2.2.1 x hxL hYx)
  · intro hcl
    refine ((th1 hS.1 hP.2.1 hX).mpr fun Y hYfin hYX => ?_).2
    by_cases hYne : Y = (∅ : TarskiSet.{u})
    · obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
      exact ⟨x0, hX x0 hx0, hx0, fun b _ hb => (not_mem_empty b (hYne ▸ hb)).elim⟩
    · have hsub : Y ⊆ L.carrier := fun w hw => hX w (hYX w hw)
      have hex := (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYfin hYne hsub
      have hspec := YELLOW_0.def9 hex
      exact ⟨YELLOW_0.sup Y L, hspec.1, hcl Y hYfin hYX hYne, hspec.2.1⟩

/-- Mizar `WAYBEL_0:43`: a non-empty upper subset of a `with_infima` poset is filtered iff closed under non-empty finite infs. -/
theorem th43 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) (hup : isUpper L X) :
    isFiltered L X ↔ ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) →
      YELLOW_0.inf Y L ∈ X := by
  constructor
  · intro hfil Y hYfin hYX hYne
    have hsub : Y ⊆ L.carrier := fun w hw => hX w (hYX w hw)
    have hex := (YELLOW_0.th55 hI.1 hP.1 hP.2.1 hP.2.2).mp hI Y hYfin hYne hsub
    have hspec := YELLOW_0.def10 hex
    obtain ⟨x, hxL, hxX, hxY⟩ := (th2 hI.1 hP.2.1 hX).mp ⟨hXne, hfil⟩ Y hYfin hYX
    exact hup x _ hxL hspec.1 hxX (hspec.2.2.1 x hxL hxY)
  · intro hcl
    refine ((th2 hI.1 hP.2.1 hX).mpr fun Y hYfin hYX => ?_).2
    by_cases hYne : Y = (∅ : TarskiSet.{u})
    · obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
      exact ⟨x0, hX x0 hx0, hx0, fun b _ hb => (not_mem_empty b (hYne ▸ hb)).elim⟩
    · have hsub : Y ⊆ L.carrier := fun w hw => hX w (hYX w hw)
      have hex := (YELLOW_0.th55 hI.1 hP.1 hP.2.1 hP.2.2).mp hI Y hYfin hYne hsub
      have hspec := YELLOW_0.def10 hex
      exact ⟨YELLOW_0.inf Y L, hspec.1, hcl Y hYfin hYX hYne, hspec.2.1⟩

/-- Mizar `WAYBEL_0:44`: intersection of lower directed subsets is directed if `L` has suprema or infima. -/
theorem th44 {L : RelStr.{u}} (_ha : ORDERS_2.isAntisymmetric L)
    (hSI : LATTICE3.withSuprema L ∨ LATTICE3.withInfima L)
    {X Y : TarskiSet.{u}} (hXl : isLower L X) (hXd : isDirected L X)
    (hYl : isLower L Y) (hYd : isDirected L Y) :
    isDirected L (X ∩ Y) := by
  rcases hSI with hS | hI
  · refine (th40 _ha hS (th27 hXl hYl).1).mpr fun x y hx hy hxI hyI => ?_
    obtain ⟨hxX, hxY⟩ := (XBOOLE_0.def4 X Y x).mp hxI
    obtain ⟨hyX, hyY⟩ := (XBOOLE_0.def4 X Y y).mp hyI
    exact (XBOOLE_0.def4 X Y _).mpr
      ⟨(th40 _ha hS hXl).mp hXd x y hx hy hxX hyX,
       (th40 _ha hS hYl).mp hYd x y hx hy hxY hyY⟩
  · intro x y hx hy hxI hyI
    obtain ⟨hxX, hxY⟩ := (XBOOLE_0.def4 X Y x).mp hxI
    obtain ⟨hyX, hyY⟩ := (XBOOLE_0.def4 X Y y).mp hyI
    obtain ⟨zx, hzxL, hzxX, hxzx, hyzx⟩ := hXd x y hx hy hxX hyX
    obtain ⟨zy, hzyL, hzyY, hxzy, hyzy⟩ := hYd x y hx hy hxY hyY
    have h23 := posetMeet_spec hI hzxL hzyL
    refine ⟨LATTICE3.posetMeet L zx zy, h23.1,
      (XBOOLE_0.def4 X Y _).mpr ⟨hXl zx _ hzxL h23.1 hzxX h23.2.1, hYl zy _ hzyL h23.1 hzyY h23.2.2.1⟩,
      h23.2.2.2 x hx hxzx hxzy, h23.2.2.2 y hy hyzx hyzy⟩

/-- Mizar `WAYBEL_0:45`: intersection of upper filtered subsets is filtered if `L` has suprema or infima. -/
theorem th45 {L : RelStr.{u}} (_ha : ORDERS_2.isAntisymmetric L)
    (hSI : LATTICE3.withSuprema L ∨ LATTICE3.withInfima L)
    {X Y : TarskiSet.{u}} (hXu : isUpper L X) (hXf : isFiltered L X)
    (hYu : isUpper L Y) (hYf : isFiltered L Y) :
    isFiltered L (X ∩ Y) := by
  rcases hSI with hS | hI
  · intro x y hx hy hxI hyI
    obtain ⟨hxX, hxY⟩ := (XBOOLE_0.def4 X Y x).mp hxI
    obtain ⟨hyX, hyY⟩ := (XBOOLE_0.def4 X Y y).mp hyI
    obtain ⟨zx, hzxL, hzxX, hzxx, hzxy⟩ := hXf x y hx hy hxX hyX
    obtain ⟨zy, hzyL, hzyY, hzyx, hzyy⟩ := hYf x y hx hy hxY hyY
    have h22 := posetJoin_spec hS hzxL hzyL
    refine ⟨LATTICE3.posetJoin L zx zy, h22.1,
      (XBOOLE_0.def4 X Y _).mpr ⟨hXu zx _ hzxL h22.1 hzxX h22.2.1, hYu zy _ hzyL h22.1 hzyY h22.2.2.1⟩,
      h22.2.2.2 x hx hzxx hzyx, h22.2.2.2 y hy hzxy hzyy⟩
  · refine (th41 _ha hI (th29 hXu hYu).1).mpr fun x y hx hy hxI hyI => ?_
    obtain ⟨hxX, hxY⟩ := (XBOOLE_0.def4 X Y x).mp hxI
    obtain ⟨hyX, hyY⟩ := (XBOOLE_0.def4 X Y y).mp hyI
    exact (XBOOLE_0.def4 X Y _).mpr
      ⟨(th41 _ha hI hXu).mp hXf x y hx hy hxX hyX,
       (th41 _ha hI hYu).mp hYf x y hx hy hxY hyY⟩

/-- Mizar `WAYBEL_0:46`: directed union of directed subsets is directed. -/
theorem th46 {L : RelStr.{u}} {A : TarskiSet.{u}}
    (hAd : ∀ X, X ∈ A → isDirected L X)
    (hAu : ∀ X Y, X ∈ A → Y ∈ A → ∃ Z, Z ∈ A ∧ X ∪ Y ⊆ Z) :
    isDirected L (TARSKI.union A) := by
  intro x y hx hy hxU hyU
  obtain ⟨X, hxX, hXA⟩ := (TARSKI.def4 A x).mp hxU
  obtain ⟨Y, hyY, hYA⟩ := (TARSKI.def4 A y).mp hyU
  obtain ⟨Z, hZA, hsub⟩ := hAu X Y hXA hYA
  have hxZ : x ∈ Z := hsub x ((XBOOLE_0.def3 X Y x).mpr (Or.inl hxX))
  have hyZ : y ∈ Z := hsub y ((XBOOLE_0.def3 X Y y).mpr (Or.inr hyY))
  obtain ⟨z, hzL, hzZ, hxz, hyz⟩ := hAd Z hZA x y hx hy hxZ hyZ
  exact ⟨z, hzL, (TARSKI.def4 A z).mpr ⟨Z, hzZ, hZA⟩, hxz, hyz⟩

/-- Mizar `WAYBEL_0:47`: directed union of filtered subsets is filtered. -/
theorem th47 {L : RelStr.{u}} {A : TarskiSet.{u}}
    (hAf : ∀ X, X ∈ A → isFiltered L X)
    (hAu : ∀ X Y, X ∈ A → Y ∈ A → ∃ Z, Z ∈ A ∧ X ∪ Y ⊆ Z) :
    isFiltered L (TARSKI.union A) := by
  intro x y hx hy hxU hyU
  obtain ⟨X, hxX, hXA⟩ := (TARSKI.def4 A x).mp hxU
  obtain ⟨Y, hyY, hYA⟩ := (TARSKI.def4 A y).mp hyU
  obtain ⟨Z, hZA, hsub⟩ := hAu X Y hXA hYA
  have hxZ : x ∈ Z := hsub x ((XBOOLE_0.def3 X Y x).mpr (Or.inl hxX))
  have hyZ : y ∈ Z := hsub y ((XBOOLE_0.def3 X Y y).mpr (Or.inr hyY))
  obtain ⟨z, hzL, hzZ, hzx, hzy⟩ := hAf Z hZA x y hx hy hxZ hyZ
  exact ⟨z, hzL, (TARSKI.def4 A z).mpr ⟨Z, hzZ, hZA⟩, hzx, hzy⟩

/-- Mizar `WAYBEL_0:def 21`: principal ideal. -/
def isPrincipalIdeal (L : RelStr.{u}) (I : TarskiSet.{u}) : Prop :=
  ∃ x, x ∈ L.carrier ∧ x ∈ I ∧ LATTICE3.isSetLEThan L I x

/-- Mizar `WAYBEL_0:def 22`: principal filter. -/
def isPrincipalFilter (L : RelStr.{u}) (F : TarskiSet.{u}) : Prop :=
  ∃ x, x ∈ L.carrier ∧ x ∈ F ∧ LATTICE3.isLEThan L x F

/-- Mizar `WAYBEL_0:48`: an ideal is principal iff it equals `downarrow x` for some `x`. -/
theorem th48 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (_ht : ORDERS_2.isTransitive L)
    {I : TarskiSet.{u}} (hI : isIdeal L I) :
    isPrincipalIdeal L I ↔ ∃ x, x ∈ L.carrier ∧ I = downarrowPt L x := by
  constructor
  · rintro ⟨x, hxL, hxI, hIx⟩
    refine ⟨x, hxL, TARSKI.extensionality fun y => ⟨fun hyI => ?_, fun hyD => ?_⟩⟩
    · have hyL := hI.1 y hyI
      exact (th17 hxL hyL).mpr (hIx y hyL hyI)
    · have hyL := downarrow_sub L _ y hyD
      exact hI.2.2.1 x y hxL hyL hxI ((th17 hxL hyL).mp hyD)
  · rintro ⟨x, hxL, rfl⟩
    exact ⟨x, hxL, (th17 hxL hxL).mpr (hr x hxL), fun y hyL hyD => (th17 hxL hyL).mp hyD⟩

/-- Mizar `WAYBEL_0:49`: a filter is principal iff it equals `uparrow x` for some `x`. -/
theorem th49 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (_ht : ORDERS_2.isTransitive L)
    {F : TarskiSet.{u}} (hF : isFilter L F) :
    isPrincipalFilter L F ↔ ∃ x, x ∈ L.carrier ∧ F = uparrowPt L x := by
  constructor
  · rintro ⟨x, hxL, hxF, hxF'⟩
    refine ⟨x, hxL, TARSKI.extensionality fun y => ⟨fun hyF => ?_, fun hyU => ?_⟩⟩
    · have hyL := hF.1 y hyF
      exact (th18 hxL hyL).mpr (hxF' y hyL hyF)
    · have hyL := uparrow_sub L _ y hyU
      exact hF.2.2.1 x y hxL hyL hxF ((th18 hxL hyL).mp hyU)
  · rintro ⟨x, hxL, rfl⟩
    exact ⟨x, hxL, (th18 hxL hxL).mpr (hr x hxL), fun y hyL hyU => (th18 hxL hyL).mp hyU⟩


/-- Mizar `WAYBEL_0:def 23`: `Ids L`, the set of all ideals of `L`. -/
noncomputable def Ids (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool L.carrier) (isIdeal L)

/-- Mizar `WAYBEL_0:def 24`: `Filt L`, the set of all filters of `L`. -/
noncomputable def Filt (L : RelStr.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool L.carrier) (isFilter L)

/-- Mizar `WAYBEL_0:def 25`: `Ids_0 L = Ids L ∪ {∅}`. -/
noncomputable def Ids_0 (L : RelStr.{u}) : TarskiSet.{u} :=
  Ids L ∪ TARSKI.singleton (∅ : TarskiSet.{u})

/-- Mizar `WAYBEL_0:def 26`: `Filt_0 L = Filt L ∪ {∅}`. -/
noncomputable def Filt_0 (L : RelStr.{u}) : TarskiSet.{u} :=
  Filt L ∪ TARSKI.singleton (∅ : TarskiSet.{u})

/-- Mizar `WAYBEL_0:def 27`: `finsups X`. -/
noncomputable def finsups (L : RelStr.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z =>
    ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exSupOf Y L ∧ z = YELLOW_0.sup Y L)

/-- Mizar `WAYBEL_0:def 28`: `fininfs X`. -/
noncomputable def fininfs (L : RelStr.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z =>
    ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exInfOf Y L ∧ z = YELLOW_0.inf Y L)

theorem finsups_sub (L : RelStr.{u}) (X : TarskiSet.{u}) : finsups L X ⊆ L.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

theorem fininfs_sub (L : RelStr.{u}) (X : TarskiSet.{u}) : fininfs L X ⊆ L.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

theorem mem_finsups_iff {L : RelStr.{u}} {X z : TarskiSet.{u}} :
    z ∈ finsups L X ↔
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exSupOf Y L ∧ z = YELLOW_0.sup Y L := by
  unfold finsups; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun ⟨Y, hYf, hYX, hex, heq⟩ =>
    ⟨heq ▸ (YELLOW_0.def9 hex).1, Y, hYf, hYX, hex, heq⟩⟩

theorem mem_fininfs_iff {L : RelStr.{u}} {X z : TarskiSet.{u}} :
    z ∈ fininfs L X ↔
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exInfOf Y L ∧ z = YELLOW_0.inf Y L := by
  unfold fininfs; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun ⟨Y, hYf, hYX, hex, heq⟩ =>
    ⟨heq ▸ (YELLOW_0.def10 hex).1, Y, hYf, hYX, hex, heq⟩⟩

/-- Cluster registrations: `finsups X` / `fininfs X` are non-empty under boundedness or non-emptiness. -/
theorem finsups_nonempty_of_lowerBounded {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hlb : YELLOW_0.isLowerBounded L) (X : TarskiSet.{u}) :
    finsups L X ≠ (∅ : TarskiSet.{u}) := by
  have hex := (YELLOW_0.th42 hlb ha).1
  have hmem : YELLOW_0.sup (∅ : TarskiSet.{u}) L ∈ finsups L X :=
    mem_finsups_iff.mpr ⟨∅, FINSET_1.empty_isFinite, fun _ h => (not_mem_empty _ h).elim, hex, rfl⟩
  intro h; rw [h] at hmem; exact not_mem_empty _ hmem

theorem fininfs_nonempty_of_upperBounded {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hub : YELLOW_0.isUpperBounded L) (X : TarskiSet.{u}) :
    fininfs L X ≠ (∅ : TarskiSet.{u}) := by
  have hex := (YELLOW_0.th43 hub ha).1
  have hmem : YELLOW_0.inf (∅ : TarskiSet.{u}) L ∈ fininfs L X :=
    mem_fininfs_iff.mpr ⟨∅, FINSET_1.empty_isFinite, fun _ h => (not_mem_empty _ h).elim, hex, rfl⟩
  intro h; rw [h] at hmem; exact not_mem_empty _ hmem

/-- Mizar `WAYBEL_0:50`: `X ⊆ finsups X` and `X ⊆ fininfs X`. -/
theorem th50 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    X ⊆ finsups L X ∧ X ⊆ fininfs L X := by
  constructor
  · intro x hx
    have h38 := YELLOW_0.th38 hr ha (hX x hx)
    have h39 := YELLOW_0.th39 hr ha (hX x hx)
    exact mem_finsups_iff.mpr ⟨TARSKI.singleton x, FINSET_1.singleton_isFinite x,
      fun w hw => (TARSKI.def1 x w).mp hw ▸ hx, h38.1, h39.1.symm⟩
  · intro x hx
    have h38 := YELLOW_0.th38 hr ha (hX x hx)
    have h39 := YELLOW_0.th39 hr ha (hX x hx)
    exact mem_fininfs_iff.mpr ⟨TARSKI.singleton x, FINSET_1.singleton_isFinite x,
      fun w hw => (TARSKI.def1 x w).mp hw ▸ hx, h38.2, h39.2.symm⟩

/-- Mizar `WAYBEL_0:51`: a family of finite sups of `X` is directed. -/
theorem th51 {L : RelStr.{u}} (_ht : ORDERS_2.isTransitive L) {X F : TarskiSet.{u}}
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exSupOf Y L)
    (hF1 : ∀ x, x ∈ L.carrier → x ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exSupOf Y L ∧ x = YELLOW_0.sup Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.sup Y L ∈ F) :
    isDirected L F := by
  intro x y hxL hyL hxF hyF
  obtain ⟨Y1, hY1f, hY1X, hex1, rfl⟩ := hF1 x hxL hxF
  obtain ⟨Y2, hY2f, hY2X, hex2, rfl⟩ := hF1 y hyL hyF
  by_cases hU : Y1 ∪ Y2 = (∅ : TarskiSet.{u})
  · have h1 : Y1 = (∅ : TarskiSet.{u}) :=
      TARSKI.extensionality fun w => ⟨fun hw => hU ▸ (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inl hw),
        fun hw => (not_mem_empty w hw).elim⟩
    have h2 : Y2 = (∅ : TarskiSet.{u}) :=
      TARSKI.extensionality fun w => ⟨fun hw => hU ▸ (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inr hw),
        fun hw => (not_mem_empty w hw).elim⟩
    subst h1; subst h2
    have hspec := YELLOW_0.def9 hex1
    exact ⟨YELLOW_0.sup ∅ L, hspec.1, hxF,
      hspec.2.2.1 _ hspec.1 hspec.2.1, hspec.2.2.1 _ hspec.1 hspec.2.1⟩
  · have hUf : FINSET_1.isFinite (Y1 ∪ Y2) := FINSET_1.union_isFinite hY1f hY2f
    have hUX : Y1 ∪ Y2 ⊆ X := fun w hw =>
      (XBOOLE_0.def3 Y1 Y2 w).mp hw |>.elim (hY1X w) (hY2X w)
    have hexU := hex (Y1 ∪ Y2) hUf hUX hU
    have hspecU := YELLOW_0.def9 hexU
    have hle1 : ORDERS_2.le L (YELLOW_0.sup Y1 L) (YELLOW_0.sup (Y1 ∪ Y2) L) :=
      YELLOW_0.th34 (fun w hw => (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inl hw)) hex1 hexU
    have hle2 : ORDERS_2.le L (YELLOW_0.sup Y2 L) (YELLOW_0.sup (Y1 ∪ Y2) L) :=
      YELLOW_0.th34 (fun w hw => (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inr hw)) hex2 hexU
    exact ⟨YELLOW_0.sup (Y1 ∪ Y2) L, hspecU.1, hF2 (Y1 ∪ Y2) hUf hUX hU, hle1, hle2⟩

/-- Cluster registration: `finsups X` is directed in a `with_suprema` Poset. -/
theorem finsups_isDirected {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) : isDirected L (finsups L X) :=
  th51 hP.2.1
    (fun Y hYf hYX hYne => (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYf hYne (fun w hw => hX w (hYX w hw)))
    (fun _ _ hz => mem_finsups_iff.mp hz)
    (fun Y hYf hYX hYne => mem_finsups_iff.mpr
      ⟨Y, hYf, hYX, (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYf hYne (fun w hw => hX w (hYX w hw)), rfl⟩)

/-- Mizar `WAYBEL_0:52`: upper bounds of `X` and `F` (finite sups of `X`) coincide. -/
theorem th52 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X F x : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hx : x ∈ L.carrier)
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exSupOf Y L)
    (hF1 : ∀ z, z ∈ L.carrier → z ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exSupOf Y L ∧ z = YELLOW_0.sup Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.sup Y L ∈ F) :
    LATTICE3.isSetLEThan L X x ↔ LATTICE3.isSetLEThan L F x := by
  constructor
  · intro hXx z hzL hzF
    obtain ⟨Y, _, hYX, hexY, rfl⟩ := hF1 z hzL hzF
    exact (YELLOW_0.def9 hexY).2.2.1 x hx fun y hyL hyY => hXx y hyL (hYX y hyY)
  · intro hFx y hyL hyX
    have hsing_ne : TARSKI.singleton y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : y ∈ TARSKI.singleton y := (TARSKI.def1 y y).mpr rfl
      rw [h] at h0; exact not_mem_empty y h0
    have hsing_sub : TARSKI.singleton y ⊆ X := fun w hw => (TARSKI.def1 y w).mp hw ▸ hyX
    have hexS := hex (TARSKI.singleton y) (FINSET_1.singleton_isFinite y) hsing_sub hsing_ne
    have hspecS := YELLOW_0.def9 hexS
    have hys : ORDERS_2.le L y (YELLOW_0.sup (TARSKI.singleton y) L) :=
      hspecS.2.1 y hyL ((TARSKI.def1 y y).mpr rfl)
    have hsx : ORDERS_2.le L (YELLOW_0.sup (TARSKI.singleton y) L) x :=
      hFx _ hspecS.1 (hF2 _ (FINSET_1.singleton_isFinite y) hsing_sub hsing_ne)
    have _ := hr; have _ := hX
    exact ht y _ x hyL hspecS.1 hx hys hsx

/-- Mizar `WAYBEL_0:53`. -/
theorem th53 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X F : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exSupOf Y L)
    (hF1 : ∀ z, z ∈ L.carrier → z ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exSupOf Y L ∧ z = YELLOW_0.sup Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.sup Y L ∈ F) :
    YELLOW_0.exSupOf X L ↔ YELLOW_0.exSupOf F L :=
  ⟨YELLOW_0.th46 (fun _ hx => th52 hr ht hX hx hex hF1 hF2),
   YELLOW_0.th46 (fun _ hx => (th52 hr ht hX hx hex hF1 hF2).symm)⟩

/-- Mizar `WAYBEL_0:54`. -/
theorem th54 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X F : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exSupOf Y L)
    (hF1 : ∀ z, z ∈ L.carrier → z ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exSupOf Y L ∧ z = YELLOW_0.sup Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.sup Y L ∈ F)
    (hexX : YELLOW_0.exSupOf X L) :
    YELLOW_0.sup F L = YELLOW_0.sup X L :=
  (YELLOW_0.th47 hexX (fun _ hx => th52 hr ht hX hx hex hF1 hF2)).symm

/-- Mizar `WAYBEL_0:55`: `sup X = sup (finsups X)`. -/
theorem th55 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (h : YELLOW_0.exSupOf X L ∨ LATTICE3.isCompletePoset L) :
    YELLOW_0.sup X L = YELLOW_0.sup (finsups L X) L := by
  have hexX : YELLOW_0.exSupOf X L := h.elim id (fun hc => (YELLOW_0.th17 hc hP.2.2 X).1)
  exact (th54 hP.1 hP.2.1 hX
    (fun Y hYf hYX hYne => (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYf hYne (fun w hw => hX w (hYX w hw)))
    (fun _ _ hz => mem_finsups_iff.mp hz)
    (fun Y hYf hYX hYne => mem_finsups_iff.mpr
      ⟨Y, hYf, hYX, (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYf hYne (fun w hw => hX w (hYX w hw)), rfl⟩)
    hexX).symm

/-- Mizar `WAYBEL_0:56`: a family of finite infs of `X` is filtered. -/
theorem th56 {L : RelStr.{u}} (_ht : ORDERS_2.isTransitive L) {X F : TarskiSet.{u}}
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exInfOf Y L)
    (hF1 : ∀ x, x ∈ L.carrier → x ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exInfOf Y L ∧ x = YELLOW_0.inf Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.inf Y L ∈ F) :
    isFiltered L F := by
  intro x y hxL hyL hxF hyF
  obtain ⟨Y1, hY1f, hY1X, hex1, rfl⟩ := hF1 x hxL hxF
  obtain ⟨Y2, hY2f, hY2X, hex2, rfl⟩ := hF1 y hyL hyF
  by_cases hU : Y1 ∪ Y2 = (∅ : TarskiSet.{u})
  · have h1 : Y1 = (∅ : TarskiSet.{u}) :=
      TARSKI.extensionality fun w => ⟨fun hw => hU ▸ (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inl hw),
        fun hw => (not_mem_empty w hw).elim⟩
    have h2 : Y2 = (∅ : TarskiSet.{u}) :=
      TARSKI.extensionality fun w => ⟨fun hw => hU ▸ (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inr hw),
        fun hw => (not_mem_empty w hw).elim⟩
    subst h1; subst h2
    have hspec := YELLOW_0.def10 hex1
    exact ⟨YELLOW_0.inf ∅ L, hspec.1, hxF,
      hspec.2.2.1 _ hspec.1 hspec.2.1, hspec.2.2.1 _ hspec.1 hspec.2.1⟩
  · have hUf : FINSET_1.isFinite (Y1 ∪ Y2) := FINSET_1.union_isFinite hY1f hY2f
    have hUX : Y1 ∪ Y2 ⊆ X := fun w hw =>
      (XBOOLE_0.def3 Y1 Y2 w).mp hw |>.elim (hY1X w) (hY2X w)
    have hexU := hex (Y1 ∪ Y2) hUf hUX hU
    have hspecU := YELLOW_0.def10 hexU
    have hle1 : ORDERS_2.le L (YELLOW_0.inf (Y1 ∪ Y2) L) (YELLOW_0.inf Y1 L) :=
      YELLOW_0.th35 (fun w hw => (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inl hw)) hex1 hexU
    have hle2 : ORDERS_2.le L (YELLOW_0.inf (Y1 ∪ Y2) L) (YELLOW_0.inf Y2 L) :=
      YELLOW_0.th35 (fun w hw => (XBOOLE_0.def3 Y1 Y2 w).mpr (Or.inr hw)) hex2 hexU
    exact ⟨YELLOW_0.inf (Y1 ∪ Y2) L, hspecU.1, hF2 (Y1 ∪ Y2) hUf hUX hU, hle1, hle2⟩

/-- Cluster registration: `fininfs X` is filtered in a `with_infima` Poset. -/
theorem fininfs_isFiltered {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) : isFiltered L (fininfs L X) :=
  th56 hP.2.1
    (fun Y hYf hYX hYne => (YELLOW_0.th55 hI.1 hP.1 hP.2.1 hP.2.2).mp hI Y hYf hYne (fun w hw => hX w (hYX w hw)))
    (fun _ _ hz => mem_fininfs_iff.mp hz)
    (fun Y hYf hYX hYne => mem_fininfs_iff.mpr
      ⟨Y, hYf, hYX, (YELLOW_0.th55 hI.1 hP.1 hP.2.1 hP.2.2).mp hI Y hYf hYne (fun w hw => hX w (hYX w hw)), rfl⟩)

/-- Mizar `WAYBEL_0:57`: lower bounds of `X` and `F` (finite infs of `X`) coincide. -/
theorem th57 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X F x : TarskiSet.{u}} (hX : X ⊆ L.carrier) (hx : x ∈ L.carrier)
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exInfOf Y L)
    (hF1 : ∀ z, z ∈ L.carrier → z ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exInfOf Y L ∧ z = YELLOW_0.inf Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.inf Y L ∈ F) :
    LATTICE3.isLEThan L x X ↔ LATTICE3.isLEThan L x F := by
  constructor
  · intro hxX z hzL hzF
    obtain ⟨Y, _, hYX, hexY, rfl⟩ := hF1 z hzL hzF
    exact (YELLOW_0.def10 hexY).2.2.1 x hx fun y hyL hyY => hxX y hyL (hYX y hyY)
  · intro hxF y hyL hyX
    have hsing_ne : TARSKI.singleton y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : y ∈ TARSKI.singleton y := (TARSKI.def1 y y).mpr rfl
      rw [h] at h0; exact not_mem_empty y h0
    have hsing_sub : TARSKI.singleton y ⊆ X := fun w hw => (TARSKI.def1 y w).mp hw ▸ hyX
    have hexS := hex (TARSKI.singleton y) (FINSET_1.singleton_isFinite y) hsing_sub hsing_ne
    have hspecS := YELLOW_0.def10 hexS
    have hsy : ORDERS_2.le L (YELLOW_0.inf (TARSKI.singleton y) L) y :=
      hspecS.2.1 y hyL ((TARSKI.def1 y y).mpr rfl)
    have hxs : ORDERS_2.le L x (YELLOW_0.inf (TARSKI.singleton y) L) :=
      hxF _ hspecS.1 (hF2 _ (FINSET_1.singleton_isFinite y) hsing_sub hsing_ne)
    have _ := hr; have _ := hX
    exact ht x _ y hx hspecS.1 hyL hxs hsy

/-- Mizar `WAYBEL_0:58`. -/
theorem th58 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X F : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exInfOf Y L)
    (hF1 : ∀ z, z ∈ L.carrier → z ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exInfOf Y L ∧ z = YELLOW_0.inf Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.inf Y L ∈ F) :
    YELLOW_0.exInfOf X L ↔ YELLOW_0.exInfOf F L :=
  ⟨YELLOW_0.th48 (fun _ hx => th57 hr ht hX hx hex hF1 hF2),
   YELLOW_0.th48 (fun _ hx => (th57 hr ht hX hx hex hF1 hF2).symm)⟩

/-- Mizar `WAYBEL_0:59`. -/
theorem th59 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {X F : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (hex : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exInfOf Y L)
    (hF1 : ∀ z, z ∈ L.carrier → z ∈ F →
      ∃ Y, FINSET_1.isFinite Y ∧ Y ⊆ X ∧ YELLOW_0.exInfOf Y L ∧ z = YELLOW_0.inf Y L)
    (hF2 : ∀ Y, FINSET_1.isFinite Y → Y ⊆ X → Y ≠ (∅ : TarskiSet.{u}) → YELLOW_0.inf Y L ∈ F)
    (hexX : YELLOW_0.exInfOf X L) :
    YELLOW_0.inf F L = YELLOW_0.inf X L :=
  (YELLOW_0.th49 hexX (fun _ hx => th57 hr ht hX hx hex hF1 hF2)).symm

/-- Mizar `WAYBEL_0:60`: `inf X = inf (fininfs X)`. -/
theorem th60 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (h : YELLOW_0.exInfOf X L ∨ LATTICE3.isCompletePoset L) :
    YELLOW_0.inf X L = YELLOW_0.inf (fininfs L X) L := by
  have hexX : YELLOW_0.exInfOf X L := h.elim id (fun hc => (YELLOW_0.th17 hc hP.2.2 X).2)
  exact (th59 hP.1 hP.2.1 hX
    (fun Y hYf hYX hYne => (YELLOW_0.th55 hI.1 hP.1 hP.2.1 hP.2.2).mp hI Y hYf hYne (fun w hw => hX w (hYX w hw)))
    (fun _ _ hz => mem_fininfs_iff.mp hz)
    (fun Y hYf hYX hYne => mem_fininfs_iff.mpr
      ⟨Y, hYf, hYX, (YELLOW_0.th55 hI.1 hP.1 hP.2.1 hP.2.2).mp hI Y hYf hYne (fun w hw => hX w (hYX w hw)), rfl⟩)
    hexX).symm

/-- Mizar `WAYBEL_0:61`: `downarrow (finsups X)` is the smallest ideal containing `X`. -/
theorem th61 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    X ⊆ downarrow L (finsups L X) ∧
      ∀ I, isIdeal L I → X ⊆ I → downarrow L (finsups L X) ⊆ I := by
  constructor
  · intro x hx
    exact (th16 hP.1 (finsups_sub L X)).1 x ((th50 hP.1 hP.2.2 hX).1 x hx)
  · intro I hI hXI y hy
    have hyL := downarrow_sub L _ y hy
    obtain ⟨z, hzL, hyz, hzF⟩ := (def15 hyL).mp hy
    obtain ⟨Y, hYf, hYX, hexY, rfl⟩ := mem_finsups_iff.mp hzF
    have hYI : Y ⊆ I := fun w hw => hXI w (hYX w hw)
    by_cases hYne : Y = (∅ : TarskiSet.{u})
    · obtain ⟨i0, hi0⟩ := XBOOLE_0.th7 hI.2.1
      have hspec := YELLOW_0.def9 hexY
      have hle : ORDERS_2.le L (YELLOW_0.sup Y L) i0 :=
        hspec.2.2.1 i0 (hI.1 i0 hi0) (fun b _ hb => (not_mem_empty b (hYne ▸ hb)).elim)
      exact hI.2.2.1 i0 y (hI.1 i0 hi0) hyL hi0 (hP.2.1 y _ i0 hyL hzL (hI.1 i0 hi0) hyz hle)
    · have hsupI : YELLOW_0.sup Y L ∈ I :=
        (th42 hP hS hI.1 hI.2.1 hI.2.2.1).mp hI.2.2.2 Y hYf hYI hYne
      exact hI.2.2.1 _ y hzL hyL hsupI hyz

/-- Mizar `WAYBEL_0:62`: `uparrow (fininfs X)` is the smallest filter containing `X`. -/
theorem th62 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    X ⊆ uparrow L (fininfs L X) ∧
      ∀ F, isFilter L F → X ⊆ F → uparrow L (fininfs L X) ⊆ F := by
  constructor
  · intro x hx
    exact (th16 hP.1 (fininfs_sub L X)).2 x ((th50 hP.1 hP.2.2 hX).2 x hx)
  · intro F hF hXF y hy
    have hyL := uparrow_sub L _ y hy
    obtain ⟨z, hzL, hzy, hzF⟩ := (def16 hyL).mp hy
    obtain ⟨Y, hYf, hYX, hexY, rfl⟩ := mem_fininfs_iff.mp hzF
    have hYF : Y ⊆ F := fun w hw => hXF w (hYX w hw)
    by_cases hYne : Y = (∅ : TarskiSet.{u})
    · obtain ⟨f0, hf0⟩ := XBOOLE_0.th7 hF.2.1
      have hspec := YELLOW_0.def10 hexY
      have hle : ORDERS_2.le L f0 (YELLOW_0.inf Y L) :=
        hspec.2.2.1 f0 (hF.1 f0 hf0) (fun b _ hb => (not_mem_empty b (hYne ▸ hb)).elim)
      exact hF.2.2.1 f0 y (hF.1 f0 hf0) hyL hf0 (hP.2.1 f0 _ y (hF.1 f0 hf0) hzL hyL hle hzy)
    · have hinfF : YELLOW_0.inf Y L ∈ F :=
        (th43 hP hI hF.1 hF.2.1 hF.2.2.1).mp hF.2.2.2 Y hYf hYF hYne
      exact hF.2.2.1 _ y hzL hyL hinfF hzy

/-! ## Chains and Semilattices -/

/-- Mizar `WAYBEL_0:def 29`: `L is connected`. -/
def isConnected (L : RelStr.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → ORDERS_2.le L x y ∨ ORDERS_2.le L y x

/-- Cluster registration: trivial reflexive `RelStr` is connected. -/
theorem trivial_isConnected {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (htriv : STRUCT_0.isTrivial L.toOneSorted) : isConnected L := fun x y hx hy =>
  Or.inl ((htriv x y hx hy) ▸ hr x hx)

/-- Mizar `WAYBEL_0:mode Chain`. -/
def isChain (L : RelStr.{u}) : Prop :=
  isConnected L ∧ ¬ STRUCT_0.isEmpty L.toOneSorted ∧ ORDERS_2.isPoset L

/-- Cluster registration: dual of a connected `RelStr` is connected. -/
theorem dual_isConnected {L : RelStr.{u}} (hc : isConnected L) :
    isConnected (LATTICE3.dualRelStr L) := fun x y hx hy =>
  (hc x y hx hy).elim (fun h => Or.inr (LATTICE3.th9.mp h)) (fun h => Or.inl (LATTICE3.th9.mp h))

/-- Mizar `WAYBEL_0:mode Semilattice`. -/
def isSemilattice (L : RelStr.{u}) : Prop :=
  LATTICE3.withInfima L ∧ ORDERS_2.isPoset L

/-- Mizar `WAYBEL_0:mode sup-Semilattice`. -/
def isSupSemilattice (L : RelStr.{u}) : Prop :=
  LATTICE3.withSuprema L ∧ ORDERS_2.isPoset L

/-- Mizar `WAYBEL_0:mode LATTICE`. -/
def isLATTICE (L : RelStr.{u}) : Prop :=
  LATTICE3.withInfima L ∧ LATTICE3.withSuprema L ∧ ORDERS_2.isPoset L

/-- Mizar `WAYBEL_0:63`: an upper non-empty subset of a semilattice is a filter iff `subrelstr X` is meet-inheriting. -/
theorem th63 {L : RelStr.{u}} (hSL : isSemilattice L) {X : TarskiSet.{u}}
    (hX : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) (hup : isUpper L X) :
    isFilter L X ↔ YELLOW_0.isMeetInheriting L (YELLOW_0.subrelstr L X) := by
  constructor
  · intro hF x y hx hy hex
    have h40 := YELLOW_0.th40 hSL.2.2.2 hSL.1 (hX x hx) (hX y hy)
    have hmem : LATTICE3.posetMeet L x y ∈ X :=
      (th41 hSL.2.2.2 hSL.1 hup).mp hF.2.2.2 x y (hX x hx) (hX y hy) hx hy
    have _ := hex
    exact h40.symm ▸ hmem
  · intro hmi
    refine ⟨hX, hXne, hup, (th41 hSL.2.2.2 hSL.1 hup).mpr fun x y hxL hyL hxX hyX => ?_⟩
    have h40 := YELLOW_0.th40 hSL.2.2.2 hSL.1 hxL hyL
    have hfin : FINSET_1.isFinite (TARSKI.upair x y) := by
      have heq : TARSKI.upair x y = TARSKI.singleton x ∪ TARSKI.singleton y := by
        apply TARSKI.extensionality; intro w; rw [TARSKI.def2, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1]
      rw [heq]; exact FINSET_1.union_isFinite (FINSET_1.singleton_isFinite x) (FINSET_1.singleton_isFinite y)
    have hneU : TARSKI.upair x y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have hm : x ∈ TARSKI.upair x y := (TARSKI.def2 x y x).mpr (Or.inl rfl)
      rw [h] at hm; exact not_mem_empty x hm
    have hexU : YELLOW_0.exInfOf (TARSKI.upair x y) L :=
      (YELLOW_0.th55 hSL.1.1 hSL.2.1 hSL.2.2.1 hSL.2.2.2).mp hSL.1 _ hfin hneU
        (fun w hw => (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hxL) (· ▸ hyL))
    have hmem := hmi x y hxX hyX hexU
    exact h40 ▸ hmem

/-- Mizar `WAYBEL_0:64`: a lower non-empty subset of a sup-semilattice is an ideal iff `subrelstr X` is join-inheriting. -/
theorem th64 {L : RelStr.{u}} (hSL : isSupSemilattice L) {X : TarskiSet.{u}}
    (hX : X ⊆ L.carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) (hlow : isLower L X) :
    isIdeal L X ↔ YELLOW_0.isJoinInheriting L (YELLOW_0.subrelstr L X) := by
  constructor
  · intro hI x y hx hy hex
    have h41 := YELLOW_0.th41 hSL.2.2.2 hSL.1 (hX x hx) (hX y hy)
    have hmem : LATTICE3.posetJoin L x y ∈ X :=
      (th40 hSL.2.2.2 hSL.1 hlow).mp hI.2.2.2 x y (hX x hx) (hX y hy) hx hy
    have _ := hex
    exact h41.symm ▸ hmem
  · intro hji
    refine ⟨hX, hXne, hlow, (th40 hSL.2.2.2 hSL.1 hlow).mpr fun x y hxL hyL hxX hyX => ?_⟩
    have h41 := YELLOW_0.th41 hSL.2.2.2 hSL.1 hxL hyL
    have hfin : FINSET_1.isFinite (TARSKI.upair x y) := by
      have heq : TARSKI.upair x y = TARSKI.singleton x ∪ TARSKI.singleton y := by
        apply TARSKI.extensionality; intro w; rw [TARSKI.def2, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1]
      rw [heq]; exact FINSET_1.union_isFinite (FINSET_1.singleton_isFinite x) (FINSET_1.singleton_isFinite y)
    have hneU : TARSKI.upair x y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have hm : x ∈ TARSKI.upair x y := (TARSKI.def2 x y x).mpr (Or.inl rfl)
      rw [h] at hm; exact not_mem_empty x hm
    have hexU : YELLOW_0.exSupOf (TARSKI.upair x y) L :=
      (YELLOW_0.th54 hSL.1.1 hSL.2.1 hSL.2.2.1 hSL.2.2.2).mp hSL.1 _ hfin hneU
        (fun w hw => (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hxL) (· ▸ hyL))
    have hmem := hji x y hxX hyX hexU
    exact h41 ▸ hmem

/-! ## Maps Preserving Bounds and Isomorphisms -/

/-- Mizar `WAYBEL_0:def 30`: `f preserves_inf_of X`. -/
def preservesInfOf (S T : RelStr.{u}) (f X : TarskiSet.{u}) : Prop :=
  YELLOW_0.exInfOf X S →
    YELLOW_0.exInfOf (RELAT_1.image f X) T ∧
      YELLOW_0.inf (RELAT_1.image f X) T = FUNCT_1.apply f (YELLOW_0.inf X S)

/-- Mizar `WAYBEL_0:def 31`: `f preserves_sup_of X`. -/
def preservesSupOf (S T : RelStr.{u}) (f X : TarskiSet.{u}) : Prop :=
  YELLOW_0.exSupOf X S →
    YELLOW_0.exSupOf (RELAT_1.image f X) T ∧
      YELLOW_0.sup (RELAT_1.image f X) T = FUNCT_1.apply f (YELLOW_0.sup X S)

/-- Mizar `WAYBEL_0:65`. -/
theorem th65 {S1 S2 T1 T2 : RelStr.{u}} (h1 : S1 = T1) (h2 : S2 = T2)
    {f g X Y : TarskiSet.{u}} (hfg : f = g) (hXY : X = Y) :
    (preservesSupOf S1 S2 f X → preservesSupOf T1 T2 g Y) ∧
      (preservesInfOf S1 S2 f X → preservesInfOf T1 T2 g Y) :=
  ⟨fun h => h1 ▸ h2 ▸ hfg ▸ hXY ▸ h, fun h => h1 ▸ h2 ▸ hfg ▸ hXY ▸ h⟩

/-- Mizar `WAYBEL_0:def 32`–`def 37`. -/
def isInfsPreserving (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ L1.carrier → preservesInfOf L1 L2 f X

def isSupsPreserving (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ L1.carrier → preservesSupOf L1 L2 f X

def isMeetPreserving (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L1.carrier → y ∈ L1.carrier → preservesInfOf L1 L2 f (TARSKI.upair x y)

def isJoinPreserving (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L1.carrier → y ∈ L1.carrier → preservesSupOf L1 L2 f (TARSKI.upair x y)

def isFilteredInfsPreserving (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ L1.carrier → X ≠ (∅ : TarskiSet.{u}) → isFiltered L1 X → preservesInfOf L1 L2 f X

def isDirectedSupsPreserving (L1 L2 : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ L1.carrier → X ≠ (∅ : TarskiSet.{u}) → isDirected L1 X → preservesSupOf L1 L2 f X

/-- Cluster registrations: `infs-preserving → filtered-infs-preserving ∧ meet-preserving`, and dual. -/
theorem infsPreserving_implies {L1 L2 : RelStr.{u}} {f : TarskiSet.{u}}
    (h : isInfsPreserving L1 L2 f) :
    isFilteredInfsPreserving L1 L2 f ∧ isMeetPreserving L1 L2 f :=
  ⟨fun X hX _ _ => h X hX,
   fun x y hx hy => h (TARSKI.upair x y) (fun w hw => (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hx) (· ▸ hy))⟩

theorem supsPreserving_implies {L1 L2 : RelStr.{u}} {f : TarskiSet.{u}}
    (h : isSupsPreserving L1 L2 f) :
    isDirectedSupsPreserving L1 L2 f ∧ isJoinPreserving L1 L2 f :=
  ⟨fun X hX _ _ => h X hX,
   fun x y hx hy => h (TARSKI.upair x y) (fun w hw => (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hx) (· ▸ hy))⟩

/-- Mizar `WAYBEL_0:def 38`: `f is isomorphic`. -/
def isIsomorphic (S T : RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  (¬ STRUCT_0.isEmpty S.toOneSorted ∧ ¬ STRUCT_0.isEmpty T.toOneSorted ∧
    FUNCT_1.isOneToOne f ∧ ORDERS_3.isMonotone S T f ∧
    FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier ∧
    ORDERS_3.isMonotone T S (FUNCT_1.inv f)) ∨
  (STRUCT_0.isEmpty S.toOneSorted ∧ STRUCT_0.isEmpty T.toOneSorted)

/-- Mizar `WAYBEL_0:66`: characterization of order isomorphisms between non-empty `RelStr`s. -/
theorem th66 {S T : RelStr.{u}}
    (hS : ¬ STRUCT_0.isEmpty S.toOneSorted) (hT : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier) :
    isIsomorphic S T f ↔
      FUNCT_1.isOneToOne f ∧ RELAT_1.rng f = T.carrier ∧
        ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
          (ORDERS_2.le S x y ↔ ORDERS_2.le T (FUNCT_1.apply f x) (FUNCT_1.apply f y)) := by
  have hf_dom : RELAT_1.dom f = S.carrier := hf.2.1 hT
  constructor
  · intro hiso
    obtain ⟨_, _, h11, hmon, hinv_fn, hinv_mon⟩ := hiso.resolve_right fun ⟨heS, _⟩ => hS heS
    have h33 := FUNCT_1.th33 h11
    have h32 := (FUNCT_1.th32 hf.1.1 (FUNCT_1.inv_isFunction hf.1.1 h11) h11).mp rfl
    have hrng : RELAT_1.rng f = T.carrier := h33.1.trans (hinv_fn.2.1 hS)
    refine ⟨h11, hrng, fun x y hx hy => ⟨hmon x y hx hy, fun hle => ?_⟩⟩
    have hfx : FUNCT_1.apply f x ∈ T.carrier := FUNCT_2.th5 hf hT hx
    have hfy : FUNCT_1.apply f y ∈ T.carrier := FUNCT_2.th5 hf hT hy
    have hle' := hinv_mon _ _ hfx hfy hle
    have hxinv : FUNCT_1.apply (FUNCT_1.inv f) (FUNCT_1.apply f x) = x :=
      ((h32.2 (FUNCT_1.apply f x) x).mpr ⟨hf_dom.symm ▸ hx, rfl⟩).2.symm
    have hyinv : FUNCT_1.apply (FUNCT_1.inv f) (FUNCT_1.apply f y) = y :=
      ((h32.2 (FUNCT_1.apply f y) y).mpr ⟨hf_dom.symm ▸ hy, rfl⟩).2.symm
    rw [hxinv, hyinv] at hle'
    exact hle'
  · rintro ⟨h11, hrng, hiff⟩
    have hinv_f : FUNCT_1.isFunction (FUNCT_1.inv f) := FUNCT_1.inv_isFunction hf.1.1 h11
    have h33 := FUNCT_1.th33 h11
    have h32 := (FUNCT_1.th32 hf.1.1 hinv_f h11).mp rfl
    have hinv_dom : RELAT_1.dom (FUNCT_1.inv f) = T.carrier := h33.1.symm.trans hrng
    have hinv_rng : RELAT_1.rng (FUNCT_1.inv f) = S.carrier := h33.2.symm.trans hf_dom
    have hinv_fn : FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier := by
      refine ⟨⟨hinv_f, ?_⟩, fun _ => hinv_dom, fun h => (hS h).elim⟩
      intro p hp
      obtain ⟨a, b, rfl⟩ := hinv_f.1 p hp
      exact ZFMISC_1.th87.mpr
        ⟨hinv_dom ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hp⟩,
         hinv_rng ▸ (RELAT_1.rng_iff _ b).mpr ⟨a, hp⟩⟩
    refine Or.inl ⟨hS, hT, h11, fun x y hx hy hle => (hiff x y hx hy).mp hle, hinv_fn, fun u v hu hv huv => ?_⟩
    have hu_rng : u ∈ RELAT_1.rng f := hrng.symm ▸ hu
    have hv_rng : v ∈ RELAT_1.rng f := hrng.symm ▸ hv
    have hiu : FUNCT_1.apply (FUNCT_1.inv f) u ∈ S.carrier := FUNCT_2.th5 hinv_fn hS hu
    have hiv : FUNCT_1.apply (FUNCT_1.inv f) v ∈ S.carrier := FUNCT_2.th5 hinv_fn hS hv
    refine (hiff _ _ hiu hiv).mpr ?_
    have hfu : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) u) = u :=
      ((h32.2 u (FUNCT_1.apply (FUNCT_1.inv f) u)).mp ⟨hu_rng, rfl⟩).2.symm
    have hfv : FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) v) = v :=
      ((h32.2 v (FUNCT_1.apply (FUNCT_1.inv f) v)).mp ⟨hv_rng, rfl⟩).2.symm
    rw [hfu, hfv]
    exact huv

/-- Mizar `WAYBEL_0:67`: for isomorphic `f`, `f"` is a surjection `T → S`. -/
theorem th67 {S T : RelStr.{u}}
    (hS : ¬ STRUCT_0.isEmpty S.toOneSorted) (hT : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : isIsomorphic S T f) :
    FUNCT_2.isFunctionOf (FUNCT_1.inv f) T.carrier S.carrier ∧
      RELAT_1.rng (FUNCT_1.inv f) = S.carrier := by
  rcases hiso with ⟨_, _, h11, _, hinv_fn, _⟩ | ⟨heS, _⟩
  · exact ⟨hinv_fn, (FUNCT_1.th33 h11).2.symm.trans (hf.2.1 hT)⟩
  · exact (hS heS).elim

/-- Mizar `WAYBEL_0:68`: the inverse of an isomorphism is an isomorphism. -/
theorem th68 {S T : RelStr.{u}}
    (hS : ¬ STRUCT_0.isEmpty S.toOneSorted) (hT : ¬ STRUCT_0.isEmpty T.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hiso : isIsomorphic S T f) :
    isIsomorphic T S (FUNCT_1.inv f) := by
  have h66 := (th66 hS hT hf).mp hiso
  have hinv_inv : FUNCT_1.inv (FUNCT_1.inv f) = f := by
    apply TARSKI.extensionality; intro p
    constructor
    · intro hp
      obtain ⟨a, b, rfl⟩ := (RELAT_1.converse_isRelation _) p hp
      exact (RELAT_1.def7 f b a).mp ((RELAT_1.def7 (RELAT_1.converse f) a b).mp hp)
    · intro hp
      obtain ⟨a, b, rfl⟩ := hf.1.1.1 p hp
      exact (RELAT_1.def7 (RELAT_1.converse f) a b).mpr ((RELAT_1.def7 f b a).mpr hp)
  have hinv_11 : FUNCT_1.isOneToOne (FUNCT_1.inv f) := by
    have h32 := (FUNCT_1.th32 hf.1.1 (FUNCT_1.inv_isFunction hf.1.1 h66.1) h66.1).mp rfl
    intro u v hu hv heq
    have huR : u ∈ RELAT_1.rng f := (FUNCT_1.th33 h66.1).1 ▸ hu
    have hvR : v ∈ RELAT_1.rng f := (FUNCT_1.th33 h66.1).1 ▸ hv
    have hfu : u = FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) u) := ((h32.2 u _).mp ⟨huR, rfl⟩).2
    have hfv : v = FUNCT_1.apply f (FUNCT_1.apply (FUNCT_1.inv f) v) := ((h32.2 v _).mp ⟨hvR, rfl⟩).2
    rw [hfu, hfv, heq]
  rcases hiso with ⟨_, _, _, _, _, hinv_mon⟩ | ⟨heS, _⟩
  · refine Or.inl ⟨hT, hS, hinv_11, hinv_mon, ?_, ?_⟩
    · rw [hinv_inv]; exact hf
    · rw [hinv_inv]; exact fun x y hx hy hle => (h66.2.2 x y hx hy).mp hle
  · exact (hS heS).elim

/-- Mizar `WAYBEL_0:69`: if `f` preserves infs of all filters, then `f` is monotone. -/
theorem th69 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hpres : ∀ F, isFilter S F → preservesInfOf S T f F) :
    ORDERS_3.isMonotone S T f := by
  have _ := hSne; have _ := hPT
  intro x y hx hy hxy
  have hF : isFilter S (uparrowPt S x) :=
    ⟨uparrow_sub S _, (uparrowPt_nonempty_filtered hPS.1 hx).1,
     uparrow_isUpper hPS.2.1 _, (uparrowPt_nonempty_filtered hPS.1 hx).2⟩
  have h39 := th39 hPS hx
  have ⟨hexI, hinfI⟩ := hpres (uparrowPt S x) hF h39.1
  rw [h39.2] at hinfI
  have hyU : y ∈ uparrowPt S x := (th18 hx hy).mpr hxy
  have hfy_im : FUNCT_1.apply f y ∈ RELAT_1.image f (uparrowPt S x) :=
    (RELAT_1.def13 _ _ _).mpr ⟨y, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hf.2.1 hTne ▸ hy, rfl⟩, hyU⟩
  have hle := (YELLOW_0.def10 hexI).2.1 _ (FUNCT_2.th5 hf hTne hy) hfy_im
  exact hinfI ▸ hle

/-- Helper: image of `uparrow X` under a monotone function has the same lower bounds as image of `X`. -/
theorem image_uparrow_lb {S T : RelStr.{u}}
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hrS : ORDERS_2.isReflexive S) (htT : ORDERS_2.isTransitive T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f)
    {X t : TarskiSet.{u}} (hX : X ⊆ S.carrier) (ht : t ∈ T.carrier) :
    LATTICE3.isLEThan T t (RELAT_1.image f X) ↔
      LATTICE3.isLEThan T t (RELAT_1.image f (uparrow S X)) := by
  constructor
  · intro h b hb hbU
    obtain ⟨a, hap, haU⟩ := (RELAT_1.def13 _ _ _).mp hbU
    have haS : a ∈ S.carrier := uparrow_sub S X a haU
    have hba : b = FUNCT_1.apply f a :=
      ((FUNCT_1.th1 hf.1.1.2).mp hap).2
    obtain ⟨x, hxS, hxa, hxX⟩ := (def16 haS).mp haU
    have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f X :=
      (RELAT_1.def13 _ _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hf.2.1 hTne ▸ hxS, rfl⟩, hxX⟩
    have hfxT : FUNCT_1.apply f x ∈ T.carrier := FUNCT_2.th5 hf hTne hxS
    rw [hba]
    exact htT t (FUNCT_1.apply f x) (FUNCT_1.apply f a) ht hfxT (FUNCT_2.th5 hf hTne haS)
      (h _ hfxT hfx_im) (hmon x a hxS haS hxa)
  · intro h b hb hbX
    obtain ⟨a, hap, haX⟩ := (RELAT_1.def13 _ _ _).mp hbX
    exact h b hb ((RELAT_1.def13 _ _ _).mpr ⟨a, hap, (th16 hrS hX).2 a haX⟩)

/-- Mizar `WAYBEL_0:70`: preserving infs of filters implies `filtered-infs-preserving`. -/
theorem th70 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hpres : ∀ F, isFilter S F → preservesInfOf S T f F) :
    isFilteredInfsPreserving S T f := by
  have hmon := th69 hSne hTne hPS hPT hf hpres
  intro X hX hXne hfil hexX
  have hF : isFilter S (uparrow S X) :=
    ⟨uparrow_sub S X, uparrow_nonempty hPS.1 hX hXne, uparrow_isUpper hPS.2.1 X,
     (th35 hPS.1 hPS.2.1 hX).mp hfil⟩
  have hexU : YELLOW_0.exInfOf (uparrow S X) S := (th37 hPS.1 hPS.2.1 hX).mp hexX
  have ⟨hexImU, hinfImU⟩ := hpres (uparrow S X) hF hexU
  have hiff : ∀ t, t ∈ T.carrier → (LATTICE3.isLEThan T t (RELAT_1.image f (uparrow S X)) ↔ LATTICE3.isLEThan T t (RELAT_1.image f X)) := fun _ ht => (image_uparrow_lb hTne hPS.1 hPT.2.1 hf hmon hX ht).symm
  have hexImX : YELLOW_0.exInfOf (RELAT_1.image f X) T := YELLOW_0.th48 hiff hexImU
  have hinfEq : YELLOW_0.inf (RELAT_1.image f (uparrow S X)) T = YELLOW_0.inf (RELAT_1.image f X) T :=
    YELLOW_0.th49 hexImU hiff
  refine ⟨hexImX, ?_⟩
  rw [← hinfEq, hinfImU, ← th38 hPS.1 hPS.2.1 hX hexX]

/-- Mizar `WAYBEL_0:71`: preserving finite infs and filtered infs implies `infs-preserving`. -/
theorem th71 {S T : RelStr.{u}}
    (_hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hSL : isSemilattice S) (hPT : ORDERS_2.isPoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hfin : ∀ Y, FINSET_1.isFinite Y → Y ⊆ S.carrier → preservesInfOf S T f Y)
    (hfil : isFilteredInfsPreserving S T f) :
    isInfsPreserving S T f := by
  intro X hX hexX
  by_cases hXne : X = (∅ : TarskiSet.{u})
  · exact hfin X (hXne ▸ FINSET_1.empty_isFinite) hX hexX
  · have hFX_sub : fininfs S X ⊆ S.carrier := fininfs_sub S X
    have hFX_ne : fininfs S X ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
      have hm := (th50 hSL.2.1 hSL.2.2.2 hX).2 x0 hx0
      intro h; rw [h] at hm; exact not_mem_empty _ hm
    have hFX_fil : isFiltered S (fininfs S X) := fininfs_isFiltered hSL.2 hSL.1 hX
    have hexF : YELLOW_0.exInfOf (fininfs S X) S :=
      (th58 hSL.2.1 hSL.2.2.1 hX
        (fun Y hYf hYX hYne => (YELLOW_0.th55 hSL.1.1 hSL.2.1 hSL.2.2.1 hSL.2.2.2).mp hSL.1 Y hYf hYne (fun w hw => hX w (hYX w hw)))
        (fun _ _ hz => mem_fininfs_iff.mp hz)
        (fun Y hYf hYX hYne => mem_fininfs_iff.mpr
          ⟨Y, hYf, hYX, (YELLOW_0.th55 hSL.1.1 hSL.2.1 hSL.2.2.1 hSL.2.2.2).mp hSL.1 Y hYf hYne (fun w hw => hX w (hYX w hw)), rfl⟩)).mp hexX
    have ⟨hexImF, hinfImF⟩ := hfil (fininfs S X) hFX_sub hFX_ne hFX_fil hexF
    have hlb_eq : ∀ t, t ∈ T.carrier →
        (LATTICE3.isLEThan T t (RELAT_1.image f (fininfs S X)) ↔
         LATTICE3.isLEThan T t (RELAT_1.image f X)) := by
      intro t ht
      constructor
      · intro h b hb hbX
        obtain ⟨a, hap, haX⟩ := (RELAT_1.def13 _ _ _).mp hbX
        exact h b hb ((RELAT_1.def13 _ _ _).mpr ⟨a, hap, (th50 hSL.2.1 hSL.2.2.2 hX).2 a haX⟩)
      · intro h b hb hbF
        obtain ⟨a, hap, haF⟩ := (RELAT_1.def13 _ _ _).mp hbF
        have haS := hFX_sub a haF
        have hba : b = FUNCT_1.apply f a :=
          ((FUNCT_1.th1 hf.1.1.2).mp hap).2
        obtain ⟨Y, hYf, hYX, hexY, rfl⟩ := mem_fininfs_iff.mp haF
        have ⟨hexImY, hinfImY⟩ := hfin Y hYf (fun w hw => hX w (hYX w hw)) hexY
        rw [hba, ← hinfImY]
        refine (YELLOW_0.def10 hexImY).2.2.1 t ht fun c hc hcY => ?_
        obtain ⟨y, hyp, hyY⟩ := (RELAT_1.def13 _ _ _).mp hcY
        exact h c hc ((RELAT_1.def13 _ _ _).mpr ⟨y, hyp, hYX y hyY⟩)
    have hexImX : YELLOW_0.exInfOf (RELAT_1.image f X) T := YELLOW_0.th48 hlb_eq hexImF
    have hinfEq : YELLOW_0.inf (RELAT_1.image f (fininfs S X)) T = YELLOW_0.inf (RELAT_1.image f X) T :=
      YELLOW_0.th49 hexImF hlb_eq
    have _ := hPT
    refine ⟨hexImX, ?_⟩
    rw [← hinfEq, hinfImF, ← th60 hSL.2 hSL.1 hX (Or.inl hexX)]

/-- Mizar `WAYBEL_0:72`: if `f` preserves sups of all ideals, then `f` is monotone. -/
theorem th72 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hpres : ∀ I, isIdeal S I → preservesSupOf S T f I) :
    ORDERS_3.isMonotone S T f := by
  have _ := hSne; have _ := hPT
  intro x y hx hy hxy
  have hI : isIdeal S (downarrowPt S y) :=
    ⟨downarrow_sub S _, (downarrowPt_nonempty_directed hPS.1 hy).1,
     downarrow_isLower hPS.2.1 _, (downarrowPt_nonempty_directed hPS.1 hy).2⟩
  have h34 := th34 hPS hy
  have ⟨hexI, hsupI⟩ := hpres (downarrowPt S y) hI h34.1
  rw [h34.2] at hsupI
  have hxD : x ∈ downarrowPt S y := (th17 hy hx).mpr hxy
  have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f (downarrowPt S y) :=
    (RELAT_1.def13 _ _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hf.2.1 hTne ▸ hx, rfl⟩, hxD⟩
  have hle := (YELLOW_0.def9 hexI).2.1 _ (FUNCT_2.th5 hf hTne hx) hfx_im
  exact hsupI ▸ hle

/-- Helper: image of `downarrow X` under a monotone function has the same upper bounds as image of `X`. -/
theorem image_downarrow_ub {S T : RelStr.{u}}
    (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hrS : ORDERS_2.isReflexive S) (htT : ORDERS_2.isTransitive T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hmon : ORDERS_3.isMonotone S T f)
    {X t : TarskiSet.{u}} (hX : X ⊆ S.carrier) (ht : t ∈ T.carrier) :
    LATTICE3.isSetLEThan T (RELAT_1.image f X) t ↔
      LATTICE3.isSetLEThan T (RELAT_1.image f (downarrow S X)) t := by
  constructor
  · intro h b hb hbD
    obtain ⟨a, hap, haD⟩ := (RELAT_1.def13 _ _ _).mp hbD
    have haS : a ∈ S.carrier := downarrow_sub S X a haD
    have hba : b = FUNCT_1.apply f a :=
      ((FUNCT_1.th1 hf.1.1.2).mp hap).2
    obtain ⟨x, hxS, hax, hxX⟩ := (def15 haS).mp haD
    have hfx_im : FUNCT_1.apply f x ∈ RELAT_1.image f X :=
      (RELAT_1.def13 _ _ _).mpr ⟨x, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hf.2.1 hTne ▸ hxS, rfl⟩, hxX⟩
    have hfxT : FUNCT_1.apply f x ∈ T.carrier := FUNCT_2.th5 hf hTne hxS
    rw [hba]
    exact htT (FUNCT_1.apply f a) (FUNCT_1.apply f x) t (FUNCT_2.th5 hf hTne haS) hfxT ht
      (hmon a x haS hxS hax) (h _ hfxT hfx_im)
  · intro h b hb hbX
    obtain ⟨a, hap, haX⟩ := (RELAT_1.def13 _ _ _).mp hbX
    exact h b hb ((RELAT_1.def13 _ _ _).mpr ⟨a, hap, (th16 hrS hX).1 a haX⟩)

/-- Mizar `WAYBEL_0:73`: preserving sups of ideals implies `directed-sups-preserving`. -/
theorem th73 {S T : RelStr.{u}}
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hPS : ORDERS_2.isPoset S) (hPT : ORDERS_2.isPoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hpres : ∀ I, isIdeal S I → preservesSupOf S T f I) :
    isDirectedSupsPreserving S T f := by
  have hmon := th72 hSne hTne hPS hPT hf hpres
  intro X hX hXne hdir hexX
  have hI : isIdeal S (downarrow S X) :=
    ⟨downarrow_sub S X, downarrow_nonempty hPS.1 hX hXne, downarrow_isLower hPS.2.1 X,
     (th30 hPS.1 hPS.2.1 hX).mp hdir⟩
  have hexD : YELLOW_0.exSupOf (downarrow S X) S := (th32 hPS.1 hPS.2.1 hX).mp hexX
  have ⟨hexImD, hsupImD⟩ := hpres (downarrow S X) hI hexD
  have hiff : ∀ t, t ∈ T.carrier → (LATTICE3.isSetLEThan T (RELAT_1.image f (downarrow S X)) t ↔ LATTICE3.isSetLEThan T (RELAT_1.image f X) t) := fun _ ht => (image_downarrow_ub hTne hPS.1 hPT.2.1 hf hmon hX ht).symm
  have hexImX : YELLOW_0.exSupOf (RELAT_1.image f X) T := YELLOW_0.th46 hiff hexImD
  have hsupEq : YELLOW_0.sup (RELAT_1.image f (downarrow S X)) T = YELLOW_0.sup (RELAT_1.image f X) T :=
    YELLOW_0.th47 hexImD hiff
  refine ⟨hexImX, ?_⟩
  rw [← hsupEq, hsupImD, ← th33 hPS.1 hPS.2.1 hX hexX]

/-- Mizar `WAYBEL_0:74`: preserving finite sups and directed sups implies `sups-preserving`. -/
theorem th74 {S T : RelStr.{u}}
    (_hTne : ¬ STRUCT_0.isEmpty T.toOneSorted)
    (hSL : isSupSemilattice S) (hPT : ORDERS_2.isPoset T)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hfin : ∀ Y, FINSET_1.isFinite Y → Y ⊆ S.carrier → preservesSupOf S T f Y)
    (hdir : isDirectedSupsPreserving S T f) :
    isSupsPreserving S T f := by
  intro X hX hexX
  by_cases hXne : X = (∅ : TarskiSet.{u})
  · exact hfin X (hXne ▸ FINSET_1.empty_isFinite) hX hexX
  · have hFX_sub : finsups S X ⊆ S.carrier := finsups_sub S X
    have hFX_ne : finsups S X ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hXne
      have hm := (th50 hSL.2.1 hSL.2.2.2 hX).1 x0 hx0
      intro h; rw [h] at hm; exact not_mem_empty _ hm
    have hFX_dir : isDirected S (finsups S X) := finsups_isDirected hSL.2 hSL.1 hX
    have hexF : YELLOW_0.exSupOf (finsups S X) S :=
      (th53 hSL.2.1 hSL.2.2.1 hX
        (fun Y hYf hYX hYne => (YELLOW_0.th54 hSL.1.1 hSL.2.1 hSL.2.2.1 hSL.2.2.2).mp hSL.1 Y hYf hYne (fun w hw => hX w (hYX w hw)))
        (fun _ _ hz => mem_finsups_iff.mp hz)
        (fun Y hYf hYX hYne => mem_finsups_iff.mpr
          ⟨Y, hYf, hYX, (YELLOW_0.th54 hSL.1.1 hSL.2.1 hSL.2.2.1 hSL.2.2.2).mp hSL.1 Y hYf hYne (fun w hw => hX w (hYX w hw)), rfl⟩)).mp hexX
    have ⟨hexImF, hsupImF⟩ := hdir (finsups S X) hFX_sub hFX_ne hFX_dir hexF
    have hub_eq : ∀ t, t ∈ T.carrier →
        (LATTICE3.isSetLEThan T (RELAT_1.image f (finsups S X)) t ↔
         LATTICE3.isSetLEThan T (RELAT_1.image f X) t) := by
      intro t ht
      constructor
      · intro h b hb hbX
        obtain ⟨a, hap, haX⟩ := (RELAT_1.def13 _ _ _).mp hbX
        exact h b hb ((RELAT_1.def13 _ _ _).mpr ⟨a, hap, (th50 hSL.2.1 hSL.2.2.2 hX).1 a haX⟩)
      · intro h b hb hbF
        obtain ⟨a, hap, haF⟩ := (RELAT_1.def13 _ _ _).mp hbF
        have haS := hFX_sub a haF
        have hba : b = FUNCT_1.apply f a :=
          ((FUNCT_1.th1 hf.1.1.2).mp hap).2
        obtain ⟨Y, hYf, hYX, hexY, rfl⟩ := mem_finsups_iff.mp haF
        have ⟨hexImY, hsupImY⟩ := hfin Y hYf (fun w hw => hX w (hYX w hw)) hexY
        rw [hba, ← hsupImY]
        refine (YELLOW_0.def9 hexImY).2.2.1 t ht fun c hc hcY => ?_
        obtain ⟨y, hyp, hyY⟩ := (RELAT_1.def13 _ _ _).mp hcY
        exact h c hc ((RELAT_1.def13 _ _ _).mpr ⟨y, hyp, hYX y hyY⟩)
    have hexImX : YELLOW_0.exSupOf (RELAT_1.image f X) T := YELLOW_0.th46 hub_eq hexImF
    have hsupEq : YELLOW_0.sup (RELAT_1.image f (finsups S X)) T = YELLOW_0.sup (RELAT_1.image f X) T :=
      YELLOW_0.th47 hexImF hub_eq
    have _ := hPT
    refine ⟨hexImX, ?_⟩
    rw [← hsupEq, hsupImF, ← th55 hSL.2 hSL.1 hX (Or.inl hexX)]

/-! ## Complete Semilattices -/

/-- Mizar `WAYBEL_0:def 39`: `L is up-complete`. -/
def isUpComplete (L : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ L.carrier → X ≠ (∅ : TarskiSet.{u}) → isDirected L X →
    ∃ x, x ∈ L.carrier ∧ LATTICE3.isSetLEThan L X x ∧
      ∀ y, y ∈ L.carrier → LATTICE3.isSetLEThan L X y → ORDERS_2.le L x y

/-- Cluster registration: an up-complete `with_suprema` reflexive `RelStr` is upper-bounded. -/
theorem upComplete_isUpperBounded {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    (_hr : ORDERS_2.isReflexive L) (huc : isUpComplete L) :
    YELLOW_0.isUpperBounded L := by
  obtain ⟨x, hx, hub, _⟩ := huc L.carrier (fun _ h => h) hS.1 (carrier_directed_of_withSuprema hS)
  exact ⟨x, hx, hub⟩

/-- Mizar `WAYBEL_0:75`: `L is up-complete ↔ ∀ X non-empty directed, exSupOf X L`. -/
theorem th75 {L : RelStr.{u}} (_hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L) :
    isUpComplete L ↔
      ∀ X, X ⊆ L.carrier → X ≠ (∅ : TarskiSet.{u}) → isDirected L X → YELLOW_0.exSupOf X L := by
  constructor
  · intro huc X hX hXne hdir
    obtain ⟨x, hx, hub, hleast⟩ := huc X hX hXne hdir
    exact ⟨x, hx, hub, hleast,
      fun c hc hcub hcl => ha c x hc hx (hcl x hx hub) (hleast c hc hcub)⟩
  · intro hall X hX hXne hdir
    obtain ⟨x, hx, hub, hleast, _⟩ := hall X hX hXne hdir
    exact ⟨x, hx, hub, hleast⟩

/-- Mizar `WAYBEL_0:def 40`: `L is meet-complete`. -/
def isMeetComplete (L : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ L.carrier → X ≠ (∅ : TarskiSet.{u}) →
    ∃ x, x ∈ L.carrier ∧ LATTICE3.isLEThan L x X ∧
      ∀ y, y ∈ L.carrier → LATTICE3.isLEThan L y X → ORDERS_2.le L y x

/-- Mizar `WAYBEL_0:76`: `L is meet-complete ↔ ∀ X non-empty, exInfOf X L`. -/
theorem th76 {L : RelStr.{u}} (_hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L) :
    isMeetComplete L ↔
      ∀ X, X ⊆ L.carrier → X ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exInfOf X L := by
  constructor
  · intro hmc X hX hXne
    obtain ⟨x, hx, hlb, hgreat⟩ := hmc X hX hXne
    exact ⟨x, hx, hlb, hgreat,
      fun c hc hclb hcg => ha c x hc hx (hgreat c hc hclb) (hcg x hx hlb)⟩
  · intro hall X hX hXne
    obtain ⟨x, hx, hlb, hgreat, _⟩ := hall X hX hXne
    exact ⟨x, hx, hlb, hgreat⟩

/-- Cluster registration: complete → up-complete and meet-complete. -/
theorem complete_isUpComplete_isMeetComplete {L : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) : isUpComplete L ∧ isMeetComplete L := by
  refine ⟨fun X _ _ _ => hc X, fun X _ _ => ?_⟩
  let LB := AXIOMS.sep L.carrier (fun y => LATTICE3.isLEThan L y X)
  obtain ⟨x, hx, hub, hleast⟩ := hc LB
  refine ⟨x, hx, fun b hb hbX => ?_, fun y hy hyX => hub y hy ((AXIOMS.sep_iff _ _ _).mpr ⟨hy, hyX⟩)⟩
  refine hleast b hb fun y hy hyLB => ((AXIOMS.sep_iff _ _ _).mp hyLB).2 b hb hbX

/-- Cluster registration: meet-complete → lower-bounded. -/
theorem meetComplete_isLowerBounded {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hmc : isMeetComplete L) :
    YELLOW_0.isLowerBounded L := by
  obtain ⟨x, hx, hlb, _⟩ := hmc L.carrier (fun _ h => h) hne
  exact ⟨x, hx, hlb⟩

/-- Cluster registration: up-complete + with_suprema + lower-bounded poset → complete. -/
theorem upComplete_withSuprema_lowerBounded_complete {L : RelStr.{u}}
    (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) (huc : isUpComplete L) :
    LATTICE3.isCompletePoset L := by
  refine YELLOW_0.th53 fun X hX => ?_
  have hF_dir := finsups_isDirected hP hS hX
  have hF_ne := finsups_nonempty_of_lowerBounded hP.2.2 hlb X
  have hexF := (th75 hP.1 hP.2.2).mp huc (finsups L X) (finsups_sub L X) hF_ne hF_dir
  exact (th53 hP.1 hP.2.1 hX
    (fun Y hYf hYX hYne => (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYf hYne (fun w hw => hX w (hYX w hw)))
    (fun _ _ hz => mem_finsups_iff.mp hz)
    (fun Y hYf hYX hYne => mem_finsups_iff.mpr
      ⟨Y, hYf, hYX, (YELLOW_0.th54 hS.1 hP.1 hP.2.1 hP.2.2).mp hS Y hYf hYne (fun w hw => hX w (hYX w hw)), rfl⟩)).mpr hexF

/-- Cluster registration: meet-complete → with_infima. -/
theorem meetComplete_withInfima {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hmc : isMeetComplete L) :
    LATTICE3.withInfima L := by
  refine ⟨hne, fun x y hx hy => ?_⟩
  have hsub : TARSKI.upair x y ⊆ L.carrier := fun w hw =>
    (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hx) (· ▸ hy)
  have hneU : TARSKI.upair x y ≠ (∅ : TarskiSet.{u}) := fun h => by
    have hm : x ∈ TARSKI.upair x y := (TARSKI.def2 x y x).mpr (Or.inl rfl)
    rw [h] at hm; exact not_mem_empty x hm
  obtain ⟨z, hz, hlb, hgreat⟩ := hmc (TARSKI.upair x y) hsub hneU
  refine ⟨z, hz,
    hlb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
    hlb y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)),
    fun c hc hcx hcy => hgreat c hc fun w _ hw =>
      (TARSKI.def2 x y w).mp hw |>.elim (· ▸ hcx) (· ▸ hcy)⟩

/-- Cluster registration: meet-complete + upper-bounded → with_suprema. -/
theorem meetComplete_upperBounded_withSuprema {L : RelStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hmc : isMeetComplete L)
    (hub : YELLOW_0.isUpperBounded L) :
    LATTICE3.withSuprema L := by
  refine ⟨hne, fun x y hx hy => ?_⟩
  let UB := AXIOMS.sep L.carrier (fun u => ORDERS_2.le L x u ∧ ORDERS_2.le L y u)
  have hUB_sub : UB ⊆ L.carrier := fun _ hu => ((AXIOMS.sep_iff _ _ _).mp hu).1
  have hUB_ne : UB ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨t, ht, hle⟩ := hub
    have hm : t ∈ UB := (AXIOMS.sep_iff _ _ _).mpr ⟨ht, hle x hx hx, hle y hy hy⟩
    intro h; rw [h] at hm; exact not_mem_empty t hm
  obtain ⟨z, hz, hlb, hgreat⟩ := hmc UB hUB_sub hUB_ne
  refine ⟨z, hz,
    hgreat x hx (fun u _ hu => ((AXIOMS.sep_iff _ _ _).mp hu).2.1),
    hgreat y hy (fun u _ hu => ((AXIOMS.sep_iff _ _ _).mp hu).2.2),
    fun c hc hxc hyc => hlb c hc ((AXIOMS.sep_iff _ _ _).mpr ⟨hc, hxc, hyc⟩)⟩

/-- Existence registration: there exists a complete strict LATTICE (`BoolePoset ∅`). -/
theorem complete_LATTICE_exists :
    ∃ L : RelStr.{u}, isLATTICE L ∧ LATTICE3.isCompletePoset L := by
  let L := YELLOW_1.BoolePoset (∅ : TarskiSet.{u})
  have hC := YELLOW_1.BoolePoset_complete (∅ : TarskiSet.{u})
  have hSI := LATTICE3.th12 hC
  exact ⟨L, ⟨hSI.2, hSI.1, (YELLOW_1.BoolePoset_nonempty_poset _).2⟩, hC⟩

end WAYBEL_0
