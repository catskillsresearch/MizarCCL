module

public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_2
public import MizarCCL.YELLOW_4

/-!
# Mizar WAYBEL_4 — Auxiliary and Approximating Relations

Translation of Mizar MML article WAYBEL_4 (Adam Grabowski).
-/

@[expose] public section

namespace WAYBEL_4

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0 YELLOW_1 YELLOW_2 WAYBEL_3

local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
local notation:50 x:51 " ≪[" L "] " y:51 => WAYBEL_3.isWayBelow L x y

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem relOf_isRelation {R X Y : TarskiSet.{u}} (hR : RELSET_1.isRelationOf R X Y) :
    RELAT_1.isRelation R := fun p hp => by
  obtain ⟨x, y, _, _, rfl⟩ := (ZFMISC_1.def2 X Y p).mp (hR p hp)
  exact ⟨x, y, rfl⟩

private theorem Bottom_mem {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1

private theorem Top_mem {L : RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Top L ∈ L.carrier :=
  (YELLOW_0.def10 (YELLOW_0.th43 hub ha).1).1

private theorem posetJoin_mem {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x y ∈ L.carrier :=
  (LATTICE3.posetJoin_spec hS hx hy).1

private theorem posetJoin_le_iff {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    LATTICE3.posetJoin L x y ≤[L] z ↔ x ≤[L] z ∧ y ≤[L] z := by
  have hj := LATTICE3.posetJoin_spec hS hx hy
  constructor
  · intro h
    exact ⟨hP.2.1 _ _ _ hx hj.1 hz hj.2.1 h, hP.2.1 _ _ _ hy hj.1 hz hj.2.2.1 h⟩
  · rintro ⟨h1, h2⟩; exact hj.2.2.2 z hz h1 h2

private theorem sup_upair_eq_posetJoin {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.sup (TARSKI.upair x y) L = LATTICE3.posetJoin L x y := by
  have hj := LATTICE3.posetJoin_spec hS hx hy
  exact (((YELLOW_0.th30 ha hj.1 (TARSKI.upair x y)).mpr
    ⟨fun c _ hc => ((TARSKI.def2 x y c).mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
     fun c hc hcb => hj.2.2.2 c hc
       (hcb x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)))
       (hcb y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)))⟩).1).symm

/-! ## Auxiliary Relations (Def1–Def12, Th1–Th15) -/

/-- WAYBEL_4:def 1: L-waybelow, the way-below relation as a Relation of L. -/
noncomputable def waybelowRel (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product L.carrier L.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x ≪[L] y))

theorem waybelowRel_isRelationOf (L : RelStr.{u}) :
    RELSET_1.isRelationOf (waybelowRel L) L.carrier L.carrier := fun p hp =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation _ _) p).mp hp).1

theorem def1 {L : RelStr.{u}} {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    TARSKI.pair x y ∈ waybelowRel L ↔ x ≪[L] y := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product L.carrier L.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x ≪[L] y)) (TARSKI.pair x y)
  unfold waybelowRel
  rw [hspec, ZFMISC_1.th87]
  constructor
  · rintro ⟨_, x', y', heq, hwb⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq; exact hwb
  · intro hwb; exact ⟨⟨hx, hy⟩, x, y, rfl, hwb⟩

/-- WAYBEL_4:def 2: IntRel L = the InternalRel of L. -/
def IntRel (L : RelStr.{u}) : TarskiSet.{u} := L.InternalRel

/-- WAYBEL_4:def 3: R is auxiliary(i): [x, y] ∈ R → x ≤ y. -/
def isAuxiliary1 (L : RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  RELSET_1.isRelationOf R L.carrier L.carrier ∧
    ∀ x y, x ∈ L.carrier → y ∈ L.carrier → TARSKI.pair x y ∈ R → x ≤[L] y

/-- WAYBEL_4:def 4: R is auxiliary(ii): u ≤ x ∧ [x, y] ∈ R ∧ y ≤ z → [u, z] ∈ R. -/
def isAuxiliary2 (L : RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  RELSET_1.isRelationOf R L.carrier L.carrier ∧
    ∀ x y z u, x ∈ L.carrier → y ∈ L.carrier → z ∈ L.carrier → u ∈ L.carrier →
      u ≤[L] x → TARSKI.pair x y ∈ R → y ≤[L] z → TARSKI.pair u z ∈ R

/-- WAYBEL_4:def 5: R is auxiliary(iii): [x, z] ∈ R ∧ [y, z] ∈ R → [x ⊔ y, z] ∈ R. -/
def isAuxiliary3 (L : RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  RELSET_1.isRelationOf R L.carrier L.carrier ∧
    ∀ x y z, x ∈ L.carrier → y ∈ L.carrier → z ∈ L.carrier →
      TARSKI.pair x z ∈ R → TARSKI.pair y z ∈ R → TARSKI.pair (LATTICE3.posetJoin L x y) z ∈ R

/-- WAYBEL_4:def 6: R is auxiliary(iv): ∀ x ∈ L, [Bottom L, x] ∈ R. -/
def isAuxiliary4 (L : RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  RELSET_1.isRelationOf R L.carrier L.carrier ∧
    ∀ x, x ∈ L.carrier → TARSKI.pair (YELLOW_0.Bottom L) x ∈ R

/-- WAYBEL_4:def 7: R is auxiliary iff R is auxiliary(i), (ii), (iii), (iv). -/
def isAuxiliary (L : RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  isAuxiliary1 L R ∧ isAuxiliary2 L R ∧ isAuxiliary3 L R ∧ isAuxiliary4 L R

/-- Registration: IntRel L is an auxiliary Relation of L. -/
theorem IntRel_isAuxiliary {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    isAuxiliary L (IntRel L) := by
  have hS := hL.1
  have hP := hL.2
  have hrel : RELSET_1.isRelationOf (IntRel L) L.carrier L.carrier := L.internalRel_rel
  refine ⟨⟨hrel, fun _ _ _ _ h => h⟩,
    ⟨hrel, fun x y z u hx hy hz hu hux hxy hyz =>
      hP.2.1 u x z hu hx hz hux (hP.2.1 x y z hx hy hz hxy hyz)⟩,
    ⟨hrel, fun x y z hx hy hz hxz hyz => (posetJoin_le_iff hP hS hx hy hz).mpr ⟨hxz, hyz⟩⟩,
    ⟨hrel, fun x hx => YELLOW_0.th44 hlb hP.2.2 hx⟩⟩

/-- Registration: L-waybelow is an auxiliary Relation of a lower-bounded sup-semilattice L. -/
theorem waybelowRel_isAuxiliary {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    isAuxiliary L (waybelowRel L) := by
  have hS := hL.1
  have hP := hL.2
  have hrel := waybelowRel_isRelationOf L
  refine ⟨⟨hrel, fun x y _ hy h => WAYBEL_3.th1 hP.1 hP.2.2 hy ((def1 (ZFMISC_1.th87.mp (hrel _ h)).1 hy).mp h)⟩,
    ⟨hrel, fun x y z u hx hy hz hu hux hxy hyz =>
      (def1 hu hz).mpr (WAYBEL_3.th2 hP.2.1 hu hx hy hz hux ((def1 hx hy).mp hxy) hyz)⟩,
    ⟨hrel, fun x y z hx hy hz hxz hyz => by
      have hs := posetJoin_mem hS hx hy
      have h3 := (WAYBEL_3.th3 hP (Or.inl hS) hx hy hz ((def1 hx hz).mp hxz) ((def1 hy hz).mp hyz)).2
      rw [sup_upair_eq_posetJoin hP.2.2 hS hx hy] at h3
      exact (def1 hs hz).mpr h3⟩,
    ⟨hrel, fun x hx => by
      have hbot := Bottom_mem hlb hP.2.2
      refine (def1 hbot hx).mpr fun D hDsub hDne _ _ => ?_
      obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
      exact ⟨d, hDsub d hdD, hdD, YELLOW_0.th44 hlb hP.2.2 (hDsub d hdD)⟩⟩⟩

/-- WAYBEL_4:1: [x, z] ∈ AR ∧ [y, u] ∈ AR → [x ⊔ y, z ⊔ u] ∈ AR. -/
theorem th1 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L) {AR : TarskiSet.{u}}
    (h2 : isAuxiliary2 L AR) (h3 : isAuxiliary3 L AR)
    {x y z u : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hz : z ∈ L.carrier) (hu : u ∈ L.carrier)
    (hxz : TARSKI.pair x z ∈ AR) (hyu : TARSKI.pair y u ∈ AR) :
    TARSKI.pair (LATTICE3.posetJoin L x y) (LATTICE3.posetJoin L z u) ∈ AR := by
  have hS := hL.1
  have hP := hL.2
  have hj := LATTICE3.posetJoin_spec hS hz hu
  have h1 := h2.2 x z (LATTICE3.posetJoin L z u) x hx hz hj.1 hx (hP.1 x hx) hxz hj.2.1
  have h2' := h2.2 y u (LATTICE3.posetJoin L z u) y hy hu hj.1 hy (hP.1 y hy) hyu hj.2.2.1
  exact h3.2 x y (LATTICE3.posetJoin L z u) hx hy hj.1 h1 h2'

/-- Lm1: auxiliary(i) ∧ auxiliary(ii) → transitive. -/
theorem lm1 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L) {AR : TarskiSet.{u}}
    (h1 : isAuxiliary1 L AR) (h2 : isAuxiliary2 L AR) :
    RELAT_2.isTransitive AR := by
  have hP := hL.2
  intro x y z _ _ _ hxy hyz
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (h1.1 _ hxy)
  have ⟨_, hz⟩ := ZFMISC_1.th87.mp (h1.1 _ hyz)
  exact h2.2 y z z x hy hz hz hx (h1.2 x y hx hy hxy) hyz (hP.1 z hz)

/-- WAYBEL_4:def 8: Aux L = { R ∈ bool (L × L) | R is auxiliary Relation of L }. -/
noncomputable def Aux (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.bool (ZFMISC_1.product L.carrier L.carrier))
    (fun R => isAuxiliary L R))

theorem def8 {L : RelStr.{u}} {R : TarskiSet.{u}} :
    R ∈ Aux L ↔ isAuxiliary L R := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.bool (ZFMISC_1.product L.carrier L.carrier))
    (fun R => isAuxiliary L R)) R
  unfold Aux; rw [hspec]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro h; exact ⟨(ZFMISC_1.def1 _ R).mpr h.1.1, h⟩

theorem Aux_nonempty {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    Aux L ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  have hm : IntRel L ∈ Aux L := def8.mpr (IntRel_isAuxiliary hL hlb)
  rw [h0] at hm; exact not_mem_empty _ hm

/-- WAYBEL_4:2: AR is auxiliary(i) → AR ⊆ IntRel L. -/
theorem th2 {L : RelStr.{u}} {AR : TarskiSet.{u}} (h1 : isAuxiliary1 L AR) :
    AR ⊆ IntRel L := fun p hp => by
  obtain ⟨x, y, rfl⟩ := relOf_isRelation h1.1 p hp
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (h1.1 _ hp)
  exact h1.2 x y hx hy hp

/-- WAYBEL_4:3: Top (InclPoset (Aux L)) = IntRel L. -/
theorem th3 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    YELLOW_0.Top (InclPoset (Aux L)) = IntRel L := by
  have hP := YELLOW_1.InclPoset_poset (Aux L)
  have hI : IntRel L ∈ (InclPoset (Aux L)).carrier := def8.mpr (IntRel_isAuxiliary hL hlb)
  have htop : ∀ b, b ∈ (InclPoset (Aux L)).carrier → b ≤[InclPoset (Aux L)] IntRel L := fun b hb => by
    have hbA : isAuxiliary L b := def8.mp hb
    exact YELLOW_1.InclPoset_le.mpr ⟨hb, hI, th2 hbA.1⟩
  have hub : YELLOW_0.isUpperBounded (InclPoset (Aux L)) := ⟨IntRel L, hI, fun b hb _ => htop b hb⟩
  have hle1 : IntRel L ≤[InclPoset (Aux L)] YELLOW_0.Top (InclPoset (Aux L)) :=
    YELLOW_0.th45 hub hP.2.2 hI
  have hle2 : YELLOW_0.Top (InclPoset (Aux L)) ≤[InclPoset (Aux L)] IntRel L :=
    htop _ (Top_mem hub hP.2.2)
  exact hP.2.2 _ _ (Top_mem hub hP.2.2) hI hle2 hle1

/-- WAYBEL_4:def 9: AuxBottom L = { [Bottom L, y] | y ∈ L }. -/
noncomputable def AuxBottom (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product L.carrier L.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x = YELLOW_0.Bottom L))

theorem AuxBottom_isRelationOf (L : RelStr.{u}) :
    RELSET_1.isRelationOf (AuxBottom L) L.carrier L.carrier := fun p hp =>
  ((Classical.choose_spec (XBOOLE_0.sch_separation _ _) p).mp hp).1

theorem def9 {L : RelStr.{u}} {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    TARSKI.pair x y ∈ AuxBottom L ↔ x = YELLOW_0.Bottom L := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product L.carrier L.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x = YELLOW_0.Bottom L)) (TARSKI.pair x y)
  unfold AuxBottom; rw [hspec, ZFMISC_1.th87]
  constructor
  · rintro ⟨_, x', y', heq, hx'⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq; exact hx'
  · intro heq; exact ⟨⟨hx, hy⟩, x, y, rfl, heq⟩

/-- Registration: AuxBottom L is an auxiliary Relation of L. -/
theorem AuxBottom_isAuxiliary {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    isAuxiliary L (AuxBottom L) := by
  have hS := hL.1
  have hP := hL.2
  have hrel := AuxBottom_isRelationOf L
  have hbot := Bottom_mem hlb hP.2.2
  refine ⟨⟨hrel, fun x y hx hy h => by
      rw [(def9 hx hy).mp h]; exact YELLOW_0.th44 hlb hP.2.2 hy⟩,
    ⟨hrel, fun x y z u hx hy hz hu hux hxy _ => by
      rw [(def9 hx hy).mp hxy] at hux
      exact (def9 hu hz).mpr (hP.2.2 u _ hu hbot hux (YELLOW_0.th44 hlb hP.2.2 hu))⟩,
    ⟨hrel, fun x y z hx hy hz hxz hyz => by
      have hx0 := (def9 hx hz).mp hxz
      have hy0 := (def9 hy hz).mp hyz
      have hs := posetJoin_mem hS hx hy
      rw [def9 hs hz, hx0, hy0]
      exact ((YELLOW_0.th24 hP.2.2 hP.1 hS hbot hbot).mpr (hP.1 _ hbot)).symm⟩,
    ⟨hrel, fun x hx => (def9 hbot hx).mpr rfl⟩⟩

/-- WAYBEL_4:4: AR is auxiliary(iv) → AuxBottom L ⊆ AR. -/
theorem th4 {L : RelStr.{u}} {AR : TarskiSet.{u}} (h4 : isAuxiliary4 L AR) :
    AuxBottom L ⊆ AR := fun p hp => by
  obtain ⟨x, y, rfl⟩ := relOf_isRelation (AuxBottom_isRelationOf L) p hp
  have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (AuxBottom_isRelationOf L _ hp)
  rw [(def9 hx hy).mp hp]
  exact h4.2 y hy

/-- WAYBEL_4:5: Bottom (InclPoset (Aux L)) = AuxBottom L. -/
theorem th5 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    YELLOW_0.Bottom (InclPoset (Aux L)) = AuxBottom L := by
  have hP := YELLOW_1.InclPoset_poset (Aux L)
  have hB : AuxBottom L ∈ (InclPoset (Aux L)).carrier := def8.mpr (AuxBottom_isAuxiliary hL hlb)
  have hbot : ∀ b, b ∈ (InclPoset (Aux L)).carrier → AuxBottom L ≤[InclPoset (Aux L)] b := fun b hb => by
    have hbA : isAuxiliary L b := def8.mp hb
    exact YELLOW_1.InclPoset_le.mpr ⟨hB, hb, th4 hbA.2.2.2⟩
  have hlb' : YELLOW_0.isLowerBounded (InclPoset (Aux L)) := ⟨AuxBottom L, hB, fun b hb _ => hbot b hb⟩
  have hle1 : YELLOW_0.Bottom (InclPoset (Aux L)) ≤[InclPoset (Aux L)] AuxBottom L :=
    YELLOW_0.th44 hlb' hP.2.2 hB
  have hle2 : AuxBottom L ≤[InclPoset (Aux L)] YELLOW_0.Bottom (InclPoset (Aux L)) :=
    hbot _ (Bottom_mem hlb' hP.2.2)
  exact hP.2.2 _ _ (Bottom_mem hlb' hP.2.2) hB hle1 hle2

/-- WAYBEL_4:6: intersection of auxiliary(i) relations is auxiliary(i). -/
theorem th6 {L : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : isAuxiliary1 L a) (_hb : isAuxiliary1 L b) :
    isAuxiliary1 L (a ∩ b) :=
  ⟨fun p hp => ha.1 p ((XBOOLE_0.def4 a b p).mp hp).1,
   fun x y hx hy h => ha.2 x y hx hy ((XBOOLE_0.def4 a b _).mp h).1⟩

/-- WAYBEL_4:7: intersection of auxiliary(ii) relations is auxiliary(ii). -/
theorem th7 {L : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : isAuxiliary2 L a) (hb : isAuxiliary2 L b) :
    isAuxiliary2 L (a ∩ b) :=
  ⟨fun p hp => ha.1 p ((XBOOLE_0.def4 a b p).mp hp).1,
   fun x y z u hx hy hz hu hux hxy hyz =>
     (XBOOLE_0.def4 a b _).mpr
       ⟨ha.2 x y z u hx hy hz hu hux ((XBOOLE_0.def4 a b _).mp hxy).1 hyz,
        hb.2 x y z u hx hy hz hu hux ((XBOOLE_0.def4 a b _).mp hxy).2 hyz⟩⟩

/-- WAYBEL_4:8: intersection of auxiliary(iii) relations is auxiliary(iii). -/
theorem th8 {L : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : isAuxiliary3 L a) (hb : isAuxiliary3 L b) :
    isAuxiliary3 L (a ∩ b) :=
  ⟨fun p hp => ha.1 p ((XBOOLE_0.def4 a b p).mp hp).1,
   fun x y z hx hy hz hxz hyz =>
     (XBOOLE_0.def4 a b _).mpr
       ⟨ha.2 x y z hx hy hz ((XBOOLE_0.def4 a b _).mp hxz).1 ((XBOOLE_0.def4 a b _).mp hyz).1,
        hb.2 x y z hx hy hz ((XBOOLE_0.def4 a b _).mp hxz).2 ((XBOOLE_0.def4 a b _).mp hyz).2⟩⟩

/-- WAYBEL_4:9: intersection of auxiliary(iv) relations is auxiliary(iv). -/
theorem th9 {L : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : isAuxiliary4 L a) (hb : isAuxiliary4 L b) :
    isAuxiliary4 L (a ∩ b) :=
  ⟨fun p hp => ha.1 p ((XBOOLE_0.def4 a b p).mp hp).1,
   fun x hx => (XBOOLE_0.def4 a b _).mpr ⟨ha.2 x hx, hb.2 x hx⟩⟩

/-- WAYBEL_4:10: intersection of auxiliary relations is auxiliary. -/
theorem th10 {L : RelStr.{u}} {a b : TarskiSet.{u}}
    (ha : isAuxiliary L a) (hb : isAuxiliary L b) :
    isAuxiliary L (a ∩ b) :=
  ⟨th6 ha.1 hb.1, th7 ha.2.1 hb.2.1, th8 ha.2.2.1 hb.2.2.1, th9 ha.2.2.2 hb.2.2.2⟩

/-- WAYBEL_4:11: arbitrary nonempty intersection of auxiliary relations is auxiliary. -/
theorem th11 {L : RelStr.{u}} {X : TarskiSet.{u}}
    (hne : X ≠ (∅ : TarskiSet.{u})) (hsub : X ⊆ Aux L) :
    isAuxiliary L (SETFAM_1.meet X) := by
  obtain ⟨R0, hR0⟩ := XBOOLE_0.th7 hne
  have hR0A := def8.mp (hsub R0 hR0)
  have hrel : RELSET_1.isRelationOf (SETFAM_1.meet X) L.carrier L.carrier := fun p hp =>
    hR0A.1.1 p ((SETFAM_1.def1 hne).mp hp R0 hR0)
  refine ⟨⟨hrel, fun x y hx hy h => hR0A.1.2 x y hx hy ((SETFAM_1.def1 hne).mp h R0 hR0)⟩,
    ⟨hrel, fun x y z u hx hy hz hu hux hxy hyz =>
      (SETFAM_1.def1 hne).mpr fun R hR =>
        (def8.mp (hsub R hR)).2.1.2 x y z u hx hy hz hu hux ((SETFAM_1.def1 hne).mp hxy R hR) hyz⟩,
    ⟨hrel, fun x y z hx hy hz hxz hyz =>
      (SETFAM_1.def1 hne).mpr fun R hR =>
        (def8.mp (hsub R hR)).2.2.1.2 x y z hx hy hz
          ((SETFAM_1.def1 hne).mp hxz R hR) ((SETFAM_1.def1 hne).mp hyz R hR)⟩,
    ⟨hrel, fun x hx =>
      (SETFAM_1.def1 hne).mpr fun R hR => (def8.mp (hsub R hR)).2.2.2.2 x hx⟩⟩

/-- Registration: InclPoset (Aux L) is a complete poset (every subset has a supremum, via intersection of upper bounds). -/
theorem InclPoset_Aux_isComplete {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    LATTICE3.isCompletePoset (InclPoset (Aux L)) := by
  intro X
  let U := Classical.choose (XBOOLE_0.sch_separation (Aux L)
    (fun R => LATTICE3.isSetLEThan (InclPoset (Aux L)) X R))
  have hUmem : ∀ R, R ∈ U ↔ R ∈ Aux L ∧ LATTICE3.isSetLEThan (InclPoset (Aux L)) X R :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hI : IntRel L ∈ Aux L := def8.mpr (IntRel_isAuxiliary hL hlb)
  have hIU : IntRel L ∈ U := (hUmem _).mpr ⟨hI, fun c hc hcX =>
    YELLOW_1.InclPoset_le.mpr ⟨hc, hI, th2 (def8.mp hc).1⟩⟩
  have hUne : U ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hIU; exact not_mem_empty _ hIU
  have hUsub : U ⊆ Aux L := fun R hR => ((hUmem R).mp hR).1
  have hM : SETFAM_1.meet U ∈ Aux L := def8.mpr (th11 hUne hUsub)
  refine ⟨SETFAM_1.meet U, hM, ?_, fun b hb hXb => ?_⟩
  · intro c hc hcX
    exact YELLOW_1.InclPoset_le.mpr ⟨hc, hM, fun p hp =>
      (SETFAM_1.def1 hUne).mpr fun R hR =>
        (YELLOW_1.InclPoset_le.mp (((hUmem R).mp hR).2 c hc hcX)).2.2 p hp⟩
  · have hbU : b ∈ U := (hUmem b).mpr ⟨hb, hXb⟩
    exact YELLOW_1.InclPoset_le.mpr ⟨hM, hb, fun p hp => (SETFAM_1.def1 hUne).mp hp b hbU⟩

/-- WAYBEL_4:def 10: AR-below x = { y ∈ L | [y, x] ∈ AR }. -/
noncomputable def ARBelow (L AR x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation L (fun y => TARSKI.pair y x ∈ AR))

/-- WAYBEL_4:def 11: AR-above x = { y ∈ L | [x, y] ∈ AR }. -/
noncomputable def ARAbove (L AR x : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation L (fun y => TARSKI.pair x y ∈ AR))

theorem mem_ARBelow {L : RelStr.{u}} {AR x y : TarskiSet.{u}} :
    y ∈ ARBelow L.carrier AR x ↔ y ∈ L.carrier ∧ TARSKI.pair y x ∈ AR :=
  Classical.choose_spec (XBOOLE_0.sch_separation L.carrier (fun y => TARSKI.pair y x ∈ AR)) y

theorem mem_ARAbove {L : RelStr.{u}} {AR x y : TarskiSet.{u}} :
    y ∈ ARAbove L.carrier AR x ↔ y ∈ L.carrier ∧ TARSKI.pair x y ∈ AR :=
  Classical.choose_spec (XBOOLE_0.sch_separation L.carrier (fun y => TARSKI.pair x y ∈ AR)) y

theorem ARBelow_sub {L : RelStr.{u}} {AR x : TarskiSet.{u}} :
    ARBelow L.carrier AR x ⊆ L.carrier := fun _ hy => (mem_ARBelow.mp hy).1

theorem ARAbove_sub {L : RelStr.{u}} {AR x : TarskiSet.{u}} :
    ARAbove L.carrier AR x ⊆ L.carrier := fun _ hy => (mem_ARAbove.mp hy).1

/-- WAYBEL_4:12: AR is auxiliary(i) → AR-below x ⊆ downarrow x. -/
theorem th12 {L : RelStr.{u}} {AR x : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (h1 : isAuxiliary1 L AR) :
    ARBelow L.carrier AR x ⊆ WAYBEL_0.downarrowPt L x := fun y hy => by
  have ⟨hyL, hyx⟩ := mem_ARBelow.mp hy
  exact (WAYBEL_0.th17 hx hyL).mpr (h1.2 y x hyL hx hyx)

/-- Registrations: AR-below x is nonempty (aux iv), lower (aux ii), directed (aux iii), hence an Ideal. -/
theorem ARBelow_isIdeal {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {AR x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (h2 : isAuxiliary2 L AR) (h3 : isAuxiliary3 L AR) (h4 : isAuxiliary4 L AR) :
    WAYBEL_0.isIdeal L (ARBelow L.carrier AR x) := by
  have hS := hL.1
  have hP := hL.2
  have hsub : ARBelow L.carrier AR x ⊆ L.carrier := ARBelow_sub
  have hneB : ARBelow L.carrier AR x ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : YELLOW_0.Bottom L ∈ ARBelow L.carrier AR x :=
      mem_ARBelow.mpr ⟨Bottom_mem hlb hP.2.2, h4.2 x hx⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  have hlow : WAYBEL_0.isLower L (ARBelow L.carrier AR x) := fun a b haL hbL ha hba => by
    exact mem_ARBelow.mpr ⟨hbL, h2.2 a x x b haL hx hx hbL hba (mem_ARBelow.mp ha).2 (hP.1 x hx)⟩
  have hdir : WAYBEL_0.isDirected L (ARBelow L.carrier AR x) := fun a b haL hbL ha hb => by
    have hj := LATTICE3.posetJoin_spec hS haL hbL
    exact ⟨LATTICE3.posetJoin L a b, hj.1,
      mem_ARBelow.mpr ⟨hj.1, h3.2 a b x haL hbL hx (mem_ARBelow.mp ha).2 (mem_ARBelow.mp hb).2⟩,
      hj.2.1, hj.2.2.1⟩
  exact ⟨hsub, hneB, hlow, hdir⟩

/-- WAYBEL_4:def 12: AR-below as a Function L → InclPoset (Ids L), x ↦ AR-below x. -/
noncomputable def ARBelowMap (L : RelStr.{u}) (AR : TarskiSet.{u}) : TarskiSet.{u} :=
  WAYBEL_2.mkFunc L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier (fun x => ARBelow L.carrier AR x)

theorem ARBelowMap_spec {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {AR : TarskiSet.{u}}
    (h2 : isAuxiliary2 L AR) (h3 : isAuxiliary3 L AR) (h4 : isAuxiliary4 L AR) :
    FUNCT_2.isFunctionOf (ARBelowMap L AR) L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier ∧
      ∀ x, x ∈ L.carrier → FUNCT_1.apply (ARBelowMap L AR) x = ARBelow L.carrier AR x := by
  have hmem : ∀ x, x ∈ L.carrier → ARBelow L.carrier AR x ∈ (InclPoset (WAYBEL_0.Ids L)).carrier := fun x hx =>
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub, ARBelow_isIdeal hL hlb hx h2 h3 h4⟩
  exact ⟨WAYBEL_2.mkFunc_isFunctionOf hmem, fun x hx => WAYBEL_2.mkFunc_apply hmem hx⟩

/-- WAYBEL_4:13: a ∈ AR-below y ↔ [a, y] ∈ AR (when AR is a Relation of L). -/
theorem th13 {L : RelStr.{u}} {AR a y : TarskiSet.{u}}
    (hAR : RELSET_1.isRelationOf AR L.carrier L.carrier) :
    a ∈ ARBelow L.carrier AR y ↔ TARSKI.pair a y ∈ AR :=
  ⟨fun h => (mem_ARBelow.mp h).2, fun h => mem_ARBelow.mpr ⟨(ZFMISC_1.th87.mp (hAR _ h)).1, h⟩⟩

/-- WAYBEL_4:14: a ∈ AR-above y ↔ [y, a] ∈ AR (when AR is a Relation of L). -/
theorem th14 {L : RelStr.{u}} {AR a y : TarskiSet.{u}}
    (hAR : RELSET_1.isRelationOf AR L.carrier L.carrier) :
    a ∈ ARAbove L.carrier AR y ↔ TARSKI.pair y a ∈ AR :=
  ⟨fun h => (mem_ARAbove.mp h).2, fun h => mem_ARAbove.mpr ⟨(ZFMISC_1.th87.mp (hAR _ h)).2, h⟩⟩

/-- WAYBEL_4:15: AR = L.InternalRel ↔ ∀ x ∈ L, AR-below x = downarrow x. -/
theorem th15 {L : RelStr.{u}} {AR : TarskiSet.{u}}
    (h1 : isAuxiliary1 L AR) :
    AR = L.InternalRel ↔ ∀ x, x ∈ L.carrier → ARBelow L.carrier AR x = WAYBEL_0.downarrowPt L x := by
  constructor
  · intro heq x hx
    apply TARSKI.extensionality; intro y
    rw [mem_ARBelow, heq]
    constructor
    · rintro ⟨hy, hle⟩; exact (WAYBEL_0.th17 hx hy).mpr hle
    · intro hy
      have hyL : y ∈ L.carrier := WAYBEL_0.downarrow_sub L (TARSKI.singleton x) y hy
      exact ⟨hyL, (WAYBEL_0.th17 hx hyL).mp hy⟩
  · intro hall
    apply TARSKI.extensionality; intro p; constructor
    · exact fun hp => th2 h1 p hp
    · intro hp
      obtain ⟨y, x, rfl⟩ := relOf_isRelation L.internalRel_rel p hp
      have ⟨hy, hx⟩ := ZFMISC_1.th87.mp (L.internalRel_rel _ hp)
      have hyD : y ∈ WAYBEL_0.downarrowPt L x := (WAYBEL_0.th17 hx hy).mpr hp
      rw [← hall x hx] at hyD
      exact (mem_ARBelow.mp hyD).2


/-! ## MonSet L, Rel2Map L, Map2Rel L, and Order Isomorphism (Def13–Def15, Th16–Th33) -/

/-- WAYBEL_4:def 13: MonSet L = { s : L → InclPoset(Ids L) | s monotone ∧ ∀ x, s.x ⊆ downarrow x } with pointwise order. -/
noncomputable def MonSet_carrier (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (PARTFUN1.PFuncs L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier)
    (fun s => FUNCT_2.isFunctionOf s L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier ∧
      ORDERS_3.isMonotone L (InclPoset (WAYBEL_0.Ids L)) s ∧
      ∀ x, x ∈ L.carrier → FUNCT_1.apply s x ⊆ WAYBEL_0.downarrowPt L x))

theorem mem_MonSet_carrier {L : RelStr.{u}} {s : TarskiSet.{u}} :
    s ∈ MonSet_carrier L ↔
      FUNCT_2.isFunctionOf s L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier ∧
        ORDERS_3.isMonotone L (InclPoset (WAYBEL_0.Ids L)) s ∧
        ∀ x, x ∈ L.carrier → FUNCT_1.apply s x ⊆ WAYBEL_0.downarrowPt L x := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (PARTFUN1.PFuncs L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier)
    (fun s => FUNCT_2.isFunctionOf s L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier ∧
      ORDERS_3.isMonotone L (InclPoset (WAYBEL_0.Ids L)) s ∧
      ∀ x, x ∈ L.carrier → FUNCT_1.apply s x ⊆ WAYBEL_0.downarrowPt L x)) s
  unfold MonSet_carrier
  rw [hspec]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro h
    have hdom_sub : RELAT_1.dom s ⊆ L.carrier := fun x hx => by
      obtain ⟨y, hp⟩ := (RELAT_1.dom_iff s x).mp hx
      exact (ZFMISC_1.th87.mp (h.1.1.2 _ hp)).1
    have hrng_sub : RELAT_1.rng s ⊆ (InclPoset (WAYBEL_0.Ids L)).carrier := fun y hy => by
      obtain ⟨x, hp⟩ := (RELAT_1.rng_iff s y).mp hy
      exact (ZFMISC_1.th87.mp (h.1.1.2 _ hp)).2
    exact ⟨(PARTFUN1.def3 _ _ s).mpr ⟨s, h.1.1.1, rfl, hdom_sub, hrng_sub⟩, h⟩

noncomputable def MonSet_rel (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product (MonSet_carrier L) (MonSet_carrier L))
    (fun p => ∃ f g, p = TARSKI.pair f g ∧
      YELLOW_2.funcLe L.carrier (InclPoset (WAYBEL_0.Ids L)) f g))

noncomputable def MonSet (L : RelStr.{u}) : RelStr.{u} where
  carrier := MonSet_carrier L
  InternalRel := MonSet_rel L
  internalRel_rel := fun p hp =>
    ((Classical.choose_spec (XBOOLE_0.sch_separation _ _) p).mp hp).1

theorem MonSet_le_iff {L : RelStr.{u}} {f g : TarskiSet.{u}} :
    f ≤[MonSet L] g ↔
      f ∈ (MonSet L).carrier ∧ g ∈ (MonSet L).carrier ∧
        YELLOW_2.funcLe L.carrier (InclPoset (WAYBEL_0.Ids L)) f g := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product (MonSet_carrier L) (MonSet_carrier L))
    (fun p => ∃ f g, p = TARSKI.pair f g ∧
      YELLOW_2.funcLe L.carrier (InclPoset (WAYBEL_0.Ids L)) f g)) (TARSKI.pair f g)
  change TARSKI.pair f g ∈ MonSet_rel L ↔ _
  unfold MonSet_rel
  rw [hspec, ZFMISC_1.th87]
  constructor
  · rintro ⟨⟨hf, hg⟩, f', g', heq, hle⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq; exact ⟨hf, hg, hle⟩
  · rintro ⟨hf, hg, hle⟩; exact ⟨⟨hf, hg⟩, f, g, rfl, hle⟩

/-- WAYBEL_4:16: MonSet L is a full SubRelStr of (InclPoset (Ids L)) |^ L.carrier. -/
theorem th16 {L : RelStr.{u}} (hIne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.isSubRelStr (YELLOW_1.powerRelStr L.carrier (InclPoset (WAYBEL_0.Ids L))) (MonSet L) ∧
      YELLOW_0.isFull (YELLOW_1.powerRelStr L.carrier (InclPoset (WAYBEL_0.Ids L))) (MonSet L) := by
  let P := YELLOW_1.powerRelStr L.carrier (InclPoset (WAYBEL_0.Ids L))
  have hsub : (MonSet L).carrier ⊆ P.carrier := fun s hs => by
    rw [← YELLOW_1.th28]
    have hfun := (mem_MonSet_carrier.mp hs).1
    refine (FUNCT_2.def2 _ _ s).mpr ⟨s, hfun.1.1, rfl, hfun.2.1 hIne, fun y hy => ?_⟩
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff s y).mp hy
    exact (ZFMISC_1.th87.mp (hfun.1.2 _ hp)).2
  have hrel : (MonSet L).InternalRel = P.InternalRel ∩ ZFMISC_1.product (MonSet L).carrier (MonSet L).carrier := by
    apply TARSKI.extensionality; intro p; constructor
    · intro hp
      obtain ⟨f, g, rfl⟩ := relOf_isRelation (MonSet L).internalRel_rel p hp
      have ⟨hf, hg, hle⟩ := MonSet_le_iff.mp hp
      have hfP : f ∈ P.carrier := hsub f hf
      have hgP : g ∈ P.carrier := hsub g hg
      have hleP : f ≤[P] g := by
        rw [YELLOW_1.powerRelStr_le_iff hfP hgP]
        intro x hx
        obtain ⟨a, b, _, _, rfl, rfl, hab⟩ := hle x hx
        exact hab
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hleP, ZFMISC_1.th87.mpr ⟨hf, hg⟩⟩
    · intro hp
      have ⟨hpP, hpM⟩ := (XBOOLE_0.def4 _ _ p).mp hp
      obtain ⟨f, g, rfl⟩ := relOf_isRelation P.internalRel_rel p hpP
      have ⟨hf, hg⟩ := ZFMISC_1.th87.mp hpM
      have hleP := (YELLOW_1.powerRelStr_le_iff (hsub f hf) (hsub g hg)).mp hpP

      refine MonSet_le_iff.mpr ⟨hf, hg, fun x hx => ?_⟩
      have hleX := hleP x hx
      have ⟨ha, hb, _⟩ := YELLOW_1.InclPoset_le.mp hleX
      exact ⟨FUNCT_1.apply f x, FUNCT_1.apply g x, ha, hb, rfl, rfl, hleX⟩
  exact ⟨⟨hsub, fun p hp => ((XBOOLE_0.def4 _ _ p).mp (hrel ▸ hp)).1⟩, hrel⟩

/-- WAYBEL_4:17: AR is auxiliary(ii) → x ≤ y → AR-below x ⊆ AR-below y. -/
theorem th17 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L) {AR x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (h2 : isAuxiliary2 L AR) (hxy : x ≤[L] y) :
    ARBelow L.carrier AR x ⊆ ARBelow L.carrier AR y := fun a ha => by
  have ⟨haL, hax⟩ := mem_ARBelow.mp ha
  exact mem_ARBelow.mpr ⟨haL, h2.2 a x y a haL hx hy haL (hL.2.1 a haL) hax hxy⟩

/-- WAYBEL_4:18: AR is auxiliary → AR-below ∈ (MonSet L).carrier. -/
theorem th18 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {AR : TarskiSet.{u}} (hAR : isAuxiliary L AR) :
    ARBelowMap L AR ∈ (MonSet L).carrier := by
  have hsp := ARBelowMap_spec hL hlb hAR.2.1 hAR.2.2.1 hAR.2.2.2
  refine mem_MonSet_carrier.mpr ⟨hsp.1, ?_, fun x hx => ?_⟩
  · intro x y hx hy hxy
    rw [hsp.2 x hx, hsp.2 y hy]
    have hIx : ARBelow L.carrier AR x ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
        ARBelow_isIdeal hL hlb hx hAR.2.1 hAR.2.2.1 hAR.2.2.2⟩
    have hIy : ARBelow L.carrier AR y ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
        ARBelow_isIdeal hL hlb hy hAR.2.1 hAR.2.2.1 hAR.2.2.2⟩
    exact YELLOW_1.InclPoset_le.mpr ⟨hIx, hIy, th17 hL hx hy hAR.2.1 hxy⟩
  · rw [hsp.2 x hx]; exact th12 hx hAR.1

/-- WAYBEL_4:19: IdsMap L ∈ (MonSet L).carrier. -/
theorem th19 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) :
    YELLOW_2.IdsMap L ∈ (MonSet L).carrier := by
  have hP := hL.2
  have hfun := YELLOW_2.IdsMap_isFunctionOf hP
  refine mem_MonSet_carrier.mpr ⟨hfun, ?_, fun x hx => ?_⟩
  · intro x y hx hy hxy
    rw [YELLOW_2.IdsMap_apply hLne hP hx, YELLOW_2.IdsMap_apply hLne hP hy]
    have hd1 := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
    have hd2 := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hy
    have hIx : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
        ⟨WAYBEL_0.downarrow_sub L _, hd1.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd1.2⟩⟩
    have hIy : WAYBEL_0.downarrowPt L y ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
        ⟨WAYBEL_0.downarrow_sub L _, hd2.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd2.2⟩⟩
    exact YELLOW_1.InclPoset_le.mpr ⟨hIx, hIy, WAYBEL_0.th21 hP.2.1 hx hy hxy⟩
  · rw [YELLOW_2.IdsMap_apply hLne hP hx]

/-- WAYBEL_4:20: AR is auxiliary → AR-below ≤ IdsMap L (pointwise). -/
theorem th20 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hlb : YELLOW_0.isLowerBounded L)
    {AR : TarskiSet.{u}} (hAR : isAuxiliary L AR) :
    YELLOW_2.funcLe L.carrier (InclPoset (WAYBEL_0.Ids L)) (ARBelowMap L AR) (YELLOW_2.IdsMap L) := by
  have hP := hL.2
  have hsp := ARBelowMap_spec hL hlb hAR.2.1 hAR.2.2.1 hAR.2.2.2
  intro x hx
  have hIx : ARBelow L.carrier AR x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
      ARBelow_isIdeal hL hlb hx hAR.2.1 hAR.2.2.1 hAR.2.2.2⟩
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
  have hDx : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
      ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩⟩
  refine ⟨ARBelow L.carrier AR x, WAYBEL_0.downarrowPt L x, hIx, hDx,
    (hsp.2 x hx).symm, (YELLOW_2.IdsMap_apply hLne hP hx).symm,
    YELLOW_1.InclPoset_le.mpr ⟨hIx, hDx, th12 hx hAR.1⟩⟩

/-- WAYBEL_4:21: In a lower-bounded poset, Bottom L ∈ I for every Ideal I. -/
theorem th21 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hlb : YELLOW_0.isLowerBounded L)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal L I) :
    YELLOW_0.Bottom L ∈ I := by
  obtain ⟨x, hxI⟩ := XBOOLE_0.th7 hI.2.1
  have hxL := hI.1 x hxI
  have hbot := Bottom_mem hlb hP.2.2
  exact hI.2.2.1 x (YELLOW_0.Bottom L) hxL hbot hxI (YELLOW_0.th44 hlb hP.2.2 hxL)

/-- WAYBEL_4:22: In an upper-bounded poset, Top L ∈ F for every Filter F. -/
theorem th22 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hub : YELLOW_0.isUpperBounded L)
    {F : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F) :
    YELLOW_0.Top L ∈ F := by
  obtain ⟨x, hxF⟩ := XBOOLE_0.th7 hF.2.1
  have hxL := hF.1 x hxF
  have htop := Top_mem hub hP.2.2
  exact hF.2.2.1 x (YELLOW_0.Top L) hxL htop hxF (YELLOW_0.th45 hub hP.2.2 hxL)

/-- WAYBEL_4:23: In a lower-bounded poset, downarrow (Bottom L) = {Bottom L}. -/
theorem th23 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hlb : YELLOW_0.isLowerBounded L) :
    WAYBEL_0.downarrowPt L (YELLOW_0.Bottom L) = TARSKI.singleton (YELLOW_0.Bottom L) := by
  have hbot := Bottom_mem hlb hP.2.2
  apply TARSKI.extensionality; intro x; rw [TARSKI.def1]; constructor
  · intro hx
    have hxL := WAYBEL_0.downarrow_sub L _ x hx
    exact hP.2.2 x _ hxL hbot ((WAYBEL_0.th17 hbot hxL).mp hx) (YELLOW_0.th44 hlb hP.2.2 hxL)
  · rintro rfl; exact (WAYBEL_0.th17 hbot hbot).mpr (hP.1 _ hbot)

/-- WAYBEL_4:24: In an upper-bounded poset, uparrow (Top L) = {Top L}. -/
theorem th24 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hub : YELLOW_0.isUpperBounded L) :
    WAYBEL_0.uparrowPt L (YELLOW_0.Top L) = TARSKI.singleton (YELLOW_0.Top L) := by
  have htop := Top_mem hub hP.2.2
  apply TARSKI.extensionality; intro x; rw [TARSKI.def1]; constructor
  · intro hx
    have hxL := WAYBEL_0.uparrow_sub L _ x hx
    exact hP.2.2 x _ hxL htop (YELLOW_0.th45 hub hP.2.2 hxL) ((WAYBEL_0.th18 htop hxL).mp hx)
  · rintro rfl; exact (WAYBEL_0.th18 htop htop).mpr (hP.1 _ htop)

/-- WAYBEL_4:25: L.carrier --> {Bottom L} is a Function of L, InclPoset (Ids L). -/
theorem th25 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hlb : YELLOW_0.isLowerBounded L) :
    FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo L.carrier (TARSKI.singleton (YELLOW_0.Bottom L)))
      L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier := by
  have hbot := Bottom_mem hlb hP.2.2
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hbot
  have hI : TARSKI.singleton (YELLOW_0.Bottom L) ∈ WAYBEL_0.Ids L := by
    rw [← th23 hP hlb]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
      ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩⟩
  have hf := FUNCOP_1.mapsTo_isFunction L.carrier (TARSKI.singleton (YELLOW_0.Bottom L))
  have hrng : RELAT_1.rng (FUNCOP_1.mapsTo L.carrier (TARSKI.singleton (YELLOW_0.Bottom L))) ⊆ WAYBEL_0.Ids L := by
    intro y hy
    obtain ⟨x, hp⟩ := (RELAT_1.rng_iff _ y).mp hy
    have hxd : x ∈ L.carrier := (FUNCOP_1.th13 L.carrier _).1 ▸ (RELAT_1.dom_iff _ x).mpr ⟨y, hp⟩
    have hyval : y = TARSKI.singleton (YELLOW_0.Bottom L) := by
      have := ((FUNCT_1.th1 hf.2).mp hp).2
      rw [FUNCOP_1.th7 hxd] at this; exact this
    exact hyval ▸ hI
  have := FUNCT_2.th2 hf hrng
  rwa [(FUNCOP_1.th13 L.carrier _).1] at this

/-- WAYBEL_4:26: L.carrier --> {Bottom L} ∈ (MonSet L).carrier. -/
theorem th26 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hlb : YELLOW_0.isLowerBounded L) :
    FUNCOP_1.mapsTo L.carrier (TARSKI.singleton (YELLOW_0.Bottom L)) ∈ (MonSet L).carrier := by
  have hbot := Bottom_mem hlb hP.2.2
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hbot
  have hI : TARSKI.singleton (YELLOW_0.Bottom L) ∈ WAYBEL_0.Ids L := by
    rw [← th23 hP hlb]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
      ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩⟩
  refine mem_MonSet_carrier.mpr ⟨th25 hP hlb, ?_, fun x hx => ?_⟩
  · intro x y hx hy _
    rw [FUNCOP_1.th7 hx, FUNCOP_1.th7 hy]
    exact YELLOW_1.InclPoset_le.mpr ⟨hI, hI, fun _ h => h⟩
  · rw [FUNCOP_1.th7 hx]
    intro a ha
    rw [(TARSKI.def1 _ a).mp ha]
    exact (WAYBEL_0.th17 hx hbot).mpr (YELLOW_0.th44 hlb hP.2.2 hx)

/-- WAYBEL_4:27: [L.carrier --> {Bottom L}, AR-below] ∈ (MonSet L).InternalRel. -/
theorem th27 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {AR : TarskiSet.{u}} (hAR : isAuxiliary L AR) :
    FUNCOP_1.mapsTo L.carrier (TARSKI.singleton (YELLOW_0.Bottom L)) ≤[MonSet L] ARBelowMap L AR := by
  have hP := hL.2
  have hbot := Bottom_mem hlb hP.2.2
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hbot
  have hI : TARSKI.singleton (YELLOW_0.Bottom L) ∈ WAYBEL_0.Ids L := by
    rw [← th23 hP hlb]
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
      ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩⟩
  have hsp := ARBelowMap_spec hL hlb hAR.2.1 hAR.2.2.1 hAR.2.2.2
  refine MonSet_le_iff.mpr ⟨th26 hP hlb, th18 hL hlb hAR, fun x hx => ?_⟩
  have hIx : ARBelow L.carrier AR x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
      ARBelow_isIdeal hL hlb hx hAR.2.1 hAR.2.2.1 hAR.2.2.2⟩
  refine ⟨TARSKI.singleton (YELLOW_0.Bottom L), ARBelow L.carrier AR x, hI, hIx,
    (FUNCOP_1.th7 hx).symm, (hsp.2 x hx).symm, YELLOW_1.InclPoset_le.mpr ⟨hI, hIx, fun a ha => ?_⟩⟩
  rw [(TARSKI.def1 _ a).mp ha]
  exact mem_ARBelow.mpr ⟨hbot, hAR.2.2.2.2 x hx⟩

/-- WAYBEL_4:def 14: Rel2Map L : InclPoset (Aux L) → MonSet L, AR ↦ AR-below. -/
noncomputable def Rel2Map (L : RelStr.{u}) : TarskiSet.{u} :=
  WAYBEL_2.mkFunc (InclPoset (Aux L)).carrier (MonSet L).carrier (fun AR => ARBelowMap L AR)

theorem Rel2Map_spec {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    FUNCT_2.isFunctionOf (Rel2Map L) (InclPoset (Aux L)).carrier (MonSet L).carrier ∧
      ∀ AR, isAuxiliary L AR → FUNCT_1.apply (Rel2Map L) AR = ARBelowMap L AR := by
  have hmem : ∀ AR, AR ∈ (InclPoset (Aux L)).carrier → ARBelowMap L AR ∈ (MonSet L).carrier :=
    fun AR hAR => th18 hL hlb (def8.mp hAR)
  exact ⟨WAYBEL_2.mkFunc_isFunctionOf hmem, fun AR hAR => WAYBEL_2.mkFunc_apply hmem (def8.mpr hAR)⟩

/-- WAYBEL_4:29: R1 ⊆ R2 → R1-below x ⊆ R2-below x. -/
theorem th29 {L : RelStr.{u}} {R1 R2 x : TarskiSet.{u}} (hsub : R1 ⊆ R2) :
    ARBelow L.carrier R1 x ⊆ ARBelow L.carrier R2 x := fun y hy => by
  have ⟨hyL, hyx⟩ := mem_ARBelow.mp hy
  exact mem_ARBelow.mpr ⟨hyL, hsub _ hyx⟩

/-- WAYBEL_4:28: R1 ⊆ R2 → R1-below ≤ R2-below (pointwise). -/
theorem th28 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {R1 R2 : TarskiSet.{u}}
    (h1 : isAuxiliary L R1) (h2 : isAuxiliary L R2) (hsub : R1 ⊆ R2) :
    YELLOW_2.funcLe L.carrier (InclPoset (WAYBEL_0.Ids L)) (ARBelowMap L R1) (ARBelowMap L R2) := by
  have hs1 := ARBelowMap_spec hL hlb h1.2.1 h1.2.2.1 h1.2.2.2
  have hs2 := ARBelowMap_spec hL hlb h2.2.1 h2.2.2.1 h2.2.2.2
  intro x hx
  have hI1 : ARBelow L.carrier R1 x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
      ARBelow_isIdeal hL hlb hx h1.2.1 h1.2.2.1 h1.2.2.2⟩
  have hI2 : ARBelow L.carrier R2 x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
      ARBelow_isIdeal hL hlb hx h2.2.1 h2.2.2.1 h2.2.2.2⟩
  exact ⟨ARBelow L.carrier R1 x, ARBelow L.carrier R2 x, hI1, hI2,
    (hs1.2 x hx).symm, (hs2.2 x hx).symm, YELLOW_1.InclPoset_le.mpr ⟨hI1, hI2, th29 hsub⟩⟩

/-- Helper for Map2Rel: relation induced by s ∈ MonSet L. -/
noncomputable def mapToRel (L : RelStr.{u}) (s : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation
    (ZFMISC_1.product L.carrier L.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x ∈ FUNCT_1.apply s y))

theorem mem_mapToRel {L : RelStr.{u}} {s x y : TarskiSet.{u}} :
    TARSKI.pair x y ∈ mapToRel L s ↔ x ∈ L.carrier ∧ y ∈ L.carrier ∧ x ∈ FUNCT_1.apply s y := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation
    (ZFMISC_1.product L.carrier L.carrier)
    (fun p => ∃ x y, p = TARSKI.pair x y ∧ x ∈ FUNCT_1.apply s y)) (TARSKI.pair x y)
  unfold mapToRel; rw [hspec, ZFMISC_1.th87]
  constructor
  · rintro ⟨⟨hx, hy⟩, x', y', heq, hmem⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq; exact ⟨hx, hy, hmem⟩
  · rintro ⟨hx, hy, hmem⟩; exact ⟨⟨hx, hy⟩, x, y, rfl, hmem⟩

theorem mapToRel_isAuxiliary {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {s : TarskiSet.{u}} (hs : s ∈ (MonSet L).carrier) :
    isAuxiliary L (mapToRel L s) := by
  have hS := hL.1
  have hP := hL.2
  have ⟨hfun, hmon, hsub⟩ := mem_MonSet_carrier.mp hs
  have hrel : RELSET_1.isRelationOf (mapToRel L s) L.carrier L.carrier := fun p hp =>
    ((Classical.choose_spec (XBOOLE_0.sch_separation _ _) p).mp hp).1
  have hIne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_2.Ids_nonempty (fun h0 => not_mem_empty _ (h0 ▸ Bottom_mem hlb hP.2.2)) hP.1 hP.2.1
  have hIdeal : ∀ y, y ∈ L.carrier → WAYBEL_0.isIdeal L (FUNCT_1.apply s y) := fun y hy => by
    have hmem : FUNCT_1.apply s y ∈ WAYBEL_0.Ids L := by
      have hd : RELAT_1.dom s = L.carrier := hfun.2.1 hIne
      have hr := (FUNCT_1.def3 hfun.1.1.2).mpr ⟨y, hd.symm ▸ hy, rfl⟩
      obtain ⟨a, hp⟩ := (RELAT_1.rng_iff s _).mp hr
      exact (ZFMISC_1.th87.mp (hfun.1.2 _ hp)).2
    exact ((AXIOMS.sep_iff _ _ _).mp hmem).2
  refine ⟨⟨hrel, fun x y hx hy h => (WAYBEL_0.th17 hy hx).mp (hsub y hy x (mem_mapToRel.mp h).2.2)⟩,
    ⟨hrel, fun x y z u hx hy hz hu hux hxy hyz => by
      have hxsy := (mem_mapToRel.mp hxy).2.2
      have hsy_sz : FUNCT_1.apply s y ⊆ FUNCT_1.apply s z :=
        (YELLOW_1.InclPoset_le.mp (hmon y z hy hz hyz)).2.2
      have hxsz := hsy_sz x hxsy
      exact mem_mapToRel.mpr ⟨hu, hz, (hIdeal z hz).2.2.1 x u hx hu hxsz hux⟩⟩,
    ⟨hrel, fun x y z hx hy hz hxz hyz => by
      have hId := hIdeal z hz
      obtain ⟨w, hwL, hwz, hxw, hyw⟩ := hId.2.2.2 x y hx hy (mem_mapToRel.mp hxz).2.2 (mem_mapToRel.mp hyz).2.2
      have hj := LATTICE3.posetJoin_spec hS hx hy
      exact mem_mapToRel.mpr ⟨hj.1, hz, hId.2.2.1 w _ hwL hj.1 hwz (hj.2.2.2 w hwL hxw hyw)⟩⟩,
    ⟨hrel, fun x hx => mem_mapToRel.mpr ⟨Bottom_mem hlb hP.2.2, hx, th21 hP hlb (hIdeal x hx)⟩⟩⟩

/-- WAYBEL_4:def 15: Map2Rel L : MonSet L → InclPoset (Aux L), s ↦ { [x, y] | x ∈ s.y }. -/
noncomputable def Map2Rel (L : RelStr.{u}) : TarskiSet.{u} :=
  WAYBEL_2.mkFunc (MonSet L).carrier (InclPoset (Aux L)).carrier (fun s => mapToRel L s)

theorem Map2Rel_spec {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    FUNCT_2.isFunctionOf (Map2Rel L) (MonSet L).carrier (InclPoset (Aux L)).carrier ∧
      ∀ s, s ∈ (MonSet L).carrier → FUNCT_1.apply (Map2Rel L) s = mapToRel L s := by
  have hmem : ∀ s, s ∈ (MonSet L).carrier → mapToRel L s ∈ (InclPoset (Aux L)).carrier :=
    fun s hs => def8.mpr (mapToRel_isAuxiliary hL hlb hs)
  exact ⟨WAYBEL_2.mkFunc_isFunctionOf hmem, fun s hs => WAYBEL_2.mkFunc_apply hmem hs⟩

/-- WAYBEL_4:30: (Map2Rel L) ∘ (Rel2Map L) = id (Aux L). -/
theorem th30 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    RELAT_1.comp (Rel2Map L) (Map2Rel L) = RELAT_1.id (InclPoset (Aux L)).carrier := by
  have hr := Rel2Map_spec hL hlb
  have hm := Map2Rel_spec hL hlb
  have hMne : (MonSet L).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h := th26 hL.2 hlb; rw [h0] at h; exact not_mem_empty _ h
  have hAne := Aux_nonempty hL hlb
  have hfc := FUNCT_1.comp_isFunction hr.1.1.1 hm.1.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp (Rel2Map L) (Map2Rel L)) = Aux L := by
    apply TARSKI.extensionality; intro R; constructor
    · intro hR
      obtain ⟨z, hp⟩ := (RELAT_1.dom_iff _ R).mp hR
      obtain ⟨s, hp1, _⟩ := (RELAT_1.def8 _ _ R z).mp hp
      have hdom' : RELAT_1.dom (Rel2Map L) = Aux L := hr.1.2.1 hMne
      exact hdom' ▸ (RELAT_1.dom_iff (Rel2Map L) R).mpr ⟨s, hp1⟩
    · intro hR
      have hAR := def8.mp hR
      have hp1 : TARSKI.pair R (ARBelowMap L R) ∈ Rel2Map L := by
        rw [← hr.2 R hAR]; exact (FUNCT_1.th1 hr.1.1.1.2).mpr ⟨(hr.1.2.1 hMne).symm ▸ hR, rfl⟩
      have hsM : ARBelowMap L R ∈ (MonSet L).carrier := th18 hL hlb hAR
      have hp2 : TARSKI.pair (ARBelowMap L R) (mapToRel L (ARBelowMap L R)) ∈ Map2Rel L := by
        rw [← hm.2 _ hsM]; exact (FUNCT_1.th1 hm.1.1.1.2).mpr ⟨(hm.1.2.1 hAne).symm ▸ hsM, rfl⟩
      exact (RELAT_1.dom_iff _ R).mpr ⟨_, (RELAT_1.def8 _ _ R _).mpr ⟨_, hp1, hp2⟩⟩
  apply FUNCT_1.th2 hfc (FUNCT_1.id_isFunction (Aux L)) (hdom.trans (RELAT_1.id_dom (Aux L)).symm)
  intro R hRdom
  have hR : R ∈ Aux L := hdom ▸ hRdom
  have hAR := def8.mp hR
  have hsM : ARBelowMap L R ∈ (MonSet L).carrier := th18 hL hlb hAR
  have hval : FUNCT_1.apply (RELAT_1.comp (Rel2Map L) (Map2Rel L)) R = mapToRel L (ARBelowMap L R) := by
    have hp1 : TARSKI.pair R (ARBelowMap L R) ∈ Rel2Map L := by
      rw [← hr.2 R hAR]; exact (FUNCT_1.th1 hr.1.1.1.2).mpr ⟨(hr.1.2.1 hMne).symm ▸ hR, rfl⟩
    have hp2 : TARSKI.pair (ARBelowMap L R) (mapToRel L (ARBelowMap L R)) ∈ Map2Rel L := by
      rw [← hm.2 _ hsM]; exact (FUNCT_1.th1 hm.1.1.1.2).mpr ⟨(hm.1.2.1 hAne).symm ▸ hsM, rfl⟩
    exact (((FUNCT_1.th1 hfc.2).mp ((RELAT_1.def8 _ _ R _).mpr ⟨_, hp1, hp2⟩)).2).symm
  have hid : FUNCT_1.apply (RELAT_1.id (Aux L)) R = R :=
    (((FUNCT_1.th1 (FUNCT_1.id_isFunction (Aux L)).2).mp ((RELAT_1.def10 (Aux L) R R).mpr ⟨hR, rfl⟩)).2).symm
  rw [hval, hid]
  have hsp := ARBelowMap_spec hL hlb hAR.2.1 hAR.2.2.1 hAR.2.2.2
  apply TARSKI.extensionality; intro p; constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := relOf_isRelation (mapToRel_isAuxiliary hL hlb hsM).1.1 p hp
    have ⟨_, hy, hmem⟩ := mem_mapToRel.mp hp
    rw [hsp.2 y hy] at hmem
    exact (mem_ARBelow.mp hmem).2
  · intro hp
    obtain ⟨x, y, rfl⟩ := relOf_isRelation hAR.1.1 p hp
    have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (hAR.1.1 _ hp)
    refine mem_mapToRel.mpr ⟨hx, hy, ?_⟩
    rw [hsp.2 y hy]; exact mem_ARBelow.mpr ⟨hx, hp⟩

/-- WAYBEL_4:31: (Rel2Map L) ∘ (Map2Rel L) = id (MonSet L). -/
theorem th31 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    RELAT_1.comp (Map2Rel L) (Rel2Map L) = RELAT_1.id (MonSet L).carrier := by
  have hr := Rel2Map_spec hL hlb
  have hm := Map2Rel_spec hL hlb
  have hMne : (MonSet L).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h := th26 hL.2 hlb; rw [h0] at h; exact not_mem_empty _ h
  have hAne := Aux_nonempty hL hlb
  have hIne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_2.Ids_nonempty (fun h0 => not_mem_empty _ (h0 ▸ Bottom_mem hlb hL.2.2.2)) hL.2.1 hL.2.2.1
  have hfc := FUNCT_1.comp_isFunction hm.1.1.1 hr.1.1.1
  have hdom : RELAT_1.dom (RELAT_1.comp (Map2Rel L) (Rel2Map L)) = (MonSet L).carrier := by
    apply TARSKI.extensionality; intro s; constructor
    · intro hs
      obtain ⟨z, hp⟩ := (RELAT_1.dom_iff _ s).mp hs
      obtain ⟨R, hp1, _⟩ := (RELAT_1.def8 _ _ s z).mp hp
      exact (hm.1.2.1 hAne) ▸ (RELAT_1.dom_iff _ s).mpr ⟨R, hp1⟩
    · intro hs
      have hAR := mapToRel_isAuxiliary hL hlb hs
      have hp1 : TARSKI.pair s (mapToRel L s) ∈ Map2Rel L := by
        rw [← hm.2 s hs]; exact (FUNCT_1.th1 hm.1.1.1.2).mpr ⟨(hm.1.2.1 hAne).symm ▸ hs, rfl⟩
      have hp2 : TARSKI.pair (mapToRel L s) (ARBelowMap L (mapToRel L s)) ∈ Rel2Map L := by
        rw [← hr.2 _ hAR]; exact (FUNCT_1.th1 hr.1.1.1.2).mpr ⟨(hr.1.2.1 hMne).symm ▸ def8.mpr hAR, rfl⟩
      exact (RELAT_1.dom_iff _ s).mpr ⟨_, (RELAT_1.def8 _ _ s _).mpr ⟨_, hp1, hp2⟩⟩
  apply FUNCT_1.th2 hfc (FUNCT_1.id_isFunction (MonSet L).carrier)
    (hdom.trans (RELAT_1.id_dom (MonSet L).carrier).symm)
  intro s hsdom
  have hs : s ∈ (MonSet L).carrier := hdom ▸ hsdom
  have hAR := mapToRel_isAuxiliary hL hlb hs
  have hval : FUNCT_1.apply (RELAT_1.comp (Map2Rel L) (Rel2Map L)) s = ARBelowMap L (mapToRel L s) := by
    have hp1 : TARSKI.pair s (mapToRel L s) ∈ Map2Rel L := by
      rw [← hm.2 s hs]; exact (FUNCT_1.th1 hm.1.1.1.2).mpr ⟨(hm.1.2.1 hAne).symm ▸ hs, rfl⟩
    have hp2 : TARSKI.pair (mapToRel L s) (ARBelowMap L (mapToRel L s)) ∈ Rel2Map L := by
      rw [← hr.2 _ hAR]; exact (FUNCT_1.th1 hr.1.1.1.2).mpr ⟨(hr.1.2.1 hMne).symm ▸ def8.mpr hAR, rfl⟩
    exact (((FUNCT_1.th1 hfc.2).mp ((RELAT_1.def8 _ _ s _).mpr ⟨_, hp1, hp2⟩)).2).symm
  have hid : FUNCT_1.apply (RELAT_1.id (MonSet L).carrier) s = s :=
    (((FUNCT_1.th1 (FUNCT_1.id_isFunction _).2).mp ((RELAT_1.def10 _ s s).mpr ⟨hs, rfl⟩)).2).symm
  rw [hval, hid]
  have hsp := ARBelowMap_spec hL hlb hAR.2.1 hAR.2.2.1 hAR.2.2.2
  have ⟨hfun, _, hsub⟩ := mem_MonSet_carrier.mp hs
  apply FUNCT_1.th2 hsp.1.1.1 hfun.1.1 ((hsp.1.2.1 hIne).trans (hfun.2.1 hIne).symm)
  intro y hy
  have hyL : y ∈ L.carrier := (hsp.1.2.1 hIne) ▸ hy
  rw [hsp.2 y hyL]
  apply TARSKI.extensionality; intro x; rw [mem_ARBelow, mem_mapToRel]; constructor
  · exact fun ⟨_, _, _, h⟩ => h
  · intro h
    have hxL : x ∈ L.carrier := WAYBEL_0.downarrow_sub L _ x (hsub y hyL x h)
    exact ⟨hxL, hxL, hyL, h⟩

/-- WAYBEL_4:33: Rel2Map L is an order isomorphism InclPoset (Aux L) ≅ MonSet L. -/
theorem th33 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    WAYBEL_0.isIsomorphic (InclPoset (Aux L)) (MonSet L) (Rel2Map L) := by
  have hr := Rel2Map_spec hL hlb
  have hm := Map2Rel_spec hL hlb
  have hAne := Aux_nonempty hL hlb
  have hMne : (MonSet L).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h := th26 hL.2 hlb; rw [h0] at h; exact not_mem_empty _ h
  have hoto : FUNCT_1.isOneToOne (Rel2Map L) := by
    intro R1 R2 h1 h2 heq
    have hR1 : R1 ∈ (InclPoset (Aux L)).carrier := (hr.1.2.1 hMne) ▸ h1
    have hR2 : R2 ∈ (InclPoset (Aux L)).carrier := (hr.1.2.1 hMne) ▸ h2
    have hAR1 := def8.mp hR1
    have hAR2 := def8.mp hR2
    rw [hr.2 R1 hAR1, hr.2 R2 hAR2] at heq
    have hsp1 := ARBelowMap_spec hL hlb hAR1.2.1 hAR1.2.2.1 hAR1.2.2.2
    have hsp2 := ARBelowMap_spec hL hlb hAR2.2.1 hAR2.2.2.1 hAR2.2.2.2
    apply TARSKI.extensionality; intro p; constructor
    · intro hp
      obtain ⟨x, y, rfl⟩ := relOf_isRelation hAR1.1.1 p hp
      have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (hAR1.1.1 _ hp)
      have hx1 : x ∈ FUNCT_1.apply (ARBelowMap L R1) y := by rw [hsp1.2 y hy]; exact mem_ARBelow.mpr ⟨hx, hp⟩
      rw [heq, hsp2.2 y hy] at hx1; exact (mem_ARBelow.mp hx1).2
    · intro hp
      obtain ⟨x, y, rfl⟩ := relOf_isRelation hAR2.1.1 p hp
      have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (hAR2.1.1 _ hp)
      have hx2 : x ∈ FUNCT_1.apply (ARBelowMap L R2) y := by rw [hsp2.2 y hy]; exact mem_ARBelow.mpr ⟨hx, hp⟩
      rw [← heq, hsp1.2 y hy] at hx2; exact (mem_ARBelow.mp hx2).2
  have hrng : RELAT_1.rng (Rel2Map L) = (MonSet L).carrier := by
    apply TARSKI.extensionality; intro s; constructor
    · intro hs
      obtain ⟨R, hp⟩ := (RELAT_1.rng_iff _ s).mp hs
      exact (ZFMISC_1.th87.mp (hr.1.1.2 _ hp)).2
    · intro hs
      have hAR := mapToRel_isAuxiliary hL hlb hs
      have h31 := th31 hL hlb
      have hfc := FUNCT_1.comp_isFunction hm.1.1.1 hr.1.1.1
      have hp1 : TARSKI.pair s (mapToRel L s) ∈ Map2Rel L := by
        rw [← hm.2 s hs]; exact (FUNCT_1.th1 hm.1.1.1.2).mpr ⟨(hm.1.2.1 hAne).symm ▸ hs, rfl⟩
      have hp2 : TARSKI.pair (mapToRel L s) (FUNCT_1.apply (Rel2Map L) (mapToRel L s)) ∈ Rel2Map L :=
        (FUNCT_1.th1 hr.1.1.1.2).mpr ⟨(hr.1.2.1 hMne).symm ▸ def8.mpr hAR, rfl⟩
      have hpc : TARSKI.pair s (FUNCT_1.apply (Rel2Map L) (mapToRel L s)) ∈ RELAT_1.id (MonSet L).carrier :=
        h31 ▸ (RELAT_1.def8 _ _ s _).mpr ⟨_, hp1, hp2⟩
      have heq : s = FUNCT_1.apply (Rel2Map L) (mapToRel L s) := ((RELAT_1.def10 _ s _).mp hpc).2
      exact (FUNCT_1.def3 hr.1.1.1.2).mpr ⟨mapToRel L s, (hr.1.2.1 hMne).symm ▸ def8.mpr hAR, heq⟩
  have hAne' : ¬ STRUCT_0.isEmpty (InclPoset (Aux L)).toOneSorted := hAne
  have hMne' : ¬ STRUCT_0.isEmpty (MonSet L).toOneSorted := hMne
  refine (WAYBEL_0.th66 hAne' hMne' hr.1).mpr ⟨hoto, hrng, fun R1 R2 hR1 hR2 => ?_⟩
  have hAR1 := def8.mp hR1
  have hAR2 := def8.mp hR2
  rw [hr.2 R1 hAR1, hr.2 R2 hAR2, YELLOW_1.InclPoset_le, MonSet_le_iff]
  constructor
  · rintro ⟨_, _, hsub⟩
    exact ⟨th18 hL hlb hAR1, th18 hL hlb hAR2, th28 hL hlb hAR1 hAR2 hsub⟩
  · rintro ⟨_, _, hfle⟩
    refine ⟨hR1, hR2, fun p hp => ?_⟩
    obtain ⟨x, y, rfl⟩ := relOf_isRelation hAR1.1.1 p hp
    have ⟨hx, hy⟩ := ZFMISC_1.th87.mp (hAR1.1.1 _ hp)
    obtain ⟨a, b, _, _, haeq, hbeq, hab⟩ := hfle y hy
    have hsp1 := ARBelowMap_spec hL hlb hAR1.2.1 hAR1.2.2.1 hAR1.2.2.2
    have hsp2 := ARBelowMap_spec hL hlb hAR2.2.1 hAR2.2.2.1 hAR2.2.2.2
    rw [hsp1.2 y hy] at haeq; rw [hsp2.2 y hy] at hbeq
    have hx1 : x ∈ a := haeq ▸ mem_ARBelow.mpr ⟨hx, hp⟩
    have hx2 : x ∈ b := (YELLOW_1.InclPoset_le.mp hab).2.2 x hx1
    exact (mem_ARBelow.mp (hbeq ▸ hx2)).2

/-- WAYBEL_4:32: (Rel2Map L)" = Map2Rel L. -/
theorem th32 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) :
    FUNCT_1.inv (Rel2Map L) = Map2Rel L := by
  have hr := Rel2Map_spec hL hlb
  have hm := Map2Rel_spec hL hlb
  have hAne := Aux_nonempty hL hlb
  have hMne : (MonSet L).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h := th26 hL.2 hlb; rw [h0] at h; exact not_mem_empty _ h
  have hAne' : ¬ STRUCT_0.isEmpty (InclPoset (Aux L)).toOneSorted := hAne
  have hMne' : ¬ STRUCT_0.isEmpty (MonSet L).toOneSorted := hMne
  have hiso := (WAYBEL_0.th66 hAne' hMne' hr.1).mp (th33 hL hlb)
  have hoto := hiso.1
  have hinvf := FUNCT_1.inv_isFunction hr.1.1.1 hoto
  have hdom_inv : RELAT_1.dom (FUNCT_1.inv (Rel2Map L)) = (MonSet L).carrier := by
    rw [← (FUNCT_1.th33 hoto).1, hiso.2.1]
  apply FUNCT_1.th2 hinvf hm.1.1.1 (hdom_inv.trans (hm.1.2.1 hAne).symm)
  intro s hsdom
  have hs : s ∈ (MonSet L).carrier := hdom_inv ▸ hsdom
  have hAR := mapToRel_isAuxiliary hL hlb hs
  have hp1 : TARSKI.pair s (mapToRel L s) ∈ Map2Rel L := by
    rw [← hm.2 s hs]; exact (FUNCT_1.th1 hm.1.1.1.2).mpr ⟨(hm.1.2.1 hAne).symm ▸ hs, rfl⟩
  have hp2 : TARSKI.pair (mapToRel L s) (FUNCT_1.apply (Rel2Map L) (mapToRel L s)) ∈ Rel2Map L :=
    (FUNCT_1.th1 hr.1.1.1.2).mpr ⟨(hr.1.2.1 hMne).symm ▸ def8.mpr hAR, rfl⟩
  have hpc : TARSKI.pair s (FUNCT_1.apply (Rel2Map L) (mapToRel L s)) ∈ RELAT_1.id (MonSet L).carrier :=
    (th31 hL hlb) ▸ (RELAT_1.def8 _ _ s _).mpr ⟨_, hp1, hp2⟩
  have heq : FUNCT_1.apply (Rel2Map L) (mapToRel L s) = s := (((RELAT_1.def10 _ s _).mp hpc).2).symm
  have hpR : TARSKI.pair (mapToRel L s) s ∈ Rel2Map L := by rwa [heq] at hp2
  have hpI : TARSKI.pair s (mapToRel L s) ∈ FUNCT_1.inv (Rel2Map L) := by
    rw [FUNCT_1.def5 hoto]; exact (RELAT_1.def7 _ _ _).mpr hpR
  rw [hm.2 s hs]
  exact (((FUNCT_1.th1 hinvf.2).mp hpI).2).symm


/-! ## DownMap, Approximating Relations, and Continuous Lattices (Def16–Def19, Th34–Th46) -/

private theorem exSupOf_of_upComplete {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hup : WAYBEL_0.isUpComplete L) {D : TarskiSet.{u}}
    (hDsub : D ⊆ L.carrier) (hDne : D ≠ (∅ : TarskiSet.{u})) (hDdir : WAYBEL_0.isDirected L D) :
    YELLOW_0.exSupOf D L := by
  obtain ⟨a, haL, hub, hl⟩ := hup D hDsub hDne hDdir
  exact ⟨a, haL, hub, hl, fun c hc hcb hcl => ha c a hc haL (hcl a haL hub) (hl c hc hcb)⟩

/-- WAYBEL_4:34: meet { I ∈ Ids L | x ≤ sup I } = waybelow x in a complete lattice. -/
theorem th34 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    SETFAM_1.meet (Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
      (fun I => x ≤[L] YELLOW_0.sup I L))) = WAYBEL_3.waybelow L x := by
  have hP := hL.2.2
  let F := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
    (fun I => x ≤[L] YELLOW_0.sup I L))
  have hF : ∀ I, I ∈ F ↔ I ∈ WAYBEL_0.Ids L ∧ x ≤[L] YELLOW_0.sup I L :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
  have hDxI : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
      ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩⟩
  have hsupDx : YELLOW_0.sup (WAYBEL_0.downarrowPt L x) L = x := by
    have hex := (YELLOW_0.th17 hC hP.2.2 (WAYBEL_0.downarrowPt L x)).1
    have hspec := YELLOW_0.def9 hex
    have hle1 : YELLOW_0.sup (WAYBEL_0.downarrowPt L x) L ≤[L] x :=
      hspec.2.2.1 x hx fun y hyL hyD => (WAYBEL_0.th17 hx hyL).mp hyD
    have hle2 : x ≤[L] YELLOW_0.sup (WAYBEL_0.downarrowPt L x) L :=
      hspec.2.1 x hx ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx))
    exact hP.2.2 _ _ hspec.1 hx hle1 hle2
  have hDxF : WAYBEL_0.downarrowPt L x ∈ F := (hF _).mpr ⟨hDxI, by rw [hsupDx]; exact hP.1 x hx⟩
  have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hDxF; exact not_mem_empty _ hDxF
  apply TARSKI.extensionality; intro y; rw [SETFAM_1.def1 hFne]; constructor
  · intro hy
    have hyD : y ∈ WAYBEL_0.downarrowPt L x := hy _ hDxF
    have hyL : y ∈ L.carrier := WAYBEL_0.downarrow_sub L _ y hyD
    refine (WAYBEL_3.th7 hyL).mpr fun D hDsub hDne hDdir hxD => ?_
    have hDdir' : WAYBEL_0.isDirected L (WAYBEL_0.downarrow L D) := by
      intro a b haL hbL haD hbD
      obtain ⟨d1, hd1L, had1, hd1D⟩ := (WAYBEL_0.def15 haL).mp haD
      obtain ⟨d2, hd2L, hbd2, hd2D⟩ := (WAYBEL_0.def15 hbL).mp hbD
      obtain ⟨d3, hd3L, hd3D, hd13, hd23⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
      exact ⟨d3, hd3L, (WAYBEL_0.th16 hP.1 hDsub).1 d3 hd3D,
        hP.2.1 a d1 d3 haL hd1L hd3L had1 hd13, hP.2.1 b d2 d3 hbL hd2L hd3L hbd2 hd23⟩
    have hIdD : WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L D) :=
      ⟨WAYBEL_0.downarrow_sub L D,
       WAYBEL_0.downarrow_nonempty hP.1 hDsub hDne,
       WAYBEL_0.downarrow_isLower hP.2.1 D,
       hDdir'⟩
    have hDmemI : WAYBEL_0.downarrow L D ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L D), hIdD⟩
    have hsup_eq : YELLOW_0.sup (WAYBEL_0.downarrow L D) L = YELLOW_0.sup D L := by
      have hex1 := (YELLOW_0.th17 hC hP.2.2 (WAYBEL_0.downarrow L D)).1
      have hex2 := (YELLOW_0.th17 hC hP.2.2 D).1
      have hs1 := YELLOW_0.def9 hex1
      have hs2 := YELLOW_0.def9 hex2
      refine hP.2.2 _ _ hs1.1 hs2.1 ?_ ?_
      · refine hs1.2.2.1 _ hs2.1 fun a haL haD => ?_
        obtain ⟨d, hdL, had, hdD⟩ := (WAYBEL_0.def15 haL).mp haD
        exact hP.2.1 a d _ haL hdL hs2.1 had (hs2.2.1 d hdL hdD)
      · exact hs2.2.2.1 _ hs1.1 fun d hdL hdD =>
          hs1.2.1 d hdL ((WAYBEL_0.th16 hP.1 hDsub).1 d hdD)
    have hDF : WAYBEL_0.downarrow L D ∈ F := (hF _).mpr ⟨hDmemI, hsup_eq.symm ▸ hxD⟩
    obtain ⟨d, hdL, hyd, hdD⟩ := (WAYBEL_0.def15 hyL).mp (hy _ hDF)
    exact ⟨d, hdL, hdD, hyd⟩
  · intro hy I hIF
    have ⟨hII, hxI⟩ := (hF I).mp hIF
    have hId : WAYBEL_0.isIdeal L I := ((AXIOMS.sep_iff _ _ _).mp hII).2
    have hyL : y ∈ L.carrier := WAYBEL_3.waybelow_sub L x y hy
    obtain ⟨d, hdL, hdI, hyd⟩ := ((WAYBEL_3.th7 hyL).mp hy) I hId.1 hId.2.1 hId.2.2.2 hxI
    exact hId.2.2.1 d y hdL hyL hdI hyd

/-- WAYBEL_4:def 16: DownMap I : L → InclPoset (Ids L), x ↦ (downarrow x ∩ I) if x ≤ sup I else downarrow x. -/
noncomputable def DownMap (L I : TarskiSet.{u}) (R : RelStr.{u}) : TarskiSet.{u} :=
  open Classical in
  WAYBEL_2.mkFunc L (InclPoset (WAYBEL_0.Ids R)).carrier
    (fun x => if x ≤[R] YELLOW_0.sup I R then WAYBEL_0.downarrowPt R x ∩ I else WAYBEL_0.downarrowPt R x)

theorem DownMap_spec {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal L I) :
    FUNCT_2.isFunctionOf (DownMap L.carrier I L) L.carrier (InclPoset (WAYBEL_0.Ids L)).carrier ∧
      ∀ x, x ∈ L.carrier →
        (x ≤[L] YELLOW_0.sup I L → FUNCT_1.apply (DownMap L.carrier I L) x = WAYBEL_0.downarrowPt L x ∩ I) ∧
        (¬ x ≤[L] YELLOW_0.sup I L → FUNCT_1.apply (DownMap L.carrier I L) x = WAYBEL_0.downarrowPt L x) := by
  have hP := hS.2
  open Classical in
  have hmem : ∀ x, x ∈ L.carrier →
      (if x ≤[L] YELLOW_0.sup I L then WAYBEL_0.downarrowPt L x ∩ I else WAYBEL_0.downarrowPt L x) ∈
        (InclPoset (WAYBEL_0.Ids L)).carrier := fun x hx => by
    have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
    have hDxId : WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L x) :=
      ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩
    by_cases hle : x ≤[L] YELLOW_0.sup I L
    · rw [ite_eq_left hle]
      have hInt : WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L x ∩ I) :=
        YELLOW_2.th40 hS.1 hP hDxId hI
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr hInt.1, hInt⟩
    · rw [ite_eq_right hle]
      exact (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr hDxId.1, hDxId⟩
  open Classical in
  refine ⟨WAYBEL_2.mkFunc_isFunctionOf hmem, fun x hx => ?_⟩
  unfold DownMap
  rw [WAYBEL_2.mkFunc_apply hmem hx]
  exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- WAYBEL_4:35: DownMap I ∈ (MonSet L).carrier for a Semilattice L and Ideal I. -/
theorem th35 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal L I) :
    DownMap L.carrier I L ∈ (MonSet L).carrier := by
  have hP := hS.2
  have hsp := DownMap_spec hS hI
  have hIne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_2.Ids_nonempty (fun h0 => by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hI.2.1
      exact not_mem_empty a (h0 ▸ hI.1 a ha)) hP.1 hP.2.1
  have hval_mem : ∀ x, x ∈ L.carrier → FUNCT_1.apply (DownMap L.carrier I L) x ∈ WAYBEL_0.Ids L := fun x hx => by
    have hd := hsp.1.2.1 hIne
    have hr := (FUNCT_1.def3 hsp.1.1.1.2).mpr ⟨x, hd.symm ▸ hx, rfl⟩
    obtain ⟨a, hp⟩ := (RELAT_1.rng_iff _ _).mp hr
    exact (ZFMISC_1.th87.mp (hsp.1.1.2 _ hp)).2
  refine mem_MonSet_carrier.mpr ⟨hsp.1, ?_, fun x hx => ?_⟩
  · intro x y hx hy hxy
    refine YELLOW_1.InclPoset_le.mpr ⟨hval_mem x hx, hval_mem y hy, ?_⟩
    by_cases hyI : y ≤[L] YELLOW_0.sup I L
    · have hsupL : YELLOW_0.sup I L ∈ L.carrier := (ZFMISC_1.th87.mp (L.internalRel_rel _ hyI)).2
      have hxI : x ≤[L] YELLOW_0.sup I L := hP.2.1 x y _ hx hy hsupL hxy hyI
      rw [(hsp.2 x hx).1 hxI, (hsp.2 y hy).1 hyI]
      intro a ha
      have ⟨ha1, ha2⟩ := (XBOOLE_0.def4 _ _ a).mp ha
      exact (XBOOLE_0.def4 _ _ a).mpr ⟨WAYBEL_0.th21 hP.2.1 hx hy hxy a ha1, ha2⟩
    · rw [(hsp.2 y hy).2 hyI]
      by_cases hxI : x ≤[L] YELLOW_0.sup I L
      · rw [(hsp.2 x hx).1 hxI]
        intro a ha
        exact WAYBEL_0.th21 hP.2.1 hx hy hxy a ((XBOOLE_0.def4 _ _ a).mp ha).1
      · rw [(hsp.2 x hx).2 hxI]
        exact WAYBEL_0.th21 hP.2.1 hx hy hxy
  · by_cases hxI : x ≤[L] YELLOW_0.sup I L
    · rw [(hsp.2 x hx).1 hxI]; intro a ha; exact ((XBOOLE_0.def4 _ _ a).mp ha).1
    · rw [(hsp.2 x hx).2 hxI]

/-- WAYBEL_4:36: {x} "/" D = (downarrow x) ∩ D for a lower subset D of a with_infima antisymmetric reflexive RelStr. -/
theorem th36 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) (hr : ORDERS_2.isReflexive L)
    (ha : ORDERS_2.isAntisymmetric L) {x D : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hDsub : D ⊆ L.carrier) (hDlow : WAYBEL_0.isLower L D) :
    YELLOW_4.subsetMeet L (TARSKI.singleton x) D = WAYBEL_0.downarrowPt L x ∩ D := by
  apply TARSKI.extensionality; intro a; rw [XBOOLE_0.def4]; constructor
  · intro h
    obtain ⟨x', y, hx'L, hyL, hx'S, hyD, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hI).mp h
    rw [(TARSKI.def1 x x').mp hx'S]
    have hm := LATTICE3.posetMeet_spec hI hx hyL
    exact ⟨(WAYBEL_0.th17 hx hm.1).mpr hm.2.1, hDlow y _ hyL hm.1 hyD hm.2.2.1⟩
  · rintro ⟨haDx, haD⟩
    have haL : a ∈ L.carrier := hDsub a haD
    have hax : a ≤[L] x := (WAYBEL_0.th17 hx haL).mp haDx
    have hmeet : LATTICE3.posetMeet L x a = a := by
      have hm := LATTICE3.posetMeet_spec hI hx haL
      exact ha _ _ hm.1 haL hm.2.2.1 (hm.2.2.2 a haL hax (hr a haL))
    exact (YELLOW_4.mem_subsetMeet_iff hI).mpr
      ⟨x, a, hx, haL, (TARSKI.def1 x x).mpr rfl, haD, hmeet.symm⟩

/-- WAYBEL_4:def 17: AR is approximating (as a Relation of L): ∀ x ∈ L, x = sup (AR-below x). -/
def isApproximatingRel (L : RelStr.{u}) (AR : TarskiSet.{u}) : Prop :=
  RELSET_1.isRelationOf AR L.carrier L.carrier ∧
    ∀ x, x ∈ L.carrier → x = YELLOW_0.sup (ARBelow L.carrier AR x) L

/-- WAYBEL_4:def 18: mp is approximating (as a Function L → InclPoset (Ids L)): ∀ x ∈ L, x = sup (mp.x). -/
def isApproximatingMap (L : RelStr.{u}) (mp : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ L.carrier → x = YELLOW_0.sup (FUNCT_1.apply mp x) L

/-- WAYBEL_4:37: In a meet-continuous Semilattice, DownMap I is approximating for every Ideal I. -/
theorem th37 {L : RelStr.{u}} (hS : WAYBEL_0.isSemilattice L)
    (hmc : WAYBEL_2.isMeetContinuous L) {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal L I) :
    isApproximatingMap L (DownMap L.carrier I L) := by
  have hP := hS.2
  have hsp := DownMap_spec hS hI
  intro x hx
  by_cases hxI : x ≤[L] YELLOW_0.sup I L
  · rw [(hsp.2 x hx).1 hxI, ← th36 hS.1 hP.1 hP.2.2 hx hI.1 hI.2.2.1,
      ← hmc.2 x I hx hI.1 hI.2.1 hI.2.2.2]
    have hexI := exSupOf_of_upComplete hP.2.2 hmc.1 hI.1 hI.2.1 hI.2.2.2
    have hsupL : YELLOW_0.sup I L ∈ L.carrier := (YELLOW_0.def9 hexI).1
    exact (YELLOW_0.th25 hP.2.2 hP.1 hS.1 hx hsupL).mpr hxI
  · rw [(hsp.2 x hx).2 hxI]
    have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
    have hex := exSupOf_of_upComplete hP.2.2 hmc.1 (WAYBEL_0.downarrow_sub L _) hd.1 hd.2
    have hspec := YELLOW_0.def9 hex
    exact hP.2.2 x _ hx hspec.1
      (hspec.2.1 x hx ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)))
      (hspec.2.2.1 x hx fun y hyL hyD => (WAYBEL_0.th17 hx hyL).mp hyD)

/-- WAYBEL_4:38: Every continuous LATTICE is meet-continuous. -/
theorem th38 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL_2.isMeetContinuous L := by
  have hP := hL.2.2
  refine ⟨hcont.2.1, fun x D hx hDsub hDne hDdir => ?_⟩
  have hexD := exSupOf_of_upComplete hP.2.2 hcont.2.1 hDsub hDne hDdir
  have hsupD := YELLOW_0.def9 hexD
  have hm := LATTICE3.posetMeet_spec hL.1 hx hsupD.1
  have hMD_sub : YELLOW_4.subsetMeet L (TARSKI.singleton x) D ⊆ L.carrier := YELLOW_4.subsetMeet_sub L _ _
  have hMD_ne : YELLOW_4.subsetMeet L (TARSKI.singleton x) D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    have hm' : LATTICE3.posetMeet L x d ∈ YELLOW_4.subsetMeet L (TARSKI.singleton x) D :=
      (YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨x, d, hx, hDsub d hdD, (TARSKI.def1 x x).mpr rfl, hdD, rfl⟩
    rw [h0] at hm'; exact not_mem_empty _ hm'
  have hMD_dir : WAYBEL_0.isDirected L (YELLOW_4.subsetMeet L (TARSKI.singleton x) D) := by
    intro a b _ _ ha hb
    obtain ⟨x1, d1, hx1L, hd1L, hx1S, hd1D, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp ha
    obtain ⟨x2, d2, hx2L, hd2L, hx2S, hd2D, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp hb
    rw [(TARSKI.def1 x x1).mp hx1S, (TARSKI.def1 x x2).mp hx2S]
    obtain ⟨d3, hd3L, hd3D, hd13, hd23⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
    have hm1 := LATTICE3.posetMeet_spec hL.1 hx hd1L
    have hm2 := LATTICE3.posetMeet_spec hL.1 hx hd2L
    have hm3 := LATTICE3.posetMeet_spec hL.1 hx hd3L
    refine ⟨LATTICE3.posetMeet L x d3, hm3.1,
      (YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨x, d3, hx, hd3L, (TARSKI.def1 x x).mpr rfl, hd3D, rfl⟩,
      hm3.2.2.2 _ hm1.1 hm1.2.1 (hP.2.1 _ _ _ hm1.1 hd1L hd3L hm1.2.2.1 hd13),
      hm3.2.2.2 _ hm2.1 hm2.2.1 (hP.2.1 _ _ _ hm2.1 hd2L hd3L hm2.2.2.1 hd23)⟩
  have hexMD := exSupOf_of_upComplete hP.2.2 hcont.2.1 hMD_sub hMD_ne hMD_dir
  have hsupMD := YELLOW_0.def9 hexMD
  refine hP.2.2 _ _ hm.1 hsupMD.1 ?_ ?_
  · -- x ∧ sup D ≤ sup ({x} ∧ D): use approximation on x ∧ sup D!
    have happ := hcont.2.2 (LATTICE3.posetMeet L x (YELLOW_0.sup D L)) hm.1
    have hwb := hcont.1 (LATTICE3.posetMeet L x (YELLOW_0.sup D L)) hm.1
    have hexW := exSupOf_of_upComplete hP.2.2 hcont.2.1 (WAYBEL_3.waybelow_sub L _) hwb.1 hwb.2
    have hsupW := YELLOW_0.def9 hexW
    rw [happ]
    refine hsupW.2.2.1 _ hsupMD.1 fun u huL huW => ?_
    have hu_wb : u ≪[L] LATTICE3.posetMeet L x (YELLOW_0.sup D L) := (WAYBEL_3.th7 huL).mp huW
    have hu_le_x : u ≤[L] x :=
      hP.2.1 u _ x huL hm.1 hx (WAYBEL_3.th1 hP.1 hP.2.2 hm.1 hu_wb) hm.2.1
    have hu_wb_D : u ≪[L] YELLOW_0.sup D L :=
      WAYBEL_3.th2 hP.2.1 huL huL hm.1 hsupD.1 (hP.1 u huL) hu_wb hm.2.2.1
    obtain ⟨d, hdL, hdD, hud⟩ := hu_wb_D D hDsub hDne hDdir (hP.1 _ hsupD.1)
    have hmd := LATTICE3.posetMeet_spec hL.1 hx hdL
    have hu_le_xd : u ≤[L] LATTICE3.posetMeet L x d := hmd.2.2.2 u huL hu_le_x hud
    have hxd_mem : LATTICE3.posetMeet L x d ∈ YELLOW_4.subsetMeet L (TARSKI.singleton x) D :=
      (YELLOW_4.mem_subsetMeet_iff hL.1).mpr ⟨x, d, hx, hdL, (TARSKI.def1 x x).mpr rfl, hdD, rfl⟩
    exact hP.2.1 u _ _ huL hmd.1 hsupMD.1 hu_le_xd (hsupMD.2.1 _ hmd.1 hxd_mem)
  · -- sup ({x} ∧ D) ≤ x ∧ sup D
    refine hsupMD.2.2.1 _ hm.1 fun a _ ha => ?_
    obtain ⟨x', d, hx'L, hdL, hx'S, hdD, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hL.1).mp ha
    rw [(TARSKI.def1 x x').mp hx'S]
    have hmd := LATTICE3.posetMeet_spec hL.1 hx hdL
    exact hm.2.2.2 _ hmd.1 hmd.2.1 (hP.2.1 _ d _ hmd.1 hdL hsupD.1 hmd.2.2.1 (hsupD.2.1 d hdL hdD))

/-- WAYBEL_4:39: In a continuous LATTICE, DownMap I is approximating. -/
theorem th39 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hcont : WAYBEL_3.isContinuous L)
    {I : TarskiSet.{u}} (hI : WAYBEL_0.isIdeal L I) :
    isApproximatingMap L (DownMap L.carrier I L) :=
  th37 ⟨hL.1, hL.2.2⟩ (th38 hL hcont) hI

/-- WAYBEL_4:40: (L-waybelow)-below x = waybelow x. -/
theorem th40 {L : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    ARBelow L.carrier (waybelowRel L) x = WAYBEL_3.waybelow L x := by
  apply TARSKI.extensionality; intro y
  rw [mem_ARBelow]
  constructor
  · rintro ⟨hyL, hmem⟩; exact (WAYBEL_3.th7 hyL).mpr ((def1 hyL hx).mp hmem)
  · intro hy
    have hyL : y ∈ L.carrier := WAYBEL_3.waybelow_sub L x y hy
    exact ⟨hyL, (def1 hyL hx).mpr ((WAYBEL_3.th7 hyL).mp hy)⟩

/-- WAYBEL_4:41: IntRel L is approximating for any complete (or reflexive up-complete) poset L. -/
theorem th41 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hup : WAYBEL_0.isUpComplete L) :
    isApproximatingRel L (IntRel L) := by
  refine ⟨L.internalRel_rel, fun x hx => ?_⟩
  have heq : ARBelow L.carrier (IntRel L) x = WAYBEL_0.downarrowPt L x := by
    apply TARSKI.extensionality; intro y; rw [mem_ARBelow]
    constructor
    · rintro ⟨hyL, hle⟩; exact (WAYBEL_0.th17 hx hyL).mpr hle
    · intro hy
      have hyL := WAYBEL_0.downarrow_sub L _ y hy
      exact ⟨hyL, (WAYBEL_0.th17 hx hyL).mp hy⟩
  rw [heq]
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
  have hex := exSupOf_of_upComplete hP.2.2 hup (WAYBEL_0.downarrow_sub L _) hd.1 hd.2
  have hspec := YELLOW_0.def9 hex
  exact hP.2.2 x _ hx hspec.1
    (hspec.2.1 x hx ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)))
    (hspec.2.2.1 x hx fun y hyL hyD => (WAYBEL_0.th17 hx hyL).mp hyD)

/-- WAYBEL_4:def 19: App L = { R ∈ Aux L | R is approximating }. -/
noncomputable def App (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (Aux L) (fun R => isApproximatingRel L R))

theorem def19 {L : RelStr.{u}} {R : TarskiSet.{u}} :
    R ∈ App L ↔ isAuxiliary L R ∧ isApproximatingRel L R := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (Aux L) (fun R => isApproximatingRel L R)) R
  unfold App; rw [hspec, def8]

/-- WAYBEL_4:42: If mp ∈ MonSet L is approximating, then (Map2Rel L).mp is an approximating auxiliary relation. -/
theorem th42 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L)
    (hlb : YELLOW_0.isLowerBounded L) {mp : TarskiSet.{u}}
    (hmpM : mp ∈ (MonSet L).carrier) (hmpA : isApproximatingMap L mp) :
    isAuxiliary L (FUNCT_1.apply (Map2Rel L) mp) ∧ isApproximatingRel L (FUNCT_1.apply (Map2Rel L) mp) := by
  have hm := Map2Rel_spec hL hlb
  rw [hm.2 mp hmpM]
  have hAux := mapToRel_isAuxiliary hL hlb hmpM
  refine ⟨hAux, hAux.1.1, fun x hx => ?_⟩
  have heq : ARBelow L.carrier (mapToRel L mp) x = FUNCT_1.apply mp x := by
    have ⟨_, _, hsub⟩ := mem_MonSet_carrier.mp hmpM
    apply TARSKI.extensionality; intro y; rw [mem_ARBelow, mem_mapToRel]; constructor
    · exact fun ⟨_, _, _, h⟩ => h
    · intro h
      have hyL := WAYBEL_0.downarrow_sub L _ y (hsub x hx y h)
      exact ⟨hyL, hyL, hx, h⟩
  rw [heq]; exact hmpA x hx

/-- WAYBEL_4:43: meet { (DownMap I).x | I ∈ Ids L } = waybelow x in a complete LATTICE. -/
theorem th43 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    SETFAM_1.meet (Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
      (fun J => ∃ I, I ∈ WAYBEL_0.Ids L ∧ J = FUNCT_1.apply (DownMap L.carrier I L) x))) =
      WAYBEL_3.waybelow L x := by
  have hP := hL.2.2
  have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hP⟩
  let A := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
    (fun J => ∃ I, I ∈ WAYBEL_0.Ids L ∧ J = FUNCT_1.apply (DownMap L.carrier I L) x))
  have hA : ∀ J, J ∈ A ↔ J ∈ WAYBEL_0.Ids L ∧ ∃ I, I ∈ WAYBEL_0.Ids L ∧ J = FUNCT_1.apply (DownMap L.carrier I L) x :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  let B := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
    (fun I => x ≤[L] YELLOW_0.sup I L))
  have hB : ∀ I, I ∈ B ↔ I ∈ WAYBEL_0.Ids L ∧ x ≤[L] YELLOW_0.sup I L :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
  have hDxI : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
      ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩⟩
  have hDxA : FUNCT_1.apply (DownMap L.carrier (WAYBEL_0.downarrowPt L x) L) x ∈ A := by
    have hsp := DownMap_spec hS ((AXIOMS.sep_iff _ _ _).mp hDxI).2
    have hIne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) :=
      YELLOW_2.Ids_nonempty (fun h0 => not_mem_empty x (h0 ▸ hx)) hP.1 hP.2.1
    have hJ : FUNCT_1.apply (DownMap L.carrier (WAYBEL_0.downarrowPt L x) L) x ∈ WAYBEL_0.Ids L := by
      have hr := (FUNCT_1.def3 hsp.1.1.1.2).mpr ⟨x, (hsp.1.2.1 hIne).symm ▸ hx, rfl⟩
      obtain ⟨a, hp⟩ := (RELAT_1.rng_iff _ _).mp hr
      exact (ZFMISC_1.th87.mp (hsp.1.1.2 _ hp)).2
    exact (hA _).mpr ⟨hJ, _, hDxI, rfl⟩
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hDxA; exact not_mem_empty _ hDxA
  rw [← th34 hL hC hx]
  have hsupDx : YELLOW_0.sup (WAYBEL_0.downarrowPt L x) L = x := by
    have hex := (YELLOW_0.th17 hC hP.2.2 (WAYBEL_0.downarrowPt L x)).1
    have hs := YELLOW_0.def9 hex
    exact hP.2.2 _ _ hs.1 hx
      (hs.2.2.1 x hx fun y hyL hyD => (WAYBEL_0.th17 hx hyL).mp hyD)
      (hs.2.1 x hx ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)))
  have hBne : B ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : WAYBEL_0.downarrowPt L x ∈ B := (hB _).mpr ⟨hDxI, hsupDx.symm ▸ hP.1 x hx⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  apply TARSKI.extensionality; intro y
  rw [SETFAM_1.def1 hAne, SETFAM_1.def1 hBne]
  constructor
  · intro hy I hIB
    have ⟨hII, hxI⟩ := (hB I).mp hIB
    have hId : WAYBEL_0.isIdeal L I := ((AXIOMS.sep_iff _ _ _).mp hII).2
    have hsp := DownMap_spec hS hId
    have hval : FUNCT_1.apply (DownMap L.carrier I L) x = WAYBEL_0.downarrowPt L x ∩ I := (hsp.2 x hx).1 hxI
    have hIne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) :=
      YELLOW_2.Ids_nonempty (fun h0 => not_mem_empty x (h0 ▸ hx)) hP.1 hP.2.1
    have hJI : FUNCT_1.apply (DownMap L.carrier I L) x ∈ WAYBEL_0.Ids L := by
      have hr := (FUNCT_1.def3 hsp.1.1.1.2).mpr ⟨x, (hsp.1.2.1 hIne).symm ▸ hx, rfl⟩
      obtain ⟨a, hp⟩ := (RELAT_1.rng_iff _ _).mp hr
      exact (ZFMISC_1.th87.mp (hsp.1.1.2 _ hp)).2
    have hyJ := hy _ ((hA _).mpr ⟨hJI, I, hII, rfl⟩)
    rw [hval] at hyJ
    exact ((XBOOLE_0.def4 _ _ y).mp hyJ).2
  · intro hy J hJA
    obtain ⟨_, I, hII, rfl⟩ := (hA J).mp hJA
    have hId : WAYBEL_0.isIdeal L I := ((AXIOMS.sep_iff _ _ _).mp hII).2
    have hsp := DownMap_spec hS hId
    have hyDx : y ∈ WAYBEL_0.downarrowPt L x := hy _ ((hB _).mpr ⟨hDxI, hsupDx.symm ▸ hP.1 x hx⟩)
    by_cases hxI : x ≤[L] YELLOW_0.sup I L
    · rw [(hsp.2 x hx).1 hxI]
      exact (XBOOLE_0.def4 _ _ y).mpr ⟨hyDx, hy I ((hB I).mpr ⟨hII, hxI⟩)⟩
    · rw [(hsp.2 x hx).2 hxI]; exact hyDx

/-- WAYBEL_4:44: In a complete meet-continuous LATTICE, meet { AR-below x | AR ∈ App L } = waybelow x. -/
theorem th44 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hmc : WAYBEL_2.isMeetContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    SETFAM_1.meet (Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
      (fun J => ∃ AR, AR ∈ App L ∧ J = ARBelow L.carrier AR x))) = WAYBEL_3.waybelow L x := by
  have hP := hL.2.2
  have hS : WAYBEL_0.isSemilattice L := ⟨hL.1, hP⟩
  have hSup : WAYBEL_0.isSupSemilattice L := ⟨hL.2.1, hP⟩
  have hlb : YELLOW_0.isLowerBounded L := (YELLOW_0.complete_isBounded hC).1
  let A := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
    (fun J => ∃ AR, AR ∈ App L ∧ J = ARBelow L.carrier AR x))
  have hA : ∀ J, J ∈ A ↔ J ∈ WAYBEL_0.Ids L ∧ ∃ AR, AR ∈ App L ∧ J = ARBelow L.carrier AR x :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hIntApp : IntRel L ∈ App L := def19.mpr ⟨IntRel_isAuxiliary hSup hlb, th41 hP hmc.1⟩
  have hIntI : ARBelow L.carrier (IntRel L) x ∈ WAYBEL_0.Ids L :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
      ARBelow_isIdeal hSup hlb hx (IntRel_isAuxiliary hSup hlb).2.1
        (IntRel_isAuxiliary hSup hlb).2.2.1 (IntRel_isAuxiliary hSup hlb).2.2.2⟩
  have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hm : ARBelow L.carrier (IntRel L) x ∈ A := (hA _).mpr ⟨hIntI, IntRel L, hIntApp, rfl⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  apply TARSKI.extensionality; intro y
  rw [SETFAM_1.def1 hAne]; constructor
  · intro hy
    rw [← th43 hL hC hx]
    let B := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
      (fun J => ∃ I, I ∈ WAYBEL_0.Ids L ∧ J = FUNCT_1.apply (DownMap L.carrier I L) x))
    have hB : ∀ J, J ∈ B ↔ J ∈ WAYBEL_0.Ids L ∧ ∃ I, I ∈ WAYBEL_0.Ids L ∧ J = FUNCT_1.apply (DownMap L.carrier I L) x :=
      Classical.choose_spec (XBOOLE_0.sch_separation _ _)
    have hBne : B ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have hd := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hx
      have hDxI : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (WAYBEL_0.downarrow_sub L _),
          ⟨WAYBEL_0.downarrow_sub L _, hd.1, WAYBEL_0.downarrow_isLower hP.2.1 _, hd.2⟩⟩
      have hsp := DownMap_spec hS ((AXIOMS.sep_iff _ _ _).mp hDxI).2
      have hIne : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) :=
        YELLOW_2.Ids_nonempty (fun h0' => not_mem_empty x (h0' ▸ hx)) hP.1 hP.2.1
      have hJ : FUNCT_1.apply (DownMap L.carrier (WAYBEL_0.downarrowPt L x) L) x ∈ WAYBEL_0.Ids L := by
        have hr := (FUNCT_1.def3 hsp.1.1.1.2).mpr ⟨x, (hsp.1.2.1 hIne).symm ▸ hx, rfl⟩
        obtain ⟨a, hp⟩ := (RELAT_1.rng_iff _ _).mp hr
        exact (ZFMISC_1.th87.mp (hsp.1.1.2 _ hp)).2
      have hm := (hB _).mpr ⟨hJ, _, hDxI, rfl⟩
      rw [h0] at hm; exact not_mem_empty _ hm
    rw [SETFAM_1.def1 hBne]
    intro J hJB
    obtain ⟨hJI, I, hII, rfl⟩ := (hB J).mp hJB
    have hId := ((AXIOMS.sep_iff _ _ _).mp hII).2
    have hDM := th35 hS hId
    have hDA := th37 hS hmc hId
    have h42 := th42 hSup hlb hDM hDA
    have hm2r := Map2Rel_spec hSup hlb
    have hARApp : mapToRel L (DownMap L.carrier I L) ∈ App L := by
      rw [← hm2r.2 _ hDM]; exact def19.mpr h42
    have heq : ARBelow L.carrier (mapToRel L (DownMap L.carrier I L)) x =
        FUNCT_1.apply (DownMap L.carrier I L) x := by
      have ⟨_, _, hsub⟩ := mem_MonSet_carrier.mp hDM
      apply TARSKI.extensionality; intro z; rw [mem_ARBelow, mem_mapToRel]; constructor
      · exact fun ⟨_, _, _, h⟩ => h
      · intro h
        have hzL := WAYBEL_0.downarrow_sub L _ z (hsub x hx z h)
        exact ⟨hzL, hzL, hx, h⟩
    have hyA := hy (ARBelow L.carrier (mapToRel L (DownMap L.carrier I L)) x)
      ((hA _).mpr ⟨heq.symm ▸ hJI, _, hARApp, rfl⟩)
    rwa [heq] at hyA
  · intro hy J hJA
    obtain ⟨hJI, AR, hARApp, rfl⟩ := (hA J).mp hJA
    have ⟨_, hApp⟩ := def19.mp hARApp
    rw [← th34 hL hC hx] at hy
    let F := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
      (fun I => x ≤[L] YELLOW_0.sup I L))
    have hF : ∀ I, I ∈ F ↔ I ∈ WAYBEL_0.Ids L ∧ x ≤[L] YELLOW_0.sup I L :=
      Classical.choose_spec (XBOOLE_0.sch_separation _ _)
    have hMemF : ARBelow L.carrier AR x ∈ F :=
      (hF _).mpr ⟨hJI, by rw [← hApp.2 x hx]; exact hP.1 x hx⟩
    have hFne : F ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hMemF; exact not_mem_empty _ hMemF
    exact (SETFAM_1.def1 hFne).mp hy _ hMemF

/-- WAYBEL_4:45: In a complete LATTICE L, L is continuous ↔ (∀ R ∈ App L, L-waybelow ⊆ R) ∧ L-waybelow is approximating. -/
theorem th45 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_3.isContinuous L ↔
      (∀ R, R ∈ App L → waybelowRel L ⊆ R) ∧ isApproximatingRel L (waybelowRel L) := by
  have hP := hL.2.2
  have hSup : WAYBEL_0.isSupSemilattice L := ⟨hL.2.1, hP⟩
  have hlb : YELLOW_0.isLowerBounded L := (YELLOW_0.complete_isBounded hC).1
  have hup : WAYBEL_0.isUpComplete L := fun D _ _ _ => hC D
  constructor
  · intro hcont
    have hmc := th38 hL hcont
    refine ⟨fun R hR p hp => ?_, waybelowRel_isRelationOf L, fun x hx => ?_⟩
    · obtain ⟨y, x, rfl⟩ := relOf_isRelation (waybelowRel_isRelationOf L) p hp
      have ⟨hyL, hxL⟩ := ZFMISC_1.th87.mp (waybelowRel_isRelationOf L _ hp)
      have hyW : y ∈ WAYBEL_3.waybelow L x := (WAYBEL_3.th7 hyL).mpr ((def1 hyL hxL).mp hp)
      rw [← th44 hL hC hmc hxL] at hyW
      let A := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
        (fun J => ∃ AR, AR ∈ App L ∧ J = ARBelow L.carrier AR x))
      have hA : ∀ J, J ∈ A ↔ J ∈ WAYBEL_0.Ids L ∧ ∃ AR, AR ∈ App L ∧ J = ARBelow L.carrier AR x :=
        Classical.choose_spec (XBOOLE_0.sch_separation _ _)
      have hRA := (def19.mp hR).1
      have hRI : ARBelow L.carrier R x ∈ WAYBEL_0.Ids L :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
          ARBelow_isIdeal hSup hlb hxL hRA.2.1 hRA.2.2.1 hRA.2.2.2⟩
      have hMemA : ARBelow L.carrier R x ∈ A := (hA _).mpr ⟨hRI, R, hR, rfl⟩
      have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hMemA; exact not_mem_empty _ hMemA
      exact (mem_ARBelow.mp ((SETFAM_1.def1 hAne).mp hyW _ hMemA)).2
    · rw [th40 hx]; exact hcont.2.2 x hx
  · rintro ⟨_, hApp⟩
    refine WAYBEL_3.reg_continuous_of_approx hSup hlb hup fun x hx => ?_
    rw [← th40 hx]; exact hApp.2 x hx

/-- WAYBEL_4:46: In a complete LATTICE L, L is continuous ↔ L is meet-continuous ∧ App L has a least element. -/
theorem th46 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L) :
    WAYBEL_3.isContinuous L ↔
      WAYBEL_2.isMeetContinuous L ∧ ∃ R, R ∈ App L ∧ ∀ R', R' ∈ App L → R ⊆ R' := by
  have hP := hL.2.2
  have hSup : WAYBEL_0.isSupSemilattice L := ⟨hL.2.1, hP⟩
  have hlb : YELLOW_0.isLowerBounded L := (YELLOW_0.complete_isBounded hC).1
  constructor
  · intro hcont
    have ⟨hmin, hApp⟩ := (th45 hL hC).mp hcont
    exact ⟨th38 hL hcont, waybelowRel L, def19.mpr ⟨waybelowRel_isAuxiliary hSup hlb, hApp⟩, hmin⟩
  · rintro ⟨hmc, R, hR, hRmin⟩
    have hup : WAYBEL_0.isUpComplete L := fun D _ _ _ => hC D
    refine WAYBEL_3.reg_continuous_of_approx hSup hlb hup fun x hx => ?_
    have hEq : ARBelow L.carrier R x = WAYBEL_3.waybelow L x := by
      rw [← th44 hL hC hmc hx]
      let A := Classical.choose (XBOOLE_0.sch_separation (WAYBEL_0.Ids L)
        (fun J => ∃ AR, AR ∈ App L ∧ J = ARBelow L.carrier AR x))
      have hA : ∀ J, J ∈ A ↔ J ∈ WAYBEL_0.Ids L ∧ ∃ AR, AR ∈ App L ∧ J = ARBelow L.carrier AR x :=
        Classical.choose_spec (XBOOLE_0.sch_separation _ _)
      have hRA := (def19.mp hR).1
      have hRI : ARBelow L.carrier R x ∈ WAYBEL_0.Ids L :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr ARBelow_sub,
          ARBelow_isIdeal hSup hlb hx hRA.2.1 hRA.2.2.1 hRA.2.2.2⟩
      have hMemA : ARBelow L.carrier R x ∈ A := (hA _).mpr ⟨hRI, R, hR, rfl⟩
      have hAne : A ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hMemA; exact not_mem_empty _ hMemA
      apply TARSKI.extensionality; intro y; rw [SETFAM_1.def1 hAne]; constructor
      · intro hy J hJA
        obtain ⟨_, AR, hAR, rfl⟩ := (hA J).mp hJA
        exact th29 (hRmin AR hAR) y hy
      · intro hy; exact hy _ hMemA
    rw [← hEq]; exact (def19.mp hR).2.2 x hx

/-! ## Strong Interpolation (SI), Interpolation (INT), and Exercises (Def20–Def26, Th47–Th61) -/

/-- WAYBEL_4:def 20: AR is satisfying_SI (strong interpolation property). -/
def isSatisfyingSI (L : RelStr.{u}) (AR : TarskiSet.{u}) : Prop :=
  ∀ x z, x ∈ L.carrier → z ∈ L.carrier → TARSKI.pair x z ∈ AR → x ≠ z →
    ∃ y, y ∈ L.carrier ∧ TARSKI.pair x y ∈ AR ∧ TARSKI.pair y z ∈ AR ∧ x ≠ y

/-- WAYBEL_4:def 21: AR is satisfying_INT (interpolation property). -/
def isSatisfyingINT (L : RelStr.{u}) (AR : TarskiSet.{u}) : Prop :=
  ∀ x z, x ∈ L.carrier → z ∈ L.carrier → TARSKI.pair x z ∈ AR →
    ∃ y, y ∈ L.carrier ∧ TARSKI.pair x y ∈ AR ∧ TARSKI.pair y z ∈ AR

/-- WAYBEL_4:47: satisfying_SI → satisfying_INT. -/
theorem th47 {L : RelStr.{u}} {AR : TarskiSet.{u}} (hSI : isSatisfyingSI L AR) :
    isSatisfyingINT L AR := fun x z hx hz hxz => by
  by_cases h : x = z
  · exact ⟨x, hx, h ▸ hxz, hxz⟩
  · obtain ⟨y, hy, hxy, hyz, _⟩ := hSI x z hx hz hxz h
    exact ⟨y, hy, hxy, hyz⟩

/-- WAYBEL_4:48: For an approximating relation AR in a complete lattice, ¬(x ≤ y) → ∃ u, [u, x] ∈ AR ∧ ¬(u ≤ y). -/
theorem th48 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hC : LATTICE3.isCompletePoset L)
    {AR x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hApp : isApproximatingRel L AR) (hnle : ¬ x ≤[L] y) :
    ∃ u, u ∈ L.carrier ∧ TARSKI.pair u x ∈ AR ∧ ¬ u ≤[L] y := by
  have hex := (YELLOW_0.th17 hC hP.2.2 (ARBelow L.carrier AR x)).1
  have hs := YELLOW_0.def9 hex
  apply Classical.byContradiction; intro hnot
  apply hnle
  rw [hApp.2 x hx]
  refine hs.2.2.1 y hy fun u huL huB => ?_
  apply Classical.byContradiction; intro hnuy
  exact hnot ⟨u, huL, (mem_ARBelow.mp huB).2, hnuy⟩

/-- WAYBEL_4:49: For approximating aux(i) aux(iii) R, [x, z] ∈ R ∧ x ≠ z → ∃ y, x ≤ y ∧ [y, z] ∈ R ∧ x ≠ y. -/
theorem th49 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {R x z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hz : z ∈ L.carrier)
    (hApp : isApproximatingRel L R) (h1 : isAuxiliary1 L R) (h3 : isAuxiliary3 L R)
    (hxz : TARSKI.pair x z ∈ R) (hne : x ≠ z) :
    ∃ y, y ∈ L.carrier ∧ x ≤[L] y ∧ TARSKI.pair y z ∈ R ∧ x ≠ y := by
  have hP := hL.2.2
  have hS := hL.2.1
  have hxz_le : x ≤[L] z := h1.2 x z hx hz hxz
  have hnle : ¬ z ≤[L] x := fun hzx => hne (hP.2.2 x z hx hz hxz_le hzx)
  obtain ⟨u, huL, huz, hnux⟩ := th48 hP hC hz hx hApp hnle
  have hj := LATTICE3.posetJoin_spec hS hx huL
  refine ⟨LATTICE3.posetJoin L x u, hj.1, hj.2.1, h3.2 x u z hx huL hz hxz huz, fun heq => hnux ?_⟩
  rw [heq]; exact hj.2.2.1

/-- WAYBEL_4:50: In a complete lattice, for approximating auxiliary R, x ≪ z ∧ x ≠ z → ∃ y, [x, y] ∈ R ∧ [y, z] ∈ R ∧ x ≠ y. -/
theorem th50 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {R x z : TarskiSet.{u}} (hx : x ∈ L.carrier) (hz : z ∈ L.carrier)
    (hApp : isApproximatingRel L R) (hAux : isAuxiliary L R)
    (hwb : x ≪[L] z) (hne : x ≠ z) :
    ∃ y, y ∈ L.carrier ∧ TARSKI.pair x y ∈ R ∧ TARSKI.pair y z ∈ R ∧ x ≠ y := by
  have hP := hL.2.2
  have hS := hL.2.1
  have hSup : WAYBEL_0.isSupSemilattice L := ⟨hS, hP⟩
  have hlb : YELLOW_0.isLowerBounded L := (YELLOW_0.complete_isBounded hC).1
  -- Consider I = { w ∈ L | ∃ y ∈ L, [w, y] ∈ R ∧ [y, z] ∈ R }
  let I := Classical.choose (XBOOLE_0.sch_separation L.carrier
    (fun w => ∃ y, y ∈ L.carrier ∧ TARSKI.pair w y ∈ R ∧ TARSKI.pair y z ∈ R))
  have hI : ∀ w, w ∈ I ↔ w ∈ L.carrier ∧ ∃ y, y ∈ L.carrier ∧ TARSKI.pair w y ∈ R ∧ TARSKI.pair y z ∈ R :=
    Classical.choose_spec (XBOOLE_0.sch_separation _ _)
  have hIsub : I ⊆ L.carrier := fun w hw => ((hI w).mp hw).1
  have hIne : I ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hbot := Bottom_mem hlb hP.2.2
    have hm : YELLOW_0.Bottom L ∈ I := (hI _).mpr ⟨hbot, YELLOW_0.Bottom L, hbot, hAux.2.2.2.2 _ hbot, hAux.2.2.2.2 z hz⟩
    rw [h0] at hm; exact not_mem_empty _ hm
  have hIdir : WAYBEL_0.isDirected L I := by
    intro a b haL hbL haI hbI
    obtain ⟨_, y1, hy1L, hay1, hy1z⟩ := (hI a).mp haI
    obtain ⟨_, y2, hy2L, hby2, hy2z⟩ := (hI b).mp hbI
    have hjab := LATTICE3.posetJoin_spec hS haL hbL
    have hjy := LATTICE3.posetJoin_spec hS hy1L hy2L
    refine ⟨LATTICE3.posetJoin L a b, hjab.1,
      (hI _).mpr ⟨hjab.1, LATTICE3.posetJoin L y1 y2, hjy.1,
        th1 hSup hAux.2.1 hAux.2.2.1 haL hbL hy1L hy2L hay1 hby2,
        hAux.2.2.1.2 y1 y2 z hy1L hy2L hz hy1z hy2z⟩,
      hjab.2.1, hjab.2.2.1⟩
  have hsupI : z ≤[L] YELLOW_0.sup I L := by
    have hexI := (YELLOW_0.th17 hC hP.2.2 I).1
    have hsI := YELLOW_0.def9 hexI
    have hexR := (YELLOW_0.th17 hC hP.2.2 (ARBelow L.carrier R z)).1
    have hsR := YELLOW_0.def9 hexR
    rw [hApp.2 z hz]
    refine hsR.2.2.1 _ hsI.1 fun y hyL hyR => ?_
    have hyz : TARSKI.pair y z ∈ R := (mem_ARBelow.mp hyR).2
    have hexRy := (YELLOW_0.th17 hC hP.2.2 (ARBelow L.carrier R y)).1
    have hsRy := YELLOW_0.def9 hexRy
    rw [hApp.2 y hyL]
    refine hsRy.2.2.1 _ hsI.1 fun w hwL hwRy => ?_
    have hwI : w ∈ I := (hI w).mpr ⟨hwL, y, hyL, (mem_ARBelow.mp hwRy).2, hyz⟩
    exact hsI.2.1 w hwL hwI
  obtain ⟨w, hwL, hwI, hxw⟩ := hwb I hIsub hIne hIdir hsupI
  obtain ⟨_, y0, hy0L, hwy0, hy0z⟩ := (hI w).mp hwI
  have hxy0 : TARSKI.pair x y0 ∈ R :=
    hAux.2.1.2 w y0 y0 x hwL hy0L hy0L hx hxw hwy0 (hP.1 y0 hy0L)
  by_cases hxy0_eq : x = y0
  · subst hxy0_eq
    obtain ⟨y, hyL, hxy, hyz, hne'⟩ := th49 hL hC hx hz hApp hAux.1 hAux.2.2.1 hy0z hne
    exact ⟨y, hyL, hAux.2.1.2 x x y x hx hx hyL hx (hP.1 x hx) hxy0 hxy, hyz, hne'⟩
  · exact ⟨y0, hy0L, hxy0, hy0z, hxy0_eq⟩

/-- WAYBEL_4:51: In a complete continuous LATTICE, L-waybelow is satisfying_SI. -/
theorem th51 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) :
    isSatisfyingSI L (waybelowRel L) := by
  have hSup : WAYBEL_0.isSupSemilattice L := ⟨hL.2.1, hL.2.2⟩
  have hlb : YELLOW_0.isLowerBounded L := (YELLOW_0.complete_isBounded hC).1
  have hApp := ((th45 hL hC).mp hcont).2
  have hAux := waybelowRel_isAuxiliary hSup hlb
  intro x z hx hz hxz hne
  exact th50 hL hC hx hz hApp hAux ((def1 hx hz).mp hxz) hne

/-- WAYBEL_4:52: Interpolation property of ≪ in a complete continuous LATTICE. -/
theorem th52 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : x ≪[L] y) :
    ∃ x', x' ∈ L.carrier ∧ x ≪[L] x' ∧ x' ≪[L] y := by
  obtain ⟨x', hx'L, h1, h2⟩ := th47 (th51 hL hC hcont) x y hx hy ((def1 hx hy).mpr hxy)
  exact ⟨x', hx'L, (def1 hx hx'L).mp h1, (def1 hx'L hy).mp h2⟩

/-- WAYBEL_4:53 (Corollary 1.19): In a complete continuous LATTICE, x ≪ y ↔ ∀ nonempty directed D, y ≤ sup D → ∃ d ∈ D, x ≪ d. -/
theorem th53 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hcont : WAYBEL_3.isContinuous L) {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    x ≪[L] y ↔
      ∀ D, D ⊆ L.carrier → D ≠ (∅ : TarskiSet.{u}) → WAYBEL_0.isDirected L D →
        y ≤[L] YELLOW_0.sup D L → ∃ d, d ∈ L.carrier ∧ d ∈ D ∧ x ≪[L] d := by
  have hP := hL.2.2
  constructor
  · intro hxy D hDsub hDne hDdir hyD
    obtain ⟨x', hx'L, hxx', hx'y⟩ := th52 hL hC hcont hx hy hxy
    obtain ⟨d, hdL, hdD, hx'd⟩ := hx'y D hDsub hDne hDdir hyD
    exact ⟨d, hdL, hdD, WAYBEL_3.th2 hP.2.1 hx hx hx'L hdL (hP.1 x hx) hxx' hx'd⟩
  · intro hall D hDsub hDne hDdir hyD
    obtain ⟨d, hdL, hdD, hxd⟩ := hall D hDsub hDne hDdir hyD
    exact ⟨d, hdL, hdD, WAYBEL_3.th1 hP.1 hP.2.2 hdL hxd⟩

/-! ## Exercises (Def22–Def26, Th54–Th61) -/

/-- WAYBEL_4:def 22: X is_directed_wrt R. -/
def isDirectedWrt (L : RelStr.{u}) (X R : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ∈ X → y ∈ X →
    ∃ z, z ∈ L.carrier ∧ z ∈ X ∧ TARSKI.pair x z ∈ R ∧ TARSKI.pair y z ∈ R

/-- WAYBEL_4:54: X is_directed_wrt L.InternalRel → X is directed. -/
theorem th54 {L : RelStr.{u}} {X : TarskiSet.{u}} (h : isDirectedWrt L X L.InternalRel) :
    WAYBEL_0.isDirected L X := h

/-- WAYBEL_4:def 23: x is_maximal_wrt X, R. -/
def isMaximalWrt (X R x : TarskiSet.{u}) : Prop :=
  x ∈ X ∧ ¬ ∃ y, y ∈ X ∧ y ≠ x ∧ TARSKI.pair x y ∈ R

/-- WAYBEL_4:def 24: x is_maximal_in X (wrt L.InternalRel). -/
def isMaximalIn (L : RelStr.{u}) (X x : TarskiSet.{u}) : Prop :=
  isMaximalWrt X L.InternalRel x

/-- WAYBEL_4:55: x is_maximal_in X ↔ x ∈ X ∧ ¬ ∃ y ∈ L, y ∈ X ∧ x < y. -/
theorem th55 {L : RelStr.{u}} {X x : TarskiSet.{u}} :
    isMaximalIn L X x ↔ x ∈ X ∧ ¬ ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ ORDERS_2.lt L x y := by
  constructor
  · rintro ⟨hxX, hno⟩
    refine ⟨hxX, fun ⟨y, _, hyX, hxy⟩ => hno ⟨y, hyX, hxy.2.symm, hxy.1⟩⟩
  · rintro ⟨hxX, hno⟩
    refine ⟨hxX, fun ⟨y, hyX, hyx, hle⟩ => ?_⟩
    have hyL : y ∈ L.carrier := (ZFMISC_1.th87.mp (L.internalRel_rel _ hle)).2
    exact hno ⟨y, hyL, hyX, hle, hyx.symm⟩

/-- WAYBEL_4:def 25: x is_minimal_wrt X, R. -/
def isMinimalWrt (X R x : TarskiSet.{u}) : Prop :=
  x ∈ X ∧ ¬ ∃ y, y ∈ X ∧ y ≠ x ∧ TARSKI.pair y x ∈ R

/-- WAYBEL_4:def 26: x is_minimal_in X (wrt L.InternalRel). -/
def isMinimalIn (L : RelStr.{u}) (X x : TarskiSet.{u}) : Prop :=
  isMinimalWrt X L.InternalRel x

/-- WAYBEL_4:56: x is_minimal_in X ↔ x ∈ X ∧ ¬ ∃ y ∈ L, y ∈ X ∧ y < x. -/
theorem th56 {L : RelStr.{u}} {X x : TarskiSet.{u}} :
    isMinimalIn L X x ↔ x ∈ X ∧ ¬ ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ ORDERS_2.lt L y x := by
  constructor
  · rintro ⟨hxX, hno⟩
    refine ⟨hxX, fun ⟨y, _, hyX, hyx⟩ => hno ⟨y, hyX, hyx.2, hyx.1⟩⟩
  · rintro ⟨hxX, hno⟩
    refine ⟨hxX, fun ⟨y, hyX, hyx, hle⟩ => ?_⟩
    have hyL : y ∈ L.carrier := (ZFMISC_1.th87.mp (L.internalRel_rel _ hle)).1
    exact hno ⟨y, hyL, hyX, hle, hyx⟩

/-- WAYBEL_4:57: AR is satisfying_SI → ∀ x, (∃ y maximal wrt AR-below x, AR) → [x, x] ∈ AR. -/
theorem th57 {L : RelStr.{u}} {AR : TarskiSet.{u}} (hSI : isSatisfyingSI L AR)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hmax : ∃ y, y ∈ L.carrier ∧ isMaximalWrt (ARBelow L.carrier AR x) AR y) :
    TARSKI.pair x x ∈ AR := by
  obtain ⟨y, hyL, hyB, hno⟩ := hmax
  have hyx : TARSKI.pair y x ∈ AR := (mem_ARBelow.mp hyB).2
  by_cases h : y = x
  · exact h ▸ hyx
  · obtain ⟨z, hzL, hyz, hzx, hyz_ne⟩ := hSI y x hyL hx hyx h
    exact (hno ⟨z, mem_ARBelow.mpr ⟨hzL, hzx⟩, hyz_ne.symm, hyz⟩).elim

/-- WAYBEL_4:58: If ∀ x ∈ L, (∃ y maximal wrt AR-below x, AR) → [x, x] ∈ AR, then AR is satisfying_SI (when AR is aux(i) aux(ii) aux(iii)). -/
theorem th58 {L : RelStr.{u}} {AR : TarskiSet.{u}}
    (hcond : ∀ x, x ∈ L.carrier → (∃ y, y ∈ L.carrier ∧ isMaximalWrt (ARBelow L.carrier AR x) AR y) →
      TARSKI.pair x x ∈ AR) :
    isSatisfyingSI L AR := by
  intro x z hx hz hxz hne
  apply Classical.byContradiction; intro hno
  have hmax : isMaximalWrt (ARBelow L.carrier AR z) AR x := by
    refine ⟨mem_ARBelow.mpr ⟨hx, hxz⟩, fun ⟨y, hyB, hyx, hxy⟩ => ?_⟩
    have ⟨hyL, hyz⟩ := mem_ARBelow.mp hyB
    exact hno ⟨y, hyL, hxy, hyz, hyx.symm⟩
  have hzz : TARSKI.pair z z ∈ AR := hcond z hz ⟨x, hx, hmax⟩
  exact hno ⟨z, hz, hxz, hzz, hne⟩

/-- WAYBEL_4:59: For aux(ii) aux(iii) AR, AR is satisfying_INT → ∀ x ∈ L, AR-below x is_directed_wrt AR. -/
theorem th59 {L : RelStr.{u}} (hL : WAYBEL_0.isSupSemilattice L) {AR : TarskiSet.{u}}
    (h2 : isAuxiliary2 L AR) (h3 : isAuxiliary3 L AR) (hINT : isSatisfyingINT L AR)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    isDirectedWrt L (ARBelow L.carrier AR x) AR := by
  have hS := hL.1
  have hP := hL.2
  intro a b haL hbL haB hbB
  have hax := (mem_ARBelow.mp haB).2
  have hbx := (mem_ARBelow.mp hbB).2
  have hj := LATTICE3.posetJoin_spec hS haL hbL
  have habx : TARSKI.pair (LATTICE3.posetJoin L a b) x ∈ AR := h3.2 a b x haL hbL hx hax hbx
  obtain ⟨z, hzL, habz, hzx⟩ := hINT _ x hj.1 hx habx
  exact ⟨z, hzL, mem_ARBelow.mpr ⟨hzL, hzx⟩,
    h2.2 _ z z a hj.1 hzL hzL haL hj.2.1 habz (hP.1 z hzL),
    h2.2 _ z z b hj.1 hzL hzL hbL hj.2.2.1 habz (hP.1 z hzL)⟩

/-- WAYBEL_4:60: (∀ x ∈ L, AR-below x is_directed_wrt AR) → AR is satisfying_INT. -/
theorem th60 {L : RelStr.{u}} {AR : TarskiSet.{u}}
    (h : ∀ x, x ∈ L.carrier → isDirectedWrt L (ARBelow L.carrier AR x) AR) :
    isSatisfyingINT L AR := fun x z hx hz hxz => by
  obtain ⟨y, hyL, hyB, hxy, _⟩ := h z hz x x hx hx (mem_ARBelow.mpr ⟨hx, hxz⟩) (mem_ARBelow.mpr ⟨hx, hxz⟩)
  exact ⟨y, hyL, hxy, (mem_ARBelow.mp hyB).2⟩

/-- WAYBEL_4:61: For approximating aux(i) aux(ii) aux(iii) R in a complete lattice, satisfying_INT → satisfying_SI. -/
theorem th61 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    {R : TarskiSet.{u}} (hApp : isApproximatingRel L R)
    (h1 : isAuxiliary1 L R) (h2 : isAuxiliary2 L R) (h3 : isAuxiliary3 L R)
    (hINT : isSatisfyingINT L R) :
    isSatisfyingSI L R := by
  have hP := hL.2.2
  intro x z hx hz hxz hne
  obtain ⟨u, huL, hxu, huz, hne_xu⟩ := th49 hL hC hx hz hApp h1 h3 hxz hne
  obtain ⟨y, hyL, huy, hyz⟩ := hINT u z huL hz huz
  have hxy : TARSKI.pair x y ∈ R := h2.2 u y y x huL hyL hyL hx hxu huy (hP.1 y hyL)
  have hxy_ne : x ≠ y := fun heq => by
    subst heq
    have huy_le : u ≤[L] x := h1.2 u x huL hx huy
    exact hne_xu (hP.2.2 x u hx huL hxu huy_le)
  exact ⟨y, hyL, hxy, hyz, hxy_ne⟩

end WAYBEL_4
