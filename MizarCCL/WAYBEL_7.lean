module

public import MizarCCL.WAYBEL_6
public import MizarCCL.WAYBEL_5
public import MizarCCL.WAYBEL_4
public import MizarCCL.YELLOW_7
public import MizarCCL.YELLOW_5
public import MizarCCL.YELLOW_3
public import MizarCCL.CANTOR_1
public import MizarCCL.TOPS_2
public import MizarCCL.ORDERS_1

/-!
# Mizar WAYBEL_7 — Prime Ideals and Filters

Translation of Mizar MML article WAYBEL_7 (Grzegorz Bancerek).
-/

@[expose] public section

namespace WAYBEL_7

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0 YELLOW_1 WAYBEL_1 YELLOW_2 WAYBEL_2 WAYBEL_3 WAYBEL_4 WAYBEL_6 YELLOW_7

local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
local notation:50 x:51 " ≪[" L "] " y:51 => WAYBEL_3.isWayBelow L x y

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem mem_upair_iff {x y z : TarskiSet.{u}} :
    z ∈ TARSKI.upair x y ↔ z = x ∨ z = y := TARSKI.def2 x y z

private theorem mem_singleton_iff {x z : TarskiSet.{u}} :
    z ∈ TARSKI.singleton x ↔ z = x := TARSKI.def1 x z

private theorem mem_bunion_iff {X Y z : TarskiSet.{u}} :
    z ∈ (X ∪ Y) ↔ z ∈ X ∨ z ∈ Y := XBOOLE_0.def3 X Y z

private theorem mem_binter_iff {X Y z : TarskiSet.{u}} :
    z ∈ (X ∩ Y) ↔ z ∈ X ∧ z ∈ Y := XBOOLE_0.def4 X Y z

private theorem mem_sdiff_iff {X Y z : TarskiSet.{u}} :
    z ∈ (X \ Y) ↔ z ∈ X ∧ z ∉ Y := XBOOLE_0.def5 X Y z

private theorem mem_bool_iff {X Y : TarskiSet.{u}} :
    Y ∈ ZFMISC_1.bool X ↔ Y ⊆ X := ZFMISC_1.def1 X Y

private theorem sdiff_empty (X : TarskiSet.{u}) : X \ (∅ : TarskiSet.{u}) = X := by
  apply TARSKI.extensionality; intro z
  rw [mem_sdiff_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, not_mem_empty z⟩⟩

private theorem empty_union (X : TarskiSet.{u}) : (∅ : TarskiSet.{u}) ∪ X = X := by
  apply TARSKI.extensionality; intro z
  rw [mem_bunion_iff]
  exact ⟨fun h => h.elim (fun h0 => absurd h0 (not_mem_empty z)) id, Or.inr⟩

private theorem sub_union_right {A B : TarskiSet.{u}} : B ⊆ A ∪ B :=
  fun _ hx => mem_bunion_iff.mpr (Or.inr hx)

private theorem inter_sub_right {A B : TarskiSet.{u}} : A ∩ B ⊆ B :=
  fun _ hx => (mem_binter_iff.mp hx).2

private theorem Bottom_mem {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1

private theorem Top_mem {L : RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Top L ∈ L.carrier :=
  (YELLOW_0.def10 (YELLOW_0.th43 hub ha).1).1

private theorem posetMeet_comm {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hI : LATTICE3.withInfima L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetMeet L x y = LATTICE3.posetMeet L y x := by
  have hm1 := LATTICE3.posetMeet_spec hI hx hy
  have hm2 := LATTICE3.posetMeet_spec hI hy hx
  exact hP.2.2 _ _ hm1.1 hm2.1
    (hm2.2.2.2 _ hm1.1 hm1.2.2.1 hm1.2.1)
    (hm1.2.2.2 _ hm2.1 hm2.2.2.1 hm2.2.1)

private theorem posetJoin_comm {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x y = LATTICE3.posetJoin L y x := by
  have hj1 := LATTICE3.posetJoin_spec hS hx hy
  have hj2 := LATTICE3.posetJoin_spec hS hy hx
  exact hP.2.2 _ _ hj1.1 hj2.1
    (hj1.2.2.2 _ hj2.1 hj2.2.2.1 hj2.2.1)
    (hj2.2.2.2 _ hj1.1 hj1.2.2.1 hj1.2.1)

private theorem inf_upair_eq_posetMeet {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.inf (TARSKI.upair x y) L = LATTICE3.posetMeet L x y ∧
      YELLOW_0.exInfOf (TARSKI.upair x y) L := by
  have hm := LATTICE3.posetMeet_spec hI hx hy
  have h31 := (YELLOW_0.th31 ha hm.1 (TARSKI.upair x y)).mpr
    ⟨fun c _ hc => (mem_upair_iff.mp hc).elim (· ▸ hm.2.1) (· ▸ hm.2.2.1),
     fun c hc hcb => hm.2.2.2 c hc
       (hcb x hx (mem_upair_iff.mpr (Or.inl rfl)))
       (hcb y hy (mem_upair_iff.mpr (Or.inr rfl)))⟩
  exact ⟨h31.1.symm, h31.2⟩

private theorem sup_upair_eq_posetJoin {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    YELLOW_0.sup (TARSKI.upair x y) L = LATTICE3.posetJoin L x y ∧
      YELLOW_0.exSupOf (TARSKI.upair x y) L := by
  have hj := LATTICE3.posetJoin_spec hS hx hy
  have h30 := (YELLOW_0.th30 ha hj.1 (TARSKI.upair x y)).mpr
    ⟨fun c _ hc => (mem_upair_iff.mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
     fun c hc hcb => hj.2.2.2 c hc
       (hcb x hx (mem_upair_iff.mpr (Or.inl rfl)))
       (hcb y hy (mem_upair_iff.mpr (Or.inr rfl)))⟩
  exact ⟨h30.1.symm, h30.2⟩

private theorem BoolePoset_le {X a b : TarskiSet.{u}} :
    ORDERS_2.le (YELLOW_1.BoolePoset X) a b ↔ a ⊆ X ∧ b ⊆ X ∧ a ⊆ b := by
  rw [YELLOW_1.th4 X, YELLOW_1.InclPoset_le, mem_bool_iff, mem_bool_iff]

private theorem BoolePoset_carrier (X : TarskiSet.{u}) :
    (YELLOW_1.BoolePoset X).carrier = ZFMISC_1.bool X := by
  rw [YELLOW_1.th4 X]; rfl

private theorem BoolePoset_meet {X a b : TarskiSet.{u}} (ha : a ⊆ X) (hb : b ⊆ X) :
    LATTICE3.posetMeet (YELLOW_1.BoolePoset X) a b = a ∩ b := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have ha' : a ∈ (YELLOW_1.BoolePoset X).carrier := by rw [BoolePoset_carrier]; exact mem_bool_iff.mpr ha
  have hb' : b ∈ (YELLOW_1.BoolePoset X).carrier := by rw [BoolePoset_carrier]; exact mem_bool_iff.mpr hb
  have hm := LATTICE3.posetMeet_spec hB.1.1 ha' hb'
  have hab : a ∩ b ⊆ X := XBOOLE_1.th1 XBOOLE_1.th17 ha
  have hab' : a ∩ b ∈ (YELLOW_1.BoolePoset X).carrier := by rw [BoolePoset_carrier]; exact mem_bool_iff.mpr hab
  have h1 : ORDERS_2.le (YELLOW_1.BoolePoset X) (a ∩ b) (LATTICE3.posetMeet (YELLOW_1.BoolePoset X) a b) :=
    hm.2.2.2 (a ∩ b) hab'
      (BoolePoset_le.mpr ⟨hab, ha, XBOOLE_1.th17⟩)
      (BoolePoset_le.mpr ⟨hab, hb, inter_sub_right⟩)
  have h2 : ORDERS_2.le (YELLOW_1.BoolePoset X) (LATTICE3.posetMeet (YELLOW_1.BoolePoset X) a b) (a ∩ b) := by
    have hma := (BoolePoset_le.mp hm.2.1).2.2
    have hmb := (BoolePoset_le.mp hm.2.2.1).2.2
    exact BoolePoset_le.mpr ⟨(BoolePoset_le.mp hm.2.1).1, hab, XBOOLE_1.th19 hma hmb⟩
  exact hB.1.2.2.2.2 _ _ hm.1 hab' h2 h1

private theorem BoolePoset_join {X a b : TarskiSet.{u}} (ha : a ⊆ X) (hb : b ⊆ X) :
    LATTICE3.posetJoin (YELLOW_1.BoolePoset X) a b = a ∪ b := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have ha' : a ∈ (YELLOW_1.BoolePoset X).carrier := by rw [BoolePoset_carrier]; exact mem_bool_iff.mpr ha
  have hb' : b ∈ (YELLOW_1.BoolePoset X).carrier := by rw [BoolePoset_carrier]; exact mem_bool_iff.mpr hb
  have hj := LATTICE3.posetJoin_spec hB.1.2.1 ha' hb'
  have hab : a ∪ b ⊆ X := XBOOLE_1.th8 ha hb
  have hab' : a ∪ b ∈ (YELLOW_1.BoolePoset X).carrier := by rw [BoolePoset_carrier]; exact mem_bool_iff.mpr hab
  have h1 : ORDERS_2.le (YELLOW_1.BoolePoset X) (LATTICE3.posetJoin (YELLOW_1.BoolePoset X) a b) (a ∪ b) :=
    hj.2.2.2 (a ∪ b) hab'
      (BoolePoset_le.mpr ⟨ha, hab, XBOOLE_1.th7⟩)
      (BoolePoset_le.mpr ⟨hb, hab, sub_union_right⟩)
  have h2 : ORDERS_2.le (YELLOW_1.BoolePoset X) (a ∪ b) (LATTICE3.posetJoin (YELLOW_1.BoolePoset X) a b) := by
    have hja := (BoolePoset_le.mp hj.2.1).2.2
    have hjb := (BoolePoset_le.mp hj.2.2.1).2.2
    exact BoolePoset_le.mpr ⟨hab, (BoolePoset_le.mp hj.2.1).2.1, XBOOLE_1.th8 hja hjb⟩
  exact hB.1.2.2.2.2 _ _ hj.1 hab' h1 h2

private theorem BoolePoset_Bottom (X : TarskiSet.{u}) :
    YELLOW_0.Bottom (YELLOW_1.BoolePoset X) = (∅ : TarskiSet.{u}) := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have ha := hB.1.2.2.2.2
  have h0 : (∅ : TarskiSet.{u}) ∈ (YELLOW_1.BoolePoset X).carrier := by
    rw [BoolePoset_carrier]; exact mem_bool_iff.mpr XBOOLE_1.th2
  have hBm := Bottom_mem hB.2.1.1 ha
  exact ha _ _ hBm h0 (YELLOW_0.th44 hB.2.1.1 ha h0)
    (BoolePoset_le.mpr ⟨XBOOLE_1.th2, mem_bool_iff.mp (BoolePoset_carrier X ▸ hBm), XBOOLE_1.th2⟩)

private theorem BoolePoset_Top (X : TarskiSet.{u}) :
    YELLOW_0.Top (YELLOW_1.BoolePoset X) = X := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have ha := hB.1.2.2.2.2
  have hX : X ∈ (YELLOW_1.BoolePoset X).carrier := by
    rw [BoolePoset_carrier]; exact mem_bool_iff.mpr (fun _ h => h)
  have hTm := Top_mem hB.2.1.2 ha
  exact ha _ _ hTm hX
    (BoolePoset_le.mpr ⟨mem_bool_iff.mp (BoolePoset_carrier X ▸ hTm), fun _ h => h,
      mem_bool_iff.mp (BoolePoset_carrier X ▸ hTm)⟩)
    (YELLOW_0.th45 hB.2.1.2 ha hX)

private theorem singleton_exInfOf {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) : YELLOW_0.exInfOf (TARSKI.singleton x) L :=
  ((YELLOW_0.th31 hP.2.2 hx (TARSKI.singleton x)).mpr
    ⟨fun _ _ hc => (mem_singleton_iff.mp hc) ▸ hP.1 x hx,
     fun _ _ hcb => hcb x hx (mem_singleton_iff.mpr rfl)⟩).2

private theorem singleton_exSupOf {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) : YELLOW_0.exSupOf (TARSKI.singleton x) L :=
  ((YELLOW_0.th30 hP.2.2 hx (TARSKI.singleton x)).mpr
    ⟨fun _ _ hc => (mem_singleton_iff.mp hc) ▸ hP.1 x hx,
     fun _ _ hcb => hcb x hx (mem_singleton_iff.mpr rfl)⟩).2

private theorem finite_exInfOf {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hI : LATTICE3.withInfima L) {A : TarskiSet.{u}}
    (hA : A ⊆ L.carrier) (hAfin : FINSET_1.isFinite A) (hAne : A ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.exInfOf A L := by
  have hInd := FINSET_1.sch_Finite (A := A) (fun B => B ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exInfOf B L) hAfin
  apply hInd
  · intro hne; exact absurd rfl hne
  · intro x B hxA _ hih _
    have hxL : x ∈ L.carrier := hA _ hxA
    by_cases hB0 : B = (∅ : TarskiSet.{u})
    · rw [hB0, empty_union]; exact singleton_exInfOf hP hxL
    · have hexB := hih hB0
      have hBinfMem : YELLOW_0.inf B L ∈ L.carrier := (YELLOW_0.def10 hexB).1
      have hBinfLB := (YELLOW_0.def10 hexB).2.1
      have hBinfGLB := (YELLOW_0.def10 hexB).2.2.1
      have hm := LATTICE3.posetMeet_spec hI hBinfMem hxL
      refine ((YELLOW_0.th31 hP.2.2 hm.1 (B ∪ TARSKI.singleton x)).mpr ⟨?_, ?_⟩).2
      · intro c hc hcBx
        rcases mem_bunion_iff.mp hcBx with hcB | hcx
        · exact hP.2.1 _ _ _ hm.1 hBinfMem hc hm.2.1 (hBinfLB c hc hcB)
        · exact (mem_singleton_iff.mp hcx) ▸ hm.2.2.1
      · intro c hc hcb
        exact hm.2.2.2 c hc
          (hBinfGLB c hc (fun b hb hbB => hcb b hb (mem_bunion_iff.mpr (Or.inl hbB))))
          (hcb x hxL (mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))))
  · exact hAne

private theorem finite_exSupOf {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) {A : TarskiSet.{u}}
    (hA : A ⊆ L.carrier) (hAfin : FINSET_1.isFinite A) (hAne : A ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.exSupOf A L := by
  have hInd := FINSET_1.sch_Finite (A := A) (fun B => B ≠ (∅ : TarskiSet.{u}) → YELLOW_0.exSupOf B L) hAfin
  apply hInd
  · intro hne; exact absurd rfl hne
  · intro x B hxA _ hih _
    have hxL : x ∈ L.carrier := hA _ hxA
    by_cases hB0 : B = (∅ : TarskiSet.{u})
    · rw [hB0, empty_union]; exact singleton_exSupOf hP hxL
    · have hexB := hih hB0
      have hBsupMem : YELLOW_0.sup B L ∈ L.carrier := (YELLOW_0.def9 hexB).1
      have hBsupUB := (YELLOW_0.def9 hexB).2.1
      have hBsupLUB := (YELLOW_0.def9 hexB).2.2.1
      have hj := LATTICE3.posetJoin_spec hS hBsupMem hxL
      refine ((YELLOW_0.th30 hP.2.2 hj.1 (B ∪ TARSKI.singleton x)).mpr ⟨?_, ?_⟩).2
      · intro c hc hcBx
        rcases mem_bunion_iff.mp hcBx with hcB | hcx
        · exact hP.2.1 _ _ _ hc hBsupMem hj.1 (hBsupUB c hc hcB) hj.2.1
        · exact (mem_singleton_iff.mp hcx) ▸ hj.2.2.1
      · intro c hc hcb
        exact hj.2.2.2 c hc
          (hBsupLUB c hc (fun b hb hbB => hcb b hb (mem_bunion_iff.mpr (Or.inl hbB))))
          (hcb x hxL (mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))))
  · exact hAne

private theorem inf_union_singleton {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hI : LATTICE3.withInfima L) {B x : TarskiSet.{u}}
    (hexB : YELLOW_0.exInfOf B L) (hx : x ∈ L.carrier) :
    YELLOW_0.inf (B ∪ TARSKI.singleton x) L = LATTICE3.posetMeet L (YELLOW_0.inf B L) x := by
  have hBinfMem : YELLOW_0.inf B L ∈ L.carrier := (YELLOW_0.def10 hexB).1
  have hBinfLB := (YELLOW_0.def10 hexB).2.1
  have hBinfGLB := (YELLOW_0.def10 hexB).2.2.1
  have hm := LATTICE3.posetMeet_spec hI hBinfMem hx
  exact ((YELLOW_0.th31 hP.2.2 hm.1 (B ∪ TARSKI.singleton x)).mpr ⟨
    fun c hc hcBx => (mem_bunion_iff.mp hcBx).elim
      (fun hcB => hP.2.1 _ _ _ hm.1 hBinfMem hc hm.2.1 (hBinfLB c hc hcB))
      (fun hcx => (mem_singleton_iff.mp hcx) ▸ hm.2.2.1),
    fun c hc hcb => hm.2.2.2 c hc
      (hBinfGLB c hc (fun b hb hbB => hcb b hb (mem_bunion_iff.mpr (Or.inl hbB))))
      (hcb x hx (mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))))⟩).1.symm

private theorem sup_union_singleton {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) {B x : TarskiSet.{u}}
    (hexB : YELLOW_0.exSupOf B L) (hx : x ∈ L.carrier) :
    YELLOW_0.sup (B ∪ TARSKI.singleton x) L = LATTICE3.posetJoin L (YELLOW_0.sup B L) x := by
  have hBsupMem : YELLOW_0.sup B L ∈ L.carrier := (YELLOW_0.def9 hexB).1
  have hBsupUB := (YELLOW_0.def9 hexB).2.1
  have hBsupLUB := (YELLOW_0.def9 hexB).2.2.1
  have hj := LATTICE3.posetJoin_spec hS hBsupMem hx
  exact ((YELLOW_0.th30 hP.2.2 hj.1 (B ∪ TARSKI.singleton x)).mpr ⟨
    fun c hc hcBx => (mem_bunion_iff.mp hcBx).elim
      (fun hcB => hP.2.1 _ _ _ hc hBsupMem hj.1 (hBsupUB c hc hcB) hj.2.1)
      (fun hcx => (mem_singleton_iff.mp hcx) ▸ hj.2.2.1),
    fun c hc hcb => hj.2.2.2 c hc
      (hBsupLUB c hc (fun b hb hbB => hcb b hb (mem_bunion_iff.mpr (Or.inl hbB))))
      (hcb x hx (mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))))⟩).1.symm

private theorem opp_isLATTICE {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    WAYBEL_0.isLATTICE (YELLOW_7.opp L) := by
  have hP := hL.2.2
  have hPopp : ORDERS_2.isPoset (YELLOW_7.opp L) :=
    ⟨fun x hx => YELLOW_7.th2.1.mp (hP.1 x hx),
     fun x y z hx hy hz hxy hyz => YELLOW_7.th2.1.mp (hP.2.1 z y x hz hy hx (YELLOW_7.th2.1.mpr hyz) (YELLOW_7.th2.1.mpr hxy)),
     fun x y hx hy hxy hyx => hP.2.2 x y hx hy (YELLOW_7.th2.1.mpr hyx) (YELLOW_7.th2.1.mpr hxy)⟩
  have hIopp : LATTICE3.withInfima (YELLOW_7.opp L) := by
    refine ⟨hL.2.1.1, fun x y hx hy => ?_⟩
    have hj := LATTICE3.posetJoin_spec hL.2.1 hx hy
    exact ⟨LATTICE3.posetJoin L x y, hj.1, YELLOW_7.th2.1.mp hj.2.1, YELLOW_7.th2.1.mp hj.2.2.1,
      fun c hc hcx hcy => YELLOW_7.th2.1.mp (hj.2.2.2 c hc (YELLOW_7.th2.1.mpr hcx) (YELLOW_7.th2.1.mpr hcy))⟩
  have hSopp : LATTICE3.withSuprema (YELLOW_7.opp L) := by
    refine ⟨hL.1.1, fun x y hx hy => ?_⟩
    have hm := LATTICE3.posetMeet_spec hL.1 hx hy
    exact ⟨LATTICE3.posetMeet L x y, hm.1, YELLOW_7.th2.1.mp hm.2.1, YELLOW_7.th2.1.mp hm.2.2.1,
      fun c hc hcx hcy => YELLOW_7.th2.1.mp (hm.2.2.2 c hc (YELLOW_7.th2.1.mpr hcx) (YELLOW_7.th2.1.mpr hcy))⟩
  exact ⟨hIopp, hSopp, hPopp⟩

private theorem mem_Intersect_iff {X Z z : TarskiSet.{u}} (hZ : Z ⊆ ZFMISC_1.bool X) :
    z ∈ SETFAM_1.Intersect X Z ↔ z ∈ X ∧ ∀ Y, Y ∈ Z → z ∈ Y := by
  have hSF : SETFAM_1.isSubsetFamily Z X := hZ
  constructor
  · intro hz
    have hzX : z ∈ X := by
      by_cases hZ0 : Z = (∅ : TarskiSet.{u})
      · rw [hZ0, SETFAM_1.def9_empty] at hz; exact hz
      · rw [SETFAM_1.def9 hZ0] at hz
        obtain ⟨Y, hYZ⟩ := XBOOLE_0.th7 hZ0
        exact (mem_bool_iff.mp (hZ Y hYZ)) z ((SETFAM_1.def1 hZ0).mp hz Y hYZ)
    exact ⟨hzX, (SETFAM_1.th43 hSF hzX).mp hz⟩
  · rintro ⟨hzX, hall⟩
    exact (SETFAM_1.th43 hSF hzX).mpr hall

/-! ## Preliminaries & BoolePoset (Th1–Th11) -/

/-- WAYBEL_7:1: In a complete lattice, X ⊆ Y → ⋁ X ≤ ⋁ Y ∧ ⋀ X ≥ ⋀ Y. -/
theorem th1 {L : RelStr.{u}} (hC : LATTICE3.isCompletePoset L) (hP : ORDERS_2.isPoset L)
    {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    ORDERS_2.le L (YELLOW_0.sup X L) (YELLOW_0.sup Y L) ∧
      ORDERS_2.le L (YELLOW_0.inf Y L) (YELLOW_0.inf X L) :=
  ⟨YELLOW_0.th34 hXY (YELLOW_0.th17 hC hP.2.2 X).1 (YELLOW_0.th17 hC hP.2.2 Y).1,
   YELLOW_0.th35 hXY (YELLOW_0.th17 hC hP.2.2 X).2 (YELLOW_0.th17 hC hP.2.2 Y).2⟩

/-- WAYBEL_7:2: the carrier of BoolePoset X = bool X. -/
theorem th2 (X : TarskiSet.{u}) :
    (YELLOW_1.BoolePoset X).carrier = ZFMISC_1.bool X :=
  BoolePoset_carrier X

/-- WAYBEL_7:3: A bounded antisymmetric non-empty RelStr is trivial iff Top L = Bottom L. -/
theorem th3 {L : RelStr.{u}} (hb : YELLOW_0.isBounded L) (ha : ORDERS_2.isAntisymmetric L)
    (_hne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    STRUCT_0.isTrivial L.toOneSorted ↔ YELLOW_0.Top L = YELLOW_0.Bottom L := by
  constructor
  · intro htriv
    exact htriv _ _ (Top_mem hb.2 ha) (Bottom_mem hb.1 ha)
  · intro hTB x y hx hy
    have hBx : ORDERS_2.le L (YELLOW_0.Bottom L) x := YELLOW_0.th44 hb.1 ha hx
    have hxT : ORDERS_2.le L x (YELLOW_0.Top L) := YELLOW_0.th45 hb.2 ha hx
    have hBy : ORDERS_2.le L (YELLOW_0.Bottom L) y := YELLOW_0.th44 hb.1 ha hy
    have hyT : ORDERS_2.le L y (YELLOW_0.Top L) := YELLOW_0.th45 hb.2 ha hy
    rw [hTB] at hxT hyT
    have hB := Bottom_mem hb.1 ha
    exact (ha x (YELLOW_0.Bottom L) hx hB hxT hBx).trans
      (ha y (YELLOW_0.Bottom L) hy hB hyT hBy).symm

/-- Registration: BoolePoset X is Boolean. -/
theorem BoolePoset_isBoolean (X : TarskiSet.{u}) : WAYBEL_1.isBoolean (YELLOW_1.BoolePoset X) :=
  WAYBEL_1.BoolePoset_isBoolean X

/-- Registration: For non-empty X, BoolePoset X is non-trivial. -/
theorem BoolePoset_nonTrivial {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ¬ STRUCT_0.isTrivial (YELLOW_1.BoolePoset X).toOneSorted := by
  intro htriv
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have hcarne : (YELLOW_1.BoolePoset X).carrier ≠ (∅ : TarskiSet.{u}) := fun h => by
    have h0 : (∅ : TarskiSet.{u}) ∈ (YELLOW_1.BoolePoset X).carrier := by
      rw [BoolePoset_carrier]; exact mem_bool_iff.mpr XBOOLE_1.th2
    rw [h] at h0; exact not_mem_empty _ h0
  have hTB := (th3 hB.2.1 hB.1.2.2.2.2 hcarne).mp htriv
  rw [BoolePoset_Top, BoolePoset_Bottom] at hTB
  exact hne hTB

/-- WAYBEL_7:4: In a lower-bounded Poset, a Filter F is proper iff Bottom L ∉ F. -/
theorem th4 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hlb : YELLOW_0.isLowerBounded L)
    {F : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F) :
    SUBSET_1.isProper F L.carrier ↔ YELLOW_0.Bottom L ∉ F := by
  constructor
  · intro hprop hmem
    apply hprop
    apply TARSKI.extensionality; intro x
    constructor
    · exact fun hx => hF.1 x hx
    · intro hx
      exact hF.2.2.1 (YELLOW_0.Bottom L) x (Bottom_mem hlb hP.2.2) hx hmem (YELLOW_0.th44 hlb hP.2.2 hx)
  · intro hnot heq
    have hB := Bottom_mem hlb hP.2.2
    rw [← heq] at hB
    exact hnot hB

/-- Registration: There exists a non-trivial Boolean LATTICE. -/
theorem exists_nonTrivial_Boolean_LATTICE :
    ∃ L : RelStr.{u}, ¬ STRUCT_0.isTrivial L.toOneSorted ∧ WAYBEL_1.isBoolean L := by
  refine ⟨YELLOW_1.BoolePoset (TARSKI.singleton (∅ : TarskiSet.{u})), ?_, WAYBEL_1.BoolePoset_isBoolean _⟩
  apply BoolePoset_nonTrivial
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := mem_singleton_iff.mpr rfl
  rw [h] at h0; exact not_mem_empty _ h0

/-- Registration: Every upper-bounded non-trivial Poset has a proper Filter. -/
theorem exists_proper_Filter {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hub : YELLOW_0.isUpperBounded L) (hnt : ¬ STRUCT_0.isTrivial L.toOneSorted) :
    ∃ F : TarskiSet.{u}, WAYBEL_0.isFilter L F ∧ SUBSET_1.isProper F L.carrier := by
  have hT := Top_mem hub hP.2.2
  have huf := WAYBEL_0.uparrowPt_nonempty_filtered hP.1 hT
  have hsub : WAYBEL_0.uparrowPt L (YELLOW_0.Top L) ⊆ L.carrier := fun x hx =>
    ((AXIOMS.sep_iff _ _ x).mp hx).1
  have hup : WAYBEL_0.isUpper L (WAYBEL_0.uparrowPt L (YELLOW_0.Top L)) :=
    fun a b haL hbL ha hab =>
      (WAYBEL_0.th18 hT hbL).mpr (hP.2.1 _ a b hT haL hbL ((WAYBEL_0.th18 hT haL).mp ha) hab)
  have hF : WAYBEL_0.isFilter L (WAYBEL_0.uparrowPt L (YELLOW_0.Top L)) :=
    ⟨hsub, huf.1, hup, huf.2⟩
  refine ⟨WAYBEL_0.uparrowPt L (YELLOW_0.Top L), hF, fun heq => hnt ?_⟩
  intro x y hx hy
  have hTx := (WAYBEL_0.th18 hT hx).mp (heq ▸ hx)
  have hTy := (WAYBEL_0.th18 hT hy).mp (heq ▸ hy)
  exact (hP.2.2 x (YELLOW_0.Top L) hx hT (YELLOW_0.th45 hub hP.2.2 hx) hTx).trans
    (hP.2.2 y (YELLOW_0.Top L) hy hT (YELLOW_0.th45 hub hP.2.2 hy) hTy).symm

/-- WAYBEL_7:5: In BoolePoset X, 'not' a = X  a. -/
theorem th5 {X a : TarskiSet.{u}} (ha : a ∈ (YELLOW_1.BoolePoset X).carrier) :
    WAYBEL_1.neg (YELLOW_1.BoolePoset X) a = X \ a := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have hH := WAYBEL_1.Boolean_isHeyting hB
  have haSub : a ⊆ X := mem_bool_iff.mp (BoolePoset_carrier X ▸ ha)
  have hnegMem := WAYBEL_1.neg_mem hH hB.2.1.1 ha
  have hnegSub : WAYBEL_1.neg (YELLOW_1.BoolePoset X) a ⊆ X :=
    mem_bool_iff.mp (BoolePoset_carrier X ▸ hnegMem)
  have hnegComp : WAYBEL_1.isComplementOf (YELLOW_1.BoolePoset X) (WAYBEL_1.neg (YELLOW_1.BoolePoset X) a) a :=
    WAYBEL_1.th86 hB.2.1 hH (((WAYBEL_1.th87 hB.1 hB.2.1).mp hB.2.2).2) ha
  have hun : a ∪ WAYBEL_1.neg (YELLOW_1.BoolePoset X) a = X := by
    rw [← BoolePoset_join haSub hnegSub, hnegComp.1, BoolePoset_Top]
  have hin : a ∩ WAYBEL_1.neg (YELLOW_1.BoolePoset X) a = (∅ : TarskiSet.{u}) := by
    rw [← BoolePoset_meet haSub hnegSub, hnegComp.2, BoolePoset_Bottom]
  apply TARSKI.extensionality; intro z
  rw [mem_sdiff_iff]
  constructor
  · intro hz
    refine ⟨hnegSub z hz, fun hza => ?_⟩
    have h0 : z ∈ a ∩ WAYBEL_1.neg (YELLOW_1.BoolePoset X) a := mem_binter_iff.mpr ⟨hza, hz⟩
    rw [hin] at h0; exact not_mem_empty _ h0
  · intro ⟨hzX, hzna⟩
    rw [← hun] at hzX
    exact (mem_bunion_iff.mp hzX).resolve_left hzna

/-- WAYBEL_7:6: Y ⊆ BoolePoset X is lower iff ∀ x y, x ⊆ y → y ∈ Y → x ∈ Y. -/
theorem th6 {X Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier) :
    WAYBEL_0.isLower (YELLOW_1.BoolePoset X) Y ↔
      ∀ x y, x ⊆ y → y ∈ Y → x ∈ Y := by
  constructor
  · intro hlow x y hxy hy
    have hySub : y ⊆ X := mem_bool_iff.mp (BoolePoset_carrier X ▸ hY y hy)
    have hxSub : x ⊆ X := XBOOLE_1.th1 hxy hySub
    have hx : x ∈ (YELLOW_1.BoolePoset X).carrier := by
      rw [BoolePoset_carrier]; exact mem_bool_iff.mpr hxSub
    exact hlow y x (hY y hy) hx hy (BoolePoset_le.mpr ⟨hxSub, hySub, hxy⟩)
  · intro hall y x _ _ hy hxy
    exact hall x y (BoolePoset_le.mp hxy).2.2 hy

/-- WAYBEL_7:7: Y ⊆ BoolePoset X is upper iff ∀ x y, x ⊆ y → y ⊆ X → x ∈ Y → y ∈ Y. -/
theorem th7 {X Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier) :
    WAYBEL_0.isUpper (YELLOW_1.BoolePoset X) Y ↔
      ∀ x y, x ⊆ y → y ⊆ X → x ∈ Y → y ∈ Y := by
  constructor
  · intro hup x y hxy hySub hx
    have hxSub : x ⊆ X := mem_bool_iff.mp (BoolePoset_carrier X ▸ hY x hx)
    have hy : y ∈ (YELLOW_1.BoolePoset X).carrier := by
      rw [BoolePoset_carrier]; exact mem_bool_iff.mpr hySub
    exact hup x y (hY x hx) hy hx (BoolePoset_le.mpr ⟨hxSub, hySub, hxy⟩)
  · intro hall x y _ _ hx hxy
    exact hall x y (BoolePoset_le.mp hxy).2.2 (BoolePoset_le.mp hxy).2.1 hx

/-- WAYBEL_7:8: A lower subset Y of BoolePoset X is directed iff ∀ x y ∈ Y, x ∪ y ∈ Y. -/
theorem th8 {X Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier)
    (hlow : WAYBEL_0.isLower (YELLOW_1.BoolePoset X) Y) :
    WAYBEL_0.isDirected (YELLOW_1.BoolePoset X) Y ↔
      ∀ x y, x ∈ Y → y ∈ Y → x ∪ y ∈ Y := by
  constructor
  · intro hdir x y hx hy
    obtain ⟨z, _, hzY, hxz, hyz⟩ := hdir x y (hY x hx) (hY y hy) hx hy
    exact (th6 hY).mp hlow (x ∪ y) z (XBOOLE_1.th8 (BoolePoset_le.mp hxz).2.2 (BoolePoset_le.mp hyz).2.2) hzY
  · intro hall x y hxL hyL hx hy
    have hxy := hall x y hx hy
    have hxSub := mem_bool_iff.mp (BoolePoset_carrier X ▸ hxL)
    have hySub := mem_bool_iff.mp (BoolePoset_carrier X ▸ hyL)
    have hxySub : x ∪ y ⊆ X := XBOOLE_1.th8 hxSub hySub
    exact ⟨x ∪ y, hY _ hxy, hxy, BoolePoset_le.mpr ⟨hxSub, hxySub, XBOOLE_1.th7⟩,
      BoolePoset_le.mpr ⟨hySub, hxySub, sub_union_right⟩⟩

/-- WAYBEL_7:9: An upper subset Y of BoolePoset X is filtered iff ∀ x y ∈ Y, x ∩ y ∈ Y. -/
theorem th9 {X Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier)
    (hup : WAYBEL_0.isUpper (YELLOW_1.BoolePoset X) Y) :
    WAYBEL_0.isFiltered (YELLOW_1.BoolePoset X) Y ↔
      ∀ x y, x ∈ Y → y ∈ Y → x ∩ y ∈ Y := by
  constructor
  · intro hfil x y hx hy
    obtain ⟨z, _, hzY, hzx, hzy⟩ := hfil x y (hY x hx) (hY y hy) hx hy
    have hxSub := mem_bool_iff.mp (BoolePoset_carrier X ▸ hY x hx)
    exact (th7 hY).mp hup z (x ∩ y)
      (XBOOLE_1.th19 (BoolePoset_le.mp hzx).2.2 (BoolePoset_le.mp hzy).2.2)
      (XBOOLE_1.th1 XBOOLE_1.th17 hxSub) hzY
  · intro hall x y hxL hyL hx hy
    have hxy := hall x y hx hy
    have hxSub := mem_bool_iff.mp (BoolePoset_carrier X ▸ hxL)
    have hySub := mem_bool_iff.mp (BoolePoset_carrier X ▸ hyL)
    have hxySub : x ∩ y ⊆ X := XBOOLE_1.th1 XBOOLE_1.th17 hxSub
    exact ⟨x ∩ y, hY _ hxy, hxy, BoolePoset_le.mpr ⟨hxySub, hxSub, XBOOLE_1.th17⟩,
      BoolePoset_le.mpr ⟨hxySub, hySub, inter_sub_right⟩⟩

/-- WAYBEL_7:10: A non-empty lower subset Y of BoolePoset X is directed iff
for every finite Z ⊆ bool X with Z ⊆ Y, ⋃ Z ∈ Y. -/
theorem th10 {X Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier)
    (hne : Y ≠ (∅ : TarskiSet.{u})) (hlow : WAYBEL_0.isLower (YELLOW_1.BoolePoset X) Y) :
    WAYBEL_0.isDirected (YELLOW_1.BoolePoset X) Y ↔
      ∀ Z, FINSET_1.isFinite Z → Z ⊆ ZFMISC_1.bool X → Z ⊆ Y → TARSKI.union Z ∈ Y := by
  constructor
  · intro hdir Z hZfin _ hZY
    apply FINSET_1.sch_Finite (A := Z) (fun A => TARSKI.union A ∈ Y) hZfin
    · obtain ⟨y, hy⟩ := XBOOLE_0.th7 hne
      rw [ZFMISC_1.th2]
      exact (th6 hY).mp hlow ∅ y XBOOLE_1.th2 hy
    · intro x B hxZ _ hih
      rw [ZFMISC_1.th78, ZFMISC_1.th25]
      exact (th8 hY hlow).mp hdir (TARSKI.union B) x hih (hZY x hxZ)
  · intro hall
    apply (th8 hY hlow).mpr
    intro x y hx hy
    have hZfin : FINSET_1.isFinite (TARSKI.upair x y) := FINSET_1.upair_isFinite x y
    have hZsub : TARSKI.upair x y ⊆ Y := fun z hz => (mem_upair_iff.mp hz).elim (· ▸ hx) (· ▸ hy)
    have hZbool : TARSKI.upair x y ⊆ ZFMISC_1.bool X := fun z hz =>
      BoolePoset_carrier X ▸ hY z (hZsub z hz)
    have h := hall (TARSKI.upair x y) hZfin hZbool hZsub
    rwa [ZFMISC_1.th75] at h

/-- WAYBEL_7:11: A non-empty upper subset Y of BoolePoset X is filtered iff
for every finite Z ⊆ bool X with Z ⊆ Y, Intersect X Z ∈ Y. -/
theorem th11 {X Y : TarskiSet.{u}} (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier)
    (hne : Y ≠ (∅ : TarskiSet.{u})) (hup : WAYBEL_0.isUpper (YELLOW_1.BoolePoset X) Y) :
    WAYBEL_0.isFiltered (YELLOW_1.BoolePoset X) Y ↔
      ∀ Z, FINSET_1.isFinite Z → Z ⊆ ZFMISC_1.bool X → Z ⊆ Y → SETFAM_1.Intersect X Z ∈ Y := by
  constructor
  · intro hfil Z hZfin hZbool hZY
    apply FINSET_1.sch_Finite (A := Z) (fun A => SETFAM_1.Intersect X A ∈ Y) hZfin
    · obtain ⟨y, hy⟩ := XBOOLE_0.th7 hne
      have hySub := mem_bool_iff.mp (BoolePoset_carrier X ▸ hY y hy)
      rw [SETFAM_1.def9_empty]
      exact (th7 hY).mp hup y X hySub (fun _ h => h) hy
    · intro x B hxZ hBZ hih
      have hBbool : B ⊆ ZFMISC_1.bool X := XBOOLE_1.th1 hBZ hZbool
      have hBxbool : B ∪ TARSKI.singleton x ⊆ ZFMISC_1.bool X := fun b hb =>
        (mem_bunion_iff.mp hb).elim (hBbool b) (fun hbx => (mem_singleton_iff.mp hbx) ▸ hZbool x hxZ)
      have hint : SETFAM_1.Intersect X (B ∪ TARSKI.singleton x) = SETFAM_1.Intersect X B ∩ x := by
        apply TARSKI.extensionality; intro z
        rw [mem_binter_iff, mem_Intersect_iff hBxbool, mem_Intersect_iff hBbool]
        constructor
        · intro ⟨hzX, hall⟩
          exact ⟨⟨hzX, fun b hb => hall b (mem_bunion_iff.mpr (Or.inl hb))⟩,
            hall x (mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))⟩
        · intro ⟨⟨hzX, hBall⟩, hzx⟩
          exact ⟨hzX, fun b hb => (mem_bunion_iff.mp hb).elim (hBall b) (fun hbx => (mem_singleton_iff.mp hbx) ▸ hzx)⟩
      rw [hint]
      exact (th9 hY hup).mp hfil (SETFAM_1.Intersect X B) x hih (hZY x hxZ)
  · intro hall
    apply (th9 hY hup).mpr
    intro x y hx hy
    have hZfin : FINSET_1.isFinite (TARSKI.upair x y) := FINSET_1.upair_isFinite x y
    have hZsub : TARSKI.upair x y ⊆ Y := fun z hz => (mem_upair_iff.mp hz).elim (· ▸ hx) (· ▸ hy)
    have hZbool : TARSKI.upair x y ⊆ ZFMISC_1.bool X := fun z hz =>
      BoolePoset_carrier X ▸ hY z (hZsub z hz)
    have h := hall (TARSKI.upair x y) hZfin hZbool hZsub
    have heq : SETFAM_1.Intersect X (TARSKI.upair x y) = x ∩ y := by
      have hxSub := mem_bool_iff.mp (BoolePoset_carrier X ▸ hY x hx)
      apply TARSKI.extensionality; intro z
      rw [mem_Intersect_iff hZbool, mem_binter_iff]
      constructor
      · intro ⟨_, hall⟩
        exact ⟨hall x (mem_upair_iff.mpr (Or.inl rfl)), hall y (mem_upair_iff.mpr (Or.inr rfl))⟩
      · intro ⟨hzx, hzy⟩
        exact ⟨hxSub z hzx, fun b hb => (mem_upair_iff.mp hb).elim (· ▸ hzx) (· ▸ hzy)⟩
    rwa [heq] at h

/-! ## Prime Ideals and Prime Filters (Def1–Def2, Th12–Th21) -/

/-- WAYBEL_7:def 1: An ideal I of a with_infima Poset L is prime iff
∀ x y ∈ L, x ∧ y ∈ I → x ∈ I ∨ y ∈ I. -/
def isPrimeIdeal (L : RelStr.{u}) (I : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → LATTICE3.posetMeet L x y ∈ I → x ∈ I ∨ y ∈ I

/-- WAYBEL_7:12: An ideal I is prime iff for every finite non-empty A ⊆ L, inf A ∈ I → ∃ a ∈ A, a ∈ I. -/
theorem th12 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {I : TarskiSet.{u}} (_hId : WAYBEL_0.isIdeal L I) :
    isPrimeIdeal L I ↔
      ∀ A, A ⊆ L.carrier → FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) →
        YELLOW_0.inf A L ∈ I → ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ a ∈ I := by
  constructor
  · intro hpr A hAL hAfin hAne hinf
    apply FINSET_1.sch_Finite (A := A) (fun B => B ≠ (∅ : TarskiSet.{u}) →
      YELLOW_0.inf B L ∈ I → ∃ a, a ∈ L.carrier ∧ a ∈ B ∧ a ∈ I) hAfin
    · intro hne _; exact absurd rfl hne
    · intro x B hxA hBA hih _ hinfBx
      have hxL : x ∈ L.carrier := hAL x hxA
      by_cases hB0 : B = (∅ : TarskiSet.{u})
      · rw [hB0, empty_union, (YELLOW_0.th39 hP.1 hP.2.2 hxL).2] at hinfBx
        exact ⟨x, hxL, mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)), hinfBx⟩
      · have hBfin : FINSET_1.isFinite B := FINSET_1.subset_isFinite hBA hAfin
        have hexB := finite_exInfOf hP hI (XBOOLE_1.th1 hBA hAL) hBfin hB0
        rw [inf_union_singleton hP hI hexB hxL] at hinfBx
        have hBinfMem : YELLOW_0.inf B L ∈ L.carrier := (YELLOW_0.def10 hexB).1
        rcases hpr (YELLOW_0.inf B L) x hBinfMem hxL hinfBx with hBI | hxI
        · obtain ⟨a, haL, haB, haI⟩ := hih hB0 hBI
          exact ⟨a, haL, mem_bunion_iff.mpr (Or.inl haB), haI⟩
        · exact ⟨x, hxL, mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)), hxI⟩
    · exact hAne
    · exact hinf
  · intro hall x y hx hy hxy
    have hAsub : TARSKI.upair x y ⊆ L.carrier := fun z hz => (mem_upair_iff.mp hz).elim (· ▸ hx) (· ▸ hy)
    have hAfin : FINSET_1.isFinite (TARSKI.upair x y) := FINSET_1.upair_isFinite x y
    have hAne : TARSKI.upair x y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : x ∈ TARSKI.upair x y := mem_upair_iff.mpr (Or.inl rfl)
      rw [h] at h0; exact not_mem_empty _ h0
    have ⟨hinf, _⟩ := inf_upair_eq_posetMeet hP.2.2 hI hx hy
    rw [← hinf] at hxy
    obtain ⟨a, _, haA, haI⟩ := hall (TARSKI.upair x y) hAsub hAfin hAne hxy
    rcases mem_upair_iff.mp haA with rfl | rfl
    · exact Or.inl haI
    · exact Or.inr haI

/-- Registration: Every LATTICE has a prime ideal (namely L.carrier). -/
theorem exists_prime_Ideal {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ I : TarskiSet.{u}, WAYBEL_0.isIdeal L I ∧ isPrimeIdeal L I := by
  refine ⟨L.carrier, ⟨fun _ h => h, hne, fun _ _ _ hb _ _ => hb, fun x y hx hy _ _ => ?_⟩,
    fun x _ hx _ _ => Or.inl hx⟩
  have hj := LATTICE3.posetJoin_spec hL.2.1 hx hy
  exact ⟨LATTICE3.posetJoin L x y, hj.1, hj.1, hj.2.1, hj.2.2.1⟩

/-- WAYBEL_7:13: Prime ideals are invariant under equality of RelStr. -/
theorem th13 {L1 L2 : RelStr.{u}} (heq : L1 = L2) {x : TarskiSet.{u}}
    (h : WAYBEL_0.isIdeal L1 x ∧ isPrimeIdeal L1 x) :
    WAYBEL_0.isIdeal L2 x ∧ isPrimeIdeal L2 x := heq ▸ h

/-- WAYBEL_7:def 2: A filter F of a with_suprema Poset L is prime iff
∀ x y ∈ L, x ∨ y ∈ F → x ∈ F ∨ y ∈ F. -/
def isPrimeFilter (L : RelStr.{u}) (F : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ L.carrier → y ∈ L.carrier → LATTICE3.posetJoin L x y ∈ F → x ∈ F ∨ y ∈ F

/-- WAYBEL_7:14: A filter F is prime iff for every finite non-empty A ⊆ L, sup A ∈ F → ∃ a ∈ A, a ∈ F. -/
theorem th14 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {F : TarskiSet.{u}} (_hF : WAYBEL_0.isFilter L F) :
    isPrimeFilter L F ↔
      ∀ A, A ⊆ L.carrier → FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) →
        YELLOW_0.sup A L ∈ F → ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ a ∈ F := by
  constructor
  · intro hpr A hAL hAfin hAne hsup
    apply FINSET_1.sch_Finite (A := A) (fun B => B ≠ (∅ : TarskiSet.{u}) →
      YELLOW_0.sup B L ∈ F → ∃ a, a ∈ L.carrier ∧ a ∈ B ∧ a ∈ F) hAfin
    · intro hne _; exact absurd rfl hne
    · intro x B hxA hBA hih _ hsupBx
      have hxL : x ∈ L.carrier := hAL x hxA
      by_cases hB0 : B = (∅ : TarskiSet.{u})
      · rw [hB0, empty_union, (YELLOW_0.th39 hP.1 hP.2.2 hxL).1] at hsupBx
        exact ⟨x, hxL, mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)), hsupBx⟩
      · have hBfin : FINSET_1.isFinite B := FINSET_1.subset_isFinite hBA hAfin
        have hexB := finite_exSupOf hP hS (XBOOLE_1.th1 hBA hAL) hBfin hB0
        rw [sup_union_singleton hP hS hexB hxL] at hsupBx
        have hBsupMem : YELLOW_0.sup B L ∈ L.carrier := (YELLOW_0.def9 hexB).1
        rcases hpr (YELLOW_0.sup B L) x hBsupMem hxL hsupBx with hBF | hxF
        · obtain ⟨a, haL, haB, haF⟩ := hih hB0 hBF
          exact ⟨a, haL, mem_bunion_iff.mpr (Or.inl haB), haF⟩
        · exact ⟨x, hxL, mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)), hxF⟩
    · exact hAne
    · exact hsup
  · intro hall x y hx hy hxy
    have hAsub : TARSKI.upair x y ⊆ L.carrier := fun z hz => (mem_upair_iff.mp hz).elim (· ▸ hx) (· ▸ hy)
    have hAfin : FINSET_1.isFinite (TARSKI.upair x y) := FINSET_1.upair_isFinite x y
    have hAne : TARSKI.upair x y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : x ∈ TARSKI.upair x y := mem_upair_iff.mpr (Or.inl rfl)
      rw [h] at h0; exact not_mem_empty _ h0
    have ⟨hsup, _⟩ := sup_upair_eq_posetJoin hP.2.2 hS hx hy
    rw [← hsup] at hxy
    obtain ⟨a, _, haA, haF⟩ := hall (TARSKI.upair x y) hAsub hAfin hAne hxy
    rcases mem_upair_iff.mp haA with rfl | rfl
    · exact Or.inl haF
    · exact Or.inr haF

/-- Registration: Every LATTICE has a prime filter (namely L.carrier). -/
theorem exists_prime_Filter {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ F : TarskiSet.{u}, WAYBEL_0.isFilter L F ∧ isPrimeFilter L F := by
  refine ⟨L.carrier, ⟨fun _ h => h, hne, fun _ _ _ hb _ _ => hb, fun x y hx hy _ _ => ?_⟩,
    fun x _ hx _ _ => Or.inl hx⟩
  have hm := LATTICE3.posetMeet_spec hL.1 hx hy
  exact ⟨LATTICE3.posetMeet L x y, hm.1, hm.1, hm.2.1, hm.2.2.1⟩

/-- WAYBEL_7:15: Prime filters are invariant under equality of RelStr. -/
theorem th15 {L1 L2 : RelStr.{u}} (heq : L1 = L2) {x : TarskiSet.{u}}
    (h : WAYBEL_0.isFilter L1 x ∧ isPrimeFilter L1 x) :
    WAYBEL_0.isFilter L2 x ∧ isPrimeFilter L2 x := heq ▸ h

/-- WAYBEL_7:16: x is a prime ideal of L ↔ x is a prime filter of L opp. -/
theorem th16 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {x : TarskiSet.{u}} :
    (WAYBEL_0.isIdeal L x ∧ isPrimeIdeal L x) ↔
      (WAYBEL_0.isFilter (YELLOW_7.opp L) x ∧ isPrimeFilter (YELLOW_7.opp L) x) := by
  have hId : WAYBEL_0.isIdeal L x ↔ WAYBEL_0.isFilter (YELLOW_7.opp L) x :=
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, (YELLOW_7.th28 (L := L)).mp h3, (YELLOW_7.th26 (L := L)).mp h4⟩,
     fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, (YELLOW_7.th28 (L := L)).mpr h3, (YELLOW_7.th26 (L := L)).mpr h4⟩⟩
  constructor
  · rintro ⟨hI, hpr⟩
    refine ⟨hId.mp hI, fun a b ha hb hab => ?_⟩
    rw [← YELLOW_7.th21 hL.2.2 hL.1 ha hb] at hab
    exact hpr a b ha hb hab
  · rintro ⟨hF, hpr⟩
    refine ⟨hId.mpr hF, fun a b ha hb hab => ?_⟩
    rw [YELLOW_7.th21 hL.2.2 hL.1 ha hb] at hab
    exact hpr a b ha hb hab

/-- WAYBEL_7:17: x is a prime filter of L ↔ x is a prime ideal of L opp. -/
theorem th17 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {x : TarskiSet.{u}} :
    (WAYBEL_0.isFilter L x ∧ isPrimeFilter L x) ↔
      (WAYBEL_0.isIdeal (YELLOW_7.opp L) x ∧ isPrimeIdeal (YELLOW_7.opp L) x) := by
  have h := th16 (L := YELLOW_7.opp L) (opp_isLATTICE hL) (x := x)
  rw [YELLOW_7.opp_opp] at h
  exact h.symm

/-- WAYBEL_7:18: An ideal I of a with_infima Poset L is prime iff LI is a Filter of L or LI = ∅. -/
theorem th18 {L : RelStr.{u}} (_hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {I : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I) :
    isPrimeIdeal L I ↔ WAYBEL_0.isFilter L (L.carrier \ I) ∨ L.carrier \ I = (∅ : TarskiSet.{u}) := by
  constructor
  · intro hpr
    by_cases h0 : L.carrier \ I = (∅ : TarskiSet.{u})
    · exact Or.inr h0
    · left
      refine ⟨XBOOLE_1.th36, h0, ?_, ?_⟩
      · intro a b haL hbL ha hab
        exact mem_sdiff_iff.mpr ⟨hbL, fun hbI => (mem_sdiff_iff.mp ha).2 (hId.2.2.1 b a hbL haL hbI hab)⟩
      · intro a b haL hbL ha hb
        have hm := LATTICE3.posetMeet_spec hI haL hbL
        refine ⟨LATTICE3.posetMeet L a b, hm.1, mem_sdiff_iff.mpr ⟨hm.1, fun hmI => ?_⟩, hm.2.1, hm.2.2.1⟩
        rcases hpr a b haL hbL hmI with haI | hbI
        · exact (mem_sdiff_iff.mp ha).2 haI
        · exact (mem_sdiff_iff.mp hb).2 hbI
  · rintro (hF | h0) x y hx hy hxy
    · exact Classical.byContradiction fun hnot => by
        have hxC : x ∈ L.carrier \ I := mem_sdiff_iff.mpr ⟨hx, fun h => hnot (Or.inl h)⟩
        have hyC : y ∈ L.carrier \ I := mem_sdiff_iff.mpr ⟨hy, fun h => hnot (Or.inr h)⟩
        obtain ⟨z, hzL, hzC, hzx, hzy⟩ := hF.2.2.2 x y hx hy hxC hyC
        have hm := LATTICE3.posetMeet_spec hI hx hy
        have hzm : z ≤[L] LATTICE3.posetMeet L x y := hm.2.2.2 z hzL hzx hzy
        exact (mem_sdiff_iff.mp hzC).2 (hId.2.2.1 _ z hm.1 hzL hxy hzm)
    · left
      exact Classical.byContradiction fun hxI => by
        have hmem : x ∈ L.carrier \ I := mem_sdiff_iff.mpr ⟨hx, hxI⟩
        rw [h0] at hmem; exact not_mem_empty _ hmem

/-- WAYBEL_7:19: In a LATTICE L, an ideal I is prime iff I ∈ PRIME (InclPoset (Ids L)). -/
theorem th19 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {I : TarskiSet.{u}}
    (hId : WAYBEL_0.isIdeal L I) :
    isPrimeIdeal L I ↔ I ∈ WAYBEL_6.PRIME (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
  have hImem : I ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hId.1, hId⟩
  have hInter_isIdeal : ∀ A B, WAYBEL_0.isIdeal L A → WAYBEL_0.isIdeal L B → WAYBEL_0.isIdeal L (A ∩ B) := by
    intro A B hAid hBid
    refine ⟨XBOOLE_1.th1 XBOOLE_1.th17 hAid.1, ?_, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAid.2.1
      obtain ⟨b, hb⟩ := XBOOLE_0.th7 hBid.2.1
      have hm := LATTICE3.posetMeet_spec hL.1 (hAid.1 a ha) (hBid.1 b hb)
      intro h0
      have hmem : LATTICE3.posetMeet L a b ∈ A ∩ B :=
        mem_binter_iff.mpr ⟨hAid.2.2.1 a _ (hAid.1 a ha) hm.1 ha hm.2.1,
          hBid.2.2.1 b _ (hBid.1 b hb) hm.1 hb hm.2.2.1⟩
      rw [h0] at hmem; exact not_mem_empty _ hmem
    · intro a b haL hbL hab hba
      exact mem_binter_iff.mpr ⟨hAid.2.2.1 a b haL hbL (mem_binter_iff.mp hab).1 hba,
        hBid.2.2.1 a b haL hbL (mem_binter_iff.mp hab).2 hba⟩
    · intro a b haL hbL ha hb
      have hj := LATTICE3.posetJoin_spec hL.2.1 haL hbL
      obtain ⟨c1, hc1L, hc1A, hac1, hbc1⟩ := hAid.2.2.2 a b haL hbL (mem_binter_iff.mp ha).1 (mem_binter_iff.mp hb).1
      obtain ⟨c2, hc2L, hc2B, hac2, hbc2⟩ := hBid.2.2.2 a b haL hbL (mem_binter_iff.mp ha).2 (mem_binter_iff.mp hb).2
      exact ⟨LATTICE3.posetJoin L a b, hj.1,
        mem_binter_iff.mpr ⟨hAid.2.2.1 c1 _ hc1L hj.1 hc1A (hj.2.2.2 c1 hc1L hac1 hbc1),
          hBid.2.2.1 c2 _ hc2L hj.1 hc2B (hj.2.2.2 c2 hc2L hac2 hbc2)⟩,
        hj.2.1, hj.2.2.1⟩
  have hIds_meet : ∀ J K, J ∈ WAYBEL_0.Ids L → K ∈ WAYBEL_0.Ids L →
      LATTICE3.posetMeet (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) J K = J ∩ K := by
    intro J K hJ hK
    have hJKid := hInter_isIdeal J K ((AXIOMS.sep_iff _ _ _).mp hJ).2 ((AXIOMS.sep_iff _ _ _).mp hK).2
    have hJKmem : J ∩ K ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hJKid.1, hJKid⟩
    have hP := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
    have hwithInf : LATTICE3.withInfima (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
      refine ⟨fun h0 => by have h0' : WAYBEL_0.Ids L = (∅ : TarskiSet.{u}) := h0; rw [h0'] at hJ; exact not_mem_empty _ hJ,
        fun A B hA hB => ?_⟩
      have hABid := hInter_isIdeal A B ((AXIOMS.sep_iff _ _ _).mp hA).2 ((AXIOMS.sep_iff _ _ _).mp hB).2
      have hABmem : A ∩ B ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hABid.1, hABid⟩
      refine ⟨A ∩ B, hABmem,
        YELLOW_1.InclPoset_le.mpr ⟨hABmem, hA, XBOOLE_1.th17⟩,
        YELLOW_1.InclPoset_le.mpr ⟨hABmem, hB, inter_sub_right⟩,
        fun C hC hCA hCB => YELLOW_1.InclPoset_le.mpr ⟨hC, hABmem,
          XBOOLE_1.th19 (YELLOW_1.InclPoset_le.mp hCA).2.2 (YELLOW_1.InclPoset_le.mp hCB).2.2⟩⟩
    have hm := LATTICE3.posetMeet_spec hwithInf hJ hK
    have h1 := hm.2.2.2 (J ∩ K) hJKmem
      (YELLOW_1.InclPoset_le.mpr ⟨hJKmem, hJ, XBOOLE_1.th17⟩)
      (YELLOW_1.InclPoset_le.mpr ⟨hJKmem, hK, inter_sub_right⟩)
    have h2 : ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
        (LATTICE3.posetMeet (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) J K) (J ∩ K) :=
      YELLOW_1.InclPoset_le.mpr ⟨hm.1, hJKmem,
        XBOOLE_1.th19 (YELLOW_1.InclPoset_le.mp hm.2.1).2.2 (YELLOW_1.InclPoset_le.mp hm.2.2.1).2.2⟩
    exact hP.2.2 _ _ hm.1 hJKmem h2 h1
  rw [WAYBEL_6.mem_PRIME]
  constructor
  · intro hpr
    refine ⟨hImem, fun J K hJ hK hle => ?_⟩
    rw [hIds_meet J K hJ hK, YELLOW_1.InclPoset_le] at hle
    have hJid : WAYBEL_0.isIdeal L J := ((AXIOMS.sep_iff _ _ _).mp hJ).2
    have hKid : WAYBEL_0.isIdeal L K := ((AXIOMS.sep_iff _ _ _).mp hK).2
    by_cases hJI : J ⊆ I
    · exact Or.inl (YELLOW_1.InclPoset_le.mpr ⟨hJ, hImem, hJI⟩)
    · right
      apply YELLOW_1.InclPoset_le.mpr
      refine ⟨hK, hImem, fun y hyK => ?_⟩
      have hex : ∃ x, x ∈ J ∧ x ∉ I :=
        Classical.byContradiction fun hnot => hJI fun x hxJ =>
          Classical.byContradiction fun hxI => hnot ⟨x, hxJ, hxI⟩
      obtain ⟨x, hxJ, hxI⟩ := hex
      have hxL := hJid.1 x hxJ
      have hyL := hKid.1 y hyK
      have hm := LATTICE3.posetMeet_spec hL.1 hxL hyL
      have hmJK : LATTICE3.posetMeet L x y ∈ J ∩ K :=
        mem_binter_iff.mpr ⟨hJid.2.2.1 x _ hxL hm.1 hxJ hm.2.1, hKid.2.2.1 y _ hyL hm.1 hyK hm.2.2.1⟩
      exact (hpr x y hxL hyL (hle.2.2 _ hmJK)).resolve_left hxI
  · rintro ⟨_, hpr⟩ x y hx hy hxy
    have hdown_id : ∀ a, a ∈ L.carrier → WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L a) := fun a ha =>
      let hdf := WAYBEL_0.downarrowPt_nonempty_directed hL.2.2.1 ha
      ⟨fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1, hdf.1,
       fun u v huL hvL hu hvu => (WAYBEL_0.th17 ha hvL).mpr (hL.2.2.2.1 v u a hvL huL ha hvu ((WAYBEL_0.th17 ha huL).mp hu)),
       hdf.2⟩
    have hdx_id := hdown_id x hx
    have hdy_id := hdown_id y hy
    have hdx : WAYBEL_0.downarrowPt L x ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hdx_id.1, hdx_id⟩
    have hdy : WAYBEL_0.downarrowPt L y ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hdy_id.1, hdy_id⟩
    have hle : ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
        (LATTICE3.posetMeet (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
          (WAYBEL_0.downarrowPt L x) (WAYBEL_0.downarrowPt L y)) I := by
      rw [hIds_meet _ _ hdx hdy]
      have hsub : WAYBEL_0.downarrowPt L x ∩ WAYBEL_0.downarrowPt L y ⊆ I := fun z hz => by
        have ⟨hzx, hzy⟩ := mem_binter_iff.mp hz
        have hzL := hdx_id.1 z hzx
        have hm := LATTICE3.posetMeet_spec hL.1 hx hy
        exact hId.2.2.1 _ z hm.1 hzL hxy
          (hm.2.2.2 z hzL ((WAYBEL_0.th17 hx hzL).mp hzx) ((WAYBEL_0.th17 hy hzL).mp hzy))
      have hmem : WAYBEL_0.downarrowPt L x ∩ WAYBEL_0.downarrowPt L y ∈ WAYBEL_0.Ids L := by
        have hid := hInter_isIdeal _ _ hdx_id hdy_id
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hid.1, hid⟩
      exact YELLOW_1.InclPoset_le.mpr ⟨hmem, hImem, hsub⟩
    rcases hpr _ _ hdx hdy hle with hxle | hyle
    · left
      exact (YELLOW_1.InclPoset_le.mp hxle).2.2 x ((WAYBEL_0.th17 hx hx).mpr (hL.2.2.1 x hx))
    · right
      exact (YELLOW_1.InclPoset_le.mp hyle).2.2 y ((WAYBEL_0.th17 hy hy).mpr (hL.2.2.1 y hy))

/-- WAYBEL_7:20: In a Boolean lattice, a Filter F is prime iff ∀ a ∈ L, a ∈ F ∨ 'not' a ∈ F. -/
theorem th20 {L : RelStr.{u}} (hB : WAYBEL_1.isBoolean L) {F : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter L F) :
    isPrimeFilter L F ↔ ∀ a, a ∈ L.carrier → a ∈ F ∨ WAYBEL_1.neg L a ∈ F := by
  have hH := WAYBEL_1.Boolean_isHeyting hB
  have hdn := ((WAYBEL_1.th87 hB.1 hB.2.1).mp hB.2.2).2
  have hTmem : YELLOW_0.Top L ∈ F := by
    obtain ⟨x, hxF⟩ := XBOOLE_0.th7 hF.2.1
    exact hF.2.2.1 x (YELLOW_0.Top L) (hF.1 x hxF) (Top_mem hB.2.1.2 hB.1.2.2.2.2) hxF
      (YELLOW_0.th45 hB.2.1.2 hB.1.2.2.2.2 (hF.1 x hxF))
  constructor
  · intro hpr a ha
    have hcomp := WAYBEL_1.th86 hB.2.1 hH hdn ha
    have hna := WAYBEL_1.neg_mem hH hB.2.1.1 ha
    have hjoin : LATTICE3.posetJoin L a (WAYBEL_1.neg L a) ∈ F := hcomp.1.symm ▸ hTmem
    exact hpr a _ ha hna hjoin
  · intro hall x y hx hy hxy
    rcases hall x hx with hxF | hnxF
    · exact Or.inl hxF
    · right
      have hnx := WAYBEL_1.neg_mem hH hB.2.1.1 hx
      have hcomp := WAYBEL_1.th86 hB.2.1 hH hdn hx
      have hP := hB.1.2.2
      have hI := hB.1.1
      have hS := hB.1.2.1
      have hj := LATTICE3.posetJoin_spec hS hx hy
      have hm1 := LATTICE3.posetMeet_spec hI hnx hj.1
      have hmem1 : LATTICE3.posetMeet L (WAYBEL_1.neg L x) (LATTICE3.posetJoin L x y) ∈ F := by
        obtain ⟨z, hzL, hzF, hznx, hzxy⟩ := hF.2.2.2 _ _ hnx hj.1 hnxF hxy
        exact hF.2.2.1 z _ hzL hm1.1 hzF (hm1.2.2.2 z hzL hznx hzxy)
      have hdist := hB.2.2.1 (WAYBEL_1.neg L x) x y hnx hx hy
      rw [hdist, posetMeet_comm hP hI hnx hx, hcomp.2] at hmem1
      have hm2 := LATTICE3.posetMeet_spec hI hnx hy
      have hBot := Bottom_mem hB.2.1.1 hP.2.2
      have hj2 := LATTICE3.posetJoin_spec hS hBot hm2.1
      have hle : LATTICE3.posetJoin L (YELLOW_0.Bottom L) (LATTICE3.posetMeet L (WAYBEL_1.neg L x) y) ≤[L] y :=
        hj2.2.2.2 y hy (YELLOW_0.th44 hB.2.1.1 hP.2.2 hy) hm2.2.2.1
      exact hF.2.2.1 _ y hj2.1 hy hmem1 hle

/-- WAYBEL_7:21: A Filter F of BoolePoset X is prime iff ∀ A ⊆ X, A ∈ F ∨ X  A ∈ F. -/
theorem th21 {X F : TarskiSet.{u}} (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F) :
    isPrimeFilter (YELLOW_1.BoolePoset X) F ↔ ∀ A, A ⊆ X → A ∈ F ∨ X \ A ∈ F := by
  rw [th20 (WAYBEL_1.BoolePoset_isBoolean X) hF]
  constructor
  · intro hall A hA
    have hAm : A ∈ (YELLOW_1.BoolePoset X).carrier := by rw [BoolePoset_carrier]; exact mem_bool_iff.mpr hA
    have h := hall A hAm
    rwa [th5 hAm] at h
  · intro hall a ha
    have h := hall a (mem_bool_iff.mp (BoolePoset_carrier X ▸ ha))
    rwa [th5 ha]

/-! ## Ultrafilters and Prime Ideal Theorem (Def3, Lm1–Lm2, Th22–Th26) -/

/-- WAYBEL_7:def 3: A filter F of a non-empty Poset L is ultra iff
F is proper and every filter G ⊇ F equals F or L.carrier. -/
def isUltra (L : RelStr.{u}) (F : TarskiSet.{u}) : Prop :=
  SUBSET_1.isProper F L.carrier ∧
    ∀ G, WAYBEL_0.isFilter L G → F ⊆ G → F = G ∨ G = L.carrier

/-- Registration: every ultra filter is proper. -/
theorem ultra_isProper {L : RelStr.{u}} {F : TarskiSet.{u}} (hu : isUltra L F) :
    SUBSET_1.isProper F L.carrier := hu.1

private theorem mem_uparrow_iff {L : RelStr.{u}} {X x : TarskiSet.{u}} :
    x ∈ WAYBEL_0.uparrow L X ↔ x ∈ L.carrier ∧ ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ y ≤[L] x := by
  unfold WAYBEL_0.uparrow
  rw [AXIOMS.sep_iff]
  exact ⟨fun ⟨hx, y, hyL, hyx, hyX⟩ => ⟨hx, y, hyL, hyX, hyx⟩,
         fun ⟨hx, y, hyL, hyX, hyx⟩ => ⟨hx, y, hyL, hyx, hyX⟩⟩

private theorem mem_downarrow_iff {L : RelStr.{u}} {X x : TarskiSet.{u}} :
    x ∈ WAYBEL_0.downarrow L X ↔ x ∈ L.carrier ∧ ∃ y, y ∈ L.carrier ∧ y ∈ X ∧ x ≤[L] y := by
  unfold WAYBEL_0.downarrow
  rw [AXIOMS.sep_iff]
  exact ⟨fun ⟨hx, y, hyL, hxy, hyX⟩ => ⟨hx, y, hyL, hyX, hxy⟩,
         fun ⟨hx, y, hyL, hyX, hxy⟩ => ⟨hx, y, hyL, hxy, hyX⟩⟩

private theorem filter_closed_meet {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {F x y : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F) (hx : x ∈ F) (hy : y ∈ F) :
    LATTICE3.posetMeet L x y ∈ F := by
  have hxL := hF.1 x hx
  have hyL := hF.1 y hy
  obtain ⟨z, hzL, hzF, hzx, hzy⟩ := hF.2.2.2 x y hxL hyL hx hy
  have hm := LATTICE3.posetMeet_spec hI hxL hyL
  exact hF.2.2.1 z _ hzL hm.1 hzF (hm.2.2.2 z hzL hzx hzy)

private theorem ideal_closed_join {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {I x y : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I) (hx : x ∈ I) (hy : y ∈ I) :
    LATTICE3.posetJoin L x y ∈ I := by
  have hxL := hId.1 x hx
  have hyL := hId.1 y hy
  obtain ⟨z, hzL, hzI, hxz, hyz⟩ := hId.2.2.2 x y hxL hyL hx hy
  have hj := LATTICE3.posetJoin_spec hS hxL hyL
  exact hId.2.2.1 z _ hzL hj.1 hzI (hj.2.2.2 z hzL hxz hyz)

private theorem filter_finite_inf_mem {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hI : LATTICE3.withInfima L) {F A : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F)
    (hAfin : FINSET_1.isFinite A) (hAne : A ≠ (∅ : TarskiSet.{u})) (hAF : A ⊆ F) :
    YELLOW_0.inf A L ∈ F := by
  apply FINSET_1.sch_Finite (A := A) (fun B => B ≠ (∅ : TarskiSet.{u}) → YELLOW_0.inf B L ∈ F) hAfin
  · intro h0; exact absurd rfl h0
  · intro x B hxA hBA hih _
    have hxF : x ∈ F := hAF x hxA
    have hxL : x ∈ L.carrier := hF.1 x hxF
    by_cases hB0 : B = (∅ : TarskiSet.{u})
    · rw [hB0, empty_union, (YELLOW_0.th39 hP.1 hP.2.2 hxL).2]; exact hxF
    · have hexB := finite_exInfOf hP hI (XBOOLE_1.th1 hBA (XBOOLE_1.th1 hAF hF.1))
        (FINSET_1.subset_isFinite hBA hAfin) hB0
      rw [inf_union_singleton hP hI hexB hxL]
      exact filter_closed_meet hI hF (hih hB0) hxF
  · exact hAne

private theorem ideal_finite_sup_mem {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) {I A : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I)
    (hAfin : FINSET_1.isFinite A) (hAne : A ≠ (∅ : TarskiSet.{u})) (hAI : A ⊆ I) :
    YELLOW_0.sup A L ∈ I := by
  apply FINSET_1.sch_Finite (A := A) (fun B => B ≠ (∅ : TarskiSet.{u}) → YELLOW_0.sup B L ∈ I) hAfin
  · intro h0; exact absurd rfl h0
  · intro x B hxA hBA hih _
    have hxI : x ∈ I := hAI x hxA
    have hxL : x ∈ L.carrier := hId.1 x hxI
    by_cases hB0 : B = (∅ : TarskiSet.{u})
    · rw [hB0, empty_union, (YELLOW_0.th39 hP.1 hP.2.2 hxL).1]; exact hxI
    · have hexB := finite_exSupOf hP hS (XBOOLE_1.th1 hBA (XBOOLE_1.th1 hAI hId.1))
        (FINSET_1.subset_isFinite hBA hAfin) hB0
      rw [sup_union_singleton hP hS hexB hxL]
      exact ideal_closed_join hS hId (hih hB0) hxI
  · exact hAne

private theorem uparrow_fininfs_isFilter {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hI : LATTICE3.withInfima L) {X : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (hXne : X ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.isFilter L (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L X)) := by
  have hsub : WAYBEL_0.uparrow L (WAYBEL_0.fininfs L X) ⊆ L.carrier :=
    fun z hz => (mem_uparrow_iff.mp hz).1
  have hne : WAYBEL_0.uparrow L (WAYBEL_0.fininfs L X) ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
    have hxL := hX x hxX
    have hxf : x ∈ WAYBEL_0.fininfs L X := WAYBEL_0.mem_fininfs_iff.mpr
      ⟨TARSKI.singleton x, FINSET_1.singleton_isFinite x,
       fun z hz => (mem_singleton_iff.mp hz) ▸ hxX, singleton_exInfOf hP hxL,
       (YELLOW_0.th39 hP.1 hP.2.2 hxL).2.symm⟩
    have hxu : x ∈ WAYBEL_0.uparrow L (WAYBEL_0.fininfs L X) :=
      mem_uparrow_iff.mpr ⟨hxL, x, hxL, hxf, hP.1 x hxL⟩
    intro h0; rw [h0] at hxu; exact not_mem_empty _ hxu
  have hup : WAYBEL_0.isUpper L (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L X)) := by
    intro a b haL hbL ha hab
    obtain ⟨_, y, hyL, hyf, hya⟩ := mem_uparrow_iff.mp ha
    exact mem_uparrow_iff.mpr ⟨hbL, y, hyL, hyf, hP.2.1 y a b hyL haL hbL hya hab⟩
  have hfil : WAYBEL_0.isFiltered L (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L X)) := by
    intro a b haL hbL ha hb
    obtain ⟨_, y1, hy1L, hy1f, hy1a⟩ := mem_uparrow_iff.mp ha
    obtain ⟨_, y2, hy2L, hy2f, hy2b⟩ := mem_uparrow_iff.mp hb
    obtain ⟨Y1, hY1f, hY1X, hex1, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp hy1f
    obtain ⟨Y2, hY2f, hY2X, hex2, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp hy2f
    have hm := LATTICE3.posetMeet_spec hI hy1L hy2L
    have hex12 : YELLOW_0.exInfOf (Y1 ∪ Y2) L ∧
        YELLOW_0.inf (Y1 ∪ Y2) L = LATTICE3.posetMeet L (YELLOW_0.inf Y1 L) (YELLOW_0.inf Y2 L) := by
      have h31 := (YELLOW_0.th31 hP.2.2 hm.1 (Y1 ∪ Y2)).mpr ⟨
        fun c hc hc12 => (mem_bunion_iff.mp hc12).elim
          (fun h1 => hP.2.1 _ _ _ hm.1 hy1L hc hm.2.1 ((YELLOW_0.def10 hex1).2.1 c hc h1))
          (fun h2 => hP.2.1 _ _ _ hm.1 hy2L hc hm.2.2.1 ((YELLOW_0.def10 hex2).2.1 c hc h2)),
        fun c hc hcb => hm.2.2.2 c hc
          ((YELLOW_0.def10 hex1).2.2.1 c hc (fun y hy hy1 => hcb y hy (mem_bunion_iff.mpr (Or.inl hy1))))
          ((YELLOW_0.def10 hex2).2.2.1 c hc (fun y hy hy2 => hcb y hy (mem_bunion_iff.mpr (Or.inr hy2))))⟩
      exact ⟨h31.2, h31.1.symm⟩
    have hmf : LATTICE3.posetMeet L (YELLOW_0.inf Y1 L) (YELLOW_0.inf Y2 L) ∈ WAYBEL_0.fininfs L X :=
      WAYBEL_0.mem_fininfs_iff.mpr ⟨Y1 ∪ Y2, FINSET_1.union_isFinite hY1f hY2f, XBOOLE_1.th8 hY1X hY2X,
        hex12.1, hex12.2.symm⟩
    exact ⟨LATTICE3.posetMeet L (YELLOW_0.inf Y1 L) (YELLOW_0.inf Y2 L), hm.1,
      mem_uparrow_iff.mpr ⟨hm.1, _, hm.1, hmf, hP.1 _ hm.1⟩,
      hP.2.1 _ _ _ hm.1 hy1L haL hm.2.1 hy1a,
      hP.2.1 _ _ _ hm.1 hy2L hbL hm.2.2.1 hy2b⟩
  exact ⟨hsub, hne, hup, hfil⟩

private theorem downarrow_finsups_isIdeal {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) {X : TarskiSet.{u}} (hX : X ⊆ L.carrier)
    (hXne : X ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L (WAYBEL_0.finsups L X)) := by
  have hsub : WAYBEL_0.downarrow L (WAYBEL_0.finsups L X) ⊆ L.carrier :=
    fun z hz => (mem_downarrow_iff.mp hz).1
  have hne : WAYBEL_0.downarrow L (WAYBEL_0.finsups L X) ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hxX⟩ := XBOOLE_0.th7 hXne
    have hxL := hX x hxX
    have hxf : x ∈ WAYBEL_0.finsups L X := WAYBEL_0.mem_finsups_iff.mpr
      ⟨TARSKI.singleton x, FINSET_1.singleton_isFinite x,
       fun z hz => (mem_singleton_iff.mp hz) ▸ hxX, singleton_exSupOf hP hxL,
       (YELLOW_0.th39 hP.1 hP.2.2 hxL).1.symm⟩
    have hxd : x ∈ WAYBEL_0.downarrow L (WAYBEL_0.finsups L X) :=
      mem_downarrow_iff.mpr ⟨hxL, x, hxL, hxf, hP.1 x hxL⟩
    intro h0; rw [h0] at hxd; exact not_mem_empty _ hxd
  have hlow : WAYBEL_0.isLower L (WAYBEL_0.downarrow L (WAYBEL_0.finsups L X)) := by
    intro a b haL hbL ha hba
    obtain ⟨_, y, hyL, hyf, hay⟩ := mem_downarrow_iff.mp ha
    exact mem_downarrow_iff.mpr ⟨hbL, y, hyL, hyf, hP.2.1 b a y hbL haL hyL hba hay⟩
  have hdir : WAYBEL_0.isDirected L (WAYBEL_0.downarrow L (WAYBEL_0.finsups L X)) := by
    intro a b haL hbL ha hb
    obtain ⟨_, y1, hy1L, hy1f, hay1⟩ := mem_downarrow_iff.mp ha
    obtain ⟨_, y2, hy2L, hy2f, hby2⟩ := mem_downarrow_iff.mp hb
    obtain ⟨Y1, hY1f, hY1X, hex1, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hy1f
    obtain ⟨Y2, hY2f, hY2X, hex2, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hy2f
    have hj := LATTICE3.posetJoin_spec hS hy1L hy2L
    have hex12 : YELLOW_0.exSupOf (Y1 ∪ Y2) L ∧
        YELLOW_0.sup (Y1 ∪ Y2) L = LATTICE3.posetJoin L (YELLOW_0.sup Y1 L) (YELLOW_0.sup Y2 L) := by
      have h30 := (YELLOW_0.th30 hP.2.2 hj.1 (Y1 ∪ Y2)).mpr ⟨
        fun c hc hc12 => (mem_bunion_iff.mp hc12).elim
          (fun h1 => hP.2.1 _ _ _ hc hy1L hj.1 ((YELLOW_0.def9 hex1).2.1 c hc h1) hj.2.1)
          (fun h2 => hP.2.1 _ _ _ hc hy2L hj.1 ((YELLOW_0.def9 hex2).2.1 c hc h2) hj.2.2.1),
        fun c hc hcb => hj.2.2.2 c hc
          ((YELLOW_0.def9 hex1).2.2.1 c hc (fun y hy hy1 => hcb y hy (mem_bunion_iff.mpr (Or.inl hy1))))
          ((YELLOW_0.def9 hex2).2.2.1 c hc (fun y hy hy2 => hcb y hy (mem_bunion_iff.mpr (Or.inr hy2))))⟩
      exact ⟨h30.2, h30.1.symm⟩
    have hjf : LATTICE3.posetJoin L (YELLOW_0.sup Y1 L) (YELLOW_0.sup Y2 L) ∈ WAYBEL_0.finsups L X :=
      WAYBEL_0.mem_finsups_iff.mpr ⟨Y1 ∪ Y2, FINSET_1.union_isFinite hY1f hY2f, XBOOLE_1.th8 hY1X hY2X,
        hex12.1, hex12.2.symm⟩
    exact ⟨LATTICE3.posetJoin L (YELLOW_0.sup Y1 L) (YELLOW_0.sup Y2 L), hj.1,
      mem_downarrow_iff.mpr ⟨hj.1, _, hj.1, hjf, hP.1 _ hj.1⟩,
      hP.2.1 _ _ _ haL hy1L hj.1 hay1 hj.2.1,
      hP.2.1 _ _ _ hbL hy2L hj.1 hby2 hj.2.2.1⟩
  exact ⟨hsub, hne, hlow, hdir⟩

/-- WAYBEL_7:Lm1: For a filter F and finite non-empty X ⊆ L, if x ∈ uparrow (fininfs (F ∪ X)),
then ∃ a ∈ F, a ∧ inf X ≤ x. -/
theorem lm1 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hI : LATTICE3.withInfima L)
    {F X x : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F)
    (hX : X ⊆ L.carrier) (hXfin : FINSET_1.isFinite X) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (F ∪ X))) :
    ∃ a, a ∈ L.carrier ∧ a ∈ F ∧ LATTICE3.posetMeet L a (YELLOW_0.inf X L) ≤[L] x := by
  obtain ⟨hxL, y, hyL, hyf, hyx⟩ := mem_uparrow_iff.mp hx
  obtain ⟨Y, hYfin, hYsub, hexY, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp hyf
  have hexX := finite_exInfOf hP hI hX hXfin hXne
  have hXinfMem : YELLOW_0.inf X L ∈ L.carrier := (YELLOW_0.def10 hexX).1
  by_cases hYF : Y ∩ F = (∅ : TarskiSet.{u})
  · obtain ⟨a, haF⟩ := XBOOLE_0.th7 hF.2.1
    have haL := hF.1 a haF
    have hYX : Y ⊆ X := fun z hzY => by
      rcases mem_bunion_iff.mp (hYsub z hzY) with hzF | hzX
      · have h0 : z ∈ Y ∩ F := mem_binter_iff.mpr ⟨hzY, hzF⟩
        rw [hYF] at h0; exact (not_mem_empty _ h0).elim
      · exact hzX
    have hXleY : YELLOW_0.inf X L ≤[L] YELLOW_0.inf Y L := YELLOW_0.th35 hYX hexY hexX
    have hm := LATTICE3.posetMeet_spec hI haL hXinfMem
    exact ⟨a, haL, haF, hP.2.1 _ _ _ hm.1 hXinfMem hxL hm.2.2.1
      (hP.2.1 _ _ _ hXinfMem hyL hxL hXleY hyx)⟩
  · have hYFfin : FINSET_1.isFinite (Y ∩ F) := FINSET_1.subset_isFinite XBOOLE_1.th17 hYfin
    have hYFinfF : YELLOW_0.inf (Y ∩ F) L ∈ F :=
      filter_finite_inf_mem hP hI hF hYFfin hYF inter_sub_right
    have haL := hF.1 _ hYFinfF
    have hexYF := finite_exInfOf hP hI (XBOOLE_1.th1 inter_sub_right hF.1) hYFfin hYF
    have hm := LATTICE3.posetMeet_spec hI haL hXinfMem
    have hlb : LATTICE3.isLEThan L (LATTICE3.posetMeet L (YELLOW_0.inf (Y ∩ F) L) (YELLOW_0.inf X L)) Y := by
      intro z hzL hzY
      rcases mem_bunion_iff.mp (hYsub z hzY) with hzF | hzX
      · exact hP.2.1 _ _ _ hm.1 haL hzL hm.2.1
          ((YELLOW_0.def10 hexYF).2.1 z hzL (mem_binter_iff.mpr ⟨hzY, hzF⟩))
      · exact hP.2.1 _ _ _ hm.1 hXinfMem hzL hm.2.2.1 ((YELLOW_0.def10 hexX).2.1 z hzL hzX)
    have hleY : LATTICE3.posetMeet L (YELLOW_0.inf (Y ∩ F) L) (YELLOW_0.inf X L) ≤[L] YELLOW_0.inf Y L :=
      (YELLOW_0.def10 hexY).2.2.1 _ hm.1 hlb
    exact ⟨YELLOW_0.inf (Y ∩ F) L, haL, hYFinfF, hP.2.1 _ _ _ hm.1 hyL hxL hleY hyx⟩

/-- WAYBEL_7:22: In a Boolean lattice, a Filter F is proper and prime iff it is ultra. -/
theorem th22 {L : RelStr.{u}} (hB : WAYBEL_1.isBoolean L) {F : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter L F) :
    (SUBSET_1.isProper F L.carrier ∧ isPrimeFilter L F) ↔ isUltra L F := by
  have hP := hB.1.2.2
  have hI := hB.1.1
  have hH := WAYBEL_1.Boolean_isHeyting hB
  have hdn := ((WAYBEL_1.th87 hB.1 hB.2.1).mp hB.2.2).2
  constructor
  · rintro ⟨hprop, hpr⟩
    refine ⟨hprop, fun G hG hFG => ?_⟩
    by_cases heq : F = G
    · exact Or.inl heq
    · right
      have hex : ∃ a, a ∈ G ∧ a ∉ F :=
        Classical.byContradiction fun hnot => heq (TARSKI.extensionality fun z =>
          ⟨fun hz => hFG z hz, fun hz => Classical.byContradiction fun hzf => hnot ⟨z, hz, hzf⟩⟩)
      obtain ⟨a, haG, haF⟩ := hex
      have haL := hG.1 a haG
      have hnaF : WAYBEL_1.neg L a ∈ F := ((th20 hB hF).mp hpr a haL).resolve_left haF
      have hnaG : WAYBEL_1.neg L a ∈ G := hFG _ hnaF
      have hcomp := WAYBEL_1.th86 hB.2.1 hH hdn haL
      have hBotG : YELLOW_0.Bottom L ∈ G := hcomp.2 ▸ filter_closed_meet hI hG haG hnaG
      exact Classical.byContradiction fun hne => ((th4 hP hB.2.1.1 hG).mp hne) hBotG
  · intro hu
    refine ⟨hu.1, (th20 hB hF).mpr fun a ha => ?_⟩
    by_cases haF : a ∈ F
    · exact Or.inl haF
    · right
      have hX : TARSKI.singleton a ⊆ L.carrier := fun z hz => (mem_singleton_iff.mp hz) ▸ ha
      have hXfin : FINSET_1.isFinite (TARSKI.singleton a) := FINSET_1.singleton_isFinite a
      have hXne : TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) := fun h => by
        have h0 : a ∈ TARSKI.singleton a := mem_singleton_iff.mpr rfl
        rw [h] at h0; exact not_mem_empty _ h0
      have hFXne : F ∪ TARSKI.singleton a ≠ (∅ : TarskiSet.{u}) := fun h => by
        have h0 : a ∈ F ∪ TARSKI.singleton a := mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
        rw [h] at h0; exact not_mem_empty _ h0
      let G := WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (F ∪ TARSKI.singleton a))
      have hG : WAYBEL_0.isFilter L G := uparrow_fininfs_isFilter hP hI (XBOOLE_1.th8 hF.1 hX) hFXne
      have hFG : F ⊆ G := fun z hzF => by
        have hzL := hF.1 z hzF
        have hzf : z ∈ WAYBEL_0.fininfs L (F ∪ TARSKI.singleton a) :=
          WAYBEL_0.mem_fininfs_iff.mpr ⟨TARSKI.singleton z, FINSET_1.singleton_isFinite z,
            fun w hw => mem_bunion_iff.mpr (Or.inl ((mem_singleton_iff.mp hw) ▸ hzF)),
            singleton_exInfOf hP hzL, (YELLOW_0.th39 hP.1 hP.2.2 hzL).2.symm⟩
        exact mem_uparrow_iff.mpr ⟨hzL, z, hzL, hzf, hP.1 z hzL⟩
      have haG : a ∈ G := by
        have haf : a ∈ WAYBEL_0.fininfs L (F ∪ TARSKI.singleton a) :=
          WAYBEL_0.mem_fininfs_iff.mpr ⟨TARSKI.singleton a, hXfin, sub_union_right,
            singleton_exInfOf hP ha, (YELLOW_0.th39 hP.1 hP.2.2 ha).2.symm⟩
        exact mem_uparrow_iff.mpr ⟨ha, a, ha, haf, hP.1 a ha⟩
      have hGL : G = L.carrier := (hu.2 G hG hFG).resolve_left (fun heq => haF (heq ▸ haG))
      have hBotG : YELLOW_0.Bottom L ∈ G := hGL.symm ▸ Bottom_mem hB.2.1.1 hP.2.2
      obtain ⟨b, hbL, hbF, hble⟩ := lm1 hP hI hF hX hXfin hXne hBotG
      rw [(YELLOW_0.th39 hP.1 hP.2.2 ha).2] at hble
      have hna := WAYBEL_1.neg_mem hH hB.2.1.1 ha
      have hcomp := WAYBEL_1.th86 hB.2.1 hH hdn ha
      -- b ∧ a ≤ ⊥ → b = b ∧ (a ∨ ¬a) = (b ∧ a) ∨ (b ∧ ¬a) ≤ ¬a
      have hS := hB.1.2.1
      have hba_eq : LATTICE3.posetMeet L b a = YELLOW_0.Bottom L :=
        hP.2.2 _ _ (LATTICE3.posetMeet_spec hI hbL ha).1 (Bottom_mem hB.2.1.1 hP.2.2)
          hble (YELLOW_0.th44 hB.2.1.1 hP.2.2 (LATTICE3.posetMeet_spec hI hbL ha).1)
      have hbTop : LATTICE3.posetMeet L b (YELLOW_0.Top L) = b := by
        have hm := LATTICE3.posetMeet_spec hI hbL (Top_mem hB.2.1.2 hP.2.2)
        exact hP.2.2 _ _ hm.1 hbL hm.2.1 (hm.2.2.2 b hbL (hP.1 b hbL) (YELLOW_0.th45 hB.2.1.2 hP.2.2 hbL))
      have hb_eq : b = LATTICE3.posetJoin L (YELLOW_0.Bottom L) (LATTICE3.posetMeet L b (WAYBEL_1.neg L a)) :=
        calc b = LATTICE3.posetMeet L b (YELLOW_0.Top L) := hbTop.symm
          _ = LATTICE3.posetMeet L b (LATTICE3.posetJoin L a (WAYBEL_1.neg L a)) := by rw [← hcomp.1]
          _ = LATTICE3.posetJoin L (LATTICE3.posetMeet L b a) (LATTICE3.posetMeet L b (WAYBEL_1.neg L a)) :=
                hB.2.2.1 b a (WAYBEL_1.neg L a) hbL ha hna
          _ = LATTICE3.posetJoin L (YELLOW_0.Bottom L) (LATTICE3.posetMeet L b (WAYBEL_1.neg L a)) := by rw [hba_eq]
      have hm2 := LATTICE3.posetMeet_spec hI hbL hna
      have hj2 := LATTICE3.posetJoin_spec hS (Bottom_mem hB.2.1.1 hP.2.2) hm2.1
      have hb_le_na : b ≤[L] WAYBEL_1.neg L a := by
        rw [hb_eq]
        exact hj2.2.2.2 _ hna (YELLOW_0.th44 hB.2.1.1 hP.2.2 hna) hm2.2.2.1
      exact hF.2.2.1 b _ hbL hna hbF hb_le_na

/-- WAYBEL_7:Lm2: For an ideal I and finite non-empty X ⊆ L, if x ∈ downarrow (finsups (I ∪ X)),
then ∃ i ∈ I, x ≤ i ∨ sup X. -/
theorem lm2 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    {I X x : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I)
    (hX : X ⊆ L.carrier) (hXfin : FINSET_1.isFinite X) (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hx : x ∈ WAYBEL_0.downarrow L (WAYBEL_0.finsups L (I ∪ X))) :
    ∃ i, i ∈ L.carrier ∧ i ∈ I ∧ x ≤[L] LATTICE3.posetJoin L i (YELLOW_0.sup X L) := by
  obtain ⟨hxL, y, hyL, hyf, hxy⟩ := mem_downarrow_iff.mp hx
  obtain ⟨Y, hYfin, hYsub, hexY, rfl⟩ := WAYBEL_0.mem_finsups_iff.mp hyf
  have hexX := finite_exSupOf hP hS hX hXfin hXne
  have hXsupMem : YELLOW_0.sup X L ∈ L.carrier := (YELLOW_0.def9 hexX).1
  by_cases hYI : Y ∩ I = (∅ : TarskiSet.{u})
  · obtain ⟨i, hiI⟩ := XBOOLE_0.th7 hId.2.1
    have hiL := hId.1 i hiI
    have hYX : Y ⊆ X := fun z hzY => by
      rcases mem_bunion_iff.mp (hYsub z hzY) with hzI | hzX
      · have h0 : z ∈ Y ∩ I := mem_binter_iff.mpr ⟨hzY, hzI⟩
        rw [hYI] at h0; exact (not_mem_empty _ h0).elim
      · exact hzX
    have hYleX : YELLOW_0.sup Y L ≤[L] YELLOW_0.sup X L := YELLOW_0.th34 hYX hexY hexX
    have hj := LATTICE3.posetJoin_spec hS hiL hXsupMem
    exact ⟨i, hiL, hiI, hP.2.1 _ _ _ hxL hXsupMem hj.1
      (hP.2.1 _ _ _ hxL hyL hXsupMem hxy hYleX) hj.2.2.1⟩
  · have hYIfin : FINSET_1.isFinite (Y ∩ I) := FINSET_1.subset_isFinite XBOOLE_1.th17 hYfin
    have hYIsupI : YELLOW_0.sup (Y ∩ I) L ∈ I :=
      ideal_finite_sup_mem hP hS hId hYIfin hYI inter_sub_right
    have hiL := hId.1 _ hYIsupI
    have hexYI := finite_exSupOf hP hS (XBOOLE_1.th1 inter_sub_right hId.1) hYIfin hYI
    have hj := LATTICE3.posetJoin_spec hS hiL hXsupMem
    have hub : LATTICE3.isSetLEThan L Y (LATTICE3.posetJoin L (YELLOW_0.sup (Y ∩ I) L) (YELLOW_0.sup X L)) := by
      intro z hzL hzY
      rcases mem_bunion_iff.mp (hYsub z hzY) with hzI | hzX
      · exact hP.2.1 _ _ _ hzL hiL hj.1
          ((YELLOW_0.def9 hexYI).2.1 z hzL (mem_binter_iff.mpr ⟨hzY, hzI⟩)) hj.2.1
      · exact hP.2.1 _ _ _ hzL hXsupMem hj.1 ((YELLOW_0.def9 hexX).2.1 z hzL hzX) hj.2.2.1
    have hYle : YELLOW_0.sup Y L ≤[L] LATTICE3.posetJoin L (YELLOW_0.sup (Y ∩ I) L) (YELLOW_0.sup X L) :=
      (YELLOW_0.def9 hexY).2.2.1 _ hj.1 hub
    exact ⟨YELLOW_0.sup (Y ∩ I) L, hiL, hYIsupI, hP.2.1 _ _ _ hxL hyL hj.1 hxy hYle⟩

/-- WAYBEL_7:23 (Lemma 3.19, Prime Ideal Theorem): In a distributive LATTICE, if an ideal I
misses a filter F, then there exists a prime ideal P with I ⊆ P and P misses F. -/
theorem th23 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hdist : WAYBEL_1.isDistributive L)
    {I F : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I) (hF : WAYBEL_0.isFilter L F)
    (hmiss : XBOOLE_0.misses I F) :
    ∃ P, WAYBEL_0.isIdeal L P ∧ isPrimeIdeal L P ∧ I ⊆ P ∧ XBOOLE_0.misses P F := by
  have hP := hL.2.2
  have hI := hL.1
  have hS := hL.2.1
  let Z := AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun J =>
    WAYBEL_0.isIdeal L J ∧ I ⊆ J ∧ XBOOLE_0.misses J F)
  have hIZ : I ∈ Z := (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hId.1, hId, fun _ h => h, hmiss⟩
  let R := WELLORD2.RelIncl Z
  have hRmem : ∀ a b, a ∈ Z → b ∈ Z → (TARSKI.pair a b ∈ R ↔ a ⊆ b) := fun a b ha hb =>
    (WELLORD2.def1 Z).2 a b ha hb
  have hpart : ORDERS_1.partiallyOrders R Z :=
    ⟨fun a ha => (hRmem a a ha ha).mpr (fun _ h => h),
     fun a b c ha hb hc hab hbc => (hRmem a c ha hc).mpr
       (XBOOLE_1.th1 ((hRmem a b ha hb).mp hab) ((hRmem b c hb hc).mp hbc)),
     fun a b ha hb hab hba => TARSKI.extensionality fun z =>
       ⟨fun hz => (hRmem a b ha hb).mp hab z hz, fun hz => (hRmem b a hb ha).mp hba z hz⟩⟩
  have hfld : RELAT_1.field R = Z := (WELLORD2.def1 Z).1
  have hZorn : ORDERS_1.hasUpperZornProperty Z R := by
    intro Y hYZ hlin
    by_cases hY0 : Y = (∅ : TarskiSet.{u})
    · refine ⟨I, hIZ, fun y hy => ?_⟩
      rw [hY0] at hy; exact (not_mem_empty _ hy).elim
    · let U := TARSKI.union Y
      have hUsub : U ⊆ L.carrier := fun x hx => by
        obtain ⟨J, hxJ, hJY⟩ := (TARSKI.def4 Y x).mp hx
        exact ((AXIOMS.sep_iff _ _ _).mp (hYZ J hJY)).2.1.1 x hxJ
      have hIU : I ⊆ U := fun x hxI => by
        obtain ⟨J, hJY⟩ := XBOOLE_0.th7 hY0
        exact (TARSKI.def4 Y x).mpr ⟨J, ((AXIOMS.sep_iff _ _ _).mp (hYZ J hJY)).2.2.1 x hxI, hJY⟩
      have hUne : U ≠ (∅ : TarskiSet.{u}) := fun h0 => by
        obtain ⟨x, hxI⟩ := XBOOLE_0.th7 hId.2.1
        have hxU := hIU x hxI
        rw [h0] at hxU; exact not_mem_empty _ hxU
      have hUlow : WAYBEL_0.isLower L U := fun a b haL hbL ha hba => by
        obtain ⟨J, haJ, hJY⟩ := (TARSKI.def4 Y a).mp ha
        have hJid := ((AXIOMS.sep_iff _ _ _).mp (hYZ J hJY)).2.1
        exact (TARSKI.def4 Y b).mpr ⟨J, hJid.2.2.1 a b haL hbL haJ hba, hJY⟩
      have hUdir : WAYBEL_0.isDirected L U := fun a b haL hbL ha hb => by
        obtain ⟨J1, haJ1, hJ1Y⟩ := (TARSKI.def4 Y a).mp ha
        obtain ⟨J2, hbJ2, hJ2Y⟩ := (TARSKI.def4 Y b).mp hb
        have hconn : J1 ⊆ J2 ∨ J2 ⊆ J1 := by
          by_cases heq : J1 = J2
          · exact Or.inl (heq ▸ fun _ h => h)
          · have hR12 : TARSKI.pair J1 J2 ∈ WELLORD1.restrict2 R Y ∨
                TARSKI.pair J2 J1 ∈ WELLORD1.restrict2 R Y := by
              have hfldY : J1 ∈ RELAT_1.field (WELLORD1.restrict2 R Y) ∧
                  J2 ∈ RELAT_1.field (WELLORD1.restrict2 R Y) := by
                have hpair1 : TARSKI.pair J1 J1 ∈ WELLORD1.restrict2 R Y :=
                  mem_binter_iff.mpr ⟨(hRmem J1 J1 (hYZ J1 hJ1Y) (hYZ J1 hJ1Y)).mpr (fun _ h => h),
                    ZFMISC_1.th87.mpr ⟨hJ1Y, hJ1Y⟩⟩
                have hpair2 : TARSKI.pair J2 J2 ∈ WELLORD1.restrict2 R Y :=
                  mem_binter_iff.mpr ⟨(hRmem J2 J2 (hYZ J2 hJ2Y) (hYZ J2 hJ2Y)).mpr (fun _ h => h),
                    ZFMISC_1.th87.mpr ⟨hJ2Y, hJ2Y⟩⟩
                exact ⟨RELAT_1.th15 hpair1 |>.1, RELAT_1.th15 hpair2 |>.1⟩
              exact hlin.2.2.2 J1 J2 hfldY.1 hfldY.2 heq
            rcases hR12 with h12 | h21
            · exact Or.inl ((hRmem J1 J2 (hYZ J1 hJ1Y) (hYZ J2 hJ2Y)).mp (mem_binter_iff.mp h12).1)
            · exact Or.inr ((hRmem J2 J1 (hYZ J2 hJ2Y) (hYZ J1 hJ1Y)).mp (mem_binter_iff.mp h21).1)
        rcases hconn with h12 | h21
        · have hJ2id := ((AXIOMS.sep_iff _ _ _).mp (hYZ J2 hJ2Y)).2.1
          obtain ⟨c, hcL, hcJ2, hac, hbc⟩ := hJ2id.2.2.2 a b haL hbL (h12 a haJ1) hbJ2
          exact ⟨c, hcL, (TARSKI.def4 Y c).mpr ⟨J2, hcJ2, hJ2Y⟩, hac, hbc⟩
        · have hJ1id := ((AXIOMS.sep_iff _ _ _).mp (hYZ J1 hJ1Y)).2.1
          obtain ⟨c, hcL, hcJ1, hac, hbc⟩ := hJ1id.2.2.2 a b haL hbL haJ1 (h21 b hbJ2)
          exact ⟨c, hcL, (TARSKI.def4 Y c).mpr ⟨J1, hcJ1, hJ1Y⟩, hac, hbc⟩
      have hUmiss : XBOOLE_0.misses U F := by
        apply TARSKI.extensionality; intro x
        constructor
        · intro hx
          have ⟨hxU, hxF⟩ := mem_binter_iff.mp hx
          obtain ⟨J, hxJ, hJY⟩ := (TARSKI.def4 Y x).mp hxU
          have hJmiss := ((AXIOMS.sep_iff _ _ _).mp (hYZ J hJY)).2.2.2
          have h0 : x ∈ J ∩ F := mem_binter_iff.mpr ⟨hxJ, hxF⟩
          rw [hJmiss] at h0; exact (not_mem_empty _ h0).elim
        · intro h0; exact (not_mem_empty _ h0).elim
      have hUZ : U ∈ Z := (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr hUsub, ⟨hUsub, hUne, hUlow, hUdir⟩, hIU, hUmiss⟩
      refine ⟨U, hUZ, fun J hJY => (hRmem J U (hYZ J hJY) hUZ).mpr fun x hxJ =>
        (TARSKI.def4 Y x).mpr ⟨J, hxJ, hJY⟩⟩
  obtain ⟨P, hPmax⟩ := ORDERS_1.th63 hpart hfld hZorn
  have hPZ : P ∈ Z := hfld ▸ hPmax.1
  have ⟨_, hPid, hIP, hPmiss⟩ := (AXIOMS.sep_iff _ _ _).mp hPZ
  refine ⟨P, hPid, ?_, hIP, hPmiss⟩
  intro x y hx hy hxy
  exact Classical.byContradiction fun hnot => by
    have hxP : x ∉ P := fun h => hnot (Or.inl h)
    have hyP : y ∉ P := fun h => hnot (Or.inr h)
    have hPx_ne : P ∪ TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : x ∈ P ∪ TARSKI.singleton x := mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
      rw [h] at h0; exact not_mem_empty _ h0
    have hPy_ne : P ∪ TARSKI.singleton y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : y ∈ P ∪ TARSKI.singleton y := mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
      rw [h] at h0; exact not_mem_empty _ h0
    let Px := WAYBEL_0.downarrow L (WAYBEL_0.finsups L (P ∪ TARSKI.singleton x))
    let Py := WAYBEL_0.downarrow L (WAYBEL_0.finsups L (P ∪ TARSKI.singleton y))
    have hPx_id : WAYBEL_0.isIdeal L Px :=
      downarrow_finsups_isIdeal hP hS (XBOOLE_1.th8 hPid.1 (fun z hz => (mem_singleton_iff.mp hz) ▸ hx)) hPx_ne
    have hPy_id : WAYBEL_0.isIdeal L Py :=
      downarrow_finsups_isIdeal hP hS (XBOOLE_1.th8 hPid.1 (fun z hz => (mem_singleton_iff.mp hz) ▸ hy)) hPy_ne
    have hPPx : P ⊆ Px := fun z hzP => by
      have hzL := hPid.1 z hzP
      exact mem_downarrow_iff.mpr ⟨hzL, z, hzL, WAYBEL_0.mem_finsups_iff.mpr
        ⟨TARSKI.singleton z, FINSET_1.singleton_isFinite z,
         fun w hw => mem_bunion_iff.mpr (Or.inl ((mem_singleton_iff.mp hw) ▸ hzP)),
         singleton_exSupOf hP hzL, (YELLOW_0.th39 hP.1 hP.2.2 hzL).1.symm⟩, hP.1 z hzL⟩
    have hPPy : P ⊆ Py := fun z hzP => by
      have hzL := hPid.1 z hzP
      exact mem_downarrow_iff.mpr ⟨hzL, z, hzL, WAYBEL_0.mem_finsups_iff.mpr
        ⟨TARSKI.singleton z, FINSET_1.singleton_isFinite z,
         fun w hw => mem_bunion_iff.mpr (Or.inl ((mem_singleton_iff.mp hw) ▸ hzP)),
         singleton_exSupOf hP hzL, (YELLOW_0.th39 hP.1 hP.2.2 hzL).1.symm⟩, hP.1 z hzL⟩
    have hxPx : x ∈ Px := mem_downarrow_iff.mpr ⟨hx, x, hx, WAYBEL_0.mem_finsups_iff.mpr
      ⟨TARSKI.singleton x, FINSET_1.singleton_isFinite x, sub_union_right,
       singleton_exSupOf hP hx, (YELLOW_0.th39 hP.1 hP.2.2 hx).1.symm⟩, hP.1 x hx⟩
    have hyPy : y ∈ Py := mem_downarrow_iff.mpr ⟨hy, y, hy, WAYBEL_0.mem_finsups_iff.mpr
      ⟨TARSKI.singleton y, FINSET_1.singleton_isFinite y, sub_union_right,
       singleton_exSupOf hP hy, (YELLOW_0.th39 hP.1 hP.2.2 hy).1.symm⟩, hP.1 y hy⟩
    have hPx_meets : ∃ f1, f1 ∈ Px ∧ f1 ∈ F := Classical.byContradiction fun hno => by
      have hmiss1 : XBOOLE_0.misses Px F := TARSKI.extensionality fun z =>
        ⟨fun hz => (hno ⟨z, (mem_binter_iff.mp hz).1, (mem_binter_iff.mp hz).2⟩).elim,
         fun h0 => (not_mem_empty _ h0).elim⟩
      have hPxZ : Px ∈ Z := (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr hPx_id.1, hPx_id, XBOOLE_1.th1 hIP hPPx, hmiss1⟩
      exact hPmax.2 ⟨Px, hfld.symm ▸ hPxZ, fun heq => hxP (heq ▸ hxPx),
        (hRmem P Px hPZ hPxZ).mpr hPPx⟩
    have hPy_meets : ∃ f2, f2 ∈ Py ∧ f2 ∈ F := Classical.byContradiction fun hno => by
      have hmiss2 : XBOOLE_0.misses Py F := TARSKI.extensionality fun z =>
        ⟨fun hz => (hno ⟨z, (mem_binter_iff.mp hz).1, (mem_binter_iff.mp hz).2⟩).elim,
         fun h0 => (not_mem_empty _ h0).elim⟩
      have hPyZ : Py ∈ Z := (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr hPy_id.1, hPy_id, XBOOLE_1.th1 hIP hPPy, hmiss2⟩
      exact hPmax.2 ⟨Py, hfld.symm ▸ hPyZ, fun heq => hyP (heq ▸ hyPy),
        (hRmem P Py hPZ hPyZ).mpr hPPy⟩
    obtain ⟨f1, hf1Px, hf1F⟩ := hPx_meets
    obtain ⟨f2, hf2Py, hf2F⟩ := hPy_meets
    have hsx_ne : TARSKI.singleton x ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : x ∈ TARSKI.singleton x := mem_singleton_iff.mpr rfl
      rw [h] at h0; exact not_mem_empty _ h0
    have hsy_ne : TARSKI.singleton y ≠ (∅ : TarskiSet.{u}) := fun h => by
      have h0 : y ∈ TARSKI.singleton y := mem_singleton_iff.mpr rfl
      rw [h] at h0; exact not_mem_empty _ h0
    obtain ⟨i1, hi1L, hi1P, hf1le⟩ := lm2 hP hS hPid
      (fun z hz => (mem_singleton_iff.mp hz) ▸ hx) (FINSET_1.singleton_isFinite x) hsx_ne hf1Px
    obtain ⟨i2, hi2L, hi2P, hf2le⟩ := lm2 hP hS hPid
      (fun z hz => (mem_singleton_iff.mp hz) ▸ hy) (FINSET_1.singleton_isFinite y) hsy_ne hf2Py
    rw [(YELLOW_0.th39 hP.1 hP.2.2 hx).1] at hf1le
    rw [(YELLOW_0.th39 hP.1 hP.2.2 hy).1] at hf2le
    have hiP : LATTICE3.posetJoin L i1 i2 ∈ P := ideal_closed_join hS hPid hi1P hi2P
    let i := LATTICE3.posetJoin L i1 i2
    have hiL : i ∈ L.carrier := hPid.1 i hiP
    have hji := LATTICE3.posetJoin_spec hS hi1L hi2L
    have hjix := LATTICE3.posetJoin_spec hS hiL hx
    have hjiy := LATTICE3.posetJoin_spec hS hiL hy
    have hji1x := LATTICE3.posetJoin_spec hS hi1L hx
    have hji2y := LATTICE3.posetJoin_spec hS hi2L hy
    have hf1_le_ix : f1 ≤[L] LATTICE3.posetJoin L i x :=
      hP.2.1 _ _ _ (hF.1 f1 hf1F) hji1x.1 hjix.1 hf1le
        (hji1x.2.2.2 _ hjix.1 (hP.2.1 _ _ _ hi1L hiL hjix.1 hji.2.1 hjix.2.1) hjix.2.2.1)
    have hf2_le_iy : f2 ≤[L] LATTICE3.posetJoin L i y :=
      hP.2.1 _ _ _ (hF.1 f2 hf2F) hji2y.1 hjiy.1 hf2le
        (hji2y.2.2.2 _ hjiy.1 (hP.2.1 _ _ _ hi2L hiL hjiy.1 hji.2.2.1 hjiy.2.1) hjiy.2.2.1)
    have hfF : LATTICE3.posetMeet L f1 f2 ∈ F := filter_closed_meet hI hF hf1F hf2F
    have hmf := LATTICE3.posetMeet_spec hI (hF.1 f1 hf1F) (hF.1 f2 hf2F)
    have hmixy := LATTICE3.posetMeet_spec hI hjix.1 hjiy.1
    have hf_le : LATTICE3.posetMeet L f1 f2 ≤[L] LATTICE3.posetMeet L (LATTICE3.posetJoin L i x) (LATTICE3.posetJoin L i y) :=
      hmixy.2.2.2 _ hmf.1
        (hP.2.1 _ _ _ hmf.1 (hF.1 f1 hf1F) hjix.1 hmf.2.1 hf1_le_ix)
        (hP.2.1 _ _ _ hmf.1 (hF.1 f2 hf2F) hjiy.1 hmf.2.2.1 hf2_le_iy)
    -- Dual distributivity: (i ∨ x) ∧ (i ∨ y) = i ∨ (x ∧ y) ∈ P
    have hdist_dual : LATTICE3.posetMeet L (LATTICE3.posetJoin L i x) (LATTICE3.posetJoin L i y) =
        LATTICE3.posetJoin L i (LATTICE3.posetMeet L x y) := by
      have hmxy := LATTICE3.posetMeet_spec hI hx hy
      have h1 := hdist (LATTICE3.posetJoin L i x) i y hjix.1 hiL hy
      have habs : LATTICE3.posetMeet L (LATTICE3.posetJoin L i x) i = i := by
        have hm := LATTICE3.posetMeet_spec hI hjix.1 hiL
        exact hP.2.2 _ _ hm.1 hiL hm.2.2.1 (hm.2.2.2 i hiL hjix.2.1 (hP.1 i hiL))
      have h2 := hdist y i x hy hiL hx
      rw [h1, habs, posetMeet_comm hP hI hjix.1 hy, h2]
      have hmyi := LATTICE3.posetMeet_spec hI hy hiL
      have hmyx := LATTICE3.posetMeet_spec hI hy hx
      have hj_my := LATTICE3.posetJoin_spec hS hmyi.1 hmyx.1
      have hj_lhs := LATTICE3.posetJoin_spec hS hiL hj_my.1
      have hj_rhs := LATTICE3.posetJoin_spec hS hiL hmxy.1
      have hcomm_xy : LATTICE3.posetMeet L y x = LATTICE3.posetMeet L x y := posetMeet_comm hP hI hy hx
      exact hP.2.2 _ _ hj_lhs.1 hj_rhs.1
        (hj_lhs.2.2.2 _ hj_rhs.1 hj_rhs.2.1
          (hj_my.2.2.2 _ hj_rhs.1
            (hP.2.1 _ _ _ hmyi.1 hiL hj_rhs.1 hmyi.2.2.1 hj_rhs.2.1)
            (hcomm_xy ▸ hj_rhs.2.2.1)))
        (hj_rhs.2.2.2 _ hj_lhs.1 hj_lhs.2.1
          (hP.2.1 _ _ _ hmxy.1 hj_my.1 hj_lhs.1 (hcomm_xy ▸ hj_my.2.2.1) hj_lhs.2.2.1))
    rw [hdist_dual] at hf_le
    have hijP : LATTICE3.posetJoin L i (LATTICE3.posetMeet L x y) ∈ P :=
      ideal_closed_join hS hPid hiP hxy
    have hfP : LATTICE3.posetMeet L f1 f2 ∈ P :=
      hPid.2.2.1 _ _ (hPid.1 _ hijP) hmf.1 hijP hf_le
    have h0 : LATTICE3.posetMeet L f1 f2 ∈ P ∩ F := mem_binter_iff.mpr ⟨hfP, hfF⟩
    rw [hPmiss] at h0; exact not_mem_empty _ h0

/-- WAYBEL_7:24: In a distributive LATTICE, if x ∉ I (an ideal), there is a prime ideal P ⊇ I with x ∉ P. -/
theorem th24 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hdist : WAYBEL_1.isDistributive L)
    {I x : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I) (hx : x ∈ L.carrier) (hxI : x ∉ I) :
    ∃ P, WAYBEL_0.isIdeal L P ∧ isPrimeIdeal L P ∧ I ⊆ P ∧ x ∉ P := by
  have hP := hL.2.2
  have huf := WAYBEL_0.uparrowPt_nonempty_filtered hP.1 hx
  have hFsub : WAYBEL_0.uparrowPt L x ⊆ L.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hFup : WAYBEL_0.isUpper L (WAYBEL_0.uparrowPt L x) := fun a b haL hbL ha hab =>
    (WAYBEL_0.th18 hx hbL).mpr (hP.2.1 x a b hx haL hbL ((WAYBEL_0.th18 hx haL).mp ha) hab)
  have hF : WAYBEL_0.isFilter L (WAYBEL_0.uparrowPt L x) := ⟨hFsub, huf.1, hFup, huf.2⟩
  have hmiss : XBOOLE_0.misses I (WAYBEL_0.uparrowPt L x) := TARSKI.extensionality fun z =>
    ⟨fun hz => by
      have ⟨hzI, hzU⟩ := mem_binter_iff.mp hz
      have hzL := hId.1 z hzI
      exact (hxI (hId.2.2.1 z x hzL hx hzI ((WAYBEL_0.th18 hx hzL).mp hzU))).elim,
     fun h0 => (not_mem_empty _ h0).elim⟩
  obtain ⟨P, hPid, hPpr, hIP, hPmiss⟩ := th23 hL hdist hId hF hmiss
  refine ⟨P, hPid, hPpr, hIP, fun hxP => ?_⟩
  have h0 : x ∈ P ∩ WAYBEL_0.uparrowPt L x :=
    mem_binter_iff.mpr ⟨hxP, (WAYBEL_0.th18 hx hx).mpr (hP.1 x hx)⟩
  rw [hPmiss] at h0; exact not_mem_empty _ h0

/-- WAYBEL_7:25: Dual of Th23: in a distributive LATTICE, if an ideal I misses a filter F,
there is a prime filter P ⊇ F that I misses. -/
theorem th25 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hdist : WAYBEL_1.isDistributive L)
    {I F : TarskiSet.{u}} (hId : WAYBEL_0.isIdeal L I) (hF : WAYBEL_0.isFilter L F)
    (hmiss : XBOOLE_0.misses I F) :
    ∃ P, WAYBEL_0.isFilter L P ∧ isPrimeFilter L P ∧ F ⊆ P ∧ XBOOLE_0.misses I P := by
  have hLopp := opp_isLATTICE hL
  have hdist_opp := (YELLOW_7.th25 hL).mp hdist
  have hF_id : WAYBEL_0.isIdeal (YELLOW_7.opp L) F :=
    ⟨hF.1, hF.2.1, (YELLOW_7.th29 (L := L)).mpr hF.2.2.1, (YELLOW_7.th27 (L := L)).mpr hF.2.2.2⟩
  have hI_fil : WAYBEL_0.isFilter (YELLOW_7.opp L) I :=
    ⟨hId.1, hId.2.1, (YELLOW_7.th28 (L := L)).mp hId.2.2.1, (YELLOW_7.th26 (L := L)).mp hId.2.2.2⟩
  have hmiss' : XBOOLE_0.misses F I := by
    rw [XBOOLE_0.misses, XBOOLE_0.inter_comm]; exact hmiss
  obtain ⟨P, hPid, hPpr, hFP, hPmiss⟩ := th23 hLopp hdist_opp hF_id hI_fil hmiss'
  have ⟨hPF, hPpf⟩ := (th17 hL).mpr ⟨hPid, hPpr⟩
  refine ⟨P, hPF, hPpf, hFP, ?_⟩
  rw [XBOOLE_0.misses, XBOOLE_0.inter_comm]; exact hPmiss

/-- WAYBEL_7:26 (Ultrafilter Lemma): Every proper filter in a non-trivial Boolean lattice
extends to an ultrafilter. -/
theorem th26 {L : RelStr.{u}} (hB : WAYBEL_1.isBoolean L)
    (_hnt : ¬ STRUCT_0.isTrivial L.toOneSorted)
    {F : TarskiSet.{u}} (hF : WAYBEL_0.isFilter L F) (hprop : SUBSET_1.isProper F L.carrier) :
    ∃ G, WAYBEL_0.isFilter L G ∧ F ⊆ G ∧ isUltra L G := by
  have hP := hB.1.2.2
  have hBot := Bottom_mem hB.2.1.1 hP.2.2
  have hdf := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hBot
  have hId : WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L (YELLOW_0.Bottom L)) :=
    ⟨fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1, hdf.1,
     fun a b haL hbL ha hba => (WAYBEL_0.th17 hBot hbL).mpr
       (hP.2.1 b a _ hbL haL hBot hba ((WAYBEL_0.th17 hBot haL).mp ha)),
     hdf.2⟩
  have hmiss : XBOOLE_0.misses (WAYBEL_0.downarrowPt L (YELLOW_0.Bottom L)) F :=
    TARSKI.extensionality fun z =>
      ⟨fun hz => by
        have ⟨hzD, hzF⟩ := mem_binter_iff.mp hz
        have hzL := hF.1 z hzF
        have hzle := (WAYBEL_0.th17 hBot hzL).mp hzD
        have hz_eq : z = YELLOW_0.Bottom L := hP.2.2 z _ hzL hBot hzle (YELLOW_0.th44 hB.2.1.1 hP.2.2 hzL)
        exact (((th4 hP hB.2.1.1 hF).mp hprop) (hz_eq ▸ hzF)).elim,
       fun h0 => (not_mem_empty _ h0).elim⟩
  obtain ⟨G, hGF, hGpr, hFG, hGmiss⟩ := th25 hB.1 hB.2.2.1 hId hF hmiss
  have hGprop : SUBSET_1.isProper G L.carrier := (th4 hP hB.2.1.1 hGF).mpr fun hBotG => by
    have h0 : YELLOW_0.Bottom L ∈ WAYBEL_0.downarrowPt L (YELLOW_0.Bottom L) ∩ G :=
      mem_binter_iff.mpr ⟨(WAYBEL_0.th17 hBot hBot).mpr (hP.1 _ hBot), hBotG⟩
    rw [hGmiss] at h0; exact not_mem_empty _ h0
  exact ⟨G, hGF, hFG, (th22 hB hGF).mp ⟨hGprop, hGpr⟩⟩

/-! ## Cluster & Convergence Points, Alexander's Lemma (Def4–Def5, Th27–Th33) -/

/-- WAYBEL_7:def 4: p is a cluster point of F in T iff every open neighborhood of p meets every B ∈ F. -/
def isAClusterPointOf (T : PRE_TOPC.TopStruct.{u}) (F p : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → p ∈ A → ∀ B, B ∈ F → XBOOLE_0.meets A B

/-- WAYBEL_7:def 5: p is a convergence point of F in T iff every open neighborhood of p belongs to F. -/
def isAConvergencePointOf (T : PRE_TOPC.TopStruct.{u}) (F p : TarskiSet.{u}) : Prop :=
  ∀ A, A ⊆ T.carrier → PRE_TOPC.isOpen T A → p ∈ A → A ∈ F

/-- Registration: For non-empty X, BoolePoset X has an ultrafilter. -/
theorem exists_ultra_BoolePoset {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ∃ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset X) F ∧ isUltra (YELLOW_1.BoolePoset X) F := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have hnt := BoolePoset_nonTrivial hne
  obtain ⟨F0, hF0, hprop⟩ := exists_proper_Filter hB.1.2.2 hB.2.1.2 hnt
  obtain ⟨G, hG, _, hGu⟩ := th26 hB hnt hF0 hprop
  exact ⟨G, hG, hGu⟩

/-- WAYBEL_7:27: For an ultrafilter F of BoolePoset T.carrier,
p is a cluster point of F in T iff p is a convergence point of F in T. -/
theorem th27 {T : PRE_TOPC.TopStruct.{u}} {F p : TarskiSet.{u}}
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hFu : isUltra (YELLOW_1.BoolePoset T.carrier) F) :
    isAClusterPointOf T F p ↔ isAConvergencePointOf T F p := by
  have hB := WAYBEL_1.BoolePoset_isBoolean T.carrier
  have hFpr : isPrimeFilter (YELLOW_1.BoolePoset T.carrier) F := ((th22 hB hF).mpr hFu).2
  constructor
  · intro hcl A hA hAop hpA
    rcases (th21 hF).mp hFpr A hA with hAF | hACF
    · exact hAF
    · have hmt := hcl A hA hAop hpA (T.carrier \ A) hACF
      have hdisj : A ∩ (T.carrier \ A) = (∅ : TarskiSet.{u}) := TARSKI.extensionality fun z =>
        ⟨fun hz => ((mem_sdiff_iff.mp (mem_binter_iff.mp hz).2).2 (mem_binter_iff.mp hz).1).elim,
         fun h0 => (not_mem_empty _ h0).elim⟩
      exact absurd hdisj hmt
  · intro hcv A hA hAop hpA B hBF
    have hAF : A ∈ F := hcv A hA hAop hpA
    have hABF : A ∩ B ∈ F := (th9 hF.1 hF.2.2.1).mp hF.2.2.2 A B hAF hBF
    intro hdisj
    rw [hdisj] at hABF
    have hnot0 := (th4 hB.1.2.2 hB.2.1.1 hF).mp hFu.1
    rw [BoolePoset_Bottom] at hnot0
    exact hnot0 hABF

private theorem top_sup_eq_union {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {D : TarskiSet.{u}} (hD : D ⊆ T.topology) :
    YELLOW_0.exSupOf D (YELLOW_1.InclPoset T.topology) ∧
      YELLOW_0.sup D (YELLOW_1.InclPoset T.topology) = TARSKI.union D := by
  have hP := YELLOW_1.InclPoset_poset T.topology
  have hUmem : TARSKI.union D ∈ (YELLOW_1.InclPoset T.topology).carrier := hT.2.1 D (XBOOLE_1.th1 hD T.topology_family) hD
  have h30 := (YELLOW_0.th30 hP.2.2 hUmem D).mpr ⟨
    fun d hd hdD => YELLOW_1.InclPoset_le.mpr ⟨hd, hUmem, fun z hz => (TARSKI.def4 D z).mpr ⟨d, hz, hdD⟩⟩,
    fun c hc hcb => YELLOW_1.InclPoset_le.mpr ⟨hUmem, hc, fun z hz => by
      obtain ⟨d, hzd, hdD⟩ := (TARSKI.def4 D z).mp hz
      exact (YELLOW_1.InclPoset_le.mp (hcb d (hD d hdD) hdD)).2.2 z hzd⟩⟩
  exact ⟨h30.2, h30.1.symm⟩

private theorem top_waybelow_iff_compact {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x y : TarskiSet.{u}} (hx : x ∈ T.topology) (hy : y ∈ T.topology) :
    x ≪[YELLOW_1.InclPoset T.topology] y ↔
      ∀ F, F ⊆ T.topology → y ⊆ TARSKI.union F →
        ∃ G, FINSET_1.isFinite G ∧ G ⊆ F ∧ x ⊆ TARSKI.union G := by
  have _hP := YELLOW_1.InclPoset_poset T.topology
  constructor
  · intro hwb F hF hyF
    -- Let D = { ⋃ G | G finite, G ⊆ F }
    let D := AXIOMS.sep T.topology (fun u => ∃ G, FINSET_1.isFinite G ∧ G ⊆ F ∧ u = TARSKI.union G)
    have hDsub : D ⊆ T.topology := fun u hu => ((AXIOMS.sep_iff _ _ u).mp hu).1
    have hDne : D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have h0mem : (∅ : TarskiSet.{u}) ∈ D := (AXIOMS.sep_iff _ _ _).mpr
        ⟨by have h0t := hT.2.1 ∅ (fun _ h => (not_mem_empty _ h).elim) (fun _ h => (not_mem_empty _ h).elim); rwa [ZFMISC_1.th2] at h0t,
         ∅, FINSET_1.empty_isFinite, fun _ h => (not_mem_empty _ h).elim, ZFMISC_1.th2.symm⟩
      rw [h0] at h0mem; exact not_mem_empty _ h0mem
    have hDdir : WAYBEL_0.isDirected (YELLOW_1.InclPoset T.topology) D := by
      intro a b _ _ ha hb
      obtain ⟨_, G1, hG1f, hG1F, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp ha
      obtain ⟨_, G2, hG2f, hG2F, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hb
      have hG12_sub : G1 ∪ G2 ⊆ F := XBOOLE_1.th8 hG1F hG2F
      have huMem : TARSKI.union (G1 ∪ G2) ∈ T.topology := hT.2.1 _ (XBOOLE_1.th1 (XBOOLE_1.th1 hG12_sub hF) T.topology_family) (XBOOLE_1.th1 hG12_sub hF)
      have huD : TARSKI.union (G1 ∪ G2) ∈ D := (AXIOMS.sep_iff _ _ _).mpr
        ⟨huMem, G1 ∪ G2, FINSET_1.union_isFinite hG1f hG2f, hG12_sub, rfl⟩
      refine ⟨TARSKI.union (G1 ∪ G2), huMem, huD,
        YELLOW_1.InclPoset_le.mpr ⟨((AXIOMS.sep_iff _ _ _).mp ha).1, huMem,
          fun z hz => by
            obtain ⟨A, hzA, hAG1⟩ := (TARSKI.def4 G1 z).mp hz
            exact (TARSKI.def4 (G1 ∪ G2) z).mpr ⟨A, hzA, mem_bunion_iff.mpr (Or.inl hAG1)⟩⟩,
        YELLOW_1.InclPoset_le.mpr ⟨((AXIOMS.sep_iff _ _ _).mp hb).1, huMem,
          fun z hz => by
            obtain ⟨A, hzA, hAG2⟩ := (TARSKI.def4 G2 z).mp hz
            exact (TARSKI.def4 (G1 ∪ G2) z).mpr ⟨A, hzA, mem_bunion_iff.mpr (Or.inr hAG2)⟩⟩⟩
    have ⟨hexD, hsupD⟩ := top_sup_eq_union hT hDsub
    have hyD : y ⊆ TARSKI.union D := fun z hzy => by
      obtain ⟨A, hzA, hAF⟩ := (TARSKI.def4 F z).mp (hyF z hzy)
      have hAD : A ∈ D := (AXIOMS.sep_iff _ _ _).mpr
        ⟨hF A hAF, TARSKI.singleton A, FINSET_1.singleton_isFinite A,
         fun w hw => (mem_singleton_iff.mp hw) ▸ hAF, ZFMISC_1.th25.symm⟩
      exact (TARSKI.def4 D z).mpr ⟨A, hzA, hAD⟩
    have hle : ORDERS_2.le (YELLOW_1.InclPoset T.topology) y (YELLOW_0.sup D (YELLOW_1.InclPoset T.topology)) := by
      rw [hsupD]
      exact YELLOW_1.InclPoset_le.mpr ⟨hy, hT.2.1 D (XBOOLE_1.th1 hDsub T.topology_family) hDsub, hyD⟩
    obtain ⟨d, _, hdD, hxd⟩ := hwb D hDsub hDne hDdir hle
    obtain ⟨_, G, hGf, hGF, rfl⟩ := (AXIOMS.sep_iff _ _ d).mp hdD
    exact ⟨G, hGf, hGF, (YELLOW_1.InclPoset_le.mp hxd).2.2⟩
  · intro hcomp D hDsub hDne hDdir hle
    have ⟨_, hsupD⟩ := top_sup_eq_union hT hDsub
    rw [hsupD] at hle
    obtain ⟨G, hGf, hGD, hxG⟩ := hcomp D hDsub (YELLOW_1.InclPoset_le.mp hle).2.2
    -- Since D is directed and non-empty and G ⊆ D is finite, ∃ d ∈ D, ⋃ G ⊆ d
    have hexD : ∃ d, d ∈ D ∧ TARSKI.union G ⊆ d := by
      apply FINSET_1.sch_Finite (A := G) (fun B => ∃ d, d ∈ D ∧ TARSKI.union B ⊆ d) hGf
      · obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
        exact ⟨d, hdD, by rw [ZFMISC_1.th2]; exact XBOOLE_1.th2⟩
      · intro a B haG _ ⟨d, hdD, hBd⟩
        obtain ⟨e, _, heD, hde, hae⟩ := hDdir d a (hDsub d hdD) (hDsub a (hGD a haG)) hdD (hGD a haG)
        refine ⟨e, heD, ?_⟩
        rw [ZFMISC_1.th78, ZFMISC_1.th25]
        exact XBOOLE_1.th8 (XBOOLE_1.th1 hBd (YELLOW_1.InclPoset_le.mp hde).2.2)
          (YELLOW_1.InclPoset_le.mp hae).2.2
    obtain ⟨d, hdD, hGd⟩ := hexD
    exact ⟨d, hDsub d hdD, hdD, YELLOW_1.InclPoset_le.mpr ⟨hx, hDsub d hdD, XBOOLE_1.th1 hxG hGd⟩⟩

/-- WAYBEL_7:28 (Proposition 3.20 (1) => (2)): If x ≪ y in InclPoset (topology T) and F is a
proper filter of BoolePoset T.carrier with x ∈ F, then F has a cluster point p ∈ y. -/
theorem th28 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x y F : TarskiSet.{u}} (hx : x ∈ T.topology) (hy : y ∈ T.topology)
    (hwb : x ≪[YELLOW_1.InclPoset T.topology] y)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hprop : SUBSET_1.isProper F (YELLOW_1.BoolePoset T.carrier).carrier)
    (hxF : x ∈ F) :
    ∃ p, p ∈ T.carrier ∧ p ∈ y ∧ isAClusterPointOf T F p := by
  have hB := WAYBEL_1.BoolePoset_isBoolean T.carrier
  exact Classical.byContradiction fun hno => by
    -- For every p ∈ y, ∃ open A_p ∋ p and B_p ∈ F with A_p ∩ B_p = ∅
    let O := AXIOMS.sep T.topology (fun A => ∃ B, B ∈ F ∧ XBOOLE_0.misses A B)
    have hOsub : O ⊆ T.topology := fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1
    have hyO : y ⊆ TARSKI.union O := fun p hpy => by
      have hpT : p ∈ T.carrier := (mem_bool_iff.mp (T.topology_family y hy)) p hpy
      have hnotcl : ¬ isAClusterPointOf T F p := fun hcl => hno ⟨p, hpT, hpy, hcl⟩
      have hex : ∃ A, A ⊆ T.carrier ∧ PRE_TOPC.isOpen T A ∧ p ∈ A ∧ ∃ B, B ∈ F ∧ XBOOLE_0.misses A B :=
        Classical.byContradiction fun hna => hnotcl fun A hA hAop hpA B hBF hmiss =>
          hna ⟨A, hA, hAop, hpA, B, hBF, hmiss⟩
      obtain ⟨A, _, hAop, hpA, B, hBF, hmiss⟩ := hex
      exact (TARSKI.def4 O p).mpr ⟨A, hpA, (AXIOMS.sep_iff _ _ A).mpr ⟨hAop, B, hBF, hmiss⟩⟩
    obtain ⟨G, hGf, hGO, hxG⟩ := (top_waybelow_iff_compact hT hx hy).mp hwb O hOsub hyO
    -- Each A ∈ G misses some B ∈ F, so T.carrier  A ∈ F; hence Intersect T.carrier {TA | A ∈ G} ∈ F
    -- Actually even simpler: by finite induction on G, x  ⋃ G ∈ F!
    have hdiffF : ∀ H, FINSET_1.isFinite H → H ⊆ G → x \ TARSKI.union H ∈ F := by
      intro H hHf hHG
      apply FINSET_1.sch_Finite (A := H) (fun K => x \ TARSKI.union K ∈ F) hHf
      · rw [ZFMISC_1.th2, sdiff_empty]; exact hxF
      · intro A K hAH _ hih
        have hAO : A ∈ O := hGO A (hHG A hAH)
        obtain ⟨_, B, hBF, hmiss⟩ := (AXIOMS.sep_iff _ _ A).mp hAO
        have hKBF : (x \ TARSKI.union K) ∩ B ∈ F := (th9 hF.1 hF.2.2.1).mp hF.2.2.2 _ B hih hBF
        have hsub : (x \ TARSKI.union K) ∩ B ⊆ x \ TARSKI.union (K ∪ TARSKI.singleton A) := by
          intro z hz
          have ⟨hzK, hzB⟩ := mem_binter_iff.mp hz
          have ⟨hzx, hznK⟩ := mem_sdiff_iff.mp hzK
          rw [ZFMISC_1.th78, ZFMISC_1.th25]
          refine mem_sdiff_iff.mpr ⟨hzx, fun hzu => ?_⟩
          rcases mem_bunion_iff.mp hzu with hzKU | hzA
          · exact hznK hzKU
          · have h0 : z ∈ A ∩ B := mem_binter_iff.mpr ⟨hzA, hzB⟩
            rw [hmiss] at h0; exact not_mem_empty _ h0
        have hxSub : x ⊆ T.carrier := mem_bool_iff.mp (T.topology_family x hx)
        exact (th7 hF.1).mp hF.2.2.1 _ _ hsub (XBOOLE_1.th1 XBOOLE_1.th36 hxSub) hKBF
    have h0F : (∅ : TarskiSet.{u}) ∈ F := by
      have h := hdiffF G hGf (fun _ h => h)
      have heq : x \ TARSKI.union G = (∅ : TarskiSet.{u}) := TARSKI.extensionality fun z =>
        ⟨fun hz => ((mem_sdiff_iff.mp hz).2 (hxG z (mem_sdiff_iff.mp hz).1)).elim,
         fun h0 => (not_mem_empty _ h0).elim⟩
      rwa [heq] at h
    have hnot0 := (th4 hB.1.2.2 hB.2.1.1 hF).mp hprop
    rw [BoolePoset_Bottom] at hnot0
    exact hnot0 h0F

/-- WAYBEL_7:29 (Proposition 3.20 (1) => (3)): If x ≪ y in InclPoset (topology T) and F is an
ultrafilter of BoolePoset T.carrier with x ∈ F, then F converges to some p ∈ y. -/
theorem th29 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x y F : TarskiSet.{u}} (hx : x ∈ T.topology) (hy : y ∈ T.topology)
    (hwb : x ≪[YELLOW_1.InclPoset T.topology] y)
    (hF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F)
    (hFu : isUltra (YELLOW_1.BoolePoset T.carrier) F)
    (hxF : x ∈ F) :
    ∃ p, p ∈ T.carrier ∧ p ∈ y ∧ isAConvergencePointOf T F p := by
  obtain ⟨p, hpT, hpy, hcl⟩ := th28 hT hx hy hwb hF hFu.1 hxF
  exact ⟨p, hpT, hpy, (th27 hF hFu).mp hcl⟩

/-- WAYBEL_7:30 (Proposition 3.20 (3) => (1)): If x ⊆ y in topology T and every ultrafilter
containing x converges to some p ∈ y, then x ≪ y. -/
theorem th30 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {x y : TarskiSet.{u}} (hx : x ∈ T.topology) (hy : y ∈ T.topology)
    (_hxy : x ⊆ y)
    (hconv : ∀ F, WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) F →
      isUltra (YELLOW_1.BoolePoset T.carrier) F → x ∈ F →
      ∃ p, p ∈ T.carrier ∧ p ∈ y ∧ isAConvergencePointOf T F p) :
    x ≪[YELLOW_1.InclPoset T.topology] y := by
  have hB := WAYBEL_1.BoolePoset_isBoolean T.carrier
  apply (top_waybelow_iff_compact hT hx hy).mpr
  intro C hC hyC
  exact Classical.byContradiction fun hno => by
    -- No finite G ⊆ C covers x, so { x  ⋃ G | G finite ⊆ C } has the finite intersection property!
    let S := AXIOMS.sep (ZFMISC_1.bool T.carrier) (fun A =>
      ∃ G, FINSET_1.isFinite G ∧ G ⊆ C ∧ x \ TARSKI.union G ⊆ A)
    have hSsub : S ⊆ (YELLOW_1.BoolePoset T.carrier).carrier := by
      rw [BoolePoset_carrier]; exact fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1
    have hxSub : x ⊆ T.carrier := mem_bool_iff.mp (T.topology_family x hx)
    have hxS : x ∈ S := (AXIOMS.sep_iff _ _ x).mpr
      ⟨mem_bool_iff.mpr hxSub, ∅, FINSET_1.empty_isFinite, fun _ h => (not_mem_empty _ h).elim,
       by rw [ZFMISC_1.th2, sdiff_empty]⟩
    have hSne : S ≠ (∅ : TarskiSet.{u}) := fun h0 => by rw [h0] at hxS; exact not_mem_empty _ hxS
    have hSup : WAYBEL_0.isUpper (YELLOW_1.BoolePoset T.carrier) S := (th7 hSsub).mpr fun A B hAB hBT hAS => by
      obtain ⟨_, G, hGf, hGC, hsub⟩ := (AXIOMS.sep_iff _ _ A).mp hAS
      exact (AXIOMS.sep_iff _ _ B).mpr ⟨mem_bool_iff.mpr hBT, G, hGf, hGC, XBOOLE_1.th1 hsub hAB⟩
    have hSfil : WAYBEL_0.isFiltered (YELLOW_1.BoolePoset T.carrier) S := (th9 hSsub hSup).mpr fun A1 A2 hA1 hA2 => by
      obtain ⟨hA1b, G1, hG1f, hG1C, h1⟩ := (AXIOMS.sep_iff _ _ A1).mp hA1
      obtain ⟨_, G2, hG2f, hG2C, h2⟩ := (AXIOMS.sep_iff _ _ A2).mp hA2
      refine (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr (XBOOLE_1.th1 XBOOLE_1.th17 (mem_bool_iff.mp hA1b)),
         G1 ∪ G2, FINSET_1.union_isFinite hG1f hG2f, XBOOLE_1.th8 hG1C hG2C, fun z hz => ?_⟩
      have ⟨hzx, hzn⟩ := mem_sdiff_iff.mp hz
      rw [ZFMISC_1.th78] at hzn
      exact mem_binter_iff.mpr
        ⟨h1 z (mem_sdiff_iff.mpr ⟨hzx, fun h => hzn (mem_bunion_iff.mpr (Or.inl h))⟩),
         h2 z (mem_sdiff_iff.mpr ⟨hzx, fun h => hzn (mem_bunion_iff.mpr (Or.inr h))⟩)⟩
    have hSF : WAYBEL_0.isFilter (YELLOW_1.BoolePoset T.carrier) S := ⟨hSsub, hSne, hSup, hSfil⟩
    have hSprop : SUBSET_1.isProper S (YELLOW_1.BoolePoset T.carrier).carrier :=
      (th4 hB.1.2.2 hB.2.1.1 hSF).mpr fun hBotS => by
        rw [BoolePoset_Bottom] at hBotS
        obtain ⟨_, G, hGf, hGC, hsub⟩ := (AXIOMS.sep_iff _ _ ∅).mp hBotS
        exact hno ⟨G, hGf, hGC, fun z hzx => Classical.byContradiction fun hzn =>
          not_mem_empty z (hsub z (mem_sdiff_iff.mpr ⟨hzx, hzn⟩))⟩
    obtain ⟨U, hUF, hSU, hUu⟩ := th26 hB (BoolePoset_nonTrivial hTne) hSF hSprop
    obtain ⟨p, hpT, hpy, hpconv⟩ := hconv U hUF hUu (hSU x hxS)
    obtain ⟨A, hpA, hAC⟩ := (TARSKI.def4 C p).mp (hyC p hpy)
    have hAT : A ⊆ T.carrier := mem_bool_iff.mp (T.topology_family A (hC A hAC))
    have hAU : A ∈ U := hpconv A hAT (hC A hAC) hpA
    have hAcS : T.carrier \ A ∈ S := (AXIOMS.sep_iff _ _ _).mpr
      ⟨mem_bool_iff.mpr XBOOLE_1.th36, TARSKI.singleton A, FINSET_1.singleton_isFinite A,
       fun w hw => (mem_singleton_iff.mp hw) ▸ hAC, fun z hz => by
         rw [ZFMISC_1.th25] at hz
         exact mem_sdiff_iff.mpr ⟨hxSub z (mem_sdiff_iff.mp hz).1, (mem_sdiff_iff.mp hz).2⟩⟩
    have h0U : (∅ : TarskiSet.{u}) ∈ U := by
      have h := (th9 hUF.1 hUF.2.2.1).mp hUF.2.2.2 A (T.carrier \ A) hAU (hSU _ hAcS)
      have hdisj : A ∩ (T.carrier \ A) = (∅ : TarskiSet.{u}) := TARSKI.extensionality fun z =>
        ⟨fun hz => ((mem_sdiff_iff.mp (mem_binter_iff.mp hz).2).2 (mem_binter_iff.mp hz).1).elim,
         fun h0 => (not_mem_empty _ h0).elim⟩
      rwa [hdisj] at h
    have hnot0 := (th4 hB.1.2.2 hB.2.1.1 hUF).mp hUu.1
    rw [BoolePoset_Bottom] at hnot0
    exact hnot0 h0U

/-- WAYBEL_7:31 (Proposition 3.21, Alexander's Lemma): For a prebasis B of T and x ⊆ y in
topology T, x ≪ y iff every cover of y by elements of B has a finite subcover of x. -/
theorem th31 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u}))
    {B x y : TarskiSet.{u}} (hBpre : CANTOR_1.isPrebasis T B)
    (hx : x ∈ T.topology) (hy : y ∈ T.topology) (hxy : x ⊆ y) :
    x ≪[YELLOW_1.InclPoset T.topology] y ↔
      ∀ F, F ⊆ B → y ⊆ TARSKI.union F →
        ∃ G, FINSET_1.isFinite G ∧ G ⊆ F ∧ x ⊆ TARSKI.union G := by
  have hBopen : B ⊆ T.topology := fun A hAB => hBpre.2.1 A hAB
  constructor
  · intro hwb F hFB hyF
    exact (top_waybelow_iff_compact hT hx hy).mp hwb F (XBOOLE_1.th1 hFB hBopen) hyF
  · intro hall
    apply th30 hT hTne hx hy hxy
    intro U hUF hUu hxU
    have hBool := WAYBEL_1.BoolePoset_isBoolean T.carrier
    exact Classical.byContradiction fun hno => by
      -- Let F = { A ∈ B | A ∉ U }
      let F := AXIOMS.sep B (fun A => A ∉ U)
      have hFB : F ⊆ B := fun A hA => ((AXIOMS.sep_iff _ _ A).mp hA).1
      -- Show y ⊆ ⋃ F: for any p ∈ y, p is not a convergence point of U, so ∃ open O ∋ p with O ∉ U;
      -- since B is a prebasis, ∃ finite K ⊆ B with p ∈ Intersect T.carrier K ⊆ O;
      -- since U is a filter and O ∉ U, some A ∈ K has A ∉ U, so p ∈ A ∈ F!
      have hyF : y ⊆ TARSKI.union F := fun p hpy => by
        have hpT : p ∈ T.carrier := (mem_bool_iff.mp (T.topology_family y hy)) p hpy
        have hnotcv : ¬ isAConvergencePointOf T U p := fun hcv => hno ⟨p, hpT, hpy, hcv⟩
        have hexO : ∃ O, O ⊆ T.carrier ∧ PRE_TOPC.isOpen T O ∧ p ∈ O ∧ O ∉ U :=
          Classical.byContradiction fun hna => hnotcv fun O hO hOop hpO =>
            Classical.byContradiction fun hOU => hna ⟨O, hO, hOop, hpO, hOU⟩
        obtain ⟨O, _, hOop, hpO, hOU⟩ := hexO
        obtain ⟨Gb, hGb_basis, hGb_sub⟩ := hBpre.2.2
        -- O ∈ T.topology = UniCl T.carrier Gb, so ∃ H ⊆ Gb, O = ⋃ H; since p ∈ O, ∃ V ∈ H, p ∈ V ⊆ O
        have hO_in_uni : O ∈ CANTOR_1.UniCl T.carrier Gb := hGb_basis.2.2 O hOop
        obtain ⟨_, H, _, hHGb, hOH⟩ := (AXIOMS.sep_iff _ _ O).mp hO_in_uni
        rw [hOH] at hpO
        obtain ⟨V, hpV, hVH⟩ := (TARSKI.def4 H p).mp hpO
        have hVO : V ⊆ O := fun z hz => hOH.symm ▸ (TARSKI.def4 H z).mpr ⟨V, hz, hVH⟩
        have hVfin : V ∈ CANTOR_1.FinMeetCl T.carrier B := hGb_sub V (hHGb V hVH)
        obtain ⟨_, K, hKBbool, hKB, hKf, hVK⟩ := (AXIOMS.sep_iff _ _ V).mp hVfin
        have hKnotU : ∃ A, A ∈ K ∧ A ∉ U := Classical.byContradiction fun hKU => by
          have hKsubU : K ⊆ U := fun A hAK => Classical.byContradiction fun hAU => hKU ⟨A, hAK, hAU⟩
          have hVU : V ∈ U := hVK.symm ▸ ((th11 hUF.1 hUF.2.1 hUF.2.2.1).mp hUF.2.2.2 K hKf hKBbool hKsubU)
          exact hOU ((th7 hUF.1).mp hUF.2.2.1 V O hVO (mem_bool_iff.mp (T.topology_family O hOop)) hVU)
        obtain ⟨A, hAK, hAU⟩ := hKnotU
        have hpA : p ∈ A := ((mem_Intersect_iff hKBbool).mp (hVK ▸ hpV)).2 A hAK
        exact (TARSKI.def4 F p).mpr ⟨A, hpA, (AXIOMS.sep_iff _ _ A).mpr ⟨hKB A hAK, hAU⟩⟩
      obtain ⟨G, hGf, hGF, hxG⟩ := hall F hFB hyF
      -- Every A ∈ G has A ∉ U, so T.carrier  A ∈ U (since U is an ultrafilter!)
      have hGprime : isPrimeFilter (YELLOW_1.BoolePoset T.carrier) U := ((th22 hBool hUF).mpr hUu).2
      have hdiffU : ∀ H, FINSET_1.isFinite H → H ⊆ G → x \ TARSKI.union H ∈ U := by
        intro H hHf hHG
        apply FINSET_1.sch_Finite (A := H) (fun K => x \ TARSKI.union K ∈ U) hHf
        · rw [ZFMISC_1.th2, sdiff_empty]; exact hxU
        · intro A K hAH _ hih
          have hAF : A ∈ F := hGF A (hHG A hAH)
          have ⟨hAB, hAU⟩ := (AXIOMS.sep_iff _ _ A).mp hAF
          have hAcU : T.carrier \ A ∈ U := ((th21 hUF).mp hGprime A (mem_bool_iff.mp (hBpre.1 A hAB))).resolve_left hAU
          have hKU : (x \ TARSKI.union K) ∩ (T.carrier \ A) ∈ U :=
            (th9 hUF.1 hUF.2.2.1).mp hUF.2.2.2 _ _ hih hAcU
          have hsub : (x \ TARSKI.union K) ∩ (T.carrier \ A) ⊆ x \ TARSKI.union (K ∪ TARSKI.singleton A) := by
            intro z hz
            have ⟨hzK, hzAc⟩ := mem_binter_iff.mp hz
            have ⟨hzx, hznK⟩ := mem_sdiff_iff.mp hzK
            rw [ZFMISC_1.th78, ZFMISC_1.th25]
            exact mem_sdiff_iff.mpr ⟨hzx, fun hzu => (mem_bunion_iff.mp hzu).elim hznK (mem_sdiff_iff.mp hzAc).2⟩
          exact (th7 hUF.1).mp hUF.2.2.1 _ _ hsub
            (XBOOLE_1.th1 XBOOLE_1.th36 (mem_bool_iff.mp (T.topology_family x hx))) hKU
      have h0U : (∅ : TarskiSet.{u}) ∈ U := by
        have h := hdiffU G hGf (fun _ h => h)
        have heq : x \ TARSKI.union G = (∅ : TarskiSet.{u}) := TARSKI.extensionality fun z =>
          ⟨fun hz => ((mem_sdiff_iff.mp hz).2 (hxG z (mem_sdiff_iff.mp hz).1)).elim,
           fun h0 => (not_mem_empty _ h0).elim⟩
        rwa [heq] at h
      have hnot0 := (th4 hBool.1.2.2 hBool.2.1.1 hUF).mp hUu.1
      rw [BoolePoset_Bottom] at hnot0
      exact hnot0 h0U

/-- WAYBEL_7:32 (Proposition 3.22): In a distributive complete lattice,
x ≪ y ↔ for every prime ideal P with y ≤ sup P, x ∈ P. -/
theorem th32 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hdist : WAYBEL_1.isDistributive L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    x ≪[L] y ↔ ∀ P, WAYBEL_0.isIdeal L P → isPrimeIdeal L P → y ≤[L] YELLOW_0.sup P L → x ∈ P := by
  have hP := hL.2.2
  constructor
  · intro hwb P hPid _ hyle
    obtain ⟨d, hdL, hdP, hxd⟩ := hwb P hPid.1 hPid.2.1 hPid.2.2.2 hyle
    exact hPid.2.2.1 d x hdL hx hdP hxd
  · intro hall D hDsub hDne hDdir hyle
    have hdownD : WAYBEL_0.isIdeal L (WAYBEL_0.downarrow L D) := by
      refine ⟨fun z hz => (mem_downarrow_iff.mp hz).1, ?_, ?_, ?_⟩
      · obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
        have hdL := hDsub d hdD
        intro h0
        have hmem : d ∈ WAYBEL_0.downarrow L D := mem_downarrow_iff.mpr ⟨hdL, d, hdL, hdD, hP.1 d hdL⟩
        rw [h0] at hmem; exact not_mem_empty _ hmem
      · intro a b haL hbL ha hba
        obtain ⟨_, d, hdL, hdD, had⟩ := mem_downarrow_iff.mp ha
        exact mem_downarrow_iff.mpr ⟨hbL, d, hdL, hdD, hP.2.1 b a d hbL haL hdL hba had⟩
      · intro a b haL hbL ha hb
        obtain ⟨_, d1, hd1L, hd1D, had1⟩ := mem_downarrow_iff.mp ha
        obtain ⟨_, d2, hd2L, hd2D, hbd2⟩ := mem_downarrow_iff.mp hb
        obtain ⟨d, hdL, hdD, hd1d, hd2d⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
        exact ⟨d, hdL, mem_downarrow_iff.mpr ⟨hdL, d, hdL, hdD, hP.1 d hdL⟩,
          hP.2.1 a d1 d haL hd1L hdL had1 hd1d, hP.2.1 b d2 d hbL hd2L hdL hbd2 hd2d⟩
    have hxdown : x ∈ WAYBEL_0.downarrow L D := Classical.byContradiction fun hxd => by
      obtain ⟨P, hPid, hPpr, hDP, hxP⟩ := th24 hL hdist hdownD hx hxd
      have hDsubP : D ⊆ P := fun d hdD =>
        hDP d (mem_downarrow_iff.mpr ⟨hDsub d hdD, d, hDsub d hdD, hdD, hP.1 d (hDsub d hdD)⟩)
      have hsup_le := (th1 hC hP hDsubP).1
      have hsupD_mem : YELLOW_0.sup D L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 D).1).1
      have hsupP_mem : YELLOW_0.sup P L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hC hP.2.2 P).1).1
      exact hxP (hall P hPid hPpr (hP.2.1 y _ _ hy hsupD_mem hsupP_mem hyle hsup_le))
    obtain ⟨_, d, hdL, hdD, hxd⟩ := mem_downarrow_iff.mp hxdown
    exact ⟨d, hdL, hdD, hxd⟩

/-- WAYBEL_7:33: If p is prime in a LATTICE L, then downarrow p is a prime ideal. -/
theorem th33 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {p : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hpr : WAYBEL_6.isPrime L p) :
    isPrimeIdeal L (WAYBEL_0.downarrowPt L p) := by
  intro x y hx hy hxy
  have hm := LATTICE3.posetMeet_spec hL.1 hx hy
  rcases hpr x y hx hy ((WAYBEL_0.th17 hp hm.1).mp hxy) with hxp | hyp
  · exact Or.inl ((WAYBEL_0.th17 hp hx).mpr hxp)
  · exact Or.inr ((WAYBEL_0.th17 hp hy).mpr hyp)

/-! ## Pseudoprime Elements and Multiplicative Auxiliary Relations (Def6–Def7, Th34–Th46) -/

/-- WAYBEL_7:def 6: p is pseudoprime in a LATTICE L iff ∃ prime ideal P, p = sup P. -/
def isPseudoprime (L : RelStr.{u}) (p : TarskiSet.{u}) : Prop :=
  ∃ P, WAYBEL_0.isIdeal L P ∧ isPrimeIdeal L P ∧ p = YELLOW_0.sup P L

/-- WAYBEL_7:34: Every prime element of a LATTICE is pseudoprime. -/
theorem th34 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {p : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hpr : WAYBEL_6.isPrime L p) :
    isPseudoprime L p := by
  have hP := hL.2.2
  have hdf := WAYBEL_0.downarrowPt_nonempty_directed hP.1 hp
  have hId : WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L p) :=
    ⟨fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1, hdf.1,
     fun a b haL hbL ha hba => (WAYBEL_0.th17 hp hbL).mpr
       (hP.2.1 b a p hbL haL hp hba ((WAYBEL_0.th17 hp haL).mp ha)),
     hdf.2⟩
  have hsup : p = YELLOW_0.sup (WAYBEL_0.downarrowPt L p) L :=
    ((YELLOW_0.th30 hP.2.2 hp (WAYBEL_0.downarrowPt L p)).mpr
      ⟨fun z hzL hz => (WAYBEL_0.th17 hp hzL).mp hz,
       fun c _ hcb => hcb p hp ((WAYBEL_0.th17 hp hp).mpr (hP.1 p hp))⟩).1
  exact ⟨WAYBEL_0.downarrowPt L p, hId, th33 hL hp hpr, hsup⟩

private theorem continuous_waybelow_isIdeal {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (hcont : WAYBEL_3.isContinuous L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isIdeal L (WAYBEL_3.waybelow L x) := by
  have hP := hL.2.2
  have hsub : WAYBEL_3.waybelow L x ⊆ L.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hlow : WAYBEL_0.isLower L (WAYBEL_3.waybelow L x) := fun a b haL hbL ha hba =>
    (WAYBEL_3.th7 hbL).mpr
      (WAYBEL_3.th2 hP.2.1 hbL haL hx hx hba ((WAYBEL_3.th7 haL).mp ha) (hP.1 x hx))
  exact ⟨hsub, (hcont.1 x hx).1, hlow, (hcont.1 x hx).2⟩

private theorem waybelow_le_of_poset {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {x y : TarskiSet.{u}} (_hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hwb : x ≪[L] y) :
    x ≤[L] y := by
  have hsub : TARSKI.singleton y ⊆ L.carrier := fun z hz => (mem_singleton_iff.mp hz) ▸ hy
  have hne : TARSKI.singleton y ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have h : y ∈ TARSKI.singleton y := mem_singleton_iff.mpr rfl
    rw [h0] at h; exact not_mem_empty _ h
  have hdir : WAYBEL_0.isDirected L (TARSKI.singleton y) := fun a b _ _ ha hb =>
    ⟨y, hy, mem_singleton_iff.mpr rfl,
     (mem_singleton_iff.mp ha) ▸ hP.1 y hy, (mem_singleton_iff.mp hb) ▸ hP.1 y hy⟩
  have hle : y ≤[L] YELLOW_0.sup (TARSKI.singleton y) L := by
    rw [(YELLOW_0.th39 hP.1 hP.2.2 hy).1]; exact hP.1 y hy
  obtain ⟨d, _, hd, hxd⟩ := hwb (TARSKI.singleton y) hsub hne hdir hle
  exact (mem_singleton_iff.mp hd) ▸ hxd

/-- WAYBEL_7:35 (Proposition 3.24 (1) => (2)): In a continuous LATTICE, if p is pseudoprime
and A is finite non-empty with inf A ≪ p, then ∃ a ∈ A, a ≤ p. -/
theorem th35 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hcont : WAYBEL_3.isContinuous L)
    {p A : TarskiSet.{u}} (hp : p ∈ L.carrier) (hpp : isPseudoprime L p)
    (hA : A ⊆ L.carrier) (hAfin : FINSET_1.isFinite A) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hwb : YELLOW_0.inf A L ≪[L] p) :
    ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ a ≤[L] p := by
  have hP := hL.2.2
  obtain ⟨P, hPid, hPpr, hp_eq⟩ := hpp
  have hexP : YELLOW_0.exSupOf P L := (YELLOW_0.th15 hP.2.2 P).mpr (hcont.2.1 P hPid.1 hPid.2.1 hPid.2.2.2)
  have hle : p ≤[L] YELLOW_0.sup P L := hp_eq ▸ hP.1 p hp
  obtain ⟨d, hdL, hdP, hinf_le⟩ := hwb P hPid.1 hPid.2.1 hPid.2.2.2 hle
  have hexA := finite_exInfOf hP hL.1 hA hAfin hAne
  have hinfMem : YELLOW_0.inf A L ∈ L.carrier := (YELLOW_0.def10 hexA).1
  have hinfP : YELLOW_0.inf A L ∈ P := hPid.2.2.1 d _ hdL hinfMem hdP hinf_le
  obtain ⟨a, haL, haA, haP⟩ := (th12 hP hL.1 hPid).mp hPpr A hA hAfin hAne hinfP
  exact ⟨a, haL, haA, hp_eq.symm ▸ (YELLOW_0.def9 hexP).2.1 a haL haP⟩

/-- WAYBEL_7:36 (Proposition 3.24 (2)+? => (3)): In a continuous LATTICE (with top if p = Top L),
if (p ≠ Top L ∨ ¬ isCompact L (Top L)) and ∀ finite non-empty A, inf A ≪ p → ∃ a ∈ A, a ≤ p,
then uparrow (fininfs (L  downarrow p)) misses waybelow p. -/
theorem th36 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hub : YELLOW_0.isUpperBounded L)
    (_hcont : WAYBEL_3.isContinuous L) {p : TarskiSet.{u}} (hp : p ∈ L.carrier)
    (hcond : p ≠ YELLOW_0.Top L ∨ ¬ WAYBEL_3.isCompact L (YELLOW_0.Top L))
    (h2 : ∀ A, A ⊆ L.carrier → FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) →
      YELLOW_0.inf A L ≪[L] p → ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ a ≤[L] p) :
    XBOOLE_0.misses
      (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p)))
      (WAYBEL_3.waybelow L p) := by
  have hP := hL.2.2
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have ⟨hxU, hxW⟩ := mem_binter_iff.mp hx
    obtain ⟨hxL, y, hyL, hyf, hyx⟩ := mem_uparrow_iff.mp hxU
    obtain ⟨A, hAfin, hAsub, hexA, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp hyf
    have hxwb : x ≪[L] p := (WAYBEL_3.th7 hxL).mp hxW
    have hywb : YELLOW_0.inf A L ≪[L] p := WAYBEL_3.th2 hP.2.1 hyL hxL hp hp hyx hxwb (hP.1 p hp)
    by_cases hA0 : A = (∅ : TarskiSet.{u})
    · rw [hA0] at hywb
      have hT := Top_mem hub hP.2.2
      have hinf0 : YELLOW_0.inf (∅ : TarskiSet.{u}) L = YELLOW_0.Top L := rfl
      rw [hinf0] at hywb
      have hTp : YELLOW_0.Top L ≤[L] p := waybelow_le_of_poset hP hT hp hywb
      have hpT : p = YELLOW_0.Top L := hP.2.2 p _ hp hT (YELLOW_0.th45 hub hP.2.2 hp) hTp
      rcases hcond with hne | hnc
      · exact (hne hpT).elim
      · rw [hpT] at hywb; exact (hnc hywb).elim
    · have hAL : A ⊆ L.carrier := XBOOLE_1.th1 hAsub XBOOLE_1.th36
      obtain ⟨a, haL, haA, hap⟩ := h2 A hAL hAfin hA0 hywb
      exact ((mem_sdiff_iff.mp (hAsub a haA)).2 ((WAYBEL_0.th17 hp haL).mpr hap)).elim
  · intro h0; exact (not_mem_empty _ h0).elim

/-- WAYBEL_7:37: If Top L is compact in a continuous LATTICE, then (2) holds at Top L
yet uparrow (fininfs (L  downarrow Top L)) meets waybelow (Top L). -/
theorem th37 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hub : YELLOW_0.isUpperBounded L)
    (hcomp : WAYBEL_3.isCompact L (YELLOW_0.Top L)) :
    (∀ A, A ⊆ L.carrier → FINSET_1.isFinite A → A ≠ (∅ : TarskiSet.{u}) →
      YELLOW_0.inf A L ≪[L] YELLOW_0.Top L → ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ a ≤[L] YELLOW_0.Top L) ∧
    XBOOLE_0.meets
      (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L (YELLOW_0.Top L))))
      (WAYBEL_3.waybelow L (YELLOW_0.Top L)) := by
  have hP := hL.2.2
  have hT := Top_mem hub hP.2.2
  constructor
  · intro A hA _ hAne _
    obtain ⟨a, haA⟩ := XBOOLE_0.th7 hAne
    exact ⟨a, hA a haA, haA, YELLOW_0.th45 hub hP.2.2 (hA a haA)⟩
  · intro hmiss
    have hex0 : YELLOW_0.exInfOf (∅ : TarskiSet.{u}) L := (YELLOW_0.th43 hub hP.2.2).1
    have hTf : YELLOW_0.Top L ∈ WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L (YELLOW_0.Top L)) :=
      WAYBEL_0.mem_fininfs_iff.mpr ⟨∅, FINSET_1.empty_isFinite, fun _ h => (not_mem_empty _ h).elim, hex0, rfl⟩
    have hTU : YELLOW_0.Top L ∈ WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L (YELLOW_0.Top L))) :=
      mem_uparrow_iff.mpr ⟨hT, YELLOW_0.Top L, hT, hTf, hP.1 _ hT⟩
    have hTW : YELLOW_0.Top L ∈ WAYBEL_3.waybelow L (YELLOW_0.Top L) :=
      (WAYBEL_3.th7 hT).mpr hcomp
    have h0 : YELLOW_0.Top L ∈
        WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L (YELLOW_0.Top L))) ∩
        WAYBEL_3.waybelow L (YELLOW_0.Top L) := mem_binter_iff.mpr ⟨hTU, hTW⟩
    rw [hmiss] at h0; exact not_mem_empty _ h0

/-- WAYBEL_7:38 (Proposition 3.24 (3) => (2)): If uparrow (fininfs (L  downarrow p)) misses
waybelow p, then for every finite non-empty A with inf A ≪ p, ∃ a ∈ A, a ≤ p. -/
theorem th38 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {p A : TarskiSet.{u}}
    (hp : p ∈ L.carrier)
    (hmiss : XBOOLE_0.misses
      (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p)))
      (WAYBEL_3.waybelow L p))
    (hA : A ⊆ L.carrier) (hAfin : FINSET_1.isFinite A) (hAne : A ≠ (∅ : TarskiSet.{u}))
    (hwb : YELLOW_0.inf A L ≪[L] p) :
    ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ a ≤[L] p := by
  have hP := hL.2.2
  exact Classical.byContradiction fun hno => by
    have hAsub : A ⊆ L.carrier \ WAYBEL_0.downarrowPt L p := fun a haA =>
      mem_sdiff_iff.mpr ⟨hA a haA, fun had => hno ⟨a, hA a haA, haA, (WAYBEL_0.th17 hp (hA a haA)).mp had⟩⟩
    have hexA := finite_exInfOf hP hL.1 hA hAfin hAne
    have hinfMem : YELLOW_0.inf A L ∈ L.carrier := (YELLOW_0.def10 hexA).1
    have hinfF : YELLOW_0.inf A L ∈ WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p) :=
      WAYBEL_0.mem_fininfs_iff.mpr ⟨A, hAfin, hAsub, hexA, rfl⟩
    have hinfU : YELLOW_0.inf A L ∈ WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p)) :=
      mem_uparrow_iff.mpr ⟨hinfMem, _, hinfMem, hinfF, hP.1 _ hinfMem⟩
    have hinfW : YELLOW_0.inf A L ∈ WAYBEL_3.waybelow L p := (WAYBEL_3.th7 hinfMem).mpr hwb
    have h0 : YELLOW_0.inf A L ∈
        WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p)) ∩
        WAYBEL_3.waybelow L p := mem_binter_iff.mpr ⟨hinfU, hinfW⟩
    rw [hmiss] at h0; exact not_mem_empty _ h0

/-- WAYBEL_7:39 (Proposition 3.24 (3) => (1)): In a distributive continuous LATTICE,
if uparrow (fininfs (L  downarrow p)) misses waybelow p, then p is pseudoprime. -/
theorem th39 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hdist : WAYBEL_1.isDistributive L)
    (hcont : WAYBEL_3.isContinuous L) {p : TarskiSet.{u}} (hp : p ∈ L.carrier)
    (hmiss : XBOOLE_0.misses
      (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p)))
      (WAYBEL_3.waybelow L p)) :
    isPseudoprime L p := by
  have hP := hL.2.2
  by_cases hC0 : L.carrier \ WAYBEL_0.downarrowPt L p = (∅ : TarskiSet.{u})
  · -- Then every element is ≤ p, so p is Top L, hence prime, hence pseudoprime!
    have hpr : WAYBEL_6.isPrime L p := fun x _ hx _ _ => Or.inl (Classical.byContradiction fun hxp => by
      have hmem : x ∈ L.carrier \ WAYBEL_0.downarrowPt L p :=
        mem_sdiff_iff.mpr ⟨hx, fun hd => hxp ((WAYBEL_0.th17 hp hx).mp hd)⟩
      rw [hC0] at hmem; exact not_mem_empty _ hmem)
    exact th34 hL hp hpr
  · have hId : WAYBEL_0.isIdeal L (WAYBEL_3.waybelow L p) := continuous_waybelow_isIdeal hL hcont hp
    have hF : WAYBEL_0.isFilter L (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p))) :=
      uparrow_fininfs_isFilter hP hL.1 XBOOLE_1.th36 hC0
    have hmiss' : XBOOLE_0.misses (WAYBEL_3.waybelow L p)
        (WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p))) := by
      rw [XBOOLE_0.misses, XBOOLE_0.inter_comm]; exact hmiss
    obtain ⟨P, hPid, hPpr, hwbP, hPmiss⟩ := th23 hL hdist hId hF hmiss'
    -- Show P ⊆ downarrow p (since any x ∈ P  downarrow p would be in uparrow fininfs (L  downarrow p))
    have hPsub : P ⊆ WAYBEL_0.downarrowPt L p := fun x hxP => Classical.byContradiction fun hxd => by
      have hxL := hPid.1 x hxP
      have hxC : x ∈ L.carrier \ WAYBEL_0.downarrowPt L p := mem_sdiff_iff.mpr ⟨hxL, hxd⟩
      have hxf : x ∈ WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p) :=
        WAYBEL_0.mem_fininfs_iff.mpr ⟨TARSKI.singleton x, FINSET_1.singleton_isFinite x,
          fun z hz => (mem_singleton_iff.mp hz) ▸ hxC, singleton_exInfOf hP hxL,
          (YELLOW_0.th39 hP.1 hP.2.2 hxL).2.symm⟩
      have hxU : x ∈ WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p)) :=
        mem_uparrow_iff.mpr ⟨hxL, x, hxL, hxf, hP.1 x hxL⟩
      have h0 : x ∈ P ∩ WAYBEL_0.uparrow L (WAYBEL_0.fininfs L (L.carrier \ WAYBEL_0.downarrowPt L p)) :=
        mem_binter_iff.mpr ⟨hxP, hxU⟩
      rw [hPmiss] at h0; exact not_mem_empty _ h0
    -- Since waybelow p ⊆ P ⊆ downarrow p and sup (waybelow p) = p, we have sup P = p!
    have hexW : YELLOW_0.exSupOf (WAYBEL_3.waybelow L p) L := (YELLOW_0.th15 hP.2.2 _).mpr (hcont.2.1 _ hId.1 hId.2.1 hId.2.2.2)
    have hexP : YELLOW_0.exSupOf P L := (YELLOW_0.th15 hP.2.2 P).mpr (hcont.2.1 P hPid.1 hPid.2.1 hPid.2.2.2)
    have hsupW : YELLOW_0.sup (WAYBEL_3.waybelow L p) L = p := (hcont.2.2 p hp).symm
    have hp_le_supP : p ≤[L] YELLOW_0.sup P L := hsupW ▸ YELLOW_0.th34 hwbP hexW hexP
    have hsupP_le_p : YELLOW_0.sup P L ≤[L] p :=
      (YELLOW_0.def9 hexP).2.2.1 p hp fun x hxL hxP => (WAYBEL_0.th17 hp hxL).mp (hPsub x hxP)
    have hp_eq : p = YELLOW_0.sup P L :=
      hP.2.2 p (YELLOW_0.sup P L) hp (YELLOW_0.def9 hexP).1 hp_le_supP hsupP_le_p
    exact ⟨P, hPid, hPpr, hp_eq⟩

/-- WAYBEL_7:def 7: A relation R on L is multiplicative iff
∀ a x y ∈ L, [a, x] ∈ R ∧ [a, y] ∈ R → [a, x ∧ y] ∈ R. -/
def isMultiplicative (L : RelStr.{u}) (R : TarskiSet.{u}) : Prop :=
  ∀ a x y, a ∈ L.carrier → x ∈ L.carrier → y ∈ L.carrier →
    TARSKI.pair a x ∈ R → TARSKI.pair a y ∈ R → TARSKI.pair a (LATTICE3.posetMeet L x y) ∈ R

/-- Registration: For an auxiliary relation R on L and x ∈ L, R-above x is upper. -/
theorem ARAbove_isUpper {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {R x : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (haux2 : WAYBEL_4.isAuxiliary2 L R) :
    WAYBEL_0.isUpper L (WAYBEL_4.ARAbove L.carrier R x) := by
  intro a b haL hbL ha hab
  exact WAYBEL_4.mem_ARAbove.mpr ⟨hbL,
    haux2.2 x a b x hx haL hbL hx (hP.1 x hx) (WAYBEL_4.mem_ARAbove.mp ha).2 hab⟩

/-- WAYBEL_7:40 (Lemma 3.25 (1) iff (2)): For an auxiliary relation R on a lower-bounded LATTICE,
R is multiplicative iff ∀ x ∈ L, R-above x is filtered. -/
theorem th40 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {R : TarskiSet.{u}}
    (haux : WAYBEL_4.isAuxiliary L R) :
    isMultiplicative L R ↔ ∀ x, x ∈ L.carrier → WAYBEL_0.isFiltered L (WAYBEL_4.ARAbove L.carrier R x) := by
  have hP := hL.2.2
  have hI := hL.1
  constructor
  · intro hmult x hx a b haL hbL ha hb
    have hm := LATTICE3.posetMeet_spec hI haL hbL
    exact ⟨LATTICE3.posetMeet L a b, hm.1,
      WAYBEL_4.mem_ARAbove.mpr ⟨hm.1, hmult x a b hx haL hbL
        (WAYBEL_4.mem_ARAbove.mp ha).2 (WAYBEL_4.mem_ARAbove.mp hb).2⟩,
      hm.2.1, hm.2.2.1⟩
  · intro hall a x y ha hx hy hax hay
    obtain ⟨z, hzL, hzA, hzx, hzy⟩ := hall a ha x y hx hy
      (WAYBEL_4.mem_ARAbove.mpr ⟨hx, hax⟩) (WAYBEL_4.mem_ARAbove.mpr ⟨hy, hay⟩)
    have hm := LATTICE3.posetMeet_spec hI hx hy
    exact haux.2.1.2 a z (LATTICE3.posetMeet L x y) a ha hzL hm.1 ha
      (hP.1 a ha) (WAYBEL_4.mem_ARAbove.mp hzA).2 (hm.2.2.2 z hzL hzx hzy)

/-- WAYBEL_7:41 (Lemma 3.25 (1) iff (3)): For an auxiliary relation R on a lower-bounded LATTICE,
R is multiplicative iff ∀ a b x y, [a, x] ∈ R ∧ [b, y] ∈ R → [a ∧ b, x ∧ y] ∈ R. -/
theorem th41 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {R : TarskiSet.{u}}
    (haux : WAYBEL_4.isAuxiliary L R) :
    isMultiplicative L R ↔
      ∀ a b x y, a ∈ L.carrier → b ∈ L.carrier → x ∈ L.carrier → y ∈ L.carrier →
        TARSKI.pair a x ∈ R → TARSKI.pair b y ∈ R →
          TARSKI.pair (LATTICE3.posetMeet L a b) (LATTICE3.posetMeet L x y) ∈ R := by
  have hP := hL.2.2
  have hI := hL.1
  constructor
  · intro hmult a b x y ha hb hx hy hax hby
    have hm := LATTICE3.posetMeet_spec hI ha hb
    have h1 : TARSKI.pair (LATTICE3.posetMeet L a b) x ∈ R :=
      haux.2.1.2 a x x (LATTICE3.posetMeet L a b) ha hx hx hm.1 hm.2.1 hax (hP.1 x hx)
    have h2 : TARSKI.pair (LATTICE3.posetMeet L a b) y ∈ R :=
      haux.2.1.2 b y y (LATTICE3.posetMeet L a b) hb hy hy hm.1 hm.2.2.1 hby (hP.1 y hy)
    exact hmult _ x y hm.1 hx hy h1 h2
  · intro hall a x y ha hx hy hax hay
    have hmaa : LATTICE3.posetMeet L a a = a := by
      have hm := LATTICE3.posetMeet_spec hI ha ha
      exact hP.2.2 _ _ hm.1 ha hm.2.1 (hm.2.2.2 a ha (hP.1 a ha) (hP.1 a ha))
    rw [← hmaa]
    exact hall a a x y ha ha hx hy hax hay

/-- WAYBEL_7:42 (Lemma 3.25 (1) iff (4)): For an auxiliary relation R on a lower-bounded LATTICE,
R is multiplicative iff the full subrelstr of [:L, L:] with carrier R is meet-inheriting. -/
theorem th42 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) {R : TarskiSet.{u}}
    (haux : WAYBEL_4.isAuxiliary L R) :
    isMultiplicative L R ↔
      ∀ S : RelStr.{u}, YELLOW_0.isSubRelStr (YELLOW_3.prodRelStr L L) S →
        YELLOW_0.isFull (YELLOW_3.prodRelStr L L) S → S.carrier = R →
        YELLOW_0.isMeetInheriting (YELLOW_3.prodRelStr L L) S := by
  have hP := hL.2.2
  have hI := hL.1
  have hprod_inf : ∀ a b x y, a ∈ L.carrier → b ∈ L.carrier → x ∈ L.carrier → y ∈ L.carrier →
      YELLOW_0.inf (TARSKI.upair (TARSKI.pair a x) (TARSKI.pair b y)) (YELLOW_3.prodRelStr L L) =
        TARSKI.pair (LATTICE3.posetMeet L a b) (LATTICE3.posetMeet L x y) ∧
      YELLOW_0.exInfOf (TARSKI.upair (TARSKI.pair a x) (TARSKI.pair b y)) (YELLOW_3.prodRelStr L L) := by
    intro a b x y ha hb hx hy
    have hm1 := LATTICE3.posetMeet_spec hI ha hb
    have hm2 := LATTICE3.posetMeet_spec hI hx hy
    have hmMem : TARSKI.pair (LATTICE3.posetMeet L a b) (LATTICE3.posetMeet L x y) ∈
        (YELLOW_3.prodRelStr L L).carrier := ZFMISC_1.th87.mpr ⟨hm1.1, hm2.1⟩
    have hPprod_anti : ORDERS_2.isAntisymmetric (YELLOW_3.prodRelStr L L) := by
      intro u v hu hv huv hvu
      obtain ⟨u1, u2, hu1, hu2, rfl⟩ := (ZFMISC_1.def2 L.carrier L.carrier u).mp hu
      obtain ⟨v1, v2, hv1, hv2, rfl⟩ := (ZFMISC_1.def2 L.carrier L.carrier v).mp hv
      have ⟨h1, h2⟩ := YELLOW_3.th11.mpr huv
      have ⟨h3, h4⟩ := YELLOW_3.th11.mpr hvu
      rw [hP.2.2 u1 v1 hu1 hv1 h1 h3, hP.2.2 u2 v2 hu2 hv2 h2 h4]
    have h31 := (YELLOW_0.th31 hPprod_anti hmMem (TARSKI.upair (TARSKI.pair a x) (TARSKI.pair b y))).mpr ⟨
      fun c _ hc => (mem_upair_iff.mp hc).elim
        (fun h => h ▸ YELLOW_3.th11.mp ⟨hm1.2.1, hm2.2.1⟩)
        (fun h => h ▸ YELLOW_3.th11.mp ⟨hm1.2.2.1, hm2.2.2.1⟩),
      fun c hc hcb => by
        obtain ⟨c1, c2, hc1, hc2, rfl⟩ := (ZFMISC_1.def2 L.carrier L.carrier c).mp hc
        have ⟨hca, hcx⟩ := YELLOW_3.th11.mpr (hcb _ (ZFMISC_1.th87.mpr ⟨ha, hx⟩) (mem_upair_iff.mpr (Or.inl rfl)))
        have ⟨hcb', hcy⟩ := YELLOW_3.th11.mpr (hcb _ (ZFMISC_1.th87.mpr ⟨hb, hy⟩) (mem_upair_iff.mpr (Or.inr rfl)))
        exact YELLOW_3.th11.mp ⟨hm1.2.2.2 c1 hc1 hca hcb', hm2.2.2.2 c2 hc2 hcx hcy⟩⟩
    exact ⟨h31.1.symm, h31.2⟩
  rw [th41 hL haux]
  constructor
  · intro hall S _ _ hScar u v huS hvS _
    rw [hScar] at huS hvS ⊢
    obtain ⟨a, x, ha, hx, rfl⟩ := (ZFMISC_1.def2 L.carrier L.carrier u).mp (haux.1.1 u huS)
    obtain ⟨b, y, hb, hy, rfl⟩ := (ZFMISC_1.def2 L.carrier L.carrier v).mp (haux.1.1 v hvS)
    rw [(hprod_inf a b x y ha hb hx hy).1]
    exact hall a b x y ha hb hx hy huS hvS
  · intro hmi a b x y ha hb hx hy hax hby
    let S := YELLOW_0.subrelstr (YELLOW_3.prodRelStr L L) R
    have hSsub : YELLOW_0.isSubRelStr (YELLOW_3.prodRelStr L L) S :=
      ⟨haux.1.1, XBOOLE_1.th17⟩
    have hSfull : YELLOW_0.isFull (YELLOW_3.prodRelStr L L) S := rfl
    have h := hmi S hSsub hSfull rfl (TARSKI.pair a x) (TARSKI.pair b y) hax hby
      (hprod_inf a b x y ha hb hx hy).2
    rwa [(hprod_inf a b x y ha hb hx hy).1] at h

/-- WAYBEL_7:43 (Lemma 3.25 (1) iff (5)): For an auxiliary relation R on a lower-bounded LATTICE,
R is multiplicative iff R-below : L → InclPoset (Ids L) is meet-preserving. -/
theorem th43 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L)
    {R : TarskiSet.{u}} (haux : WAYBEL_4.isAuxiliary L R) :
    isMultiplicative L R ↔
      WAYBEL_0.isMeetPreserving L (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) (WAYBEL_4.ARBelowMap L R) := by
  have hP := hL.2.2
  have hI := hL.1
  have hSup : WAYBEL_0.isSupSemilattice L := ⟨hL.2.1, hP⟩
  have hspec := WAYBEL_4.ARBelowMap_spec hSup hlb haux.2.1 haux.2.2.1 haux.2.2.2
  have hIds_ne : (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hBot := Bottom_mem hlb hP.2.2
    have hmem : WAYBEL_4.ARBelow L.carrier R (YELLOW_0.Bottom L) ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr WAYBEL_4.ARBelow_sub,
        WAYBEL_4.ARBelow_isIdeal hSup hlb hBot haux.2.1 haux.2.2.1 haux.2.2.2⟩
    rw [h0] at hmem; exact not_mem_empty _ hmem
  have hIds_inf : ∀ J K, J ∈ WAYBEL_0.Ids L → K ∈ WAYBEL_0.Ids L →
      YELLOW_0.exInfOf (TARSKI.upair J K) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
        YELLOW_0.inf (TARSKI.upair J K) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) = J ∩ K := by
    intro J K hJ hK
    have hJid := ((AXIOMS.sep_iff _ _ _).mp hJ).2
    have hKid := ((AXIOMS.sep_iff _ _ _).mp hK).2
    have hJKid : WAYBEL_0.isIdeal L (J ∩ K) := by
      refine ⟨XBOOLE_1.th1 XBOOLE_1.th17 hJid.1, ?_, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := XBOOLE_0.th7 hJid.2.1
        obtain ⟨b, hb⟩ := XBOOLE_0.th7 hKid.2.1
        have hm := LATTICE3.posetMeet_spec hI (hJid.1 a ha) (hKid.1 b hb)
        intro h0
        have hmem : LATTICE3.posetMeet L a b ∈ J ∩ K :=
          mem_binter_iff.mpr ⟨hJid.2.2.1 a _ (hJid.1 a ha) hm.1 ha hm.2.1,
            hKid.2.2.1 b _ (hKid.1 b hb) hm.1 hb hm.2.2.1⟩
        rw [h0] at hmem; exact not_mem_empty _ hmem
      · intro a b haL hbL hab hba
        exact mem_binter_iff.mpr ⟨hJid.2.2.1 a b haL hbL (mem_binter_iff.mp hab).1 hba,
          hKid.2.2.1 a b haL hbL (mem_binter_iff.mp hab).2 hba⟩
      · intro a b haL hbL ha hb
        have hj := LATTICE3.posetJoin_spec hL.2.1 haL hbL
        obtain ⟨c1, hc1L, hc1J, hac1, hbc1⟩ := hJid.2.2.2 a b haL hbL (mem_binter_iff.mp ha).1 (mem_binter_iff.mp hb).1
        obtain ⟨c2, hc2L, hc2K, hac2, hbc2⟩ := hKid.2.2.2 a b haL hbL (mem_binter_iff.mp ha).2 (mem_binter_iff.mp hb).2
        exact ⟨LATTICE3.posetJoin L a b, hj.1,
          mem_binter_iff.mpr ⟨hJid.2.2.1 c1 _ hc1L hj.1 hc1J (hj.2.2.2 c1 hc1L hac1 hbc1),
            hKid.2.2.1 c2 _ hc2L hj.1 hc2K (hj.2.2.2 c2 hc2L hac2 hbc2)⟩,
          hj.2.1, hj.2.2.1⟩
    have hJKmem : J ∩ K ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr hJKid.1, hJKid⟩
    have hPids := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
    have h31 := (YELLOW_0.th31 hPids.2.2 hJKmem (TARSKI.upair J K)).mpr ⟨
      fun C _ hC => (mem_upair_iff.mp hC).elim
        (fun h => by rw [h]; exact YELLOW_1.InclPoset_le.mpr ⟨hJKmem, hJ, XBOOLE_1.th17⟩)
        (fun h => by rw [h]; exact YELLOW_1.InclPoset_le.mpr ⟨hJKmem, hK, inter_sub_right⟩),
      fun C hC hCb => YELLOW_1.InclPoset_le.mpr ⟨hC, hJKmem, XBOOLE_1.th19
        (YELLOW_1.InclPoset_le.mp (hCb J hJ (mem_upair_iff.mpr (Or.inl rfl)))).2.2
        (YELLOW_1.InclPoset_le.mp (hCb K hK (mem_upair_iff.mpr (Or.inr rfl)))).2.2⟩⟩
    exact ⟨h31.2, h31.1.symm⟩
  have himage_upair : ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
      RELAT_1.image (WAYBEL_4.ARBelowMap L R) (TARSKI.upair x y) =
        TARSKI.upair (WAYBEL_4.ARBelow L.carrier R x) (WAYBEL_4.ARBelow L.carrier R y) := by
    intro x y hx hy
    have hdom : RELAT_1.dom (WAYBEL_4.ARBelowMap L R) = L.carrier := hspec.1.2.1 hIds_ne
    apply TARSKI.extensionality; intro z
    rw [RELAT_1.def13, mem_upair_iff]
    constructor
    · rintro ⟨a, hp, ha⟩
      have hval : z = FUNCT_1.apply (WAYBEL_4.ARBelowMap L R) a := ((FUNCT_1.th1 hspec.1.1.1.2).mp hp).2
      rcases mem_upair_iff.mp ha with ha1 | ha2
      · rw [ha1] at hval; exact Or.inl (hval.trans (hspec.2 x hx))
      · rw [ha2] at hval; exact Or.inr (hval.trans (hspec.2 y hy))
    · rintro (hz | hz)
      · rw [hz]; exact ⟨x, (FUNCT_1.th1 hspec.1.1.1.2).mpr ⟨hdom.symm ▸ hx, (hspec.2 x hx).symm⟩, mem_upair_iff.mpr (Or.inl rfl)⟩
      · rw [hz]; exact ⟨y, (FUNCT_1.th1 hspec.1.1.1.2).mpr ⟨hdom.symm ▸ hy, (hspec.2 y hy).symm⟩, mem_upair_iff.mpr (Or.inr rfl)⟩
  constructor
  · intro hmult x y hx hy _
    have ⟨hinfL, _⟩ := inf_upair_eq_posetMeet hP.2.2 hI hx hy
    have hm := LATTICE3.posetMeet_spec hI hx hy
    have hJx : WAYBEL_4.ARBelow L.carrier R x ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr WAYBEL_4.ARBelow_sub,
        WAYBEL_4.ARBelow_isIdeal hSup hlb hx haux.2.1 haux.2.2.1 haux.2.2.2⟩
    have hJy : WAYBEL_4.ARBelow L.carrier R y ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr WAYBEL_4.ARBelow_sub,
        WAYBEL_4.ARBelow_isIdeal hSup hlb hy haux.2.1 haux.2.2.1 haux.2.2.2⟩
    have ⟨hexI, hinfI⟩ := hIds_inf _ _ hJx hJy
    rw [himage_upair x y hx hy, hinfL, hspec.2 _ hm.1, hinfI]
    refine ⟨hexI, TARSKI.extensionality fun a => ?_⟩
    rw [mem_binter_iff, WAYBEL_4.mem_ARBelow, WAYBEL_4.mem_ARBelow, WAYBEL_4.mem_ARBelow]
    constructor
    · rintro ⟨⟨ha, hax⟩, ⟨_, hay⟩⟩
      exact ⟨ha, hmult a x y ha hx hy hax hay⟩
    · rintro ⟨ha, ham⟩
      exact ⟨⟨ha, haux.2.1.2 a _ x a ha hm.1 hx ha (hP.1 a ha) ham hm.2.1⟩,
        ⟨ha, haux.2.1.2 a _ y a ha hm.1 hy ha (hP.1 a ha) ham hm.2.2.1⟩⟩
  · intro hmp a x y ha hx hy hax hay
    have ⟨hinfL, hexL⟩ := inf_upair_eq_posetMeet hP.2.2 hI hx hy
    have hm := LATTICE3.posetMeet_spec hI hx hy
    have hJx : WAYBEL_4.ARBelow L.carrier R x ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr WAYBEL_4.ARBelow_sub,
        WAYBEL_4.ARBelow_isIdeal hSup hlb hx haux.2.1 haux.2.2.1 haux.2.2.2⟩
    have hJy : WAYBEL_4.ARBelow L.carrier R y ∈ WAYBEL_0.Ids L :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr WAYBEL_4.ARBelow_sub,
        WAYBEL_4.ARBelow_isIdeal hSup hlb hy haux.2.1 haux.2.2.1 haux.2.2.2⟩
    have ⟨_, hinfI⟩ := hIds_inf _ _ hJx hJy
    have hpres := (hmp x y hx hy hexL).2
    rw [himage_upair x y hx hy, hinfL, hspec.2 _ hm.1, hinfI] at hpres
    have ham : a ∈ WAYBEL_4.ARBelow L.carrier R (LATTICE3.posetMeet L x y) := by
      rw [← hpres]; exact mem_binter_iff.mpr ⟨WAYBEL_4.mem_ARBelow.mpr ⟨ha, hax⟩, WAYBEL_4.mem_ARBelow.mpr ⟨ha, hay⟩⟩
    exact (WAYBEL_4.mem_ARBelow.mp ham).2

/-- WAYBEL_7:Lm3: If L-waybelow is multiplicative in a continuous lower-bounded LATTICE and
(∀ a b, a ∧ b ≪ p → a ≤ p ∨ b ≤ p), then p is prime. -/
theorem lm3 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hcont : WAYBEL_3.isContinuous L)
    (hmult : isMultiplicative L (WAYBEL_4.waybelowRel L))
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier)
    (h2 : ∀ a b, a ∈ L.carrier → b ∈ L.carrier → LATTICE3.posetMeet L a b ≪[L] p → a ≤[L] p ∨ b ≤[L] p) :
    WAYBEL_6.isPrime L p := by
  have hP := hL.2.2
  have hI := hL.1
  intro a b ha hb hab
  exact Classical.byContradiction fun hnot => by
    have hap : ¬ a ≤[L] p := fun h => hnot (Or.inl h)
    have hbp : ¬ b ≤[L] p := fun h => hnot (Or.inr h)
    have hIda := continuous_waybelow_isIdeal hL hcont ha
    have hIdb := continuous_waybelow_isIdeal hL hcont hb
    have hexa : YELLOW_0.exSupOf (WAYBEL_3.waybelow L a) L := (YELLOW_0.th15 hP.2.2 _).mpr (hcont.2.1 _ hIda.1 hIda.2.1 hIda.2.2.2)
    have hexb : YELLOW_0.exSupOf (WAYBEL_3.waybelow L b) L := (YELLOW_0.th15 hP.2.2 _).mpr (hcont.2.1 _ hIdb.1 hIdb.2.1 hIdb.2.2.2)
    -- Since a = sup (waybelow a) and ¬ a ≤ p, ∃ x ≪ a with ¬ x ≤ p
    have hexX : ∃ x, x ∈ L.carrier ∧ x ≪[L] a ∧ ¬ x ≤[L] p := Classical.byContradiction fun hno =>
      hap ((hcont.2.2 a ha) ▸ (YELLOW_0.def9 hexa).2.2.1 p hp fun x hxL hxw =>
        Classical.byContradiction fun hxp => hno ⟨x, hxL, (WAYBEL_3.th7 hxL).mp hxw, hxp⟩)
    have hexY : ∃ y, y ∈ L.carrier ∧ y ≪[L] b ∧ ¬ y ≤[L] p := Classical.byContradiction fun hno =>
      hbp ((hcont.2.2 b hb) ▸ (YELLOW_0.def9 hexb).2.2.1 p hp fun y hyL hyw =>
        Classical.byContradiction fun hyp => hno ⟨y, hyL, (WAYBEL_3.th7 hyL).mp hyw, hyp⟩)
    obtain ⟨x, hxL, hxa, hxp⟩ := hexX
    obtain ⟨y, hyL, hyb, hyp⟩ := hexY
    have hmxy := LATTICE3.posetMeet_spec hI hxL hyL
    have hmab := LATTICE3.posetMeet_spec hI ha hb
    -- x ∧ y ≪ a ∧ b (by multiplicativity of L-waybelow via auxiliary property!)
    have hxy_wb_a : LATTICE3.posetMeet L x y ≪[L] a :=
      WAYBEL_3.th2 hP.2.1 hmxy.1 hxL ha ha hmxy.2.1 hxa (hP.1 a ha)
    have hxy_wb_b : LATTICE3.posetMeet L x y ≪[L] b :=
      WAYBEL_3.th2 hP.2.1 hmxy.1 hyL hb hb hmxy.2.2.1 hyb (hP.1 b hb)
    have hxy_wb_ab : LATTICE3.posetMeet L x y ≪[L] LATTICE3.posetMeet L a b :=
      (WAYBEL_4.def1 hmxy.1 hmab.1).mp
        (hmult _ a b hmxy.1 ha hb ((WAYBEL_4.def1 hmxy.1 ha).mpr hxy_wb_a) ((WAYBEL_4.def1 hmxy.1 hb).mpr hxy_wb_b))
    have hxy_wb_p : LATTICE3.posetMeet L x y ≪[L] p :=
      WAYBEL_3.th2 hP.2.1 hmxy.1 hmxy.1 hmab.1 hp (hP.1 _ hmxy.1) hxy_wb_ab hab
    exact (h2 x y hxL hyL hxy_wb_p).elim hxp hyp

/-- WAYBEL_7:44: If L-waybelow is multiplicative in a continuous lower-bounded LATTICE,
then p is pseudoprime iff ∀ a b, a ∧ b ≪ p → a ≤ p ∨ b ≤ p. -/
theorem th44 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hcont : WAYBEL_3.isContinuous L)
    (hmult : isMultiplicative L (WAYBEL_4.waybelowRel L))
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    isPseudoprime L p ↔
      ∀ a b, a ∈ L.carrier → b ∈ L.carrier → LATTICE3.posetMeet L a b ≪[L] p → a ≤[L] p ∨ b ≤[L] p := by
  have hP := hL.2.2
  constructor
  · intro hpp a b ha hb hab
    have ⟨hinf, _⟩ := inf_upair_eq_posetMeet hP.2.2 hL.1 ha hb
    have hAsub : TARSKI.upair a b ⊆ L.carrier := fun z hz => (mem_upair_iff.mp hz).elim (· ▸ ha) (· ▸ hb)
    have hAne : TARSKI.upair a b ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have h : a ∈ TARSKI.upair a b := mem_upair_iff.mpr (Or.inl rfl)
      rw [h0] at h; exact not_mem_empty _ h
    rw [← hinf] at hab
    obtain ⟨c, _, hcA, hcp⟩ := th35 hL hcont hp hpp hAsub (FINSET_1.upair_isFinite a b) hAne hab
    exact (mem_upair_iff.mp hcA).elim (· ▸ Or.inl hcp) (· ▸ Or.inr hcp)
  · intro h2
    exact th34 hL hp (lm3 hL hcont hmult hp h2)

/-- WAYBEL_7:45: If L-waybelow is multiplicative in a continuous lower-bounded LATTICE,
every pseudoprime element is prime. -/
theorem th45 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hcont : WAYBEL_3.isContinuous L)
    (hmult : isMultiplicative L (WAYBEL_4.waybelowRel L))
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hpp : isPseudoprime L p) :
    WAYBEL_6.isPrime L p :=
  lm3 hL hcont hmult hp ((th44 hL hcont hmult hp).mp hpp)

/-- WAYBEL_7:46: In a distributive complete continuous LATTICE, if every pseudoprime element
is prime, then L-waybelow is multiplicative. -/
theorem th46 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hdist : WAYBEL_1.isDistributive L) (_hcont : WAYBEL_3.isContinuous L)
    (hall : ∀ p, p ∈ L.carrier → isPseudoprime L p → WAYBEL_6.isPrime L p) :
    isMultiplicative L (WAYBEL_4.waybelowRel L) := by
  have hP := hL.2.2
  have hI := hL.1
  intro a x y ha hx hy hax hay
  have hm := LATTICE3.posetMeet_spec hI hx hy
  apply (WAYBEL_4.def1 ha hm.1).mpr
  apply (th32 hL hC hdist ha hm.1).mpr
  intro P hPid hPpr hle
  have hexP : YELLOW_0.exSupOf P L := (YELLOW_0.th17 hC hP.2.2 P).1
  have hpMem : YELLOW_0.sup P L ∈ L.carrier := (YELLOW_0.def9 hexP).1
  have hpPrime : WAYBEL_6.isPrime L (YELLOW_0.sup P L) := hall _ hpMem ⟨P, hPid, hPpr, rfl⟩
  rcases hpPrime x y hx hy hle with hxle | hyle
  · exact (th32 hL hC hdist ha hx).mp ((WAYBEL_4.def1 ha hx).mp hax) P hPid hPpr hxle
  · exact (th32 hL hC hdist ha hy).mp ((WAYBEL_4.def1 ha hy).mp hay) P hPid hPpr hyle

end WAYBEL_7
