module

public import MizarCCL.WAYBEL_5
public import MizarCCL.YELLOW_5

/-!
# Mizar YELLOW_7 — Duality in Relation Structures

Translation of Mizar MML article YELLOW_7 (Grzegorz Bancerek).
-/

@[expose] public section

namespace YELLOW_7

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_1

/-- YELLOW_7 synonym: L opp = L~ (dualRelStr L). -/
noncomputable def opp (L : RelStr.{u}) : RelStr.{u} := dualRelStr L

theorem opp_carrier (L : RelStr.{u}) : (opp L).carrier = L.carrier := rfl

theorem opp_opp (L : RelStr.{u}) : opp (opp L) = L := LATTICE3.th8 L

/-- YELLOW_7:1: in L opp, x ≤ y ↔ y ≤ x in L. -/
theorem th1 {L : RelStr.{u}} {x y : TarskiSet.{u}} :
    le (opp L) x y ↔ le L y x :=
  (LATTICE3.th9 (A := L) (a := y) (b := x)).symm

/-- YELLOW_7:2: (x ≤ y in L ↔ y ≤ x in L opp) ∧ (y ≤ x in L ↔ x ≤ y in L opp). -/
theorem th2 {L : RelStr.{u}} {x y : TarskiSet.{u}} :
    (le L x y ↔ le (opp L) y x) ∧ (le L y x ↔ le (opp L) x y) :=
  ⟨LATTICE3.th9, LATTICE3.th9⟩

/-- YELLOW_7:3: L is empty ↔ L opp is empty. -/
theorem th3 (L : RelStr.{u}) :
    STRUCT_0.isEmpty L.toOneSorted ↔ STRUCT_0.isEmpty (opp L).toOneSorted := Iff.rfl

/-- YELLOW_7:4: L is reflexive ↔ L opp is reflexive. -/
theorem th4 (L : RelStr.{u}) : isReflexive L ↔ isReflexive (opp L) :=
  ⟨fun h x hx => th1.mpr (h x hx), fun h x hx => th1.mp (h x hx)⟩

/-- YELLOW_7:5: L is antisymmetric ↔ L opp is antisymmetric. -/
theorem th5 (L : RelStr.{u}) : isAntisymmetric L ↔ isAntisymmetric (opp L) :=
  ⟨fun h x y hx hy hxy hyx => h y x hy hx (th1.mp hxy) (th1.mp hyx) |>.symm,
   fun h x y hx hy hxy hyx => h y x hy hx (th1.mpr hxy) (th1.mpr hyx) |>.symm⟩

/-- YELLOW_7:6: L is transitive ↔ L opp is transitive. -/
theorem th6 (L : RelStr.{u}) : isTransitive L ↔ isTransitive (opp L) :=
  ⟨fun h x y z hx hy hz hxy hyz => th1.mpr (h z y x hz hy hx (th1.mp hyz) (th1.mp hxy)),
   fun h x y z hx hy hz hxy hyz => th1.mp (h z y x hz hy hx (th1.mpr hyz) (th1.mpr hxy))⟩

/-- YELLOW_7:7: L is connected ↔ L opp is connected. -/
theorem th7 (L : RelStr.{u}) : WAYBEL_0.isConnected L ↔ WAYBEL_0.isConnected (opp L) :=
  ⟨fun h x y hx hy => (h x y hx hy).elim (fun h1 => Or.inr (th1.mpr h1)) (fun h1 => Or.inl (th1.mpr h1)),
   fun h x y hx hy => (h x y hx hy).elim (fun h1 => Or.inr (th1.mp h1)) (fun h1 => Or.inl (th1.mp h1))⟩

/-- YELLOW_7:8: (x is_<=_than X in L ↔ x is_>=_than X in L opp) ∧ dual. -/
theorem th8 {L : RelStr.{u}} {x X : TarskiSet.{u}} :
    (isLEThan L x X ↔ isSetLEThan (opp L) X x) ∧
      (isSetLEThan L X x ↔ isLEThan (opp L) x X) :=
  ⟨⟨fun h b hb hbX => th1.mpr (h b hb hbX), fun h b hb hbX => th1.mp (h b hb hbX)⟩,
   ⟨fun h b hb hbX => th1.mpr (h b hb hbX), fun h b hb hbX => th1.mp (h b hb hbX)⟩⟩

/-- YELLOW_7:9: dual of Th8 from L opp. -/
theorem th9 {L : RelStr.{u}} {x X : TarskiSet.{u}} :
    (isLEThan (opp L) x X ↔ isSetLEThan L X x) ∧
      (isSetLEThan (opp L) X x ↔ isLEThan L x X) :=
  ⟨th8.2.symm, th8.1.symm⟩

/-- YELLOW_7:10: ex_sup_of X, L ↔ ex_inf_of X, L opp. -/
theorem th10 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    exSupOf X L ↔ exInfOf X (opp L) := by
  constructor
  · rintro ⟨a, ha, hge, hle, huniq⟩
    refine ⟨a, ha, th8.2.mp hge, fun b hb hble => th1.mpr (hle b hb (th8.2.mpr hble)),
      fun b hb hbge hble => huniq b hb (th8.2.mpr hbge) (fun c hc hcle => th1.mp (hble c hc (th8.2.mp hcle)))⟩
  · rintro ⟨a, ha, hle, hge, huniq⟩
    refine ⟨a, ha, th8.2.mpr hle, fun b hb hbge => th1.mp (hge b hb (th8.2.mp hbge)),
      fun b hb hble hbge => huniq b hb (th8.2.mp hble) (fun c hc hcge => th1.mpr (hbge c hc (th8.2.mpr hcge)))⟩

/-- YELLOW_7:11: ex_sup_of X, L opp ↔ ex_inf_of X, L. -/
theorem th11 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    exSupOf X (opp L) ↔ exInfOf X L := by
  rw [th10, opp_opp]

/-- YELLOW_7:12: if ex_sup_of X, L (or ex_inf_of X, L opp) then sup X L = inf X (L opp). -/
theorem th12 {L : RelStr.{u}} {X : TarskiSet.{u}}
    (hex : exSupOf X L ∨ exInfOf X (opp L)) :
    sup X L = inf X (opp L) := by
  have hexS : exSupOf X L := hex.elim id th10.mpr
  have hexI : exInfOf X (opp L) := th10.mp hexS
  have hs := YELLOW_0.def9 hexS
  have hi := YELLOW_0.def10 hexI
  exact hi.2.2.2 _ hs.1 (th8.2.mp hs.2.1) (fun b hb hble => th1.mpr (hs.2.2.1 b hb (th8.2.mpr hble)))

/-- YELLOW_7:13: if ex_inf_of X, L (or ex_sup_of X, L opp) then inf X L = sup X (L opp). -/
theorem th13 {L : RelStr.{u}} {X : TarskiSet.{u}}
    (hex : exInfOf X L ∨ exSupOf X (opp L)) :
    inf X L = sup X (opp L) := by
  have h := th12 (L := opp L) (X := X) (by rw [opp_opp]; exact hex.symm)
  rw [opp_opp] at h
  exact h.symm

/-- YELLOW_7:14: equality of RelStr preserves with_infima. -/
theorem th14 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : withInfima L1) : withInfima L2 :=
  heq ▸ h

/-- YELLOW_7:15: equality of RelStr preserves with_suprema. -/
theorem th15 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : withSuprema L1) : withSuprema L2 :=
  heq ▸ h

/-- YELLOW_7:16: L is with_infima ↔ L opp is with_suprema. -/
theorem th16 (L : RelStr.{u}) : withInfima L ↔ withSuprema (opp L) := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun a b ha hb => ?_⟩
    obtain ⟨m, hm, hma, hmb, hgr⟩ := h a b ha hb
    exact ⟨m, hm, th1.mpr hma, th1.mpr hmb, fun c hc hac hbc => th1.mpr (hgr c hc (th1.mp hac) (th1.mp hbc))⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun a b ha hb => ?_⟩
    obtain ⟨m, hm, ham, hbm, hle⟩ := h a b ha hb
    exact ⟨m, hm, th1.mp ham, th1.mp hbm, fun c hc hca hcb => th1.mp (hle c hc (th1.mpr hca) (th1.mpr hcb))⟩

/-- Registration: L is with_suprema ↔ L opp is with_infima. -/
theorem reg_withSuprema_opp (L : RelStr.{u}) : withSuprema L ↔ withInfima (opp L) := by
  have := th16 (opp L)
  rw [opp_opp] at this
  exact this.symm

/-- YELLOW_7:17: L is complete ↔ L opp is complete. -/
theorem th17 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) :
    isCompletePoset L ↔ isCompletePoset (opp L) := by
  have aux : ∀ M : RelStr.{u}, ¬ STRUCT_0.isEmpty M.toOneSorted →
      isCompletePoset M → isCompletePoset (opp M) := by
    intro M hMne hMc X
    -- In M opp, sup X exists iff inf X exists in M
    have hinfM : ∃ a, a ∈ M.carrier ∧ isLEThan M a X ∧
        ∀ b, b ∈ M.carrier → isLEThan M b X → le M b a := by
      let LB := AXIOMS.sep M.carrier (fun b => isLEThan M b X)
      obtain ⟨s, hs, hsge, hsle⟩ := hMc LB
      refine ⟨s, hs, ?_, fun b hb hble => hsge b hb ((AXIOMS.sep_iff _ _ _).mpr ⟨hb, hble⟩)⟩
      intro x hx hxX
      exact hsle x hx fun b hb hbLB => ((AXIOMS.sep_iff _ _ _).mp hbLB).2 x hx hxX
    obtain ⟨a, ha, hale, hagr⟩ := hinfM
    exact ⟨a, ha, th8.1.mp hale, fun b hb hbge => th1.mpr (hagr b hb (th8.1.mpr hbge))⟩
  exact ⟨aux L hLne, fun h => opp_opp L ▸ aux (opp L) hLne h⟩

/-- YELLOW_7:18: WAYBEL_0.fininfs X in L = WAYBEL_0.finsups X in L opp ∧ WAYBEL_0.finsups X in L = WAYBEL_0.fininfs X in L opp. -/
theorem th18 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    WAYBEL_0.fininfs L X = WAYBEL_0.finsups (opp L) X ∧ WAYBEL_0.finsups L X = WAYBEL_0.fininfs (opp L) X := by
  have h1 : WAYBEL_0.fininfs L X = WAYBEL_0.finsups (opp L) X := by
    apply TARSKI.extensionality; intro z; constructor
    · intro hz
      obtain ⟨hzL, Y, hYfin, hYX, hexI, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨hzL, Y, hYfin, hYX, th11.mpr hexI, th13 (Or.inl hexI)⟩
    · intro hz
      obtain ⟨hzL, Y, hYfin, hYX, hexS, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨hzL, Y, hYfin, hYX, th11.mp hexS, (th13 (Or.inr hexS)).symm⟩
  have h2 : WAYBEL_0.finsups L X = WAYBEL_0.fininfs (opp L) X := by
    apply TARSKI.extensionality; intro z; constructor
    · intro hz
      obtain ⟨hzL, Y, hYfin, hYX, hexS, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨hzL, Y, hYfin, hYX, th10.mp hexS, th12 (Or.inl hexS)⟩
    · intro hz
      obtain ⟨hzL, Y, hYfin, hYX, hexI, rfl⟩ := (AXIOMS.sep_iff _ _ _).mp hz
      exact (AXIOMS.sep_iff _ _ _).mpr
        ⟨hzL, Y, hYfin, hYX, th10.mpr hexI, (th12 (Or.inr hexI)).symm⟩
  exact ⟨h1, h2⟩

/-- YELLOW_7:19: WAYBEL_0.downarrow X in L = WAYBEL_0.uparrow X in L opp ∧ WAYBEL_0.uparrow X in L = WAYBEL_0.downarrow X in L opp. -/
theorem th19 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    WAYBEL_0.downarrow L X = WAYBEL_0.uparrow (opp L) X ∧ WAYBEL_0.uparrow L X = WAYBEL_0.downarrow (opp L) X := by
  constructor
  · apply TARSKI.extensionality; intro z
    simp only [WAYBEL_0.downarrow, WAYBEL_0.uparrow, AXIOMS.sep_iff, opp_carrier, th1]
  · apply TARSKI.extensionality; intro z
    simp only [WAYBEL_0.downarrow, WAYBEL_0.uparrow, AXIOMS.sep_iff, opp_carrier, th1]

/-- YELLOW_7:20: WAYBEL_0.downarrowPt x in L = WAYBEL_0.uparrowPt x in L opp ∧ dual. -/
theorem th20 {L : RelStr.{u}} {x : TarskiSet.{u}} :
    WAYBEL_0.downarrowPt L x = WAYBEL_0.uparrowPt (opp L) x ∧ WAYBEL_0.uparrowPt L x = WAYBEL_0.downarrowPt (opp L) x :=
  ⟨th19.1, th19.2⟩

/-- YELLOW_7:21: x /\ y in L = x \/ y in L opp. -/
theorem th21 {L : RelStr.{u}} (hP : isPoset L) (hI : withInfima L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    posetMeet L x y = posetJoin (opp L) x y := by
  have hm := posetMeet_spec hI hx hy
  have hS := (th16 L).mp hI
  exact posetJoin_unique ((th5 L).mp hP.2.2) hS hx hy hm.1 (th1.mpr hm.2.1) (th1.mpr hm.2.2.1)
    (fun c hc hxc hyc => th1.mpr (hm.2.2.2 c hc (th1.mp hxc) (th1.mp hyc))) |>.symm

/-- YELLOW_7:22: same as Th21 viewed from L opp. -/
theorem th22 {L : RelStr.{u}} (hP : isPoset L) (hI : withInfima L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    posetMeet L x y = posetJoin (opp L) x y := th21 hP hI hx hy

/-- YELLOW_7:23: x \/ y in L = x /\ y in L opp. -/
theorem th23 {L : RelStr.{u}} (hP : isPoset L) (hS : withSuprema L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    posetJoin L x y = posetMeet (opp L) x y := by
  have h := th21 (L := opp L) (LATTICE3.dualRelStr_isPoset hP) ((reg_withSuprema_opp L).mp hS) hx hy
  rw [opp_opp] at h
  exact h.symm

/-- YELLOW_7:24: same as Th23 viewed from L opp. -/
theorem th24 {L : RelStr.{u}} (hP : isPoset L) (hS : withSuprema L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    posetJoin L x y = posetMeet (opp L) x y := th23 hP hS hx hy

/-- YELLOW_7:25: L is distributive ↔ L opp is distributive. -/
theorem th25 {L : RelStr.{u}} (hLat : WAYBEL_0.isLATTICE L) :
    isDistributive L ↔ isDistributive (opp L) := by
  have hLatOpp : WAYBEL_0.isLATTICE (opp L) :=
    ⟨(reg_withSuprema_opp L).mp hLat.2.1, (th16 L).mp hLat.1, LATTICE3.dualRelStr_isPoset hLat.2.2⟩
  have aux : ∀ M : RelStr.{u}, WAYBEL_0.isLATTICE M → isDistributive M → isDistributive (opp M) := by
    intro M hM hd x y z hx hy hz
    have hP := hM.2.2
    rw [← th23 hP hM.2.1 hx (posetJoin_spec ((th16 M).mp hM.1) hy hz).1,
        ← th21 hP hM.1 hy hz,
        ← th23 hP hM.2.1 hx hy, ← th23 hP hM.2.1 hx hz,
        ← th21 hP hM.1 (posetJoin_spec hM.2.1 hx hy).1 (posetJoin_spec hM.2.1 hx hz).1]
    exact YELLOW_5.th17 hM hd hx hy hz
  exact ⟨aux L hLat, fun h => opp_opp L ▸ aux (opp L) hLatOpp h⟩

/-- YELLOW_7:26: X is directed in L ↔ X is filtered in L opp. -/
theorem th26 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    WAYBEL_0.isDirected L X ↔ WAYBEL_0.isFiltered (opp L) X := by
  constructor
  · intro h x y hx hy hxX hyX
    obtain ⟨z, hz, hzX, hxz, hyz⟩ := h x y hx hy hxX hyX
    exact ⟨z, hz, hzX, th1.mpr hxz, th1.mpr hyz⟩
  · intro h x y hx hy hxX hyX
    obtain ⟨z, hz, hzX, hxz, hyz⟩ := h x y hx hy hxX hyX
    exact ⟨z, hz, hzX, th1.mp hxz, th1.mp hyz⟩

/-- YELLOW_7:27: X is directed in L opp ↔ X is filtered in L. -/
theorem th27 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    WAYBEL_0.isDirected (opp L) X ↔ WAYBEL_0.isFiltered L X := by
  have := th26 (L := opp L) (X := X); rwa [opp_opp] at this

/-- YELLOW_7:28: X is lower in L ↔ X is upper in L opp. -/
theorem th28 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    WAYBEL_0.isLower L X ↔ WAYBEL_0.isUpper (opp L) X :=
  ⟨fun h x y hx hy hxX hxy => h x y hx hy hxX (th1.mp hxy),
   fun h x y hx hy hxX hxy => h x y hx hy hxX (th1.mpr hxy)⟩

/-- YELLOW_7:29: X is lower in L opp ↔ X is upper in L. -/
theorem th29 {L : RelStr.{u}} {X : TarskiSet.{u}} :
    WAYBEL_0.isLower (opp L) X ↔ WAYBEL_0.isUpper L X := by
  have := th28 (L := opp L) (X := X); rwa [opp_opp] at this

/-- YELLOW_7:30: L is lower-bounded ↔ L opp is upper-bounded. -/
theorem th30 (L : RelStr.{u}) : isLowerBounded L ↔ isUpperBounded (opp L) :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, th8.1.mp h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, th8.1.mpr h⟩⟩

/-- YELLOW_7:31: L opp is lower-bounded ↔ L is upper-bounded. -/
theorem th31 (L : RelStr.{u}) : isLowerBounded (opp L) ↔ isUpperBounded L := by
  have := th30 (opp L); rwa [opp_opp] at this

/-- YELLOW_7:32: L is bounded ↔ L opp is bounded. -/
theorem th32 (L : RelStr.{u}) : isBounded L ↔ isBounded (opp L) :=
  ⟨fun ⟨h1, h2⟩ => ⟨(th31 L).mpr h2, (th30 L).mp h1⟩,
   fun ⟨h1, h2⟩ => ⟨(th30 L).mpr h2, (th31 L).mp h1⟩⟩

/-- YELLOW_7:33: Bottom L = Top (L opp). -/
theorem th33 {L : RelStr.{u}} (ha : isAntisymmetric L) (hlb : isLowerBounded L) :
    Bottom L = Top (opp L) :=
  th12 (Or.inl (YELLOW_0.th42 hlb ha).1)

/-- YELLOW_7:34: Top L = Bottom (L opp). -/
theorem th34 {L : RelStr.{u}} (ha : isAntisymmetric L) (hub : isUpperBounded L) :
    Top L = Bottom (opp L) :=
  th13 (Or.inl (YELLOW_0.th43 hub ha).1)

/-- YELLOW_7:35: y is_a_complement_of x in L ↔ y is_a_complement_of x in L opp. -/
theorem th35 {L : RelStr.{u}} (hLat : WAYBEL_0.isLATTICE L) (hb : isBounded L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    isComplementOf L y x ↔ isComplementOf (opp L) y x := by
  have hP := hLat.2.2
  unfold isComplementOf
  rw [th21 hP hLat.1 hx hy, th23 hP hLat.2.1 hx hy, th33 hP.2.2 hb.1, th34 hP.2.2 hb.2]
  exact and_comm

/-- YELLOW_7:36: L is complemented ↔ L opp is complemented. -/
theorem th36 {L : RelStr.{u}} (hLat : WAYBEL_0.isLATTICE L) (hb : isBounded L) :
    isComplemented L ↔ isComplemented (opp L) :=
  ⟨fun h x hx => let ⟨y, hy, hcy⟩ := h x hx; ⟨y, hy, (th35 hLat hb hx hy).mp hcy⟩,
   fun h x hx => let ⟨y, hy, hcy⟩ := h x hx; ⟨y, hy, (th35 hLat hb hx hy).mpr hcy⟩⟩

/-- Registration: if L is Boolean then L opp is Boolean. -/
theorem reg_Boolean_opp {L : RelStr.{u}} (hB : isBoolean L) : isBoolean (opp L) :=
  ⟨⟨(reg_withSuprema_opp L).mp hB.1.2.1, (th16 L).mp hB.1.1, LATTICE3.dualRelStr_isPoset hB.1.2.2⟩,
   (th32 L).mp hB.2.1, (th25 hB.1).mp hB.2.2.1, (th36 hB.1 hB.2.1).mp hB.2.2.2⟩

/-- YELLOW_7:37: in a Boolean lattice, neg (L opp) x = neg L x. -/
theorem th37 {L : RelStr.{u}} (hB : isBoolean L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    neg (opp L) x = neg L x := by
  have hH := Boolean_isHeyting hB
  have hnxM := WAYBEL_1.neg_mem hH hB.2.1.1 hx
  have hcompL : isComplementOf L (neg L x) x := (YELLOW_5.th11 hB hx hnxM).mpr rfl
  have hcompOpp : isComplementOf (opp L) (neg L x) x := (th35 hB.1 hB.2.1 hx hnxM).mp hcompL
  exact ((YELLOW_5.th11 (reg_Boolean_opp hB) hx hnxM).mp hcompOpp).symm

/-- YELLOW_7:def 1: ComplMap L : L → L opp sending x to 'not' x. -/
noncomputable def ComplMap (L : RelStr.{u}) : TarskiSet.{u} :=
  Classical.choose (FUNCT_1.sch_Lambda L.carrier (fun x => neg L x))

theorem ComplMap_spec (L : RelStr.{u}) :
    FUNCT_1.isFunction (ComplMap L) ∧ RELAT_1.dom (ComplMap L) = L.carrier ∧
      ∀ x, x ∈ L.carrier → FUNCT_1.apply (ComplMap L) x = neg L x :=
  Classical.choose_spec (FUNCT_1.sch_Lambda L.carrier (fun x => neg L x))

theorem ComplMap_isFunctionOf {L : RelStr.{u}} (hB : isBoolean L) :
    FUNCT_2.isFunctionOf (ComplMap L) L.carrier (opp L).carrier := by
  obtain ⟨hf, hdom, happ⟩ := ComplMap_spec L
  have hrng : RELAT_1.rng (ComplMap L) ⊆ L.carrier := by
    intro y hy
    obtain ⟨x, hxdom, hyx⟩ := (FUNCT_1.def3 hf.2).mp hy
    have hxL : x ∈ L.carrier := hdom ▸ hxdom
    rw [hyx, happ x hxL]
    exact WAYBEL_1.neg_mem (Boolean_isHeyting hB) hB.2.1.1 hxL
  have := FUNCT_2.th2 hf hrng
  rwa [hdom] at this

/-- Registration: ComplMap L is one-to-one for a Boolean lattice. -/
theorem reg_ComplMap_oneToOne {L : RelStr.{u}} (hB : isBoolean L) :
    FUNCT_1.isOneToOne (ComplMap L) := by
  obtain ⟨hf, hdom, happ⟩ := ComplMap_spec L
  have hdn := ((WAYBEL_1.th87 hB.1 hB.2.1).mp hB.2.2).2
  intro x1 x2 hx1 hx2 heq
  have hx1L : x1 ∈ L.carrier := hdom ▸ hx1
  have hx2L : x2 ∈ L.carrier := hdom ▸ hx2
  rw [happ x1 hx1L, happ x2 hx2L] at heq
  have h2 := congrArg (neg L) heq
  rwa [hdn x1 hx1L, hdn x2 hx2L] at h2

/-- Registration: ComplMap L is an isomorphism from L to L opp for a Boolean lattice. -/
theorem reg_ComplMap_isomorphic {L : RelStr.{u}} (hB : isBoolean L) :
    WAYBEL_0.isIsomorphic L (opp L) (ComplMap L) := by
  have hLne : ¬ STRUCT_0.isEmpty L.toOneSorted := hB.1.1.1
  have hoto := reg_ComplMap_oneToOne hB
  obtain ⟨hf, hdom, happ⟩ := ComplMap_spec L
  have hdn := ((WAYBEL_1.th87 hB.1 hB.2.1).mp hB.2.2).2
  have hmono : ORDERS_3.isMonotone L (opp L) (ComplMap L) := by
    intro x y hx hy hxy
    rw [happ x hx, happ y hy]
    exact th1.mpr (YELLOW_5.th37 hB hx hy hxy)
  have hinv_eq : FUNCT_1.inv (ComplMap L) = ComplMap L := by
    have hinvf := FUNCT_1.inv_isFunction hf hoto
    have hinvdom : RELAT_1.dom (FUNCT_1.inv (ComplMap L)) = L.carrier := by
      rw [← (FUNCT_1.th33 hoto).1]
      apply TARSKI.extensionality; intro y; constructor
      · intro hy
        obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.2).mp hy
        rw [happ x (hdom ▸ hxdom)]
        exact WAYBEL_1.neg_mem (Boolean_isHeyting hB) hB.2.1.1 (hdom ▸ hxdom)
      · intro hy
        have hnyL := WAYBEL_1.neg_mem (Boolean_isHeyting hB) hB.2.1.1 hy
        apply (FUNCT_1.def3 hf.2).mpr
        exact ⟨neg L y, hdom.symm ▸ hnyL, (happ _ hnyL).trans (hdn y hy) |>.symm⟩
    apply FUNCT_1.th2 hinvf hf (hinvdom.trans hdom.symm)
    intro y hy
    have hyL : y ∈ L.carrier := hinvdom ▸ hy
    have hnyL := WAYBEL_1.neg_mem (Boolean_isHeyting hB) hB.2.1.1 hyL
    have hval : FUNCT_1.apply (ComplMap L) (neg L y) = y := (happ _ hnyL).trans (hdn y hyL)
    have hpair : TARSKI.pair (neg L y) y ∈ ComplMap L :=
      (FUNCT_1.th1 hf.2).mpr ⟨hdom.symm ▸ hnyL, hval.symm⟩
    have hpair_inv : TARSKI.pair y (neg L y) ∈ FUNCT_1.inv (ComplMap L) := by
      rw [FUNCT_1.def5 hoto]; exact (RELAT_1.def7 _ _ _).mpr hpair
    have hinv_y : FUNCT_1.apply (FUNCT_1.inv (ComplMap L)) y = neg L y :=
      (((FUNCT_1.th1 hinvf.2).mp hpair_inv).2).symm
    rw [hinv_y, happ y hyL]
  have hinv_fun : FUNCT_2.isFunctionOf (FUNCT_1.inv (ComplMap L)) (opp L).carrier L.carrier := by
    rw [hinv_eq]; exact ComplMap_isFunctionOf hB
  have hinv_mono : ORDERS_3.isMonotone (opp L) L (FUNCT_1.inv (ComplMap L)) := by
    rw [hinv_eq]
    intro x y hx hy hxy
    rw [happ x hx, happ y hy]
    exact YELLOW_5.th37 hB hy hx (th1.mp hxy)
  exact Or.inl ⟨hLne, hLne, hoto, hmono, hinv_fun, hinv_mono⟩

/-- YELLOW_7:38: every Boolean lattice is isomorphic to its dual L opp. -/
theorem th38 {L : RelStr.{u}} (hB : isBoolean L) :
    ∃ f, FUNCT_2.isFunctionOf f L.carrier (opp L).carrier ∧ WAYBEL_0.isIsomorphic L (opp L) f :=
  ⟨ComplMap L, ComplMap_isFunctionOf hB, reg_ComplMap_isomorphic hB⟩

/-- YELLOW_7:39: function type invariance under opp. -/
theorem th39 {S T : RelStr.{u}} {f : TarskiSet.{u}} :
    (FUNCT_2.isFunctionOf f S.carrier T.carrier ↔ FUNCT_2.isFunctionOf f (opp S).carrier T.carrier) ∧
    (FUNCT_2.isFunctionOf f S.carrier T.carrier ↔ FUNCT_2.isFunctionOf f S.carrier (opp T).carrier) ∧
    (FUNCT_2.isFunctionOf f S.carrier T.carrier ↔ FUNCT_2.isFunctionOf f (opp S).carrier (opp T).carrier) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- YELLOW_7:40: f : S → T is monotone ↔ f : S → T opp is antitone, and dual. -/
theorem th40 {S T : RelStr.{u}} {f : TarskiSet.{u}} :
    (ORDERS_3.isMonotone S T f ↔ WAYBEL_0.isAntitone S (opp T) f) ∧
      (WAYBEL_0.isAntitone S T f ↔ ORDERS_3.isMonotone S (opp T) f) :=
  ⟨⟨fun h x y hx hy hxy => th1.mpr (h x y hx hy hxy),
    fun h x y hx hy hxy => th1.mp (h x y hx hy hxy)⟩,
   ⟨fun h x y hx hy hxy => th1.mpr (h x y hx hy hxy),
    fun h x y hx hy hxy => th1.mp (h x y hx hy hxy)⟩⟩

/-- YELLOW_7:41: f : S → T opp is monotone ↔ f : S opp → T is monotone, and dual. -/
theorem th41 {S T : RelStr.{u}} {f : TarskiSet.{u}} :
    (ORDERS_3.isMonotone S (opp T) f ↔ ORDERS_3.isMonotone (opp S) T f) ∧
      (WAYBEL_0.isAntitone S (opp T) f ↔ WAYBEL_0.isAntitone (opp S) T f) :=
  ⟨⟨fun h x y hx hy hxy => th1.mp (h y x hy hx (th1.mp hxy)),
    fun h x y hx hy hxy => th1.mpr (h y x hy hx (th1.mpr hxy))⟩,
   ⟨fun h x y hx hy hxy => th1.mp (h y x hy hx (th1.mp hxy)),
    fun h x y hx hy hxy => th1.mpr (h y x hy hx (th1.mpr hxy))⟩⟩

/-- YELLOW_7:42: f : S → T is monotone ↔ f : S opp → T opp is monotone, and dual. -/
theorem th42 {S T : RelStr.{u}} {f : TarskiSet.{u}} :
    (ORDERS_3.isMonotone S T f ↔ ORDERS_3.isMonotone (opp S) (opp T) f) ∧
      (WAYBEL_0.isAntitone S T f ↔ WAYBEL_0.isAntitone (opp S) (opp T) f) :=
  ⟨⟨fun h x y hx hy hxy => th1.mpr (h y x hy hx (th1.mp hxy)),
    fun h x y hx hy hxy => th1.mp (h y x hy hx (th1.mpr hxy))⟩,
   ⟨fun h x y hx hy hxy => th1.mpr (h y x hy hx (th1.mp hxy)),
    fun h x y hx hy hxy => th1.mp (h y x hy hx (th1.mpr hxy))⟩⟩

/-- YELLOW_7:43: Connection type invariance under opp. -/
theorem th43 {S T : RelStr.{u}} {f : TarskiSet.{u}} :
    (WAYBEL_1.isConnection S T f ↔ WAYBEL_1.isConnection (opp S) T f) ∧
    (WAYBEL_1.isConnection S T f ↔ WAYBEL_1.isConnection S (opp T) f) ∧
    (WAYBEL_1.isConnection S T f ↔ WAYBEL_1.isConnection (opp S) (opp T) f) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- YELLOW_7:44: [f, g] is Galois between S and T ↔ [g, f] is Galois between T opp and S opp. -/
theorem th44 {S T : RelStr.{u}} {f g : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f S.carrier T.carrier)
    (hg : FUNCT_2.isFunctionOf g T.carrier S.carrier) :
    isGalois S T (TARSKI.pair f g) ↔ isGalois (opp T) (opp S) (TARSKI.pair g f) := by
  rw [WAYBEL_1.th8 hf hg, WAYBEL_1.th8 (S := opp T) (T := opp S) hg hf]
  constructor
  · rintro ⟨hfm, hgm, hiff⟩
    refine ⟨th42.1.mp hgm, th42.1.mp hfm, fun s t hs ht => ?_⟩
    exact th1.trans ((hiff t s ht hs).symm.trans th1.symm)
  · rintro ⟨hgm, hfm, hiff⟩
    refine ⟨th42.1.mpr hfm, th42.1.mpr hgm, fun t s ht hs => ?_⟩
    exact th1.symm.trans ((hiff s t hs ht).symm.trans th1)


/-! ## Double-Indexed Sets and Complete Distributivity Duality (Th45–Th51) -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

/-- YELLOW_7:45: for a DoubleIndexedSet F of K, D (D ≠ ∅, K MSS of J), doms F = K. -/
theorem th45 {J D K F : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hK : PBOOLE.isManySortedSet J K) (hF : WAYBEL_5.isDoubleIndexedSet J D K F) :
    FUNCT_6.doms F = K := by
  have hdom : RELAT_1.dom (FUNCT_6.doms F) = J := by
    rw [FUNCT_6.th59 (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF),
        (WAYBEL_5.doubleIndexed_dom hF).2]
  apply FUNCT_1.th2 (FUNCT_6.doms_isFunction F) hK.1 (hdom.trans hK.2.symm)
  intro j hj
  have hjJ : j ∈ J := hdom ▸ hj
  rw [WAYBEL_5.doms_apply_dom (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF)
        ((WAYBEL_5.doubleIndexed_dom hF).2 ▸ hjJ)]
  exact FUNCT_2.functionOf_dom_eq (WAYBEL_5.th6 hF hjJ) hD

/-- YELLOW_7 redefinition: F..(j, k) ∈ D for a DoubleIndexedSet F of K, D. -/
theorem doubleIndexed_apply_mem {J D K F j k : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hF : WAYBEL_5.isDoubleIndexedSet J D K F)
    (hj : j ∈ J) (hk : k ∈ FUNCT_1.apply K j) :
    FUNCT_1.apply (FUNCT_1.apply F j) k ∈ D :=
  WAYBEL_5.apply_mem_of_functionOf (WAYBEL_5.th6 hF hj) hD hk

/-- YELLOW_7:46: DoubleIndexedSet of K, L ↔ DoubleIndexedSet of K, L opp. -/
theorem th46 {L : RelStr.{u}} {J K F : TarskiSet.{u}} :
    WAYBEL_5.isDoubleIndexedSet J L.carrier K F ↔
      WAYBEL_5.isDoubleIndexedSet J (opp L).carrier K F := Iff.rfl

/-- YELLOW_7:47: Sup (rng (Infs F L)) L ≤ Inf (rng (Sups (Frege F) L)) L. -/
theorem th47 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : isPoset L) (hc : isCompletePoset L)
    {J K F : TarskiSet.{u}}
    (hF : WAYBEL_5.isDoubleIndexedSet J L.carrier K F) :
    le L (sup (RELAT_1.rng (WAYBEL_5.Infs F L)) L)
      (inf (RELAT_1.rng (WAYBEL_5.Sups (FUNCT_6.Frege F) L)) L) := by
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  have hexS := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (WAYBEL_5.Infs F L))).1
  have hexI := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (WAYBEL_5.Sups (FUNCT_6.Frege F) L))).2
  apply (YELLOW_0.def9 hexS).2.2.1 _ (YELLOW_0.def10 hexI).1
  intro a haL haR
  obtain ⟨j, hjdom, rfl⟩ := WAYBEL_5.th13.2.mp haR
  have hjJ : j ∈ J := (WAYBEL_5.doubleIndexed_dom hF).2 ▸ hjdom
  apply (YELLOW_0.def10 hexI).2.2.1 _ haL
  intro b hbL hbR
  obtain ⟨f, hfdom, rfl⟩ := WAYBEL_5.th13.1.mp hbR
  have hff := WAYBEL_5.frege_dom_isFunction (WAYBEL_5.doubleIndexed_dom hF).1 hfdom
  have hfjK := WAYBEL_5.lm6 hLne' hF hff hfdom hjJ
  have hval := WAYBEL_5.lm5 hF hff hfdom hjJ
  have hvalM := WAYBEL_5.apply_mem_of_functionOf (WAYBEL_5.th6 hF hjJ) hLne' hfjK
  have hFj := WAYBEL_5.th6 hF hjJ
  have hvalInFj : FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply f j) ∈
      RELAT_1.rng (FUNCT_1.apply F j) :=
    (FUNCT_1.def3 hFj.1.1.2).mpr ⟨FUNCT_1.apply f j, (FUNCT_2.functionOf_dom_eq hFj hLne') ▸ hfjK, rfl⟩
  have h1 : le L (inf (RELAT_1.rng (FUNCT_1.apply F j)) L)
      (FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply f j)) :=
    (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).2.1 _ hvalM hvalInFj
  have h2 : le L (FUNCT_1.apply (FUNCT_1.apply F j) (FUNCT_1.apply f j))
      (sup (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege F) f)) L) :=
    (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).2.1 _ hvalM hval.2
  exact hP.2.1 _ _ _ haL hvalM hbL h1 h2

/-- Key combinatorial lemma for Th48: for any g ∈ dom (Frege (Frege F)),
    there exists j ∈ J such that rng (F.j) ⊆ rng ((Frege (Frege F)).g). -/
private theorem frege_frege_sub {J D K F g : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u}))
    (hF : WAYBEL_5.isDoubleIndexedSet J D K F)
    (hgdom : g ∈ RELAT_1.dom (FUNCT_6.Frege (FUNCT_6.Frege F))) :
    ∃ j, j ∈ J ∧ RELAT_1.rng (FUNCT_1.apply F j) ⊆
      RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_6.Frege F)) g) := by
  have hFrF_di : WAYBEL_5.isDoubleIndexedSet (RELAT_1.dom (FUNCT_6.Frege F)) D
      (FUNCOP_1.mapsTo (RELAT_1.dom (FUNCT_6.Frege F)) J) (FUNCT_6.Frege F) := by
    refine ⟨⟨FUNCT_6.Frege_isFunction F, rfl⟩, fun f hf => ?_⟩
    rw [FUNCOP_1.th7 hf, FUNCOP_1.th7 hf]
    exact WAYBEL_5.th10 hF (WAYBEL_5.frege_dom_isFunction (WAYBEL_5.doubleIndexed_dom hF).1 hf) hf
  have hgf := WAYBEL_5.frege_dom_isFunction (WAYBEL_5.doubleIndexed_dom hFrF_di).1 hgdom
  apply Classical.byContradiction
  intro hno
  have hmiss : ∀ j, j ∈ J → ∃ k, k ∈ FUNCT_1.apply K j ∧
      FUNCT_1.apply (FUNCT_1.apply F j) k ∉
        RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_6.Frege F)) g) := by
    intro j hj
    apply Classical.byContradiction
    intro hall
    apply hno
    refine ⟨j, hj, fun y hy => ?_⟩
    have hFj := WAYBEL_5.th6 hF hj
    obtain ⟨k, hkdom, rfl⟩ := (FUNCT_1.def3 hFj.1.1.2).mp hy
    have hkK : k ∈ FUNCT_1.apply K j := (FUNCT_2.functionOf_dom_eq hFj hD) ▸ hkdom
    exact Classical.byContradiction fun hnin => hall ⟨k, hkK, hnin⟩
  let f := Classical.choose (FUNCT_1.sch_Lambda J (fun j =>
    open Classical in if hj : j ∈ J then Classical.choose (hmiss j hj) else (∅ : TarskiSet.{u})))
  have hfspec : FUNCT_1.isFunction f ∧ RELAT_1.dom f = J ∧
      ∀ j, j ∈ J → FUNCT_1.apply f j =
        (open Classical in if hj : j ∈ J then Classical.choose (hmiss j hj) else (∅ : TarskiSet.{u})) :=
    Classical.choose_spec (FUNCT_1.sch_Lambda J _)
  have hfdom : f ∈ RELAT_1.dom (FUNCT_6.Frege F) := by
    rw [(FUNCT_6.def7 F).1]
    apply (CARD_3.def5 (FUNCT_6.doms_isFunction F) f).mpr
    refine ⟨f, hfspec.1, rfl, ?_, ?_⟩
    · rw [FUNCT_6.th59 (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF),
          (WAYBEL_5.doubleIndexed_dom hF).2, hfspec.2.1]
    · intro j hj
      have hjJ : j ∈ J := by
        rwa [FUNCT_6.th59 (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF),
             (WAYBEL_5.doubleIndexed_dom hF).2] at hj
      rw [WAYBEL_5.doms_apply_dom (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF)
            ((WAYBEL_5.doubleIndexed_dom hF).2 ▸ hjJ),
          FUNCT_2.functionOf_dom_eq (WAYBEL_5.th6 hF hjJ) hD,
          hfspec.2.2 j hjJ, dite_eq_left hjJ]
      exact (Classical.choose_spec (hmiss j hjJ)).1
  have hgfJ : FUNCT_1.apply g f ∈ J := by
    have := WAYBEL_5.lm6 hD hFrF_di hgf hgdom hfdom
    rwa [FUNCOP_1.th7 hfdom] at this
  have hmem := (WAYBEL_5.lm5 hFrF_di hgf hgdom hfdom).2
  rw [(WAYBEL_5.lm5 hF hfspec.1 hfdom hgfJ).1, hfspec.2.2 _ hgfJ, dite_eq_left hgfJ] at hmem
  exact (Classical.choose_spec (hmiss _ hgfJ)).2 hmem

/-- YELLOW_7:48: dual characterization of complete distributivity. -/
theorem th48 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : isPoset L) (hc : isCompletePoset L) :
    WAYBEL_5.isCompletelyDistributive L ↔
      ∀ J K F, J ≠ (∅ : TarskiSet.{u}) →
        WAYBEL_5.isDoubleIndexedSet J L.carrier K F →
        (∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u})) →
        sup (RELAT_1.rng (WAYBEL_5.Infs F L)) L =
          inf (RELAT_1.rng (WAYBEL_5.Sups (FUNCT_6.Frege F) L)) L := by
  have hLne' : L.carrier ≠ (∅ : TarskiSet.{u}) := hLne
  have mkFrDI : ∀ J K F, WAYBEL_5.isDoubleIndexedSet J L.carrier K F →
      WAYBEL_5.isDoubleIndexedSet (RELAT_1.dom (FUNCT_6.Frege F)) L.carrier
        (FUNCOP_1.mapsTo (RELAT_1.dom (FUNCT_6.Frege F)) J) (FUNCT_6.Frege F) := by
    intro J K F hF
    refine ⟨⟨FUNCT_6.Frege_isFunction F, rfl⟩, fun f hf => ?_⟩
    rw [FUNCOP_1.th7 hf, FUNCOP_1.th7 hf]
    exact WAYBEL_5.th10 hF (WAYBEL_5.frege_dom_isFunction (WAYBEL_5.doubleIndexed_dom hF).1 hf) hf
  have mkFrNe : ∀ J K F, J ≠ (∅ : TarskiSet.{u}) →
      WAYBEL_5.isDoubleIndexedSet J L.carrier K F →
      (∀ j, j ∈ J → FUNCT_1.apply K j ≠ (∅ : TarskiSet.{u})) →
      RELAT_1.dom (FUNCT_6.Frege F) ≠ (∅ : TarskiSet.{u}) := by
    intro J K F _ hF hKne he
    let f0 := Classical.choose (FUNCT_1.sch_Lambda J (fun j =>
      open Classical in if hj : j ∈ J then Classical.choose (XBOOLE_0.th7 (hKne j hj)) else (∅ : TarskiSet.{u})))
    have hf0 := Classical.choose_spec (FUNCT_1.sch_Lambda J (fun j =>
      open Classical in if hj : j ∈ J then Classical.choose (XBOOLE_0.th7 (hKne j hj)) else (∅ : TarskiSet.{u})))
    have hf0dom : f0 ∈ RELAT_1.dom (FUNCT_6.Frege F) := by
      rw [(FUNCT_6.def7 F).1]
      apply (CARD_3.def5 (FUNCT_6.doms_isFunction F) f0).mpr
      refine ⟨f0, hf0.1, rfl, ?_, ?_⟩
      · rw [FUNCT_6.th59 (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF),
            (WAYBEL_5.doubleIndexed_dom hF).2, hf0.2.1]
      · intro j hj
        have hjJ : j ∈ J := by
          rwa [FUNCT_6.th59 (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF),
               (WAYBEL_5.doubleIndexed_dom hF).2] at hj
        rw [WAYBEL_5.doms_apply_dom (WAYBEL_5.doubleIndexed_dom hF).1 (WAYBEL_5.doubleIndexed_fy hF)
              ((WAYBEL_5.doubleIndexed_dom hF).2 ▸ hjJ),
            FUNCT_2.functionOf_dom_eq (WAYBEL_5.th6 hF hjJ) hLne',
            hf0.2.2 j hjJ, dite_eq_left hjJ]
        exact Classical.choose_spec (XBOOLE_0.th7 (hKne j hjJ))
    exact not_mem_empty f0 (he ▸ hf0dom)
  constructor
  · intro hcd J K F hJ hF hKne
    have hle := th47 hLne hP hc hF
    have hFrDI := mkFrDI J K F hF
    have hFrNe := mkFrNe J K F hJ hF hKne
    have hcdFr := hcd.2 _ _ (FUNCT_6.Frege F) hFrNe hFrDI (fun f hf => by rw [FUNCOP_1.th7 hf]; exact hJ)
    have hge : le L (inf (RELAT_1.rng (WAYBEL_5.Sups (FUNCT_6.Frege F) L)) L)
        (sup (RELAT_1.rng (WAYBEL_5.Infs F L)) L) := by
      rw [hcdFr]
      have hex1 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (WAYBEL_5.Infs (FUNCT_6.Frege (FUNCT_6.Frege F)) L))).1
      have hex2 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (WAYBEL_5.Infs F L))).1
      apply (YELLOW_0.def9 hex1).2.2.1 _ (YELLOW_0.def9 hex2).1
      intro a haL haR
      obtain ⟨g, hgdom, rfl⟩ := WAYBEL_5.th13.2.mp haR
      obtain ⟨j, hjJ, hsub⟩ := frege_frege_sub hLne' hF hgdom
      have h1 : le L (inf (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_6.Frege F)) g)) L)
          (inf (RELAT_1.rng (FUNCT_1.apply F j)) L) :=
        YELLOW_0.th35 hsub (YELLOW_0.th17 hc hP.2.2 _).2 (YELLOW_0.th17 hc hP.2.2 _).2
      have h2 : le L (inf (RELAT_1.rng (FUNCT_1.apply F j)) L)
          (sup (RELAT_1.rng (WAYBEL_5.Infs F L)) L) :=
        (YELLOW_0.def9 hex2).2.1 _ (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1
          (WAYBEL_5.th13.2.mpr ⟨j, (WAYBEL_5.doubleIndexed_dom hF).2 ▸ hjJ, rfl⟩)
      exact hP.2.1 _ _ _ haL (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1 (YELLOW_0.def9 hex2).1 h1 h2
    exact hP.2.2 _ _ (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1 hle hge
  · intro hdual
    refine ⟨hc, fun J K F hJ hF hKne => ?_⟩
    have hge := WAYBEL_5.th16 hLne hc hP hF
    have hFrDI := mkFrDI J K F hF
    have hFrNe := mkFrNe J K F hJ hF hKne
    have hdualFr := hdual _ _ (FUNCT_6.Frege F) hFrNe hFrDI (fun f hf => by rw [FUNCOP_1.th7 hf]; exact hJ)
    have hle : le L (inf (RELAT_1.rng (WAYBEL_5.Sups F L)) L)
        (sup (RELAT_1.rng (WAYBEL_5.Infs (FUNCT_6.Frege F) L)) L) := by
      rw [hdualFr]
      have hex1 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (WAYBEL_5.Sups F L))).2
      have hex2 := (YELLOW_0.th17 hc hP.2.2 (RELAT_1.rng (WAYBEL_5.Sups (FUNCT_6.Frege (FUNCT_6.Frege F)) L))).2
      apply (YELLOW_0.def10 hex2).2.2.1 _ (YELLOW_0.def10 hex1).1
      intro a haL haR
      obtain ⟨g, hgdom, rfl⟩ := WAYBEL_5.th13.1.mp haR
      obtain ⟨j, hjJ, hsub⟩ := frege_frege_sub hLne' hF hgdom
      have h1 : le L (inf (RELAT_1.rng (WAYBEL_5.Sups F L)) L)
          (sup (RELAT_1.rng (FUNCT_1.apply F j)) L) :=
        (YELLOW_0.def10 hex1).2.1 _ (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
          (WAYBEL_5.th13.1.mpr ⟨j, (WAYBEL_5.doubleIndexed_dom hF).2 ▸ hjJ, rfl⟩)
      have h2 : le L (sup (RELAT_1.rng (FUNCT_1.apply F j)) L)
          (sup (RELAT_1.rng (FUNCT_1.apply (FUNCT_6.Frege (FUNCT_6.Frege F)) g)) L) :=
        YELLOW_0.th34 hsub (YELLOW_0.th17 hc hP.2.2 _).1 (YELLOW_0.th17 hc hP.2.2 _).1
      exact hP.2.1 _ _ _ (YELLOW_0.def10 hex1).1 (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1 haL h1 h2
    exact hP.2.2 _ _ (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 _).2).1
      (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1 hle hge

/-- YELLOW_7:49: sup (rng F) L = inf (rng F) (L opp) ∧ inf (rng F) L = sup (rng F) (L opp). -/
theorem th49 {L : RelStr.{u}} (ha : isAntisymmetric L) (hc : isCompletePoset L) (F : TarskiSet.{u}) :
    sup (RELAT_1.rng F) L = inf (RELAT_1.rng F) (opp L) ∧
      inf (RELAT_1.rng F) L = sup (RELAT_1.rng F) (opp L) :=
  ⟨th12 (Or.inl (YELLOW_0.th17 hc ha (RELAT_1.rng F)).1),
   th13 (Or.inl (YELLOW_0.th17 hc ha (RELAT_1.rng F)).2)⟩

/-- YELLOW_7:50: Sups F L = Infs F (L opp) ∧ Infs F L = Sups F (L opp). -/
theorem th50 {L : RelStr.{u}} (ha : isAntisymmetric L) (hc : isCompletePoset L) (F : TarskiSet.{u}) :
    WAYBEL_5.Sups F L = WAYBEL_5.Infs F (opp L) ∧ WAYBEL_5.Infs F L = WAYBEL_5.Sups F (opp L) := by
  constructor
  · have h1 := WAYBEL_5.compWise_spec F (fun X => sup (RELAT_1.rng X) L)
    have h2 := WAYBEL_5.compWise_spec F (fun X => inf (RELAT_1.rng X) (opp L))
    apply FUNCT_1.th2 h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
    intro x hx
    have hxF : x ∈ RELAT_1.dom F := h1.2.1 ▸ hx
    rw [h1.2.2 x hxF, h2.2.2 x hxF]
    exact (th49 ha hc (FUNCT_1.apply F x)).1
  · have h1 := WAYBEL_5.compWise_spec F (fun X => inf (RELAT_1.rng X) L)
    have h2 := WAYBEL_5.compWise_spec F (fun X => sup (RELAT_1.rng X) (opp L))
    apply FUNCT_1.th2 h1.1 h2.1 (h1.2.1.trans h2.2.1.symm)
    intro x hx
    have hxF : x ∈ RELAT_1.dom F := h1.2.1 ▸ hx
    rw [h1.2.2 x hxF, h2.2.2 x hxF]
    exact (th49 ha hc (FUNCT_1.apply F x)).2

/-- YELLOW_7:51: L is completely-distributive ↔ L opp is completely-distributive. -/
theorem th51 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted) (hP : isPoset L) :
    WAYBEL_5.isCompletelyDistributive L ↔ WAYBEL_5.isCompletelyDistributive (opp L) := by
  have aux : ∀ M : RelStr.{u}, ¬ STRUCT_0.isEmpty M.toOneSorted → isPoset M →
      WAYBEL_5.isCompletelyDistributive M → WAYBEL_5.isCompletelyDistributive (opp M) := by
    intro M hMne hMP hcd
    have hcM := hcd.1
    have hcOpp := (th17 hMne).mp hcM
    refine ⟨hcOpp, fun J K F hJ hF hKne => ?_⟩
    have hF' : WAYBEL_5.isDoubleIndexedSet J M.carrier K F := hF
    have hdual := (th48 hMne hMP hcM).mp hcd J K F hJ hF' hKne
    rw [← (th50 hMP.2.2 hcM F).2, ← (th50 hMP.2.2 hcM (FUNCT_6.Frege F)).1,
        ← (th49 hMP.2.2 hcM (WAYBEL_5.Infs F M)).1,
        ← (th49 hMP.2.2 hcM (WAYBEL_5.Sups (FUNCT_6.Frege F) M)).2]
    exact hdual
  exact ⟨aux L hLne hP, fun h => opp_opp L ▸ aux (opp L) hLne (LATTICE3.dualRelStr_isPoset hP) h⟩

end YELLOW_7
