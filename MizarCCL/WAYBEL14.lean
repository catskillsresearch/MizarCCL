module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_2
public import MizarCCL.CARD_3
public import MizarCCL.SETFAM_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.PRE_TOPC
public import MizarCCL.TOPS_1
public import MizarCCL.TOPS_2
public import MizarCCL.BORSUK_1
public import MizarCCL.CANTOR_1
public import MizarCCL.COMPTS_1
public import MizarCCL.YELLOW_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_4
public import MizarCCL.YELLOW_6
public import MizarCCL.YELLOW_7
public import MizarCCL.YELLOW_8
public import MizarCCL.WAYBEL_0
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_5
public import MizarCCL.WAYBEL_6
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL11
public import MizarCCL.WAYBEL12

/-!
# WAYBEL14: The Scott Topology, Part II

Standalone Lean 4 translation of Mizar MML article `WAYBEL14`
(Czesław Byliński and Piotr Rudnicki, 1997).

Covers irredundant finite subcovers (`th1`), order-theoretic preliminaries on
principal ideals/filters, way-below/way-above, co-prime elements, meets/joins in
`InclPoset (the topology of T)`, compactness of `uparrow x` in upper-open
TopLattices (`th22`), joint Scott-continuity of `sup_op L` (`Def1`, `th27`–`th32`),
the seven-way characterization of continuous lattices via Scott topology
(Theorem II-1.14, `th33`–`th41`), and the characterization of algebraic lattices
(Corollary II-1.15, `th42`–`th45`).
-/

@[expose] public section

namespace WAYBEL14

open TarskiSet

local notation:50 x:51 " ≤[" L "] " y:51 => ORDERS_2.le L x y
local notation:50 x:51 " ≪[" L "] " y:51 => WAYBEL_3.isWayBelow L x y

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_bool_iff {X S : TarskiSet.{u}} :
    S ∈ ZFMISC_1.bool X ↔ S ⊆ X :=
  ZFMISC_1.def1 X S

private theorem mem_union_iff {A x : TarskiSet.{u}} :
    x ∈ TARSKI.union A ↔ ∃ Y, x ∈ Y ∧ Y ∈ A :=
  TARSKI.def4 A x

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality (fun x => ⟨h1 x, h2 x⟩)

private theorem downarrowPt_sub (R : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) :
    WAYBEL_0.downarrowPt R x ⊆ R.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

private theorem uparrowPt_sub (R : ORDERS_2.RelStr.{u}) (x : TarskiSet.{u}) :
    WAYBEL_0.uparrowPt R x ⊆ R.carrier :=
  fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1

private theorem compl_compl {X A : TarskiSet.{u}} (hA : A ⊆ X) : X \ (X \ A) = A :=
  subset_antisymm
    (fun z hz => by
      rcases (XBOOLE_0.def5 _ _ _).mp hz with ⟨hzX, hzn⟩
      exact Classical.byContradiction fun hza => hzn ((XBOOLE_0.def5 _ _ _).mpr ⟨hzX, hza⟩))
    (fun z hz => (XBOOLE_0.def5 _ _ _).mpr ⟨hA z hz, fun h => ((XBOOLE_0.def5 _ _ _).mp h).2 hz⟩)

private theorem topology_complete_LATTICE {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    (YELLOW_1.InclPoset T.topology).carrier ≠ (∅ : TarskiSet.{u}) ∧
    WAYBEL_0.isLATTICE (YELLOW_1.InclPoset T.topology) ∧
      LATTICE3.isCompletePoset (YELLOW_1.InclPoset T.topology) := by
  let L := YELLOW_1.InclPoset T.topology
  have hP : ORDERS_2.isPoset L := YELLOW_1.InclPoset_poset T.topology
  have hneCar : L.carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty T.carrier (h0 ▸ hT.1)
  have hne : ¬ STRUCT_0.isEmpty L.toOneSorted := by
    intro he; unfold STRUCT_0.isEmpty at he; exact hneCar he
  have hComp : LATTICE3.isCompletePoset L := by
    refine YELLOW_0.th53 fun X hX => ?_
    have hXsub : X ⊆ ZFMISC_1.bool T.carrier := fun U hU => T.topology_family U (hX U hU)
    have hUopen : TARSKI.union X ∈ T.topology := hT.2.1 X hXsub hX
    refine (YELLOW_0.th15 hP.2.2 X).mpr ⟨TARSKI.union X, hUopen, ?_, ?_⟩
    · intro U hUL hUX
      exact YELLOW_1.InclPoset_le.mpr ⟨hUL, hUopen, fun x hx => (TARSKI.def4 X x).mpr ⟨U, hx, hUX⟩⟩
    · intro B hBL hB
      refine YELLOW_1.InclPoset_le.mpr ⟨hUopen, hBL, fun x hx => ?_⟩
      obtain ⟨U, hxU, hUX⟩ := (TARSKI.def4 X x).mp hx
      exact (YELLOW_1.InclPoset_le.mp (hB U (hX U hUX) hUX)).2.2 x hxU
  have hSup : LATTICE3.withSuprema L :=
    (YELLOW_0.th20 hne hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hComp hP.2.2 (TARSKI.upair a b)).1
  have hInf : LATTICE3.withInfima L :=
    (YELLOW_0.th21 hne hP.2.2).mpr fun a b _ _ => (YELLOW_0.th17 hComp hP.2.2 (TARSKI.upair a b)).2
  exact ⟨hneCar, ⟨hInf, hSup, hP⟩, hComp⟩

private theorem incl_le_iff {X x y : TarskiSet.{u}}
    (hx : x ∈ (YELLOW_1.InclPoset X).carrier) (hy : y ∈ (YELLOW_1.InclPoset X).carrier) :
    x ≤[YELLOW_1.InclPoset X] y ↔ x ⊆ y :=
  ⟨fun h => (YELLOW_1.InclPoset_le.mp h).2.2, fun h => YELLOW_1.InclPoset_le.mpr ⟨hx, hy, h⟩⟩

private theorem complete_isUpComplete {L : ORDERS_2.RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) :
    WAYBEL_0.isUpComplete L :=
  fun D _ _ _ => (YELLOW_0.th15 ha D).mp (YELLOW_0.th17 hc ha D).1

private theorem mem_invimage_iff {f V x : TarskiSet.{u}}
    (hfl : FUNCT_1.isFunctionLike f) :
    x ∈ RELAT_1.invimage f V ↔ x ∈ RELAT_1.dom f ∧ FUNCT_1.apply f x ∈ V := by
  constructor
  · intro hx
    obtain ⟨y, hxy, hyV⟩ := (RELAT_1.def14 f V x).mp hx
    have hdom : x ∈ RELAT_1.dom f := (RELAT_1.dom_iff f x).mpr ⟨y, hxy⟩
    have happ : FUNCT_1.apply f x = y := hfl x _ y ((FUNCT_1.def2 (f := f) (x := x)).1 hdom) hxy
    exact ⟨hdom, happ ▸ hyV⟩
  · rintro ⟨hdom, happ⟩
    exact (RELAT_1.def14 f V x).mpr ⟨FUNCT_1.apply f x, (FUNCT_1.def2 (f := f) (x := x)).1 hdom, happ⟩

private theorem dom_of_isFunctionOf {f X Y : TarskiSet.{u}} (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hfn : FUNCT_2.isFunctionOf f X Y) : RELAT_1.dom f = X :=
  hfn.2.1 hYne

private theorem waybelow_isDirected {L : ORDERS_2.RelStr.{u}} (hLat : WAYBEL_0.isLATTICE L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isDirected L (WAYBEL_3.waybelow L x) := by
  have hP := hLat.2.2
  intro a b ha hb haW hbW
  have hj := LATTICE3.posetJoin_spec hLat.2.1 ha hb
  have h3 := WAYBEL_3.th3 hP (Or.inl hLat.2.1) ha hb hx ((WAYBEL_3.th7 ha).mp haW) ((WAYBEL_3.th7 hb).mp hbW)
  have hsupEq : YELLOW_0.sup (TARSKI.upair a b) L = LATTICE3.posetJoin L a b :=
    ((YELLOW_0.th30 hP.2.2 hj.1 (TARSKI.upair a b)).mpr
      ⟨fun c _ hc => ((TARSKI.def2 a b c).mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
       fun d hd hdu => hj.2.2.2 d hd (hdu a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
         (hdu b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)))⟩).1.symm
  exact ⟨LATTICE3.posetJoin L a b, hj.1, (WAYBEL_3.th7 hj.1).mpr (hsupEq ▸ h3.2), hj.2.1, hj.2.2.1⟩

private theorem sup_top_eq_union {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    (hTne : T.carrier ≠ (∅ : TarskiSet.{u})) {A : TarskiSet.{u}}
    (hA : A ⊆ (YELLOW_1.InclPoset T.topology).carrier) :
    YELLOW_0.sup A (YELLOW_1.InclPoset T.topology) = TARSKI.union A :=
  YELLOW_1.th22 hT (by intro he; unfold STRUCT_0.isEmpty at he; exact hTne he) hA

private theorem bottom_waybelow {L : ORDERS_2.RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} (_hx : x ∈ L.carrier) :
    YELLOW_0.Bottom L ≪[L] x := by
  intro D hDsub hDne _ _
  obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
  exact ⟨d, hDsub d hdD, hdD, YELLOW_0.th44 hlb ha (hDsub d hdD)⟩


/-! ## Section 1: Preliminaries (Th1–Th22) -/

private theorem finite_has_minimal {F : TarskiSet.{u}} (hF : FINSET_1.isFinite F) :
    ∀ Q : TarskiSet.{u} → Prop, (∃ B, B ⊆ F ∧ Q B) →
      ∃ G, G ⊆ F ∧ Q G ∧ ∀ H, H ⊆ G → Q H → H = G := by
  refine FINSET_1.sch_Finite (fun A => ∀ Q : TarskiSet.{u} → Prop, (∃ B, B ⊆ A ∧ Q B) →
    ∃ G, G ⊆ A ∧ Q G ∧ ∀ H, H ⊆ G → Q H → H = G) hF ?_ ?_
  · intro Q ⟨B, hBe, hQB⟩
    have hB0 : B = ∅ := subset_antisymm hBe (fun _ h => absurd h (not_mem_empty _))
    rw [hB0] at hQB
    exact ⟨∅, fun _ h => h, hQB, fun H hH _ => subset_antisymm hH (fun _ h => absurd h (not_mem_empty _))⟩
  · intro x A _ _ ih Q ⟨B, hBAx, hQB⟩
    by_cases hInA : ∃ C, C ⊆ A ∧ Q C
    · obtain ⟨G, hGA, hQG, hGmin⟩ := ih Q hInA
      exact ⟨G, fun z hz => (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hGA z hz)), hQG, hGmin⟩
    · -- Every C ⊆ A ∪ {x} with Q C must contain x
      let B0 := B \ TARSKI.singleton x
      have hB0A : B0 ⊆ A := fun z hz => by
        rcases (XBOOLE_0.def5 _ _ _).mp hz with ⟨hzB, hznx⟩
        rcases (XBOOLE_0.def3 _ _ _).mp (hBAx z hzB) with h1 | h2
        · exact h1
        · exact absurd h2 hznx
      have hxB : x ∈ B := Classical.byContradiction fun hnxB =>
        hInA ⟨B, fun z hz => by
          rcases (XBOOLE_0.def3 _ _ _).mp (hBAx z hz) with h1 | h2
          · exact h1
          · exact absurd ((TARSKI.def1 x z).mp h2 ▸ hz) hnxB, hQB⟩
      have hBeq : B0 ∪ TARSKI.singleton x = B := subset_antisymm
        (fun z hz => by
          rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
          · exact ((XBOOLE_0.def5 _ _ _).mp h1).1
          · rw [(TARSKI.def1 x z).mp h2]; exact hxB)
        (fun z hz => by
          by_cases hzx : z = x
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x z).mpr hzx))
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr
              ⟨hz, fun hs => hzx ((TARSKI.def1 x z).mp hs)⟩)))
      obtain ⟨G0, hG0A, hQG0x, hG0min⟩ := ih (fun C => Q (C ∪ TARSKI.singleton x)) ⟨B0, hB0A, hBeq.symm ▸ hQB⟩
      refine ⟨G0 ∪ TARSKI.singleton x, fun z hz => by
        rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hG0A z h1))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr h2), hQG0x, fun H hHG hQH => ?_⟩
      have hxH : x ∈ H := Classical.byContradiction fun hnxH =>
        hInA ⟨H, fun z hz => by
          rcases (XBOOLE_0.def3 _ _ _).mp (hHG z hz) with h1 | h2
          · exact hG0A z h1
          · exact absurd ((TARSKI.def1 x z).mp h2 ▸ hz) hnxH, hQH⟩
      let H0 := H \ TARSKI.singleton x
      have hH0G0 : H0 ⊆ G0 := fun z hz => by
        rcases (XBOOLE_0.def5 _ _ _).mp hz with ⟨hzH, hznx⟩
        rcases (XBOOLE_0.def3 _ _ _).mp (hHG z hzH) with h1 | h2
        · exact h1
        · exact absurd h2 hznx
      have hHeq : H0 ∪ TARSKI.singleton x = H := subset_antisymm
        (fun z hz => by
          rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
          · exact ((XBOOLE_0.def5 _ _ _).mp h1).1
          · rw [(TARSKI.def1 x z).mp h2]; exact hxH)
        (fun z hz => by
          by_cases hzx : z = x
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 x z).mpr hzx))
          · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr
              ⟨hz, fun hs => hzx ((TARSKI.def1 x z).mp hs)⟩)))
      have hH0eq : H0 = G0 := hG0min H0 hH0G0 (hHeq.symm ▸ hQH)
      rw [← hHeq, hH0eq]

/-- Mizar `WAYBEL14:1`: Every finite subset-family has an irredundant subfamily with the same union. -/
theorem th1 {X F : TarskiSet.{u}} (_hF : F ⊆ ZFMISC_1.bool X) (hFfin : FINSET_1.isFinite F) :
    ∃ G, G ⊆ F ∧ FINSET_1.isFinite G ∧ TARSKI.union G = TARSKI.union F ∧
      ∀ g, g ∈ G → ¬ g ⊆ TARSKI.union (G \ TARSKI.singleton g) := by
  obtain ⟨G, hGF, hUG, hGmin⟩ := finite_has_minimal hFfin
    (fun H => TARSKI.union H = TARSKI.union F) ⟨F, fun _ h => h, rfl⟩
  refine ⟨G, hGF, FINSET_1.subset_isFinite hGF hFfin, hUG, fun g hgG hgsub => ?_⟩
  let H := G \ TARSKI.singleton g
  have hHG : H ⊆ G := fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1
  have hUH : TARSKI.union H = TARSKI.union F := by
    rw [← hUG]
    apply subset_antisymm
    · intro z hz
      rcases mem_union_iff.mp hz with ⟨Y, hzY, hYH⟩
      exact mem_union_iff.mpr ⟨Y, hzY, hHG Y hYH⟩
    · intro z hz
      rcases mem_union_iff.mp hz with ⟨Y, hzY, hYG⟩
      by_cases hYg : Y = g
      · rw [hYg] at hzY; exact hgsub z hzY
      · exact mem_union_iff.mpr ⟨Y, hzY, (XBOOLE_0.def5 _ _ _).mpr
          ⟨hYG, fun hs => hYg ((TARSKI.def1 g Y).mp hs)⟩⟩
  have hHeq : H = G := hGmin H hHG hUH
  have hgH : g ∈ H := hHeq.symm ▸ hgG
  exact ((XBOOLE_0.def5 _ _ _).mp hgH).2 ((TARSKI.def1 g g).mpr rfl)

/-- Mizar `WAYBEL14:2`: For a subset X of S, S.carrier \ X = S.carrier ↔ X = ∅. -/
theorem th2 {S : STRUCT_0.OneSorted.{u}} {X : TarskiSet.{u}} (hX : X ⊆ S.carrier) :
    S.carrier \ X = S.carrier ↔ X = (∅ : TarskiSet.{u}) := by
  constructor
  · intro h
    apply subset_antisymm
    · intro x hx
      have hxS : x ∈ S.carrier := hX x hx
      rw [← h] at hxS
      exact absurd hx ((XBOOLE_0.def5 _ _ _).mp hxS).2
    · intro _ h0; exact absurd h0 (not_mem_empty _)
  · intro h; rw [h]
    apply subset_antisymm
    · intro _ hx; exact ((XBOOLE_0.def5 _ _ _).mp hx).1
    · intro _ hx; exact (XBOOLE_0.def5 _ _ _).mpr ⟨hx, not_mem_empty _⟩

/-- Mizar `WAYBEL14:3`: downarrow (x "/\" y) = downarrow x ∩ downarrow y. -/
theorem th3 {R : ORDERS_2.RelStr.{u}} (_ha : ORDERS_2.isAntisymmetric R)
    (hinf : LATTICE3.withInfima R) (ht : ORDERS_2.isTransitive R)
    {x y : TarskiSet.{u}} (hx : x ∈ R.carrier) (hy : y ∈ R.carrier) :
    WAYBEL_0.downarrowPt R (LATTICE3.posetMeet R x y) =
      WAYBEL_0.downarrowPt R x ∩ WAYBEL_0.downarrowPt R y := by
  have hm := LATTICE3.posetMeet_spec hinf hx hy
  apply subset_antisymm
  · intro z hz
    have hzR : z ∈ R.carrier := downarrowPt_sub R _ z hz
    have hzm : z ≤[R] LATTICE3.posetMeet R x y := (WAYBEL_0.th17 hm.1 hzR).mp hz
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨(WAYBEL_0.th17 hx hzR).mpr (ht z _ x hzR hm.1 hx hzm hm.2.1),
       (WAYBEL_0.th17 hy hzR).mpr (ht z _ y hzR hm.1 hy hzm hm.2.2.1)⟩
  · intro z hz
    rcases (XBOOLE_0.def4 _ _ _).mp hz with ⟨hzx, hzy⟩
    have hzR : z ∈ R.carrier := downarrowPt_sub R x z hzx
    exact (WAYBEL_0.th17 hm.1 hzR).mpr
      (hm.2.2.2 z hzR ((WAYBEL_0.th17 hx hzR).mp hzx) ((WAYBEL_0.th17 hy hzR).mp hzy))

/-- Mizar `WAYBEL14:4`: uparrow (x "\/" y) = uparrow x ∩ uparrow y. -/
theorem th4 {R : ORDERS_2.RelStr.{u}} (_ha : ORDERS_2.isAntisymmetric R)
    (hsup : LATTICE3.withSuprema R) (ht : ORDERS_2.isTransitive R)
    {x y : TarskiSet.{u}} (hx : x ∈ R.carrier) (hy : y ∈ R.carrier) :
    WAYBEL_0.uparrowPt R (LATTICE3.posetJoin R x y) =
      WAYBEL_0.uparrowPt R x ∩ WAYBEL_0.uparrowPt R y := by
  have hj := LATTICE3.posetJoin_spec hsup hx hy
  apply subset_antisymm
  · intro z hz
    have hzR : z ∈ R.carrier := uparrowPt_sub R _ z hz
    have hmz : LATTICE3.posetJoin R x y ≤[R] z := (WAYBEL_0.th18 hj.1 hzR).mp hz
    exact (XBOOLE_0.def4 _ _ _).mpr
      ⟨(WAYBEL_0.th18 hx hzR).mpr (ht x _ z hx hj.1 hzR hj.2.1 hmz),
       (WAYBEL_0.th18 hy hzR).mpr (ht y _ z hy hj.1 hzR hj.2.2.1 hmz)⟩
  · intro z hz
    rcases (XBOOLE_0.def4 _ _ _).mp hz with ⟨hzx, hzy⟩
    have hzR : z ∈ R.carrier := uparrowPt_sub R x z hzx
    exact (WAYBEL_0.th18 hj.1 hzR).mpr
      (hj.2.2.2 z hzR ((WAYBEL_0.th18 hx hzR).mp hzx) ((WAYBEL_0.th18 hy hzR).mp hzy))

/-- Mizar `WAYBEL14:5`: In a complete antisymmetric RelStr, a lower set containing its sup equals downarrow (sup X). -/
theorem th5 {L : ORDERS_2.RelStr.{u}} (hc : LATTICE3.isCompletePoset L)
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hXsub : X ⊆ L.carrier) (hXlow : WAYBEL_0.isLower L X)
    (hsupIn : YELLOW_0.sup X L ∈ X) :
    X = WAYBEL_0.downarrowPt L (YELLOW_0.sup X L) := by
  have hS := YELLOW_0.def9 (YELLOW_0.th17 hc ha X).1
  apply subset_antisymm
  · intro x hx
    exact (WAYBEL_0.th17 hS.1 (hXsub x hx)).mpr (hS.2.1 x (hXsub x hx) hx)
  · intro x hx
    have hxL : x ∈ L.carrier := downarrowPt_sub L _ x hx
    exact hXlow (YELLOW_0.sup X L) x hS.1 hxL hsupIn ((WAYBEL_0.th17 hS.1 hxL).mp hx)

/-- Mizar `WAYBEL14:6`: Dual of `th5` for upper sets containing their inf. -/
theorem th6 {L : ORDERS_2.RelStr.{u}} (hc : LATTICE3.isCompletePoset L)
    (ha : ORDERS_2.isAntisymmetric L) {X : TarskiSet.{u}}
    (hXsub : X ⊆ L.carrier) (hXup : WAYBEL_0.isUpper L X)
    (hinfIn : YELLOW_0.inf X L ∈ X) :
    X = WAYBEL_0.uparrowPt L (YELLOW_0.inf X L) := by
  have hI := YELLOW_0.def10 (YELLOW_0.th17 hc ha X).2
  apply subset_antisymm
  · intro x hx
    exact (WAYBEL_0.th18 hI.1 (hXsub x hx)).mpr (hI.2.1 x (hXsub x hx) hx)
  · intro x hx
    have hxL : x ∈ L.carrier := uparrowPt_sub L _ x hx
    exact hXup (YELLOW_0.inf X L) x hI.1 hxL hinfIn ((WAYBEL_0.th18 hI.1 hxL).mp hx)

/-- Mizar `WAYBEL14:7`: x ≪ y ↔ uparrow y ⊆ wayabove x. -/
theorem th7 {R : ORDERS_2.RelStr.{u}} (hr : ORDERS_2.isReflexive R)
    (ht : ORDERS_2.isTransitive R) {x y : TarskiSet.{u}}
    (hx : x ∈ R.carrier) (hy : y ∈ R.carrier) :
    x ≪[R] y ↔ WAYBEL_0.uparrowPt R y ⊆ WAYBEL_3.wayabove R x := by
  constructor
  · intro hxy z hz
    have hzR : z ∈ R.carrier := uparrowPt_sub R y z hz
    have hyz : y ≤[R] z := (WAYBEL_0.th18 hy hzR).mp hz
    exact (WAYBEL_3.th8 hzR).mpr (WAYBEL_3.th2 ht hx hx hy hzR (hr x hx) hxy hyz)
  · intro hsub
    have hyup : y ∈ WAYBEL_0.uparrowPt R y := (WAYBEL_0.th18 hy hy).mpr (hr y hy)
    exact (WAYBEL_3.th8 hy).mp (hsub y hyup)

/-- Mizar `WAYBEL14:8`: x ≪ y ↔ downarrow x ⊆ waybelow y. -/
theorem th8 {R : ORDERS_2.RelStr.{u}} (hr : ORDERS_2.isReflexive R)
    (ht : ORDERS_2.isTransitive R) {x y : TarskiSet.{u}}
    (hx : x ∈ R.carrier) (hy : y ∈ R.carrier) :
    x ≪[R] y ↔ WAYBEL_0.downarrowPt R x ⊆ WAYBEL_3.waybelow R y := by
  constructor
  · intro hxy z hz
    have hzR : z ∈ R.carrier := downarrowPt_sub R x z hz
    have hzx : z ≤[R] x := (WAYBEL_0.th17 hx hzR).mp hz
    exact (WAYBEL_3.th7 hzR).mpr (WAYBEL_3.th2 ht hzR hx hy hy hzx hxy (hr y hy))
  · intro hsub
    have hxd : x ∈ WAYBEL_0.downarrowPt R x := (WAYBEL_0.th17 hx hx).mpr (hr x hx)
    exact (WAYBEL_3.th7 hx).mp (hsub x hxd)

/-- Mizar `WAYBEL14:9`: sup (waybelow x) ≤ x and x ≤ inf (wayabove x). -/
theorem th9 {R : ORDERS_2.RelStr.{u}} (hc : LATTICE3.isCompletePoset R)
    (hr : ORDERS_2.isReflexive R) (ha : ORDERS_2.isAntisymmetric R)
    {x : TarskiSet.{u}} (hx : x ∈ R.carrier) :
    YELLOW_0.sup (WAYBEL_3.waybelow R x) R ≤[R] x ∧
      x ≤[R] YELLOW_0.inf (WAYBEL_3.wayabove R x) R := by
  have hS := YELLOW_0.def9 (YELLOW_0.th17 hc ha (WAYBEL_3.waybelow R x)).1
  have hI := YELLOW_0.def10 (YELLOW_0.th17 hc ha (WAYBEL_3.wayabove R x)).2
  constructor
  · exact hS.2.2.1 x hx (fun y hy hyW => WAYBEL_3.th1 hr ha hx ((WAYBEL_3.th7 hy).mp hyW))
  · exact hI.2.2.1 x hx (fun y hy hyW => WAYBEL_3.th1 hr ha hy ((WAYBEL_3.th8 hy).mp hyW))

/-- Mizar `WAYBEL14:10`: uparrow (Bottom L) = L.carrier. -/
theorem th10 {L : ORDERS_2.RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) (_hLne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.uparrowPt L (YELLOW_0.Bottom L) = L.carrier := by
  have hbot : YELLOW_0.Bottom L ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1
  apply subset_antisymm (uparrowPt_sub L _)
  intro x hx
  exact (WAYBEL_0.th18 hbot hx).mpr (YELLOW_0.th44 hlb ha hx)

/-- Mizar `WAYBEL14:11`: downarrow (Top L) = L.carrier. -/
theorem th11 {L : ORDERS_2.RelStr.{u}} (hub : YELLOW_0.isUpperBounded L)
    (ha : ORDERS_2.isAntisymmetric L) (_hLne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.downarrowPt L (YELLOW_0.Top L) = L.carrier := by
  have htop : YELLOW_0.Top L ∈ L.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hub ha).1).1
  apply subset_antisymm (downarrowPt_sub L _)
  intro x hx
  exact (WAYBEL_0.th17 htop hx).mpr (YELLOW_0.th45 hub ha hx)

/-- Mizar `WAYBEL14:12`: subsetJoin (wayabove x) (wayabove y) ⊆ uparrow (x "\/" y). -/
theorem th12 {P : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset P) (hsup : LATTICE3.withSuprema P)
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
    YELLOW_4.subsetJoin P (WAYBEL_3.wayabove P x) (WAYBEL_3.wayabove P y) ⊆
      WAYBEL_0.uparrowPt P (LATTICE3.posetJoin P x y) := by
  have hj := LATTICE3.posetJoin_spec hsup hx hy
  intro z hz
  obtain ⟨a, b, ha, hb, haW, hbW, rfl⟩ :=
    (YELLOW_4.mem_subsetJoin_iff hsup).mp hz
  have hxa : x ≤[P] a := WAYBEL_3.th1 hP.1 hP.2.2 ha ((WAYBEL_3.th8 ha).mp haW)
  have hyb : y ≤[P] b := WAYBEL_3.th1 hP.1 hP.2.2 hb ((WAYBEL_3.th8 hb).mp hbW)
  have hjab := LATTICE3.posetJoin_spec hsup ha hb
  exact (WAYBEL_0.th18 hj.1 hjab.1).mpr
    (hj.2.2.2 _ hjab.1 (hP.2.1 x a _ hx ha hjab.1 hxa hjab.2.1)
      (hP.2.1 y b _ hy hb hjab.1 hyb hjab.2.2.1))

/-- Mizar `WAYBEL14:13`: subsetMeet (waybelow x) (waybelow y) ⊆ downarrow (x "/\" y). -/
theorem th13 {P : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset P) (hinf : LATTICE3.withInfima P)
    {x y : TarskiSet.{u}} (hx : x ∈ P.carrier) (hy : y ∈ P.carrier) :
    YELLOW_4.subsetMeet P (WAYBEL_3.waybelow P x) (WAYBEL_3.waybelow P y) ⊆
      WAYBEL_0.downarrowPt P (LATTICE3.posetMeet P x y) := by
  have hm := LATTICE3.posetMeet_spec hinf hx hy
  intro z hz
  obtain ⟨a, b, ha, hb, haW, hbW, rfl⟩ :=
    (YELLOW_4.mem_subsetMeet_iff hinf).mp hz
  have hax : a ≤[P] x := WAYBEL_3.th1 hP.1 hP.2.2 hx ((WAYBEL_3.th7 ha).mp haW)
  have hby : b ≤[P] y := WAYBEL_3.th1 hP.1 hP.2.2 hy ((WAYBEL_3.th7 hb).mp hbW)
  have hmab := LATTICE3.posetMeet_spec hinf ha hb
  exact (WAYBEL_0.th17 hm.1 hmab.1).mpr
    (hm.2.2.2 _ hmab.1 (hP.2.1 _ a x hmab.1 ha hx hmab.2.1 hax)
      (hP.2.1 _ b y hmab.1 hb hy hmab.2.2.1 hby))

/-- Mizar `WAYBEL14:14`: Co-primality characterization in a with_suprema Poset. -/
theorem th14 {R : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset R) (hsup : LATTICE3.withSuprema R)
    {l : TarskiSet.{u}} (_hl : l ∈ R.carrier) :
    WAYBEL_6.isCoPrime R l ↔
      ∀ x y, x ∈ R.carrier → y ∈ R.carrier → l ≤[R] LATTICE3.posetJoin R x y →
        l ≤[R] x ∨ l ≤[R] y := by
  have hP_opp : ORDERS_2.isPoset (YELLOW_7.opp R) :=
    ⟨fun a ha => YELLOW_7.th2.1.mp (hP.1 a ha),
     fun a b c ha hb hc hab hbc =>
       YELLOW_7.th2.1.mp (hP.2.1 c b a hc hb ha (YELLOW_7.th2.1.mpr hbc) (YELLOW_7.th2.1.mpr hab)),
     fun a b ha hb hab hba =>
       hP.2.2 a b ha hb (YELLOW_7.th2.1.mpr hba) (YELLOW_7.th2.1.mpr hab)⟩
  have hinf_opp : LATTICE3.withInfima (YELLOW_7.opp R) :=
    (YELLOW_7.reg_withSuprema_opp R).mp hsup
  unfold WAYBEL_6.isCoPrime WAYBEL_6.isPrime
  constructor
  · intro h x y hx hy hle
    have hmeet : LATTICE3.posetMeet (YELLOW_7.opp R) x y = LATTICE3.posetJoin R x y :=
      (YELLOW_7.th24 hP hsup hx hy).symm
    have hle' : LATTICE3.posetMeet (YELLOW_7.opp R) x y ≤[YELLOW_7.opp R] l := by
      rw [hmeet]; exact YELLOW_7.th2.1.mp hle
    rcases h x y hx hy hle' with h1 | h2
    · exact Or.inl (YELLOW_7.th2.1.mpr h1)
    · exact Or.inr (YELLOW_7.th2.1.mpr h2)
  · intro h x y hx hy hle
    have hmeet : LATTICE3.posetMeet (YELLOW_7.opp R) x y = LATTICE3.posetJoin R x y :=
      (YELLOW_7.th24 hP hsup hx hy).symm
    rw [hmeet] at hle
    rcases h x y hx hy (YELLOW_7.th2.1.mpr hle) with h1 | h2
    · exact Or.inl (YELLOW_7.th2.1.mp h1)
    · exact Or.inr (YELLOW_7.th2.1.mp h2)

/-- Mizar `WAYBEL14:15`: downarrow (inf V) = meet {downarrow u | u ∈ V}. -/
theorem th15 {P : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset P) (hc : LATTICE3.isCompletePoset P)
    {V : TarskiSet.{u}} (hVsub : V ⊆ P.carrier) (hVne : V ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.downarrowPt P (YELLOW_0.inf V P) =
      SETFAM_1.meet (AXIOMS.sep (ZFMISC_1.bool P.carrier)
        (fun D => ∃ u, u ∈ V ∧ D = WAYBEL_0.downarrowPt P u)) := by
  let F := AXIOMS.sep (ZFMISC_1.bool P.carrier) (fun D => ∃ u, u ∈ V ∧ D = WAYBEL_0.downarrowPt P u)
  obtain ⟨u0, hu0⟩ := XBOOLE_0.th7 hVne
  have hFne : F ≠ ∅ := fun h0 => not_mem_empty (WAYBEL_0.downarrowPt P u0)
    (h0 ▸ (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (downarrowPt_sub P u0), u0, hu0, rfl⟩)
  have hI := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 V).2
  apply subset_antisymm
  · intro x hx
    have hxP : x ∈ P.carrier := downarrowPt_sub P _ x hx
    have hxinf : x ≤[P] YELLOW_0.inf V P := (WAYBEL_0.th17 hI.1 hxP).mp hx
    refine (SETFAM_1.def1 hFne).mpr fun D hDF => ?_
    obtain ⟨u, huV, rfl⟩ := ((AXIOMS.sep_iff _ _ D).mp hDF).2
    exact (WAYBEL_0.th17 (hVsub u huV) hxP).mpr
      (hP.2.1 x _ u hxP hI.1 (hVsub u huV) hxinf (hI.2.1 u (hVsub u huV) huV))
  · intro x hx
    have hDu0 : WAYBEL_0.downarrowPt P u0 ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (downarrowPt_sub P u0), u0, hu0, rfl⟩
    have hxP : x ∈ P.carrier := downarrowPt_sub P u0 x ((SETFAM_1.def1 hFne).mp hx _ hDu0)
    refine (WAYBEL_0.th17 hI.1 hxP).mpr (hI.2.2.1 x hxP fun u huP huV => ?_)
    have hDu : WAYBEL_0.downarrowPt P u ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (downarrowPt_sub P u), u, huV, rfl⟩
    exact (WAYBEL_0.th17 huP hxP).mp ((SETFAM_1.def1 hFne).mp hx _ hDu)

/-- Mizar `WAYBEL14:16`: uparrow (sup V) = meet {uparrow u | u ∈ V}. -/
theorem th16 {P : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset P) (hc : LATTICE3.isCompletePoset P)
    {V : TarskiSet.{u}} (hVsub : V ⊆ P.carrier) (hVne : V ≠ (∅ : TarskiSet.{u})) :
    WAYBEL_0.uparrowPt P (YELLOW_0.sup V P) =
      SETFAM_1.meet (AXIOMS.sep (ZFMISC_1.bool P.carrier)
        (fun D => ∃ u, u ∈ V ∧ D = WAYBEL_0.uparrowPt P u)) := by
  let F := AXIOMS.sep (ZFMISC_1.bool P.carrier) (fun D => ∃ u, u ∈ V ∧ D = WAYBEL_0.uparrowPt P u)
  obtain ⟨u0, hu0⟩ := XBOOLE_0.th7 hVne
  have hFne : F ≠ ∅ := fun h0 => not_mem_empty (WAYBEL_0.uparrowPt P u0)
    (h0 ▸ (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (uparrowPt_sub P u0), u0, hu0, rfl⟩)
  have hS := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 V).1
  apply subset_antisymm
  · intro x hx
    have hxP : x ∈ P.carrier := uparrowPt_sub P _ x hx
    have hsupx : YELLOW_0.sup V P ≤[P] x := (WAYBEL_0.th18 hS.1 hxP).mp hx
    refine (SETFAM_1.def1 hFne).mpr fun D hDF => ?_
    obtain ⟨u, huV, rfl⟩ := ((AXIOMS.sep_iff _ _ D).mp hDF).2
    exact (WAYBEL_0.th18 (hVsub u huV) hxP).mpr
      (hP.2.1 u _ x (hVsub u huV) hS.1 hxP (hS.2.1 u (hVsub u huV) huV) hsupx)
  · intro x hx
    have hDu0 : WAYBEL_0.uparrowPt P u0 ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (uparrowPt_sub P u0), u0, hu0, rfl⟩
    have hxP : x ∈ P.carrier := uparrowPt_sub P u0 x ((SETFAM_1.def1 hFne).mp hx _ hDu0)
    refine (WAYBEL_0.th18 hS.1 hxP).mpr (hS.2.2.1 x hxP fun u huP huV => ?_)
    have hDu : WAYBEL_0.uparrowPt P u ∈ F :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (uparrowPt_sub P u), u, huV, rfl⟩
    exact (WAYBEL_0.th18 huP hxP).mp ((SETFAM_1.def1 hFne).mp hx _ hDu)

/-- Registration: In a sup-Semilattice, compactbelow x is directed. -/
theorem compactbelow_isDirected {L : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hsup : LATTICE3.withSuprema L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isDirected L (WAYBEL_8.compactbelow L x) := by
  intro a b ha hb haC hbC
  have ⟨hax, hac⟩ := (WAYBEL_8.th4 ha).mp haC
  have ⟨hbx, hbc⟩ := (WAYBEL_8.th4 hb).mp hbC
  have hj := LATTICE3.posetJoin_spec hsup ha hb
  refine ⟨LATTICE3.posetJoin L a b, hj.1, ?_, hj.2.1, hj.2.2.1⟩
  have hjoinComp : WAYBEL_3.isCompact L (LATTICE3.posetJoin L a b) := by
    have h3 := WAYBEL_3.th3 hP (Or.inl hsup) ha hb hj.1
      (WAYBEL_3.th2 hP.2.1 ha ha ha hj.1 (hP.1 a ha) hac hj.2.1)
      (WAYBEL_3.th2 hP.2.1 hb hb hb hj.1 (hP.1 b hb) hbc hj.2.2.1)
    have hsupEq : YELLOW_0.sup (TARSKI.upair a b) L = LATTICE3.posetJoin L a b :=
      ((YELLOW_0.th30 hP.2.2 hj.1 (TARSKI.upair a b)).mpr
        ⟨fun c _ hc => ((TARSKI.def2 a b c).mp hc).elim (· ▸ hj.2.1) (· ▸ hj.2.2.1),
         fun d hd hdu => hj.2.2.2 d hd (hdu a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl)))
           (hdu b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl)))⟩).1.symm
    exact hsupEq ▸ h3.2
  exact (WAYBEL_8.th4 hj.1).mpr ⟨hj.2.2.2 x hx hax hbx, hjoinComp⟩

/-- Mizar `WAYBEL14:18`: In InclPoset (T.topology), x "\/" y = x ∪ y and x "/\" y = x ∩ y. -/
theorem th18 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {x y : TarskiSet.{u}} (hx : x ∈ (YELLOW_1.InclPoset T.topology).carrier)
    (hy : y ∈ (YELLOW_1.InclPoset T.topology).carrier) :
    LATTICE3.posetJoin (YELLOW_1.InclPoset T.topology) x y = x ∪ y ∧
      LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology) x y = x ∩ y := by
  have hxTop : x ∈ T.topology := hx
  have hyTop : y ∈ T.topology := hy
  have hxSub : x ⊆ T.carrier := mem_bool_iff.mp (T.topology_family x hxTop)
  have hySub : y ⊆ T.carrier := mem_bool_iff.mp (T.topology_family y hyTop)
  have hunionTop : x ∪ y ∈ T.topology := by
    let F := TARSKI.upair x y
    have hFsub : F ⊆ T.topology := fun S hS => by
      rcases (TARSKI.def2 x y S).mp hS with rfl | rfl <;> assumption
    have hUF : TARSKI.union F = x ∪ y := subset_antisymm
      (fun z hz => by rcases mem_union_iff.mp hz with ⟨S, hzS, hSF⟩; rcases (TARSKI.def2 x y S).mp hSF with rfl | rfl; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hzS); exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hzS))
      (fun z hz => by rcases (XBOOLE_0.def3 _ _ _).mp hz with hzx | hzy; exact mem_union_iff.mpr ⟨x, hzx, (TARSKI.def2 x y x).mpr (Or.inl rfl)⟩; exact mem_union_iff.mpr ⟨y, hzy, (TARSKI.def2 x y y).mpr (Or.inr rfl)⟩)
    rw [← hUF]; exact hT.2.1 F (fun S hS => T.topology_family S (hFsub S hS)) hFsub
  have hinterTop : x ∩ y ∈ T.topology := hT.2.2 x y hxSub hySub hxTop hyTop
  have hIP : ORDERS_2.isPoset (YELLOW_1.InclPoset T.topology) := YELLOW_1.InclPoset_poset T.topology
  have hIP_lat : WAYBEL_0.isLATTICE (YELLOW_1.InclPoset T.topology) :=
    (topology_complete_LATTICE hT).2.1
  constructor
  · have hj := LATTICE3.posetJoin_spec hIP_lat.2.1 hx hy
    apply subset_antisymm
    · exact (incl_le_iff hj.1 (hunionTop)).mp
        (hj.2.2.2 (x ∪ y) (hunionTop)
          ((incl_le_iff hx (hunionTop)).mpr (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inl h)))
          ((incl_le_iff hy (hunionTop)).mpr (fun _ h => (XBOOLE_0.def3 _ _ _).mpr (Or.inr h))))
    · intro z hz
      rcases (XBOOLE_0.def3 _ _ _).mp hz with hzx | hzy
      · exact (incl_le_iff hx hj.1).mp hj.2.1 z hzx
      · exact (incl_le_iff hy hj.1).mp hj.2.2.1 z hzy
  · have hm := LATTICE3.posetMeet_spec hIP_lat.1 hx hy
    apply subset_antisymm
    · intro z hz
      exact (XBOOLE_0.def4 _ _ _).mpr
        ⟨(incl_le_iff hm.1 hx).mp hm.2.1 z hz, (incl_le_iff hm.1 hy).mp hm.2.2.1 z hz⟩
    · exact (incl_le_iff (hinterTop) hm.1).mp
        (hm.2.2.2 (x ∩ y) (hinterTop)
          ((incl_le_iff (hinterTop) hx).mpr (fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).1))
          ((incl_le_iff (hinterTop) hy).mpr (fun _ h => ((XBOOLE_0.def4 _ _ _).mp h).2)))

/-- Mizar `WAYBEL14:19`: Primality characterization in InclPoset (T.topology). -/
theorem th19 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {V : TarskiSet.{u}} (hV : V ∈ (YELLOW_1.InclPoset T.topology).carrier) :
    WAYBEL_6.isPrime (YELLOW_1.InclPoset T.topology) V ↔
      ∀ X Y, X ∈ (YELLOW_1.InclPoset T.topology).carrier →
        Y ∈ (YELLOW_1.InclPoset T.topology).carrier →
        X ∩ Y ⊆ V → X ⊆ V ∨ Y ⊆ V := by
  have hLat := (topology_complete_LATTICE hT).2.1
  unfold WAYBEL_6.isPrime
  constructor
  · intro h X Y hX hY hsub
    have hm := (th18 hT hX hY).2
    have hXintY : X ∩ Y ∈ (YELLOW_1.InclPoset T.topology).carrier := by
      rw [← hm]; exact (LATTICE3.posetMeet_spec hLat.1 hX hY).1
    have hle : LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology) X Y ≤[YELLOW_1.InclPoset T.topology] V := by
      rw [hm]; exact (incl_le_iff hXintY hV).mpr hsub
    rcases h X Y hX hY hle with h1 | h2
    · exact Or.inl ((incl_le_iff hX hV).mp h1)
    · exact Or.inr ((incl_le_iff hY hV).mp h2)
  · intro h X Y hX hY hle
    have hm := (th18 hT hX hY).2
    have hsub : X ∩ Y ⊆ V := by
      have := (incl_le_iff (LATTICE3.posetMeet_spec hLat.1 hX hY).1 hV).mp hle
      rwa [hm] at this
    rcases h X Y hX hY hsub with h1 | h2
    · exact Or.inl ((incl_le_iff hX hV).mpr h1)
    · exact Or.inr ((incl_le_iff hY hV).mpr h2)

/-- Mizar `WAYBEL14:20`: Co-primality characterization in InclPoset (T.topology). -/
theorem th20 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {V : TarskiSet.{u}} (hV : V ∈ (YELLOW_1.InclPoset T.topology).carrier) :
    WAYBEL_6.isCoPrime (YELLOW_1.InclPoset T.topology) V ↔
      ∀ X Y, X ∈ (YELLOW_1.InclPoset T.topology).carrier →
        Y ∈ (YELLOW_1.InclPoset T.topology).carrier →
        V ⊆ X ∪ Y → V ⊆ X ∨ V ⊆ Y := by
  have hLat := (topology_complete_LATTICE hT).2.1
  rw [th14 hLat.2.2 hLat.2.1 hV]
  constructor
  · intro h X Y hX hY hsub
    have hj := (th18 hT hX hY).1
    have hXunY : X ∪ Y ∈ (YELLOW_1.InclPoset T.topology).carrier := by
      rw [← hj]; exact (LATTICE3.posetJoin_spec hLat.2.1 hX hY).1
    have hle : V ≤[YELLOW_1.InclPoset T.topology] LATTICE3.posetJoin (YELLOW_1.InclPoset T.topology) X Y := by
      rw [hj]; exact (incl_le_iff hV hXunY).mpr hsub
    rcases h X Y hX hY hle with h1 | h2
    · exact Or.inl ((incl_le_iff hV hX).mp h1)
    · exact Or.inr ((incl_le_iff hV hY).mp h2)
  · intro h X Y hX hY hle
    have hj := (th18 hT hX hY).1
    have hsub : V ⊆ X ∪ Y := by
      have := (incl_le_iff hV (LATTICE3.posetJoin_spec hLat.2.1 hX hY).1).mp hle
      rwa [hj] at this
    rcases h X Y hX hY hsub with h1 | h2
    · exact Or.inl ((incl_le_iff hV hX).mpr h1)
    · exact Or.inr ((incl_le_iff hV hY).mpr h2)

/-- Mizar `WAYBEL14:17`: If S is an irreducible subset of T and V = S` in InclPoset(T.topology), then V is prime. -/
theorem th17 {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T)
    {S V : TarskiSet.{u}} (hSsub : S ⊆ T.carrier) (hSirr : YELLOW_8.isIrreducible T S)
    (hV : V ∈ (YELLOW_1.InclPoset T.topology).carrier) (hVeq : V = T.carrier \ S) :
    WAYBEL_6.isPrime (YELLOW_1.InclPoset T.topology) V := by
  rw [th19 hT hV]
  intro X Y hX hY hXY
  have hXop : PRE_TOPC.isOpen T X := hX
  have hYop : PRE_TOPC.isOpen T Y := hY
  have hXsub : X ⊆ T.carrier := mem_bool_iff.mp (T.topology_family X hXop)
  have hYsub : Y ⊆ T.carrier := mem_bool_iff.mp (T.topology_family Y hYop)
  have hXcl : PRE_TOPC.isClosed T (T.carrier \ X) := by
    change PRE_TOPC.isOpen T (T.carrier \ (T.carrier \ X)); rw [compl_compl hXsub]; exact hXop
  have hYcl : PRE_TOPC.isClosed T (T.carrier \ Y) := by
    change PRE_TOPC.isOpen T (T.carrier \ (T.carrier \ Y)); rw [compl_compl hYsub]; exact hYop
  have hScov : S ⊆ (T.carrier \ X) ∪ (T.carrier \ Y) := by
    intro z hzS
    have hzT : z ∈ T.carrier := hSsub z hzS
    by_cases hzX : z ∈ X
    · by_cases hzY : z ∈ Y
      · have hzV : z ∈ V := hXY z ((XBOOLE_0.def4 _ _ _).mpr ⟨hzX, hzY⟩)
        rw [hVeq] at hzV
        exact absurd hzS ((XBOOLE_0.def5 _ _ _).mp hzV).2
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def5 _ _ _).mpr ⟨hzT, hzY⟩))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hzT, hzX⟩))
  let S1 := S ∩ (T.carrier \ X)
  let S2 := S ∩ (T.carrier \ Y)
  have hS1sub : S1 ⊆ T.carrier := fun z hz => hSsub z ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hS2sub : S2 ⊆ T.carrier := fun z hz => hSsub z ((XBOOLE_0.def4 _ _ _).mp hz).1
  have hClosedInter : ∀ A B, A ⊆ T.carrier → B ⊆ T.carrier →
      PRE_TOPC.isClosed T A → PRE_TOPC.isClosed T B → PRE_TOPC.isClosed T (A ∩ B) := by
    intro A B _ _ hAcl hBcl
    change PRE_TOPC.isOpen T (T.carrier \ (A ∩ B))
    have hEq : T.carrier \ (A ∩ B) = (T.carrier \ A) ∪ (T.carrier \ B) := subset_antisymm
      (fun z hz => by
        rcases (XBOOLE_0.def5 _ _ _).mp hz with ⟨hzT, hzn⟩
        by_cases hzA : z ∈ A
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def5 _ _ _).mpr ⟨hzT, fun hzB => hzn ((XBOOLE_0.def4 _ _ _).mpr ⟨hzA, hzB⟩)⟩))
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr ⟨hzT, hzA⟩)))
      (fun z hz => by
        rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
        · exact (XBOOLE_0.def5 _ _ _).mpr ⟨((XBOOLE_0.def5 _ _ _).mp h1).1, fun h => ((XBOOLE_0.def5 _ _ _).mp h1).2 ((XBOOLE_0.def4 _ _ _).mp h).1⟩
        · exact (XBOOLE_0.def5 _ _ _).mpr ⟨((XBOOLE_0.def5 _ _ _).mp h2).1, fun h => ((XBOOLE_0.def5 _ _ _).mp h2).2 ((XBOOLE_0.def4 _ _ _).mp h).2⟩)
    rw [hEq]
    let U2 := TARSKI.upair (T.carrier \ A) (T.carrier \ B)
    have hU2sub : U2 ⊆ T.topology := fun W hW => by
      rcases (TARSKI.def2 _ _ W).mp hW with rfl | rfl; exact hAcl; exact hBcl
    have hU2eq : TARSKI.union U2 = (T.carrier \ A) ∪ (T.carrier \ B) := subset_antisymm
      (fun z hz => by rcases mem_union_iff.mp hz with ⟨W, hzW, hWU⟩; rcases (TARSKI.def2 _ _ W).mp hWU with rfl | rfl; exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hzW); exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr hzW))
      (fun z hz => by rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2; exact mem_union_iff.mpr ⟨_, h1, (TARSKI.def2 _ _ _).mpr (Or.inl rfl)⟩; exact mem_union_iff.mpr ⟨_, h2, (TARSKI.def2 _ _ _).mpr (Or.inr rfl)⟩)
    rw [← hU2eq]; exact hT.2.1 U2 (fun W hW => T.topology_family W (hU2sub W hW)) hU2sub
  have hS1cl := hClosedInter S (T.carrier \ X) hSsub (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1) hSirr.2.2.1 hXcl
  have hS2cl := hClosedInter S (T.carrier \ Y) hSsub (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1) hSirr.2.2.1 hYcl
  have hSeq : S = S1 ∪ S2 := subset_antisymm
    (fun z hz => by
      rcases (XBOOLE_0.def3 _ _ _).mp (hScov z hz) with h1 | h2
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨hz, h1⟩))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨hz, h2⟩)))
    (fun z hz => by
      rcases (XBOOLE_0.def3 _ _ _).mp hz with h1 | h2
      · exact ((XBOOLE_0.def4 _ _ _).mp h1).1
      · exact ((XBOOLE_0.def4 _ _ _).mp h2).1)
  rcases hSirr.2.2.2 S1 S2 hS1sub hS2sub hS1cl hS2cl hSeq with hS1eq | hS2eq
  · left; intro z hzX
    rw [hVeq]; refine (XBOOLE_0.def5 _ _ _).mpr ⟨hXsub z hzX, fun hzS => ?_⟩
    exact ((XBOOLE_0.def5 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hS1eq.symm ▸ hzS)).2).2 hzX
  · right; intro z hzY
    rw [hVeq]; refine (XBOOLE_0.def5 _ _ _).mpr ⟨hYsub z hzY, fun hzS => ?_⟩
    exact ((XBOOLE_0.def5 _ _ _).mp ((XBOOLE_0.def4 _ _ _).mp (hS2eq.symm ▸ hzS)).2).2 hzY

/-- Registration: InclPoset (T.topology) is distributive. -/
theorem InclPoset_topology_isDistributive {T : PRE_TOPC.TopStruct.{u}} (hT : PRE_TOPC.isTopSpace T) :
    WAYBEL_1.isDistributive (YELLOW_1.InclPoset T.topology) := by
  intro x y z hx hy hz
  have hLat := (topology_complete_LATTICE hT).2.1
  have hjyz : LATTICE3.posetJoin (YELLOW_1.InclPoset T.topology) y z = y ∪ z := (th18 hT hy hz).1
  have hmxy : LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology) x y = x ∩ y := (th18 hT hx hy).2
  have hmxz : LATTICE3.posetMeet (YELLOW_1.InclPoset T.topology) x z = x ∩ z := (th18 hT hx hz).2
  have hyz_mem := (LATTICE3.posetJoin_spec hLat.2.1 hy hz).1
  have hxy_mem := (LATTICE3.posetMeet_spec hLat.1 hx hy).1
  have hxz_mem := (LATTICE3.posetMeet_spec hLat.1 hx hz).1
  rw [(th18 hT hx hyz_mem).2, hjyz, (th18 hT hxy_mem hxz_mem).1, hmxy, hmxz]
  apply subset_antisymm
  · intro a ha
    rcases (XBOOLE_0.def4 _ _ _).mp ha with ⟨hax, hayz⟩
    rcases (XBOOLE_0.def3 _ _ _).mp hayz with hay | haz
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def4 _ _ _).mpr ⟨hax, hay⟩))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def4 _ _ _).mpr ⟨hax, haz⟩))
  · intro a ha
    rcases (XBOOLE_0.def3 _ _ _).mp ha with h1 | h2
    · rcases (XBOOLE_0.def4 _ _ _).mp h1 with ⟨hax, hay⟩
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hax, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hay)⟩
    · rcases (XBOOLE_0.def4 _ _ _).mp h2 with ⟨hax, haz⟩
      exact (XBOOLE_0.def4 _ _ _).mpr ⟨hax, (XBOOLE_0.def3 _ _ _).mpr (Or.inr haz)⟩

/-- Mizar `WAYBEL14:21`: Transfer of local Basis across equal TopStructs. -/
theorem th21 {T : PRE_TOPC.TopStruct.{u}} {L : WAYBEL_9.TopRelStr.{u}}
    {t l X : TarskiSet.{u}} (heq : T = L.toTopStruct) (htl : t = l)
    (hB : YELLOW_8.isBasisAt L.toTopStruct l X) :
    YELLOW_8.isBasisAt T t X := by
  rw [heq, htl]; exact hB

/-- Mizar `WAYBEL14:22`: If every open subset of a TopLattice L is upper, then uparrow x is compact. -/
theorem th22 {L : WAYBEL_9.TopRelStr.{u}} (hr : ORDERS_2.isReflexive L.toRelStr)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hOpenUp : ∀ X, X ⊆ L.carrier → PRE_TOPC.isOpen L.toTopStruct X → WAYBEL_0.isUpper L.toRelStr X) :
    COMPTS_1.isCompactSubset L.toTopStruct (WAYBEL_0.uparrowPt L.toRelStr x) := by
  intro F hFbool hcov hFopen
  have hxup : x ∈ WAYBEL_0.uparrowPt L.toRelStr x := (WAYBEL_0.th18 hx hx).mpr (hr x hx)
  rcases mem_union_iff.mp (hcov x hxup) with ⟨Y, hxY, hYF⟩
  have hYsub : Y ⊆ L.carrier := mem_bool_iff.mp (hFbool Y hYF)
  have hYup : WAYBEL_0.isUpper L.toRelStr Y := hOpenUp Y hYsub (hFopen Y hYF)
  refine ⟨TARSKI.singleton Y, fun Z hZ => by rw [(TARSKI.def1 Y Z).mp hZ]; exact hFbool Y hYF,
    fun Z hZ => by rw [(TARSKI.def1 Y Z).mp hZ]; exact hYF, ?_, FINSET_1.singleton_isFinite Y⟩
  intro z hz
  have hzL : z ∈ L.carrier := uparrowPt_sub L.toRelStr x z hz
  have hxz : x ≤[L.toRelStr] z := (WAYBEL_0.th18 hx hzL).mp hz
  exact mem_union_iff.mpr ⟨Y, hYup x z hx hzL hxY hxz, (TARSKI.def1 Y Y).mpr rfl⟩

/-! ## Section 2: Scott Topology, Continuation of WAYBEL11 (Th23–Th32) -/

/-- Registration: For a complete lattice L (with Tarski class), sigma L is non-empty. -/
theorem sigma_nonempty {L : ORDERS_2.RelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L)
    (hc : LATTICE3.isCompletePoset L) :
    WAYBEL11.sigma L ≠ (∅ : TarskiSet.{u}) := by
  have hEmpty : (∅ : TarskiSet.{u}) ∈ WAYBEL11.sigma L := by
    have hsub : (∅ : TarskiSet.{u}) ⊆ L.carrier := fun _ h => absurd h (not_mem_empty _)
    exact (WAYBEL11.th31 hEx hLne hP hc hsub).mpr
      ⟨fun _ _ _ _ h => absurd h (not_mem_empty _), fun _ _ _ _ h _ => absurd h (not_mem_empty _)⟩
  exact fun h0 => not_mem_empty _ (h0 ▸ hEmpty)

/-- Mizar `WAYBEL14:23`: For a complete Scott TopLattice L, sigma L = L.topology. -/
theorem th23 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L) :
    WAYBEL11.sigma L.toRelStr = L.topology := by
  have h32 := WAYBEL11.th32 hEx hLne hP hc hSc
  rw [WAYBEL11.sigma, ← h32]

/-- Mizar `WAYBEL14:24`: X ∈ sigma L ↔ X is open in L. -/
theorem th24 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    {X : TarskiSet.{u}} :
    X ∈ WAYBEL11.sigma L.toRelStr ↔ PRE_TOPC.isOpen L.toTopStruct X := by
  rw [th23 hEx hLne hP hc hSc]; rfl

/-- Mizar `WAYBEL14:25`: For filtered X ⊆ L, {(downarrow x)` | x ∈ X} is directed in InclPoset (sigma L). -/
theorem th25 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    {X VV : TarskiSet.{u}} (hXsub : X ⊆ L.carrier) (hXfilt : WAYBEL_0.isFiltered L.toRelStr X)
    (hVV : VV = AXIOMS.sep (ZFMISC_1.bool L.carrier)
      (fun U => ∃ x, x ∈ X ∧ U = L.carrier \ WAYBEL_0.downarrowPt L.toRelStr x)) :
    WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) VV := by
  intro A B hA hB hAVV hBVV
  rw [hVV] at hAVV hBVV
  obtain ⟨a, haX, rfl⟩ := ((AXIOMS.sep_iff _ _ A).mp hAVV).2
  obtain ⟨b, hbX, rfl⟩ := ((AXIOMS.sep_iff _ _ B).mp hBVV).2
  obtain ⟨c, hcL, hcX, hca, hcb⟩ := hXfilt a b (hXsub a haX) (hXsub b hbX) haX hbX
  let C := L.carrier \ WAYBEL_0.downarrowPt L.toRelStr c
  have hCop : PRE_TOPC.isOpen L.toTopStruct C := WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc hcL
  have hCmem : C ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier :=
    (th24 hEx hLne hP hc hSc).mpr hCop
  have hCVV : C ∈ VV := by
    rw [hVV]
    exact (AXIOMS.sep_iff _ _ C).mpr ⟨mem_bool_iff.mpr (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1), c, hcX, rfl⟩
  have hAC : L.carrier \ WAYBEL_0.downarrowPt L.toRelStr a ⊆ C := fun z hz => by
    rcases (XBOOLE_0.def5 _ _ _).mp hz with ⟨hzL, hzna⟩
    refine (XBOOLE_0.def5 _ _ _).mpr ⟨hzL, fun hzc => hzna ?_⟩
    exact (WAYBEL_0.th17 (hXsub a haX) hzL).mpr
      (hP.2.1 z c a hzL hcL (hXsub a haX) ((WAYBEL_0.th17 hcL hzL).mp hzc) hca)
  have hBC : L.carrier \ WAYBEL_0.downarrowPt L.toRelStr b ⊆ C := fun z hz => by
    rcases (XBOOLE_0.def5 _ _ _).mp hz with ⟨hzL, hznb⟩
    refine (XBOOLE_0.def5 _ _ _).mpr ⟨hzL, fun hzc => hznb ?_⟩
    exact (WAYBEL_0.th17 (hXsub b hbX) hzL).mpr
      (hP.2.1 z c b hzL hcL (hXsub b hbX) ((WAYBEL_0.th17 hcL hzL).mp hzc) hcb)
  exact ⟨C, hCmem, hCVV, (incl_le_iff hA hCmem).mpr hAC, (incl_le_iff hB hCmem).mpr hBC⟩

/-- Mizar `WAYBEL14:26`: If X is Scott-open and x ∈ X, then inf X ≪ x. -/
theorem th26 {L : WAYBEL_9.TopRelStr.{u}} (hP : ORDERS_2.isPoset L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    {X x : TarskiSet.{u}} (hXsub : X ⊆ L.carrier)
    (hXop : PRE_TOPC.isOpen L.toTopStruct X) (hxX : x ∈ X) :
    YELLOW_0.inf X L.toRelStr ≪[L.toRelStr] x := by
  have hI := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 X).2
  have ⟨hXinacc, hXup⟩ := (hSc X hXsub).mp hXop
  intro D hDsub hDne hDdir hle
  have hS := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 D).1
  have hsupX : YELLOW_0.sup D L.toRelStr ∈ X := hXup x _ (hXsub x hxX) hS.1 hxX hle
  obtain ⟨d, hdD, hdX⟩ := (XBOOLE_0.th3 D X).mp (hXinacc D hDsub hDne hDdir hsupX)
  exact ⟨d, hDsub d hdD, hdD, hI.2.1 d (hDsub d hdD) hdX⟩

/-- Mizar `WAYBEL14:def 1`: A binary function f : R × R → R is jointly Scott-continuous. -/
def isJointlyScottContinuous (R : ORDERS_2.RelStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ T : PRE_TOPC.TopStruct.{u}, PRE_TOPC.isTopSpace T → T.carrier ≠ (∅ : TarskiSet.{u}) →
    T = YELLOW_6.ConvergenceSpace R.toOneSorted (WAYBEL11.ScottConvergence R) →
    FUNCT_2.isFunctionOf f (BORSUK_1.prodTop T T).carrier T.carrier ∧
      PRE_TOPC.isContinuous (BORSUK_1.prodTop T T) T f

/-- Mizar `WAYBEL14:27` (Proposition II-1.11 (i)): V is co-prime in InclPoset (sigma L) ↔ V is filtered and upper. -/
theorem th27 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hP : ORDERS_2.isPoset L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    {V : TarskiSet.{u}} (hV : V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier) :
    WAYBEL_6.isCoPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) V ↔
      WAYBEL_0.isFiltered L.toRelStr V ∧ WAYBEL_0.isUpper L.toRelStr V := by
  have hsig : WAYBEL11.sigma L.toRelStr = L.topology := th23 hEx hLne hP hc hSc
  have hVop : PRE_TOPC.isOpen L.toTopStruct V := (th24 hEx hLne hP hc hSc).mp hV
  have hVsub : V ⊆ L.carrier := mem_bool_iff.mp (L.topology_family V hVop)
  have hVup : WAYBEL_0.isUpper L.toRelStr V := ((hSc V hVsub).mp hVop).2
  rw [hsig] at hV ⊢
  rw [th20 hTop hV]
  constructor
  · intro hcp
    refine ⟨fun x y hx hy hxV hyV => ?_, hVup⟩
    apply Classical.byContradiction; intro hnone
    have hXop : PRE_TOPC.isOpen L.toTopStruct (L.carrier \ WAYBEL_0.downarrowPt L.toRelStr x) :=
      WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc hx
    have hYop : PRE_TOPC.isOpen L.toTopStruct (L.carrier \ WAYBEL_0.downarrowPt L.toRelStr y) :=
      WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc hy
    have hVcov : V ⊆ (L.carrier \ WAYBEL_0.downarrowPt L.toRelStr x) ∪
        (L.carrier \ WAYBEL_0.downarrowPt L.toRelStr y) := by
      intro z hzV
      have hzL : z ∈ L.carrier := hVsub z hzV
      by_cases hzx : z ≤[L.toRelStr] x
      · by_cases hzy : z ≤[L.toRelStr] y
        · exact absurd ⟨z, hzL, hzV, hzx, hzy⟩ hnone
        · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XBOOLE_0.def5 _ _ _).mpr
            ⟨hzL, fun h => hzy ((WAYBEL_0.th17 hy hzL).mp h)⟩))
      · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XBOOLE_0.def5 _ _ _).mpr
          ⟨hzL, fun h => hzx ((WAYBEL_0.th17 hx hzL).mp h)⟩))
    rcases hcp _ _ (hXop) (hYop) hVcov with h1 | h2
    · exact ((XBOOLE_0.def5 _ _ _).mp (h1 x hxV)).2 ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx))
    · exact ((XBOOLE_0.def5 _ _ _).mp (h2 y hyV)).2 ((WAYBEL_0.th17 hy hy).mpr (hP.1 y hy))
  · rintro ⟨hVfilt, _⟩ X Y hX hY hVXY
    apply Classical.byContradiction; intro hneither
    have hnotX : ¬ V ⊆ X := fun h => hneither (Or.inl h)
    have hnotY : ¬ V ⊆ Y := fun h => hneither (Or.inr h)
    have hexX : ∃ a, a ∈ V ∧ a ∉ X := by
      apply Classical.byContradiction; intro h; exact hnotX fun a ha => Classical.byContradiction fun hna => h ⟨a, ha, hna⟩
    have hexY : ∃ b, b ∈ V ∧ b ∉ Y := by
      apply Classical.byContradiction; intro h; exact hnotY fun b hb => Classical.byContradiction fun hnb => h ⟨b, hb, hnb⟩
    obtain ⟨a, haV, haX⟩ := hexX
    obtain ⟨b, hbV, hbY⟩ := hexY
    obtain ⟨c, hcL, hcV, hca, hcb⟩ := hVfilt a b (hVsub a haV) (hVsub b hbV) haV hbV
    have hXop : PRE_TOPC.isOpen L.toTopStruct X := hX
    have hYop : PRE_TOPC.isOpen L.toTopStruct Y := hY
    have hXup : WAYBEL_0.isUpper L.toRelStr X :=
      ((hSc X (mem_bool_iff.mp (L.topology_family X hXop))).mp hXop).2
    have hYup : WAYBEL_0.isUpper L.toRelStr Y :=
      ((hSc Y (mem_bool_iff.mp (L.topology_family Y hYop))).mp hYop).2
    rcases (XBOOLE_0.def3 _ _ _).mp (hVXY c hcV) with hcX | hcY
    · exact haX (hXup c a hcL (hVsub a haV) hcX hca)
    · exact hbY (hYup c b hcL (hVsub b hbV) hcY hcb)

/-- Mizar `WAYBEL14:28` (Proposition II-1.11 (ii)): (downarrow x)` is prime and ≠ L.carrier in InclPoset (sigma L). -/
theorem th28 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hP : ORDERS_2.isPoset L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    {V x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hV : V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier)
    (hVeq : V = L.carrier \ WAYBEL_0.downarrowPt L.toRelStr x) :
    WAYBEL_6.isPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) V ∧ V ≠ L.carrier := by
  have hsig := th23 hEx hLne hP hc hSc
  rw [hsig] at hV ⊢
  have hdxSub : WAYBEL_0.downarrowPt L.toRelStr x ⊆ L.carrier := downarrowPt_sub L.toRelStr x
  have hCl : PRE_TOPC.Cl L.toTopStruct (TARSKI.singleton x) = WAYBEL_0.downarrowPt L.toRelStr x :=
    WAYBEL11.th9 hP (complete_isUpComplete hc hP.2.2) hSc hx
  have hdxIrr : YELLOW_8.isIrreducible L.toTopStruct (WAYBEL_0.downarrowPt L.toRelStr x) := by
    rw [← hCl]; exact YELLOW_8.th17 hTop hx
  refine ⟨th17 hTop hdxSub hdxIrr hV hVeq, fun hEq => ?_⟩
  have hxV : x ∈ V := hEq ▸ hx
  rw [hVeq] at hxV
  exact ((XBOOLE_0.def5 _ _ _).mp hxV).2 ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx))

/-- Mizar `WAYBEL14:29` (Proposition II-1.11 (iii)): If sup_op L is jointly Scott-continuous,
    every proper prime open set has the form (downarrow x)`. -/
theorem th29 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    {V : TarskiSet.{u}} (hV : V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier)
    (hjsc : isJointlyScottContinuous L.toRelStr (WAYBEL_2.sup_op L.toRelStr))
    (hVpr : WAYBEL_6.isPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) V)
    (hVne : V ≠ L.carrier) :
    ∃ x, x ∈ L.carrier ∧ V = L.carrier \ WAYBEL_0.downarrowPt L.toRelStr x := by
  have hP := hLat.2.2
  have hsig := th23 hEx hLne hP hc hSc
  have hVop : PRE_TOPC.isOpen L.toTopStruct V := (th24 hEx hLne hP hc hSc).mp hV
  have hVsub : V ⊆ L.carrier := mem_bool_iff.mp (L.topology_family V hVop)
  let A := L.carrier \ V
  have hAsub : A ⊆ L.carrier := fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1
  have hAcl : PRE_TOPC.isClosed L.toTopStruct A := by
    change PRE_TOPC.isOpen L.toTopStruct (L.carrier \ (L.carrier \ V)); rw [compl_compl hVsub]; exact hVop
  have ⟨hAlow, hAdc⟩ := (WAYBEL11.th7 hP (complete_isUpComplete hc hP.2.2) hSc hAsub).mp hAcl
  have hAdir : WAYBEL_0.isDirected L.toRelStr A := by
    intro a b ha hb haA hbA
    apply Classical.byContradiction; intro hnone
    have hj := LATTICE3.posetJoin_spec hLat.2.1 ha hb
    have hjnA : LATTICE3.posetJoin L.toRelStr a b ∉ A :=
      fun h => hnone ⟨_, hj.1, h, hj.2.1, hj.2.2.1⟩
    have hjV : LATTICE3.posetJoin L.toRelStr a b ∈ V :=
      Classical.byContradiction fun h => hjnA ((XBOOLE_0.def5 _ _ _).mpr ⟨hj.1, h⟩)
    have h32 := WAYBEL11.th32 hEx hLne hP hc hSc
    have ⟨hfn, hcont⟩ := hjsc L.toTopStruct hTop hLne h32
    let LxL := BORSUK_1.prodTop L.toTopStruct L.toTopStruct
    have hPreOp : PRE_TOPC.isOpen LxL (RELAT_1.invimage (WAYBEL_2.sup_op L.toRelStr) V) :=
      (TOPS_2.th43 hfn (fun h0 => absurd h0 hLne)).mp hcont V hVsub hVop
    obtain ⟨AA, hAAbool, hAAeq, hAArect⟩ := (BORSUK_1.th5 hTop hTop (X := L.toTopStruct) (Y := L.toTopStruct)
      (B := RELAT_1.invimage (WAYBEL_2.sup_op L.toRelStr) V)
      (fun p hp => by
        have hpD := ((mem_invimage_iff hfn.1.1.2).mp hp).1
        rw [dom_of_isFunctionOf hLne hfn] at hpD
        exact hpD)).mp hPreOp
    have habCar : TARSKI.pair a b ∈ LxL.carrier :=
      ZFMISC_1.th87.mpr ⟨ha, hb⟩
    have habDom : TARSKI.pair a b ∈ RELAT_1.dom (WAYBEL_2.sup_op L.toRelStr) := by
      rw [dom_of_isFunctionOf hLne hfn]; exact habCar
    have hsupVal : FUNCT_1.apply (WAYBEL_2.sup_op L.toRelStr) (TARSKI.pair a b) =
        LATTICE3.posetJoin L.toRelStr a b := WAYBEL_2.sup_op_apply hLat.2.1 ha hb
    have habPre : TARSKI.pair a b ∈ RELAT_1.invimage (WAYBEL_2.sup_op L.toRelStr) V :=
      (mem_invimage_iff hfn.1.1.2).mpr ⟨habDom, hsupVal.symm ▸ hjV⟩
    rcases mem_union_iff.mp (hAAeq ▸ habPre) with ⟨E, habE, hEAA⟩
    obtain ⟨Va, Vb, hVasub, hVbsub, rfl, hVaop, hVbop⟩ := hAArect E hEAA
    have ⟨haVa, hbVb⟩ := ZFMISC_1.th87.mp habE
    have hVaVb_sub : Va ∩ Vb ⊆ V := by
      intro c hc
      rcases (XBOOLE_0.def4 _ _ _).mp hc with ⟨hcVa, hcVb⟩
      have hcL : c ∈ L.carrier := hVasub c hcVa
      have hccE : TARSKI.pair c c ∈ ZFMISC_1.product Va Vb := ZFMISC_1.th87.mpr ⟨hcVa, hcVb⟩
      have hccPre : TARSKI.pair c c ∈ RELAT_1.invimage (WAYBEL_2.sup_op L.toRelStr) V :=
        hAAeq ▸ mem_union_iff.mpr ⟨ZFMISC_1.product Va Vb, hccE, hEAA⟩
      have hccApp : FUNCT_1.apply (WAYBEL_2.sup_op L.toRelStr) (TARSKI.pair c c) ∈ V :=
        ((mem_invimage_iff hfn.1.1.2).mp hccPre).2
      rw [WAYBEL_2.sup_op_apply hLat.2.1 hcL hcL,
          YELLOW_4.posetJoin_idem hP.1 hP.2.2 hLat.2.1 hcL] at hccApp
      exact hccApp
    have hVpr' : WAYBEL_6.isPrime (YELLOW_1.InclPoset L.topology) V := hsig ▸ hVpr
    rcases (th19 hTop (hsig ▸ hV)).mp hVpr' Va Vb
      (hVaop) (hVbop) hVaVb_sub with h1 | h2
    · exact ((XBOOLE_0.def5 _ _ _).mp haA).2 (h1 a haVa)
    · exact ((XBOOLE_0.def5 _ _ _).mp hbA).2 (h2 b hbVb)
  have hAne : A ≠ ∅ := fun h0 => hVne (by
    apply subset_antisymm hVsub
    intro z hzL
    exact Classical.byContradiction fun hzV => not_mem_empty z (h0 ▸ (XBOOLE_0.def5 _ _ _).mpr ⟨hzL, hzV⟩))
  let u := YELLOW_0.sup A L.toRelStr
  have huL : u ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 A).1).1
  have huA : u ∈ A := hAdc A hAsub hAne hAdir (fun _ h => h)
  have hAeq : A = WAYBEL_0.downarrowPt L.toRelStr u := th5 hc hP.2.2 hAsub hAlow huA
  refine ⟨u, huL, ?_⟩
  rw [← hAeq, compl_compl hVsub]

/-- Mizar `WAYBEL14:30` (Proposition II-1.11 (iv)): If L is continuous, sup_op L is jointly Scott-continuous. -/
theorem th30 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L) (hCont : WAYBEL_3.isContinuous L.toRelStr) :
    isJointlyScottContinuous L.toRelStr (WAYBEL_2.sup_op L.toRelStr) := by
  have hP := hLat.2.2
  intro T hTtop hTne hTeq
  have hTL : T = L.toTopStruct := hTeq.trans (WAYBEL11.th32 hEx hLne hP hc hSc).symm
  subst hTL
  let LxL := BORSUK_1.prodTop L.toTopStruct L.toTopStruct
  have hCarEq : LxL.carrier = ZFMISC_1.product L.carrier L.carrier :=
    rfl
  have hfn : FUNCT_2.isFunctionOf (WAYBEL_2.sup_op L.toRelStr) LxL.carrier L.carrier := by
    rw [hCarEq]; exact WAYBEL_2.sup_op_isFunctionOf hLat.2.1
  refine ⟨hfn, (TOPS_2.th43 hfn (fun h0 => absurd h0 hLne)).mpr fun G hGsub hGop => ?_⟩
  -- Show preimage of open G is open by expressing it as a union of open rectangles
  have hPreSub : RELAT_1.invimage (WAYBEL_2.sup_op L.toRelStr) G ⊆ LxL.carrier := fun p hp => by
    have hpD := ((mem_invimage_iff hfn.1.1.2).mp hp).1
    rw [dom_of_isFunctionOf hLne hfn] at hpD; exact hpD
  refine (BORSUK_1.th5 hTop hTop hPreSub).mpr ?_
  let AA := AXIOMS.sep (ZFMISC_1.bool LxL.carrier) (fun E =>
    ∃ a b, a ∈ L.carrier ∧ b ∈ L.carrier ∧
      E = ZFMISC_1.product (WAYBEL_3.wayabove L.toRelStr a) (WAYBEL_3.wayabove L.toRelStr b) ∧
      LATTICE3.posetJoin L.toRelStr a b ∈ G)
  refine ⟨AA, fun E hE => ((AXIOMS.sep_iff _ _ E).mp hE).1, ?_, fun E hE => ?_⟩
  · apply subset_antisymm
    · intro p hp
      have hpCar : p ∈ ZFMISC_1.product L.carrier L.carrier := hCarEq ▸ hPreSub p hp
      obtain ⟨x, y, hx, hy, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpCar
      have hxyG : LATTICE3.posetJoin L.toRelStr x y ∈ G := by
        have h1 := ((mem_invimage_iff hfn.1.1.2).mp hp).2
        rwa [WAYBEL_2.sup_op_apply hLat.2.1 hx hy] at h1
      -- Since waybelow x and waybelow y are directed with sups x and y,
      -- their subsetJoin is directed with sup x / y ∈ G, so some a ≪ x, b ≪ y has a / b ∈ G.
      have hDx := hCont.1 x hx
      have hDy := hCont.1 y hy
      have hDxSub := WAYBEL_3.waybelow_sub L.toRelStr x
      have hDySub := WAYBEL_3.waybelow_sub L.toRelStr y
      let D := YELLOW_4.subsetJoin L.toRelStr (WAYBEL_3.waybelow L.toRelStr x) (WAYBEL_3.waybelow L.toRelStr y)
      have hDsub : D ⊆ L.carrier := YELLOW_4.subsetJoin_sub L.toRelStr _ _
      obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hDx.1
      obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hDy.1
      have hDne : D ≠ ∅ := fun h0 => not_mem_empty (LATTICE3.posetJoin L.toRelStr a0 b0)
        (h0 ▸ (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mpr
          ⟨a0, b0, hDxSub a0 ha0, hDySub b0 hb0, ha0, hb0, rfl⟩)
      have hDdir : WAYBEL_0.isDirected L.toRelStr D := by
        intro u v hu hv huD hvD
        obtain ⟨a1, b1, ha1, hb1, ha1W, hb1W, rfl⟩ :=
          (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mp huD
        obtain ⟨a2, b2, ha2, hb2, ha2W, hb2W, rfl⟩ :=
          (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mp hvD
        obtain ⟨a3, ha3, ha3W, ha13, ha23⟩ := hDx.2 a1 a2 ha1 ha2 ha1W ha2W
        obtain ⟨b3, hb3, hb3W, hb13, hb23⟩ := hDy.2 b1 b2 hb1 hb2 hb1W hb2W
        have hj3 := LATTICE3.posetJoin_spec hLat.2.1 ha3 hb3
        refine ⟨LATTICE3.posetJoin L.toRelStr a3 b3, hj3.1,
          (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mpr ⟨a3, b3, ha3, hb3, ha3W, hb3W, rfl⟩,
          YELLOW_4.posetJoin_mono hP.2.1 hLat.2.1 ha1 hb1 ha3 hb3 ha13 hb13,
          YELLOW_4.posetJoin_mono hP.2.1 hLat.2.1 ha2 hb2 ha3 hb3 ha23 hb23⟩
      have hsupD : YELLOW_0.sup D L.toRelStr = LATTICE3.posetJoin L.toRelStr x y := by
        have hSD := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 D).1
        have hjxy := LATTICE3.posetJoin_spec hLat.2.1 hx hy
        apply hP.2.2 _ _ hSD.1 hjxy.1
        · apply hSD.2.2.1 _ hjxy.1
          intro d hd hdD
          obtain ⟨a, b, ha, hb, haW, hbW, rfl⟩ :=
            (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mp hdD
          exact YELLOW_4.posetJoin_mono hP.2.1 hLat.2.1 ha hb hx hy
            (WAYBEL_3.th1 hP.1 hP.2.2 hx ((WAYBEL_3.th7 ha).mp haW))
            (WAYBEL_3.th1 hP.1 hP.2.2 hy ((WAYBEL_3.th7 hb).mp hbW))
        · apply hjxy.2.2.2 _ hSD.1
          · rw [hCont.2.2 x hx]
            apply (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).2.2.1 _ hSD.1
            intro a ha haW
            have hjab0 := LATTICE3.posetJoin_spec hLat.2.1 ha (hDySub b0 hb0)
            have hab0D : LATTICE3.posetJoin L.toRelStr a b0 ∈ D :=
              (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mpr
                ⟨a, b0, ha, hDySub b0 hb0, haW, hb0, rfl⟩
            exact hP.2.1 a _ _ ha hjab0.1 hSD.1 hjab0.2.1 (hSD.2.1 _ hjab0.1 hab0D)
          · rw [hCont.2.2 y hy]
            apply (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).2.2.1 _ hSD.1
            intro b hb hbW
            have hja0b := LATTICE3.posetJoin_spec hLat.2.1 (hDxSub a0 ha0) hb
            have ha0bD : LATTICE3.posetJoin L.toRelStr a0 b ∈ D :=
              (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mpr
                ⟨a0, b, hDxSub a0 ha0, hb, ha0, hbW, rfl⟩
            exact hP.2.1 b _ _ hb hja0b.1 hSD.1 hja0b.2.2.1 (hSD.2.1 _ hja0b.1 ha0bD)
      have ⟨hGinacc, _⟩ := (hSc G hGsub).mp hGop
      obtain ⟨d, hdD, hdG⟩ := (XBOOLE_0.th3 D G).mp (hGinacc D hDsub hDne hDdir (hsupD.symm ▸ hxyG))
      obtain ⟨a, b, ha, hb, haW, hbW, rfl⟩ :=
        (YELLOW_4.mem_subsetJoin_iff hLat.2.1).mp hdD
      let E := ZFMISC_1.product (WAYBEL_3.wayabove L.toRelStr a) (WAYBEL_3.wayabove L.toRelStr b)
      have hEsub : E ⊆ LxL.carrier := by
        rw [hCarEq]
        intro q hq
        obtain ⟨u, v, hu, hv, rfl⟩ := (ZFMISC_1.def2 _ _ q).mp hq
        exact ZFMISC_1.th87.mpr ⟨WAYBEL_3.wayabove_sub L.toRelStr a u hu,
          WAYBEL_3.wayabove_sub L.toRelStr b v hv⟩
      have hEAA : E ∈ AA :=
        (AXIOMS.sep_iff _ _ E).mpr ⟨mem_bool_iff.mpr hEsub, a, b, ha, hb, rfl, hdG⟩
      have hxyE : TARSKI.pair x y ∈ E := ZFMISC_1.th87.mpr
        ⟨(WAYBEL_3.th8 hx).mpr ((WAYBEL_3.th7 ha).mp haW),
         (WAYBEL_3.th8 hy).mpr ((WAYBEL_3.th7 hb).mp hbW)⟩
      exact mem_union_iff.mpr ⟨E, hxyE, hEAA⟩
    · intro p hp
      rcases mem_union_iff.mp hp with ⟨E, hpE, hEAA⟩
      obtain ⟨a, b, ha, hb, rfl, habG⟩ := ((AXIOMS.sep_iff _ _ E).mp hEAA).2
      obtain ⟨u, v, huW, hvW, rfl⟩ := (ZFMISC_1.def2 _ _ p).mp hpE
      have hu := WAYBEL_3.wayabove_sub L.toRelStr a u huW
      have hv := WAYBEL_3.wayabove_sub L.toRelStr b v hvW
      have hau : a ≤[L.toRelStr] u := WAYBEL_3.th1 hP.1 hP.2.2 hu ((WAYBEL_3.th8 hu).mp huW)
      have hbv : b ≤[L.toRelStr] v := WAYBEL_3.th1 hP.1 hP.2.2 hv ((WAYBEL_3.th8 hv).mp hvW)
      have hjab := LATTICE3.posetJoin_spec hLat.2.1 ha hb
      have hjuv := LATTICE3.posetJoin_spec hLat.2.1 hu hv
      have hle : LATTICE3.posetJoin L.toRelStr a b ≤[L.toRelStr] LATTICE3.posetJoin L.toRelStr u v :=
        YELLOW_4.posetJoin_mono hP.2.1 hLat.2.1 ha hb hu hv hau hbv
      have hGup : WAYBEL_0.isUpper L.toRelStr G := ((hSc G hGsub).mp hGop).2
      have huvG : LATTICE3.posetJoin L.toRelStr u v ∈ G := hGup _ _ hjab.1 hjuv.1 habG hle
      have huvDom : TARSKI.pair u v ∈ RELAT_1.dom (WAYBEL_2.sup_op L.toRelStr) := by
        rw [dom_of_isFunctionOf hLne hfn, hCarEq]
        exact ZFMISC_1.th87.mpr ⟨hu, hv⟩
      exact (mem_invimage_iff hfn.1.1.2).mpr
        ⟨huvDom, (WAYBEL_2.sup_op_apply hLat.2.1 hu hv).symm ▸ huvG⟩
  · obtain ⟨a, b, ha, hb, rfl, _⟩ := ((AXIOMS.sep_iff _ _ E).mp hE).2
    exact ⟨WAYBEL_3.wayabove L.toRelStr a, WAYBEL_3.wayabove L.toRelStr b,
      WAYBEL_3.wayabove_sub L.toRelStr a, WAYBEL_3.wayabove_sub L.toRelStr b, rfl,
      WAYBEL11.th36 hLat hc hCont hSc ha, WAYBEL11.th36 hLat hc hCont hSc hb⟩

/-- Mizar `WAYBEL14:31` (Corollary II-1.12): If sup_op L is jointly Scott-continuous, then L is sober. -/
theorem th31 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    (hjsc : isJointlyScottContinuous L.toRelStr (WAYBEL_2.sup_op L.toRelStr)) :
    YELLOW_8.isSober L.toTopStruct := by
  have hP := hLat.2.2
  have hsig := th23 hEx hLne hP hc hSc
  intro S hSsub hSirr
  have hVop : PRE_TOPC.isOpen L.toTopStruct (L.carrier \ S) := hSirr.2.2.1
  have hV : L.carrier \ S ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier :=
    (hsig.symm ▸ hVop)
  have hVne : L.carrier \ S ≠ L.carrier := fun hEq =>
    hSirr.1 ((th2 (S := L.toOneSorted) hSsub).mp hEq)
  have hVpr : WAYBEL_6.isPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) (L.carrier \ S) := by
    rw [hsig]; exact th17 hTop hSsub hSirr (hsig ▸ hV) rfl
  obtain ⟨p, hpL, hpEq⟩ := th29 hEx hLne hTop hLat hc hSc hV hjsc hVpr hVne
  have hSeq : S = WAYBEL_0.downarrowPt L.toRelStr p := by
    calc S = L.carrier \ (L.carrier \ S) := (compl_compl hSsub).symm
      _ = L.carrier \ (L.carrier \ WAYBEL_0.downarrowPt L.toRelStr p) := by rw [hpEq]
      _ = WAYBEL_0.downarrowPt L.toRelStr p := compl_compl (downarrowPt_sub L.toRelStr p)
  have hClp : PRE_TOPC.Cl L.toTopStruct (TARSKI.singleton p) = S := by
    rw [hSeq]; exact WAYBEL11.th9 hP (complete_isUpComplete hc hP.2.2) hSc hpL
  have hpDense : YELLOW_8.isDensePointOf L.toTopStruct p S :=
    hClp ▸ YELLOW_8.th18 hpL
  have hT0 := WAYBEL11.th10 hP (complete_isUpComplete hc hP.2.2) hSc
  refine ⟨p, hpL, hpDense, fun q hqL hqDense => ?_⟩
  have hClq : PRE_TOPC.Cl L.toTopStruct (TARSKI.singleton q) = S :=
    (YELLOW_8.th16 hqL hSirr.2.2.1 hqDense).symm
  apply Classical.byContradiction; intro hne
  obtain ⟨O, hOsub, hOop, hsep⟩ := hT0 p q hpL hqL hne
  rcases hsep with ⟨hpO, hqnO⟩ | ⟨hqO, hpnO⟩
  · have hClO : L.carrier \ O ⊆ L.carrier := fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1
    have hClClosed : PRE_TOPC.isClosed L.toTopStruct (L.carrier \ O) := by
      change PRE_TOPC.isOpen L.toTopStruct (L.carrier \ (L.carrier \ O)); rw [compl_compl hOsub]; exact hOop
    have hqIn : q ∈ L.carrier \ O := (XBOOLE_0.def5 _ _ _).mpr ⟨hqL, hqnO⟩
    have hClSub : PRE_TOPC.Cl L.toTopStruct (TARSKI.singleton q) ⊆ L.carrier \ O := fun z hz =>
      (PRE_TOPC.th15 (fun w hw => (TARSKI.def1 q w).mp hw ▸ hqL) (PRE_TOPC.Cl_isSubset L.toTopStruct _ z hz)).mp hz
        (L.carrier \ O) hClO hClClosed (fun w hw => (TARSKI.def1 q w).mp hw ▸ hqIn)
    have hpIn : p ∈ L.carrier \ O := hClSub p (hClq.symm ▸ hpDense.1)
    exact ((XBOOLE_0.def5 _ _ _).mp hpIn).2 hpO
  · have hClO : L.carrier \ O ⊆ L.carrier := fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1
    have hClClosed : PRE_TOPC.isClosed L.toTopStruct (L.carrier \ O) := by
      change PRE_TOPC.isOpen L.toTopStruct (L.carrier \ (L.carrier \ O)); rw [compl_compl hOsub]; exact hOop
    have hpIn : p ∈ L.carrier \ O := (XBOOLE_0.def5 _ _ _).mpr ⟨hpL, hpnO⟩
    have hClSub : PRE_TOPC.Cl L.toTopStruct (TARSKI.singleton p) ⊆ L.carrier \ O := fun z hz =>
      (PRE_TOPC.th15 (fun w hw => (TARSKI.def1 p w).mp hw ▸ hpL) (PRE_TOPC.Cl_isSubset L.toTopStruct _ z hz)).mp hz
        (L.carrier \ O) hClO hClClosed (fun w hw => (TARSKI.def1 p w).mp hw ▸ hpIn)
    have hqIn : q ∈ L.carrier \ O := hClSub q (hClp.symm ▸ hqDense.1)
    exact ((XBOOLE_0.def5 _ _ _).mp hqIn).2 hqO

/-- Mizar `WAYBEL14:32` (Corollary II-1.13): A continuous complete Scott TopLattice is
    compact, locally compact, sober, and Baire.
Hypothesis `hEx`: some Tarski class contains the transitive closure of the carrier `L.carrier`. -/
theorem th32 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L) (hCont : WAYBEL_3.isContinuous L.toRelStr) :
    COMPTS_1.isCompact L.toTopStruct ∧
      WAYBEL_3.isLocallyCompact L.toTopStruct ∧
      YELLOW_8.isSober L.toTopStruct ∧
      YELLOW_8.isBaire L.toTopStruct := by
  have hP := hLat.2.2
  have hOpenUp : ∀ X, X ⊆ L.carrier → PRE_TOPC.isOpen L.toTopStruct X →
      WAYBEL_0.isUpper L.toRelStr X := fun X hX hXop => ((hSc X hX).mp hXop).2
  have hlb : YELLOW_0.isLowerBounded L.toRelStr :=
    ⟨YELLOW_0.inf L.carrier L.toRelStr, (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).2.1⟩
  have hComp : COMPTS_1.isCompact L.toTopStruct := by
    have hbot : YELLOW_0.Bottom L.toRelStr ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
    have hCsub := th22 hP.1 hbot hOpenUp
    rw [th10 hlb hP.2.2 hLne] at hCsub
    exact (COMPTS_1.th1 (T := L.toTopStruct)).mpr hCsub
  have hLocComp : WAYBEL_3.isLocallyCompact L.toTopStruct := by
    intro x X hxL hXsub hXop hxX
    obtain ⟨y, hyL, hyX, hyx⟩ := WAYBEL11.th43 hP hCont hSc hxL hXsub hXop hxX
    have hWop : PRE_TOPC.isOpen L.toTopStruct (WAYBEL_3.wayabove L.toRelStr y) :=
      WAYBEL11.th36 hLat hc hCont hSc hyL
    have hWsub : WAYBEL_3.wayabove L.toRelStr y ⊆ WAYBEL_0.uparrowPt L.toRelStr y := fun z hz => by
      have hzL := WAYBEL_3.wayabove_sub L.toRelStr y z hz
      exact (WAYBEL_0.th18 hyL hzL).mpr (WAYBEL_3.th1 hP.1 hP.2.2 hzL ((WAYBEL_3.th8 hzL).mp hz))
    have hWint : WAYBEL_3.wayabove L.toRelStr y ⊆ TOPS_1.Int L.toTopStruct (WAYBEL_0.uparrowPt L.toRelStr y) :=
      TOPS_1.th24 hTop (WAYBEL_3.wayabove_sub L.toRelStr y) hWop hWsub
    refine ⟨WAYBEL_0.uparrowPt L.toRelStr y, uparrowPt_sub L.toRelStr y,
      hWint x ((WAYBEL_3.th8 hxL).mpr hyx),
      WAYBEL11.th42 hyL (hOpenUp X hXsub hXop) hyX,
      th22 hP.1 hyL hOpenUp⟩
  have hSober : YELLOW_8.isSober L.toTopStruct :=
    th31 hEx hLne hTop hLat hc hSc (th30 hEx hLne hTop hLat hc hSc hCont)
  have hBaire : YELLOW_8.isBaire L.toTopStruct :=
    WAYBEL12.th44 hTop hSober hLocComp
  exact ⟨hComp, hLocComp, hSober, hBaire⟩

/-! ## Section 3: Theorem II-1.14 (Th33–Th41) -/

/-- Mizar `WAYBEL14:33` (Theorem II-1.14 (1) → (2)): If L is continuous and X ∈ sigma L,
    then X = union {wayabove x | x ∈ X}. -/
theorem th33 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hP : ORDERS_2.isPoset L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    (hCont : WAYBEL_3.isContinuous L.toRelStr)
    {X : TarskiSet.{u}} (hX : X ∈ WAYBEL11.sigma L.toRelStr) :
    X = TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier)
      (fun U => ∃ x, x ∈ X ∧ U = WAYBEL_3.wayabove L.toRelStr x)) := by
  have hXop : PRE_TOPC.isOpen L.toTopStruct X := (th24 hEx hLne hP hc hSc).mp hX
  have hXsub : X ⊆ L.carrier := mem_bool_iff.mp (L.topology_family X hXop)
  have hXup : WAYBEL_0.isUpper L.toRelStr X := ((hSc X hXsub).mp hXop).2
  apply subset_antisymm
  · intro x hxX
    obtain ⟨y, hyL, hyX, hyx⟩ := WAYBEL11.th43 hP hCont hSc (hXsub x hxX) hXsub hXop hxX
    refine mem_union_iff.mpr ⟨WAYBEL_3.wayabove L.toRelStr y, (WAYBEL_3.th8 (hXsub x hxX)).mpr hyx, ?_⟩
    exact (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (WAYBEL_3.wayabove_sub L.toRelStr y), y, hyX, rfl⟩
  · intro x hx
    rcases mem_union_iff.mp hx with ⟨U, hxU, hUS⟩
    obtain ⟨y, hyX, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUS).2
    have hxL := WAYBEL_3.wayabove_sub L.toRelStr y x hxU
    have hyx : y ≤[L.toRelStr] x := WAYBEL_3.th1 hP.1 hP.2.2 hxL ((WAYBEL_3.th8 hxL).mp hxU)
    exact hXup y x (hXsub y hyX) hxL hyX hyx

/-- Mizar `WAYBEL14:34` (Theorem II-1.14 (2) → (1)): If every X ∈ sigma L is the union of
    wayabove y (y ∈ X), then L is continuous. -/
theorem th34 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hLat : WAYBEL_0.isLATTICE L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    (h2 : ∀ X, X ∈ WAYBEL11.sigma L.toRelStr →
      X = TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun U => ∃ y, y ∈ X ∧ U = WAYBEL_3.wayabove L.toRelStr y))) :
    WAYBEL_3.isContinuous L.toRelStr := by
  have hP := hLat.2.2
  have hlb : YELLOW_0.isLowerBounded L.toRelStr :=
    ⟨YELLOW_0.inf L.carrier L.toRelStr, (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).2.1⟩
  refine ⟨fun x hx => ⟨?_, waybelow_isDirected hLat hx⟩,
    complete_isUpComplete hc hP.2.2, fun x hx => ?_⟩
  · have hbot := (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
    exact fun h0 => not_mem_empty _ (h0 ▸ (WAYBEL_3.th7 hbot).mpr (bottom_waybelow hlb hP.2.2 hx))
  · let y := YELLOW_0.sup (WAYBEL_3.waybelow L.toRelStr x) L.toRelStr
    have hyL : y ∈ L.carrier := (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1
    have hyx : y ≤[L.toRelStr] x := (th9 hc hP.1 hP.2.2 hx).1
    apply Classical.byContradiction; intro hne
    have hnxdy : x ∉ WAYBEL_0.downarrowPt L.toRelStr y := fun h =>
      hne (hP.2.2 x y hx hyL ((WAYBEL_0.th17 hyL hx).mp h) hyx)
    let X := L.carrier \ WAYBEL_0.downarrowPt L.toRelStr y
    have hXop : PRE_TOPC.isOpen L.toTopStruct X := WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc hyL
    have hXsig : X ∈ WAYBEL11.sigma L.toRelStr := (th24 hEx hLne hP hc hSc).mpr hXop
    have hxX : x ∈ X := (XBOOLE_0.def5 _ _ _).mpr ⟨hx, hnxdy⟩
    rcases mem_union_iff.mp ((h2 X hXsig) ▸ hxX) with ⟨U, hxU, hUS⟩
    obtain ⟨z, hzX, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUS).2
    have hzL : z ∈ L.carrier := ((XBOOLE_0.def5 _ _ _).mp hzX).1
    have hzx : z ≪[L.toRelStr] x := (WAYBEL_3.th8 hx).mp hxU
    have hzy : z ≤[L.toRelStr] y :=
      (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).2.1 z hzL ((WAYBEL_3.th7 hzL).mpr hzx)
    exact ((XBOOLE_0.def5 _ _ _).mp hzX).2 ((WAYBEL_0.th17 hyL hzL).mpr hzy)

/-- Mizar `WAYBEL14:35` (Theorem II-1.14 (1) → (3a)): If L is continuous, every x ∈ L has
    a Basis of open filtered neighborhoods. -/
theorem th35 {L : WAYBEL_9.TopRelStr.{u}} (hLat : WAYBEL_0.isLATTICE L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    (hCont : WAYBEL_3.isContinuous L.toRelStr) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    ∃ B, YELLOW_8.isBasisAt L.toTopStruct x B ∧
      ∀ Y, Y ∈ B → PRE_TOPC.isOpen L.toTopStruct Y ∧ WAYBEL_0.isFiltered L.toRelStr Y := by
  let B := AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun F =>
    PRE_TOPC.isOpen L.toTopStruct F ∧ WAYBEL_0.isFiltered L.toRelStr F ∧ x ∈ F)
  refine ⟨B, ⟨fun F hF => ((AXIOMS.sep_iff _ _ F).mp hF).1,
    fun F hF => ((AXIOMS.sep_iff _ _ F).mp hF).2.1, ?_, ?_⟩,
    fun F hF => ⟨((AXIOMS.sep_iff _ _ F).mp hF).2.1, ((AXIOMS.sep_iff _ _ F).mp hF).2.2.1⟩⟩
  · by_cases hBe : B = ∅
    · rw [hBe, SETFAM_1.def9_empty L.carrier]; exact hx
    · rw [SETFAM_1.def9 hBe]
      exact (SETFAM_1.def1 hBe).mpr fun F hF => ((AXIOMS.sep_iff _ _ F).mp hF).2.2.2
  · intro V hVsub hVop hxV
    have hP := hLat.2.2
    have hlb : YELLOW_0.isLowerBounded L.toRelStr :=
      ⟨YELLOW_0.inf L.carrier L.toRelStr, (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).1,
        (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).2.1⟩
    have hub : YELLOW_0.isUpperBounded L.toRelStr :=
      ⟨YELLOW_0.sup L.carrier L.toRelStr, (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 L.carrier).1).1,
        (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 L.carrier).1).2.1⟩
    have htop : YELLOW_0.Top L.toRelStr ∈ L.carrier := (YELLOW_0.def10 (YELLOW_0.th43 hub hP.2.2).1).1
    have hVup : WAYBEL_0.isUpper L.toRelStr V := ((hSc V hVsub).mp hVop).2
    have hVOpen : WAYBEL_6.isOpen L.toRelStr V := fun z _ hz => by
      obtain ⟨w, hwV, hwz⟩ := (WAYBEL11.th46 hP hc hCont hSc hVsub hVup).mp hVop z hz
      exact ⟨w, hVsub w hwV, hwV, hwz⟩
    let T1 := TARSKI.singleton (YELLOW_0.Top L.toRelStr)
    have hT1sub : T1 ⊆ L.carrier := fun z hz => (TARSKI.def1 _ z).mp hz ▸ htop
    have hT1ne : T1 ≠ ∅ := fun h0 => not_mem_empty (YELLOW_0.Top L.toRelStr) (h0 ▸ (show YELLOW_0.Top L.toRelStr ∈ T1 from (TARSKI.def1 _ _).mpr rfl))
    have hT1filt : WAYBEL_0.isFilter L.toRelStr T1 :=
      ⟨hT1sub, hT1ne,
       fun a b ha hb haT hab => (TARSKI.def1 _ b).mpr (hP.2.2 b _ hb htop (YELLOW_0.th45 hub hP.2.2 hb) ((TARSKI.def1 _ a).mp haT ▸ hab)),
       fun a b _ _ haT hbT => ⟨YELLOW_0.Top L.toRelStr, htop, (TARSKI.def1 _ _).mpr rfl,
         ((TARSKI.def1 _ a).mp haT).symm ▸ hP.1 _ htop, ((TARSKI.def1 _ b).mp hbT).symm ▸ hP.1 _ htop⟩⟩
    have hVT1 : YELLOW_4.subsetMeet L.toRelStr V T1 ⊆ V := fun z hz => by
      obtain ⟨a, b, ha, hb, haV, hbT, rfl⟩ := (YELLOW_4.mem_subsetMeet_iff hLat.1).mp hz
      have hbeq : b = YELLOW_0.Top L.toRelStr := (TARSKI.def1 _ b).mp hbT
      have hmeq : LATTICE3.posetMeet L.toRelStr a b = a := by
        have hm := LATTICE3.posetMeet_spec hLat.1 ha hb
        exact hP.2.2 _ a hm.1 ha hm.2.1 (hm.2.2.2 a ha (hP.1 a ha) (hbeq ▸ YELLOW_0.th45 hub hP.2.2 ha))
      rwa [hmeq]
    have hGen : WAYBEL12.isGeneratorSet L.toRelStr T1 T1 :=
      ⟨hT1sub, subset_antisymm
        (fun z hz => by
          have hzEq := (TARSKI.def1 _ z).mp hz
          rw [hzEq]
          have hmem : YELLOW_0.Top L.toRelStr ∈ WAYBEL_0.fininfs L.toRelStr T1 :=
            WAYBEL_0.mem_fininfs_iff.mpr ⟨T1, FINSET_1.singleton_isFinite _, fun _ h => h,
              (YELLOW_0.th38 hP.1 hP.2.2 htop).2, (YELLOW_0.th39 hP.1 hP.2.2 htop).2.symm⟩
          exact (WAYBEL_0.th16 hP.1 (WAYBEL_0.fininfs_sub L.toRelStr T1)).2 _ hmem)
        (fun z hz => by
          have hzL : z ∈ L.carrier := ((AXIOMS.sep_iff _ _ z).mp hz).1
          obtain ⟨y, hyL, hle, hyF⟩ := (WAYBEL_0.def16 hzL).mp hz
          obtain ⟨Z, _, hZT1, hexZ, rfl⟩ := WAYBEL_0.mem_fininfs_iff.mp hyF
          have hI := YELLOW_0.def10 hexZ
          have htop_le_y : YELLOW_0.Top L.toRelStr ≤[L.toRelStr] YELLOW_0.inf Z L.toRelStr :=
            hI.2.2.1 _ htop (fun w _ hwZ => ((TARSKI.def1 _ w).mp (hZT1 w hwZ)).symm ▸ hP.1 _ htop)
          exact (TARSKI.def1 _ z).mpr (hP.2.2 z _ hzL htop (YELLOW_0.th45 hub hP.2.2 hzL)
            (hP.2.1 _ _ z htop hyL hzL htop_le_y hle)))⟩
    have hT1count : CARD_3.isCountable T1 := FINSET_1.singleton_isFinite _ |> fun hfin =>
      CARD_3.finite_isCountable hfin
    obtain ⟨O, hOfilt, hOOpen, hOV, hxO, _⟩ :=
      WAYBEL12.th33 hLat hlb hCont hVsub hVOpen hVup hT1filt hVT1 hxV ⟨T1, hGen, hT1ne, hT1count⟩
    have hOop : PRE_TOPC.isOpen L.toTopStruct O :=
      WAYBEL11.th41 hP hc hSc hOfilt.1 hOfilt.2.2.1 (fun a ha => by
        obtain ⟨b, _, hbO, hba⟩ := hOOpen a (hOfilt.1 a ha) ha; exact ⟨b, hbO, hba⟩)
    exact ⟨O, (AXIOMS.sep_iff _ _ O).mpr ⟨mem_bool_iff.mpr hOfilt.1, hOop, hOfilt.2.2.2, hxO⟩, hOV⟩

/-- Mizar `WAYBEL14:36` (Theorem II-1.14 (1) → (3b)): If L is continuous, InclPoset (sigma L) is continuous. -/
theorem th36 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L) (hCont : WAYBEL_3.isContinuous L.toRelStr) :
    WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) := by
  have hP := hLat.2.2
  have hsig := th23 hEx hLne hP hc hSc
  rw [hsig]
  let IP := YELLOW_1.InclPoset L.topology
  have ⟨_, hIPlat, hIPc⟩ := topology_complete_LATTICE hTop
  have hIP_lb : YELLOW_0.isLowerBounded IP :=
    ⟨YELLOW_0.inf IP.carrier IP, (YELLOW_0.def10 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 IP.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 IP.carrier).2).2.1⟩
  refine ⟨fun V hV => ⟨?_, waybelow_isDirected hIPlat hV⟩,
    complete_isUpComplete hIPc hIPlat.2.2.2.2, fun V hV => ?_⟩
  · have hbot := (YELLOW_0.def9 (YELLOW_0.th42 hIP_lb hIPlat.2.2.2.2).1).1
    exact fun h0 => not_mem_empty _ (h0 ▸ (WAYBEL_3.th7 hbot).mpr
      (bottom_waybelow hIP_lb hIPlat.2.2.2.2 hV))
  · have hsupW : YELLOW_0.sup (WAYBEL_3.waybelow IP V) IP = TARSKI.union (WAYBEL_3.waybelow IP V) :=
      sup_top_eq_union hTop hLne (WAYBEL_3.waybelow_sub IP V)
    rw [hsupW]
    have hV33 := th33 hEx hLne hP hc hSc hCont ((th24 hEx hLne hP hc hSc).mpr hV)
    apply subset_antisymm
    · intro x hxV
      rcases mem_union_iff.mp (hV33 ▸ hxV) with ⟨U, hxU, hUS⟩
      obtain ⟨y, hyV, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hUS).2
      have hyL : y ∈ L.carrier := mem_bool_iff.mp (L.topology_family V hV) y hyV
      have hUop : PRE_TOPC.isOpen L.toTopStruct (WAYBEL_3.wayabove L.toRelStr y) :=
        WAYBEL11.th36 hLat hc hCont hSc hyL
      have hUmem : WAYBEL_3.wayabove L.toRelStr y ∈ IP.carrier := hUop
      have hUwb : WAYBEL_3.wayabove L.toRelStr y ≪[IP] V := by
        intro D hDsub hDne hDdir hle
        have hVsubD : V ⊆ TARSKI.union D := by
          have h1 := (incl_le_iff hV (YELLOW_0.def9 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 D).1).1).mp hle
          rwa [sup_top_eq_union hTop hLne hDsub] at h1
        rcases mem_union_iff.mp (hVsubD y hyV) with ⟨DD, hyDD, hDD⟩
        have hDDmem : DD ∈ IP.carrier := hDsub DD hDD
        have hDDop : PRE_TOPC.isOpen L.toTopStruct DD := hDDmem
        have hDDsub : DD ⊆ L.carrier := mem_bool_iff.mp (L.topology_family DD hDDop)
        have hDDup : WAYBEL_0.isUpper L.toRelStr DD := ((hSc DD hDDsub).mp hDDop).2
        have hsub : WAYBEL_3.wayabove L.toRelStr y ⊆ DD := fun z hz => by
          have hzL := WAYBEL_3.wayabove_sub L.toRelStr y z hz
          exact WAYBEL11.th42 hyL hDDup hyDD z
            ((WAYBEL_0.th18 hyL hzL).mpr (WAYBEL_3.th1 hP.1 hP.2.2 hzL ((WAYBEL_3.th8 hzL).mp hz)))
        exact ⟨DD, hDDmem, hDD, (incl_le_iff hUmem hDDmem).mpr hsub⟩
      exact mem_union_iff.mpr ⟨WAYBEL_3.wayabove L.toRelStr y, hxU, (WAYBEL_3.th7 hUmem).mpr hUwb⟩
    · intro x hx
      rcases mem_union_iff.mp hx with ⟨X, hxX, hXW⟩
      have hXmem := WAYBEL_3.waybelow_sub IP V X hXW
      have hXle := WAYBEL_3.th1 hIPlat.2.2.1 hIPlat.2.2.2.2 hV ((WAYBEL_3.th7 hXmem).mp hXW)
      exact (incl_le_iff hXmem hV).mp hXle x hxX

/-- Mizar `WAYBEL14:37` (Theorem II-1.14 (3) → (4)): If every x has a Basis of open filtered
    sets and InclPoset (sigma L) is continuous, then x = sup {inf X | x ∈ X ∧ X ∈ sigma L}. -/
theorem th37 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hP : ORDERS_2.isPoset L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    (h3a : ∀ x, x ∈ L.carrier → ∃ B, YELLOW_8.isBasisAt L.toTopStruct x B ∧
      ∀ Y, Y ∈ B → PRE_TOPC.isOpen L.toTopStruct Y ∧ WAYBEL_0.isFiltered L.toRelStr Y)
    (h3b : WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)))
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    x = YELLOW_0.sup (AXIOMS.sep L.carrier
      (fun y => ∃ X, x ∈ X ∧ X ∈ WAYBEL11.sigma L.toRelStr ∧ y = YELLOW_0.inf X L.toRelStr)) L.toRelStr := by
  have hsig := th23 hEx hLne hP hc hSc
  let IP := YELLOW_1.InclPoset L.topology
  have ⟨_, hIPlat, hIPc⟩ := topology_complete_LATTICE hTop
  have hIPcont : WAYBEL_3.isContinuous IP := by change WAYBEL_3.isContinuous (YELLOW_1.InclPoset L.topology); rwa [← hsig]
  let S := AXIOMS.sep L.carrier
    (fun y => ∃ X, x ∈ X ∧ X ∈ WAYBEL11.sigma L.toRelStr ∧ y = YELLOW_0.inf X L.toRelStr)
  let s := YELLOW_0.sup S L.toRelStr
  have hS := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 S).1
  have hsx : s ≤[L.toRelStr] x := by
    apply hS.2.2.1 x hx
    intro y _ hyS
    obtain ⟨X, hxX, _, rfl⟩ := ((AXIOMS.sep_iff _ _ y).mp hyS).2
    exact (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 X).2).2.1 x hx hxX
  apply Classical.byContradiction; intro hne
  have hnxds : x ∉ WAYBEL_0.downarrowPt L.toRelStr s := fun h =>
    hne (hP.2.2 x s hx hS.1 ((WAYBEL_0.th17 hS.1 hx).mp h) hsx)
  let U := L.carrier \ WAYBEL_0.downarrowPt L.toRelStr s
  have hUop : PRE_TOPC.isOpen L.toTopStruct U := WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc hS.1
  have hUmem : U ∈ IP.carrier := hUop
  have hxU : x ∈ U := (XBOOLE_0.def5 _ _ _).mpr ⟨hx, hnxds⟩
  have hUeq : U = TARSKI.union (WAYBEL_3.waybelow IP U) := by
    rw [← sup_top_eq_union hTop hLne (WAYBEL_3.waybelow_sub IP U)]
    exact hIPcont.2.2 U hUmem
  rcases mem_union_iff.mp (hUeq ▸ hxU) with ⟨W, hxW, hWW⟩
  have hWmem : W ∈ IP.carrier := WAYBEL_3.waybelow_sub IP U W hWW
  have hWop : PRE_TOPC.isOpen L.toTopStruct W := hWmem
  have hWsub : W ⊆ L.carrier := mem_bool_iff.mp (L.topology_family W hWop)
  obtain ⟨B, hB, hBfilt⟩ := h3a x hx
  obtain ⟨Y, hYB, hYW⟩ := YELLOW_8.th13 hB hWsub hxW hWop
  have ⟨hYop, hYfilt⟩ := hBfilt Y hYB
  have hxY : x ∈ Y := (YELLOW_8.th12 hB hYB).2
  have hYsub : Y ⊆ L.carrier := mem_bool_iff.mp (L.topology_family Y hYop)
  have hYmem : Y ∈ IP.carrier := hYop
  have hYwb : Y ≪[IP] U := WAYBEL_3.th2 hIPlat.2.2.2.1 hYmem hWmem hUmem hUmem
    ((incl_le_iff hYmem hWmem).mpr hYW) ((WAYBEL_3.th7 hWmem).mp hWW) (hIPlat.2.2.1 U hUmem)
  let D := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun Z => ∃ y, y ∈ Y ∧ Z = L.carrier \ WAYBEL_0.downarrowPt L.toRelStr y)
  have hDsub : D ⊆ IP.carrier := fun Z hZ => by
    obtain ⟨y, hyY, rfl⟩ := ((AXIOMS.sep_iff _ _ Z).mp hZ).2
    exact WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc (hYsub y hyY)
  have hDne : D ≠ ∅ := fun h0 => not_mem_empty (L.carrier \ WAYBEL_0.downarrowPt L.toRelStr x)
    (h0 ▸ (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1), x, hxY, rfl⟩)
  have hDdir : WAYBEL_0.isDirected IP D := by
    have := th25 hEx hLne hP hc hSc hYsub hYfilt rfl
    rwa [hsig] at this
  have hinfY_mem : YELLOW_0.inf Y L.toRelStr ∈ S :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨(YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 Y).2).1,
      Y, hxY, (th24 hEx hLne hP hc hSc).mpr hYop, rfl⟩
  have hinfY_le_s : YELLOW_0.inf Y L.toRelStr ≤[L.toRelStr] s :=
    hS.2.1 _ (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 Y).2).1 hinfY_mem
  have hUsubD : U ⊆ TARSKI.union D := by
    intro z hzU
    rcases (XBOOLE_0.def5 _ _ _).mp hzU with ⟨hzL, hzns⟩
    have hnotInf : ¬ z ≤[L.toRelStr] YELLOW_0.inf Y L.toRelStr := fun h =>
      hzns ((WAYBEL_0.th17 hS.1 hzL).mpr
        (hP.2.1 z _ s hzL (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 Y).2).1 hS.1 h hinfY_le_s))
    have hexY : ∃ y, y ∈ Y ∧ ¬ z ≤[L.toRelStr] y := by
      apply Classical.byContradiction; intro hall
      apply hnotInf
      apply (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 Y).2).2.2.1 z hzL
      intro y _ hyY
      exact Classical.byContradiction fun h => hall ⟨y, hyY, h⟩
    obtain ⟨y, hyY, hzny⟩ := hexY
    refine mem_union_iff.mpr ⟨L.carrier \ WAYBEL_0.downarrowPt L.toRelStr y,
      (XBOOLE_0.def5 _ _ _).mpr ⟨hzL, fun h => hzny ((WAYBEL_0.th17 (hYsub y hyY) hzL).mp h)⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1), y, hyY, rfl⟩⟩
  have hUleD : U ≤[IP] YELLOW_0.sup D IP := by
    have hSD := YELLOW_0.def9 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 D).1
    refine (incl_le_iff hUmem hSD.1).mpr ?_
    rw [sup_top_eq_union hTop hLne hDsub]; exact hUsubD
  obtain ⟨Z, hZmem, hZD, hYZ⟩ := hYwb D hDsub hDne hDdir hUleD
  obtain ⟨y, hyY, rfl⟩ := ((AXIOMS.sep_iff _ _ Z).mp hZD).2
  have hyZ : y ∈ L.carrier \ WAYBEL_0.downarrowPt L.toRelStr y :=
    (incl_le_iff hYmem hZmem).mp hYZ y hyY
  exact ((XBOOLE_0.def5 _ _ _).mp hyZ).2 ((WAYBEL_0.th17 (hYsub y hyY) (hYsub y hyY)).mpr (hP.1 y (hYsub y hyY)))

/-- Mizar `WAYBEL14:38` (Theorem II-1.14 (4) → (1)): If every x = sup {inf X | x ∈ X ∧ X ∈ sigma L},
    then L is continuous. -/
theorem th38 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hLat : WAYBEL_0.isLATTICE L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    (h4 : ∀ x, x ∈ L.carrier →
      x = YELLOW_0.sup (AXIOMS.sep L.carrier
        (fun y => ∃ X, x ∈ X ∧ X ∈ WAYBEL11.sigma L.toRelStr ∧ y = YELLOW_0.inf X L.toRelStr)) L.toRelStr) :
    WAYBEL_3.isContinuous L.toRelStr := by
  have hP := hLat.2.2
  have hlb : YELLOW_0.isLowerBounded L.toRelStr :=
    ⟨YELLOW_0.inf L.carrier L.toRelStr, (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).2.1⟩
  refine ⟨fun x hx => ⟨?_, waybelow_isDirected hLat hx⟩,
    complete_isUpComplete hc hP.2.2, fun x hx => ?_⟩
  · have hbot := (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
    exact fun h0 => not_mem_empty _ (h0 ▸ (WAYBEL_3.th7 hbot).mpr (bottom_waybelow hlb hP.2.2 hx))
  · let S := AXIOMS.sep L.carrier
      (fun y => ∃ X, x ∈ X ∧ X ∈ WAYBEL11.sigma L.toRelStr ∧ y = YELLOW_0.inf X L.toRelStr)
    have hSsubW : S ⊆ WAYBEL_3.waybelow L.toRelStr x := fun y hy => by
      obtain ⟨hyL, X, hxX, hXsig, rfl⟩ := (AXIOMS.sep_iff _ _ y).mp hy
      have hXop := (th24 hEx hLne hP hc hSc).mp hXsig
      have hXsub := mem_bool_iff.mp (L.topology_family X hXop)
      exact (WAYBEL_3.th7 hyL).mpr (th26 hP hc hSc hXsub hXop hxX)
    have hle1 : x ≤[L.toRelStr] YELLOW_0.sup (WAYBEL_3.waybelow L.toRelStr x) L.toRelStr := by
      have hsub := YELLOW_0.th34 hSsubW (YELLOW_0.th17 hc hP.2.2 S).1 (YELLOW_0.th17 hc hP.2.2 (WAYBEL_3.waybelow L.toRelStr x)).1
      exact (h4 x hx).symm ▸ hsub
    have hle2 := (th9 hc hP.1 hP.2.2 hx).1
    exact hP.2.2 x _ hx (YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 _).1).1 hle1 hle2

/-- Mizar `WAYBEL14:39` (Theorem II-1.14 (3a) ↔ (5)): Every point has a Basis of open filtered sets
    iff every open set in InclPoset (sigma L) is a sup of co-prime elements. -/
theorem th39 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hP : ORDERS_2.isPoset L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L) :
    (∀ x, x ∈ L.carrier → ∃ B, YELLOW_8.isBasisAt L.toTopStruct x B ∧
      ∀ Y, Y ∈ B → PRE_TOPC.isOpen L.toTopStruct Y ∧ WAYBEL_0.isFiltered L.toRelStr Y) ↔
    (∀ V, V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier →
      ∃ VV, VV ⊆ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier ∧
        V = YELLOW_0.sup VV (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) ∧
        ∀ W, W ∈ VV → WAYBEL_6.isCoPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) W) := by
  have hsig := th23 hEx hLne hP hc hSc
  constructor
  · intro hloc V hV
    have hVop : PRE_TOPC.isOpen L.toTopStruct V := (th24 hEx hLne hP hc hSc).mp hV
    have hVsub : V ⊆ L.carrier := mem_bool_iff.mp (L.topology_family V hVop)
    let VV := AXIOMS.sep (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier
      (fun W => W ⊆ V ∧ WAYBEL_0.isFiltered L.toRelStr W)
    have hVVsub : VV ⊆ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier :=
      fun _ h => ((AXIOMS.sep_iff _ _ _).mp h).1
    refine ⟨VV, hVVsub, ?_, fun W hW => ?_⟩
    · have hVVsub' : VV ⊆ (YELLOW_1.InclPoset L.topology).carrier := fun W hW => (th24 hEx hLne hP hc hSc).mp (hVVsub W hW)
      rw [hsig, sup_top_eq_union hTop hLne hVVsub']
      apply subset_antisymm
      · intro x hxV
        obtain ⟨B, hB, hBfilt⟩ := hloc x (hVsub x hxV)
        obtain ⟨W, hWB, hWV⟩ := YELLOW_8.th13 hB hVsub hxV hVop
        have ⟨hWop, hWfilt⟩ := hBfilt W hWB
        have hxW := (YELLOW_8.th12 hB hWB).2
        have hWmem : W ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier :=
          (th24 hEx hLne hP hc hSc).mpr hWop
        exact mem_union_iff.mpr ⟨W, hxW, (AXIOMS.sep_iff _ _ W).mpr ⟨hWmem, hWV, hWfilt⟩⟩
      · intro x hx
        rcases mem_union_iff.mp hx with ⟨W, hxW, hWVV⟩
        exact ((AXIOMS.sep_iff _ _ W).mp hWVV).2.1 x hxW
    · have hWmem := hVVsub W hW
      have hWop : PRE_TOPC.isOpen L.toTopStruct W := (th24 hEx hLne hP hc hSc).mp hWmem
      have hWup := ((hSc W (mem_bool_iff.mp (L.topology_family W hWop))).mp hWop).2
      exact (th27 hEx hLne hTop hP hc hSc hWmem).mpr ⟨((AXIOMS.sep_iff _ _ W).mp hW).2.2, hWup⟩
  · intro hcp x hx
    let B := AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun W =>
      PRE_TOPC.isOpen L.toTopStruct W ∧ WAYBEL_0.isFiltered L.toRelStr W ∧ x ∈ W)
    refine ⟨B, ⟨fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).1,
      fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.1, ?_, ?_⟩,
      fun W hW => ⟨((AXIOMS.sep_iff _ _ W).mp hW).2.1, ((AXIOMS.sep_iff _ _ W).mp hW).2.2.1⟩⟩
    · by_cases hBe : B = ∅
      · rw [hBe, SETFAM_1.def9_empty L.carrier]; exact hx
      · rw [SETFAM_1.def9 hBe]
        exact (SETFAM_1.def1 hBe).mpr fun W hW => ((AXIOMS.sep_iff _ _ W).mp hW).2.2.2
    · intro V hVsub hVop hxV
      have hVmem : V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier :=
        (th24 hEx hLne hP hc hSc).mpr hVop
      obtain ⟨VV, hVVsub, hVeq, hVVcp⟩ := hcp V hVmem
      have hVVsub' : VV ⊆ (YELLOW_1.InclPoset L.topology).carrier := fun W hW => (th24 hEx hLne hP hc hSc).mp (hVVsub W hW)
      have hVun : V = TARSKI.union VV := by
        rw [hVeq, hsig]; exact sup_top_eq_union hTop hLne hVVsub'
      rcases mem_union_iff.mp (hVun ▸ hxV) with ⟨W, hxW, hWVV⟩
      have hWmem := hVVsub W hWVV
      have hWop : PRE_TOPC.isOpen L.toTopStruct W := (th24 hEx hLne hP hc hSc).mp hWmem
      have hWsub : W ⊆ L.carrier := mem_bool_iff.mp (L.topology_family W hWop)
      have hWfilt : WAYBEL_0.isFiltered L.toRelStr W :=
        ((th27 hEx hLne hTop hP hc hSc hWmem).mp (hVVcp W hWVV)).1
      refine ⟨W, (AXIOMS.sep_iff _ _ W).mpr ⟨mem_bool_iff.mpr hWsub, hWop, hWfilt, hxW⟩,
        fun z hz => hVun.symm ▸ mem_union_iff.mpr ⟨W, hz, hWVV⟩⟩

/-- Mizar `WAYBEL14:40` (Theorem II-1.14 (5) ↔ (6)): InclPoset (sigma L) is continuous and
    every element is a sup of co-primes iff InclPoset (sigma L) is completely distributive. -/
theorem th40 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hP : ORDERS_2.isPoset L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L) :
    ((∀ V, V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier →
      ∃ VV, VV ⊆ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier ∧
        V = YELLOW_0.sup VV (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) ∧
        ∀ W, W ∈ VV → WAYBEL_6.isCoPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) W) ∧
      WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr))) ↔
    WAYBEL_5.isCompletelyDistributive (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) := by
  rw [th23 hEx hLne hP hc hSc]
  have ⟨hIPne, hIPlat, hIPc⟩ := topology_complete_LATTICE hTop
  have hne : ¬ STRUCT_0.isEmpty (YELLOW_1.InclPoset L.topology).toOneSorted := by
    intro he; unfold STRUCT_0.isEmpty at he; exact hIPne he
  rw [WAYBEL_6.th38 hne hIPlat hIPc, and_comm]

/-- Mizar `WAYBEL14:41` (Theorem II-1.14 (6) ↔ (7)): InclPoset (sigma L) is completely distributive
    iff both InclPoset (sigma L) and its opposite are continuous. -/
theorem th41 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hP : ORDERS_2.isPoset L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L) :
    WAYBEL_5.isCompletelyDistributive (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) ↔
      WAYBEL_3.isContinuous (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) ∧
        WAYBEL_3.isContinuous (YELLOW_7.opp (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr))) := by
  rw [th23 hEx hLne hP hc hSc]
  have ⟨hIPne, hIPlat, hIPc⟩ := topology_complete_LATTICE hTop
  have hne : ¬ STRUCT_0.isEmpty (YELLOW_1.InclPoset L.topology).toOneSorted := by
    intro he; unfold STRUCT_0.isEmpty at he; exact hIPne he
  have hdist := InclPoset_topology_isDistributive hTop
  rw [WAYBEL_6.th39 hne hIPlat hIPc]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hdist, h1, h2⟩⟩

/-! ## Section 4: Corollary II-1.15 — Algebraic Lattices (Th42–Th45) -/

/-- Mizar `WAYBEL14:42` (Corollary II-1.15 (1) → (2)): If L is algebraic, then
    {uparrow k | k ∈ CompactSublatt L} is a Basis of L. -/
theorem th42 {L : WAYBEL_9.TopRelStr.{u}} (hLat : WAYBEL_0.isLATTICE L.toRelStr)
    (hc : LATTICE3.isCompletePoset L.toRelStr) (hSc : WAYBEL11.isScott L)
    (hAlg : WAYBEL_8.isAlgebraic L.toRelStr) :
    CANTOR_1.isBasis L.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun U => ∃ k, k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier ∧
          U = WAYBEL_0.uparrowPt L.toRelStr k)) := by
  have hP := hLat.2.2
  let B := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun U => ∃ k, k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier ∧ U = WAYBEL_0.uparrowPt L.toRelStr k)
  have hBtop : B ⊆ L.topology := fun U hU => by
    obtain ⟨k, hk, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    have ⟨hkL, hkComp⟩ := WAYBEL_8.mem_CompactSublatt.mp hk
    have hOpen : WAYBEL_6.isOpen L.toRelStr (WAYBEL_0.uparrowPt L.toRelStr k) :=
      (WAYBEL_8.th2 hP hc hkL).mpr hkComp
    exact WAYBEL11.th41 hP hc hSc (uparrowPt_sub L.toRelStr k)
      (fun a b ha hb haU hab => (WAYBEL_0.th18 hkL hb).mpr (hP.2.1 k a b hkL ha hb ((WAYBEL_0.th18 hkL ha).mp haU) hab))
      (fun a ha => by obtain ⟨b, hbL, hbU, hba⟩ := hOpen a (uparrowPt_sub L.toRelStr k a ha) ha; exact ⟨b, hbU, hba⟩)
  apply YELLOW_8.th14 hBtop
  intro x hx
  let Bx := AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun U => U ∈ B ∧ x ∈ U)
  refine ⟨Bx, ⟨fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1,
    fun U hU => hBtop U ((AXIOMS.sep_iff _ _ U).mp hU).2.1, ?_, ?_⟩,
    fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).2.1⟩
  · by_cases hBxe : Bx = ∅
    · rw [hBxe, SETFAM_1.def9_empty L.carrier]; exact hx
    · rw [SETFAM_1.def9 hBxe]
      exact (SETFAM_1.def1 hBxe).mpr fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).2.2
  · intro S hSsub hSop hxS
    have ⟨hSinacc, hSup⟩ := (hSc S hSsub).mp hSop
    have hCdir := compactbelow_isDirected hP hLat.2.1 hx
    have hCne : WAYBEL_8.compactbelow L.toRelStr x ≠ ∅ := (hAlg.1 x hx).1
    have hCsub : WAYBEL_8.compactbelow L.toRelStr x ⊆ L.carrier :=
      fun _ h => downarrowPt_sub L.toRelStr x _ ((XBOOLE_0.def4 _ _ _).mp ((WAYBEL_8.th5 (L := L.toRelStr) hx).symm ▸ h)).1
    have hsupC : YELLOW_0.sup (WAYBEL_8.compactbelow L.toRelStr x) L.toRelStr = x :=
      (hAlg.2.2 x hx).symm
    obtain ⟨k, hkC, hkS⟩ := (XBOOLE_0.th3 _ S).mp (hSinacc _ hCsub hCne hCdir (hsupC.symm ▸ hxS))
    have hkL := hCsub k hkC
    have ⟨hkx, hkComp⟩ := (WAYBEL_8.th4 hkL).mp hkC
    have hkMem : k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier :=
      WAYBEL_8.mem_CompactSublatt.mpr ⟨hkL, hkComp⟩
    have hUkB : WAYBEL_0.uparrowPt L.toRelStr k ∈ B :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (uparrowPt_sub L.toRelStr k), k, hkMem, rfl⟩
    have hxUk : x ∈ WAYBEL_0.uparrowPt L.toRelStr k := (WAYBEL_0.th18 hkL hx).mpr hkx
    exact ⟨WAYBEL_0.uparrowPt L.toRelStr k,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (uparrowPt_sub L.toRelStr k), hUkB, hxUk⟩,
      WAYBEL11.th42 hkL hSup hkS⟩

/-- Mizar `WAYBEL14:43` (Corollary II-1.15 (2) → (3)): If {uparrow k | k ∈ CompactSublatt L} is a Basis
    of L, then InclPoset (sigma L) is algebraic and every element is a sup of co-primes. -/
theorem th43 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hP : ORDERS_2.isPoset L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    (hBasis : CANTOR_1.isBasis L.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun U => ∃ k, k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier ∧
          U = WAYBEL_0.uparrowPt L.toRelStr k))) :
    WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) ∧
      (∀ V, V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier →
        ∃ VV, VV ⊆ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier ∧
          V = YELLOW_0.sup VV (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) ∧
          ∀ W, W ∈ VV → WAYBEL_6.isCoPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) W) := by
  have hsig := th23 hEx hLne hP hc hSc
  rw [hsig]
  let IP := YELLOW_1.InclPoset L.topology
  have ⟨hIPne, hIPlat, hIPc⟩ := topology_complete_LATTICE hTop
  let B := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun U => ∃ k, k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier ∧ U = WAYBEL_0.uparrowPt L.toRelStr k)
  have hB_compact : ∀ U, U ∈ B → WAYBEL_3.isCompact IP U := by
    intro U hU
    obtain ⟨k, hk, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    have ⟨hkL, _⟩ := WAYBEL_8.mem_CompactSublatt.mp hk
    have hUmem : WAYBEL_0.uparrowPt L.toRelStr k ∈ IP.carrier := hBasis.2.1 _ hU
    intro D hDsub hDne hDdir hle
    have hsubD : WAYBEL_0.uparrowPt L.toRelStr k ⊆ TARSKI.union D := by
      have h1 := (incl_le_iff hUmem (YELLOW_0.def9 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 D).1).1).mp hle
      rwa [sup_top_eq_union hTop hLne hDsub] at h1
    rcases mem_union_iff.mp (hsubD k ((WAYBEL_0.th18 hkL hkL).mpr (hP.1 k hkL))) with ⟨DD, hkDD, hDD⟩
    have hDDmem := hDsub DD hDD
    have hDDop : PRE_TOPC.isOpen L.toTopStruct DD := hDDmem
    have hDDsub := mem_bool_iff.mp (L.topology_family DD hDDop)
    have hDDup := ((hSc DD hDDsub).mp hDDop).2
    exact ⟨DD, hDDmem, hDD, (incl_le_iff hUmem hDDmem).mpr (WAYBEL11.th42 hkL hDDup hkDD)⟩
  have hB_coprime : ∀ U, U ∈ B → WAYBEL_6.isCoPrime IP U := by
    intro U hU
    obtain ⟨k, hk, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    have ⟨hkL, _⟩ := WAYBEL_8.mem_CompactSublatt.mp hk
    have hUmem : WAYBEL_0.uparrowPt L.toRelStr k ∈ IP.carrier := hBasis.2.1 _ hU
    have hUfilt : WAYBEL_0.isFiltered L.toRelStr (WAYBEL_0.uparrowPt L.toRelStr k) :=
      fun a b ha hb haU hbU => ⟨k, hkL, (WAYBEL_0.th18 hkL hkL).mpr (hP.1 k hkL),
        (WAYBEL_0.th18 hkL ha).mp haU, (WAYBEL_0.th18 hkL hb).mp hbU⟩
    have hUup : WAYBEL_0.isUpper L.toRelStr (WAYBEL_0.uparrowPt L.toRelStr k) :=
      fun a b ha hb haU hab => (WAYBEL_0.th18 hkL hb).mpr (hP.2.1 k a b hkL ha hb ((WAYBEL_0.th18 hkL ha).mp haU) hab)
    have := (th27 hEx hLne hTop hP hc hSc ((th24 hEx hLne hP hc hSc).mpr hUmem)).mpr ⟨hUfilt, hUup⟩
    rwa [hsig] at this
  have hIP_lb : YELLOW_0.isLowerBounded IP :=
    ⟨YELLOW_0.inf IP.carrier IP, (YELLOW_0.def10 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 IP.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 IP.carrier).2).2.1⟩
  constructor
  · refine ⟨fun V hV => ⟨?_, compactbelow_isDirected hIPlat.2.2 hIPlat.2.1 hV⟩,
      complete_isUpComplete hIPc hIPlat.2.2.2.2, fun V hV => ?_⟩
    · have hbot := (YELLOW_0.def9 (YELLOW_0.th42 hIP_lb hIPlat.2.2.2.2).1).1
      exact fun h0 => not_mem_empty _ (h0 ▸ (WAYBEL_8.th4 hbot).mpr
        ⟨YELLOW_0.th44 hIP_lb hIPlat.2.2.2.2 hV, bottom_waybelow hIP_lb hIPlat.2.2.2.2 hbot⟩)
    · have hVop : PRE_TOPC.isOpen L.toTopStruct V := hV
      obtain ⟨Y, _, hYB, hVeq⟩ := (CANTOR_1.def1 hBasis.1).mp (hBasis.2.2 V hVop)
      have hYsubC : Y ⊆ WAYBEL_8.compactbelow IP V := fun U hUY => by
        have hUB := hYB U hUY
        have hUmem : U ∈ IP.carrier := hBasis.2.1 U hUB
        refine (WAYBEL_8.th4 hUmem).mpr ⟨(incl_le_iff hUmem hV).mpr ?_, hB_compact U hUB⟩
        intro z hz; rw [hVeq]; exact mem_union_iff.mpr ⟨U, hz, hUY⟩
      have hCsub : WAYBEL_8.compactbelow IP V ⊆ IP.carrier :=
        fun _ h => downarrowPt_sub IP V _ ((XBOOLE_0.def4 _ _ _).mp ((WAYBEL_8.th5 hV).symm ▸ h)).1
      rw [sup_top_eq_union hTop hLne hCsub]
      apply subset_antisymm
      · intro z hz
        rcases mem_union_iff.mp (hVeq ▸ hz) with ⟨U, hzU, hUY⟩
        exact mem_union_iff.mpr ⟨U, hzU, hYsubC U hUY⟩
      · intro z hz
        rcases mem_union_iff.mp hz with ⟨U, hzU, hUC⟩
        have hUmem := hCsub U hUC
        exact (incl_le_iff hUmem hV).mp ((WAYBEL_8.th4 hUmem).mp hUC).1 z hzU
  · intro V hV
    have hVop : PRE_TOPC.isOpen L.toTopStruct V := hV
    obtain ⟨Y, _, hYB, hVeq⟩ := (CANTOR_1.def1 hBasis.1).mp (hBasis.2.2 V hVop)
    have hYsub : Y ⊆ IP.carrier := fun U hU => hBasis.2.1 U (hYB U hU)
    refine ⟨Y, hYsub, ?_, fun W hW => hB_coprime W (hYB W hW)⟩
    rw [sup_top_eq_union hTop hLne hYsub]; exact hVeq

/-- Mizar `WAYBEL14:44` (Corollary II-1.15 (3) → (2)): If InclPoset (sigma L) is algebraic and
    every element is a sup of co-primes, then {uparrow k | k ∈ CompactSublatt L} is a Basis of L. -/
theorem th44 {L : WAYBEL_9.TopRelStr.{u}}
    (hEx : CLASSES1.hasTarskiClass (CLASSES1.theTransitiveClosureOf L.carrier))
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hTop : PRE_TOPC.isTopSpace L.toTopStruct)
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    (hAlg : WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)))
    (hCop : ∀ V, V ∈ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier →
      ∃ VV, VV ⊆ (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)).carrier ∧
        V = YELLOW_0.sup VV (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) ∧
        ∀ W, W ∈ VV → WAYBEL_6.isCoPrime (YELLOW_1.InclPoset (WAYBEL11.sigma L.toRelStr)) W) :
    CANTOR_1.isBasis L.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun U => ∃ k, k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier ∧
          U = WAYBEL_0.uparrowPt L.toRelStr k)) := by
  have hP := hLat.2.2
  have hsig := th23 hEx hLne hP hc hSc
  let IP := YELLOW_1.InclPoset L.topology
  have ⟨_, hIPlat, hIPc⟩ := topology_complete_LATTICE hTop
  have hIPalg : WAYBEL_8.isAlgebraic IP := by change WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset L.topology); rwa [← hsig]
  have hIPcont : WAYBEL_3.isContinuous IP := WAYBEL_8.algebraic_isContinuous hIPlat hIPalg
  have hLloc := (th39 hEx hLne hTop hP hc hSc).mpr hCop
  have hLcont : WAYBEL_3.isContinuous L.toRelStr :=
    th38 hEx hLne hLat hc hSc (fun x hx => th37 hEx hLne hTop hP hc hSc hLloc (hsig.symm ▸ hIPcont) hx)
  let B := AXIOMS.sep (ZFMISC_1.bool L.carrier)
    (fun U => ∃ k, k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier ∧ U = WAYBEL_0.uparrowPt L.toRelStr k)
  have hBtop : B ⊆ L.topology := fun U hU => by
    obtain ⟨k, hk, rfl⟩ := ((AXIOMS.sep_iff _ _ U).mp hU).2
    have ⟨hkL, hkComp⟩ := WAYBEL_8.mem_CompactSublatt.mp hk
    have hOpen := (WAYBEL_8.th2 hP hc hkL).mpr hkComp
    exact WAYBEL11.th41 hP hc hSc (uparrowPt_sub L.toRelStr k)
      (fun a b ha hb haU hab => (WAYBEL_0.th18 hkL hb).mpr (hP.2.1 k a b hkL ha hb ((WAYBEL_0.th18 hkL ha).mp haU) hab))
      (fun a ha => by obtain ⟨b, _, hbU, hba⟩ := hOpen a (uparrowPt_sub L.toRelStr k a ha) ha; exact ⟨b, hbU, hba⟩)
  apply YELLOW_8.th14 hBtop
  intro x hx
  let Bx := AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun U => U ∈ B ∧ x ∈ U)
  refine ⟨Bx, ⟨fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).1,
    fun U hU => hBtop U ((AXIOMS.sep_iff _ _ U).mp hU).2.1, ?_, ?_⟩,
    fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).2.1⟩
  · by_cases hBxe : Bx = ∅
    · rw [hBxe, SETFAM_1.def9_empty L.carrier]; exact hx
    · rw [SETFAM_1.def9 hBxe]
      exact (SETFAM_1.def1 hBxe).mpr fun U hU => ((AXIOMS.sep_iff _ _ U).mp hU).2.2
  · intro S hSsub hSop hxS
    have hSmem : S ∈ IP.carrier := hSop
    have hCsub : WAYBEL_8.compactbelow IP S ⊆ IP.carrier :=
      fun _ h => downarrowPt_sub IP S _ ((XBOOLE_0.def4 _ _ _).mp ((WAYBEL_8.th5 hSmem).symm ▸ h)).1
    have hSeq : S = TARSKI.union (WAYBEL_8.compactbelow IP S) := by
      rw [← sup_top_eq_union hTop hLne hCsub]; exact hIPalg.2.2 S hSmem
    rcases mem_union_iff.mp (hSeq ▸ hxS) with ⟨UA, hxUA, hUAcb⟩
    have hUAmem : UA ∈ IP.carrier := hCsub UA hUAcb
    have ⟨hUAleS, hUAcomp⟩ := (WAYBEL_8.th4 hUAmem).mp hUAcb
    have hUAsubS : UA ⊆ S := (incl_le_iff hUAmem hSmem).mp hUAleS
    obtain ⟨F, hFsub, hUAeqF, hFcp⟩ := hCop UA ((th24 hEx hLne hP hc hSc).mpr hUAmem)
    have hFsubIP : F ⊆ IP.carrier := fun W hW => (th24 hEx hLne hP hc hSc).mp (hFsub W hW)
    have hUAunF : UA = TARSKI.union F := by
      rw [hUAeqF, hsig]; exact sup_top_eq_union hTop hLne hFsubIP
    have hFbool : F ⊆ ZFMISC_1.bool L.carrier :=
      fun W hW => L.topology_family W (hFsubIP W hW)
    have hFop : TOPS_2.isOpenFamily L.toTopStruct F :=
      fun W hW => hFsubIP W hW
    obtain ⟨G, hGfin, hGF, hUAG⟩ := WAYBEL_3.th34 hTop hUAmem hUAmem hUAcomp hFop
      (hUAunF ▸ fun _ h => h)
    have hUAeqG : UA = TARSKI.union G := subset_antisymm hUAG
      (fun z hz => by
        rcases mem_union_iff.mp hz with ⟨W, hzW, hWG⟩
        rw [hUAunF]; exact mem_union_iff.mpr ⟨W, hzW, hGF W hWG⟩)
    obtain ⟨Gg, hGgG, _, hUGg, hGgirr⟩ := th1 (fun W hW => hFbool W (hGF W hW)) hGfin
    have hUAeqGg : UA = TARSKI.union Gg := hUAeqG.trans hUGg.symm
    rcases mem_union_iff.mp (hUAeqGg ▸ hxUA) with ⟨U1, hxU1, hU1Gg⟩
    have hU1F : U1 ∈ F := hGF U1 (hGgG U1 hU1Gg)
    have hU1mem : U1 ∈ IP.carrier := hFsubIP U1 hU1F
    have hU1op : PRE_TOPC.isOpen L.toTopStruct U1 := hU1mem
    have hU1sub : U1 ⊆ L.carrier := mem_bool_iff.mp (L.topology_family U1 hU1op)
    have ⟨hU1filt, hU1up⟩ := (th27 hEx hLne hTop hP hc hSc ((th24 hEx hLne hP hc hSc).mpr hU1mem)).mp (hFcp U1 hU1F)
    let k := YELLOW_0.inf U1 L.toRelStr
    have hkI := YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 U1).2
    have hU1subUpk : U1 ⊆ WAYBEL_0.uparrowPt L.toRelStr k :=
      fun z hz => (WAYBEL_0.th18 hkI.1 (hU1sub z hz)).mpr (hkI.2.1 z (hU1sub z hz) hz)
    have hkU1 : k ∈ U1 := by
      apply Classical.byContradiction; intro hnkU1
      let D := AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun Z => ∃ u, u ∈ U1 ∧ Z = L.carrier \ WAYBEL_0.downarrowPt L.toRelStr u)
      have hDsub : D ⊆ IP.carrier := fun Z hZ => by
        obtain ⟨u, huU1, rfl⟩ := ((AXIOMS.sep_iff _ _ Z).mp hZ).2
        exact WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc (hU1sub u huU1)
      have hDne : D ≠ ∅ := fun h0 => not_mem_empty (L.carrier \ WAYBEL_0.downarrowPt L.toRelStr x)
        (h0 ▸ (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1), x, hxU1, rfl⟩)
      have hDdir : WAYBEL_0.isDirected IP D := by
        have := th25 hEx hLne hP hc hSc hU1sub hU1filt rfl
        rwa [hsig] at this
      have hUAsubD : UA ⊆ TARSKI.union D := by
        apply Classical.byContradiction; intro hnot
        have hex : ∃ l, l ∈ UA ∧ l ∉ TARSKI.union D := by
          apply Classical.byContradiction; intro h
          exact hnot fun l hl => Classical.byContradiction fun hnl => h ⟨l, hl, hnl⟩
        obtain ⟨l, hlUA, hlnD⟩ := hex
        have hlL : l ∈ L.carrier := hSsub l (hUAsubS l hlUA)
        rcases mem_union_iff.mp (hUAeqGg ▸ hlUA) with ⟨Uk, hlUk, hUkGg⟩
        have hUkF : Uk ∈ F := hGF Uk (hGgG Uk hUkGg)
        have hUkmem : Uk ∈ IP.carrier := hFsubIP Uk hUkF
        have ⟨_, hUkup⟩ := (th27 hEx hLne hTop hP hc hSc ((th24 hEx hLne hP hc hSc).mpr hUkmem)).mp (hFcp Uk hUkF)
        have hlk : l ≤[L.toRelStr] k := by
          apply hkI.2.2.1 l hlL
          intro m hmL hmU1
          apply Classical.byContradiction; intro hnlm
          have hDm : L.carrier \ WAYBEL_0.downarrowPt L.toRelStr m ∈ D :=
            (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr (fun _ h => ((XBOOLE_0.def5 _ _ _).mp h).1), m, hmU1, rfl⟩
          exact hlnD (mem_union_iff.mpr ⟨_, (XBOOLE_0.def5 _ _ _).mpr
            ⟨hlL, fun h => hnlm ((WAYBEL_0.th17 hmL hlL).mp h)⟩, hDm⟩)
        have hkUk : k ∈ Uk := hUkup l k hlL hkI.1 hlUk hlk
        have hU1subUk : U1 ⊆ Uk := fun u huU1 =>
          hUkup k u hkI.1 (hU1sub u huU1) hkUk (hkI.2.1 u (hU1sub u huU1) huU1)
        have hUkne : Uk ≠ U1 := fun heq => hnkU1 (heq ▸ hkUk)
        have hU1red : U1 ⊆ TARSKI.union (Gg \ TARSKI.singleton U1) := fun u huU1 =>
          mem_union_iff.mpr ⟨Uk, hU1subUk u huU1, (XBOOLE_0.def5 _ _ _).mpr
            ⟨hUkGg, fun hs => hUkne ((TARSKI.def1 U1 Uk).mp hs)⟩⟩
        exact hGgirr U1 hU1Gg hU1red
      have hUAleD : UA ≤[IP] YELLOW_0.sup D IP := by
        have hSD := YELLOW_0.def9 (YELLOW_0.th17 hIPc hIPlat.2.2.2.2 D).1
        refine (incl_le_iff hUAmem hSD.1).mpr ?_
        rw [sup_top_eq_union hTop hLne hDsub]; exact hUAsubD
      obtain ⟨Z, hZmem, hZD, hUAZ⟩ := hUAcomp D hDsub hDne hDdir hUAleD
      obtain ⟨u, huU1, rfl⟩ := ((AXIOMS.sep_iff _ _ Z).mp hZD).2
      have huUA : u ∈ UA := hUAeqGg.symm ▸ mem_union_iff.mpr ⟨U1, huU1, hU1Gg⟩
      have huZ := (incl_le_iff hUAmem hZmem).mp hUAZ u huUA
      exact ((XBOOLE_0.def5 _ _ _).mp huZ).2 ((WAYBEL_0.th17 (hU1sub u huU1) (hU1sub u huU1)).mpr (hP.1 u (hU1sub u huU1)))
    have hU1eq : U1 = WAYBEL_0.uparrowPt L.toRelStr k :=
      subset_antisymm hU1subUpk (WAYBEL11.th42 hkI.1 hU1up hkU1)
    have hU1Open : WAYBEL_6.isOpen L.toRelStr U1 :=
      fun z _ hz => by
        obtain ⟨w, hwU1, hwz⟩ := (WAYBEL11.th46 hP hc hLcont hSc hU1sub hU1up).mp hU1op z hz
        exact ⟨w, hU1sub w hwU1, hwU1, hwz⟩
    have hkComp : WAYBEL_3.isCompact L.toRelStr k :=
      (WAYBEL_8.th2 hP hc hkI.1).mp (hU1eq ▸ hU1Open)
    have hkMem : k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier :=
      WAYBEL_8.mem_CompactSublatt.mpr ⟨hkI.1, hkComp⟩
    have hU1B : U1 ∈ B :=
      (AXIOMS.sep_iff _ _ U1).mpr ⟨mem_bool_iff.mpr hU1sub, k, hkMem, hU1eq⟩
    have hU1subS : U1 ⊆ S := fun z hz => hUAsubS z (hUAeqGg.symm ▸ mem_union_iff.mpr ⟨U1, hz, hU1Gg⟩)
    exact ⟨U1, (AXIOMS.sep_iff _ _ U1).mpr ⟨mem_bool_iff.mpr hU1sub, hU1B, hxU1⟩, hU1subS⟩

/-- Mizar `WAYBEL14:45` (Corollary II-1.15 (2) → (1)): If {uparrow k | k ∈ CompactSublatt L} is a Basis
    of L, then L is algebraic. -/
theorem th45 {L : WAYBEL_9.TopRelStr.{u}} (_hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (hLat : WAYBEL_0.isLATTICE L.toRelStr) (hc : LATTICE3.isCompletePoset L.toRelStr)
    (hSc : WAYBEL11.isScott L)
    (hBasis : CANTOR_1.isBasis L.toTopStruct
      (AXIOMS.sep (ZFMISC_1.bool L.carrier)
        (fun U => ∃ k, k ∈ (WAYBEL_8.CompactSublatt L.toRelStr).carrier ∧
          U = WAYBEL_0.uparrowPt L.toRelStr k))) :
    WAYBEL_8.isAlgebraic L.toRelStr := by
  have hP := hLat.2.2
  have hlb : YELLOW_0.isLowerBounded L.toRelStr :=
    ⟨YELLOW_0.inf L.carrier L.toRelStr, (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).1,
      (YELLOW_0.def10 (YELLOW_0.th17 hc hP.2.2 L.carrier).2).2.1⟩
  refine ⟨fun x hx => ⟨?_, compactbelow_isDirected hP hLat.2.1 hx⟩,
    complete_isUpComplete hc hP.2.2, fun x hx => ?_⟩
  · have hbot := (YELLOW_0.def9 (YELLOW_0.th42 hlb hP.2.2).1).1
    exact fun h0 => not_mem_empty _ (h0 ▸ (WAYBEL_8.th4 hbot).mpr
      ⟨YELLOW_0.th44 hlb hP.2.2 hx, bottom_waybelow hlb hP.2.2 hbot⟩)
  · let cx := WAYBEL_8.compactbelow L.toRelStr x
    let y := YELLOW_0.sup cx L.toRelStr
    have hSy := YELLOW_0.def9 (YELLOW_0.th17 hc hP.2.2 cx).1
    have hyx : y ≤[L.toRelStr] x :=
      hSy.2.2.1 x hx (fun k hk hkC => ((WAYBEL_8.th4 hk).mp hkC).1)
    apply Classical.byContradiction; intro hne
    have hnxdy : x ∉ WAYBEL_0.downarrowPt L.toRelStr y := fun h =>
      hne (hP.2.2 x y hx hSy.1 ((WAYBEL_0.th17 hSy.1 hx).mp h) hyx)
    let V := L.carrier \ WAYBEL_0.downarrowPt L.toRelStr y
    have hVop : PRE_TOPC.isOpen L.toTopStruct V := WAYBEL11.th12 hP (complete_isUpComplete hc hP.2.2) hSc hSy.1
    have hxV : x ∈ V := (XBOOLE_0.def5 _ _ _).mpr ⟨hx, hnxdy⟩
    obtain ⟨Y, _, hYB, hVeq⟩ := (CANTOR_1.def1 hBasis.1).mp (hBasis.2.2 V hVop)
    rcases mem_union_iff.mp (hVeq ▸ hxV) with ⟨G, hxG, hGY⟩
    obtain ⟨k, hkMem, rfl⟩ := ((AXIOMS.sep_iff _ _ G).mp (hYB G hGY)).2
    have ⟨hkL, hkComp⟩ := WAYBEL_8.mem_CompactSublatt.mp hkMem
    have hkx : k ≤[L.toRelStr] x := (WAYBEL_0.th18 hkL hx).mp hxG
    have hkC : k ∈ cx := (WAYBEL_8.th4 hkL).mpr ⟨hkx, hkComp⟩
    have hky : k ≤[L.toRelStr] y := hSy.2.1 k hkL hkC
    have hyG : y ∈ WAYBEL_0.uparrowPt L.toRelStr k := (WAYBEL_0.th18 hkL hSy.1).mpr hky
    have hyV : y ∈ V := hVeq.symm ▸ mem_union_iff.mpr ⟨_, hyG, hGY⟩
    exact ((XBOOLE_0.def5 _ _ _).mp hyV).2 ((WAYBEL_0.th17 hSy.1 hSy.1).mpr (hP.1 y hSy.1))

end WAYBEL14
