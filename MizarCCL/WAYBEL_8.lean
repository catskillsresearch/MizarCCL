module

public import MizarCCL.WAYBEL_7
public import MizarCCL.WAYBEL_6
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_7

/-!
# Mizar WAYBEL_8 — Algebraic Lattices

Translation of Mizar MML article WAYBEL_8 (Robert Milewski).
-/

@[expose] public section

namespace WAYBEL_8

open ORDERS_2 LATTICE3 YELLOW_0 WAYBEL_0 YELLOW_1 YELLOW_2 WAYBEL_1 WAYBEL_3 WAYBEL_4 WAYBEL_6 WAYBEL_7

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

private theorem mem_bool_iff {X Y : TarskiSet.{u}} :
    Y ∈ ZFMISC_1.bool X ↔ Y ⊆ X := ZFMISC_1.def1 X Y

private theorem Bottom_mem {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1

private theorem BoolePoset_carrier (X : TarskiSet.{u}) :
    (YELLOW_1.BoolePoset X).carrier = ZFMISC_1.bool X := by
  rw [YELLOW_1.th4 X]; rfl

private theorem BoolePoset_le {X a b : TarskiSet.{u}} :
    ORDERS_2.le (YELLOW_1.BoolePoset X) a b ↔ a ⊆ X ∧ b ⊆ X ∧ a ⊆ b := by
  rw [YELLOW_1.th4 X, YELLOW_1.InclPoset_le, mem_bool_iff, mem_bool_iff]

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

private theorem waybelow_le_of_poset {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    {x y : TarskiSet.{u}} (hy : y ∈ L.carrier) (hwb : x ≪[L] y) :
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

private theorem Bottom_isCompact {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : WAYBEL_3.isCompact L (YELLOW_0.Bottom L) := by
  intro D hDsub hDne _ _
  obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
  exact ⟨d, hDsub d hdD, hdD, YELLOW_0.th44 hlb ha (hDsub d hdD)⟩

private theorem compact_join_compact {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxc : WAYBEL_3.isCompact L x) (hyc : WAYBEL_3.isCompact L y) :
    WAYBEL_3.isCompact L (LATTICE3.posetJoin L x y) := by
  have hj := LATTICE3.posetJoin_spec hS hx hy
  intro D hDsub hDne hDdir hle
  have hxD : x ≤[L] YELLOW_0.sup D L := by
    have hsupM : YELLOW_0.sup D L ∈ L.carrier :=
      (ZFMISC_1.th87.mp (L.internalRel_rel _ hle)).2
    exact hP.2.1 _ _ _ hx hj.1 hsupM hj.2.1 hle
  have hyD : y ≤[L] YELLOW_0.sup D L := by
    have hsupM : YELLOW_0.sup D L ∈ L.carrier :=
      (ZFMISC_1.th87.mp (L.internalRel_rel _ hle)).2
    exact hP.2.1 _ _ _ hy hj.1 hsupM hj.2.2.1 hle
  obtain ⟨d1, hd1L, hd1D, hxd1⟩ := hxc D hDsub hDne hDdir hxD
  obtain ⟨d2, hd2L, hd2D, hyd2⟩ := hyc D hDsub hDne hDdir hyD
  obtain ⟨d, hdL, hdD, hd1d, hd2d⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
  exact ⟨d, hdL, hdD, hj.2.2.2 d hdL (hP.2.1 _ _ _ hx hd1L hdL hxd1 hd1d) (hP.2.1 _ _ _ hy hd2L hdL hyd2 hd2d)⟩

/-! ## The Subset of All Compact Elements (Def1–Def5, Th1–Th7) -/

/-- WAYBEL_8:def 1 (Definition 4.1): CompactSublatt L is the full subrelstr of compact elements of L. -/
noncomputable def CompactSublatt (L : RelStr.{u}) : RelStr.{u} :=
  YELLOW_0.subrelstr L (AXIOMS.sep L.carrier (fun x => WAYBEL_3.isCompact L x))

theorem mem_CompactSublatt {L : RelStr.{u}} {x : TarskiSet.{u}} :
    x ∈ (CompactSublatt L).carrier ↔ x ∈ L.carrier ∧ WAYBEL_3.isCompact L x :=
  AXIOMS.sep_iff L.carrier (fun x => WAYBEL_3.isCompact L x) x

theorem CompactSublatt_isSubRelStr (L : RelStr.{u}) :
    YELLOW_0.isSubRelStr L (CompactSublatt L) :=
  ⟨fun _ hx => (mem_CompactSublatt.mp hx).1, XBOOLE_1.th17⟩

theorem CompactSublatt_isFull (L : RelStr.{u}) :
    YELLOW_0.isFull L (CompactSublatt L) := rfl

/-- Registration: In a lower-bounded antisymmetric RelStr, CompactSublatt L is non-empty. -/
theorem CompactSublatt_nonempty {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) : (CompactSublatt L).carrier ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  have hmem : YELLOW_0.Bottom L ∈ (CompactSublatt L).carrier :=
    mem_CompactSublatt.mpr ⟨Bottom_mem hlb ha, Bottom_isCompact hlb ha⟩
  rw [h0] at hmem; exact not_mem_empty _ hmem

/-- WAYBEL_8:1: If x ≤ k ≤ y and k ∈ CompactSublatt L, then x ≪ y. -/
theorem th1 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {x y k : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hk : k ∈ (CompactSublatt L).carrier)
    (hxk : x ≤[L] k) (hky : k ≤[L] y) :
    x ≪[L] y := by
  have ⟨hkL, hkc⟩ := mem_CompactSublatt.mp hk
  exact WAYBEL_3.th2 hP.2.1 hx hkL hkL hy hxk hkc hky

/-- WAYBEL_8:2 (Remark 4.2): In a complete lattice, uparrow x is an open filter iff x is compact. -/
theorem th2 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (_hC : LATTICE3.isCompletePoset L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_6.isOpen L (WAYBEL_0.uparrowPt L x) ↔ WAYBEL_3.isCompact L x := by
  constructor
  · intro hop
    obtain ⟨y, hyL, hyU, hyx⟩ := hop x hx ((WAYBEL_0.th18 hx hx).mpr (hP.1 x hx))
    exact WAYBEL_3.th2 hP.2.1 hx hyL hx hx ((WAYBEL_0.th18 hx hyL).mp hyU) hyx (hP.1 x hx)
  · intro hxc y hyL hyU
    exact ⟨x, hx, (WAYBEL_0.th18 hx hx).mpr (hP.1 x hx),
      WAYBEL_3.th2 hP.2.1 hx hx hx hyL (hP.1 x hx) hxc ((WAYBEL_0.th18 hx hyL).mp hyU)⟩

/-- WAYBEL_8:3 (Remark 4.3): In a lower-bounded with_suprema Poset, CompactSublatt L is
join-inheriting and Bottom L ∈ CompactSublatt L. -/
theorem th3 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L)
    (hlb : YELLOW_0.isLowerBounded L) :
    YELLOW_0.isJoinInheriting L (CompactSublatt L) ∧
      YELLOW_0.Bottom L ∈ (CompactSublatt L).carrier := by
  refine ⟨fun x y hx hy _ => ?_, mem_CompactSublatt.mpr ⟨Bottom_mem hlb hP.2.2, Bottom_isCompact hlb hP.2.2⟩⟩
  have ⟨hxL, hxc⟩ := mem_CompactSublatt.mp hx
  have ⟨hyL, hyc⟩ := mem_CompactSublatt.mp hy
  rw [(sup_upair_eq_posetJoin hP.2.2 hS hxL hyL).1]
  exact mem_CompactSublatt.mpr ⟨(LATTICE3.posetJoin_spec hS hxL hyL).1, compact_join_compact hP hS hxL hyL hxc hyc⟩

/-- Registration: In a with_suprema Poset, CompactSublatt L is join-inheriting. -/
theorem CompactSublatt_joinInheriting {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hS : LATTICE3.withSuprema L) :
    YELLOW_0.isJoinInheriting L (CompactSublatt L) := by
  intro x y hx hy _
  have ⟨hxL, hxc⟩ := mem_CompactSublatt.mp hx
  have ⟨hyL, hyc⟩ := mem_CompactSublatt.mp hy
  rw [(sup_upair_eq_posetJoin hP.2.2 hS hxL hyL).1]
  exact mem_CompactSublatt.mpr ⟨(LATTICE3.posetJoin_spec hS hxL hyL).1, compact_join_compact hP hS hxL hyL hxc hyc⟩

/-- WAYBEL_8:def 2: compactbelow x = { y ∈ L | y ≤ x ∧ y is compact }. -/
noncomputable def compactbelow (L : RelStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun y => y ≤[L] x ∧ WAYBEL_3.isCompact L y)

/-- WAYBEL_8:4: y ∈ compactbelow x ↔ y ≤ x ∧ y is compact (for y ∈ L). -/
theorem th4 {L : RelStr.{u}} {x y : TarskiSet.{u}} (hy : y ∈ L.carrier) :
    y ∈ compactbelow L x ↔ y ≤[L] x ∧ WAYBEL_3.isCompact L y := by
  unfold compactbelow; rw [AXIOMS.sep_iff]
  exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩

/-- WAYBEL_8:5: compactbelow x = downarrow x ∩ CompactSublatt L. -/
theorem th5 {L : RelStr.{u}} {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    compactbelow L x = WAYBEL_0.downarrowPt L x ∩ (CompactSublatt L).carrier := by
  apply TARSKI.extensionality; intro y
  rw [mem_binter_iff, mem_CompactSublatt]
  unfold compactbelow; rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨hyL, hyx, hyc⟩
    exact ⟨(WAYBEL_0.th17 hx hyL).mpr hyx, hyL, hyc⟩
  · rintro ⟨hyd, hyL, hyc⟩
    exact ⟨hyL, (WAYBEL_0.th17 hx hyL).mp hyd, hyc⟩

/-- WAYBEL_8:6: compactbelow x ⊆ waybelow x. -/
theorem th6 {L : RelStr.{u}} (hP : ORDERS_2.isPoset L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    compactbelow L x ⊆ WAYBEL_3.waybelow L x := fun y hy => by
  have ⟨hyL, hyx, hyc⟩ := (AXIOMS.sep_iff _ _ y).mp hy
  exact (WAYBEL_3.th7 hyL).mpr (WAYBEL_3.th2 hP.2.1 hyL hyL hyL hx (hP.1 y hyL) hyc hyx)

/-- Registration: In a lower-bounded antisymmetric RelStr, compactbelow x is non-empty. -/
theorem compactbelow_nonempty {L : RelStr.{u}} (hlb : YELLOW_0.isLowerBounded L)
    (ha : ORDERS_2.isAntisymmetric L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    compactbelow L x ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  have hB := Bottom_mem hlb ha
  have hmem : YELLOW_0.Bottom L ∈ compactbelow L x :=
    (th4 hB).mpr ⟨YELLOW_0.th44 hlb ha hx, Bottom_isCompact hlb ha⟩
  rw [h0] at hmem; exact not_mem_empty _ hmem

/-- WAYBEL_8:def 3: L satisfies axiom K iff ∀ x ∈ L, x = sup (compactbelow x). -/
def isSatisfyingAxiomK (L : RelStr.{u}) : Prop :=
  ∀ x, x ∈ L.carrier → x = YELLOW_0.sup (compactbelow L x) L

/-- WAYBEL_8:def 4 (Definition 4.4): L is algebraic iff
∀ x ∈ L, compactbelow x is non-empty and directed, L is up-complete, and L satisfies axiom K. -/
def isAlgebraic (L : RelStr.{u}) : Prop :=
  (∀ x, x ∈ L.carrier → compactbelow L x ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L (compactbelow L x)) ∧
    WAYBEL_0.isUpComplete L ∧ isSatisfyingAxiomK L

/-- WAYBEL_8:7 (Proposition 4.5): A LATTICE L is algebraic iff L is continuous and
for all x ≪ y there exists k ∈ CompactSublatt L with x ≤ k ≤ y. -/
theorem th7 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) :
    isAlgebraic L ↔
      WAYBEL_3.isContinuous L ∧
        ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ≪[L] y →
          ∃ k, k ∈ (CompactSublatt L).carrier ∧ x ≤[L] k ∧ k ≤[L] y := by
  have hP := hL.2.2
  have hS := hL.2.1
  constructor
  · intro halg
    have hcb_sub : ∀ x, compactbelow L x ⊆ L.carrier := fun x y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
    have hwb_interp : ∀ x y, x ∈ L.carrier → y ∈ L.carrier → x ≪[L] y →
        ∃ k, k ∈ (CompactSublatt L).carrier ∧ x ≤[L] k ∧ k ≤[L] y := by
      intro x y _ hy hxy
      have hyle : y ≤[L] YELLOW_0.sup (compactbelow L y) L := (halg.2.2 y hy) ▸ hP.1 y hy
      obtain ⟨k, hkL, hkcb, hxk⟩ := hxy (compactbelow L y) (hcb_sub y) (halg.1 y hy).1 (halg.1 y hy).2 hyle
      have ⟨hky, hkc⟩ := (th4 hkL).mp hkcb
      exact ⟨k, mem_CompactSublatt.mpr ⟨hkL, hkc⟩, hxk, hky⟩
    have hcont : WAYBEL_3.isContinuous L := by
      refine ⟨fun x hx => ⟨?_, ?_⟩, halg.2.1, fun x hx => ?_⟩
      · intro h0
        obtain ⟨k, hkcb⟩ := XBOOLE_0.th7 (halg.1 x hx).1
        have hkw := th6 hP hx k hkcb
        rw [h0] at hkw; exact not_mem_empty _ hkw
      · intro a b haL hbL ha hb
        have hj := LATTICE3.posetJoin_spec hS haL hbL
        refine ⟨LATTICE3.posetJoin L a b, hj.1, (WAYBEL_3.th7 hj.1).mpr ?_, hj.2.1, hj.2.2.1⟩
        intro D hDsub hDne hDdir hle
        obtain ⟨d1, hd1L, hd1D, had1⟩ := ((WAYBEL_3.th7 haL).mp ha) D hDsub hDne hDdir hle
        obtain ⟨d2, hd2L, hd2D, hbd2⟩ := ((WAYBEL_3.th7 hbL).mp hb) D hDsub hDne hDdir hle
        obtain ⟨d, hdL, hdD, hd1d, hd2d⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
        exact ⟨d, hdL, hdD, hj.2.2.2 d hdL (hP.2.1 _ _ _ haL hd1L hdL had1 hd1d) (hP.2.1 _ _ _ hbL hd2L hdL hbd2 hd2d)⟩
      · have hwb_sub : WAYBEL_3.waybelow L x ⊆ L.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
        have hwb_ne : WAYBEL_3.waybelow L x ≠ (∅ : TarskiSet.{u}) := fun h0 => by
          obtain ⟨k, hkcb⟩ := XBOOLE_0.th7 (halg.1 x hx).1
          have hkw := th6 hP hx k hkcb
          rw [h0] at hkw; exact not_mem_empty _ hkw
        have hwb_dir : WAYBEL_0.isDirected L (WAYBEL_3.waybelow L x) := fun a b haL hbL ha hb => by
          have hj := LATTICE3.posetJoin_spec hS haL hbL
          refine ⟨LATTICE3.posetJoin L a b, hj.1, (WAYBEL_3.th7 hj.1).mpr ?_, hj.2.1, hj.2.2.1⟩
          intro D hDsub hDne hDdir hle
          obtain ⟨d1, hd1L, hd1D, had1⟩ := ((WAYBEL_3.th7 haL).mp ha) D hDsub hDne hDdir hle
          obtain ⟨d2, hd2L, hd2D, hbd2⟩ := ((WAYBEL_3.th7 hbL).mp hb) D hDsub hDne hDdir hle
          obtain ⟨d, hdL, hdD, hd1d, hd2d⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
          exact ⟨d, hdL, hdD, hj.2.2.2 d hdL (hP.2.1 _ _ _ haL hd1L hdL had1 hd1d) (hP.2.1 _ _ _ hbL hd2L hdL hbd2 hd2d)⟩
        have hexCB : YELLOW_0.exSupOf (compactbelow L x) L :=
          (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ (hcb_sub x) (halg.1 x hx).1 (halg.1 x hx).2)
        have hexW : YELLOW_0.exSupOf (WAYBEL_3.waybelow L x) L :=
          (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ hwb_sub hwb_ne hwb_dir)
        have hle1 : x ≤[L] YELLOW_0.sup (WAYBEL_3.waybelow L x) L := by
          have h := YELLOW_0.th34 (th6 hP hx) hexCB hexW; rwa [← halg.2.2 x hx] at h
        have hle2 : YELLOW_0.sup (WAYBEL_3.waybelow L x) L ≤[L] x :=
          (YELLOW_0.def9 hexW).2.2.1 x hx fun z hzL hzw => waybelow_le_of_poset hP hx ((WAYBEL_3.th7 hzL).mp hzw)
        exact hP.2.2 x _ hx (YELLOW_0.def9 hexW).1 hle1 hle2
    exact ⟨hcont, hwb_interp⟩
  · rintro ⟨hcont, hinterp⟩
    have hcb_ne_dir : ∀ x, x ∈ L.carrier →
        compactbelow L x ≠ (∅ : TarskiSet.{u}) ∧ WAYBEL_0.isDirected L (compactbelow L x) := by
      intro x hx
      constructor
      · obtain ⟨w, hwW⟩ := XBOOLE_0.th7 (hcont.1 x hx).1
        have hwL := ((AXIOMS.sep_iff _ _ w).mp hwW).1
        obtain ⟨k, hkC, _, hkx⟩ := hinterp w x hwL hx ((WAYBEL_3.th7 hwL).mp hwW)
        have ⟨hkL, hkc⟩ := mem_CompactSublatt.mp hkC
        intro h0
        have hkcb : k ∈ compactbelow L x := (th4 hkL).mpr ⟨hkx, hkc⟩
        rw [h0] at hkcb; exact not_mem_empty _ hkcb
      · intro a b haL hbL ha hb
        have ⟨hax, hac⟩ := (th4 haL).mp ha
        have ⟨hbx, hbc⟩ := (th4 hbL).mp hb
        have hj := LATTICE3.posetJoin_spec hS haL hbL
        exact ⟨LATTICE3.posetJoin L a b, hj.1,
          (th4 hj.1).mpr ⟨hj.2.2.2 x hx hax hbx, compact_join_compact hP hS haL hbL hac hbc⟩,
          hj.2.1, hj.2.2.1⟩
    refine ⟨hcb_ne_dir, hcont.2.1, fun x hx => ?_⟩
    have hcb_sub : compactbelow L x ⊆ L.carrier := fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
    have hwb_sub : WAYBEL_3.waybelow L x ⊆ L.carrier := fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
    have hexCB : YELLOW_0.exSupOf (compactbelow L x) L :=
      (YELLOW_0.th15 hP.2.2 _).mpr (hcont.2.1 _ hcb_sub (hcb_ne_dir x hx).1 (hcb_ne_dir x hx).2)
    have hexW : YELLOW_0.exSupOf (WAYBEL_3.waybelow L x) L :=
      (YELLOW_0.th15 hP.2.2 _).mpr (hcont.2.1 _ hwb_sub (hcont.1 x hx).1 (hcont.1 x hx).2)
    have hle1 : YELLOW_0.sup (compactbelow L x) L ≤[L] x :=
      (YELLOW_0.def9 hexCB).2.2.1 x hx fun y hyL hycb => ((th4 hyL).mp hycb).1
    have hle2 : x ≤[L] YELLOW_0.sup (compactbelow L x) L := by
      have h := (YELLOW_0.def9 hexW).2.2.1 _ (YELLOW_0.def9 hexCB).1 fun w hwL hww => by
        obtain ⟨k, hkC, hwk, hkx⟩ := hinterp w x hwL hx ((WAYBEL_3.th7 hwL).mp hww)
        have ⟨hkL, hkc⟩ := mem_CompactSublatt.mp hkC
        exact hP.2.1 w k _ hwL hkL (YELLOW_0.def9 hexCB).1 hwk
          ((YELLOW_0.def9 hexCB).2.1 k hkL ((th4 hkL).mpr ⟨hkx, hkc⟩))
      rwa [← hcont.2.2 x hx] at h
    exact hP.2.2 x _ hx (YELLOW_0.def9 hexCB).1 hle2 hle1

/-- Registration: every algebraic LATTICE is continuous. -/
theorem algebraic_isContinuous {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (halg : isAlgebraic L) :
    WAYBEL_3.isContinuous L := ((th7 hL).mp halg).1

/-- WAYBEL_8:def 5: L is arithmetic iff L is algebraic and CompactSublatt L is meet-inheriting. -/
def isArithmetic (L : RelStr.{u}) : Prop :=
  isAlgebraic L ∧ YELLOW_0.isMeetInheriting L (CompactSublatt L)

/-- Registration: every trivial LATTICE is arithmetic. -/
theorem trivial_isArithmetic {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L)
    (htriv : STRUCT_0.isTrivial L.toOneSorted) : isArithmetic L := by
  have hP := hL.2.2
  have hcomp_all : ∀ x, x ∈ L.carrier → WAYBEL_3.isCompact L x := fun x hx D hDsub hDne _ _ => by
    obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
    have hxd : x = d := htriv x d hx (hDsub d hdD)
    exact ⟨d, hDsub d hdD, hdD, hxd ▸ hP.1 d (hDsub d hdD)⟩
  have halg : isAlgebraic L := by
    refine ⟨fun x hx => ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
    · intro h0
      have hm : x ∈ compactbelow L x := (th4 hx).mpr ⟨hP.1 x hx, hcomp_all x hx⟩
      rw [h0] at hm; exact not_mem_empty _ hm
    · intro a b haL hbL ha _
      have hab : b = a := htriv b a hbL haL
      exact ⟨a, haL, ha, hP.1 a haL, hab ▸ hP.1 a haL⟩
    · intro D hDsub hDne _
      obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
      have hdL := hDsub d hdD
      exact ⟨d, hdL, fun y hyL _ => (htriv y d hyL hdL) ▸ hP.1 d hdL,
        fun y hyL _ => (htriv d y hdL hyL) ▸ hP.1 y hyL⟩
    · exact ((YELLOW_0.th30 hP.2.2 hx (compactbelow L x)).mpr
        ⟨fun y hyL _ => (htriv y x hyL hx) ▸ hP.1 x hx,
         fun c hc _ => (htriv x c hx hc) ▸ hP.1 c hc⟩).1
  refine ⟨halg, fun x y hx hy _ => ?_⟩
  have hxL := (mem_CompactSublatt.mp hx).1
  have hyL := (mem_CompactSublatt.mp hy).1
  rw [(inf_upair_eq_posetMeet hP.2.2 hL.1 hxL hyL).1]
  have hm := LATTICE3.posetMeet_spec hL.1 hxL hyL
  exact mem_CompactSublatt.mpr ⟨hm.1, hcomp_all _ hm.1⟩

/-! ## Equality Invariance & Arithmetic Lattices (Th8–Th22) -/

theorem th8 {L1 L2 : RelStr.{u}} (heq : L1 = L2) {x y : TarskiSet.{u}} (h : x ≪[L1] y) :
    x ≪[L2] y := heq ▸ h

theorem th9 {L1 L2 : RelStr.{u}} (heq : L1 = L2) {x : TarskiSet.{u}} (h : WAYBEL_3.isCompact L1 x) :
    WAYBEL_3.isCompact L2 x := heq ▸ h

theorem th10 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (x : TarskiSet.{u}) :
    compactbelow L1 x = compactbelow L2 x := heq ▸ rfl

theorem th11 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : L1.carrier ≠ (∅ : TarskiSet.{u})) :
    L2.carrier ≠ (∅ : TarskiSet.{u}) := heq ▸ h

theorem th12 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : ORDERS_2.isReflexive L1) :
    ORDERS_2.isReflexive L2 := heq ▸ h

theorem th13 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : ORDERS_2.isTransitive L1) :
    ORDERS_2.isTransitive L2 := heq ▸ h

theorem th14 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : ORDERS_2.isAntisymmetric L1) :
    ORDERS_2.isAntisymmetric L2 := heq ▸ h

theorem th15 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : WAYBEL_0.isUpComplete L1) :
    WAYBEL_0.isUpComplete L2 := heq ▸ h

theorem th16 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : isSatisfyingAxiomK L1) :
    isSatisfyingAxiomK L2 := heq ▸ h

theorem th17 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : isAlgebraic L1) :
    isAlgebraic L2 := heq ▸ h

theorem th18 {L1 L2 : RelStr.{u}} (heq : L1 = L2) (h : isArithmetic L1) :
    isArithmetic L2 := heq ▸ h

/-- WAYBEL_8:19 (Proposition 4.7 a): An algebraic LATTICE L is arithmetic iff CompactSublatt L is a LATTICE. -/
theorem th19 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (halg : isAlgebraic L)
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) :
    isArithmetic L ↔ WAYBEL_0.isLATTICE (CompactSublatt L) := by
  have hP := hL.2.2
  have hI := hL.1
  have hS := hL.2.1
  have hCne : (CompactSublatt L).carrier ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hLne
    obtain ⟨k, hkcb⟩ := XBOOLE_0.th7 (halg.1 x hx).1
    have ⟨hkL, _, hkc⟩ := (AXIOMS.sep_iff _ _ k).mp hkcb
    intro h0
    have hmem : k ∈ (CompactSublatt L).carrier := mem_CompactSublatt.mpr ⟨hkL, hkc⟩
    rw [h0] at hmem; exact not_mem_empty _ hmem
  have hle_iff : ∀ a b, a ∈ (CompactSublatt L).carrier → b ∈ (CompactSublatt L).carrier →
      (a ≤[CompactSublatt L] b ↔ a ≤[L] b) := fun a b ha hb => by
    change TARSKI.pair a b ∈ L.InternalRel ∩ ZFMISC_1.product (CompactSublatt L).carrier (CompactSublatt L).carrier ↔
      TARSKI.pair a b ∈ L.InternalRel
    rw [mem_binter_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩⟩
  have hCP : ORDERS_2.isPoset (CompactSublatt L) :=
    ⟨fun x hx => (hle_iff x x hx hx).mpr (hP.1 x (mem_CompactSublatt.mp hx).1),
     fun x y z hx hy hz hxy hyz => (hle_iff x z hx hz).mpr
       (hP.2.1 x y z (mem_CompactSublatt.mp hx).1 (mem_CompactSublatt.mp hy).1 (mem_CompactSublatt.mp hz).1
         ((hle_iff x y hx hy).mp hxy) ((hle_iff y z hy hz).mp hyz)),
     fun x y hx hy hxy hyx => hP.2.2 x y (mem_CompactSublatt.mp hx).1 (mem_CompactSublatt.mp hy).1
       ((hle_iff x y hx hy).mp hxy) ((hle_iff y x hy hx).mp hyx)⟩
  have hCS : LATTICE3.withSuprema (CompactSublatt L) := by
    refine ⟨hCne, fun x y hx hy => ?_⟩
    have ⟨hxL, hxc⟩ := mem_CompactSublatt.mp hx
    have ⟨hyL, hyc⟩ := mem_CompactSublatt.mp hy
    have hj := LATTICE3.posetJoin_spec hS hxL hyL
    have hjC : LATTICE3.posetJoin L x y ∈ (CompactSublatt L).carrier :=
      mem_CompactSublatt.mpr ⟨hj.1, compact_join_compact hP hS hxL hyL hxc hyc⟩
    exact ⟨LATTICE3.posetJoin L x y, hjC, (hle_iff _ _ hx hjC).mpr hj.2.1, (hle_iff _ _ hy hjC).mpr hj.2.2.1,
      fun c hc hxc' hyc' => (hle_iff _ _ hjC hc).mpr
        (hj.2.2.2 c (mem_CompactSublatt.mp hc).1 ((hle_iff _ _ hx hc).mp hxc') ((hle_iff _ _ hy hc).mp hyc'))⟩
  constructor
  · rintro ⟨_, hmi⟩
    refine ⟨⟨hCne, fun x y hx hy => ?_⟩, hCS, hCP⟩
    have ⟨hxL, _⟩ := mem_CompactSublatt.mp hx
    have ⟨hyL, _⟩ := mem_CompactSublatt.mp hy
    have hm := LATTICE3.posetMeet_spec hI hxL hyL
    have hmC : LATTICE3.posetMeet L x y ∈ (CompactSublatt L).carrier := by
      have ⟨hinf, hex⟩ := inf_upair_eq_posetMeet hP.2.2 hI hxL hyL
      have h := hmi x y hx hy hex
      rwa [hinf] at h
    exact ⟨LATTICE3.posetMeet L x y, hmC, (hle_iff _ _ hmC hx).mpr hm.2.1, (hle_iff _ _ hmC hy).mpr hm.2.2.1,
      fun c hc hcx hcy => (hle_iff _ _ hc hmC).mpr
        (hm.2.2.2 c (mem_CompactSublatt.mp hc).1 ((hle_iff _ _ hc hx).mp hcx) ((hle_iff _ _ hc hy).mp hcy))⟩
  · intro hCL
    refine ⟨halg, fun x y hx hy _ => ?_⟩
    have ⟨hxL, _⟩ := mem_CompactSublatt.mp hx
    have ⟨hyL, _⟩ := mem_CompactSublatt.mp hy
    have hmL := LATTICE3.posetMeet_spec hI hxL hyL
    have hmC := LATTICE3.posetMeet_spec hCL.1 hx hy
    have hmCL := (mem_CompactSublatt.mp hmC.1).1
    -- Show posetMeet L x y = posetMeet (CompactSublatt L) x y using axiom K!
    have h1 : LATTICE3.posetMeet (CompactSublatt L) x y ≤[L] LATTICE3.posetMeet L x y :=
      hmL.2.2.2 _ hmCL ((hle_iff _ _ hmC.1 hx).mp hmC.2.1) ((hle_iff _ _ hmC.1 hy).mp hmC.2.2.1)
    have hcb_sub : compactbelow L (LATTICE3.posetMeet L x y) ⊆ L.carrier :=
      fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hexCB : YELLOW_0.exSupOf (compactbelow L (LATTICE3.posetMeet L x y)) L :=
      (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ hcb_sub (halg.1 _ hmL.1).1 (halg.1 _ hmL.1).2)
    have h2 : LATTICE3.posetMeet L x y ≤[L] LATTICE3.posetMeet (CompactSublatt L) x y := by
      rw [halg.2.2 _ hmL.1]
      exact (YELLOW_0.def9 hexCB).2.2.1 _ hmCL fun k hkL hkcb => by
        have ⟨hkle, hkc⟩ := (th4 hkL).mp hkcb
        have hkC : k ∈ (CompactSublatt L).carrier := mem_CompactSublatt.mpr ⟨hkL, hkc⟩
        have hkx : k ≤[CompactSublatt L] x := (hle_iff _ _ hkC hx).mpr (hP.2.1 k _ x hkL hmL.1 hxL hkle hmL.2.1)
        have hky : k ≤[CompactSublatt L] y := (hle_iff _ _ hkC hy).mpr (hP.2.1 k _ y hkL hmL.1 hyL hkle hmL.2.2.1)
        exact (hle_iff _ _ hkC hmC.1).mp (hmC.2.2.2 k hkC hkx hky)
    have heq : LATTICE3.posetMeet L x y = LATTICE3.posetMeet (CompactSublatt L) x y :=
      hP.2.2 _ _ hmL.1 hmCL h2 h1
    rw [(inf_upair_eq_posetMeet hP.2.2 hI hxL hyL).1, heq]
    exact hmC.1

/-- WAYBEL_8:20 (Proposition 4.7 b): In an algebraic LATTICE, L is arithmetic iff L-waybelow is multiplicative. -/
theorem th20 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (halg : isAlgebraic L) :
    isArithmetic L ↔ WAYBEL_7.isMultiplicative L (WAYBEL_4.waybelowRel L) := by
  have hP := hL.2.2
  have hI := hL.1
  have hinterp := ((th7 hL).mp halg).2
  constructor
  · rintro ⟨_, hmi⟩ a x y ha hx hy hax hay
    obtain ⟨k1, hk1C, hak1, hk1x⟩ := hinterp a x ha hx ((WAYBEL_4.def1 ha hx).mp hax)
    obtain ⟨k2, hk2C, hak2, hk2y⟩ := hinterp a y ha hy ((WAYBEL_4.def1 ha hy).mp hay)
    have ⟨hk1L, _⟩ := mem_CompactSublatt.mp hk1C
    have ⟨hk2L, _⟩ := mem_CompactSublatt.mp hk2C
    have hmk := LATTICE3.posetMeet_spec hI hk1L hk2L
    have hmxy := LATTICE3.posetMeet_spec hI hx hy
    have hmkC : LATTICE3.posetMeet L k1 k2 ∈ (CompactSublatt L).carrier := by
      have ⟨hinf, hex⟩ := inf_upair_eq_posetMeet hP.2.2 hI hk1L hk2L
      have h := hmi k1 k2 hk1C hk2C hex
      rwa [hinf] at h
    have h1 : a ≤[L] LATTICE3.posetMeet L k1 k2 := hmk.2.2.2 a ha hak1 hak2
    have h2 : LATTICE3.posetMeet L k1 k2 ≤[L] LATTICE3.posetMeet L x y :=
      hmxy.2.2.2 _ hmk.1 (hP.2.1 _ _ _ hmk.1 hk1L hx hmk.2.1 hk1x) (hP.2.1 _ _ _ hmk.1 hk2L hy hmk.2.2.1 hk2y)
    exact (WAYBEL_4.def1 ha hmxy.1).mpr (th1 hP ha hmxy.1 hmkC h1 h2)
  · intro hmult
    refine ⟨halg, fun x y hx hy _ => ?_⟩
    have ⟨hxL, hxc⟩ := mem_CompactSublatt.mp hx
    have ⟨hyL, hyc⟩ := mem_CompactSublatt.mp hy
    have hm := LATTICE3.posetMeet_spec hI hxL hyL
    rw [(inf_upair_eq_posetMeet hP.2.2 hI hxL hyL).1]
    have h1 : LATTICE3.posetMeet L x y ≪[L] x := WAYBEL_3.th2 hP.2.1 hm.1 hxL hxL hxL hm.2.1 hxc (hP.1 x hxL)
    have h2 : LATTICE3.posetMeet L x y ≪[L] y := WAYBEL_3.th2 hP.2.1 hm.1 hyL hyL hyL hm.2.2.1 hyc (hP.1 y hyL)
    have hmc : WAYBEL_3.isCompact L (LATTICE3.posetMeet L x y) :=
      (WAYBEL_4.def1 hm.1 hm.1).mp
        (hmult _ x y hm.1 hxL hyL ((WAYBEL_4.def1 hm.1 hxL).mpr h1) ((WAYBEL_4.def1 hm.1 hyL).mpr h2))
    exact mem_CompactSublatt.mpr ⟨hm.1, hmc⟩

/-- WAYBEL_8:21 (Corollary 4.8 a): In an arithmetic LATTICE, every pseudoprime element is prime. -/
theorem th21 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (harith : isArithmetic L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hpp : WAYBEL_7.isPseudoprime L p) :
    WAYBEL_6.isPrime L p :=
  WAYBEL_7.th45 hL (algebraic_isContinuous hL harith.1) ((th20 hL harith.1).mp harith) hp hpp

/-- WAYBEL_8:22 (Corollary 4.8 b): In an algebraic distributive complete LATTICE,
if every pseudoprime element is prime, then L is arithmetic. -/
theorem th22 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (hdist : WAYBEL_1.isDistributive L) (halg : isAlgebraic L)
    (hall : ∀ p, p ∈ L.carrier → WAYBEL_7.isPseudoprime L p → WAYBEL_6.isPrime L p) :
    isArithmetic L :=
  (th20 hL halg).mpr (WAYBEL_7.th46 hL hC hdist (algebraic_isContinuous hL halg) hall)

/-! ## Closure Operators on Algebraic Lattices (Th23–Th25) -/

private theorem closure_apply_mem {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    {c x : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier) (hx : x ∈ L.carrier) :
    FUNCT_1.apply c x ∈ L.carrier := by
  have hr := (FUNCT_1.def3 hc.1.1.2).mpr ⟨x, (hc.2.1 hLne).symm ▸ hx, rfl⟩
  obtain ⟨_, hp⟩ := (RELAT_1.rng_iff c _).mp hr
  exact (ZFMISC_1.th87.mp (hc.1.2 _ hp)).2

private theorem closure_idemp {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    {c x : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hcl : WAYBEL_1.isClosure L c) (hx : x ∈ L.carrier) :
    FUNCT_1.apply c (FUNCT_1.apply c x) = FUNCT_1.apply c x := by
  have hdom : RELAT_1.dom c = L.carrier := hc.2.1 hLne
  have hcc : RELAT_1.comp c c = c := hcl.1.1
  calc FUNCT_1.apply c (FUNCT_1.apply c x)
      = FUNCT_1.apply (RELAT_1.comp c c) x := (FUNCT_1.th13 hc.1.1.2 hc.1.1.2 (hdom.symm ▸ hx)).symm
    _ = FUNCT_1.apply c x := by rw [hcc]

private theorem closure_infl {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    {c x : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hcl : WAYBEL_1.isClosure L c) (hx : x ∈ L.carrier) :
    x ≤[L] FUNCT_1.apply c x := by
  have hid : FUNCT_2.isFunctionOf (RELAT_1.id L.carrier) L.carrier L.carrier :=
    ⟨⟨FUNCT_1.id_isFunction L.carrier,
      fun p hp => by
        obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation L.carrier) p hp
        have ⟨ha, hab⟩ := (RELAT_1.def10 L.carrier a b).mp hp
        exact ZFMISC_1.th87.mpr ⟨ha, hab ▸ ha⟩⟩,
     fun _ => RELAT_1.id_dom L.carrier,
     fun h0 => absurd h0 hLne⟩
  have hle := (YELLOW_2.th9 hLne hid hc).mp hcl.2 x hx
  rwa [FUNCT_1.th18 hx] at hle

private theorem closure_mono {L : RelStr.{u}} {c x y : TarskiSet.{u}}
    (hcl : WAYBEL_1.isClosure L c) (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxy : x ≤[L] y) :
    FUNCT_1.apply c x ≤[L] FUNCT_1.apply c y :=
  hcl.1.2 x y hx hy hxy

private theorem closure_fix_of_mem_Image {L : RelStr.{u}} (hLne : L.carrier ≠ (∅ : TarskiSet.{u}))
    {c y : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hcl : WAYBEL_1.isClosure L c) (hy : y ∈ (YELLOW_2.Image L c).carrier) :
    FUNCT_1.apply c y = y := by
  obtain ⟨x, hxL, rfl⟩ := YELLOW_2.th10 hLne hc hy
  exact closure_idemp hLne hc hcl hxL

private theorem Image_sub_carrier {L : RelStr.{u}} {c : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier) :
    (YELLOW_2.Image L c).carrier ⊆ L.carrier := fun y hy => by
  obtain ⟨_, hp⟩ := (RELAT_1.rng_iff c y).mp hy
  exact (ZFMISC_1.th87.mp (hc.1.2 _ hp)).2

private theorem Image_le_iff {L : RelStr.{u}} {c a b : TarskiSet.{u}}
    (ha : a ∈ (YELLOW_2.Image L c).carrier) (hb : b ∈ (YELLOW_2.Image L c).carrier) :
    a ≤[YELLOW_2.Image L c] b ↔ a ≤[L] b := by
  change TARSKI.pair a b ∈ L.InternalRel ∩ ZFMISC_1.product (YELLOW_2.Image L c).carrier (YELLOW_2.Image L c).carrier ↔
    TARSKI.pair a b ∈ L.InternalRel
  rw [mem_binter_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, ZFMISC_1.th87.mpr ⟨ha, hb⟩⟩⟩

private theorem closure_image_directed_sup {L : RelStr.{u}} (hP : ORDERS_2.isPoset L)
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hup : WAYBEL_0.isUpComplete L)
    {c : TarskiSet.{u}} (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hcl : WAYBEL_1.isClosure L c) (hdsp : WAYBEL_0.isDirectedSupsPreserving L L c)
    {D : TarskiSet.{u}} (hDsub : D ⊆ (YELLOW_2.Image L c).carrier)
    (hDne : D ≠ (∅ : TarskiSet.{u})) (hDdir : WAYBEL_0.isDirected (YELLOW_2.Image L c) D) :
    YELLOW_0.exSupOf D (YELLOW_2.Image L c) ∧
      YELLOW_0.sup D (YELLOW_2.Image L c) = YELLOW_0.sup D L ∧
      YELLOW_0.sup D L ∈ (YELLOW_2.Image L c).carrier := by
  have hDsubL : D ⊆ L.carrier := XBOOLE_1.th1 hDsub (Image_sub_carrier hc)
  have hDdirL : WAYBEL_0.isDirected L D := fun a b _ _ ha hb => by
    obtain ⟨d, hdI, hdD, had, hbd⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
    exact ⟨d, Image_sub_carrier hc d hdI, hdD,
      (Image_le_iff (hDsub a ha) hdI).mp had, (Image_le_iff (hDsub b hb) hdI).mp hbd⟩
  have hexL : YELLOW_0.exSupOf D L := (YELLOW_0.th15 hP.2.2 D).mpr (hup D hDsubL hDne hDdirL)
  have himg_eq : RELAT_1.image c D = D := by
    have hdom : RELAT_1.dom c = L.carrier := hc.2.1 hLne
    apply TARSKI.extensionality; intro z
    rw [RELAT_1.def13]
    constructor
    · rintro ⟨a, hp, haD⟩
      have hval : z = FUNCT_1.apply c a := ((FUNCT_1.th1 hc.1.1.2).mp hp).2
      rw [closure_fix_of_mem_Image hLne hc hcl (hDsub a haD)] at hval
      exact hval.symm ▸ haD
    · intro hzD
      exact ⟨z, (FUNCT_1.th1 hc.1.1.2).mpr ⟨hdom.symm ▸ hDsubL z hzD,
        (closure_fix_of_mem_Image hLne hc hcl (hDsub z hzD)).symm⟩, hzD⟩
  have hpres := (hdsp D hDsubL hDne hDdirL hexL).2
  rw [himg_eq] at hpres
  have hsupL_mem : YELLOW_0.sup D L ∈ L.carrier := (YELLOW_0.def9 hexL).1
  have hsupL_in_Img : YELLOW_0.sup D L ∈ (YELLOW_2.Image L c).carrier := by
    rw [hpres]
    exact (FUNCT_1.def3 hc.1.1.2).mpr ⟨YELLOW_0.sup D L, (hc.2.1 hLne).symm ▸ hsupL_mem, rfl⟩
  have hPImg_anti : ORDERS_2.isAntisymmetric (YELLOW_2.Image L c) := fun a b ha hb hab hba =>
    hP.2.2 a b (Image_sub_carrier hc a ha) (Image_sub_carrier hc b hb)
      ((Image_le_iff ha hb).mp hab) ((Image_le_iff hb ha).mp hba)
  have h30 := (YELLOW_0.th30 hPImg_anti hsupL_in_Img D).mpr ⟨
    fun d hdI hdD => (Image_le_iff hdI hsupL_in_Img).mpr ((YELLOW_0.def9 hexL).2.1 d (Image_sub_carrier hc d hdI) hdD),
    fun u huI hub => (Image_le_iff hsupL_in_Img huI).mpr
      ((YELLOW_0.def9 hexL).2.2.1 u (Image_sub_carrier hc u huI) fun d _ hdD =>
        (Image_le_iff (hDsub d hdD) huI).mp (hub d (hDsub d hdD) hdD))⟩
  exact ⟨h30.2, h30.1.symm, hsupL_in_Img⟩

/-- WAYBEL_8:23: If c is a directed-sups-preserving closure on an algebraic LATTICE L,
then c.:(CompactSublatt L) ⊆ CompactSublatt (Image c). -/
theorem th23 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (halg : isAlgebraic L)
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) {c : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hcl : WAYBEL_1.isClosure L c) (hdsp : WAYBEL_0.isDirectedSupsPreserving L L c) :
    RELAT_1.image c (CompactSublatt L).carrier ⊆ (CompactSublatt (YELLOW_2.Image L c)).carrier := by
  have hP := hL.2.2
  intro y hy
  obtain ⟨k, hp, hkC⟩ := (RELAT_1.def13 c (CompactSublatt L).carrier y).mp hy
  have ⟨hkL, hkc⟩ := mem_CompactSublatt.mp hkC
  have hy_eq : y = FUNCT_1.apply c k := ((FUNCT_1.th1 hc.1.1.2).mp hp).2
  have hyImg : y ∈ (YELLOW_2.Image L c).carrier :=
    (RELAT_1.rng_iff c y).mpr ⟨k, hp⟩
  refine mem_CompactSublatt.mpr ⟨hyImg, fun D hDsub hDne hDdir hle => ?_⟩
  have ⟨_, hsup_eq, hsupImg⟩ := closure_image_directed_sup hP hLne halg.2.1 hc hcl hdsp hDsub hDne hDdir
  rw [hsup_eq] at hle
  have hleL : y ≤[L] YELLOW_0.sup D L := (Image_le_iff hyImg hsupImg).mp hle
  have hky : k ≤[L] y := hy_eq.symm ▸ closure_infl hLne hc hcl hkL
  have hkD : k ≤[L] YELLOW_0.sup D L := hP.2.1 _ _ _ hkL (Image_sub_carrier hc y hyImg) (Image_sub_carrier hc _ hsupImg) hky hleL
  have hDsubL : D ⊆ L.carrier := XBOOLE_1.th1 hDsub (Image_sub_carrier hc)
  have hDdirL : WAYBEL_0.isDirected L D := fun a b _ _ ha hb => by
    obtain ⟨d, hdI, hdD, had, hbd⟩ := hDdir a b (hDsub a ha) (hDsub b hb) ha hb
    exact ⟨d, Image_sub_carrier hc d hdI, hdD, (Image_le_iff (hDsub a ha) hdI).mp had, (Image_le_iff (hDsub b hb) hdI).mp hbd⟩
  obtain ⟨d, hdL, hdD, hkd⟩ := hkc D hDsubL hDne hDdirL hkD
  have hcd : FUNCT_1.apply c d = d := closure_fix_of_mem_Image hLne hc hcl (hDsub d hdD)
  have hyd : y ≤[L] d := by
    rw [hy_eq, ← hcd]; exact closure_mono hcl hkL hdL hkd
  exact ⟨d, hDsub d hdD, hdD, (Image_le_iff hyImg (hDsub d hdD)).mpr hyd⟩

/-- WAYBEL_8:24 (Proposition 4.9 (i)): If c is a directed-sups-preserving closure on an
algebraic LATTICE L, then Image c is an algebraic LATTICE. -/
theorem th24 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (halg : isAlgebraic L)
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) {c : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hcl : WAYBEL_1.isClosure L c) (hdsp : WAYBEL_0.isDirectedSupsPreserving L L c) :
    WAYBEL_0.isLATTICE (YELLOW_2.Image L c) ∧ isAlgebraic (YELLOW_2.Image L c) := by
  have hP := hL.2.2
  have hI := hL.1
  have hS := hL.2.1
  have hImg_ne : (YELLOW_2.Image L c).carrier ≠ (∅ : TarskiSet.{u}) :=
    YELLOW_2.Image_nonempty hLne hLne hc
  have hImgP : ORDERS_2.isPoset (YELLOW_2.Image L c) :=
    ⟨fun x hx => (Image_le_iff hx hx).mpr (hP.1 x (Image_sub_carrier hc x hx)),
     fun x y z hx hy hz hxy hyz => (Image_le_iff hx hz).mpr
       (hP.2.1 x y z (Image_sub_carrier hc x hx) (Image_sub_carrier hc y hy) (Image_sub_carrier hc z hz)
         ((Image_le_iff hx hy).mp hxy) ((Image_le_iff hy hz).mp hyz)),
     fun x y hx hy hxy hyx => hP.2.2 x y (Image_sub_carrier hc x hx) (Image_sub_carrier hc y hy)
       ((Image_le_iff hx hy).mp hxy) ((Image_le_iff hy hx).mp hyx)⟩
  -- Meet in Image c is the same as meet in L (since c(a ∧ b) ≤ c(a) = a and c(b) = b, so c(a ∧ b) = a ∧ b!)
  have hImgI : LATTICE3.withInfima (YELLOW_2.Image L c) := by
    refine ⟨hImg_ne, fun a b ha hb => ?_⟩
    have haL := Image_sub_carrier hc a ha
    have hbL := Image_sub_carrier hc b hb
    have hm := LATTICE3.posetMeet_spec hI haL hbL
    have hcm_le_a : FUNCT_1.apply c (LATTICE3.posetMeet L a b) ≤[L] a := by
      have h := closure_mono hcl hm.1 haL hm.2.1
      rwa [closure_fix_of_mem_Image hLne hc hcl ha] at h
    have hcm_le_b : FUNCT_1.apply c (LATTICE3.posetMeet L a b) ≤[L] b := by
      have h := closure_mono hcl hm.1 hbL hm.2.2.1
      rwa [closure_fix_of_mem_Image hLne hc hcl hb] at h
    have hcm_eq : FUNCT_1.apply c (LATTICE3.posetMeet L a b) = LATTICE3.posetMeet L a b :=
      hP.2.2 _ _ (closure_apply_mem hLne hc hm.1) hm.1
        (hm.2.2.2 _ (closure_apply_mem hLne hc hm.1) hcm_le_a hcm_le_b)
        (closure_infl hLne hc hcl hm.1)
    have hmImg : LATTICE3.posetMeet L a b ∈ (YELLOW_2.Image L c).carrier :=
      hcm_eq ▸ (FUNCT_1.def3 hc.1.1.2).mpr ⟨_, (hc.2.1 hLne).symm ▸ hm.1, rfl⟩
    exact ⟨LATTICE3.posetMeet L a b, hmImg, (Image_le_iff hmImg ha).mpr hm.2.1, (Image_le_iff hmImg hb).mpr hm.2.2.1,
      fun u hu hua hub => (Image_le_iff hu hmImg).mpr
        (hm.2.2.2 u (Image_sub_carrier hc u hu) ((Image_le_iff hu ha).mp hua) ((Image_le_iff hu hb).mp hub))⟩
  -- Join in Image c is c(a ∨ b)
  have hImgS : LATTICE3.withSuprema (YELLOW_2.Image L c) := by
    refine ⟨hImg_ne, fun a b ha hb => ?_⟩
    have haL := Image_sub_carrier hc a ha
    have hbL := Image_sub_carrier hc b hb
    have hj := LATTICE3.posetJoin_spec hS haL hbL
    let j := FUNCT_1.apply c (LATTICE3.posetJoin L a b)
    have hjL : j ∈ L.carrier := closure_apply_mem hLne hc hj.1
    have hjImg : j ∈ (YELLOW_2.Image L c).carrier :=
      (FUNCT_1.def3 hc.1.1.2).mpr ⟨_, (hc.2.1 hLne).symm ▸ hj.1, rfl⟩
    have hj_infl : LATTICE3.posetJoin L a b ≤[L] j := closure_infl hLne hc hcl hj.1
    refine ⟨j, hjImg,
      (Image_le_iff ha hjImg).mpr (hP.2.1 _ _ _ haL hj.1 hjL hj.2.1 hj_infl),
      (Image_le_iff hb hjImg).mpr (hP.2.1 _ _ _ hbL hj.1 hjL hj.2.2.1 hj_infl),
      fun u hu hau hbu => (Image_le_iff hjImg hu).mpr ?_⟩
    have huL := Image_sub_carrier hc u hu
    have hju : LATTICE3.posetJoin L a b ≤[L] u :=
      hj.2.2.2 u huL ((Image_le_iff ha hu).mp hau) ((Image_le_iff hb hu).mp hbu)
    exact (closure_fix_of_mem_Image hLne hc hcl hu) ▸ closure_mono hcl hj.1 huL hju
  have hImgLat : WAYBEL_0.isLATTICE (YELLOW_2.Image L c) := ⟨hImgI, hImgS, hImgP⟩
  have hImgUp : WAYBEL_0.isUpComplete (YELLOW_2.Image L c) := fun D hDsub hDne hDdir => by
    have ⟨hex, _, _⟩ := closure_image_directed_sup hP hLne halg.2.1 hc hcl hdsp hDsub hDne hDdir
    exact (YELLOW_0.th15 hImgP.2.2 D).mp hex
  have hcb_ne_dir : ∀ x, x ∈ (YELLOW_2.Image L c).carrier →
      compactbelow (YELLOW_2.Image L c) x ≠ (∅ : TarskiSet.{u}) ∧
        WAYBEL_0.isDirected (YELLOW_2.Image L c) (compactbelow (YELLOW_2.Image L c) x) := by
    intro x hx
    have hxL := Image_sub_carrier hc x hx
    have hcx : FUNCT_1.apply c x = x := closure_fix_of_mem_Image hLne hc hcl hx
    constructor
    · obtain ⟨k, hkcb⟩ := XBOOLE_0.th7 (halg.1 x hxL).1
      have ⟨hkL, hkx, hkc⟩ := (AXIOMS.sep_iff _ _ k).mp hkcb
      have hck_in_C : FUNCT_1.apply c k ∈ (CompactSublatt (YELLOW_2.Image L c)).carrier :=
        th23 hL halg hLne hc hcl hdsp _ ((RELAT_1.def13 c _ _).mpr
          ⟨k, (FUNCT_1.th1 hc.1.1.2).mpr ⟨(hc.2.1 hLne).symm ▸ hkL, rfl⟩, mem_CompactSublatt.mpr ⟨hkL, hkc⟩⟩)
      have ⟨hckImg, hckc⟩ := mem_CompactSublatt.mp hck_in_C
      have hck_le_x : FUNCT_1.apply c k ≤[YELLOW_2.Image L c] x :=
        (Image_le_iff hckImg hx).mpr (hcx ▸ closure_mono hcl hkL hxL hkx)
      intro h0
      have hmem : FUNCT_1.apply c k ∈ compactbelow (YELLOW_2.Image L c) x :=
        (th4 hckImg).mpr ⟨hck_le_x, hckc⟩
      rw [h0] at hmem; exact not_mem_empty _ hmem
    · intro a b haI hbI ha hb
      have ⟨hax, hac⟩ := (th4 haI).mp ha
      have ⟨hbx, hbc⟩ := (th4 hbI).mp hb
      have hj := LATTICE3.posetJoin_spec hImgS haI hbI
      exact ⟨LATTICE3.posetJoin (YELLOW_2.Image L c) a b, hj.1,
        (th4 hj.1).mpr ⟨hj.2.2.2 x hx hax hbx, compact_join_compact hImgP hImgS haI hbI hac hbc⟩,
        hj.2.1, hj.2.2.1⟩
  have hAxK : isSatisfyingAxiomK (YELLOW_2.Image L c) := by
    intro x hx
    have hxL := Image_sub_carrier hc x hx
    have hcx : FUNCT_1.apply c x = x := closure_fix_of_mem_Image hLne hc hcl hx
    have hcbImg_sub : compactbelow (YELLOW_2.Image L c) x ⊆ (YELLOW_2.Image L c).carrier :=
      fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have ⟨hexImg, hsup_eq, hsupImg⟩ :=
      closure_image_directed_sup hP hLne halg.2.1 hc hcl hdsp hcbImg_sub (hcb_ne_dir x hx).1 (hcb_ne_dir x hx).2
    have hle1 : YELLOW_0.sup (compactbelow (YELLOW_2.Image L c) x) (YELLOW_2.Image L c) ≤[YELLOW_2.Image L c] x :=
      (YELLOW_0.def9 hexImg).2.2.1 x hx fun y hyI hycb => ((th4 hyI).mp hycb).1
    -- For every k ∈ compactbelow L x, c(k) ∈ compactbelow (Image c) x and k ≤ c(k) ≤ sup (compactbelow (Image c) x)
    have hcbL_sub : compactbelow L x ⊆ L.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hexL : YELLOW_0.exSupOf (compactbelow L x) L :=
      (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ hcbL_sub (halg.1 x hxL).1 (halg.1 x hxL).2)
    have hle2L : x ≤[L] YELLOW_0.sup (compactbelow (YELLOW_2.Image L c) x) L := by
      have h := (YELLOW_0.def9 hexL).2.2.1 _ (Image_sub_carrier hc _ hsupImg) fun k hkL hkcb => by
        have ⟨hkx, hkc⟩ := (th4 hkL).mp hkcb
        have hck_in_C : FUNCT_1.apply c k ∈ (CompactSublatt (YELLOW_2.Image L c)).carrier :=
          th23 hL halg hLne hc hcl hdsp _ ((RELAT_1.def13 c _ _).mpr
            ⟨k, (FUNCT_1.th1 hc.1.1.2).mpr ⟨(hc.2.1 hLne).symm ▸ hkL, rfl⟩, mem_CompactSublatt.mpr ⟨hkL, hkc⟩⟩)
        have ⟨hckImg, hckc⟩ := mem_CompactSublatt.mp hck_in_C
        have hck_cb : FUNCT_1.apply c k ∈ compactbelow (YELLOW_2.Image L c) x :=
          (th4 hckImg).mpr ⟨(Image_le_iff hckImg hx).mpr (hcx ▸ closure_mono hcl hkL hxL hkx), hckc⟩
        have hck_le_sup : FUNCT_1.apply c k ≤[L] YELLOW_0.sup (compactbelow (YELLOW_2.Image L c) x) L :=
          hsup_eq ▸ (Image_le_iff hckImg (hsup_eq.symm ▸ hsupImg)).mp ((YELLOW_0.def9 hexImg).2.1 _ hckImg hck_cb)
        exact hP.2.1 k _ _ hkL (closure_apply_mem hLne hc hkL) (Image_sub_carrier hc _ hsupImg)
          (closure_infl hLne hc hcl hkL) hck_le_sup
      rwa [← halg.2.2 x hxL] at h
    have hle2 : x ≤[YELLOW_2.Image L c] YELLOW_0.sup (compactbelow (YELLOW_2.Image L c) x) (YELLOW_2.Image L c) := by
      rw [hsup_eq]; exact (Image_le_iff hx hsupImg).mpr hle2L
    exact hImgP.2.2 x _ hx (YELLOW_0.def9 hexImg).1 hle2 hle1
  exact ⟨hImgLat, hcb_ne_dir, hImgUp, hAxK⟩

/-- WAYBEL_8:25 (Proposition 4.9 (ii)): If c is a directed-sups-preserving closure on an
algebraic LATTICE L, then c.:(CompactSublatt L) = CompactSublatt (Image c). -/
theorem th25 {L : RelStr.{u}} (hL : WAYBEL_0.isLATTICE L) (halg : isAlgebraic L)
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) {c : TarskiSet.{u}}
    (hc : FUNCT_2.isFunctionOf c L.carrier L.carrier)
    (hcl : WAYBEL_1.isClosure L c) (hdsp : WAYBEL_0.isDirectedSupsPreserving L L c) :
    RELAT_1.image c (CompactSublatt L).carrier = (CompactSublatt (YELLOW_2.Image L c)).carrier := by
  have hP := hL.2.2
  apply TARSKI.extensionality; intro y
  constructor
  · exact th23 hL halg hLne hc hcl hdsp y
  · intro hyC
    have ⟨hyImg, hyc⟩ := mem_CompactSublatt.mp hyC
    have hyL := Image_sub_carrier hc y hyImg
    have hcy : FUNCT_1.apply c y = y := closure_fix_of_mem_Image hLne hc hcl hyImg
    -- Let D = c.:(compactbelow L y) ⊆ Image c; it is directed with sup = c(sup (compactbelow L y)) = c(y) = y!
    let D := RELAT_1.image c (compactbelow L y)
    have hcb_sub : compactbelow L y ⊆ L.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hDsub : D ⊆ (YELLOW_2.Image L c).carrier := fun z hz => by
      obtain ⟨k, hp, _⟩ := (RELAT_1.def13 c _ z).mp hz
      exact (RELAT_1.rng_iff c z).mpr ⟨k, hp⟩
    have hDne : D ≠ (∅ : TarskiSet.{u}) := by
      obtain ⟨k, hkcb⟩ := XBOOLE_0.th7 (halg.1 y hyL).1
      have hkL := hcb_sub k hkcb
      intro h0
      have hm : FUNCT_1.apply c k ∈ D := (RELAT_1.def13 c _ _).mpr
        ⟨k, (FUNCT_1.th1 hc.1.1.2).mpr ⟨(hc.2.1 hLne).symm ▸ hkL, rfl⟩, hkcb⟩
      rw [h0] at hm; exact not_mem_empty _ hm
    have hDdir : WAYBEL_0.isDirected (YELLOW_2.Image L c) D := by
      intro a b _ _ ha hb
      obtain ⟨k1, hp1, hk1⟩ := (RELAT_1.def13 c _ a).mp ha
      obtain ⟨k2, hp2, hk2⟩ := (RELAT_1.def13 c _ b).mp hb
      have hk1L := hcb_sub k1 hk1
      have hk2L := hcb_sub k2 hk2
      have ha_eq : a = FUNCT_1.apply c k1 := ((FUNCT_1.th1 hc.1.1.2).mp hp1).2
      have hb_eq : b = FUNCT_1.apply c k2 := ((FUNCT_1.th1 hc.1.1.2).mp hp2).2
      obtain ⟨k, hkL, hkcb, hk1k, hk2k⟩ := (halg.1 y hyL).2 k1 k2 hk1L hk2L hk1 hk2
      have hckD : FUNCT_1.apply c k ∈ D := (RELAT_1.def13 c _ _).mpr
        ⟨k, (FUNCT_1.th1 hc.1.1.2).mpr ⟨(hc.2.1 hLne).symm ▸ hkL, rfl⟩, hkcb⟩
      exact ⟨FUNCT_1.apply c k, hDsub _ hckD, hckD,
        (Image_le_iff (hDsub a ha) (hDsub _ hckD)).mpr (ha_eq.symm ▸ closure_mono hcl hk1L hkL hk1k),
        (Image_le_iff (hDsub b hb) (hDsub _ hckD)).mpr (hb_eq.symm ▸ closure_mono hcl hk2L hkL hk2k)⟩
    have hexCB : YELLOW_0.exSupOf (compactbelow L y) L :=
      (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ hcb_sub (halg.1 y hyL).1 (halg.1 y hyL).2)
    have hsupD_L : YELLOW_0.sup D L = y := by
      have hpres := (hdsp (compactbelow L y) hcb_sub (halg.1 y hyL).1 (halg.1 y hyL).2 hexCB).2
      rw [← halg.2.2 y hyL, hcy] at hpres
      exact hpres
    have ⟨_, hsup_eq, hsupImg⟩ := closure_image_directed_sup hP hLne halg.2.1 hc hcl hdsp hDsub hDne hDdir
    have hyle : y ≤[YELLOW_2.Image L c] YELLOW_0.sup D (YELLOW_2.Image L c) := by
      rw [hsup_eq, hsupD_L]; exact (Image_le_iff hyImg hyImg).mpr (hP.1 y hyL)
    obtain ⟨d, hdImg, hdD, hyd⟩ := hyc D hDsub hDne hDdir hyle
    obtain ⟨k, hp, hkcb⟩ := (RELAT_1.def13 c _ d).mp hdD
    have ⟨hkL, hky, hkc⟩ := (AXIOMS.sep_iff _ _ k).mp hkcb
    have hd_eq : d = FUNCT_1.apply c k := ((FUNCT_1.th1 hc.1.1.2).mp hp).2
    have hdy : d ≤[L] y := by
      rw [hd_eq, ← hcy]; exact closure_mono hcl hkL hyL hky
    have hyd_eq : y = d := hP.2.2 y d hyL (Image_sub_carrier hc d hdImg) ((Image_le_iff hyImg hdImg).mp hyd) hdy
    exact (RELAT_1.def13 c _ y).mpr ⟨k, hyd_eq.symm ▸ hp, mem_CompactSublatt.mpr ⟨hkL, hkc⟩⟩

/-! ## Algebraicity of BoolePoset X (Th26–Th31) -/

/-- WAYBEL_8:26: x ∈ BoolePoset X ↔ x ⊆ X. -/
theorem th26 {X x : TarskiSet.{u}} :
    x ∈ (YELLOW_1.BoolePoset X).carrier ↔ x ⊆ X := by
  rw [BoolePoset_carrier, mem_bool_iff]

private theorem BoolePoset_sup_eq_union {X D : TarskiSet.{u}}
    (hD : D ⊆ (YELLOW_1.BoolePoset X).carrier) :
    YELLOW_0.exSupOf D (YELLOW_1.BoolePoset X) ∧
      YELLOW_0.sup D (YELLOW_1.BoolePoset X) = TARSKI.union D := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have hUsub : TARSKI.union D ⊆ X := fun z hz => by
    obtain ⟨A, hzA, hAD⟩ := (TARSKI.def4 D z).mp hz
    exact (th26.mp (hD A hAD)) z hzA
  have hUmem : TARSKI.union D ∈ (YELLOW_1.BoolePoset X).carrier := th26.mpr hUsub
  have h30 := (YELLOW_0.th30 hB.1.2.2.2.2 hUmem D).mpr ⟨
    fun A hA hAD => BoolePoset_le.mpr ⟨th26.mp hA, hUsub, fun z hz => (TARSKI.def4 D z).mpr ⟨A, hz, hAD⟩⟩,
    fun C hC hCb => BoolePoset_le.mpr ⟨hUsub, th26.mp hC, fun z hz => by
      obtain ⟨A, hzA, hAD⟩ := (TARSKI.def4 D z).mp hz
      exact (BoolePoset_le.mp (hCb A (hD A hAD) hAD)).2.2 z hzA⟩⟩
  exact ⟨h30.2, h30.1.symm⟩

/-- WAYBEL_8:27: In BoolePoset X, x ≪ y ↔ every cover of y by subsets of X has a finite subcover of x. -/
theorem th27 {X x y : TarskiSet.{u}}
    (hx : x ∈ (YELLOW_1.BoolePoset X).carrier) (hy : y ∈ (YELLOW_1.BoolePoset X).carrier) :
    x ≪[YELLOW_1.BoolePoset X] y ↔
      ∀ Y, Y ⊆ ZFMISC_1.bool X → y ⊆ TARSKI.union Y →
        ∃ Z, FINSET_1.isFinite Z ∧ Z ⊆ Y ∧ x ⊆ TARSKI.union Z := by
  constructor
  · intro hwb Y hY hyY
    let D := AXIOMS.sep (ZFMISC_1.bool X) (fun u => ∃ Z, FINSET_1.isFinite Z ∧ Z ⊆ Y ∧ u = TARSKI.union Z)
    have hDsub : D ⊆ (YELLOW_1.BoolePoset X).carrier := by
      rw [BoolePoset_carrier]; exact fun u hu => ((AXIOMS.sep_iff _ _ u).mp hu).1
    have hDne : D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have hm : (∅ : TarskiSet.{u}) ∈ D := (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr XBOOLE_1.th2, ∅, FINSET_1.empty_isFinite,
         fun _ h => (not_mem_empty _ h).elim, ZFMISC_1.th2.symm⟩
      rw [h0] at hm; exact not_mem_empty _ hm
    have hDdir : WAYBEL_0.isDirected (YELLOW_1.BoolePoset X) D := by
      intro a b _ _ ha hb
      obtain ⟨_, Z1, hZ1f, hZ1Y, rfl⟩ := (AXIOMS.sep_iff _ _ a).mp ha
      obtain ⟨_, Z2, hZ2f, hZ2Y, rfl⟩ := (AXIOMS.sep_iff _ _ b).mp hb
      have hZ12 : Z1 ∪ Z2 ⊆ Y := XBOOLE_1.th8 hZ1Y hZ2Y
      have huSub : TARSKI.union (Z1 ∪ Z2) ⊆ X := fun z hz => by
        obtain ⟨A, hzA, hA12⟩ := (TARSKI.def4 (Z1 ∪ Z2) z).mp hz
        exact (mem_bool_iff.mp (hY A (hZ12 A hA12))) z hzA
      have huD : TARSKI.union (Z1 ∪ Z2) ∈ D := (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr huSub, Z1 ∪ Z2, FINSET_1.union_isFinite hZ1f hZ2f, hZ12, rfl⟩
      refine ⟨TARSKI.union (Z1 ∪ Z2), hDsub _ huD, huD,
        BoolePoset_le.mpr ⟨mem_bool_iff.mp ((AXIOMS.sep_iff _ _ _).mp ha).1, huSub, fun z hz => by
          obtain ⟨A, hzA, hA1⟩ := (TARSKI.def4 Z1 z).mp hz
          exact (TARSKI.def4 (Z1 ∪ Z2) z).mpr ⟨A, hzA, mem_bunion_iff.mpr (Or.inl hA1)⟩⟩,
        BoolePoset_le.mpr ⟨mem_bool_iff.mp ((AXIOMS.sep_iff _ _ _).mp hb).1, huSub, fun z hz => by
          obtain ⟨A, hzA, hA2⟩ := (TARSKI.def4 Z2 z).mp hz
          exact (TARSKI.def4 (Z1 ∪ Z2) z).mpr ⟨A, hzA, mem_bunion_iff.mpr (Or.inr hA2)⟩⟩⟩
    have ⟨_, hsupD⟩ := BoolePoset_sup_eq_union hDsub
    have hyD : y ⊆ TARSKI.union D := fun z hzy => by
      obtain ⟨A, hzA, hAY⟩ := (TARSKI.def4 Y z).mp (hyY z hzy)
      have hAD : A ∈ D := (AXIOMS.sep_iff _ _ _).mpr
        ⟨hY A hAY, TARSKI.singleton A, FINSET_1.singleton_isFinite A,
         fun w hw => (mem_singleton_iff.mp hw) ▸ hAY, ZFMISC_1.th25.symm⟩
      exact (TARSKI.def4 D z).mpr ⟨A, hzA, hAD⟩
    have hle : ORDERS_2.le (YELLOW_1.BoolePoset X) y (YELLOW_0.sup D (YELLOW_1.BoolePoset X)) := by
      rw [hsupD]
      exact BoolePoset_le.mpr ⟨th26.mp hy, fun z hz => by
        obtain ⟨A, hzA, hAD⟩ := (TARSKI.def4 D z).mp hz
        exact (th26.mp (hDsub A hAD)) z hzA, hyD⟩
    obtain ⟨d, _, hdD, hxd⟩ := hwb D hDsub hDne hDdir hle
    obtain ⟨_, Z, hZf, hZY, rfl⟩ := (AXIOMS.sep_iff _ _ d).mp hdD
    exact ⟨Z, hZf, hZY, (BoolePoset_le.mp hxd).2.2⟩
  · intro hall D hDsub hDne hDdir hle
    have ⟨_, hsupD⟩ := BoolePoset_sup_eq_union hDsub
    rw [hsupD] at hle
    have hDbool : D ⊆ ZFMISC_1.bool X := by rw [← BoolePoset_carrier]; exact hDsub
    obtain ⟨Z, hZf, hZD, hxZ⟩ := hall D hDbool (BoolePoset_le.mp hle).2.2
    have hexD : ∃ d, d ∈ D ∧ TARSKI.union Z ⊆ d := by
      apply FINSET_1.sch_Finite (A := Z) (fun B => ∃ d, d ∈ D ∧ TARSKI.union B ⊆ d) hZf
      · obtain ⟨d, hdD⟩ := XBOOLE_0.th7 hDne
        exact ⟨d, hdD, by rw [ZFMISC_1.th2]; exact XBOOLE_1.th2⟩
      · intro a B haZ _ ⟨d, hdD, hBd⟩
        obtain ⟨e, _, heD, hde, hae⟩ := hDdir d a (hDsub d hdD) (hDsub a (hZD a haZ)) hdD (hZD a haZ)
        refine ⟨e, heD, ?_⟩
        rw [ZFMISC_1.th78, ZFMISC_1.th25]
        exact XBOOLE_1.th8 (XBOOLE_1.th1 hBd (BoolePoset_le.mp hde).2.2) (BoolePoset_le.mp hae).2.2
    obtain ⟨d, hdD, hZd⟩ := hexD
    exact ⟨d, hDsub d hdD, hdD, BoolePoset_le.mpr ⟨th26.mp hx, th26.mp (hDsub d hdD), XBOOLE_1.th1 hxZ hZd⟩⟩

/-- WAYBEL_8:28: In BoolePoset X, x is finite ↔ x is compact. -/
theorem th28 {X x : TarskiSet.{u}} (hx : x ∈ (YELLOW_1.BoolePoset X).carrier) :
    FINSET_1.isFinite x ↔ WAYBEL_3.isCompact (YELLOW_1.BoolePoset X) x := by
  constructor
  · intro hxfin
    apply (th27 hx hx).mpr
    intro Y _ hxY
    -- By finite induction on x, for every B ⊆ x there is a finite Z ⊆ Y with B ⊆ ⋃ Z
    apply FINSET_1.sch_Finite (A := x) (fun B => ∃ Z, FINSET_1.isFinite Z ∧ Z ⊆ Y ∧ B ⊆ TARSKI.union Z) hxfin
    · exact ⟨∅, FINSET_1.empty_isFinite, fun _ h => (not_mem_empty _ h).elim, XBOOLE_1.th2⟩
    · intro a B hax _ ⟨Z, hZf, hZY, hBZ⟩
      obtain ⟨A, haA, hAY⟩ := (TARSKI.def4 Y a).mp (hxY a hax)
      refine ⟨Z ∪ TARSKI.singleton A, FINSET_1.union_isFinite hZf (FINSET_1.singleton_isFinite A),
        XBOOLE_1.th8 hZY (fun w hw => (mem_singleton_iff.mp hw) ▸ hAY), fun z hz => ?_⟩
      rw [ZFMISC_1.th78, ZFMISC_1.th25]
      rcases mem_bunion_iff.mp hz with hzB | hza
      · exact mem_bunion_iff.mpr (Or.inl (hBZ z hzB))
      · exact mem_bunion_iff.mpr (Or.inr ((mem_singleton_iff.mp hza) ▸ haA))
  · intro hxc
    -- Cover x by { {a} | a ∈ x }
    let Y := AXIOMS.sep (ZFMISC_1.bool X) (fun s => ∃ a, a ∈ x ∧ s = TARSKI.singleton a)
    have hYbool : Y ⊆ ZFMISC_1.bool X := fun s hs => ((AXIOMS.sep_iff _ _ s).mp hs).1
    have hxY : x ⊆ TARSKI.union Y := fun a hax => by
      have haX := (th26.mp hx) a hax
      have hsY : TARSKI.singleton a ∈ Y := (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr (fun z hz => (mem_singleton_iff.mp hz) ▸ haX), a, hax, rfl⟩
      exact (TARSKI.def4 Y a).mpr ⟨TARSKI.singleton a, mem_singleton_iff.mpr rfl, hsY⟩
    obtain ⟨Z, hZf, hZY, hxZ⟩ := (th27 hx hx).mp hxc Y hYbool hxY
    have hUZfin : FINSET_1.isFinite (TARSKI.union Z) :=
      FINSET_1.lm3 hZf fun s hsZ => by
        obtain ⟨_, a, _, rfl⟩ := (AXIOMS.sep_iff _ _ s).mp (hZY s hsZ)
        exact FINSET_1.singleton_isFinite a
    exact FINSET_1.subset_isFinite hxZ hUZfin

/-- WAYBEL_8:29: In BoolePoset X, compactbelow x = { y ⊆ x | y is finite }. -/
theorem th29 {X x : TarskiSet.{u}} (hx : x ∈ (YELLOW_1.BoolePoset X).carrier) :
    compactbelow (YELLOW_1.BoolePoset X) x =
      AXIOMS.sep (ZFMISC_1.bool x) (fun y => FINSET_1.isFinite y) := by
  apply TARSKI.extensionality; intro y
  unfold compactbelow
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff, mem_bool_iff]
  constructor
  · rintro ⟨hyL, hyx, hyc⟩
    exact ⟨(BoolePoset_le.mp hyx).2.2, (th28 hyL).mpr hyc⟩
  · rintro ⟨hyx, hyfin⟩
    have hyL : y ∈ (YELLOW_1.BoolePoset X).carrier := th26.mpr (XBOOLE_1.th1 hyx (th26.mp hx))
    exact ⟨hyL, BoolePoset_le.mpr ⟨th26.mp hyL, th26.mp hx, hyx⟩, (th28 hyL).mp hyfin⟩

/-- WAYBEL_8:30: For F ⊆ X, F ∈ CompactSublatt (BoolePoset X) ↔ F is finite. -/
theorem th30 {X F : TarskiSet.{u}} (hF : F ⊆ X) :
    F ∈ (CompactSublatt (YELLOW_1.BoolePoset X)).carrier ↔ FINSET_1.isFinite F := by
  have hFL : F ∈ (YELLOW_1.BoolePoset X).carrier := th26.mpr hF
  rw [mem_CompactSublatt]
  exact ⟨fun h => (th28 hFL).mpr h.2, fun hfin => ⟨hFL, (th28 hFL).mp hfin⟩⟩

/-- Registration: In BoolePoset X, compactbelow x is lower and directed. -/
theorem BoolePoset_compactbelow_lower_directed {X x : TarskiSet.{u}}
    (hx : x ∈ (YELLOW_1.BoolePoset X).carrier) :
    WAYBEL_0.isLower (YELLOW_1.BoolePoset X) (compactbelow (YELLOW_1.BoolePoset X) x) ∧
      WAYBEL_0.isDirected (YELLOW_1.BoolePoset X) (compactbelow (YELLOW_1.BoolePoset X) x) := by
  rw [th29 hx]
  constructor
  · intro a b _ hbL ha hba
    have ⟨hax, haf⟩ := (AXIOMS.sep_iff _ _ a).mp ha
    have hba' := (BoolePoset_le.mp hba).2.2
    exact (AXIOMS.sep_iff _ _ b).mpr
      ⟨mem_bool_iff.mpr (XBOOLE_1.th1 hba' (mem_bool_iff.mp hax)), FINSET_1.subset_isFinite hba' haf⟩
  · intro a b haL hbL ha hb
    have ⟨hax, haf⟩ := (AXIOMS.sep_iff _ _ a).mp ha
    have ⟨hbx, hbf⟩ := (AXIOMS.sep_iff _ _ b).mp hb
    have habx : a ∪ b ⊆ x := XBOOLE_1.th8 (mem_bool_iff.mp hax) (mem_bool_iff.mp hbx)
    have habX : a ∪ b ⊆ X := XBOOLE_1.th1 habx (th26.mp hx)
    exact ⟨a ∪ b, th26.mpr habX,
      (AXIOMS.sep_iff _ _ _).mpr ⟨mem_bool_iff.mpr habx, FINSET_1.union_isFinite haf hbf⟩,
      BoolePoset_le.mpr ⟨th26.mp haL, habX, XBOOLE_1.th7⟩,
      BoolePoset_le.mpr ⟨th26.mp hbL, habX, fun _ h => mem_bunion_iff.mpr (Or.inr h)⟩⟩

/-- WAYBEL_8:31 (Examples 4.11 (1b)): BoolePoset X is algebraic. -/
theorem th31 (X : TarskiSet.{u}) : isAlgebraic (YELLOW_1.BoolePoset X) := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  refine ⟨fun x hx => ⟨compactbelow_nonempty hB.2.1.1 hB.1.2.2.2.2 hx,
      (BoolePoset_compactbelow_lower_directed hx).2⟩,
    fun D hDsub _ _ => (YELLOW_0.th15 hB.1.2.2.2.2 D).mp (BoolePoset_sup_eq_union hDsub).1,
    fun x hx => ?_⟩
  have hcb_sub : compactbelow (YELLOW_1.BoolePoset X) x ⊆ (YELLOW_1.BoolePoset X).carrier :=
    fun y hy => ((AXIOMS.sep_iff _ _ y).mp hy).1
  rw [(BoolePoset_sup_eq_union hcb_sub).2, th29 hx]
  apply TARSKI.extensionality; intro a
  constructor
  · intro hax
    have hs : TARSKI.singleton a ∈ AXIOMS.sep (ZFMISC_1.bool x) (fun y => FINSET_1.isFinite y) :=
      (AXIOMS.sep_iff _ _ _).mpr
        ⟨mem_bool_iff.mpr (fun z hz => (mem_singleton_iff.mp hz) ▸ hax), FINSET_1.singleton_isFinite a⟩
    exact (TARSKI.def4 _ a).mpr ⟨TARSKI.singleton a, mem_singleton_iff.mpr rfl, hs⟩
  · intro ha
    obtain ⟨y, hay, hy⟩ := (TARSKI.def4 _ a).mp ha
    exact (mem_bool_iff.mp ((AXIOMS.sep_iff _ _ y).mp hy).1) a hay

end WAYBEL_8
