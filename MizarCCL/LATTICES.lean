/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.CARD_1
public import MizarCCL.STRUCT_0

/-!
# LATTICES — Introduction to Lattice Theory

1–1 translation of Mizar's `LATTICES` (`vendor/mml/lattices.miz`,
*Introduction to Lattice Theory*, by Stanisław Żukowski).

Covers:
- Structures: `MeetSemiLattStr` (`Meet-SemiLattStr`), `JoinSemiLattStr` (`Join-SemiLattStr`),
  `LattStr` extending both over `STRUCT_0.OneSorted`
- Operations & order: `join` (`a "\/" b`), `meet` (`a "/\" b`), `le` (`a [= b`, `Def3`)
- Lattice attributes & modes: `isJoinCommutative`, `isJoinAssociative`,
  `isMeetCommutative`, `isMeetAssociative`, `isMeetAbsorbing`, `isJoinAbsorbing`,
  `isLatticeLike`, `isLattice`, `isDistributive`, `isModular`,
  `isLowerBounded`, `isUpperBounded`, `isBounded`, `Bottom`, `Top`,
  `isComplementOf`, `isComplemented`, `isBoolean`, `compl` (`x``),
  and subset attributes `isInitial`, `isFinal`, `isMeetClosed`, `isJoinClosed`
- All cluster registrations and all 25 active theorems (`th3`–`th27`, skipping
  Mizar-canceled `th1`–`th2`).
-/

@[expose] public section

namespace LATTICES

open TARSKI XBOOLE_0 ZFMISC_1 SUBSET_1 FUNCT_1 FUNCT_2 BINOP_1 FUNCOP_1 STRUCT_0

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem nonempty_exists {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

-- ============================================================================
-- Structures
-- ============================================================================

/-- Mizar `Meet-SemiLattStr`: 1-sorted structure with meet binary operation. -/
structure MeetSemiLattStr extends STRUCT_0.OneSorted.{u} where
  L_meet : TarskiSet.{u}
  hMeet : BINOP_1.isBinOp L_meet carrier

/-- Mizar `Join-SemiLattStr`: 1-sorted structure with join binary operation. -/
structure JoinSemiLattStr extends STRUCT_0.OneSorted.{u} where
  L_join : TarskiSet.{u}
  hJoin : BINOP_1.isBinOp L_join carrier

/-- Mizar `LattStr`: structure with both join and meet binary operations. -/
structure LattStr extends MeetSemiLattStr.{u}, JoinSemiLattStr.{u}

/-- Helper: 1-element carrier `{∅}` with constant binary operation. -/
private noncomputable def oneBinOp : TarskiSet.{u} :=
  FUNCOP_1.mapsTo (ZFMISC_1.product (TARSKI.singleton (∅ : TarskiSet.{u}))
    (TARSKI.singleton (∅ : TarskiSet.{u}))) (∅ : TarskiSet.{u})

private theorem oneBinOp_isBinOp :
    BINOP_1.isBinOp (oneBinOp : TarskiSet.{u}) (TARSKI.singleton (∅ : TarskiSet.{u})) :=
  FUNCOP_1.mapsTo_isFunctionOf_singleton _ (∅ : TarskiSet.{u})

/-- Registration: existence of 1-element `JoinSemiLattStr`, `MeetSemiLattStr`, `LattStr`. -/
theorem exists_oneElem_JoinSemiLattStr :
    ∃ L : JoinSemiLattStr.{u},
      ¬ STRUCT_0.isEmpty L.toOneSorted ∧ STRUCT_0.isTrivial L.toOneSorted := by
  let L : JoinSemiLattStr.{u} :=
    { carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      L_join := oneBinOp
      hJoin := oneBinOp_isBinOp }
  refine ⟨L, ?_, ?_⟩
  · intro h
    have hm : (∅ : TarskiSet.{u}) ∈ L.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    exact not_mem_empty ∅ (Eq.subst (motive := fun s => (∅ : TarskiSet.{u}) ∈ s) h hm)
  · intro x y hx hy
    exact ((TARSKI.def1 _ x).mp hx).trans ((TARSKI.def1 _ y).mp hy).symm

theorem exists_oneElem_MeetSemiLattStr :
    ∃ L : MeetSemiLattStr.{u},
      ¬ STRUCT_0.isEmpty L.toOneSorted ∧ STRUCT_0.isTrivial L.toOneSorted := by
  let L : MeetSemiLattStr.{u} :=
    { carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      L_meet := oneBinOp
      hMeet := oneBinOp_isBinOp }
  refine ⟨L, ?_, ?_⟩
  · intro h
    have hm : (∅ : TarskiSet.{u}) ∈ L.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    exact not_mem_empty ∅ (Eq.subst (motive := fun s => (∅ : TarskiSet.{u}) ∈ s) h hm)
  · intro x y hx hy
    exact ((TARSKI.def1 _ x).mp hx).trans ((TARSKI.def1 _ y).mp hy).symm

theorem exists_oneElem_LattStr :
    ∃ L : LattStr.{u},
      ¬ STRUCT_0.isEmpty L.toOneSorted ∧ STRUCT_0.isTrivial L.toOneSorted := by
  let L : LattStr.{u} :=
    { carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      L_meet := oneBinOp
      hMeet := oneBinOp_isBinOp
      L_join := oneBinOp
      hJoin := oneBinOp_isBinOp }
  refine ⟨L, ?_, ?_⟩
  · intro h
    have hm : (∅ : TarskiSet.{u}) ∈ L.carrier := (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl
    exact not_mem_empty ∅ (Eq.subst (motive := fun s => (∅ : TarskiSet.{u}) ∈ s) h hm)
  · intro x y hx hy
    exact ((TARSKI.def1 _ x).mp hx).trans ((TARSKI.def1 _ y).mp hy).symm

-- ============================================================================
-- Operations & Partial Order (Def1–Def3)
-- ============================================================================

/-- Mizar `LATTICES:def 1`: `p "\/" q = (the L_join of G).(p, q)`. -/
noncomputable def join (G : JoinSemiLattStr.{u}) (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply G.L_join (TARSKI.pair p q)

/-- Mizar `LATTICES:def 2`: `p "/\" q = (the L_meet of G).(p, q)`. -/
noncomputable def meet (G : MeetSemiLattStr.{u}) (p q : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply G.L_meet (TARSKI.pair p q)

theorem join_mem {G : JoinSemiLattStr.{u}} (hne : ¬ STRUCT_0.isEmpty G.toOneSorted)
    {p q : TarskiSet.{u}} (hp : p ∈ G.carrier) (hq : q ∈ G.carrier) :
    join G p q ∈ G.carrier :=
  FUNCT_2.th5 G.hJoin hne (ZFMISC_1.th87.mpr ⟨hp, hq⟩)

theorem meet_mem {G : MeetSemiLattStr.{u}} (hne : ¬ STRUCT_0.isEmpty G.toOneSorted)
    {p q : TarskiSet.{u}} (hp : p ∈ G.carrier) (hq : q ∈ G.carrier) :
    meet G p q ∈ G.carrier :=
  FUNCT_2.th5 G.hMeet hne (ZFMISC_1.th87.mpr ⟨hp, hq⟩)

/-- Mizar `LATTICES:def 3`: `p [= q iff p "\/" q = q`. -/
def le (G : JoinSemiLattStr.{u}) (p q : TarskiSet.{u}) : Prop :=
  join G p q = q

-- ============================================================================
-- Lattice Axioms & Attributes (Def4–Def20)
-- ============================================================================

/-- Mizar `LATTICES:def 4`: `join-commutative`. -/
def isJoinCommutative (G : JoinSemiLattStr.{u}) : Prop :=
  ∀ a b, a ∈ G.carrier → b ∈ G.carrier → join G a b = join G b a

/-- Mizar `LATTICES:def 5`: `join-associative`. -/
def isJoinAssociative (G : JoinSemiLattStr.{u}) : Prop :=
  ∀ a b c, a ∈ G.carrier → b ∈ G.carrier → c ∈ G.carrier →
    join G a (join G b c) = join G (join G a b) c

/-- Mizar `LATTICES:def 6`: `meet-commutative`. -/
def isMeetCommutative (G : MeetSemiLattStr.{u}) : Prop :=
  ∀ a b, a ∈ G.carrier → b ∈ G.carrier → meet G a b = meet G b a

/-- Mizar `LATTICES:def 7`: `meet-associative`. -/
def isMeetAssociative (G : MeetSemiLattStr.{u}) : Prop :=
  ∀ a b c, a ∈ G.carrier → b ∈ G.carrier → c ∈ G.carrier →
    meet G a (meet G b c) = meet G (meet G a b) c

/-- Mizar `LATTICES:def 8`: `meet-absorbing`. -/
def isMeetAbsorbing (L : LattStr.{u}) : Prop :=
  ∀ a b, a ∈ L.carrier → b ∈ L.carrier →
    join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) b = b

/-- Mizar `LATTICES:def 9`: `join-absorbing`. -/
def isJoinAbsorbing (L : LattStr.{u}) : Prop :=
  ∀ a b, a ∈ L.carrier → b ∈ L.carrier →
    meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr a b) = a

/-- Mizar `LATTICES:def 10`: `Lattice-like`. -/
def isLatticeLike (L : LattStr.{u}) : Prop :=
  isJoinCommutative L.toJoinSemiLattStr ∧
  isJoinAssociative L.toJoinSemiLattStr ∧
  isMeetAbsorbing L ∧
  isMeetCommutative L.toMeetSemiLattStr ∧
  isMeetAssociative L.toMeetSemiLattStr ∧
  isJoinAbsorbing L

/-- Mizar `Lattice`: non-empty `Lattice-like` `LattStr`. -/
def isLattice (L : LattStr.{u}) : Prop :=
  ¬ STRUCT_0.isEmpty L.toOneSorted ∧ isLatticeLike L

/-- Mizar `LATTICES:def 11`: `distributive`. -/
def isDistributive (L : LattStr.{u}) : Prop :=
  ∀ a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
    meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr b c) =
    join L.toJoinSemiLattStr
      (meet L.toMeetSemiLattStr a b)
      (meet L.toMeetSemiLattStr a c)

/-- Mizar `LATTICES:def 12`: `modular`. -/
def isModular (L : LattStr.{u}) : Prop :=
  ∀ a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
    le L.toJoinSemiLattStr a c →
    join L.toJoinSemiLattStr a (meet L.toMeetSemiLattStr b c) =
    meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) c

/-- Mizar `LATTICES:def 13`: `lower-bounded`. -/
def isLowerBounded (G : MeetSemiLattStr.{u}) : Prop :=
  ∃ c, c ∈ G.carrier ∧ ∀ a, a ∈ G.carrier → meet G c a = c ∧ meet G a c = c

/-- Mizar `LATTICES:def 14`: `upper-bounded`. -/
def isUpperBounded (G : JoinSemiLattStr.{u}) : Prop :=
  ∃ c, c ∈ G.carrier ∧ ∀ a, a ∈ G.carrier → join G c a = c ∧ join G a c = c

/-- Mizar `LATTICES:def 15`: `bounded`. -/
def isBounded (L : LattStr.{u}) : Prop :=
  isLowerBounded L.toMeetSemiLattStr ∧ isUpperBounded L.toJoinSemiLattStr

/-- Mizar `LATTICES:def 16`: `Bottom L`. -/
noncomputable def Bottom (G : MeetSemiLattStr.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isLowerBounded G then Classical.choose h else ∅

theorem Bottom_spec {G : MeetSemiLattStr.{u}} (h : isLowerBounded G) :
    Bottom G ∈ G.carrier ∧
    ∀ a, a ∈ G.carrier → meet G (Bottom G) a = Bottom G ∧ meet G a (Bottom G) = Bottom G := by
  classical
  unfold Bottom
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem Bottom_unique {G : MeetSemiLattStr.{u}} (h : isLowerBounded G)
    {c : TarskiSet.{u}} (hc : c ∈ G.carrier)
    (hspec : ∀ a, a ∈ G.carrier → meet G c a = c ∧ meet G a c = c) :
    c = Bottom G := by
  have hb := Bottom_spec h
  have h1 : meet G c (Bottom G) = c := (hspec (Bottom G) hb.1).1
  have h2 : meet G c (Bottom G) = Bottom G := (hb.2 c hc).2
  exact h1.symm.trans h2

/-- Mizar `LATTICES:def 17`: `Top L`. -/
noncomputable def Top (G : JoinSemiLattStr.{u}) : TarskiSet.{u} := by
  classical
  exact if h : isUpperBounded G then Classical.choose h else ∅

theorem Top_spec {G : JoinSemiLattStr.{u}} (h : isUpperBounded G) :
    Top G ∈ G.carrier ∧
    ∀ a, a ∈ G.carrier → join G (Top G) a = Top G ∧ join G a (Top G) = Top G := by
  classical
  unfold Top
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem Top_unique {G : JoinSemiLattStr.{u}} (h : isUpperBounded G)
    {c : TarskiSet.{u}} (hc : c ∈ G.carrier)
    (hspec : ∀ a, a ∈ G.carrier → join G c a = c ∧ join G a c = c) :
    c = Top G := by
  have ht := Top_spec h
  have h1 : join G c (Top G) = c := (hspec (Top G) ht.1).1
  have h2 : join G c (Top G) = Top G := (ht.2 c hc).2
  exact h1.symm.trans h2

/-- Mizar `LATTICES:def 18`: `a is_a_complement_of b`. -/
def isComplementOf (L : LattStr.{u}) (a b : TarskiSet.{u}) : Prop :=
  join L.toJoinSemiLattStr a b = Top L.toJoinSemiLattStr ∧
  join L.toJoinSemiLattStr b a = Top L.toJoinSemiLattStr ∧
  meet L.toMeetSemiLattStr a b = Bottom L.toMeetSemiLattStr ∧
  meet L.toMeetSemiLattStr b a = Bottom L.toMeetSemiLattStr

/-- Mizar `LATTICES:def 19`: `complemented`. -/
def isComplemented (L : LattStr.{u}) : Prop :=
  ∀ b, b ∈ L.carrier → ∃ a, a ∈ L.carrier ∧ isComplementOf L a b

/-- Mizar `LATTICES:def 20`: `Boolean`. -/
def isBoolean (L : LattStr.{u}) : Prop :=
  isBounded L ∧ isComplemented L ∧ isDistributive L

/-- Registration: existence of a strict Boolean modular lattice (the 1-element lattice). -/
theorem exists_Boolean_Lattice :
    ∃ L : LattStr.{u}, isLattice L ∧ isBoolean L ∧ isModular L := by
  rcases exists_oneElem_LattStr with ⟨L, hne, htriv⟩
  rcases nonempty_exists hne with ⟨c, hc⟩
  have hJ : ∀ a b, a ∈ L.carrier → b ∈ L.carrier → join L.toJoinSemiLattStr a b ∈ L.carrier :=
    fun _ _ ha hb => join_mem hne ha hb
  have hM : ∀ a b, a ∈ L.carrier → b ∈ L.carrier → meet L.toMeetSemiLattStr a b ∈ L.carrier :=
    fun _ _ ha hb => meet_mem hne ha hb
  have hLat : isLattice L :=
    ⟨hne,
      fun a b ha hb => htriv _ _ (hJ a b ha hb) (hJ b a hb ha),
      fun a b d ha hb hd => htriv _ _ (hJ a _ ha (hJ b d hb hd)) (hJ _ d (hJ a b ha hb) hd),
      fun a b ha hb => htriv _ _ (hJ _ b (hM a b ha hb) hb) hb,
      fun a b ha hb => htriv _ _ (hM a b ha hb) (hM b a hb ha),
      fun a b d ha hb hd => htriv _ _ (hM a _ ha (hM b d hb hd)) (hM _ d (hM a b ha hb) hd),
      fun a b ha hb => htriv _ _ (hM a _ ha (hJ a b ha hb)) ha⟩
  have hLB : isLowerBounded L.toMeetSemiLattStr :=
    ⟨c, hc, fun a ha => ⟨htriv _ _ (hM c a hc ha) hc, htriv _ _ (hM a c ha hc) hc⟩⟩
  have hUB : isUpperBounded L.toJoinSemiLattStr :=
    ⟨c, hc, fun a ha => ⟨htriv _ _ (hJ c a hc ha) hc, htriv _ _ (hJ a c ha hc) hc⟩⟩
  have hDist : isDistributive L := fun a b d ha hb hd =>
    htriv _ _ (hM a _ ha (hJ b d hb hd)) (hJ _ _ (hM a b ha hb) (hM a d ha hd))
  have hMod : isModular L := fun a b d ha hb hd _ =>
    htriv _ _ (hJ a _ ha (hM b d hb hd)) (hM _ d (hJ a b ha hb) hd)
  have hComp : isComplemented L := fun b hb =>
    ⟨c, hc,
      htriv _ _ (hJ c b hc hb) (Top_spec hUB).1,
      htriv _ _ (hJ b c hb hc) (Top_spec hUB).1,
      htriv _ _ (hM c b hc hb) (Bottom_spec hLB).1,
      htriv _ _ (hM b c hb hc) (Bottom_spec hLB).1⟩
  exact ⟨L, hLat, ⟨⟨hLB, hUB⟩, hComp, hDist⟩, hMod⟩

-- ============================================================================
-- Idempotence Reductions (L482, L493)
-- ============================================================================

/-- Registration `LATTICES`: `a "\/" a = a`. -/
theorem join_idem {L : LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : isMeetAbsorbing L) (hJA : isJoinAbsorbing L)
    (hMC : isMeetCommutative L.toMeetSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    join L.toJoinSemiLattStr a a = a := by
  have haa : join L.toJoinSemiLattStr a a ∈ L.carrier := join_mem hne ha ha
  have h1 : meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr a a) = a := hJA a a ha ha
  calc join L.toJoinSemiLattStr a a
    _ = join L.toJoinSemiLattStr
          (meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr a a)) a := by rw [h1]
    _ = join L.toJoinSemiLattStr
          (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a a) a) a := by
          rw [hMC a _ ha haa]
    _ = a := hMA _ a haa ha

/-- Registration `LATTICES`: `a "/\" a = a`. -/
theorem meet_idem {L : LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : isMeetAbsorbing L) (hJA : isJoinAbsorbing L)
    (hMC : isMeetCommutative L.toMeetSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    meet L.toMeetSemiLattStr a a = a := by
  have h1 := join_idem hne hMA hJA hMC ha
  calc meet L.toMeetSemiLattStr a a
    _ = meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr a a) := by rw [h1]
    _ = a := hJA a a ha ha

-- ============================================================================
-- Theorems (Th3–Th27; Th1–Th2 canceled in Mizar)
-- ============================================================================

/-- Mizar `LATTICES:3`: meet-over-join distributivity iff join-over-meet distributivity. -/
theorem th3 {L : LattStr.{u}} (hL : isLattice L) :
    isDistributive L ↔
    ∀ a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
      join L.toJoinSemiLattStr a (meet L.toMeetSemiLattStr b c) =
      meet L.toMeetSemiLattStr
        (join L.toJoinSemiLattStr a b)
        (join L.toJoinSemiLattStr a c) := by
  rcases hL with ⟨hne, hJC, hJA_assoc, hMA, hMC, hMA_assoc, hJA⟩
  have hJ : ∀ {x y}, x ∈ L.carrier → y ∈ L.carrier → join L.toJoinSemiLattStr x y ∈ L.carrier :=
    fun hx hy => join_mem (G := L.toJoinSemiLattStr) hne hx hy
  have hM : ∀ {x y}, x ∈ L.carrier → y ∈ L.carrier → meet L.toMeetSemiLattStr x y ∈ L.carrier :=
    fun hx hy => meet_mem (G := L.toMeetSemiLattStr) hne hx hy
  constructor
  · intro hD a b c ha hb hc
    have hab := hJ ha hb
    have hac := hJ ha hc
    have hbc := hM hb hc
    have h1 : meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) a = a := by
      rw [hMC _ a hab ha, hJA a b ha hb]
    symm
    calc meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) (join L.toJoinSemiLattStr a c)
      _ = join L.toJoinSemiLattStr
            (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) a)
            (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) c) :=
            hD _ a c hab ha hc
      _ = join L.toJoinSemiLattStr a
            (meet L.toMeetSemiLattStr c (join L.toJoinSemiLattStr a b)) := by
            rw [h1, hMC _ c hab hc]
      _ = join L.toJoinSemiLattStr a
            (join L.toJoinSemiLattStr
              (meet L.toMeetSemiLattStr c a)
              (meet L.toMeetSemiLattStr c b)) := by
            rw [hD c a b hc ha hb]
      _ = join L.toJoinSemiLattStr
            (join L.toJoinSemiLattStr a (meet L.toMeetSemiLattStr c a))
            (meet L.toMeetSemiLattStr c b) :=
            hJA_assoc a _ _ ha (hM hc ha) (hM hc hb)
      _ = join L.toJoinSemiLattStr a (meet L.toMeetSemiLattStr b c) := by
            rw [hJC a _ ha (hM hc ha), hMA c a hc ha, hMC c b hc hb]
  · intro hD a b c ha hb hc
    have hab := hM ha hb
    have hac := hM ha hc
    have h1 : join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) a = a := by
      rw [hMC a b ha hb, hMA b a hb ha]
    symm
    calc join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr a c)
      _ = meet L.toMeetSemiLattStr
            (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) a)
            (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) c) :=
            hD _ a c hab ha hc
      _ = meet L.toMeetSemiLattStr a
            (join L.toJoinSemiLattStr c (meet L.toMeetSemiLattStr a b)) := by
            rw [h1, hJC _ c hab hc]
      _ = meet L.toMeetSemiLattStr a
            (meet L.toMeetSemiLattStr
              (join L.toJoinSemiLattStr c a)
              (join L.toJoinSemiLattStr c b)) := by
            rw [hD c a b hc ha hb]
      _ = meet L.toMeetSemiLattStr
            (meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr c a))
            (join L.toJoinSemiLattStr c b) :=
            hMA_assoc a _ _ ha (hJ hc ha) (hJ hc hb)
      _ = meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr b c) := by
            rw [hJC c a hc ha, hJA a c ha hc, hJC c b hc hb]

/-- Mizar `LATTICES:4`: `a [= b iff a "/\" b = a`. -/
theorem th4 {L : LattStr.{u}} (hMA : isMeetAbsorbing L) (hJA : isJoinAbsorbing L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    le L.toJoinSemiLattStr a b ↔ meet L.toMeetSemiLattStr a b = a := by
  constructor
  · intro h
    unfold le at h
    rw [← h]
    exact hJA a b ha hb
  · intro h
    unfold le
    rw [← h]
    exact hMA a b ha hb

/-- Mizar `LATTICES:5`: `a [= a "\/" b`. -/
theorem th5 {L : LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : isMeetAbsorbing L) (hJA : isJoinAbsorbing L)
    (hJAss : isJoinAssociative L.toJoinSemiLattStr)
    (hMC : isMeetCommutative L.toMeetSemiLattStr)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    le L.toJoinSemiLattStr a (join L.toJoinSemiLattStr a b) := by
  unfold le
  rw [hJAss a a b ha ha hb, join_idem hne hMA hJA hMC ha]

/-- Mizar `LATTICES:6`: `a "/\" b [= a`. -/
theorem th6 {L : LattStr.{u}}
    (hMA : isMeetAbsorbing L) (hMC : isMeetCommutative L.toMeetSemiLattStr)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    le L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) a := by
  unfold le
  rw [hMC a b ha hb]
  exact hMA b a hb ha

/-- Reflexivity of `[=`. -/
theorem le_refl {L : LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : isMeetAbsorbing L) (hJA : isJoinAbsorbing L)
    (hMC : isMeetCommutative L.toMeetSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    le L.toJoinSemiLattStr a a :=
  join_idem hne hMA hJA hMC ha

/-- Mizar `LATTICES:7`: transitivity of `[=`. -/
theorem th7 {G : JoinSemiLattStr.{u}} (hJAss : isJoinAssociative G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier)
    (hab : le G a b) (hbc : le G b c) :
    le G a c := by
  unfold le at hab hbc ⊢
  calc join G a c = join G a (join G b c) := by rw [hbc]
    _ = join G (join G a b) c := hJAss a b c ha hb hc
    _ = join G b c := by rw [hab]
    _ = c := hbc

/-- Mizar `LATTICES:8`: antisymmetry of `[=`. -/
theorem th8 {G : JoinSemiLattStr.{u}} (hJC : isJoinCommutative G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (hab : le G a b) (hba : le G b a) :
    a = b := by
  unfold le at hab hba
  calc a = join G b a := hba.symm
    _ = join G a b := hJC b a hb ha
    _ = b := hab

/-- Mizar `LATTICES:9`: `a [= b -> a "/\" c [= b "/\" c`. -/
theorem th9 {L : LattStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hMA : isMeetAbsorbing L) (hJA : isJoinAbsorbing L)
    (hMAss : isMeetAssociative L.toMeetSemiLattStr)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hab : le L.toJoinSemiLattStr a b) :
    le L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a c) (meet L.toMeetSemiLattStr b c) := by
  have hbc : meet L.toMeetSemiLattStr b c ∈ L.carrier := meet_mem hne hb hc
  have hab' : meet L.toMeetSemiLattStr a b = a := (th4 hMA hJA ha hb).mp hab
  unfold le
  calc join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a c) (meet L.toMeetSemiLattStr b c)
    _ = join L.toJoinSemiLattStr
          (meet L.toMeetSemiLattStr (meet L.toMeetSemiLattStr a b) c)
          (meet L.toMeetSemiLattStr b c) := by rw [hab']
    _ = join L.toJoinSemiLattStr
          (meet L.toMeetSemiLattStr a (meet L.toMeetSemiLattStr b c))
          (meet L.toMeetSemiLattStr b c) := by rw [hMAss a b c ha hb hc]
    _ = meet L.toMeetSemiLattStr b c := hMA a _ ha hbc

/-- Mizar `LATTICES:10`: median identity implies distributivity. -/
theorem th10 {L : LattStr.{u}} (hL : isLattice L)
    (hmed : ∀ a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
      join L.toJoinSemiLattStr
        (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr b c))
        (meet L.toMeetSemiLattStr c a) =
      meet L.toMeetSemiLattStr
        (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) (join L.toJoinSemiLattStr b c))
        (join L.toJoinSemiLattStr c a)) :
    isDistributive L := by
  rcases hL with ⟨hne, hJC, hJAss, hMA, hMC, hMAss, hJA⟩
  have hJ : ∀ {x y}, x ∈ L.carrier → y ∈ L.carrier → join L.toJoinSemiLattStr x y ∈ L.carrier :=
    fun hx hy => join_mem (G := L.toJoinSemiLattStr) hne hx hy
  have hM : ∀ {x y}, x ∈ L.carrier → y ∈ L.carrier → meet L.toMeetSemiLattStr x y ∈ L.carrier :=
    fun hx hy => meet_mem (G := L.toMeetSemiLattStr) hne hx hy
  have hmod : ∀ a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
      le L.toJoinSemiLattStr c a →
      meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr b c) =
      join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) c := by
    intro a b c ha hb hc hca
    have hab := hJ ha hb
    have hbc := hJ hb hc
    have hca_eq : join L.toJoinSemiLattStr c a = a := hca
    have hca_m : meet L.toMeetSemiLattStr c a = c := (th4 hMA hJA hc ha).mp hca
    calc meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr b c)
      _ = meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr b c)
            (meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr a b)) := by
            rw [hJA a b ha hb, hMC a _ ha hbc]
      _ = meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b)
            (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr b c) a) := by
            rw [hMC a _ ha hab, hMAss _ _ a hbc hab ha, hMC _ _ hbc hab,
                ← hMAss _ _ a hab hbc ha]
      _ = meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b)
            (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr b c)
              (join L.toJoinSemiLattStr c a)) := by rw [hca_eq]
      _ = meet L.toMeetSemiLattStr
            (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) (join L.toJoinSemiLattStr b c))
            (join L.toJoinSemiLattStr c a) := hMAss _ _ _ hab hbc (hJ hc ha)
      _ = join L.toJoinSemiLattStr
            (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr b c))
            (meet L.toMeetSemiLattStr c a) := (hmed a b c ha hb hc).symm
      _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b)
            (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr b c) (meet L.toMeetSemiLattStr c a)) :=
            (hJAss _ _ _ (hM ha hb) (hM hb hc) (hM hc ha)).symm
      _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b)
            (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr b c) c) := by rw [hca_m]
      _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) c := by rw [hMA b c hb hc]
  intro a b c ha hb hc
  have hB4 : le L.toJoinSemiLattStr
      (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr c a)) a := by
    unfold le
    rw [← hJAss _ _ a (hM ha hb) (hM hc ha) ha, hMA c a hc ha, hMC a b ha hb, hMA b a hb ha]
  calc meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr b c)
    _ = meet L.toMeetSemiLattStr
          (meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr c a))
          (join L.toJoinSemiLattStr b c) := by
          rw [hJC c a hc ha, hJA a c ha hc]
    _ = meet L.toMeetSemiLattStr a
          (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr c a) (join L.toJoinSemiLattStr b c)) :=
          (hMAss a _ _ ha (hJ hc ha) (hJ hb hc)).symm
    _ = meet L.toMeetSemiLattStr
          (meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr a b))
          (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr c a) (join L.toJoinSemiLattStr b c)) := by
          rw [hJA a b ha hb]
    _ = meet L.toMeetSemiLattStr a
          (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b)
            (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr b c) (join L.toJoinSemiLattStr c a))) := by
          rw [hMC _ _ (hJ hc ha) (hJ hb hc)]
          exact (hMAss a _ _ ha (hJ ha hb) (hM (hJ hb hc) (hJ hc ha))).symm
    _ = meet L.toMeetSemiLattStr a
          (meet L.toMeetSemiLattStr
            (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) (join L.toJoinSemiLattStr b c))
            (join L.toJoinSemiLattStr c a)) := by
          rw [hMAss _ _ _ (hJ ha hb) (hJ hb hc) (hJ hc ha)]
    _ = meet L.toMeetSemiLattStr a
          (join L.toJoinSemiLattStr
            (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr b c) (meet L.toMeetSemiLattStr a b))
            (meet L.toMeetSemiLattStr c a)) := by
          rw [← hmed a b c ha hb hc, hJC _ _ (hM ha hb) (hM hb hc)]
    _ = meet L.toMeetSemiLattStr a
          (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr b c)
            (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr c a))) := by
          rw [hJAss _ _ _ (hM hb hc) (hM ha hb) (hM hc ha)]
    _ = join L.toJoinSemiLattStr
          (meet L.toMeetSemiLattStr a (meet L.toMeetSemiLattStr b c))
          (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr c a)) :=
          hmod a _ _ ha (hM hb hc) (hJ (hM ha hb) (hM hc ha)) hB4
    _ = join L.toJoinSemiLattStr
          (meet L.toMeetSemiLattStr (meet L.toMeetSemiLattStr a b) c)
          (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr c a)) := by
          rw [hMAss a b c ha hb hc]
    _ = join L.toJoinSemiLattStr
          (join L.toJoinSemiLattStr
            (meet L.toMeetSemiLattStr (meet L.toMeetSemiLattStr a b) c)
            (meet L.toMeetSemiLattStr a b))
          (meet L.toMeetSemiLattStr c a) :=
          hJAss _ _ _ (hM (hM ha hb) hc) (hM ha hb) (hM hc ha)
    _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr a c) := by
          rw [hMC _ c (hM ha hb) hc, hMA c _ hc (hM ha hb), hMC c a hc ha]

/-- Mizar `LATTICES:11`: join-over-meet distributivity in a distributive lattice. -/
theorem th11 {L : LattStr.{u}} (hL : isLattice L) (hD : isDistributive L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    join L.toJoinSemiLattStr a (meet L.toMeetSemiLattStr b c) =
    meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) (join L.toJoinSemiLattStr a c) :=
  (th3 hL).mp hD a b c ha hb hc

/-- Mizar `LATTICES:12`: cancellation in a distributive lattice. -/
theorem th12 {L : LattStr.{u}} (hL : isLattice L) (hD : isDistributive L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hm : meet L.toMeetSemiLattStr c a = meet L.toMeetSemiLattStr c b)
    (hj : join L.toJoinSemiLattStr c a = join L.toJoinSemiLattStr c b) :
    a = b := by
  rcases hL with ⟨hne, hJC, _, hMA, hMC, _, hJA⟩
  calc a = meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr a c) := (hJA a c ha hc).symm
    _ = meet L.toMeetSemiLattStr a (join L.toJoinSemiLattStr c b) := by
          rw [hJC a c ha hc, hj]
    _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a c) (meet L.toMeetSemiLattStr a b) :=
          hD a c b ha hc hb
    _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr c b) (meet L.toMeetSemiLattStr a b) := by
          rw [hMC a c ha hc, hm]
    _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr b c) (meet L.toMeetSemiLattStr b a) := by
          rw [hMC c b hc hb, hMC a b ha hb]
    _ = meet L.toMeetSemiLattStr b (join L.toJoinSemiLattStr c a) := (hD b c a hb hc ha).symm
    _ = meet L.toMeetSemiLattStr b (join L.toJoinSemiLattStr b c) := by
          rw [hj, hJC c b hc hb]
    _ = b := hJA b c hb hc

/-- Mizar `LATTICES:13`: median identity in a distributive lattice. -/
theorem th13 {L : LattStr.{u}} (hL : isLattice L) (hD : isDistributive L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    meet L.toMeetSemiLattStr
      (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) (join L.toJoinSemiLattStr b c))
      (join L.toJoinSemiLattStr c a) =
    join L.toJoinSemiLattStr
      (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr b c))
      (meet L.toMeetSemiLattStr c a) := by
  have h11 : ∀ x y z, x ∈ L.carrier → y ∈ L.carrier → z ∈ L.carrier →
      join L.toJoinSemiLattStr x (meet L.toMeetSemiLattStr y z) =
      meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr x y) (join L.toJoinSemiLattStr x z) :=
    fun _ _ _ hx hy hz => th11 hL hD hx hy hz
  rcases hL with ⟨hne, hJC, hJAss, hMA, hMC, _, hJA⟩
  have hJ : ∀ {x y}, x ∈ L.carrier → y ∈ L.carrier → join L.toJoinSemiLattStr x y ∈ L.carrier :=
    fun hx hy => join_mem (G := L.toJoinSemiLattStr) hne hx hy
  have hM : ∀ {x y}, x ∈ L.carrier → y ∈ L.carrier → meet L.toMeetSemiLattStr x y ∈ L.carrier :=
    fun hx hy => meet_mem (G := L.toMeetSemiLattStr) hne hx hy
  calc meet L.toMeetSemiLattStr
        (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr a b) (join L.toJoinSemiLattStr b c))
        (join L.toJoinSemiLattStr c a)
    _ = meet L.toMeetSemiLattStr
          (join L.toJoinSemiLattStr b (meet L.toMeetSemiLattStr a c))
          (join L.toJoinSemiLattStr c a) := by
          rw [hJC a b ha hb, ← h11 b a c hb ha hc]
    _ = join L.toJoinSemiLattStr
          (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr c a) b)
          (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr c a) (meet L.toMeetSemiLattStr a c)) := by
          rw [hMC _ _ (hJ hb (hM ha hc)) (hJ hc ha), hD _ b _ (hJ hc ha) hb (hM ha hc)]
    _ = join L.toJoinSemiLattStr
          (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr b c) (meet L.toMeetSemiLattStr b a))
          (meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr c a) (meet L.toMeetSemiLattStr c a)) := by
          rw [hMC _ b (hJ hc ha) hb, hD b c a hb hc ha, hMC a c ha hc]
    _ = join L.toJoinSemiLattStr
          (join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr a b) (meet L.toMeetSemiLattStr b c))
          (meet L.toMeetSemiLattStr c a) := by
          rw [hMC b a hb ha, hJC _ _ (hM hb hc) (hM ha hb)]
          have hle : le L.toJoinSemiLattStr
              (meet L.toMeetSemiLattStr c a) (join L.toJoinSemiLattStr c a) := by
            unfold le
            rw [hJAss _ c a (hM hc ha) hc ha, hMC c a hc ha, hMA a c ha hc]
          rw [hMC _ _ (hJ hc ha) (hM hc ha), (th4 hMA hJA (hM hc ha) (hJ hc ha)).mp hle]

/-- Registration: every distributive lattice is modular. -/
theorem distributive_isModular {L : LattStr.{u}} (hL : isLattice L) (hD : isDistributive L) :
    isModular L := by
  intro a b c ha hb hc hac
  rw [th11 hL hD ha hb hc, hac]

/-- Mizar `LATTICES:14`: `Bottom L "\/" a = a`. -/
theorem th14 {L : LattStr.{u}} (hL : isLattice L) (hLB : isLowerBounded L.toMeetSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    join L.toJoinSemiLattStr (Bottom L.toMeetSemiLattStr) a = a := by
  have hb := Bottom_spec hLB
  rw [← (hb.2 a ha).1]
  exact hL.2.2.2.1 _ a hb.1 ha

/-- Mizar `LATTICES:15`: `Bottom L "/\" a = Bottom L`. -/
theorem th15 {L : LattStr.{u}} (hLB : isLowerBounded L.toMeetSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    meet L.toMeetSemiLattStr (Bottom L.toMeetSemiLattStr) a = Bottom L.toMeetSemiLattStr :=
  ((Bottom_spec hLB).2 a ha).1

/-- Mizar `LATTICES:16`: `Bottom L [= a`. -/
theorem th16 {L : LattStr.{u}} (hL : isLattice L) (hLB : isLowerBounded L.toMeetSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    le L.toJoinSemiLattStr (Bottom L.toMeetSemiLattStr) a :=
  th14 hL hLB ha

/-- Mizar `LATTICES:17`: `Top L "/\" a = a`. -/
theorem th17 {L : LattStr.{u}} (hL : isLattice L) (hUB : isUpperBounded L.toJoinSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    meet L.toMeetSemiLattStr (Top L.toJoinSemiLattStr) a = a := by
  have ht := Top_spec hUB
  rw [hL.2.2.2.2.1 _ a ht.1 ha, ← (ht.2 a ha).2]
  exact hL.2.2.2.2.2.2 a _ ha ht.1

/-- Mizar `LATTICES:18`: `Top L "\/" a = Top L`. -/
theorem th18 {L : LattStr.{u}} (hUB : isUpperBounded L.toJoinSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    join L.toJoinSemiLattStr (Top L.toJoinSemiLattStr) a = Top L.toJoinSemiLattStr :=
  ((Top_spec hUB).2 a ha).1

/-- Mizar `LATTICES:19`: `a [= Top L`. -/
theorem th19 {L : LattStr.{u}} (hUB : isUpperBounded L.toJoinSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    le L.toJoinSemiLattStr a (Top L.toJoinSemiLattStr) :=
  ((Top_spec hUB).2 a ha).2

-- ============================================================================
-- Complements in Boolean Lattices (Def21, Th20–Th26)
-- ============================================================================

/-- Mizar `LATTICES:def 21`: `x``, the unique complement of `x` in a complemented distributive lattice. -/
noncomputable def compl (L : LattStr.{u}) (x : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ a, a ∈ L.carrier ∧ isComplementOf L a x then Classical.choose h else ∅

theorem compl_spec {L : LattStr.{u}} (hC : isComplemented L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    compl L x ∈ L.carrier ∧ isComplementOf L (compl L x) x := by
  classical
  have hex := hC x hx
  unfold compl
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem compl_unique {L : LattStr.{u}} (hL : isLattice L) (hD : isDistributive L)
    (hC : isComplemented L) {x a : TarskiSet.{u}} (hx : x ∈ L.carrier) (ha : a ∈ L.carrier)
    (hcomp : isComplementOf L a x) :
    a = compl L x := by
  have hsp := compl_spec hC hx
  apply th12 hL hD ha hsp.1 hx
  · exact hcomp.2.2.2.trans hsp.2.2.2.2.symm
  · exact hcomp.2.1.trans hsp.2.2.1.symm

/-- Mizar `LATTICES:20`: `a` "/\" a = Bottom L`. -/
theorem th20 {L : LattStr.{u}} (hC : isComplemented L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    meet L.toMeetSemiLattStr (compl L a) a = Bottom L.toMeetSemiLattStr :=
  (compl_spec hC ha).2.2.2.1

/-- Mizar `LATTICES:21`: `a` "\/" a = Top L`. -/
theorem th21 {L : LattStr.{u}} (hC : isComplemented L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    join L.toJoinSemiLattStr (compl L a) a = Top L.toJoinSemiLattStr :=
  (compl_spec hC ha).2.1

/-- Mizar `LATTICES:22`: `a`` = a`. -/
theorem th22 {L : LattStr.{u}} (hL : isLattice L) (hB : isBoolean L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    compl L (compl L a) = a := by
  have hsp := compl_spec hB.2.1 ha
  symm
  apply compl_unique hL hB.2.2 hB.2.1 hsp.1 ha
  exact ⟨hsp.2.2.1, hsp.2.1, hsp.2.2.2.2, hsp.2.2.2.1⟩

/-- Mizar `LATTICES:23`: De Morgan law `(a "/\" b)` = a` "\/" b``. -/
theorem th23 {L : LattStr.{u}} (hL : isLattice L) (hB : isBoolean L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    compl L (meet L.toMeetSemiLattStr a b) =
    join L.toJoinSemiLattStr (compl L a) (compl L b) := by
  rcases hB with ⟨⟨hLB, hUB⟩, hC, hD⟩
  have hca := compl_spec hC ha
  have hcb := compl_spec hC hb
  have hab : meet L.toMeetSemiLattStr a b ∈ L.carrier := meet_mem hL.1 ha hb
  have hcacb : join L.toJoinSemiLattStr (compl L a) (compl L b) ∈ L.carrier :=
    join_mem hL.1 hca.1 hcb.1
  have hJC := hL.2.1
  have hJAss := hL.2.2.1
  have hMC := hL.2.2.2.2.1
  have hMAss := hL.2.2.2.2.2.1
  have htop : join L.toJoinSemiLattStr (join L.toJoinSemiLattStr (compl L a) (compl L b))
      (meet L.toMeetSemiLattStr a b) = Top L.toJoinSemiLattStr := by
    rw [th11 hL hD hcacb ha hb]
    have h1 : join L.toJoinSemiLattStr (join L.toJoinSemiLattStr (compl L a) (compl L b)) a =
        Top L.toJoinSemiLattStr := by
      rw [hJC (compl L a) (compl L b) hca.1 hcb.1,
          ← hJAss _ _ a hcb.1 hca.1 ha, hca.2.1, hJC _ _ hcb.1 (Top_spec hUB).1,
          th18 hUB hcb.1]
    have h2 : join L.toJoinSemiLattStr (join L.toJoinSemiLattStr (compl L a) (compl L b)) b =
        Top L.toJoinSemiLattStr := by
      rw [← hJAss _ _ b hca.1 hcb.1 hb, hcb.2.1, hJC _ _ hca.1 (Top_spec hUB).1,
          th18 hUB hca.1]
    rw [h1, h2, th17 hL hUB (Top_spec hUB).1]
  have hbot : meet L.toMeetSemiLattStr (join L.toJoinSemiLattStr (compl L a) (compl L b))
      (meet L.toMeetSemiLattStr a b) = Bottom L.toMeetSemiLattStr := by
    rw [hMC _ _ hcacb hab, hD _ _ _ hab hca.1 hcb.1]
    have h1 : meet L.toMeetSemiLattStr (meet L.toMeetSemiLattStr a b) (compl L a) =
        Bottom L.toMeetSemiLattStr := by
      rw [hMC a b ha hb, ← hMAss b a _ hb ha hca.1, hca.2.2.2.2,
          hMC b _ hb (Bottom_spec hLB).1, th15 hLB hb]
    have h2 : meet L.toMeetSemiLattStr (meet L.toMeetSemiLattStr a b) (compl L b) =
        Bottom L.toMeetSemiLattStr := by
      rw [← hMAss a b _ ha hb hcb.1, hcb.2.2.2.2,
          hMC a _ ha (Bottom_spec hLB).1, th15 hLB ha]
    rw [h1, h2, th14 hL hLB (Bottom_spec hLB).1]
  symm
  apply compl_unique hL hD hC hab hcacb
  exact ⟨htop, (hJC _ _ hab hcacb).trans htop, hbot, (hMC _ _ hab hcacb).trans hbot⟩

/-- Mizar `LATTICES:24`: De Morgan law `(a "\/" b)` = a` "/\" b``. -/
theorem th24 {L : LattStr.{u}} (hL : isLattice L) (hB : isBoolean L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    compl L (join L.toJoinSemiLattStr a b) =
    meet L.toMeetSemiLattStr (compl L a) (compl L b) := by
  have hca := (compl_spec hB.2.1 ha).1
  have hcb := (compl_spec hB.2.1 hb).1
  have h1 := th23 hL hB hca hcb
  rw [th22 hL hB ha, th22 hL hB hb] at h1
  rw [← h1, th22 hL hB (meet_mem hL.1 hca hcb)]

/-- Mizar `LATTICES:25`: `b "/\" a = Bottom L iff b [= a``. -/
theorem th25 {L : LattStr.{u}} (hL : isLattice L) (hB : isBoolean L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    meet L.toMeetSemiLattStr b a = Bottom L.toMeetSemiLattStr ↔
    le L.toJoinSemiLattStr b (compl L a) := by
  rcases hB with ⟨⟨hLB, hUB⟩, hC, hD⟩
  have hca := compl_spec hC ha
  have hJC := hL.2.1
  have hMA := hL.2.2.2.1
  have hMC := hL.2.2.2.2.1
  have hMAss := hL.2.2.2.2.2.1
  have hJA := hL.2.2.2.2.2.2
  constructor
  · intro h
    rw [th4 hMA hJA hb hca.1]
    calc meet L.toMeetSemiLattStr b (compl L a)
      _ = join L.toJoinSemiLattStr (Bottom L.toMeetSemiLattStr)
            (meet L.toMeetSemiLattStr b (compl L a)) :=
            (th14 hL hLB (meet_mem hL.1 hb hca.1)).symm
      _ = join L.toJoinSemiLattStr (meet L.toMeetSemiLattStr b a)
            (meet L.toMeetSemiLattStr b (compl L a)) := by rw [h]
      _ = meet L.toMeetSemiLattStr b (join L.toJoinSemiLattStr a (compl L a)) :=
            (hD b a (compl L a) hb ha hca.1).symm
      _ = meet L.toMeetSemiLattStr b (Top L.toJoinSemiLattStr) := by rw [hca.2.2.1]
      _ = b := by rw [hMC b _ hb (Top_spec hUB).1, th17 hL hUB hb]
  · intro h
    have h' : meet L.toMeetSemiLattStr b (compl L a) = b := (th4 hMA hJA hb hca.1).mp h
    calc meet L.toMeetSemiLattStr b a
      _ = meet L.toMeetSemiLattStr (meet L.toMeetSemiLattStr b (compl L a)) a := by rw [h']
      _ = meet L.toMeetSemiLattStr b (meet L.toMeetSemiLattStr (compl L a) a) :=
            (hMAss b (compl L a) a hb hca.1 ha).symm
      _ = meet L.toMeetSemiLattStr b (Bottom L.toMeetSemiLattStr) := by rw [hca.2.2.2.1]
      _ = Bottom L.toMeetSemiLattStr := ((Bottom_spec hLB).2 b hb).2

/-- Mizar `LATTICES:26`: `a [= b -> b` [= a``. -/
theorem th26 {L : LattStr.{u}} (hL : isLattice L) (hB : isBoolean L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hab : le L.toJoinSemiLattStr a b) :
    le L.toJoinSemiLattStr (compl L b) (compl L a) := by
  have hcb := compl_spec hB.2.1 hb
  rw [← th25 hL hB ha hcb.1]
  have hab' : meet L.toMeetSemiLattStr a b = a :=
    (th4 hL.2.2.2.1 hL.2.2.2.2.2.2 ha hb).mp hab
  calc meet L.toMeetSemiLattStr (compl L b) a
    _ = meet L.toMeetSemiLattStr (compl L b) (meet L.toMeetSemiLattStr a b) := by rw [hab']
    _ = meet L.toMeetSemiLattStr (compl L b) (meet L.toMeetSemiLattStr b a) := by
          rw [hL.2.2.2.2.1 a b ha hb]
    _ = meet L.toMeetSemiLattStr (meet L.toMeetSemiLattStr (compl L b) b) a :=
          hL.2.2.2.2.2.1 (compl L b) b a hcb.1 hb ha
    _ = meet L.toMeetSemiLattStr (Bottom L.toMeetSemiLattStr) a := by rw [hcb.2.2.2.1]
    _ = Bottom L.toMeetSemiLattStr := th15 hB.1.1 ha

-- ============================================================================
-- Initial, Final, Meet-closed, Join-closed Subsets (Def22–Def25, Th27)
-- ============================================================================

/-- Mizar `LATTICES:def 22`: `S is initial`. -/
def isInitial (L : LattStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ L.carrier → q ∈ L.carrier → le L.toJoinSemiLattStr p q → q ∈ S → p ∈ S

/-- Mizar `LATTICES:def 23`: `S is final`. -/
def isFinal (L : LattStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ L.carrier → q ∈ L.carrier → le L.toJoinSemiLattStr p q → p ∈ S → q ∈ S

/-- Mizar `LATTICES:def 24`: `S is meet-closed`. -/
def isMeetClosed (L : LattStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ L.carrier → q ∈ L.carrier → p ∈ S → q ∈ S → meet L.toMeetSemiLattStr p q ∈ S

/-- Mizar `LATTICES:def 25`: `S is join-closed`. -/
def isJoinClosed (L : LattStr.{u}) (S : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ L.carrier → q ∈ L.carrier → p ∈ S → q ∈ S → join L.toJoinSemiLattStr p q ∈ S

/-- Registration: `[#]L` (`L.carrier`) is initial, final, and non-empty. -/
theorem carrier_isInitial (L : LattStr.{u}) : isInitial L L.carrier :=
  fun _ _ hp _ _ _ => hp

theorem carrier_isFinal (L : LattStr.{u}) : isFinal L L.carrier :=
  fun _ _ _ hq _ _ => hq

theorem empty_isInitial (L : LattStr.{u}) : isInitial L (∅ : TarskiSet.{u}) :=
  fun _ _ _ _ _ hq => absurd hq (not_mem_empty _)

theorem empty_isFinal (L : LattStr.{u}) : isFinal L (∅ : TarskiSet.{u}) :=
  fun _ _ _ _ _ hp => absurd hp (not_mem_empty _)

/-- Mizar `LATTICES:27`: every initial, final, non-empty subset `S` of a lattice `L` equals `L.carrier`. -/
theorem th27 {L : LattStr.{u}} (hL : isLattice L) {S : TarskiSet.{u}}
    (hSsub : S ⊆ L.carrier) (hSinit : isInitial L S) (hSfin : isFinal L S)
    (hSne : S ≠ (∅ : TarskiSet.{u})) :
    S = L.carrier := by
  apply TARSKI.extensionality
  intro x
  constructor
  · intro hx
    exact hSsub x hx
  · intro hx
    rcases nonempty_exists hSne with ⟨y, hy⟩
    have hyL : y ∈ L.carrier := hSsub y hy
    have hxyL : join L.toJoinSemiLattStr x y ∈ L.carrier := join_mem hL.1 hx hyL
    have hy_le : le L.toJoinSemiLattStr y (join L.toJoinSemiLattStr x y) := by
      rw [hL.2.1 x y hx hyL]
      exact th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.1 hL.2.2.2.2.1 hyL hx
    have hx_le : le L.toJoinSemiLattStr x (join L.toJoinSemiLattStr x y) :=
      th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.1 hL.2.2.2.2.1 hx hyL
    have hxyS : join L.toJoinSemiLattStr x y ∈ S := hSfin y _ hyL hxyL hy_le hy
    exact hSinit x _ hx hxyL hx_le hxyS

end LATTICES
