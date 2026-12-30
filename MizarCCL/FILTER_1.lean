/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.FILTER_0
public import MizarCCL.LATTICE2
public import MizarCCL.EQREL_1
public import MizarCCL.FUNCT_4
public import MizarCCL.WELLORD1

/-!
# FILTER_1 — Quotient Lattices and Filters

1–1 translation of Mizar's `FILTER_1` (`vendor/mml/filter_1.miz`,
*Quotient Lattices and Filters*, by Grzegorz Bancerek).

Covers:
- Filter intersection (`th1`), injectivity of principal filters (`th2`).
- Equivalence-respecting operations `isUnOpRespecting` (`Def1`), `isBinOpRespecting` (`Def2`),
  quotient operations `quotientUnOp` (`u // R`, `Def3`) and `quotientBinOp` (`b // R`, `Def4`),
  schemes `sch_SchAux1`–`sch_SchAux3`, and preservation of algebraic laws (`th3`–`th12`).
- Quotient implicative/Boolean lattices `quotientLattice` (`L // F`, `Def5`), `quotientElem`
  (`a // F`, `Def6`), `quotientLattice_isImplicative` registration, and `th13`–`th20`.
- Product of binary operations `|:f1, f2:|`, schemes `sch_AuxCart1`–`sch_AuxCart3`, and
  algebraic law preservation/reflection (`th21`–`th30`).
- Product lattice `prodLattice` (`[:L1, L2:]`, `Def9`), lattice order relation `LattRel` (`Def10`),
  lattice isomorphism `areIsomorphic` (`Def11`), `prodLattice_isLattice` registration,
  and structural preservation theorems (`th31`–`th49`).
- Boolean & implicative equivalence laws (`th50`–`th60`) and the Boolean lattice direct
  decomposition theorem `B ≅ [:B // <.a.), latt <.a.):]` (`th61`).
-/

@[expose] public section

namespace FILTER_1

open TARSKI XBOOLE_0 XBOOLE_1 ZFMISC_1 SUBSET_1 RELAT_1 FUNCT_1 FUNCT_2 FUNCT_4
open BINOP_1 EQREL_1 WELLORD1 STRUCT_0 LATTICES LATTICE2 FILTER_0

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem mem_of_el {X x : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  SUBSET_1.isElement_mem (fun he => hX (XBOOLE_0.empty_eq he)) hx

private theorem apply2_mem {D b x y : TarskiSet.{u}}
    (hb : BINOP_1.isBinOp b D) (hx : x ∈ D) (hy : y ∈ D) :
    BINOP_1.apply2 b x y ∈ D :=
  mem_of_el (fun h => (XBOOLE_0.empty_iff x).mp (h ▸ hx))
    (BINOP_1.apply2_binop_isElement hb (SUBSET_1.isElement_of hx) (SUBSET_1.isElement_of hy))

private theorem equiv_tol {D R : TarskiSet.{u}} (hR : isEquivalenceRelation D R) :
    isTolerance D R :=
  ⟨hR.1, hR.2.1, ((EQREL_1.th9 hR.1).mp hR).1, hR.2.2.1⟩

private theorem equiv_symm {D R x y : TarskiSet.{u}} (hR : isEquivalenceRelation D R)
    (h : TARSKI.pair x y ∈ R) : TARSKI.pair y x ∈ R :=
  EQREL_1.th6 hR.1 hR.2.1 hR.2.2.1 h

private theorem join_mem_l {L : LattStr.{u}} (_hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.join L.toJoinSemiLattStr p q ∈ L.carrier :=
  apply2_mem L.hJoin hp hq

private theorem meet_mem_l {L : LattStr.{u}} (_hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr p q ∈ L.carrier :=
  apply2_mem L.hMeet hp hq

private theorem le_refl_l {L : LattStr.{u}} (hL : isLattice L) {p : TarskiSet.{u}}
    (hp : p ∈ L.carrier) : LATTICES.le L.toJoinSemiLattStr p p := by
  change LATTICES.join L.toJoinSemiLattStr p p = p
  have h1 := hL.2.2.2.2.2.2 p p hp hp
  have h2 := hL.2.2.2.1 (LATTICES.join L.toJoinSemiLattStr p p) p (join_mem_l hL hp hp) hp
  rw [hL.2.2.2.2.1 (LATTICES.join L.toJoinSemiLattStr p p) p (join_mem_l hL hp hp) hp, h1] at h2
  exact h2

private theorem le_antisymm_l {L : LattStr.{u}} (hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr p q) (h2 : LATTICES.le L.toJoinSemiLattStr q p) :
    p = q := by
  have h1' : LATTICES.join L.toJoinSemiLattStr p q = q := h1
  have h2' : LATTICES.join L.toJoinSemiLattStr q p = p := h2
  rw [hL.2.1 p q hp hq] at h1'
  exact h2'.symm.trans h1'

private theorem le_trans_l {L : LattStr.{u}} (hL : isLattice L) {p q r : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr p q) (h2 : LATTICES.le L.toJoinSemiLattStr q r) :
    LATTICES.le L.toJoinSemiLattStr p r := by
  change LATTICES.join L.toJoinSemiLattStr p r = r
  calc LATTICES.join L.toJoinSemiLattStr p r
      = LATTICES.join L.toJoinSemiLattStr p (LATTICES.join L.toJoinSemiLattStr q r) := by rw [h2]
    _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr p q) r :=
        hL.2.2.1 p q r hp hq hr
    _ = LATTICES.join L.toJoinSemiLattStr q r := by rw [h1]
    _ = r := h2

private theorem le_iff_meet_l {L : LattStr.{u}} (hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr p q ↔ LATTICES.meet L.toMeetSemiLattStr p q = p := by
  constructor
  · intro h
    have h1 : LATTICES.join L.toJoinSemiLattStr p q = q := h
    rw [← h1]
    exact hL.2.2.2.2.2.2 p q hp hq
  · intro h
    change LATTICES.join L.toJoinSemiLattStr p q = q
    rw [← h]
    exact hL.2.2.2.1 p q hp hq

private theorem meet_le_left_l {L : LattStr.{u}} (hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p q) p := by
  change LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p q) p = p
  rw [hL.2.2.2.2.1 p q hp hq]
  exact hL.2.2.2.1 q p hq hp

private theorem meet_le_right_l {L : LattStr.{u}} (hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p q) q := by
  change LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p q) q = q
  exact hL.2.2.2.1 p q hp hq

private theorem left_le_join_l {L : LattStr.{u}} (hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr p (LATTICES.join L.toJoinSemiLattStr p q) :=
  (le_iff_meet_l hL hp (join_mem_l hL hp hq)).mpr (hL.2.2.2.2.2.2 p q hp hq)

private theorem right_le_join_l {L : LattStr.{u}} (hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr q (LATTICES.join L.toJoinSemiLattStr p q) := by
  rw [hL.2.1 p q hp hq]
  exact left_le_join_l hL hq hp

private theorem le_meet_l {L : LattStr.{u}} (hL : isLattice L) {p q r : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr r p) (h2 : LATTICES.le L.toJoinSemiLattStr r q) :
    LATTICES.le L.toJoinSemiLattStr r (LATTICES.meet L.toMeetSemiLattStr p q) := by
  rw [le_iff_meet_l hL hr (meet_mem_l hL hp hq)]
  rw [hL.2.2.2.2.2.1 r p q hr hp hq]
  rw [(le_iff_meet_l hL hr hp).mp h1]
  exact (le_iff_meet_l hL hr hq).mp h2

private theorem join_le_l {L : LattStr.{u}} (hL : isLattice L) {p q r : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr p r) (h2 : LATTICES.le L.toJoinSemiLattStr q r) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr p q) r := by
  change LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr p q) r = r
  rw [← hL.2.2.1 p q r hp hq hr, h2, h1]

private theorem meet_mono_l {L : LattStr.{u}} (hL : isLattice L) {a b c d : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) (hd : d ∈ L.carrier)
    (h1 : LATTICES.le L.toJoinSemiLattStr a c) (h2 : LATTICES.le L.toJoinSemiLattStr b d) :
    LATTICES.le L.toJoinSemiLattStr
      (LATTICES.meet L.toMeetSemiLattStr a b) (LATTICES.meet L.toMeetSemiLattStr c d) :=
  le_meet_l hL hc hd (meet_mem_l hL ha hb)
    (le_trans_l hL (meet_mem_l hL ha hb) ha hc (meet_le_left_l hL ha hb) h1)
    (le_trans_l hL (meet_mem_l hL ha hb) hb hd (meet_le_right_l hL ha hb) h2)

-- ============================================================================
-- Section 1: Filter Intersection & Principal Filter Injectivity (Th1–Th2)
-- ============================================================================

/-- Mizar `FILTER_1:1`: `F1 /\ F2 is Filter of L`. -/
theorem th1 {L : LattStr.{u}} (hL : isLattice L) {F1 F2 : TarskiSet.{u}}
    (hF1 : isFilter L F1) (hF2 : isFilter L F2) :
    isFilter L (F1 ∩ F2) := by
  have hsub : F1 ∩ F2 ⊆ L.carrier := fun x hx => hF1.1 x ((XBOOLE_0.def4 F1 F2 x).mp hx).1
  have hne : F1 ∩ F2 ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hF1.2.1 with ⟨p, hp⟩
    rcases XBOOLE_0.th7 hF2.2.1 with ⟨q, hq⟩
    have hpL := hF1.1 p hp
    have hqL := hF2.1 q hq
    have h1 : LATTICES.join L.toJoinSemiLattStr p q ∈ F1 :=
      hF1.2.2.2 p _ hpL (join_mem_l hL hpL hqL) (left_le_join_l hL hpL hqL) hp
    have h2 : LATTICES.join L.toJoinSemiLattStr p q ∈ F2 :=
      hF2.2.2.2 q _ hqL (join_mem_l hL hpL hqL) (right_le_join_l hL hpL hqL) hq
    intro hemp
    have hm : LATTICES.join L.toJoinSemiLattStr p q ∈ F1 ∩ F2 :=
      (XBOOLE_0.def4 F1 F2 _).mpr ⟨h1, h2⟩
    rw [hemp] at hm
    exact (XBOOLE_0.empty_iff _).mp hm
  refine ⟨hsub, hne, ?_, ?_⟩
  · intro p q hp hq hpI hqI
    have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 F1 F2 p).mp hpI
    have ⟨hq1, hq2⟩ := (XBOOLE_0.def4 F1 F2 q).mp hqI
    exact (XBOOLE_0.def4 F1 F2 _).mpr ⟨hF1.2.2.1 p q hp hq hp1 hq1, hF2.2.2.1 p q hp hq hp2 hq2⟩
  · intro p q hp hq hle hpI
    have ⟨hp1, hp2⟩ := (XBOOLE_0.def4 F1 F2 p).mp hpI
    exact (XBOOLE_0.def4 F1 F2 q).mpr ⟨hF1.2.2.2 p q hp hq hle hp1, hF2.2.2.2 p q hp hq hle hp2⟩

/-- Mizar `FILTER_1:2`: `<.p.) = <.q.) -> p = q`. -/
theorem th2 {L : LattStr.{u}} (hL : isLattice L) {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier)
    (heq : principalFilter L p = principalFilter L q) : p = q := by
  have hpP : p ∈ principalFilter L q := by
    rw [← heq]
    exact (FILTER_0.th15 hp).mpr (le_refl_l hL hp)
  have hqP : q ∈ principalFilter L p := by
    rw [heq]
    exact (FILTER_0.th15 hq).mpr (le_refl_l hL hq)
  exact le_antisymm_l hL hp hq ((FILTER_0.th15 hq).mp hqP) ((FILTER_0.th15 hp).mp hpP)

-- ============================================================================
-- Section 2: Quotient Operations (Def1–Def4, SchAux1–SchAux3, Th3–Th12)
-- ============================================================================

/-- Mizar `FILTER_1:def 1`: `UnOp of D, R` (unary operation respecting relation `R`). -/
def isUnOpRespecting (D R u : TarskiSet.{u}) : Prop :=
  BINOP_1.isUnOp u D ∧
  ∀ x y, x ∈ D → y ∈ D → TARSKI.pair x y ∈ R →
    TARSKI.pair (FUNCT_1.apply u x) (FUNCT_1.apply u y) ∈ R

/-- Mizar `FILTER_1:def 2`: `BinOp of D, R` (binary operation respecting relation `R`). -/
def isBinOpRespecting (D R b : TarskiSet.{u}) : Prop :=
  BINOP_1.isBinOp b D ∧
  ∀ x1 y1 x2 y2, x1 ∈ D → y1 ∈ D → x2 ∈ D → y2 ∈ D →
    TARSKI.pair x1 y1 ∈ R → TARSKI.pair x2 y2 ∈ R →
    TARSKI.pair (BINOP_1.apply2 b x1 x2) (BINOP_1.apply2 b y1 y2) ∈ R

/-- Mizar `FILTER_1:def 3`: `u /\/ R`, quotient unary operation on `Class R`. -/
noncomputable def quotientUnOp (D R u : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ g, BINOP_1.isUnOp g (EQREL_1.Classes D R) ∧
      ∀ x y, x ∈ EQREL_1.Classes D R → y ∈ x →
        FUNCT_1.apply g x = EQREL_1.Class R (FUNCT_1.apply u y)
  then Classical.choose h
  else ∅

theorem quotientUnOp_exists {D R u : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D R)
    (hu : isUnOpRespecting D R u) :
    ∃ g, BINOP_1.isUnOp g (EQREL_1.Classes D R) ∧
      ∀ x y, x ∈ EQREL_1.Classes D R → y ∈ x →
        FUNCT_1.apply g x = EQREL_1.Class R (FUNCT_1.apply u y) := by
  have hEx := FUNCT_2.sch_FuncEx1 (EQREL_1.Classes D R) (EQREL_1.Classes D R)
    (fun x z => ∃ y, y ∈ x ∧ z = EQREL_1.Class R (FUNCT_1.apply u y))
    (fun x hx => by
      rcases (EQREL_1.th36 hR hx) with ⟨y, hyD, hxeq⟩
      have huy : FUNCT_1.apply u y ∈ D := FUNCT_2.th5 hu.1 hD hyD
      have hyx : y ∈ x := hxeq ▸ EQREL_1.th20 (equiv_tol hR) hyD
      exact ⟨EQREL_1.Class R (FUNCT_1.apply u y),
        (EQREL_1.def3 hR).mpr ⟨FUNCT_1.apply u y, huy, rfl⟩, y, hyx, rfl⟩)
  rcases hEx with ⟨g, hg, hgspec⟩
  refine ⟨g, hg, ?_⟩
  intro x y hx hyx
  rcases hgspec x hx with ⟨y0, hy0x, hgx⟩
  rcases (EQREL_1.th36 hR hx) with ⟨a, haD, hxeq⟩
  have hyD : y ∈ D := ((ZFMISC_1.def1 D x).mp (EQREL_1.Classes_isSubsetFamily D R x hx)) y hyx
  have hy0D : y0 ∈ D := ((ZFMISC_1.def1 D x).mp (EQREL_1.Classes_isSubsetFamily D R x hx)) y0 hy0x
  have hxa : x = EQREL_1.Class R y := hxeq.trans ((EQREL_1.th23 hR haD).mp (hxeq ▸ hyx))
  have hy0y : TARSKI.pair y0 y ∈ R := by
    rw [hxa] at hy0x
    exact equiv_symm hR ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hR.1) y y0).mp hy0x)
  have hu_rel : TARSKI.pair (FUNCT_1.apply u y0) (FUNCT_1.apply u y) ∈ R :=
    hu.2 y0 y hy0D hyD hy0y
  have huyD : FUNCT_1.apply u y ∈ D := FUNCT_2.th5 hu.1 hD hyD
  have hcl_eq : EQREL_1.Class R (FUNCT_1.apply u y0) = EQREL_1.Class R (FUNCT_1.apply u y) :=
    ((EQREL_1.th23 hR huyD).mp ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hR.1) _ _).mpr (equiv_symm hR hu_rel))).symm
  exact hgx.trans hcl_eq

theorem quotientUnOp_spec {D R u : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D R)
    (hu : isUnOpRespecting D R u) :
    BINOP_1.isUnOp (quotientUnOp D R u) (EQREL_1.Classes D R) ∧
    ∀ x y, x ∈ EQREL_1.Classes D R → y ∈ x →
      FUNCT_1.apply (quotientUnOp D R u) x = EQREL_1.Class R (FUNCT_1.apply u y) := by
  have hex := quotientUnOp_exists hD hR hu
  classical
  unfold quotientUnOp
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Mizar `FILTER_1:def 4`: `b /\/ R`, quotient binary operation on `Class R`. -/
noncomputable def quotientBinOp (D R b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ g, BINOP_1.isBinOp g (EQREL_1.Classes D R) ∧
      ∀ x y x1 y1, x ∈ EQREL_1.Classes D R → y ∈ EQREL_1.Classes D R →
        x1 ∈ x → y1 ∈ y →
        BINOP_1.apply2 g x y = EQREL_1.Class R (BINOP_1.apply2 b x1 y1)
  then Classical.choose h
  else ∅

theorem quotientBinOp_exists {D R b : TarskiSet.{u}}
    (_hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D R)
    (hb : isBinOpRespecting D R b) :
    ∃ g, BINOP_1.isBinOp g (EQREL_1.Classes D R) ∧
      ∀ x y x1 y1, x ∈ EQREL_1.Classes D R → y ∈ EQREL_1.Classes D R →
        x1 ∈ x → y1 ∈ y →
        BINOP_1.apply2 g x y = EQREL_1.Class R (BINOP_1.apply2 b x1 y1) := by
  let C := EQREL_1.Classes D R
  have hEx := FUNCT_2.sch_FuncEx1 (ZFMISC_1.product C C) C
    (fun p z => ∃ x y x1 y1, p = TARSKI.pair x y ∧ x1 ∈ x ∧ y1 ∈ y ∧
      z = EQREL_1.Class R (BINOP_1.apply2 b x1 y1))
    (fun p hp => by
      rcases (ZFMISC_1.def2 C C p).mp hp with ⟨x, y, hx, hy, rfl⟩
      rcases (EQREL_1.th36 hR hx) with ⟨x1, hx1D, hxeq⟩
      rcases (EQREL_1.th36 hR hy) with ⟨y1, hy1D, hyeq⟩
      have hbxy : BINOP_1.apply2 b x1 y1 ∈ D := apply2_mem hb.1 hx1D hy1D
      exact ⟨EQREL_1.Class R (BINOP_1.apply2 b x1 y1),
        (EQREL_1.def3 hR).mpr ⟨_, hbxy, rfl⟩,
        x, y, x1, y1, rfl, hxeq ▸ EQREL_1.th20 (equiv_tol hR) hx1D, hyeq ▸ EQREL_1.th20 (equiv_tol hR) hy1D, rfl⟩)
  rcases hEx with ⟨g, hg, hgspec⟩
  refine ⟨g, hg, ?_⟩
  intro x y x1 y1 hx hy hx1 hy1
  have hp : TARSKI.pair x y ∈ ZFMISC_1.product C C := ZFMISC_1.th87.mpr ⟨hx, hy⟩
  rcases hgspec (TARSKI.pair x y) hp with ⟨x', y', x0, y0, hpeq, hx0, hy0, hgp⟩
  have ⟨hxx', hyy'⟩ := XTUPLE_0.th1 hpeq
  subst hxx'; subst hyy'
  have hx1D : x1 ∈ D := ((ZFMISC_1.def1 D x).mp (EQREL_1.Classes_isSubsetFamily D R x hx)) x1 hx1
  have hx0D : x0 ∈ D := ((ZFMISC_1.def1 D x).mp (EQREL_1.Classes_isSubsetFamily D R x hx)) x0 hx0
  have hy1D : y1 ∈ D := ((ZFMISC_1.def1 D y).mp (EQREL_1.Classes_isSubsetFamily D R y hy)) y1 hy1
  have hy0D : y0 ∈ D := ((ZFMISC_1.def1 D y).mp (EQREL_1.Classes_isSubsetFamily D R y hy)) y0 hy0
  rcases (EQREL_1.th36 hR hx) with ⟨a, haD, hxeq⟩
  rcases (EQREL_1.th36 hR hy) with ⟨c, hcD, hyeq⟩
  have hxcl : x = EQREL_1.Class R x1 := hxeq.trans ((EQREL_1.th23 hR haD).mp (hxeq ▸ hx1))
  have hycl : y = EQREL_1.Class R y1 := hyeq.trans ((EQREL_1.th23 hR hcD).mp (hyeq ▸ hy1))
  have hrx : TARSKI.pair x0 x1 ∈ R := equiv_symm hR ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hR.1) x1 x0).mp (hxcl ▸ hx0))
  have hry : TARSKI.pair y0 y1 ∈ R := equiv_symm hR ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hR.1) y1 y0).mp (hycl ▸ hy0))
  have hrb : TARSKI.pair (BINOP_1.apply2 b x0 y0) (BINOP_1.apply2 b x1 y1) ∈ R :=
    hb.2 x0 x1 y0 y1 hx0D hx1D hy0D hy1D hrx hry
  have hb1D : BINOP_1.apply2 b x1 y1 ∈ D := apply2_mem hb.1 hx1D hy1D
  have hcl : EQREL_1.Class R (BINOP_1.apply2 b x0 y0) = EQREL_1.Class R (BINOP_1.apply2 b x1 y1) :=
    ((EQREL_1.th23 hR hb1D).mp ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hR.1) _ _).mpr (equiv_symm hR hrb))).symm
  exact hgp.trans hcl

theorem quotientBinOp_spec {D R b : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D R)
    (hb : isBinOpRespecting D R b) :
    BINOP_1.isBinOp (quotientBinOp D R b) (EQREL_1.Classes D R) ∧
    ∀ x y x1 y1, x ∈ EQREL_1.Classes D R → y ∈ EQREL_1.Classes D R →
      x1 ∈ x → y1 ∈ y →
      BINOP_1.apply2 (quotientBinOp D R b) x y = EQREL_1.Class R (BINOP_1.apply2 b x1 y1) := by
  have hex := quotientBinOp_exists hD hR hb
  classical
  unfold quotientBinOp
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Mizar `FILTER_1:3`: `(F /\/ RD).(Class(RD, a), Class(RD, b)) = Class(RD, F.(a, b))`. -/
theorem th3 {D RD F a b : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (ha : a ∈ D) (hb : b ∈ D) :
    BINOP_1.apply2 (quotientBinOp D RD F) (EQREL_1.Class RD a) (EQREL_1.Class RD b) =
      EQREL_1.Class RD (BINOP_1.apply2 F a b) :=
  (quotientBinOp_spec hD hR hF).2 _ _ a b
    ((EQREL_1.def3 hR).mpr ⟨a, ha, rfl⟩)
    ((EQREL_1.def3 hR).mpr ⟨b, hb, rfl⟩)
    (EQREL_1.th20 (equiv_tol hR) ha) (EQREL_1.th20 (equiv_tol hR) hb)

/-- Mizar `FILTER_1:sch 1` (`SchAux1`): universal quantification over `Class R`. -/
theorem sch_SchAux1 {D R : TarskiSet.{u}} (hR : isEquivalenceRelation D R)
    (P : TarskiSet.{u} → Prop) (hP : ∀ x, x ∈ D → P (EQREL_1.Class R x)) :
    ∀ x, x ∈ EQREL_1.Classes D R → P x := by
  intro x hx
  rcases EQREL_1.th36 hR hx with ⟨a, ha, rfl⟩
  exact hP a ha

/-- Mizar `FILTER_1:sch 2` (`SchAux2`): binary quantification over `Class R`. -/
theorem sch_SchAux2 {D R : TarskiSet.{u}} (hR : isEquivalenceRelation D R)
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ x y, x ∈ D → y ∈ D → P (EQREL_1.Class R x) (EQREL_1.Class R y)) :
    ∀ x y, x ∈ EQREL_1.Classes D R → y ∈ EQREL_1.Classes D R → P x y := by
  intro x y hx hy
  rcases EQREL_1.th36 hR hx with ⟨a, ha, rfl⟩
  rcases EQREL_1.th36 hR hy with ⟨b, hb, rfl⟩
  exact hP a b ha hb

/-- Mizar `FILTER_1:sch 3` (`SchAux3`): ternary quantification over `Class R`. -/
theorem sch_SchAux3 {D R : TarskiSet.{u}} (hR : isEquivalenceRelation D R)
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ x y z, x ∈ D → y ∈ D → z ∈ D →
      P (EQREL_1.Class R x) (EQREL_1.Class R y) (EQREL_1.Class R z)) :
    ∀ x y z, x ∈ EQREL_1.Classes D R → y ∈ EQREL_1.Classes D R → z ∈ EQREL_1.Classes D R →
      P x y z := by
  intro x y z hx hy hz
  rcases EQREL_1.th36 hR hx with ⟨a, ha, rfl⟩
  rcases EQREL_1.th36 hR hy with ⟨b, hb, rfl⟩
  rcases EQREL_1.th36 hR hz with ⟨c, hc, rfl⟩
  exact hP a b c ha hb hc

private theorem classes_nonempty {D R : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D R) :
    EQREL_1.Classes D R ≠ (∅ : TarskiSet.{u}) :=
  EQREL_1.partition_nonempty hD (EQREL_1.th33 hR)

/-- Mizar `FILTER_1:4`: `F is commutative -> F /\/ RD is commutative`. -/
theorem th4 {D RD F : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hc : BINOP_1.isCommutative F D) :
    BINOP_1.isCommutative (quotientBinOp D RD F) (EQREL_1.Classes D RD) := by
  intro x y hx hy
  have hx' := mem_of_el (classes_nonempty hD hR) hx
  have hy' := mem_of_el (classes_nonempty hD hR) hy
  rcases EQREL_1.th36 hR hx' with ⟨a, ha, rfl⟩
  rcases EQREL_1.th36 hR hy' with ⟨b, hb, rfl⟩
  rw [th3 hD hR hF ha hb, th3 hD hR hF hb ha,
    hc a b (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)]

/-- Mizar `FILTER_1:5`: `F is associative -> F /\/ RD is associative`. -/
theorem th5 {D RD F : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (ha_op : BINOP_1.isAssociative F D) :
    BINOP_1.isAssociative (quotientBinOp D RD F) (EQREL_1.Classes D RD) := by
  intro x y z hx hy hz
  have hx' := mem_of_el (classes_nonempty hD hR) hx
  have hy' := mem_of_el (classes_nonempty hD hR) hy
  have hz' := mem_of_el (classes_nonempty hD hR) hz
  rcases EQREL_1.th36 hR hx' with ⟨a, ha, rfl⟩
  rcases EQREL_1.th36 hR hy' with ⟨b, hb, rfl⟩
  rcases EQREL_1.th36 hR hz' with ⟨c, hc, rfl⟩
  have hbc := apply2_mem hF.1 hb hc
  have hab := apply2_mem hF.1 ha hb
  rw [th3 hD hR hF hb hc, th3 hD hR hF ha hbc, th3 hD hR hF ha hb, th3 hD hR hF hab hc,
    ha_op a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)]

/-- Mizar `FILTER_1:6`: `d is_a_left_unity_wrt F -> Class(RD, d) is_a_left_unity_wrt F /\/ RD`. -/
theorem th6 {D RD F d : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hd : d ∈ D)
    (hu : BINOP_1.is_a_left_unity_wrt d F D) :
    BINOP_1.is_a_left_unity_wrt (EQREL_1.Class RD d) (quotientBinOp D RD F)
      (EQREL_1.Classes D RD) := by
  intro x hx
  have hx' := mem_of_el (classes_nonempty hD hR) hx
  rcases EQREL_1.th36 hR hx' with ⟨a, ha, rfl⟩
  rw [th3 hD hR hF hd ha, hu a (SUBSET_1.isElement_of ha)]

/-- Mizar `FILTER_1:7`: `d is_a_right_unity_wrt F -> Class(RD, d) is_a_right_unity_wrt F /\/ RD`. -/
theorem th7 {D RD F d : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hd : d ∈ D)
    (hu : BINOP_1.is_a_right_unity_wrt d F D) :
    BINOP_1.is_a_right_unity_wrt (EQREL_1.Class RD d) (quotientBinOp D RD F)
      (EQREL_1.Classes D RD) := by
  intro x hx
  have hx' := mem_of_el (classes_nonempty hD hR) hx
  rcases EQREL_1.th36 hR hx' with ⟨a, ha, rfl⟩
  rw [th3 hD hR hF ha hd, hu a (SUBSET_1.isElement_of ha)]

/-- Mizar `FILTER_1:8`: `d is_a_unity_wrt F -> Class(RD, d) is_a_unity_wrt F /\/ RD`. -/
theorem th8 {D RD F d : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hd : d ∈ D)
    (hu : BINOP_1.is_a_unity_wrt d F D) :
    BINOP_1.is_a_unity_wrt (EQREL_1.Class RD d) (quotientBinOp D RD F)
      (EQREL_1.Classes D RD) :=
  ⟨th6 hD hR hF hd hu.1, th7 hD hR hF hd hu.2⟩

/-- Mizar `FILTER_1:9`: `F is_left_distributive_wrt G -> F /\/ RD is_left_distributive_wrt G /\/ RD`. -/
theorem th9 {D RD F G : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hG : isBinOpRespecting D RD G)
    (hd : BINOP_1.is_left_distributive_wrt F G D) :
    BINOP_1.is_left_distributive_wrt (quotientBinOp D RD F) (quotientBinOp D RD G)
      (EQREL_1.Classes D RD) := by
  intro x y z hx hy hz
  have hx' := mem_of_el (classes_nonempty hD hR) hx
  have hy' := mem_of_el (classes_nonempty hD hR) hy
  have hz' := mem_of_el (classes_nonempty hD hR) hz
  rcases EQREL_1.th36 hR hx' with ⟨a, ha, rfl⟩
  rcases EQREL_1.th36 hR hy' with ⟨b, hb, rfl⟩
  rcases EQREL_1.th36 hR hz' with ⟨c, hc, rfl⟩
  have hGbc := apply2_mem hG.1 hb hc
  have hFab := apply2_mem hF.1 ha hb
  have hFac := apply2_mem hF.1 ha hc
  rw [th3 hD hR hG hb hc, th3 hD hR hF ha hGbc, th3 hD hR hF ha hb, th3 hD hR hF ha hc,
    th3 hD hR hG hFab hFac,
    hd a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)]

/-- Mizar `FILTER_1:10`: `F is_right_distributive_wrt G -> F /\/ RD is_right_distributive_wrt G /\/ RD`. -/
theorem th10 {D RD F G : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hG : isBinOpRespecting D RD G)
    (hd : BINOP_1.is_right_distributive_wrt F G D) :
    BINOP_1.is_right_distributive_wrt (quotientBinOp D RD F) (quotientBinOp D RD G)
      (EQREL_1.Classes D RD) := by
  intro x y z hx hy hz
  have hx' := mem_of_el (classes_nonempty hD hR) hx
  have hy' := mem_of_el (classes_nonempty hD hR) hy
  have hz' := mem_of_el (classes_nonempty hD hR) hz
  rcases EQREL_1.th36 hR hx' with ⟨a, ha, rfl⟩
  rcases EQREL_1.th36 hR hy' with ⟨b, hb, rfl⟩
  rcases EQREL_1.th36 hR hz' with ⟨c, hc, rfl⟩
  have hGab := apply2_mem hG.1 ha hb
  have hFac := apply2_mem hF.1 ha hc
  have hFbc := apply2_mem hF.1 hb hc
  rw [th3 hD hR hG ha hb, th3 hD hR hF hGab hc, th3 hD hR hF ha hc, th3 hD hR hF hb hc,
    th3 hD hR hG hFac hFbc,
    hd a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)]

/-- Mizar `FILTER_1:11`: `F is_distributive_wrt G -> F /\/ RD is_distributive_wrt G /\/ RD`. -/
theorem th11 {D RD F G : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hG : isBinOpRespecting D RD G)
    (hd : BINOP_1.is_distributive_wrt F G D) :
    BINOP_1.is_distributive_wrt (quotientBinOp D RD F) (quotientBinOp D RD G)
      (EQREL_1.Classes D RD) :=
  ⟨th9 hD hR hF hG hd.1, th10 hD hR hF hG hd.2⟩

/-- Mizar `FILTER_1:12`: `F absorbs G -> F /\/ RD absorbs G /\/ RD`. -/
theorem th12 {D RD F G : TarskiSet.{u}}
    (hD : D ≠ (∅ : TarskiSet.{u})) (hR : isEquivalenceRelation D RD)
    (hF : isBinOpRespecting D RD F) (hG : isBinOpRespecting D RD G)
    (habs : LATTICE2.absorbs F G D) :
    LATTICE2.absorbs (quotientBinOp D RD F) (quotientBinOp D RD G)
      (EQREL_1.Classes D RD) := by
  intro x y hx hy
  rcases EQREL_1.th36 hR hx with ⟨a, ha, rfl⟩
  rcases EQREL_1.th36 hR hy with ⟨b, hb, rfl⟩
  have hGab := apply2_mem hG.1 ha hb
  rw [th3 hD hR hG ha hb, th3 hD hR hF ha hGab, habs a b ha hb]

-- ============================================================================
-- Section 3: Implicative Equivalence & Quotient Lattice (Th55–Th58, Th13–Th20)
-- ============================================================================

private theorem filter_mem_meet_iff {L : LattStr.{u}} (hL : isLattice L)
    {F p q : TarskiSet.{u}} (hF : isFilter L F) (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr p q ∈ F ↔ p ∈ F ∧ q ∈ F :=
  ⟨fun h => ⟨hF.2.2.2 _ _ (meet_mem_l hL hp hq) hp (meet_le_left_l hL hp hq) h,
             hF.2.2.2 _ _ (meet_mem_l hL hp hq) hq (meet_le_right_l hL hp hq) h⟩,
   fun ⟨hpF, hqF⟩ => hF.2.2.1 p q hp hq hpF hqF⟩

/-- Mizar `FILTER_1:55`: monotonicity of `=>`. -/
theorem th55 {I : LattStr.{u}} (hI : isILattice I) {i j k : TarskiSet.{u}}
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier) :
    LATTICES.le I.toJoinSemiLattStr (impl I i j)
      (impl I i (LATTICES.join I.toJoinSemiLattStr j k)) ∧
    LATTICES.le I.toJoinSemiLattStr (impl I i j)
      (impl I (LATTICES.meet I.toMeetSemiLattStr i k) j) ∧
    LATTICES.le I.toJoinSemiLattStr (impl I i j)
      (impl I i (LATTICES.join I.toJoinSemiLattStr k j)) ∧
    LATTICES.le I.toJoinSemiLattStr (impl I i j)
      (impl I (LATTICES.meet I.toMeetSemiLattStr k i) j) := by
  have hL := hI.1
  have hij := (FILTER_0.def7 hI hi hj).1
  have hjk := join_mem_l hL hj hk
  have hkj := join_mem_l hL hk hj
  have hik := meet_mem_l hL hi hk
  have hki := meet_mem_l hL hk hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (FILTER_0.def7 hI hi hjk).2.2 _ hij
      (le_trans_l hL (meet_mem_l hL hi hij) hj hjk (FILTER_0.def7 hI hi hj).2.1 (left_le_join_l hL hj hk))
  · exact (FILTER_0.def7 hI hik hj).2.2 _ hij
      (le_trans_l hL (meet_mem_l hL hik hij) (meet_mem_l hL hi hij) hj
        (meet_mono_l hL hik hij hi hij (meet_le_left_l hL hi hk) (le_refl_l hL hij))
        (FILTER_0.def7 hI hi hj).2.1)
  · exact (FILTER_0.def7 hI hi hkj).2.2 _ hij
      (le_trans_l hL (meet_mem_l hL hi hij) hj hkj (FILTER_0.def7 hI hi hj).2.1 (right_le_join_l hL hk hj))
  · exact (FILTER_0.def7 hI hki hj).2.2 _ hij
      (le_trans_l hL (meet_mem_l hL hki hij) (meet_mem_l hL hi hij) hj
        (meet_mono_l hL hki hij hi hij (meet_le_right_l hL hk hi) (le_refl_l hL hij))
        (FILTER_0.def7 hI hi hj).2.1)

/-- Mizar `FILTER_1:56`: `(i => k) /\ (j => k) [= (i \/ j) => k`. -/
theorem th56 {I : LattStr.{u}} (hI : isILattice I) {i j k : TarskiSet.{u}}
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier) :
    LATTICES.le I.toJoinSemiLattStr
      (LATTICES.meet I.toMeetSemiLattStr (impl I i k) (impl I j k))
      (impl I (LATTICES.join I.toJoinSemiLattStr i j) k) := by
  have hL := hI.1
  have hD := FILTER_0.iLattice_isDistributive hI
  have hik := (FILTER_0.def7 hI hi hk).1
  have hjk := (FILTER_0.def7 hI hj hk).1
  have hm := meet_mem_l hL hik hjk
  have hij := join_mem_l hL hi hj
  refine (FILTER_0.def7 hI hij hk).2.2 _ hm ?_
  rw [hL.2.2.2.2.1 _ _ hij hm, hD _ _ _ hm hi hj]
  apply join_le_l hL (meet_mem_l hL hm hi) (meet_mem_l hL hm hj) hk
  · have h1 : LATTICES.le I.toJoinSemiLattStr
        (LATTICES.meet I.toMeetSemiLattStr (LATTICES.meet I.toMeetSemiLattStr (impl I i k) (impl I j k)) i)
        (LATTICES.meet I.toMeetSemiLattStr i (impl I i k)) := by
      rw [hL.2.2.2.2.1 _ i hm hi]
      exact meet_mono_l hL hi hm hi hik (le_refl_l hL hi) (meet_le_left_l hL hik hjk)
    exact le_trans_l hL (meet_mem_l hL hm hi) (meet_mem_l hL hi hik) hk h1 (FILTER_0.def7 hI hi hk).2.1
  · have h2 : LATTICES.le I.toJoinSemiLattStr
        (LATTICES.meet I.toMeetSemiLattStr (LATTICES.meet I.toMeetSemiLattStr (impl I i k) (impl I j k)) j)
        (LATTICES.meet I.toMeetSemiLattStr j (impl I j k)) := by
      rw [hL.2.2.2.2.1 _ j hm hj]
      exact meet_mono_l hL hj hm hj hjk (le_refl_l hL hj) (meet_le_right_l hL hik hjk)
    exact le_trans_l hL (meet_mem_l hL hm hj) (meet_mem_l hL hj hjk) hk h2 (FILTER_0.def7 hI hj hk).2.1

/-- Mizar `FILTER_1:57`: `(i => j) /\ (i => k) [= i => (j /\ k)`. -/
theorem th57 {I : LattStr.{u}} (hI : isILattice I) {i j k : TarskiSet.{u}}
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier) :
    LATTICES.le I.toJoinSemiLattStr
      (LATTICES.meet I.toMeetSemiLattStr (impl I i j) (impl I i k))
      (impl I i (LATTICES.meet I.toMeetSemiLattStr j k)) := by
  have hL := hI.1
  have hij := (FILTER_0.def7 hI hi hj).1
  have hik := (FILTER_0.def7 hI hi hk).1
  have hm := meet_mem_l hL hij hik
  have hjk := meet_mem_l hL hj hk
  refine (FILTER_0.def7 hI hi hjk).2.2 _ hm ?_
  apply le_meet_l hL hj hk (meet_mem_l hL hi hm)
  · exact le_trans_l hL (meet_mem_l hL hi hm) (meet_mem_l hL hi hij) hj
      (meet_mono_l hL hi hm hi hij (le_refl_l hL hi) (meet_le_left_l hL hij hik))
      (FILTER_0.def7 hI hi hj).2.1
  · exact le_trans_l hL (meet_mem_l hL hi hm) (meet_mem_l hL hi hik) hk
      (meet_mono_l hL hi hm hi hik (le_refl_l hL hi) (meet_le_right_l hL hij hik))
      (FILTER_0.def7 hI hi hk).2.1

/-- Mizar `FILTER_1:58`: congruence of `<=>` for join and meet. -/
theorem th58 {I : LattStr.{u}} (hI : isILattice I) {FI i1 i2 j1 j2 : TarskiSet.{u}}
    (hFI : isFilter I FI)
    (hi1 : i1 ∈ I.carrier) (hi2 : i2 ∈ I.carrier) (hj1 : j1 ∈ I.carrier) (hj2 : j2 ∈ I.carrier)
    (hi : iffOp I i1 i2 ∈ FI) (hj : iffOp I j1 j2 ∈ FI) :
    iffOp I (LATTICES.join I.toJoinSemiLattStr i1 j1) (LATTICES.join I.toJoinSemiLattStr i2 j2) ∈ FI ∧
    iffOp I (LATTICES.meet I.toMeetSemiLattStr i1 j1) (LATTICES.meet I.toMeetSemiLattStr i2 j2) ∈ FI := by
  have hL := hI.1
  have ⟨hi12, hi21⟩ := (filter_mem_meet_iff hL hFI (FILTER_0.def7 hI hi1 hi2).1 (FILTER_0.def7 hI hi2 hi1).1).mp hi
  have ⟨hj12, hj21⟩ := (filter_mem_meet_iff hL hFI (FILTER_0.def7 hI hj1 hj2).1 (FILTER_0.def7 hI hj2 hj1).1).mp hj
  have hjoin_dir : ∀ a1 a2 b1 b2, a1 ∈ I.carrier → a2 ∈ I.carrier → b1 ∈ I.carrier → b2 ∈ I.carrier →
      impl I a1 a2 ∈ FI → impl I b1 b2 ∈ FI →
      impl I (LATTICES.join I.toJoinSemiLattStr a1 b1) (LATTICES.join I.toJoinSemiLattStr a2 b2) ∈ FI := by
    intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha hb
    have h1 : impl I a1 (LATTICES.join I.toJoinSemiLattStr a2 b2) ∈ FI :=
      hFI.2.2.2 _ _ (FILTER_0.def7 hI ha1 ha2).1 (FILTER_0.def7 hI ha1 (join_mem_l hL ha2 hb2)).1
        (th55 hI ha1 ha2 hb2).1 ha
    have h2 : impl I b1 (LATTICES.join I.toJoinSemiLattStr a2 b2) ∈ FI :=
      hFI.2.2.2 _ _ (FILTER_0.def7 hI hb1 hb2).1 (FILTER_0.def7 hI hb1 (join_mem_l hL ha2 hb2)).1
        (th55 hI hb1 hb2 ha2).2.2.1 hb
    exact hFI.2.2.2 _ _
      (meet_mem_l hL (FILTER_0.def7 hI ha1 (join_mem_l hL ha2 hb2)).1 (FILTER_0.def7 hI hb1 (join_mem_l hL ha2 hb2)).1)
      (FILTER_0.def7 hI (join_mem_l hL ha1 hb1) (join_mem_l hL ha2 hb2)).1
      (th56 hI ha1 hb1 (join_mem_l hL ha2 hb2))
      (hFI.2.2.1 _ _ (FILTER_0.def7 hI ha1 (join_mem_l hL ha2 hb2)).1
        (FILTER_0.def7 hI hb1 (join_mem_l hL ha2 hb2)).1 h1 h2)
  have hmeet_dir : ∀ a1 a2 b1 b2, a1 ∈ I.carrier → a2 ∈ I.carrier → b1 ∈ I.carrier → b2 ∈ I.carrier →
      impl I a1 a2 ∈ FI → impl I b1 b2 ∈ FI →
      impl I (LATTICES.meet I.toMeetSemiLattStr a1 b1) (LATTICES.meet I.toMeetSemiLattStr a2 b2) ∈ FI := by
    intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha hb
    have h1 : impl I (LATTICES.meet I.toMeetSemiLattStr a1 b1) a2 ∈ FI :=
      hFI.2.2.2 _ _ (FILTER_0.def7 hI ha1 ha2).1 (FILTER_0.def7 hI (meet_mem_l hL ha1 hb1) ha2).1
        (th55 hI ha1 ha2 hb1).2.1 ha
    have h2 : impl I (LATTICES.meet I.toMeetSemiLattStr a1 b1) b2 ∈ FI :=
      hFI.2.2.2 _ _ (FILTER_0.def7 hI hb1 hb2).1 (FILTER_0.def7 hI (meet_mem_l hL ha1 hb1) hb2).1
        (th55 hI hb1 hb2 ha1).2.2.2 hb
    exact hFI.2.2.2 _ _
      (meet_mem_l hL (FILTER_0.def7 hI (meet_mem_l hL ha1 hb1) ha2).1 (FILTER_0.def7 hI (meet_mem_l hL ha1 hb1) hb2).1)
      (FILTER_0.def7 hI (meet_mem_l hL ha1 hb1) (meet_mem_l hL ha2 hb2)).1
      (th57 hI (meet_mem_l hL ha1 hb1) ha2 hb2)
      (hFI.2.2.1 _ _ (FILTER_0.def7 hI (meet_mem_l hL ha1 hb1) ha2).1
        (FILTER_0.def7 hI (meet_mem_l hL ha1 hb1) hb2).1 h1 h2)
  exact ⟨hFI.2.2.1 _ _
      (FILTER_0.def7 hI (join_mem_l hL hi1 hj1) (join_mem_l hL hi2 hj2)).1
      (FILTER_0.def7 hI (join_mem_l hL hi2 hj2) (join_mem_l hL hi1 hj1)).1
      (hjoin_dir i1 i2 j1 j2 hi1 hi2 hj1 hj2 hi12 hj12)
      (hjoin_dir i2 i1 j2 j1 hi2 hi1 hj2 hj1 hi21 hj21),
    hFI.2.2.1 _ _
      (FILTER_0.def7 hI (meet_mem_l hL hi1 hj1) (meet_mem_l hL hi2 hj2)).1
      (FILTER_0.def7 hI (meet_mem_l hL hi2 hj2) (meet_mem_l hL hi1 hj1)).1
      (hmeet_dir i1 i2 j1 j2 hi1 hi2 hj1 hj2 hi12 hj12)
      (hmeet_dir i2 i1 j2 j1 hi2 hi1 hj2 hj1 hi21 hj21)⟩

/-- Mizar `FILTER_1:13`: `the L_join of I` respects `equivalence_wrt FI`. -/
theorem th13 {I : LattStr.{u}} (hI : isILattice I) {FI : TarskiSet.{u}}
    (hFI : isFilter I FI) :
    isBinOpRespecting I.carrier (equivalenceWrt I FI) I.L_join := by
  refine ⟨I.hJoin, fun x1 y1 x2 y2 hx1 hy1 hx2 hy2 h1 h2 => ?_⟩
  have h1' := (FILTER_0.def11 hx1 hy1).mp h1
  have h2' := (FILTER_0.def11 hx2 hy2).mp h2
  exact (FILTER_0.def11 (join_mem_l hI.1 hx1 hx2) (join_mem_l hI.1 hy1 hy2)).mpr
    (th58 hI hFI hx1 hy1 hx2 hy2 h1' h2').1

/-- Mizar `FILTER_1:14`: `the L_meet of I` respects `equivalence_wrt FI`. -/
theorem th14 {I : LattStr.{u}} (hI : isILattice I) {FI : TarskiSet.{u}}
    (hFI : isFilter I FI) :
    isBinOpRespecting I.carrier (equivalenceWrt I FI) I.L_meet := by
  refine ⟨I.hMeet, fun x1 y1 x2 y2 hx1 hy1 hx2 hy2 h1 h2 => ?_⟩
  have h1' := (FILTER_0.def11 hx1 hy1).mp h1
  have h2' := (FILTER_0.def11 hx2 hy2).mp h2
  exact (FILTER_0.def11 (meet_mem_l hI.1 hx1 hx2) (meet_mem_l hI.1 hy1 hy2)).mpr
    (th58 hI hFI hx1 hy1 hx2 hy2 h1' h2').2

theorem equivalenceWrt_isEquiv {I : LattStr.{u}} (hI : isILattice I)
    {FI : TarskiSet.{u}} (hFI : isFilter I FI) :
    isEquivalenceRelation I.carrier (equivalenceWrt I FI) :=
  FILTER_0.th67 hI hFI

/-- Mizar `FILTER_1:def 5`: `L /\/ F`, quotient lattice of an implicative lattice by a filter. -/
noncomputable def quotientLattice {I : LattStr.{u}} (hI : isILattice I)
    {FI : TarskiSet.{u}} (hFI : isFilter I FI) : LattStr.{u} where
  carrier := EQREL_1.Classes I.carrier (equivalenceWrt I FI)
  L_join := quotientBinOp I.carrier (equivalenceWrt I FI) I.L_join
  L_meet := quotientBinOp I.carrier (equivalenceWrt I FI) I.L_meet
  hJoin := (quotientBinOp_spec hI.1.1 (equivalenceWrt_isEquiv hI hFI) (th13 hI hFI)).1
  hMeet := (quotientBinOp_spec hI.1.1 (equivalenceWrt_isEquiv hI hFI) (th14 hI hFI)).1

theorem quotientLattice_isLattice {I : LattStr.{u}} (hI : isILattice I)
    {FI : TarskiSet.{u}} (hFI : isFilter I FI) :
    isLattice (quotientLattice hI hFI) := by
  have hL := hI.1
  have hE := equivalenceWrt_isEquiv hI hFI
  have hJ := th13 hI hFI
  have hM := th14 hI hFI
  have hne : ¬ STRUCT_0.isEmpty (quotientLattice hI hFI).toOneSorted :=
    classes_nonempty hL.1 hE
  have hLike := LATTICE2.th11 (L := quotientLattice hI hFI)
    (th4 hL.1 hE hJ (fun a b ha hb => hL.2.1 a b (mem_of_el hL.1 ha) (mem_of_el hL.1 hb)))
    (th5 hL.1 hE hJ (fun a b c ha hb hc => hL.2.2.1 a b c (mem_of_el hL.1 ha) (mem_of_el hL.1 hb) (mem_of_el hL.1 hc)))
    (th4 hL.1 hE hM (fun a b ha hb => hL.2.2.2.2.1 a b (mem_of_el hL.1 ha) (mem_of_el hL.1 hb)))
    (th5 hL.1 hE hM (fun a b c ha hb hc => hL.2.2.2.2.2.1 a b c (mem_of_el hL.1 ha) (mem_of_el hL.1 hb) (mem_of_el hL.1 hc)))
    (th12 hL.1 hE hJ hM (fun a b ha hb => by
      change LATTICES.join I.toJoinSemiLattStr a (LATTICES.meet I.toMeetSemiLattStr a b) = a
      rw [hL.2.1 a _ ha (meet_mem_l hL ha hb), hL.2.2.2.2.1 a b ha hb]
      exact hL.2.2.2.1 b a hb ha))
    (th12 hL.1 hE hM hJ (fun a b ha hb => hL.2.2.2.2.2.2 a b ha hb))
  exact ⟨hne, hLike⟩

/-- Mizar `FILTER_1:def 6`: `a /\/ F = Class(equivalence_wrt F, a)`. -/
noncomputable abbrev quotientElem (I : LattStr.{u}) (FI a : TarskiSet.{u}) : TarskiSet.{u} :=
  EQREL_1.Class (equivalenceWrt I FI) a

theorem quotientElem_mem {I : LattStr.{u}} (hI : isILattice I)
    {FI a : TarskiSet.{u}} (hFI : isFilter I FI) (ha : a ∈ I.carrier) :
    quotientElem I FI a ∈ (quotientLattice hI hFI).carrier :=
  (EQREL_1.def3 (equivalenceWrt_isEquiv hI hFI)).mpr ⟨a, ha, rfl⟩

/-- Mizar `FILTER_1:15`: `(i /\/ FI) "\/" (j /\/ FI) = (i "\/" j) /\/ FI` & meet. -/
theorem th15 {I : LattStr.{u}} (hI : isILattice I) {FI i j : TarskiSet.{u}}
    (hFI : isFilter I FI) (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) :
    LATTICES.join (quotientLattice hI hFI).toJoinSemiLattStr
      (quotientElem I FI i) (quotientElem I FI j) =
      quotientElem I FI (LATTICES.join I.toJoinSemiLattStr i j) ∧
    LATTICES.meet (quotientLattice hI hFI).toMeetSemiLattStr
      (quotientElem I FI i) (quotientElem I FI j) =
      quotientElem I FI (LATTICES.meet I.toMeetSemiLattStr i j) :=
  ⟨th3 hI.1.1 (equivalenceWrt_isEquiv hI hFI) (th13 hI hFI) hi hj,
   th3 hI.1.1 (equivalenceWrt_isEquiv hI hFI) (th14 hI hFI) hi hj⟩

private theorem impl_eq_top_of_le {I : LattStr.{u}} (hI : isILattice I) {p q : TarskiSet.{u}}
    (hp : p ∈ I.carrier) (hq : q ∈ I.carrier) (hle : LATTICES.le I.toJoinSemiLattStr p q) :
    impl I p q = LATTICES.Top I.toJoinSemiLattStr := by
  have hL := hI.1
  have hTop := LATTICES.Top_spec (FILTER_0.iLattice_isUpperBounded hI)
  have hpq := (FILTER_0.def7 hI hp hq).1
  apply le_antisymm_l hL hpq hTop.1
  · exact (hTop.2 _ hpq).2
  · refine (FILTER_0.def7 hI hp hq).2.2 _ hTop.1 ?_
    have hmt : LATTICES.meet I.toMeetSemiLattStr p (LATTICES.Top I.toJoinSemiLattStr) = p :=
      (le_iff_meet_l hL hp hTop.1).mp (hTop.2 p hp).2
    rw [hmt]
    exact hle

/-- Mizar `FILTER_1:16`: `i /\/ FI [= j /\/ FI iff i => j in FI`. -/
theorem th16 {I : LattStr.{u}} (hI : isILattice I) {FI i j : TarskiSet.{u}}
    (hFI : isFilter I FI) (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) :
    LATTICES.le (quotientLattice hI hFI).toJoinSemiLattStr
      (quotientElem I FI i) (quotientElem I FI j) ↔ impl I i j ∈ FI := by
  have hL := hI.1
  have hE := equivalenceWrt_isEquiv hI hFI
  have hij := join_mem_l hL hi hj
  constructor
  · intro hle
    have hcl : quotientElem I FI (LATTICES.join I.toJoinSemiLattStr i j) = quotientElem I FI j := by
      rw [← (th15 hI hFI hi hj).1]
      exact hle
    have hmem_j : LATTICES.join I.toJoinSemiLattStr i j ∈ quotientElem I FI j := by
      rw [← hcl]
      exact EQREL_1.th20 (equiv_tol hE) hij
    have hrel : TARSKI.pair (LATTICES.join I.toJoinSemiLattStr i j) j ∈ equivalenceWrt I FI :=
      equiv_symm hE ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) j _).mp hmem_j)
    have hiff := (FILTER_0.def11 hij hj).mp hrel
    have h1 := ((filter_mem_meet_iff hL hFI (FILTER_0.def7 hI hij hj).1 (FILTER_0.def7 hI hj hij).1).mp hiff).1
    have hle_impl : LATTICES.le I.toJoinSemiLattStr (impl I (LATTICES.join I.toJoinSemiLattStr i j) j) (impl I i j) := by
      refine (FILTER_0.def7 hI hi hj).2.2 _ (FILTER_0.def7 hI hij hj).1 ?_
      exact le_trans_l hL (meet_mem_l hL hi (FILTER_0.def7 hI hij hj).1)
        (meet_mem_l hL hij (FILTER_0.def7 hI hij hj).1) hj
        (meet_mono_l hL hi (FILTER_0.def7 hI hij hj).1 hij (FILTER_0.def7 hI hij hj).1
          (left_le_join_l hL hi hj) (le_refl_l hL (FILTER_0.def7 hI hij hj).1))
        (FILTER_0.def7 hI hij hj).2.1
    exact hFI.2.2.2 _ _ (FILTER_0.def7 hI hij hj).1 (FILTER_0.def7 hI hi hj).1 hle_impl h1
  · intro hijF
    change LATTICES.join (quotientLattice hI hFI).toJoinSemiLattStr
      (quotientElem I FI i) (quotientElem I FI j) = quotientElem I FI j
    rw [(th15 hI hFI hi hj).1]
    have hjjF : impl I j j ∈ FI := by
      rw [FILTER_0.th28 hI hj]
      exact FILTER_0.th11 hL (FILTER_0.iLattice_isUpperBounded hI) hFI
    have h1 : impl I (LATTICES.join I.toJoinSemiLattStr i j) j ∈ FI :=
      hFI.2.2.2 _ _
        (meet_mem_l hL (FILTER_0.def7 hI hi hj).1 (FILTER_0.def7 hI hj hj).1)
        (FILTER_0.def7 hI hij hj).1 (th56 hI hi hj hj)
        (hFI.2.2.1 _ _ (FILTER_0.def7 hI hi hj).1 (FILTER_0.def7 hI hj hj).1 hijF hjjF)
    have h2 : impl I j (LATTICES.join I.toJoinSemiLattStr i j) ∈ FI := by
      rw [impl_eq_top_of_le hI hj hij (right_le_join_l hL hi hj)]
      exact FILTER_0.th11 hL (FILTER_0.iLattice_isUpperBounded hI) hFI
    have hrel : TARSKI.pair (LATTICES.join I.toJoinSemiLattStr i j) j ∈ equivalenceWrt I FI :=
      (FILTER_0.def11 hij hj).mpr
        (hFI.2.2.1 _ _ (FILTER_0.def7 hI hij hj).1 (FILTER_0.def7 hI hj hij).1 h1 h2)
    exact ((EQREL_1.th23 hE hj).mp ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) j _).mpr (equiv_symm hE hrel))).symm

/-- Mizar `FILTER_1:17`: `(i /\ j) => k = i => (j => k)`. -/
theorem th17 {I : LattStr.{u}} (hI : isILattice I) {i j k : TarskiSet.{u}}
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier) :
    impl I (LATTICES.meet I.toMeetSemiLattStr i j) k = impl I i (impl I j k) := by
  have hL := hI.1
  have hij := meet_mem_l hL hi hj
  have hjk := (FILTER_0.def7 hI hj hk).1
  have h1 := (FILTER_0.def7 hI hij hk).1
  have h2 := (FILTER_0.def7 hI hi hjk).1
  apply le_antisymm_l hL h1 h2
  · refine (FILTER_0.def7 hI hi hjk).2.2 _ h1 ?_
    refine (FILTER_0.def7 hI hj hk).2.2 _ (meet_mem_l hL hi h1) ?_
    rw [hL.2.2.2.2.1 j _ hj (meet_mem_l hL hi h1),
      ← hL.2.2.2.2.2.1 i (impl I (LATTICES.meet I.toMeetSemiLattStr i j) k) j hi h1 hj,
      hL.2.2.2.2.1 (impl I (LATTICES.meet I.toMeetSemiLattStr i j) k) j h1 hj,
      hL.2.2.2.2.2.1 i j (impl I (LATTICES.meet I.toMeetSemiLattStr i j) k) hi hj h1]
    exact (FILTER_0.def7 hI hij hk).2.1
  · refine (FILTER_0.def7 hI hij hk).2.2 _ h2 ?_
    rw [← hL.2.2.2.2.2.1 i j (impl I i (impl I j k)) hi hj h2,
      hL.2.2.2.2.1 j (impl I i (impl I j k)) hj h2,
      hL.2.2.2.2.2.1 i (impl I i (impl I j k)) j hi h2 hj,
      hL.2.2.2.2.1 _ j (meet_mem_l hL hi h2) hj]
    exact le_trans_l hL (meet_mem_l hL hj (meet_mem_l hL hi h2)) (meet_mem_l hL hj hjk) hk
      (meet_mono_l hL hj (meet_mem_l hL hi h2) hj hjk (le_refl_l hL hj) (FILTER_0.def7 hI hi hjk).2.1)
      (FILTER_0.def7 hI hj hk).2.1

/-- Mizar `FILTER_1:18`: if `I` is lower-bounded, `I /\/ FI` is lower-bounded with
`Bottom (I /\/ FI) = (Bottom I) /\/ FI`. -/
theorem th18 {I : LattStr.{u}} (hI : isILattice I) {FI : TarskiSet.{u}}
    (hFI : isFilter I FI) (h0 : isLowerBounded I.toMeetSemiLattStr) :
    isLowerBounded (quotientLattice hI hFI).toMeetSemiLattStr ∧
    LATTICES.Bottom (quotientLattice hI hFI).toMeetSemiLattStr =
      quotientElem I FI (LATTICES.Bottom I.toMeetSemiLattStr) := by
  have hL := hI.1
  have hE := equivalenceWrt_isEquiv hI hFI
  have hBot := LATTICES.Bottom_spec h0
  have hlb : isLowerBounded (quotientLattice hI hFI).toMeetSemiLattStr := by
    refine ⟨quotientElem I FI (LATTICES.Bottom I.toMeetSemiLattStr),
      quotientElem_mem hI hFI hBot.1, ?_⟩
    intro a ha
    rcases EQREL_1.th36 hE ha with ⟨x, hx, rfl⟩
    have h1 := (th15 hI hFI hBot.1 hx).2
    have h2 := (th15 hI hFI hx hBot.1).2
    exact ⟨h1.trans (congrArg (quotientElem I FI) (hBot.2 x hx).1),
           h2.trans (congrArg (quotientElem I FI) (hBot.2 x hx).2)⟩
  refine ⟨hlb, ?_⟩
  have hQ := quotientLattice_isLattice hI hFI
  have hQBot := LATTICES.Bottom_spec hlb
  have hmem := quotientElem_mem hI hFI hBot.1
  rcases EQREL_1.th36 hE hQBot.1 with ⟨x, hx, hxeq⟩
  have h1 : LATTICES.meet (quotientLattice hI hFI).toMeetSemiLattStr
      (LATTICES.Bottom (quotientLattice hI hFI).toMeetSemiLattStr)
      (quotientElem I FI (LATTICES.Bottom I.toMeetSemiLattStr)) =
      LATTICES.Bottom (quotientLattice hI hFI).toMeetSemiLattStr :=
    (hQBot.2 _ hmem).1
  have h2 : LATTICES.meet (quotientLattice hI hFI).toMeetSemiLattStr
      (LATTICES.Bottom (quotientLattice hI hFI).toMeetSemiLattStr)
      (quotientElem I FI (LATTICES.Bottom I.toMeetSemiLattStr)) =
      quotientElem I FI (LATTICES.Bottom I.toMeetSemiLattStr) := by
    rw [hxeq, (th15 hI hFI hx hBot.1).2, (hBot.2 x hx).2]
  exact h1.symm.trans h2

/-- Mizar `FILTER_1:19`: `I /\/ FI` is upper-bounded with `Top (I /\/ FI) = (Top I) /\/ FI`. -/
theorem th19 {I : LattStr.{u}} (hI : isILattice I) {FI : TarskiSet.{u}}
    (hFI : isFilter I FI) :
    isUpperBounded (quotientLattice hI hFI).toJoinSemiLattStr ∧
    LATTICES.Top (quotientLattice hI hFI).toJoinSemiLattStr =
      quotientElem I FI (LATTICES.Top I.toJoinSemiLattStr) := by
  have hE := equivalenceWrt_isEquiv hI hFI
  have h1 := FILTER_0.iLattice_isUpperBounded hI
  have hTop := LATTICES.Top_spec h1
  have hub : isUpperBounded (quotientLattice hI hFI).toJoinSemiLattStr := by
    refine ⟨quotientElem I FI (LATTICES.Top I.toJoinSemiLattStr),
      quotientElem_mem hI hFI hTop.1, ?_⟩
    intro a ha
    rcases EQREL_1.th36 hE ha with ⟨x, hx, rfl⟩
    exact ⟨(th15 hI hFI hTop.1 hx).1.trans (congrArg (quotientElem I FI) (hTop.2 x hx).1),
           (th15 hI hFI hx hTop.1).1.trans (congrArg (quotientElem I FI) (hTop.2 x hx).2)⟩
  refine ⟨hub, ?_⟩
  have hQTop := LATTICES.Top_spec hub
  have hmem := quotientElem_mem hI hFI hTop.1
  rcases EQREL_1.th36 hE hQTop.1 with ⟨x, hx, hxeq⟩
  have ha : LATTICES.join (quotientLattice hI hFI).toJoinSemiLattStr
      (LATTICES.Top (quotientLattice hI hFI).toJoinSemiLattStr)
      (quotientElem I FI (LATTICES.Top I.toJoinSemiLattStr)) =
      LATTICES.Top (quotientLattice hI hFI).toJoinSemiLattStr :=
    (hQTop.2 _ hmem).1
  have hb : LATTICES.join (quotientLattice hI hFI).toJoinSemiLattStr
      (LATTICES.Top (quotientLattice hI hFI).toJoinSemiLattStr)
      (quotientElem I FI (LATTICES.Top I.toJoinSemiLattStr)) =
      quotientElem I FI (LATTICES.Top I.toJoinSemiLattStr) := by
    rw [hxeq, (th15 hI hFI hx hTop.1).1, (hTop.2 x hx).2]
  exact ha.symm.trans hb

/-- Mizar `FILTER_1` registration: `I /\/ FI` is implicative (hence an `I_Lattice`). -/
theorem quotientLattice_isImplicative {I : LattStr.{u}} (hI : isILattice I)
    {FI : TarskiSet.{u}} (hFI : isFilter I FI) :
    isILattice (quotientLattice hI hFI) := by
  have hE := equivalenceWrt_isEquiv hI hFI
  refine ⟨quotientLattice_isLattice hI hFI, ?_⟩
  intro p q hp hq
  rcases EQREL_1.th36 hE hp with ⟨i, hi, rfl⟩
  rcases EQREL_1.th36 hE hq with ⟨j, hj, rfl⟩
  have hij := (FILTER_0.def7 hI hi hj).1
  refine ⟨quotientElem I FI (impl I i j), quotientElem_mem hI hFI hij, ?_, ?_⟩
  · rw [(th15 hI hFI hi hij).2]
    refine (th16 hI hFI (meet_mem_l hI.1 hi hij) hj).mpr ?_
    rw [impl_eq_top_of_le hI (meet_mem_l hI.1 hi hij) hj (FILTER_0.def7 hI hi hj).2.1]
    exact FILTER_0.th11 hI.1 (FILTER_0.iLattice_isUpperBounded hI) hFI
  · intro r hr hle
    rcases EQREL_1.th36 hE hr with ⟨k, hk, rfl⟩
    rw [(th15 hI hFI hi hk).2] at hle
    have h1 : impl I (LATTICES.meet I.toMeetSemiLattStr i k) j ∈ FI :=
      (th16 hI hFI (meet_mem_l hI.1 hi hk) hj).mp hle
    rw [hI.1.2.2.2.2.1 i k hi hk, th17 hI hk hi hj] at h1
    exact (th16 hI hFI hk hij).mpr h1

/-- Mizar `FILTER_1:20`: `B /\/ FB is B_Lattice`. -/
theorem th20 {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {FB : TarskiSet.{u}} (hFB : isFilter B FB) :
    isLattice (quotientLattice (FILTER_0.boolean_isILattice hL hB) hFB) ∧
    isBoolean (quotientLattice (FILTER_0.boolean_isILattice hL hB) hFB) := by
  have hI := FILTER_0.boolean_isILattice hL hB
  have hQ := quotientLattice_isLattice hI hFB
  have hQI := quotientLattice_isImplicative hI hFB
  have hQ0 := th18 hI hFB hB.1.1
  have hQ1 := th19 hI hFB
  have hE := equivalenceWrt_isEquiv hI hFB
  refine ⟨hQ, ⟨hQ0.1, hQ1.1⟩, ?_, FILTER_0.iLattice_isDistributive hQI⟩
  intro x hx
  rcases EQREL_1.th36 hE hx with ⟨a, ha, rfl⟩
  rcases hB.2.1 a ha with ⟨ca, hca, hcomp⟩
  refine ⟨quotientElem B FB ca, quotientElem_mem hI hFB hca, ?_⟩
  have hj1 := (th15 hI hFB hca ha).1.trans (congrArg (quotientElem B FB) hcomp.1)
  have hj2 := (th15 hI hFB ha hca).1.trans (congrArg (quotientElem B FB) hcomp.2.1)
  have hm1 := (th15 hI hFB hca ha).2.trans (congrArg (quotientElem B FB) hcomp.2.2.1)
  have hm2 := (th15 hI hFB ha hca).2.trans (congrArg (quotientElem B FB) hcomp.2.2.2)
  exact ⟨hj1.trans hQ1.2.symm, hj2.trans hQ1.2.symm, hm1.trans hQ0.2.symm, hm2.trans hQ0.2.symm⟩


-- ============================================================================
-- Section 4: Product of Binary Operations (Def8, AuxCart1–3, Th21–Th30)
-- ============================================================================

/-- Mizar `FILTER_1:def 8` (redefine): `|:f1, f2:|` is a `BinOp of [:D1, D2:]`. -/
theorem productPair_isBinOp {D1 D2 f1 f2 : TarskiSet.{u}}
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2) :
    BINOP_1.isBinOp (FUNCT_4.productPair f1 f2) (ZFMISC_1.product D1 D2) := by
  have hpf := FUNCT_4.th59 (X := D1) (Y := D1) (Z := D1) (X9 := D2) (Y9 := D2) (Z9 := D2)
    ⟨hf1.1.1, hf1.1.2⟩ ⟨hf2.1.1, hf2.1.2⟩
  refine ⟨⟨hpf.1, hpf.2⟩, ?_, ?_⟩
  · intro hne
    have hD1 : D1 ≠ (∅ : TarskiSet.{u}) := fun h => hne (by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ZFMISC_1.def2 D1 D2 x).mp hx with ⟨a, _, ha, _, _⟩
        rw [h] at ha; exact ((XBOOLE_0.empty_iff a).mp ha).elim
      · intro hx; exact absurd hx (XBOOLE_0.empty_iff x).mp)
    have hD2 : D2 ≠ (∅ : TarskiSet.{u}) := fun h => hne (by
      apply TARSKI.extensionality; intro x; constructor
      · intro hx; rcases (ZFMISC_1.def2 D1 D2 x).mp hx with ⟨_, b, _, hb, _⟩
        rw [h] at hb; exact ((XBOOLE_0.empty_iff b).mp hb).elim
      · intro hx; exact absurd hx (XBOOLE_0.empty_iff x).mp)
    exact FUNCT_4.th58 (hf1.2.1 hD1) (hf2.2.1 hD2)
  · intro hemp
    apply TARSKI.extensionality
    intro z
    constructor
    · intro hz
      have hz' := hpf.2 z hz
      rcases (ZFMISC_1.def2 _ _ z).mp hz' with ⟨_, y, _, hy, _⟩
      rw [hemp] at hy
      exact ((XBOOLE_0.empty_iff y).mp hy).elim
    · intro hz
      exact absurd hz (XBOOLE_0.empty_iff z).mp

/-- Mizar `FILTER_1:21`: `|:f1, f2:|.([a1, a2], [b1, b2]) = [f1.(a1, b1), f2.(a2, b2)]`. -/
theorem th21 {D1 D2 f1 f2 a1 b1 a2 b2 : TarskiSet.{u}}
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (ha1 : a1 ∈ D1) (hb1 : b1 ∈ D1) (ha2 : a2 ∈ D2) (hb2 : b2 ∈ D2) :
    BINOP_1.apply2 (FUNCT_4.productPair f1 f2) (TARSKI.pair a1 a2) (TARSKI.pair b1 b2) =
      TARSKI.pair (BINOP_1.apply2 f1 a1 b1) (BINOP_1.apply2 f2 a2 b2) := by
  have hD1 : D1 ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff a1).mp (h ▸ ha1)
  have hD2 : D2 ≠ (∅ : TarskiSet.{u}) := fun h => (XBOOLE_0.empty_iff a2).mp (h ▸ ha2)
  have hd1 : TARSKI.pair a1 b1 ∈ RELAT_1.dom f1 := by
    rw [hf1.2.1 hD1]
    exact ZFMISC_1.th87.mpr ⟨ha1, hb1⟩
  have hd2 : TARSKI.pair a2 b2 ∈ RELAT_1.dom f2 := by
    rw [hf2.2.1 hD2]
    exact ZFMISC_1.th87.mpr ⟨ha2, hb2⟩
  exact FUNCT_4.th55 ((FUNCT_4.th54 f1 f2 a1 a2 b1 b2).mpr ⟨hd1, hd2⟩)

/-- Mizar `FILTER_1:sch 4` (`AuxCart1`): universal quantification over `[:D1, D2:]`. -/
theorem sch_AuxCart1 {D1 D2 : TarskiSet.{u}} (P : TarskiSet.{u} → Prop)
    (hP : ∀ d1 d2, d1 ∈ D1 → d2 ∈ D2 → P (TARSKI.pair d1 d2)) :
    ∀ d, d ∈ ZFMISC_1.product D1 D2 → P d := by
  intro d hd
  rcases (ZFMISC_1.def2 D1 D2 d).mp hd with ⟨d1, d2, hd1, hd2, rfl⟩
  exact hP d1 d2 hd1 hd2

/-- Mizar `FILTER_1:sch 5` (`AuxCart2`): binary quantification over `[:D1, D2:]`. -/
theorem sch_AuxCart2 {D1 D2 : TarskiSet.{u}} (P : TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ d1 d1' d2 d2', d1 ∈ D1 → d1' ∈ D1 → d2 ∈ D2 → d2' ∈ D2 →
      P (TARSKI.pair d1 d2) (TARSKI.pair d1' d2')) :
    ∀ d d', d ∈ ZFMISC_1.product D1 D2 → d' ∈ ZFMISC_1.product D1 D2 → P d d' := by
  intro d d' hd hd'
  rcases (ZFMISC_1.def2 D1 D2 d).mp hd with ⟨d1, d2, hd1, hd2, rfl⟩
  rcases (ZFMISC_1.def2 D1 D2 d').mp hd' with ⟨d1', d2', hd1', hd2', rfl⟩
  exact hP d1 d1' d2 d2' hd1 hd1' hd2 hd2'

/-- Mizar `FILTER_1:sch 6` (`AuxCart3`): ternary quantification over `[:D1, D2:]`. -/
theorem sch_AuxCart3 {D1 D2 : TarskiSet.{u}}
    (P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop)
    (hP : ∀ a1 b1 c1 a2 b2 c2, a1 ∈ D1 → b1 ∈ D1 → c1 ∈ D1 → a2 ∈ D2 → b2 ∈ D2 → c2 ∈ D2 →
      P (TARSKI.pair a1 a2) (TARSKI.pair b1 b2) (TARSKI.pair c1 c2)) :
    ∀ a b c, a ∈ ZFMISC_1.product D1 D2 → b ∈ ZFMISC_1.product D1 D2 →
      c ∈ ZFMISC_1.product D1 D2 → P a b c := by
  intro a b c ha hb hc
  rcases (ZFMISC_1.def2 D1 D2 a).mp ha with ⟨a1, a2, ha1, ha2, rfl⟩
  rcases (ZFMISC_1.def2 D1 D2 b).mp hb with ⟨b1, b2, hb1, hb2, rfl⟩
  rcases (ZFMISC_1.def2 D1 D2 c).mp hc with ⟨c1, c2, hc1, hc2, rfl⟩
  exact hP a1 b1 c1 a2 b2 c2 ha1 hb1 hc1 ha2 hb2 hc2

private theorem prod_nonempty {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ≠ (∅ : TarskiSet.{u})) (h2 : D2 ≠ (∅ : TarskiSet.{u})) :
    ZFMISC_1.product D1 D2 ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 h1 with ⟨x, hx⟩
  rcases XBOOLE_0.th7 h2 with ⟨y, hy⟩
  intro hemp
  have hp : TARSKI.pair x y ∈ ZFMISC_1.product D1 D2 := ZFMISC_1.th87.mpr ⟨hx, hy⟩
  rw [hemp] at hp
  exact (XBOOLE_0.empty_iff _).mp hp

/-- Mizar `FILTER_1:22`: `f1` and `f2` commutative iff `|:f1, f2:|` commutative. -/
theorem th22 {D1 D2 f1 f2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2) :
    (BINOP_1.isCommutative f1 D1 ∧ BINOP_1.isCommutative f2 D2) ↔
    BINOP_1.isCommutative (FUNCT_4.productPair f1 f2) (ZFMISC_1.product D1 D2) := by
  have hPne := prod_nonempty hD1 hD2
  constructor
  · intro ⟨hc1, hc2⟩ x y hx hy
    rcases (ZFMISC_1.def2 D1 D2 x).mp (mem_of_el hPne hx) with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 y).mp (mem_of_el hPne hy) with ⟨b1, b2, hb1, hb2, rfl⟩
    rw [th21 hf1 hf2 ha1 hb1 ha2 hb2, th21 hf1 hf2 hb1 ha1 hb2 ha2,
      hc1 a1 b1 (SUBSET_1.isElement_of ha1) (SUBSET_1.isElement_of hb1),
      hc2 a2 b2 (SUBSET_1.isElement_of ha2) (SUBSET_1.isElement_of hb2)]
  · intro hc
    rcases XBOOLE_0.th7 hD1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 hD2 with ⟨d2, hd2⟩
    constructor
    · intro a1 b1 ha1 hb1
      have ha1' := mem_of_el hD1 ha1
      have hb1' := mem_of_el hD1 hb1
      have h := hc (TARSKI.pair a1 d2) (TARSKI.pair b1 d2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨ha1', hd2⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hb1', hd2⟩))
      rw [th21 hf1 hf2 ha1' hb1' hd2 hd2, th21 hf1 hf2 hb1' ha1' hd2 hd2] at h
      exact (XTUPLE_0.th1 h).1
    · intro a2 b2 ha2 hb2
      have ha2' := mem_of_el hD2 ha2
      have hb2' := mem_of_el hD2 hb2
      have h := hc (TARSKI.pair d1 a2) (TARSKI.pair d1 b2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, ha2'⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, hb2'⟩))
      rw [th21 hf1 hf2 hd1 hd1 ha2' hb2', th21 hf1 hf2 hd1 hd1 hb2' ha2'] at h
      exact (XTUPLE_0.th1 h).2

/-- Mizar `FILTER_1:23`: `f1` and `f2` associative iff `|:f1, f2:|` associative. -/
theorem th23 {D1 D2 f1 f2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2) :
    (BINOP_1.isAssociative f1 D1 ∧ BINOP_1.isAssociative f2 D2) ↔
    BINOP_1.isAssociative (FUNCT_4.productPair f1 f2) (ZFMISC_1.product D1 D2) := by
  have hPne := prod_nonempty hD1 hD2
  constructor
  · intro ⟨ha1_op, ha2_op⟩ x y z hx hy hz
    rcases (ZFMISC_1.def2 D1 D2 x).mp (mem_of_el hPne hx) with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 y).mp (mem_of_el hPne hy) with ⟨b1, b2, hb1, hb2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 z).mp (mem_of_el hPne hz) with ⟨c1, c2, hc1, hc2, rfl⟩
    rw [th21 hf1 hf2 hb1 hc1 hb2 hc2,
      th21 hf1 hf2 ha1 (apply2_mem hf1 hb1 hc1) ha2 (apply2_mem hf2 hb2 hc2),
      th21 hf1 hf2 ha1 hb1 ha2 hb2,
      th21 hf1 hf2 (apply2_mem hf1 ha1 hb1) hc1 (apply2_mem hf2 ha2 hb2) hc2,
      ha1_op a1 b1 c1 (SUBSET_1.isElement_of ha1) (SUBSET_1.isElement_of hb1) (SUBSET_1.isElement_of hc1),
      ha2_op a2 b2 c2 (SUBSET_1.isElement_of ha2) (SUBSET_1.isElement_of hb2) (SUBSET_1.isElement_of hc2)]
  · intro hassoc
    rcases XBOOLE_0.th7 hD1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 hD2 with ⟨d2, hd2⟩
    constructor
    · intro a1 b1 c1 ha1 hb1 hc1
      have ha1' := mem_of_el hD1 ha1
      have hb1' := mem_of_el hD1 hb1
      have hc1' := mem_of_el hD1 hc1
      have h := hassoc (TARSKI.pair a1 d2) (TARSKI.pair b1 d2) (TARSKI.pair c1 d2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨ha1', hd2⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hb1', hd2⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hc1', hd2⟩))
      rw [th21 hf1 hf2 hb1' hc1' hd2 hd2,
        th21 hf1 hf2 ha1' (apply2_mem hf1 hb1' hc1') hd2 (apply2_mem hf2 hd2 hd2),
        th21 hf1 hf2 ha1' hb1' hd2 hd2,
        th21 hf1 hf2 (apply2_mem hf1 ha1' hb1') hc1' (apply2_mem hf2 hd2 hd2) hd2] at h
      exact (XTUPLE_0.th1 h).1
    · intro a2 b2 c2 ha2 hb2 hc2
      have ha2' := mem_of_el hD2 ha2
      have hb2' := mem_of_el hD2 hb2
      have hc2' := mem_of_el hD2 hc2
      have h := hassoc (TARSKI.pair d1 a2) (TARSKI.pair d1 b2) (TARSKI.pair d1 c2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, ha2'⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, hb2'⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, hc2'⟩))
      rw [th21 hf1 hf2 hd1 hd1 hb2' hc2',
        th21 hf1 hf2 hd1 (apply2_mem hf1 hd1 hd1) ha2' (apply2_mem hf2 hb2' hc2'),
        th21 hf1 hf2 hd1 hd1 ha2' hb2',
        th21 hf1 hf2 (apply2_mem hf1 hd1 hd1) hd1 (apply2_mem hf2 ha2' hb2') hc2'] at h
      exact (XTUPLE_0.th1 h).2

/-- Mizar `FILTER_1:24`: left unity in product operation. -/
theorem th24 {D1 D2 f1 f2 a1 a2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (ha1 : a1 ∈ D1) (ha2 : a2 ∈ D2) :
    (BINOP_1.is_a_left_unity_wrt a1 f1 D1 ∧ BINOP_1.is_a_left_unity_wrt a2 f2 D2) ↔
    BINOP_1.is_a_left_unity_wrt (TARSKI.pair a1 a2) (FUNCT_4.productPair f1 f2)
      (ZFMISC_1.product D1 D2) := by
  have hPne := prod_nonempty hD1 hD2
  constructor
  · intro ⟨hu1, hu2⟩ x hx
    rcases (ZFMISC_1.def2 D1 D2 x).mp (mem_of_el hPne hx) with ⟨b1, b2, hb1, hb2, rfl⟩
    rw [th21 hf1 hf2 ha1 hb1 ha2 hb2,
      hu1 b1 (SUBSET_1.isElement_of hb1), hu2 b2 (SUBSET_1.isElement_of hb2)]
  · intro hu
    constructor
    · intro b1 hb1
      have hb1' := mem_of_el hD1 hb1
      have h := hu (TARSKI.pair b1 a2) (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hb1', ha2⟩))
      rw [th21 hf1 hf2 ha1 hb1' ha2 ha2] at h
      exact (XTUPLE_0.th1 h).1
    · intro b2 hb2
      have hb2' := mem_of_el hD2 hb2
      have h := hu (TARSKI.pair a1 b2) (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨ha1, hb2'⟩))
      rw [th21 hf1 hf2 ha1 ha1 ha2 hb2'] at h
      exact (XTUPLE_0.th1 h).2

/-- Mizar `FILTER_1:25`: right unity in product operation. -/
theorem th25 {D1 D2 f1 f2 a1 a2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (ha1 : a1 ∈ D1) (ha2 : a2 ∈ D2) :
    (BINOP_1.is_a_right_unity_wrt a1 f1 D1 ∧ BINOP_1.is_a_right_unity_wrt a2 f2 D2) ↔
    BINOP_1.is_a_right_unity_wrt (TARSKI.pair a1 a2) (FUNCT_4.productPair f1 f2)
      (ZFMISC_1.product D1 D2) := by
  have hPne := prod_nonempty hD1 hD2
  constructor
  · intro ⟨hu1, hu2⟩ x hx
    rcases (ZFMISC_1.def2 D1 D2 x).mp (mem_of_el hPne hx) with ⟨b1, b2, hb1, hb2, rfl⟩
    rw [th21 hf1 hf2 hb1 ha1 hb2 ha2,
      hu1 b1 (SUBSET_1.isElement_of hb1), hu2 b2 (SUBSET_1.isElement_of hb2)]
  · intro hu
    constructor
    · intro b1 hb1
      have hb1' := mem_of_el hD1 hb1
      have h := hu (TARSKI.pair b1 a2) (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hb1', ha2⟩))
      rw [th21 hf1 hf2 hb1' ha1 ha2 ha2] at h
      exact (XTUPLE_0.th1 h).1
    · intro b2 hb2
      have hb2' := mem_of_el hD2 hb2
      have h := hu (TARSKI.pair a1 b2) (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨ha1, hb2'⟩))
      rw [th21 hf1 hf2 ha1 ha1 hb2' ha2] at h
      exact (XTUPLE_0.th1 h).2

/-- Mizar `FILTER_1:26`: unity in product operation. -/
theorem th26 {D1 D2 f1 f2 a1 a2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (ha1 : a1 ∈ D1) (ha2 : a2 ∈ D2) :
    (BINOP_1.is_a_unity_wrt a1 f1 D1 ∧ BINOP_1.is_a_unity_wrt a2 f2 D2) ↔
    BINOP_1.is_a_unity_wrt (TARSKI.pair a1 a2) (FUNCT_4.productPair f1 f2)
      (ZFMISC_1.product D1 D2) := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨(th24 hD1 hD2 hf1 hf2 ha1 ha2).mp ⟨h1.1, h2.1⟩,
           (th25 hD1 hD2 hf1 hf2 ha1 ha2).mp ⟨h1.2, h2.2⟩⟩
  · intro h
    have hl := (th24 hD1 hD2 hf1 hf2 ha1 ha2).mpr h.1
    have hr := (th25 hD1 hD2 hf1 hf2 ha1 ha2).mpr h.2
    exact ⟨⟨hl.1, hr.1⟩, ⟨hl.2, hr.2⟩⟩

/-- Mizar `FILTER_1:27`: left distributivity in product operation. -/
theorem th27 {D1 D2 f1 f2 g1 g2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (hg1 : BINOP_1.isBinOp g1 D1) (hg2 : BINOP_1.isBinOp g2 D2) :
    (BINOP_1.is_left_distributive_wrt f1 g1 D1 ∧ BINOP_1.is_left_distributive_wrt f2 g2 D2) ↔
    BINOP_1.is_left_distributive_wrt (FUNCT_4.productPair f1 f2) (FUNCT_4.productPair g1 g2)
      (ZFMISC_1.product D1 D2) := by
  have hPne := prod_nonempty hD1 hD2
  constructor
  · intro ⟨hd1, hd2⟩ x y z hx hy hz
    rcases (ZFMISC_1.def2 D1 D2 x).mp (mem_of_el hPne hx) with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 y).mp (mem_of_el hPne hy) with ⟨b1, b2, hb1, hb2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 z).mp (mem_of_el hPne hz) with ⟨c1, c2, hc1, hc2, rfl⟩
    rw [th21 hg1 hg2 hb1 hc1 hb2 hc2,
      th21 hf1 hf2 ha1 (apply2_mem hg1 hb1 hc1) ha2 (apply2_mem hg2 hb2 hc2),
      th21 hf1 hf2 ha1 hb1 ha2 hb2, th21 hf1 hf2 ha1 hc1 ha2 hc2,
      th21 hg1 hg2 (apply2_mem hf1 ha1 hb1) (apply2_mem hf1 ha1 hc1)
        (apply2_mem hf2 ha2 hb2) (apply2_mem hf2 ha2 hc2),
      hd1 a1 b1 c1 (SUBSET_1.isElement_of ha1) (SUBSET_1.isElement_of hb1) (SUBSET_1.isElement_of hc1),
      hd2 a2 b2 c2 (SUBSET_1.isElement_of ha2) (SUBSET_1.isElement_of hb2) (SUBSET_1.isElement_of hc2)]
  · intro hd
    rcases XBOOLE_0.th7 hD1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 hD2 with ⟨d2, hd2⟩
    constructor
    · intro a1 b1 c1 ha1 hb1 hc1
      have ha1' := mem_of_el hD1 ha1
      have hb1' := mem_of_el hD1 hb1
      have hc1' := mem_of_el hD1 hc1
      have h := hd (TARSKI.pair a1 d2) (TARSKI.pair b1 d2) (TARSKI.pair c1 d2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨ha1', hd2⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hb1', hd2⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hc1', hd2⟩))
      rw [th21 hg1 hg2 hb1' hc1' hd2 hd2,
        th21 hf1 hf2 ha1' (apply2_mem hg1 hb1' hc1') hd2 (apply2_mem hg2 hd2 hd2),
        th21 hf1 hf2 ha1' hb1' hd2 hd2, th21 hf1 hf2 ha1' hc1' hd2 hd2,
        th21 hg1 hg2 (apply2_mem hf1 ha1' hb1') (apply2_mem hf1 ha1' hc1')
          (apply2_mem hf2 hd2 hd2) (apply2_mem hf2 hd2 hd2)] at h
      exact (XTUPLE_0.th1 h).1
    · intro a2 b2 c2 ha2 hb2 hc2
      have ha2' := mem_of_el hD2 ha2
      have hb2' := mem_of_el hD2 hb2
      have hc2' := mem_of_el hD2 hc2
      have h := hd (TARSKI.pair d1 a2) (TARSKI.pair d1 b2) (TARSKI.pair d1 c2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, ha2'⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, hb2'⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, hc2'⟩))
      rw [th21 hg1 hg2 hd1 hd1 hb2' hc2',
        th21 hf1 hf2 hd1 (apply2_mem hg1 hd1 hd1) ha2' (apply2_mem hg2 hb2' hc2'),
        th21 hf1 hf2 hd1 hd1 ha2' hb2', th21 hf1 hf2 hd1 hd1 ha2' hc2',
        th21 hg1 hg2 (apply2_mem hf1 hd1 hd1) (apply2_mem hf1 hd1 hd1)
          (apply2_mem hf2 ha2' hb2') (apply2_mem hf2 ha2' hc2')] at h
      exact (XTUPLE_0.th1 h).2

/-- Mizar `FILTER_1:28`: right distributivity in product operation. -/
theorem th28 {D1 D2 f1 f2 g1 g2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (hg1 : BINOP_1.isBinOp g1 D1) (hg2 : BINOP_1.isBinOp g2 D2) :
    (BINOP_1.is_right_distributive_wrt f1 g1 D1 ∧ BINOP_1.is_right_distributive_wrt f2 g2 D2) ↔
    BINOP_1.is_right_distributive_wrt (FUNCT_4.productPair f1 f2) (FUNCT_4.productPair g1 g2)
      (ZFMISC_1.product D1 D2) := by
  have hPne := prod_nonempty hD1 hD2
  constructor
  · intro ⟨hd1, hd2⟩ x y z hx hy hz
    rcases (ZFMISC_1.def2 D1 D2 x).mp (mem_of_el hPne hx) with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 y).mp (mem_of_el hPne hy) with ⟨b1, b2, hb1, hb2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 z).mp (mem_of_el hPne hz) with ⟨c1, c2, hc1, hc2, rfl⟩
    rw [th21 hg1 hg2 ha1 hb1 ha2 hb2,
      th21 hf1 hf2 (apply2_mem hg1 ha1 hb1) hc1 (apply2_mem hg2 ha2 hb2) hc2,
      th21 hf1 hf2 ha1 hc1 ha2 hc2, th21 hf1 hf2 hb1 hc1 hb2 hc2,
      th21 hg1 hg2 (apply2_mem hf1 ha1 hc1) (apply2_mem hf1 hb1 hc1)
        (apply2_mem hf2 ha2 hc2) (apply2_mem hf2 hb2 hc2),
      hd1 a1 b1 c1 (SUBSET_1.isElement_of ha1) (SUBSET_1.isElement_of hb1) (SUBSET_1.isElement_of hc1),
      hd2 a2 b2 c2 (SUBSET_1.isElement_of ha2) (SUBSET_1.isElement_of hb2) (SUBSET_1.isElement_of hc2)]
  · intro hd
    rcases XBOOLE_0.th7 hD1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 hD2 with ⟨d2, hd2⟩
    constructor
    · intro a1 b1 c1 ha1 hb1 hc1
      have ha1' := mem_of_el hD1 ha1
      have hb1' := mem_of_el hD1 hb1
      have hc1' := mem_of_el hD1 hc1
      have h := hd (TARSKI.pair a1 d2) (TARSKI.pair b1 d2) (TARSKI.pair c1 d2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨ha1', hd2⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hb1', hd2⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hc1', hd2⟩))
      rw [th21 hg1 hg2 ha1' hb1' hd2 hd2,
        th21 hf1 hf2 (apply2_mem hg1 ha1' hb1') hc1' (apply2_mem hg2 hd2 hd2) hd2,
        th21 hf1 hf2 ha1' hc1' hd2 hd2, th21 hf1 hf2 hb1' hc1' hd2 hd2,
        th21 hg1 hg2 (apply2_mem hf1 ha1' hc1') (apply2_mem hf1 hb1' hc1')
          (apply2_mem hf2 hd2 hd2) (apply2_mem hf2 hd2 hd2)] at h
      exact (XTUPLE_0.th1 h).1
    · intro a2 b2 c2 ha2 hb2 hc2
      have ha2' := mem_of_el hD2 ha2
      have hb2' := mem_of_el hD2 hb2
      have hc2' := mem_of_el hD2 hc2
      have h := hd (TARSKI.pair d1 a2) (TARSKI.pair d1 b2) (TARSKI.pair d1 c2)
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, ha2'⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, hb2'⟩))
        (SUBSET_1.isElement_of (ZFMISC_1.th87.mpr ⟨hd1, hc2'⟩))
      rw [th21 hg1 hg2 hd1 hd1 ha2' hb2',
        th21 hf1 hf2 (apply2_mem hg1 hd1 hd1) hd1 (apply2_mem hg2 ha2' hb2') hc2',
        th21 hf1 hf2 hd1 hd1 ha2' hc2', th21 hf1 hf2 hd1 hd1 hb2' hc2',
        th21 hg1 hg2 (apply2_mem hf1 hd1 hd1) (apply2_mem hf1 hd1 hd1)
          (apply2_mem hf2 ha2' hc2') (apply2_mem hf2 hb2' hc2')] at h
      exact (XTUPLE_0.th1 h).2

/-- Mizar `FILTER_1:29`: distributivity in product operation. -/
theorem th29 {D1 D2 f1 f2 g1 g2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (hg1 : BINOP_1.isBinOp g1 D1) (hg2 : BINOP_1.isBinOp g2 D2) :
    (BINOP_1.is_distributive_wrt f1 g1 D1 ∧ BINOP_1.is_distributive_wrt f2 g2 D2) ↔
    BINOP_1.is_distributive_wrt (FUNCT_4.productPair f1 f2) (FUNCT_4.productPair g1 g2)
      (ZFMISC_1.product D1 D2) := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨(th27 hD1 hD2 hf1 hf2 hg1 hg2).mp ⟨h1.1, h2.1⟩,
           (th28 hD1 hD2 hf1 hf2 hg1 hg2).mp ⟨h1.2, h2.2⟩⟩
  · intro h
    have hl := (th27 hD1 hD2 hf1 hf2 hg1 hg2).mpr h.1
    have hr := (th28 hD1 hD2 hf1 hf2 hg1 hg2).mpr h.2
    exact ⟨⟨hl.1, hr.1⟩, ⟨hl.2, hr.2⟩⟩

/-- Mizar `FILTER_1:30`: absorption in product operation. -/
theorem th30 {D1 D2 f1 f2 g1 g2 : TarskiSet.{u}}
    (hD1 : D1 ≠ (∅ : TarskiSet.{u})) (hD2 : D2 ≠ (∅ : TarskiSet.{u}))
    (hf1 : BINOP_1.isBinOp f1 D1) (hf2 : BINOP_1.isBinOp f2 D2)
    (hg1 : BINOP_1.isBinOp g1 D1) (hg2 : BINOP_1.isBinOp g2 D2) :
    (LATTICE2.absorbs f1 g1 D1 ∧ LATTICE2.absorbs f2 g2 D2) ↔
    LATTICE2.absorbs (FUNCT_4.productPair f1 f2) (FUNCT_4.productPair g1 g2)
      (ZFMISC_1.product D1 D2) := by
  constructor
  · intro ⟨h1, h2⟩ x y hx hy
    rcases (ZFMISC_1.def2 D1 D2 x).mp hx with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 D1 D2 y).mp hy with ⟨b1, b2, hb1, hb2, rfl⟩
    rw [th21 hg1 hg2 ha1 hb1 ha2 hb2,
      th21 hf1 hf2 ha1 (apply2_mem hg1 ha1 hb1) ha2 (apply2_mem hg2 ha2 hb2),
      h1 a1 b1 ha1 hb1, h2 a2 b2 ha2 hb2]
  · intro habs
    rcases XBOOLE_0.th7 hD1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 hD2 with ⟨d2, hd2⟩
    constructor
    · intro a1 b1 ha1 hb1
      have h := habs (TARSKI.pair a1 d2) (TARSKI.pair b1 d2)
        (ZFMISC_1.th87.mpr ⟨ha1, hd2⟩) (ZFMISC_1.th87.mpr ⟨hb1, hd2⟩)
      rw [th21 hg1 hg2 ha1 hb1 hd2 hd2,
        th21 hf1 hf2 ha1 (apply2_mem hg1 ha1 hb1) hd2 (apply2_mem hg2 hd2 hd2)] at h
      exact (XTUPLE_0.th1 h).1
    · intro a2 b2 ha2 hb2
      have h := habs (TARSKI.pair d1 a2) (TARSKI.pair d1 b2)
        (ZFMISC_1.th87.mpr ⟨hd1, ha2⟩) (ZFMISC_1.th87.mpr ⟨hd1, hb2⟩)
      rw [th21 hg1 hg2 hd1 hd1 ha2 hb2,
        th21 hf1 hf2 hd1 (apply2_mem hg1 hd1 hd1) ha2 (apply2_mem hg2 ha2 hb2)] at h
      exact (XTUPLE_0.th1 h).2

-- ============================================================================
-- Section 5: Product Lattice & Lattice Isomorphisms (Def9–Def11, Th31–Th49)
-- ============================================================================

/-- Mizar `FILTER_1:def 9`: `[:L1, L2:]`, Cartesian product of two lattice structures. -/
noncomputable def prodLattice (L1 L2 : LattStr.{u}) : LattStr.{u} where
  carrier := ZFMISC_1.product L1.carrier L2.carrier
  L_join := FUNCT_4.productPair L1.L_join L2.L_join
  L_meet := FUNCT_4.productPair L1.L_meet L2.L_meet
  hJoin := productPair_isBinOp L1.hJoin L2.hJoin
  hMeet := productPair_isBinOp L1.hMeet L2.hMeet

/-- Mizar `FILTER_1` registration: `[:L1, L2:]` is non empty when `L1, L2` are non empty. -/
theorem prodLattice_nonempty {L1 L2 : LattStr.{u}}
    (h1 : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2 : ¬ STRUCT_0.isEmpty L2.toOneSorted) :
    ¬ STRUCT_0.isEmpty (prodLattice L1 L2).toOneSorted :=
  prod_nonempty h1 h2

/-- Mizar `FILTER_1:def 10`: `LattRel L = {[p, q] : p [= q}`. -/
noncomputable def LattRel (L : LattStr.{u}) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => LATTICES.le L.toJoinSemiLattStr (XTUPLE_0.fst z) (XTUPLE_0.snd z)))

theorem LattRel_isRelation (L : LattStr.{u}) : RELAT_1.isRelation (LattRel L) := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => LATTICES.le L.toJoinSemiLattStr (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
  intro z hz
  rcases (ZFMISC_1.def2 L.carrier L.carrier z).mp ((hspec z).mp hz).1 with ⟨a, b, _, _, rfl⟩
  exact ⟨a, b, rfl⟩

/-- Mizar `FILTER_1:31`: `[p, q] in LattRel L iff p [= q`. -/
theorem th31 {L : LattStr.{u}} {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    TARSKI.pair p q ∈ LattRel L ↔ LATTICES.le L.toJoinSemiLattStr p q := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => LATTICES.le L.toJoinSemiLattStr (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
  unfold LattRel
  rw [hspec (TARSKI.pair p q), XTUPLE_0.fst_pair, XTUPLE_0.snd_pair]
  exact ⟨And.right, fun h => ⟨ZFMISC_1.th87.mpr ⟨hp, hq⟩, h⟩⟩

/-- Mizar `FILTER_1:32`: `dom (LattRel L) = L.carrier & rng (LattRel L) = L.carrier & field (LattRel L) = L.carrier`. -/
theorem th32 {L : LattStr.{u}} (hL : isLattice L) :
    RELAT_1.dom (LattRel L) = L.carrier ∧
    RELAT_1.rng (LattRel L) = L.carrier ∧
    RELAT_1.field (LattRel L) = L.carrier := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => LATTICES.le L.toJoinSemiLattStr (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
  have hdom : RELAT_1.dom (LattRel L) = L.carrier := by
    apply TARSKI.extensionality
    intro x
    constructor
    · intro hx
      rcases (RELAT_1.dom_iff (LattRel L) x).mp hx with ⟨y, hxy⟩
      exact (ZFMISC_1.th87.mp ((hspec _).mp hxy).1).1
    · intro hx
      exact (RELAT_1.dom_iff (LattRel L) x).mpr ⟨x, (th31 hx hx).mpr (le_refl_l hL hx)⟩
  have hrng : RELAT_1.rng (LattRel L) = L.carrier := by
    apply TARSKI.extensionality
    intro y
    constructor
    · intro hy
      rcases (RELAT_1.rng_iff (LattRel L) y).mp hy with ⟨x, hxy⟩
      exact (ZFMISC_1.th87.mp ((hspec _).mp hxy).1).2
    · intro hy
      exact (RELAT_1.rng_iff (LattRel L) y).mpr ⟨y, (th31 hy hy).mpr (le_refl_l hL hy)⟩
  have hfld : RELAT_1.field (LattRel L) = L.carrier := by
    unfold RELAT_1.field
    rw [hdom, hrng]
    apply TARSKI.extensionality
    intro x
    rw [XBOOLE_0.def3]
    exact ⟨fun h => h.elim id id, Or.inl⟩
  exact ⟨hdom, hrng, hfld⟩

/-- Mizar `FILTER_1:def 11`: `L1, L2 are_isomorphic` iff `LattRel L1, LattRel L2 are_isomorphic`. -/
def areIsomorphic (L1 L2 : LattStr.{u}) : Prop :=
  WELLORD1.areIsomorphic (LattRel L1) (LattRel L2)

theorem areIsomorphic_refl (L : LattStr.{u}) : areIsomorphic L L :=
  WELLORD1.th38 (LattRel L)

theorem areIsomorphic_symm {L1 L2 : LattStr.{u}} (h : areIsomorphic L1 L2) :
    areIsomorphic L2 L1 :=
  WELLORD1.th40 h

/-- Mizar `FILTER_1` registration: `[:L1, L2:]` is a `Lattice`. -/
theorem prodLattice_isLattice {L1 L2 : LattStr.{u}}
    (h1 : isLattice L1) (h2 : isLattice L2) :
    isLattice (prodLattice L1 L2) := by
  have hne := prodLattice_nonempty h1.1 h2.1
  have hLike := LATTICE2.th11 (L := prodLattice L1 L2)
    ((th22 h1.1 h2.1 L1.hJoin L2.hJoin).mp
      ⟨fun a b ha hb => h1.2.1 a b (mem_of_el h1.1 ha) (mem_of_el h1.1 hb),
       fun a b ha hb => h2.2.1 a b (mem_of_el h2.1 ha) (mem_of_el h2.1 hb)⟩)
    ((th23 h1.1 h2.1 L1.hJoin L2.hJoin).mp
      ⟨fun a b c ha hb hc => h1.2.2.1 a b c (mem_of_el h1.1 ha) (mem_of_el h1.1 hb) (mem_of_el h1.1 hc),
       fun a b c ha hb hc => h2.2.2.1 a b c (mem_of_el h2.1 ha) (mem_of_el h2.1 hb) (mem_of_el h2.1 hc)⟩)
    ((th22 h1.1 h2.1 L1.hMeet L2.hMeet).mp
      ⟨fun a b ha hb => h1.2.2.2.2.1 a b (mem_of_el h1.1 ha) (mem_of_el h1.1 hb),
       fun a b ha hb => h2.2.2.2.2.1 a b (mem_of_el h2.1 ha) (mem_of_el h2.1 hb)⟩)
    ((th23 h1.1 h2.1 L1.hMeet L2.hMeet).mp
      ⟨fun a b c ha hb hc => h1.2.2.2.2.2.1 a b c (mem_of_el h1.1 ha) (mem_of_el h1.1 hb) (mem_of_el h1.1 hc),
       fun a b c ha hb hc => h2.2.2.2.2.2.1 a b c (mem_of_el h2.1 ha) (mem_of_el h2.1 hb) (mem_of_el h2.1 hc)⟩)
    ((th30 h1.1 h2.1 L1.hJoin L2.hJoin L1.hMeet L2.hMeet).mp
      ⟨fun a b ha hb => by
        change LATTICES.join L1.toJoinSemiLattStr a (LATTICES.meet L1.toMeetSemiLattStr a b) = a
        rw [h1.2.1 a _ ha (meet_mem_l h1 ha hb), h1.2.2.2.2.1 a b ha hb]
        exact h1.2.2.2.1 b a hb ha,
       fun a b ha hb => by
        change LATTICES.join L2.toJoinSemiLattStr a (LATTICES.meet L2.toMeetSemiLattStr a b) = a
        rw [h2.2.1 a _ ha (meet_mem_l h2 ha hb), h2.2.2.2.2.1 a b ha hb]
        exact h2.2.2.2.1 b a hb ha⟩)
    ((th30 h1.1 h2.1 L1.hMeet L2.hMeet L1.hJoin L2.hJoin).mp
      ⟨fun a b ha hb => h1.2.2.2.2.2.2 a b ha hb,
       fun a b ha hb => h2.2.2.2.2.2.2 a b ha hb⟩)
  exact ⟨hne, hLike⟩

/-- Mizar `FILTER_1:33`: transitivity of `are_isomorphic`. -/
theorem th33 {L1 L2 L3 : LattStr.{u}}
    (h12 : areIsomorphic L1 L2) (h23 : areIsomorphic L2 L3) :
    areIsomorphic L1 L3 :=
  WELLORD1.th42 h12 h23

/-- Mizar `FILTER_1:34`: if `[:L1, L2:]` is a lattice, then `L1` and `L2` are lattices. -/
theorem th34 {L1 L2 : LattStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP : isLattice (prodLattice L1 L2)) :
    isLattice L1 ∧ isLattice L2 := by
  have hPne := hP.1
  have hjc := (th22 h1ne h2ne L1.hJoin L2.hJoin).mpr
    (fun a b ha hb => hP.2.1 a b (mem_of_el hPne ha) (mem_of_el hPne hb))
  have hja := (th23 h1ne h2ne L1.hJoin L2.hJoin).mpr
    (fun a b c ha hb hc => hP.2.2.1 a b c (mem_of_el hPne ha) (mem_of_el hPne hb) (mem_of_el hPne hc))
  have hmc := (th22 h1ne h2ne L1.hMeet L2.hMeet).mpr
    (fun a b ha hb => hP.2.2.2.2.1 a b (mem_of_el hPne ha) (mem_of_el hPne hb))
  have hma := (th23 h1ne h2ne L1.hMeet L2.hMeet).mpr
    (fun a b c ha hb hc => hP.2.2.2.2.2.1 a b c (mem_of_el hPne ha) (mem_of_el hPne hb) (mem_of_el hPne hc))
  have habs1 := (th30 h1ne h2ne L1.hJoin L2.hJoin L1.hMeet L2.hMeet).mpr
    (fun a b ha hb => by
      change LATTICES.join (prodLattice L1 L2).toJoinSemiLattStr a
        (LATTICES.meet (prodLattice L1 L2).toMeetSemiLattStr a b) = a
      rw [hP.2.1 a _ ha (meet_mem_l hP ha hb), hP.2.2.2.2.1 a b ha hb]
      exact hP.2.2.2.1 b a hb ha)
  have habs2 := (th30 h1ne h2ne L1.hMeet L2.hMeet L1.hJoin L2.hJoin).mpr
    (fun a b ha hb => hP.2.2.2.2.2.2 a b ha hb)
  exact ⟨⟨h1ne, LATTICE2.th11 hjc.1 hja.1 hmc.1 hma.1 habs1.1 habs2.1⟩,
         ⟨h2ne, LATTICE2.th11 hjc.2 hja.2 hmc.2 hma.2 habs1.2 habs2.2⟩⟩

/-- Mizar `FILTER_1:35`: join and meet in `[:L1, L2:]`. -/
theorem th35 {L1 L2 : LattStr.{u}} {p1 q1 p2 q2 : TarskiSet.{u}}
    (hp1 : p1 ∈ L1.carrier) (hq1 : q1 ∈ L1.carrier)
    (hp2 : p2 ∈ L2.carrier) (hq2 : q2 ∈ L2.carrier) :
    LATTICES.join (prodLattice L1 L2).toJoinSemiLattStr (TARSKI.pair p1 p2) (TARSKI.pair q1 q2) =
      TARSKI.pair (LATTICES.join L1.toJoinSemiLattStr p1 q1) (LATTICES.join L2.toJoinSemiLattStr p2 q2) ∧
    LATTICES.meet (prodLattice L1 L2).toMeetSemiLattStr (TARSKI.pair p1 p2) (TARSKI.pair q1 q2) =
      TARSKI.pair (LATTICES.meet L1.toMeetSemiLattStr p1 q1) (LATTICES.meet L2.toMeetSemiLattStr p2 q2) :=
  ⟨th21 L1.hJoin L2.hJoin hp1 hq1 hp2 hq2, th21 L1.hMeet L2.hMeet hp1 hq1 hp2 hq2⟩

/-- Mizar `FILTER_1:36`: `[p1, p2] [= [q1, q2] iff p1 [= q1 & p2 [= q2`. -/
theorem th36 {L1 L2 : LattStr.{u}} {p1 q1 p2 q2 : TarskiSet.{u}}
    (hp1 : p1 ∈ L1.carrier) (hq1 : q1 ∈ L1.carrier)
    (hp2 : p2 ∈ L2.carrier) (hq2 : q2 ∈ L2.carrier) :
    LATTICES.le (prodLattice L1 L2).toJoinSemiLattStr (TARSKI.pair p1 p2) (TARSKI.pair q1 q2) ↔
    LATTICES.le L1.toJoinSemiLattStr p1 q1 ∧ LATTICES.le L2.toJoinSemiLattStr p2 q2 := by
  change LATTICES.join (prodLattice L1 L2).toJoinSemiLattStr (TARSKI.pair p1 p2) (TARSKI.pair q1 q2) =
    TARSKI.pair q1 q2 ↔ _
  rw [(th35 hp1 hq1 hp2 hq2).1]
  constructor
  · intro h
    exact XTUPLE_0.th1 h
  · intro ⟨h1, h2⟩
    rw [h1, h2]

/-- Mizar `FILTER_1:37`: `L1, L2 modular iff [:L1, L2:] modular`. -/
theorem th37 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2) :
    (isModular L1 ∧ isModular L2) ↔ isModular (prodLattice L1 L2) := by
  constructor
  · intro ⟨hm1, hm2⟩ a b c ha hb hc hle
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier a).mp ha with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier b).mp hb with ⟨b1, b2, hb1, hb2, rfl⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier c).mp hc with ⟨c1, c2, hc1, hc2, rfl⟩
    have ⟨hle1, hle2⟩ := (th36 ha1 hc1 ha2 hc2).mp hle
    rw [(th35 hb1 hc1 hb2 hc2).2,
      (th35 ha1 (meet_mem_l h1 hb1 hc1) ha2 (meet_mem_l h2 hb2 hc2)).1,
      (th35 ha1 hb1 ha2 hb2).1,
      (th35 (join_mem_l h1 ha1 hb1) hc1 (join_mem_l h2 ha2 hb2) hc2).2,
      hm1 a1 b1 c1 ha1 hb1 hc1 hle1, hm2 a2 b2 c2 ha2 hb2 hc2 hle2]
  · intro hm
    rcases XBOOLE_0.th7 h1.1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 h2.1 with ⟨d2, hd2⟩
    constructor
    · intro a1 b1 c1 ha1 hb1 hc1 hle1
      have h := hm (TARSKI.pair a1 d2) (TARSKI.pair b1 d2) (TARSKI.pair c1 d2)
        (ZFMISC_1.th87.mpr ⟨ha1, hd2⟩) (ZFMISC_1.th87.mpr ⟨hb1, hd2⟩)
        (ZFMISC_1.th87.mpr ⟨hc1, hd2⟩)
        ((th36 ha1 hc1 hd2 hd2).mpr ⟨hle1, le_refl_l h2 hd2⟩)
      rw [(th35 hb1 hc1 hd2 hd2).2,
        (th35 ha1 (meet_mem_l h1 hb1 hc1) hd2 (meet_mem_l h2 hd2 hd2)).1,
        (th35 ha1 hb1 hd2 hd2).1,
        (th35 (join_mem_l h1 ha1 hb1) hc1 (join_mem_l h2 hd2 hd2) hd2).2] at h
      exact (XTUPLE_0.th1 h).1
    · intro a2 b2 c2 ha2 hb2 hc2 hle2
      have h := hm (TARSKI.pair d1 a2) (TARSKI.pair d1 b2) (TARSKI.pair d1 c2)
        (ZFMISC_1.th87.mpr ⟨hd1, ha2⟩) (ZFMISC_1.th87.mpr ⟨hd1, hb2⟩)
        (ZFMISC_1.th87.mpr ⟨hd1, hc2⟩)
        ((th36 hd1 hd1 ha2 hc2).mpr ⟨le_refl_l h1 hd1, hle2⟩)
      rw [(th35 hd1 hd1 hb2 hc2).2,
        (th35 hd1 (meet_mem_l h1 hd1 hd1) ha2 (meet_mem_l h2 hb2 hc2)).1,
        (th35 hd1 hd1 ha2 hb2).1,
        (th35 (join_mem_l h1 hd1 hd1) hd1 (join_mem_l h2 ha2 hb2) hc2).2] at h
      exact (XTUPLE_0.th1 h).2

/-- Mizar `FILTER_1:38`: `L1, L2 distributive (D_Lattice) iff [:L1, L2:] distributive`. -/
theorem th38 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2) :
    (isDistributive L1 ∧ isDistributive L2) ↔ isDistributive (prodLattice L1 L2) := by
  have hPne := prod_nonempty h1.1 h2.1
  have hiff := th27 h1.1 h2.1 L1.hMeet L2.hMeet L1.hJoin L2.hJoin
  constructor
  · intro ⟨hd1, hd2⟩ a b c ha hb hc
    exact hiff.mp
      ⟨fun x y z hx hy hz => hd1 x y z (mem_of_el h1.1 hx) (mem_of_el h1.1 hy) (mem_of_el h1.1 hz),
       fun x y z hx hy hz => hd2 x y z (mem_of_el h2.1 hx) (mem_of_el h2.1 hy) (mem_of_el h2.1 hz)⟩
      a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)
  · intro hd
    have h := hiff.mpr (fun x y z hx hy hz =>
      hd x y z (mem_of_el hPne hx) (mem_of_el hPne hy) (mem_of_el hPne hz))
    exact ⟨fun a b c ha hb hc => h.1 a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc),
           fun a b c ha hb hc => h.2 a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)⟩

/-- Mizar `FILTER_1:39`: `L1, L2 lower-bounded iff [:L1, L2:] lower-bounded`. -/
theorem th39 {L1 L2 : LattStr.{u}} (_h1 : isLattice L1) (_h2 : isLattice L2) :
    (isLowerBounded L1.toMeetSemiLattStr ∧ isLowerBounded L2.toMeetSemiLattStr) ↔
    isLowerBounded (prodLattice L1 L2).toMeetSemiLattStr := by
  constructor
  · intro ⟨⟨b1, hb1, hb1s⟩, ⟨b2, hb2, hb2s⟩⟩
    refine ⟨TARSKI.pair b1 b2, ZFMISC_1.th87.mpr ⟨hb1, hb2⟩, fun a ha => ?_⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier a).mp ha with ⟨a1, a2, ha1, ha2, rfl⟩
    rw [(th35 hb1 ha1 hb2 ha2).2, (th35 ha1 hb1 ha2 hb2).2,
      (hb1s a1 ha1).1, (hb2s a2 ha2).1, (hb1s a1 ha1).2, (hb2s a2 ha2).2]
    exact ⟨rfl, rfl⟩
  · intro ⟨b, hb, hbs⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier b).mp hb with ⟨b1, b2, hb1, hb2, rfl⟩
    refine ⟨⟨b1, hb1, fun a1 ha1 => ?_⟩, ⟨b2, hb2, fun a2 ha2 => ?_⟩⟩
    · have h := hbs (TARSKI.pair a1 b2) (ZFMISC_1.th87.mpr ⟨ha1, hb2⟩)
      rw [(th35 hb1 ha1 hb2 hb2).2, (th35 ha1 hb1 hb2 hb2).2] at h
      exact ⟨(XTUPLE_0.th1 h.1).1, (XTUPLE_0.th1 h.2).1⟩
    · have h := hbs (TARSKI.pair b1 a2) (ZFMISC_1.th87.mpr ⟨hb1, ha2⟩)
      rw [(th35 hb1 hb1 hb2 ha2).2, (th35 hb1 hb1 ha2 hb2).2] at h
      exact ⟨(XTUPLE_0.th1 h.1).2, (XTUPLE_0.th1 h.2).2⟩

/-- Mizar `FILTER_1:40`: `L1, L2 upper-bounded iff [:L1, L2:] upper-bounded`. -/
theorem th40 {L1 L2 : LattStr.{u}} (_h1 : isLattice L1) (_h2 : isLattice L2) :
    (isUpperBounded L1.toJoinSemiLattStr ∧ isUpperBounded L2.toJoinSemiLattStr) ↔
    isUpperBounded (prodLattice L1 L2).toJoinSemiLattStr := by
  constructor
  · intro ⟨⟨t1, ht1, ht1s⟩, ⟨t2, ht2, ht2s⟩⟩
    refine ⟨TARSKI.pair t1 t2, ZFMISC_1.th87.mpr ⟨ht1, ht2⟩, fun a ha => ?_⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier a).mp ha with ⟨a1, a2, ha1, ha2, rfl⟩
    rw [(th35 ht1 ha1 ht2 ha2).1, (th35 ha1 ht1 ha2 ht2).1,
      (ht1s a1 ha1).1, (ht2s a2 ha2).1, (ht1s a1 ha1).2, (ht2s a2 ha2).2]
    exact ⟨rfl, rfl⟩
  · intro ⟨t, ht, hts⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier t).mp ht with ⟨t1, t2, ht1, ht2, rfl⟩
    refine ⟨⟨t1, ht1, fun a1 ha1 => ?_⟩, ⟨t2, ht2, fun a2 ha2 => ?_⟩⟩
    · have h := hts (TARSKI.pair a1 t2) (ZFMISC_1.th87.mpr ⟨ha1, ht2⟩)
      rw [(th35 ht1 ha1 ht2 ht2).1, (th35 ha1 ht1 ht2 ht2).1] at h
      exact ⟨(XTUPLE_0.th1 h.1).1, (XTUPLE_0.th1 h.2).1⟩
    · have h := hts (TARSKI.pair t1 a2) (ZFMISC_1.th87.mpr ⟨ht1, ha2⟩)
      rw [(th35 ht1 ht1 ht2 ha2).1, (th35 ht1 ht1 ha2 ht2).1] at h
      exact ⟨(XTUPLE_0.th1 h.1).2, (XTUPLE_0.th1 h.2).2⟩

/-- Mizar `FILTER_1:41`: `L1, L2 bounded iff [:L1, L2:] bounded`. -/
theorem th41 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2) :
    (isBounded L1 ∧ isBounded L2) ↔ isBounded (prodLattice L1 L2) := by
  constructor
  · intro ⟨hb1, hb2⟩
    exact ⟨(th39 h1 h2).mp ⟨hb1.1, hb2.1⟩, (th40 h1 h2).mp ⟨hb1.2, hb2.2⟩⟩
  · intro hb
    have h0 := (th39 h1 h2).mpr hb.1
    have h1' := (th40 h1 h2).mpr hb.2
    exact ⟨⟨h0.1, h1'.1⟩, ⟨h0.2, h1'.2⟩⟩

/-- Mizar `FILTER_1:42`: `Bottom [:L1, L2:] = [Bottom L1, Bottom L2]`. -/
theorem th42 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2)
    (hb1 : isLowerBounded L1.toMeetSemiLattStr) (hb2 : isLowerBounded L2.toMeetSemiLattStr) :
    LATTICES.Bottom (prodLattice L1 L2).toMeetSemiLattStr =
      TARSKI.pair (LATTICES.Bottom L1.toMeetSemiLattStr) (LATTICES.Bottom L2.toMeetSemiLattStr) := by
  have hbP := (th39 h1 h2).mp ⟨hb1, hb2⟩
  have hB1 := LATTICES.Bottom_spec hb1
  have hB2 := LATTICES.Bottom_spec hb2
  have hBP := LATTICES.Bottom_spec hbP
  have hpair_mem : TARSKI.pair (LATTICES.Bottom L1.toMeetSemiLattStr)
      (LATTICES.Bottom L2.toMeetSemiLattStr) ∈ (prodLattice L1 L2).carrier :=
    ZFMISC_1.th87.mpr ⟨hB1.1, hB2.1⟩
  rcases (ZFMISC_1.def2 L1.carrier L2.carrier _).mp hBP.1 with ⟨x1, x2, hx1, hx2, hxeq⟩
  have h_1 : LATTICES.meet (prodLattice L1 L2).toMeetSemiLattStr
      (LATTICES.Bottom (prodLattice L1 L2).toMeetSemiLattStr)
      (TARSKI.pair (LATTICES.Bottom L1.toMeetSemiLattStr) (LATTICES.Bottom L2.toMeetSemiLattStr)) =
      LATTICES.Bottom (prodLattice L1 L2).toMeetSemiLattStr :=
    (hBP.2 _ hpair_mem).1
  have h_2 : LATTICES.meet (prodLattice L1 L2).toMeetSemiLattStr
      (LATTICES.Bottom (prodLattice L1 L2).toMeetSemiLattStr)
      (TARSKI.pair (LATTICES.Bottom L1.toMeetSemiLattStr) (LATTICES.Bottom L2.toMeetSemiLattStr)) =
      TARSKI.pair (LATTICES.Bottom L1.toMeetSemiLattStr) (LATTICES.Bottom L2.toMeetSemiLattStr) := by
    rw [hxeq, (th35 hx1 hB1.1 hx2 hB2.1).2, (hB1.2 x1 hx1).2, (hB2.2 x2 hx2).2]
  exact h_1.symm.trans h_2

/-- Mizar `FILTER_1:43`: `Top [:L1, L2:] = [Top L1, Top L2]`. -/
theorem th43 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2)
    (ht1 : isUpperBounded L1.toJoinSemiLattStr) (ht2 : isUpperBounded L2.toJoinSemiLattStr) :
    LATTICES.Top (prodLattice L1 L2).toJoinSemiLattStr =
      TARSKI.pair (LATTICES.Top L1.toJoinSemiLattStr) (LATTICES.Top L2.toJoinSemiLattStr) := by
  have htP := (th40 h1 h2).mp ⟨ht1, ht2⟩
  have hT1 := LATTICES.Top_spec ht1
  have hT2 := LATTICES.Top_spec ht2
  have hTP := LATTICES.Top_spec htP
  have hpair_mem : TARSKI.pair (LATTICES.Top L1.toJoinSemiLattStr)
      (LATTICES.Top L2.toJoinSemiLattStr) ∈ (prodLattice L1 L2).carrier :=
    ZFMISC_1.th87.mpr ⟨hT1.1, hT2.1⟩
  rcases (ZFMISC_1.def2 L1.carrier L2.carrier _).mp hTP.1 with ⟨x1, x2, hx1, hx2, hxeq⟩
  have h_1 : LATTICES.join (prodLattice L1 L2).toJoinSemiLattStr
      (LATTICES.Top (prodLattice L1 L2).toJoinSemiLattStr)
      (TARSKI.pair (LATTICES.Top L1.toJoinSemiLattStr) (LATTICES.Top L2.toJoinSemiLattStr)) =
      LATTICES.Top (prodLattice L1 L2).toJoinSemiLattStr :=
    (hTP.2 _ hpair_mem).1
  have h_2 : LATTICES.join (prodLattice L1 L2).toJoinSemiLattStr
      (LATTICES.Top (prodLattice L1 L2).toJoinSemiLattStr)
      (TARSKI.pair (LATTICES.Top L1.toJoinSemiLattStr) (LATTICES.Top L2.toJoinSemiLattStr)) =
      TARSKI.pair (LATTICES.Top L1.toJoinSemiLattStr) (LATTICES.Top L2.toJoinSemiLattStr) := by
    rw [hxeq, (th35 hx1 hT1.1 hx2 hT2.1).1, (hT1.2 x1 hx1).2, (hT2.2 x2 hx2).2]
  exact h_1.symm.trans h_2

/-- Mizar `FILTER_1:44`: complements in `[:L1, L2:]`. -/
theorem th44 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2)
    (hb1 : isBounded L1) (hb2 : isBounded L2) {p1 q1 p2 q2 : TarskiSet.{u}}
    (hp1 : p1 ∈ L1.carrier) (hq1 : q1 ∈ L1.carrier)
    (hp2 : p2 ∈ L2.carrier) (hq2 : q2 ∈ L2.carrier) :
    (isComplementOf L1 p1 q1 ∧ isComplementOf L2 p2 q2) ↔
    isComplementOf (prodLattice L1 L2) (TARSKI.pair p1 p2) (TARSKI.pair q1 q2) := by
  unfold isComplementOf
  rw [(th35 hp1 hq1 hp2 hq2).1, (th35 hq1 hp1 hq2 hp2).1,
    (th35 hp1 hq1 hp2 hq2).2, (th35 hq1 hp1 hq2 hp2).2,
    th42 h1 h2 hb1.1 hb2.1, th43 h1 h2 hb1.2 hb2.2]
  constructor
  · intro ⟨h1c, h2c⟩
    rw [h1c.1, h2c.1, h1c.2.1, h2c.2.1, h1c.2.2.1, h2c.2.2.1, h1c.2.2.2, h2c.2.2.2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro ⟨ha, hb, hc, hd⟩
    exact ⟨⟨(XTUPLE_0.th1 ha).1, (XTUPLE_0.th1 hb).1, (XTUPLE_0.th1 hc).1, (XTUPLE_0.th1 hd).1⟩,
           ⟨(XTUPLE_0.th1 ha).2, (XTUPLE_0.th1 hb).2, (XTUPLE_0.th1 hc).2, (XTUPLE_0.th1 hd).2⟩⟩

/-- Mizar `FILTER_1:45`: `L1, L2 complemented (C_Lattice) iff [:L1, L2:] complemented`. -/
theorem th45 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2) :
    ((isBounded L1 ∧ isComplemented L1) ∧ (isBounded L2 ∧ isComplemented L2)) ↔
    (isBounded (prodLattice L1 L2) ∧ isComplemented (prodLattice L1 L2)) := by
  constructor
  · intro ⟨⟨hb1, hc1⟩, ⟨hb2, hc2⟩⟩
    refine ⟨(th41 h1 h2).mp ⟨hb1, hb2⟩, fun x hx => ?_⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier x).mp hx with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases hc1 a1 ha1 with ⟨c1, hc1m, hc1p⟩
    rcases hc2 a2 ha2 with ⟨c2, hc2m, hc2p⟩
    exact ⟨TARSKI.pair c1 c2, ZFMISC_1.th87.mpr ⟨hc1m, hc2m⟩,
      (th44 h1 h2 hb1 hb2 hc1m ha1 hc2m ha2).mp ⟨hc1p, hc2p⟩⟩
  · intro ⟨hbP, hcP⟩
    have ⟨hb1, hb2⟩ := (th41 h1 h2).mpr hbP
    rcases XBOOLE_0.th7 h1.1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 h2.1 with ⟨d2, hd2⟩
    refine ⟨⟨hb1, fun a1 ha1 => ?_⟩, ⟨hb2, fun a2 ha2 => ?_⟩⟩
    · rcases hcP (TARSKI.pair a1 d2) (ZFMISC_1.th87.mpr ⟨ha1, hd2⟩) with ⟨c, hcm, hcp⟩
      rcases (ZFMISC_1.def2 L1.carrier L2.carrier c).mp hcm with ⟨c1, c2, hc1, hc2, rfl⟩
      exact ⟨c1, hc1, ((th44 h1 h2 hb1 hb2 hc1 ha1 hc2 hd2).mpr hcp).1⟩
    · rcases hcP (TARSKI.pair d1 a2) (ZFMISC_1.th87.mpr ⟨hd1, ha2⟩) with ⟨c, hcm, hcp⟩
      rcases (ZFMISC_1.def2 L1.carrier L2.carrier c).mp hcm with ⟨c1, c2, hc1, hc2, rfl⟩
      exact ⟨c2, hc2, ((th44 h1 h2 hb1 hb2 hc1 hd1 hc2 ha2).mpr hcp).2⟩

/-- Mizar `FILTER_1:46`: `L1, L2 Boolean (B_Lattice) iff [:L1, L2:] Boolean`. -/
theorem th46 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2) :
    (isBoolean L1 ∧ isBoolean L2) ↔ isBoolean (prodLattice L1 L2) := by
  constructor
  · intro ⟨hb1, hb2⟩
    have ⟨hbd, hcm⟩ := (th45 h1 h2).mp ⟨⟨hb1.1, hb1.2.1⟩, ⟨hb2.1, hb2.2.1⟩⟩
    exact ⟨hbd, hcm, (th38 h1 h2).mp ⟨hb1.2.2, hb2.2.2⟩⟩
  · intro hbP
    have ⟨⟨hbd1, hcm1⟩, ⟨hbd2, hcm2⟩⟩ := (th45 h1 h2).mpr ⟨hbP.1, hbP.2.1⟩
    have ⟨hd1, hd2⟩ := (th38 h1 h2).mpr hbP.2.2
    exact ⟨⟨hbd1, hcm1, hd1⟩, ⟨hbd2, hcm2, hd2⟩⟩

/-- Mizar `FILTER_1:47`: `L1, L2 implicative iff [:L1, L2:] implicative`. -/
theorem th47 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2) :
    (isImplicative L1 ∧ isImplicative L2) ↔ isImplicative (prodLattice L1 L2) := by
  constructor
  · intro ⟨hi1, hi2⟩ p q hp hq
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier p).mp hp with ⟨p1, p2, hp1, hp2, rfl⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier q).mp hq with ⟨q1, q2, hq1, hq2, rfl⟩
    rcases hi1 p1 q1 hp1 hq1 with ⟨r1, hr1, hr1le, hr1max⟩
    rcases hi2 p2 q2 hp2 hq2 with ⟨r2, hr2, hr2le, hr2max⟩
    refine ⟨TARSKI.pair r1 r2, ZFMISC_1.th87.mpr ⟨hr1, hr2⟩, ?_, ?_⟩
    · rw [(th35 hp1 hr1 hp2 hr2).2]
      exact (th36 (meet_mem_l h1 hp1 hr1) hq1 (meet_mem_l h2 hp2 hr2) hq2).mpr ⟨hr1le, hr2le⟩
    · intro s hs hle
      rcases (ZFMISC_1.def2 L1.carrier L2.carrier s).mp hs with ⟨s1, s2, hs1, hs2, rfl⟩
      rw [(th35 hp1 hs1 hp2 hs2).2] at hle
      have ⟨hs1le, hs2le⟩ := (th36 (meet_mem_l h1 hp1 hs1) hq1 (meet_mem_l h2 hp2 hs2) hq2).mp hle
      exact (th36 hs1 hr1 hs2 hr2).mpr ⟨hr1max s1 hs1 hs1le, hr2max s2 hs2 hs2le⟩
  · intro hiP
    rcases XBOOLE_0.th7 h1.1 with ⟨d1, hd1⟩
    rcases XBOOLE_0.th7 h2.1 with ⟨d2, hd2⟩
    constructor
    · intro p1 q1 hp1 hq1
      rcases hiP (TARSKI.pair p1 d2) (TARSKI.pair q1 d2)
        (ZFMISC_1.th87.mpr ⟨hp1, hd2⟩) (ZFMISC_1.th87.mpr ⟨hq1, hd2⟩) with ⟨r, hr, hrle, hrmax⟩
      rcases (ZFMISC_1.def2 L1.carrier L2.carrier r).mp hr with ⟨r1, r2, hr1, hr2, rfl⟩
      rw [(th35 hp1 hr1 hd2 hr2).2] at hrle
      have ⟨hr1le, _⟩ := (th36 (meet_mem_l h1 hp1 hr1) hq1 (meet_mem_l h2 hd2 hr2) hd2).mp hrle
      refine ⟨r1, hr1, hr1le, fun s1 hs1 hs1le => ?_⟩
      have h := hrmax (TARSKI.pair s1 d2) (ZFMISC_1.th87.mpr ⟨hs1, hd2⟩) (by
        rw [(th35 hp1 hs1 hd2 hd2).2]
        exact (th36 (meet_mem_l h1 hp1 hs1) hq1 (meet_mem_l h2 hd2 hd2) hd2).mpr
          ⟨hs1le, meet_le_left_l h2 hd2 hd2⟩)
      exact ((th36 hs1 hr1 hd2 hr2).mp h).1
    · intro p2 q2 hp2 hq2
      rcases hiP (TARSKI.pair d1 p2) (TARSKI.pair d1 q2)
        (ZFMISC_1.th87.mpr ⟨hd1, hp2⟩) (ZFMISC_1.th87.mpr ⟨hd1, hq2⟩) with ⟨r, hr, hrle, hrmax⟩
      rcases (ZFMISC_1.def2 L1.carrier L2.carrier r).mp hr with ⟨r1, r2, hr1, hr2, rfl⟩
      rw [(th35 hd1 hr1 hp2 hr2).2] at hrle
      have ⟨_, hr2le⟩ := (th36 (meet_mem_l h1 hd1 hr1) hd1 (meet_mem_l h2 hp2 hr2) hq2).mp hrle
      refine ⟨r2, hr2, hr2le, fun s2 hs2 hs2le => ?_⟩
      have h := hrmax (TARSKI.pair d1 s2) (ZFMISC_1.th87.mpr ⟨hd1, hs2⟩) (by
        rw [(th35 hd1 hd1 hp2 hs2).2]
        exact (th36 (meet_mem_l h1 hd1 hd1) hd1 (meet_mem_l h2 hp2 hs2) hq2).mpr
          ⟨meet_le_left_l h1 hd1 hd1, hs2le⟩)
      exact ((th36 hd1 hr1 hs2 hr2).mp h).2

/-- Mizar `FILTER_1:48`: `[:L1, L2:].: = [:L1.:, L2.: :]`. -/
theorem th48 (L1 L2 : LattStr.{u}) :
    LATTICE2.dual (prodLattice L1 L2) = prodLattice (LATTICE2.dual L1) (LATTICE2.dual L2) :=
  rfl

/-- Mizar `FILTER_1:49`: `[:L1, L2:]` and `[:L2, L1:]` are isomorphic. -/
theorem th49 {L1 L2 : LattStr.{u}} (h1 : isLattice L1) (h2 : isLattice L2) :
    areIsomorphic (prodLattice L1 L2) (prodLattice L2 L1) := by
  have hP12 := prodLattice_isLattice h1 h2
  have hP21 := prodLattice_isLattice h2 h1
  have hF12 := (th32 hP12).2.2
  have hF21 := (th32 hP21).2.2
  have hEx := FUNCT_2.sch_FuncEx1 (prodLattice L1 L2).carrier (prodLattice L2 L1).carrier
    (fun z w => ∃ a b, z = TARSKI.pair a b ∧ w = TARSKI.pair b a)
    (fun z hz => by
      rcases (ZFMISC_1.def2 L1.carrier L2.carrier z).mp hz with ⟨a, b, ha, hb, rfl⟩
      exact ⟨TARSKI.pair b a, ZFMISC_1.th87.mpr ⟨hb, ha⟩, a, b, rfl, rfl⟩)
  rcases hEx with ⟨F, hF, hFspec⟩
  have hFfun : FUNCT_1.isFunction F := hF.1.1
  have hFdom : RELAT_1.dom F = RELAT_1.field (LattRel (prodLattice L1 L2)) := by
    rw [hF12]
    exact hF.2.1 hP21.1
  have hFapp : ∀ a b, a ∈ L1.carrier → b ∈ L2.carrier →
      FUNCT_1.apply F (TARSKI.pair a b) = TARSKI.pair b a := by
    intro a b ha hb
    rcases hFspec (TARSKI.pair a b) (ZFMISC_1.th87.mpr ⟨ha, hb⟩) with ⟨a', b', heq, hw⟩
    have ⟨haa, hbb⟩ := XTUPLE_0.th1 heq
    rw [hw, ← haa, ← hbb]
  have hFrng : RELAT_1.rng F = RELAT_1.field (LattRel (prodLattice L2 L1)) := by
    rw [hF21]
    apply TARSKI.extensionality
    intro y
    constructor
    · intro hy
      exact RELSET_1.relationOf_valued hF.1.2 y hy
    · intro hy
      rcases (ZFMISC_1.def2 L2.carrier L1.carrier y).mp hy with ⟨b, a, hb, ha, rfl⟩
      have hmem : TARSKI.pair a b ∈ RELAT_1.dom F := by
        rw [hFdom, hF12]
        exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
      exact (FUNCT_1.def3 hFfun.2).mpr ⟨TARSKI.pair a b, hmem, (hFapp a b ha hb).symm⟩
  have hFinj : FUNCT_1.isOneToOne F := by
    refine (FUNCT_1.def4 F).mpr fun x1 x2 hx1 hx2 heq => ?_
    rw [hFdom, hF12] at hx1 hx2
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier x1).mp hx1 with ⟨a1, b1, ha1, hb1, rfl⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier x2).mp hx2 with ⟨a2, b2, ha2, hb2, rfl⟩
    rw [hFapp a1 b1 ha1 hb1, hFapp a2 b2 ha2 hb2] at heq
    have ⟨hb, ha⟩ := XTUPLE_0.th1 heq
    rw [ha, hb]
  refine ⟨F, hFfun, hFdom, hFrng, hFinj, fun a b => ?_⟩
  constructor
  · intro hab
    have hmem := (Classical.choose_spec (XBOOLE_0.sch_separation
      (ZFMISC_1.product (prodLattice L1 L2).carrier (prodLattice L1 L2).carrier)
      (fun z => LATTICES.le (prodLattice L1 L2).toJoinSemiLattStr (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
      (TARSKI.pair a b)).mp hab
    have ⟨ha, hb⟩ := ZFMISC_1.th87.mp hmem.1
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier a).mp ha with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier b).mp hb with ⟨b1, b2, hb1, hb2, rfl⟩
    have ⟨hle1, hle2⟩ := (th36 ha1 hb1 ha2 hb2).mp ((th31 ha hb).mp hab)
    rw [hFapp a1 a2 ha1 ha2, hFapp b1 b2 hb1 hb2]
    exact ⟨hF12.symm ▸ ha, hF12.symm ▸ hb,
      (th31 (ZFMISC_1.th87.mpr ⟨ha2, ha1⟩) (ZFMISC_1.th87.mpr ⟨hb2, hb1⟩)).mpr
        ((th36 ha2 hb2 ha1 hb1).mpr ⟨hle2, hle1⟩)⟩
  · intro ⟨ha, hb, hFab⟩
    rw [hF12] at ha hb
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier a).mp ha with ⟨a1, a2, ha1, ha2, rfl⟩
    rcases (ZFMISC_1.def2 L1.carrier L2.carrier b).mp hb with ⟨b1, b2, hb1, hb2, rfl⟩
    rw [hFapp a1 a2 ha1 ha2, hFapp b1 b2 hb1 hb2] at hFab
    have ⟨hle2, hle1⟩ := (th36 ha2 hb2 ha1 hb1).mp
      ((th31 (ZFMISC_1.th87.mpr ⟨ha2, ha1⟩) (ZFMISC_1.th87.mpr ⟨hb2, hb1⟩)).mp hFab)
    exact (th31 (ZFMISC_1.th87.mpr ⟨ha1, ha2⟩) (ZFMISC_1.th87.mpr ⟨hb1, hb2⟩)).mpr
      ((th36 ha1 hb1 ha2 hb2).mpr ⟨hle1, hle2⟩)

-- ============================================================================
-- Section 6: Boolean & Implicative Equivalence Laws & Decomposition (Th50–Th61)
-- ============================================================================

private theorem compl_mem_b {B : LattStr.{u}} (_hL : isLattice B) (hB : isBoolean B)
    {a : TarskiSet.{u}} (ha : a ∈ B.carrier) : LATTICES.compl B a ∈ B.carrier :=
  (LATTICES.compl_spec hB.2.1 ha).1

private theorem compl_isComp_b {B : LattStr.{u}} (_hL : isLattice B) (hB : isBoolean B)
    {a : TarskiSet.{u}} (ha : a ∈ B.carrier) : isComplementOf B (LATTICES.compl B a) a :=
  (LATTICES.compl_spec hB.2.1 ha).2

private theorem join_bot_b {B : LattStr.{u}} (hL : isLattice B) (h0 : isLowerBounded B.toMeetSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ B.carrier) :
    LATTICES.join B.toJoinSemiLattStr a (LATTICES.Bottom B.toMeetSemiLattStr) = a ∧
    LATTICES.join B.toJoinSemiLattStr (LATTICES.Bottom B.toMeetSemiLattStr) a = a := by
  have hB0 := LATTICES.Bottom_spec h0
  have h2 : LATTICES.join B.toJoinSemiLattStr (LATTICES.Bottom B.toMeetSemiLattStr) a = a :=
    (le_iff_meet_l hL hB0.1 ha).mpr (hB0.2 a ha).1
  exact ⟨(hL.2.1 a _ ha hB0.1).trans h2, h2⟩

private theorem meet_top_b {B : LattStr.{u}} (hL : isLattice B) (h1 : isUpperBounded B.toJoinSemiLattStr)
    {a : TarskiSet.{u}} (ha : a ∈ B.carrier) :
    LATTICES.meet B.toMeetSemiLattStr a (LATTICES.Top B.toJoinSemiLattStr) = a ∧
    LATTICES.meet B.toMeetSemiLattStr (LATTICES.Top B.toJoinSemiLattStr) a = a := by
  have hT := LATTICES.Top_spec h1
  have h1' : LATTICES.meet B.toMeetSemiLattStr a (LATTICES.Top B.toJoinSemiLattStr) = a :=
    (le_iff_meet_l hL ha hT.1).mp (hT.2 a ha).2
  exact ⟨h1', (hL.2.2.2.2.1 _ a hT.1 ha).trans h1'⟩

private theorem impl_eq_compl_join_b {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {a b : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) :
    impl B a b = LATTICES.join B.toJoinSemiLattStr (LATTICES.compl B a) b :=
  FILTER_0.th42 hL hB ha hb

/-- Mizar `FILTER_1:50`: `a <=> b = (a /\ b) \/ (a` /\ b`)`. -/
theorem th50 {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {a b : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) :
    iffOp B a b =
      LATTICES.join B.toJoinSemiLattStr
        (LATTICES.meet B.toMeetSemiLattStr a b)
        (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) (LATTICES.compl B b)) := by
  have hca := compl_mem_b hL hB ha
  have hcb := compl_mem_b hL hB hb
  have hD := hB.2.2
  have hca_comp := compl_isComp_b hL hB ha
  have hcb_comp := compl_isComp_b hL hB hb
  have h0 := LATTICES.Bottom_spec hB.1.1
  unfold iffOp
  rw [impl_eq_compl_join_b hL hB ha hb, impl_eq_compl_join_b hL hB hb ha]
  rw [hD _ _ _ (join_mem_l hL hca hb) hcb ha]
  rw [hL.2.2.2.2.1 _ (LATTICES.compl B b) (join_mem_l hL hca hb) hcb, hD _ _ _ hcb hca hb]
  rw [hL.2.2.2.2.1 _ a (join_mem_l hL hca hb) ha, hD _ _ _ ha hca hb]
  rw [hL.2.2.2.2.1 (LATTICES.compl B b) (LATTICES.compl B a) hcb hca, hcb_comp.2.2.1, (join_bot_b hL hB.1.1 (meet_mem_l hL hca hcb)).1]
  rw [hca_comp.2.2.2, (join_bot_b hL hB.1.1 (meet_mem_l hL ha hb)).2]
  exact hL.2.1 _ _ (meet_mem_l hL hca hcb) (meet_mem_l hL ha hb)

/-- Mizar `FILTER_1:51`: complements of `a => b` and `a <=> b`. -/
theorem th51 {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {a b : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) :
    LATTICES.compl B (impl B a b) = LATTICES.meet B.toMeetSemiLattStr a (LATTICES.compl B b) ∧
    LATTICES.compl B (iffOp B a b) =
      LATTICES.join B.toJoinSemiLattStr
        (LATTICES.meet B.toMeetSemiLattStr a (LATTICES.compl B b))
        (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) b) ∧
    LATTICES.compl B (iffOp B a b) = iffOp B a (LATTICES.compl B b) ∧
    LATTICES.compl B (iffOp B a b) = iffOp B (LATTICES.compl B a) b := by
  have hca := compl_mem_b hL hB ha
  have hcb := compl_mem_b hL hB hb
  have hcca : LATTICES.compl B (LATTICES.compl B a) = a := LATTICES.th22 hL hB ha
  have hccb : LATTICES.compl B (LATTICES.compl B b) = b := LATTICES.th22 hL hB hb
  have h1 : LATTICES.compl B (impl B a b) = LATTICES.meet B.toMeetSemiLattStr a (LATTICES.compl B b) := by
    rw [impl_eq_compl_join_b hL hB ha hb, LATTICES.th24 hL hB hca hb, hcca]
  have h1' : LATTICES.compl B (impl B b a) = LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) b := by
    rw [impl_eq_compl_join_b hL hB hb ha, LATTICES.th24 hL hB hcb ha, hccb,
      hL.2.2.2.2.1 b (LATTICES.compl B a) hb hca]
  have hI := FILTER_0.boolean_isILattice hL hB
  have h2 : LATTICES.compl B (iffOp B a b) =
      LATTICES.join B.toJoinSemiLattStr
        (LATTICES.meet B.toMeetSemiLattStr a (LATTICES.compl B b))
        (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) b) := by
    unfold iffOp
    rw [LATTICES.th23 hL hB (FILTER_0.def7 hI ha hb).1 (FILTER_0.def7 hI hb ha).1, h1, h1']
  have h3 : LATTICES.compl B (iffOp B a b) = iffOp B a (LATTICES.compl B b) := by
    rw [h2, th50 hL hB ha hcb, hccb]
  have h4 : LATTICES.compl B (iffOp B a b) = iffOp B (LATTICES.compl B a) b := by
    rw [h2, th50 hL hB hca hb, hcca, hL.2.1 _ _ (meet_mem_l hL ha hcb) (meet_mem_l hL hca hb)]
  exact ⟨h1, h2, h3, h4⟩

/-- Mizar `FILTER_1:53`: `a <=> (a <=> b) = b`. -/
theorem th53 {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {a b : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) :
    iffOp B a (iffOp B a b) = b := by
  have hI := FILTER_0.boolean_isILattice hL hB
  have hca := compl_mem_b hL hB ha
  have hcb := compl_mem_b hL hB hb
  have hab : iffOp B a b ∈ B.carrier := meet_mem_l hL (FILTER_0.def7 hI ha hb).1 (FILTER_0.def7 hI hb ha).1
  have hD := hB.2.2
  have hca_comp := compl_isComp_b hL hB ha
  have h0 := LATTICES.Bottom_spec hB.1.1
  have h1 := LATTICES.Top_spec hB.1.2
  have haa : LATTICES.meet B.toMeetSemiLattStr a a = a := (le_iff_meet_l hL ha ha).mp (le_refl_l hL ha)
  have hcaa : LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B a) (LATTICES.compl B a) = LATTICES.compl B a :=
    (le_iff_meet_l hL hca hca).mp (le_refl_l hL hca)
  rw [th50 hL hB ha hab, (th51 hL hB ha hb).2.1, th50 hL hB ha hb]
  rw [hD _ _ _ ha (meet_mem_l hL ha hb) (meet_mem_l hL hca hcb),
    hD _ _ _ hca (meet_mem_l hL ha hcb) (meet_mem_l hL hca hb)]
  rw [hL.2.2.2.2.2.1 a a b ha ha hb, haa,
    hL.2.2.2.2.2.1 a (LATTICES.compl B a) (LATTICES.compl B b) ha hca hcb, hca_comp.2.2.2,
    (h0.2 _ hcb).1, (join_bot_b hL hB.1.1 (meet_mem_l hL ha hb)).1]
  rw [hL.2.2.2.2.2.1 (LATTICES.compl B a) a (LATTICES.compl B b) hca ha hcb, hca_comp.2.2.1,
    (h0.2 _ hcb).1, (join_bot_b hL hB.1.1 (meet_mem_l hL hca (meet_mem_l hL hca hb))).2,
    hL.2.2.2.2.2.1 (LATTICES.compl B a) (LATTICES.compl B a) b hca hca hb, hcaa]
  rw [hL.2.2.2.2.1 a b ha hb, hL.2.2.2.2.1 (LATTICES.compl B a) b hca hb,
    ← hD b a (LATTICES.compl B a) hb ha hca, hca_comp.2.1, (meet_top_b hL hB.1.2 hb).1]

/-- Mizar `FILTER_1:52`: `a <=> b = a <=> c -> b = c`. -/
theorem th52 {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {a b c : TarskiSet.{u}} (ha : a ∈ B.carrier) (hb : b ∈ B.carrier) (hc : c ∈ B.carrier)
    (heq : iffOp B a b = iffOp B a c) : b = c := by
  have h := congrArg (iffOp B a) heq
  rw [th53 hL hB ha hb, th53 hL hB ha hc] at h
  exact h

/-- Mizar `FILTER_1:54`: `(i \/ j) => i = j => i & i => (i /\ j) = i => j`. -/
theorem th54 {I : LattStr.{u}} (hI : isILattice I) {i j : TarskiSet.{u}}
    (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) :
    impl I (LATTICES.join I.toJoinSemiLattStr i j) i = impl I j i ∧
    impl I i (LATTICES.meet I.toMeetSemiLattStr i j) = impl I i j := by
  have hL := hI.1
  have hij_j := join_mem_l hL hi hj
  have hij_m := meet_mem_l hL hi hj
  constructor
  · apply le_antisymm_l hL (FILTER_0.def7 hI hij_j hi).1 (FILTER_0.def7 hI hj hi).1
    · refine (FILTER_0.def7 hI hj hi).2.2 _ (FILTER_0.def7 hI hij_j hi).1 ?_
      exact le_trans_l hL (meet_mem_l hL hj (FILTER_0.def7 hI hij_j hi).1)
        (meet_mem_l hL hij_j (FILTER_0.def7 hI hij_j hi).1) hi
        (meet_mono_l hL hj (FILTER_0.def7 hI hij_j hi).1 hij_j (FILTER_0.def7 hI hij_j hi).1
          (right_le_join_l hL hi hj) (le_refl_l hL (FILTER_0.def7 hI hij_j hi).1))
        (FILTER_0.def7 hI hij_j hi).2.1
    · have h1 : LATTICES.le I.toJoinSemiLattStr (impl I j i)
          (LATTICES.meet I.toMeetSemiLattStr (impl I i i) (impl I j i)) := by
        rw [FILTER_0.th28 hI hi, (meet_top_b hL (FILTER_0.iLattice_isUpperBounded hI) (FILTER_0.def7 hI hj hi).1).2]
        exact le_refl_l hL (FILTER_0.def7 hI hj hi).1
      exact le_trans_l hL (FILTER_0.def7 hI hj hi).1
        (meet_mem_l hL (FILTER_0.def7 hI hi hi).1 (FILTER_0.def7 hI hj hi).1)
        (FILTER_0.def7 hI hij_j hi).1 h1 (th56 hI hi hj hi)
  · apply le_antisymm_l hL (FILTER_0.def7 hI hi hij_m).1 (FILTER_0.def7 hI hi hj).1
    · refine (FILTER_0.def7 hI hi hj).2.2 _ (FILTER_0.def7 hI hi hij_m).1 ?_
      exact le_trans_l hL (meet_mem_l hL hi (FILTER_0.def7 hI hi hij_m).1) hij_m hj
        (FILTER_0.def7 hI hi hij_m).2.1 (meet_le_right_l hL hi hj)
    · have h1 : LATTICES.le I.toJoinSemiLattStr (impl I i j)
          (LATTICES.meet I.toMeetSemiLattStr (impl I i i) (impl I i j)) := by
        rw [FILTER_0.th28 hI hi, (meet_top_b hL (FILTER_0.iLattice_isUpperBounded hI) (FILTER_0.def7 hI hi hj).1).2]
        exact le_refl_l hL (FILTER_0.def7 hI hi hj).1
      exact le_trans_l hL (FILTER_0.def7 hI hi hj).1
        (meet_mem_l hL (FILTER_0.def7 hI hi hi).1 (FILTER_0.def7 hI hi hj).1)
        (FILTER_0.def7 hI hi hij_m).1 h1 (th57 hI hi hi hj)

/-- Mizar `FILTER_1:59`: `Class(equivalence_wrt FI, k)` is closed under join and meet. -/
theorem th59 {I : LattStr.{u}} (hI : isILattice I) {FI i j k : TarskiSet.{u}}
    (hFI : isFilter I FI) (hi : i ∈ I.carrier) (hj : j ∈ I.carrier) (hk : k ∈ I.carrier)
    (hik : i ∈ EQREL_1.Class (equivalenceWrt I FI) k)
    (hjk : j ∈ EQREL_1.Class (equivalenceWrt I FI) k) :
    LATTICES.join I.toJoinSemiLattStr i j ∈ EQREL_1.Class (equivalenceWrt I FI) k ∧
    LATTICES.meet I.toMeetSemiLattStr i j ∈ EQREL_1.Class (equivalenceWrt I FI) k := by
  have hE := equivalenceWrt_isEquiv hI hFI
  have h1 : iffOp I i k ∈ FI :=
    (FILTER_0.def11 hi hk).mp (equiv_symm hE ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) k i).mp hik))
  have h2 : iffOp I j k ∈ FI :=
    (FILTER_0.def11 hj hk).mp (equiv_symm hE ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) k j).mp hjk))
  have ⟨hjF, hmF⟩ := th58 hI hFI hi hk hj hk h1 h2
  have hkk_j : LATTICES.join I.toJoinSemiLattStr k k = k := le_refl_l hI.1 hk
  have hkk_m : LATTICES.meet I.toMeetSemiLattStr k k = k := (le_iff_meet_l hI.1 hk hk).mp (le_refl_l hI.1 hk)
  rw [hkk_j] at hjF
  rw [hkk_m] at hmF
  exact ⟨(EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) k _).mpr
          (equiv_symm hE ((FILTER_0.def11 (join_mem_l hI.1 hi hj) hk).mpr hjF)),
         (EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) k _).mpr
          (equiv_symm hE ((FILTER_0.def11 (meet_mem_l hI.1 hi hj) hk).mpr hmF))⟩

/-- Mizar `FILTER_1:60`: `c \/ (c <=> d)` is the greatest element of `Class(equivalence_wrt <.d.), c)`. -/
theorem th60 {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {c d : TarskiSet.{u}} (hc : c ∈ B.carrier) (hd : d ∈ B.carrier) :
    LATTICES.join B.toJoinSemiLattStr c (iffOp B c d) ∈
      EQREL_1.Class (equivalenceWrt B (principalFilter B d)) c ∧
    ∀ b, b ∈ B.carrier → b ∈ EQREL_1.Class (equivalenceWrt B (principalFilter B d)) c →
      LATTICES.le B.toJoinSemiLattStr b (LATTICES.join B.toJoinSemiLattStr c (iffOp B c d)) := by
  have hI := FILTER_0.boolean_isILattice hL hB
  have hF := FILTER_0.principalFilter_isFilter hL hd
  have hE := equivalenceWrt_isEquiv hI hF
  have hcd := meet_mem_l hL (FILTER_0.def7 hI hc hd).1 (FILTER_0.def7 hI hd hc).1
  have htop_el := join_mem_l hL hc hcd
  have hcc := compl_mem_b hL hB hc
  have hcd_c := compl_mem_b hL hB hd
  have hD := hB.2.2
  have h0 := LATTICES.Bottom_spec hB.1.1
  have h1 := LATTICES.Top_spec hB.1.2
  have hcc_comp := compl_isComp_b hL hB hc
  have hcd_comp := compl_isComp_b hL hB hd
  have htop_simp : LATTICES.join B.toJoinSemiLattStr c (iffOp B c d) =
      LATTICES.join B.toJoinSemiLattStr c (LATTICES.compl B d) := by
    rw [th50 hL hB hc hd, hL.2.2.1 c (LATTICES.meet B.toMeetSemiLattStr c d)
      (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B c) (LATTICES.compl B d)) hc
      (meet_mem_l hL hc hd) (meet_mem_l hL hcc hcd_c)]
    have habs : LATTICES.join B.toJoinSemiLattStr c (LATTICES.meet B.toMeetSemiLattStr c d) = c := by
      rw [hL.2.1 c _ hc (meet_mem_l hL hc hd), hL.2.2.2.2.1 c d hc hd]
      exact hL.2.2.2.1 d c hd hc
    rw [habs]
    apply le_antisymm_l hL (join_mem_l hL hc (meet_mem_l hL hcc hcd_c)) (join_mem_l hL hc hcd_c)
    · exact join_le_l hL hc (meet_mem_l hL hcc hcd_c) (join_mem_l hL hc hcd_c)
        (left_le_join_l hL hc hcd_c)
        (le_trans_l hL (meet_mem_l hL hcc hcd_c) hcd_c (join_mem_l hL hc hcd_c)
          (meet_le_right_l hL hcc hcd_c) (right_le_join_l hL hc hcd_c))
    · apply join_le_l hL hc hcd_c (join_mem_l hL hc (meet_mem_l hL hcc hcd_c))
        (left_le_join_l hL hc (meet_mem_l hL hcc hcd_c))
      have hsplit : LATTICES.compl B d =
          LATTICES.join B.toJoinSemiLattStr
            (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B d) c)
            (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B d) (LATTICES.compl B c)) := by
        rw [← hD _ _ _ hcd_c hc hcc, hcc_comp.2.1, (meet_top_b hL hB.1.2 hcd_c).1]
      have h3 : LATTICES.le B.toJoinSemiLattStr
          (LATTICES.join B.toJoinSemiLattStr
            (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B d) c)
            (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B d) (LATTICES.compl B c)))
          (LATTICES.join B.toJoinSemiLattStr c (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B c) (LATTICES.compl B d))) := by
        apply join_le_l hL (meet_mem_l hL hcd_c hc) (meet_mem_l hL hcd_c hcc)
          (join_mem_l hL hc (meet_mem_l hL hcc hcd_c))
        · exact le_trans_l hL (meet_mem_l hL hcd_c hc) hc (join_mem_l hL hc (meet_mem_l hL hcc hcd_c))
            (meet_le_right_l hL hcd_c hc) (left_le_join_l hL hc (meet_mem_l hL hcc hcd_c))
        · rw [hL.2.2.2.2.1 (LATTICES.compl B d) (LATTICES.compl B c) hcd_c hcc]
          exact right_le_join_l hL hc (meet_mem_l hL hcc hcd_c)
      exact Eq.subst (motive := fun t => LATTICES.le B.toJoinSemiLattStr t (LATTICES.join B.toJoinSemiLattStr c (LATTICES.meet B.toMeetSemiLattStr (LATTICES.compl B c) (LATTICES.compl B d)))) hsplit.symm h3
  constructor
  · have hiff_mem : iffOp B (LATTICES.join B.toJoinSemiLattStr c (iffOp B c d)) c ∈ principalFilter B d := by
      rw [htop_simp]
      refine (FILTER_0.th15 (meet_mem_l hL (FILTER_0.def7 hI (join_mem_l hL hc hcd_c) hc).1
        (FILTER_0.def7 hI hc (join_mem_l hL hc hcd_c)).1)).mpr ?_
      apply le_meet_l hL (FILTER_0.def7 hI (join_mem_l hL hc hcd_c) hc).1
        (FILTER_0.def7 hI hc (join_mem_l hL hc hcd_c)).1 hd
      · refine (FILTER_0.def7 hI (join_mem_l hL hc hcd_c) hc).2.2 d hd ?_
        rw [hL.2.2.2.2.1 _ d (join_mem_l hL hc hcd_c) hd, hD d c (LATTICES.compl B d) hd hc hcd_c,
          hcd_comp.2.2.2, (join_bot_b hL hB.1.1 (meet_mem_l hL hd hc)).1]
        exact meet_le_right_l hL hd hc
      · rw [impl_eq_top_of_le hI hc (join_mem_l hL hc hcd_c) (left_le_join_l hL hc hcd_c)]
        exact (h1.2 d hd).2
    exact (EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) c _).mpr
      (equiv_symm hE ((FILTER_0.def11 htop_el hc).mpr hiff_mem))
  · intro b hb hbc
    rw [htop_simp]
    have hiff : iffOp B b c ∈ principalFilter B d :=
      (FILTER_0.def11 hb hc).mp (equiv_symm hE ((EQREL_1.th18 (RELSET_1.relationOf_isRelation hE.1) c b).mp hbc))
    have hbc_impl : impl B b c ∈ principalFilter B d :=
      ((filter_mem_meet_iff hL hF (FILTER_0.def7 hI hb hc).1 (FILTER_0.def7 hI hc hb).1).mp hiff).1
    have hd_le : LATTICES.le B.toJoinSemiLattStr d (impl B b c) :=
      (FILTER_0.th15 (FILTER_0.def7 hI hb hc).1).mp hbc_impl
    have hbd_le_c : LATTICES.le B.toJoinSemiLattStr (LATTICES.meet B.toMeetSemiLattStr b d) c :=
      le_trans_l hL (meet_mem_l hL hb hd) (meet_mem_l hL hb (FILTER_0.def7 hI hb hc).1) hc
        (meet_mono_l hL hb hd hb (FILTER_0.def7 hI hb hc).1 (le_refl_l hL hb) hd_le)
        (FILTER_0.def7 hI hb hc).2.1
    have hb_split : b = LATTICES.join B.toJoinSemiLattStr
        (LATTICES.meet B.toMeetSemiLattStr b d)
        (LATTICES.meet B.toMeetSemiLattStr b (LATTICES.compl B d)) := by
      rw [← hD b d (LATTICES.compl B d) hb hd hcd_c, hcd_comp.2.1, (meet_top_b hL hB.1.2 hb).1]
    rw [hb_split]
    exact join_le_l hL (meet_mem_l hL hb hd) (meet_mem_l hL hb hcd_c) (join_mem_l hL hc hcd_c)
      (le_trans_l hL (meet_mem_l hL hb hd) hc (join_mem_l hL hc hcd_c) hbd_le_c (left_le_join_l hL hc hcd_c))
      (le_trans_l hL (meet_mem_l hL hb hcd_c) hcd_c (join_mem_l hL hc hcd_c)
        (meet_le_right_l hL hb hcd_c) (right_le_join_l hL hc hcd_c))

/-- Mizar `FILTER_1:61`: direct decomposition theorem for Boolean lattices:
`B, [:B /\/ <.a.), latt <.a.):] are_isomorphic`. -/
theorem th61 {B : LattStr.{u}} (hL : isLattice B) (hB : isBoolean B)
    {a : TarskiSet.{u}} (ha : a ∈ B.carrier) :
    areIsomorphic B
      (prodLattice (quotientLattice (FILTER_0.boolean_isILattice hL hB) (FILTER_0.principalFilter_isFilter hL ha))
        (FILTER_0.latt hL (FILTER_0.principalFilter_isFilter hL ha))) := by
  have hI := FILTER_0.boolean_isILattice hL hB
  have hFa := FILTER_0.principalFilter_isFilter hL ha
  have hE := equivalenceWrt_isEquiv hI hFa
  let Q := quotientLattice hI hFa
  let S := FILTER_0.latt hL hFa
  have hQ := quotientLattice_isLattice hI hFa
  have hS := FILTER_0.latt_isLattice hL hFa
  have hP := prodLattice_isLattice hQ hS
  have hFB := (th32 hL).2.2
  have hFP := (th32 hP).2.2
  have hScar : S.carrier = principalFilter B a := (FILTER_0.th49 hL hFa).1
  have hca := compl_mem_b hL hB ha
  have hca_comp := compl_isComp_b hL hB ha
  have hD := hB.2.2
  have h0 := LATTICES.Bottom_spec hB.1.1
  have h1 := LATTICES.Top_spec hB.1.2
  have hEx := FUNCT_2.sch_FuncEx1 B.carrier (prodLattice Q S).carrier
    (fun b w => w = TARSKI.pair (quotientElem B (principalFilter B a) b)
      (LATTICES.join B.toJoinSemiLattStr b a))
    (fun b hb => by
      have hba : LATTICES.join B.toJoinSemiLattStr b a ∈ S.carrier := by
        rw [hScar]
        exact (FILTER_0.th15 (join_mem_l hL hb ha)).mpr (right_le_join_l hL hb ha)
      exact ⟨TARSKI.pair (quotientElem B (principalFilter B a) b)
          (LATTICES.join B.toJoinSemiLattStr b a),
        ZFMISC_1.th87.mpr ⟨quotientElem_mem hI hFa hb, hba⟩, rfl⟩)
  rcases hEx with ⟨F, hF, hFspec⟩
  have hFfun : FUNCT_1.isFunction F := hF.1.1
  have hFdom : RELAT_1.dom F = RELAT_1.field (LattRel B) := by
    rw [hFB]
    exact hF.2.1 hP.1
  -- Key order equivalence: b1 [= b2 ↔ F(b1) [= F(b2) in prodLattice Q S
  have horder : ∀ b1 b2, b1 ∈ B.carrier → b2 ∈ B.carrier →
      (LATTICES.le B.toJoinSemiLattStr b1 b2 ↔
       LATTICES.le (prodLattice Q S).toJoinSemiLattStr (FUNCT_1.apply F b1) (FUNCT_1.apply F b2)) := by
    intro b1 b2 hb1 hb2
    rw [hFspec b1 hb1, hFspec b2 hb2]
    have hba1 : LATTICES.join B.toJoinSemiLattStr b1 a ∈ S.carrier := by
      rw [hScar]; exact (FILTER_0.th15 (join_mem_l hL hb1 ha)).mpr (right_le_join_l hL hb1 ha)
    have hba2 : LATTICES.join B.toJoinSemiLattStr b2 a ∈ S.carrier := by
      rw [hScar]; exact (FILTER_0.th15 (join_mem_l hL hb2 ha)).mpr (right_le_join_l hL hb2 ha)
    rw [th36 (quotientElem_mem hI hFa hb1) (quotientElem_mem hI hFa hb2) hba1 hba2,
      th16 hI hFa hb1 hb2, ← FILTER_0.th51 hL hFa (hScar ▸ hba1) (hScar ▸ hba2)]
    constructor
    · intro hle
      refine ⟨?_, ?_⟩
      · rw [impl_eq_top_of_le hI hb1 hb2 hle]
        exact FILTER_0.th11 hL hB.1.2 hFa
      · exact join_le_l hL hb1 ha (join_mem_l hL hb2 ha)
          (le_trans_l hL hb1 hb2 (join_mem_l hL hb2 ha) hle (left_le_join_l hL hb2 ha))
          (right_le_join_l hL hb2 ha)
    · intro ⟨himplF, hjoinle⟩
      have ha_le : LATTICES.le B.toJoinSemiLattStr a (impl B b1 b2) :=
        (FILTER_0.th15 (FILTER_0.def7 hI hb1 hb2).1).mp himplF
      have hb1a : LATTICES.le B.toJoinSemiLattStr (LATTICES.meet B.toMeetSemiLattStr b1 a) b2 :=
        le_trans_l hL (meet_mem_l hL hb1 ha) (meet_mem_l hL hb1 (FILTER_0.def7 hI hb1 hb2).1) hb2
          (meet_mono_l hL hb1 ha hb1 (FILTER_0.def7 hI hb1 hb2).1 (le_refl_l hL hb1) ha_le)
          (FILTER_0.def7 hI hb1 hb2).2.1
      have hb1ca : LATTICES.le B.toJoinSemiLattStr (LATTICES.meet B.toMeetSemiLattStr b1 (LATTICES.compl B a)) b2 := by
        have h1' : LATTICES.meet B.toMeetSemiLattStr (LATTICES.join B.toJoinSemiLattStr b1 a) (LATTICES.compl B a) =
            LATTICES.meet B.toMeetSemiLattStr b1 (LATTICES.compl B a) := by
          rw [hL.2.2.2.2.1 _ _ (join_mem_l hL hb1 ha) hca, hD _ _ _ hca hb1 ha,
            hca_comp.2.2.1, (join_bot_b hL hB.1.1 (meet_mem_l hL hca hb1)).1,
            hL.2.2.2.2.1 _ _ hca hb1]
        have h2' : LATTICES.meet B.toMeetSemiLattStr (LATTICES.join B.toJoinSemiLattStr b2 a) (LATTICES.compl B a) =
            LATTICES.meet B.toMeetSemiLattStr b2 (LATTICES.compl B a) := by
          rw [hL.2.2.2.2.1 _ _ (join_mem_l hL hb2 ha) hca, hD _ _ _ hca hb2 ha,
            hca_comp.2.2.1, (join_bot_b hL hB.1.1 (meet_mem_l hL hca hb2)).1,
            hL.2.2.2.2.1 _ _ hca hb2]
        have hm := meet_mono_l hL (join_mem_l hL hb1 ha) hca (join_mem_l hL hb2 ha) hca
          hjoinle (le_refl_l hL hca)
        rw [h1', h2'] at hm
        exact le_trans_l hL (meet_mem_l hL hb1 hca) (meet_mem_l hL hb2 hca) hb2 hm (meet_le_left_l hL hb2 hca)
      have hsplit : b1 = LATTICES.join B.toJoinSemiLattStr
          (LATTICES.meet B.toMeetSemiLattStr b1 a)
          (LATTICES.meet B.toMeetSemiLattStr b1 (LATTICES.compl B a)) := by
        rw [← hD b1 a (LATTICES.compl B a) hb1 ha hca, hca_comp.2.1, (meet_top_b hL hB.1.2 hb1).1]
      rw [hsplit]
      exact join_le_l hL (meet_mem_l hL hb1 ha) (meet_mem_l hL hb1 hca) hb2 hb1a hb1ca
  have hFinj : FUNCT_1.isOneToOne F := by
    refine (FUNCT_1.def4 F).mpr fun x1 x2 hx1 hx2 heq => ?_
    rw [hFdom, hFB] at hx1 hx2
    have h12 : LATTICES.le B.toJoinSemiLattStr x1 x2 :=
      (horder x1 x2 hx1 hx2).mpr (by rw [heq]; exact le_refl_l hP (FUNCT_2.th5 hF hP.1 hx2))
    have h21 : LATTICES.le B.toJoinSemiLattStr x2 x1 :=
      (horder x2 x1 hx2 hx1).mpr (by rw [heq]; exact le_refl_l hP (FUNCT_2.th5 hF hP.1 hx2))
    exact le_antisymm_l hL hx1 hx2 h12 h21
  have hFrng : RELAT_1.rng F = RELAT_1.field (LattRel (prodLattice Q S)) := by
    rw [hFP]
    apply TARSKI.extensionality
    intro w
    constructor
    · intro hw
      exact RELSET_1.relationOf_valued hF.1.2 w hw
    · intro hw
      rcases (ZFMISC_1.def2 Q.carrier S.carrier w).mp hw with ⟨q, z, hq, hz, rfl⟩
      rcases EQREL_1.th36 hE hq with ⟨b, hb, rfl⟩
      have hzF : z ∈ principalFilter B a := hScar ▸ hz
      have hzB : z ∈ B.carrier := hFa.1 z hzF
      have ha_z : LATTICES.le B.toJoinSemiLattStr a z := (FILTER_0.th15 hzB).mp hzF
      let x := LATTICES.join B.toJoinSemiLattStr
        (LATTICES.meet B.toMeetSemiLattStr b a)
        (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a))
      have hxB : x ∈ B.carrier := join_mem_l hL (meet_mem_l hL hb ha) (meet_mem_l hL hzB hca)
      have hxa : LATTICES.join B.toJoinSemiLattStr x a = z := by
        have hba_le : LATTICES.le B.toJoinSemiLattStr (LATTICES.meet B.toMeetSemiLattStr b a) a :=
          meet_le_right_l hL hb ha
        have h1' : LATTICES.join B.toJoinSemiLattStr x a =
            LATTICES.join B.toJoinSemiLattStr a (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a)) := by
          change LATTICES.join B.toJoinSemiLattStr
            (LATTICES.join B.toJoinSemiLattStr (LATTICES.meet B.toMeetSemiLattStr b a)
              (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a))) a = _
          rw [hL.2.1 _ a hxB ha, hL.2.2.1 a (LATTICES.meet B.toMeetSemiLattStr b a)
            (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a)) ha
            (meet_mem_l hL hb ha) (meet_mem_l hL hzB hca),
            hL.2.1 a (LATTICES.meet B.toMeetSemiLattStr b a) ha (meet_mem_l hL hb ha), hba_le]
        rw [h1']
        apply le_antisymm_l hL (join_mem_l hL ha (meet_mem_l hL hzB hca)) hzB
        · exact join_le_l hL ha (meet_mem_l hL hzB hca) hzB ha_z (meet_le_left_l hL hzB hca)
        · have hzsplit : z = LATTICES.join B.toJoinSemiLattStr
              (LATTICES.meet B.toMeetSemiLattStr z a)
              (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a)) := by
            rw [← hD z a (LATTICES.compl B a) hzB ha hca, hca_comp.2.1, (meet_top_b hL hB.1.2 hzB).1]
          have h3 : LATTICES.le B.toJoinSemiLattStr
              (LATTICES.join B.toJoinSemiLattStr
                (LATTICES.meet B.toMeetSemiLattStr z a)
                (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a)))
              (LATTICES.join B.toJoinSemiLattStr a (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a))) :=
            join_le_l hL (meet_mem_l hL hzB ha) (meet_mem_l hL hzB hca)
              (join_mem_l hL ha (meet_mem_l hL hzB hca))
              (le_trans_l hL (meet_mem_l hL hzB ha) ha (join_mem_l hL ha (meet_mem_l hL hzB hca))
                (meet_le_right_l hL hzB ha) (left_le_join_l hL ha (meet_mem_l hL hzB hca)))
              (right_le_join_l hL ha (meet_mem_l hL hzB hca))
          exact Eq.subst (motive := fun t => LATTICES.le B.toJoinSemiLattStr t (LATTICES.join B.toJoinSemiLattStr a (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a)))) hzsplit.symm h3
      have hax : LATTICES.meet B.toMeetSemiLattStr x a = LATTICES.meet B.toMeetSemiLattStr b a := by
        rw [hL.2.2.2.2.1 x a hxB ha, hD a _ _ ha (meet_mem_l hL hb ha) (meet_mem_l hL hzB hca)]
        have ht1 : LATTICES.meet B.toMeetSemiLattStr a (LATTICES.meet B.toMeetSemiLattStr b a) =
            LATTICES.meet B.toMeetSemiLattStr b a := by
          rw [hL.2.2.2.2.1 a _ ha (meet_mem_l hL hb ha),
            ← hL.2.2.2.2.2.1 b a a hb ha ha, (le_iff_meet_l hL ha ha).mp (le_refl_l hL ha)]
        have ht2 : LATTICES.meet B.toMeetSemiLattStr a (LATTICES.meet B.toMeetSemiLattStr z (LATTICES.compl B a)) =
            LATTICES.Bottom B.toMeetSemiLattStr := by
          rw [hL.2.2.2.2.2.1 a z (LATTICES.compl B a) ha hzB hca,
            hL.2.2.2.2.1 a z ha hzB, ← hL.2.2.2.2.2.1 z a (LATTICES.compl B a) hzB ha hca,
            hca_comp.2.2.2, (h0.2 z hzB).2]
        rw [ht1, ht2, (join_bot_b hL hB.1.1 (meet_mem_l hL hb ha)).1]
      have hxb_eq : quotientElem B (principalFilter B a) x = quotientElem B (principalFilter B a) b := by
        apply le_antisymm_l hQ (quotientElem_mem hI hFa hxB) (quotientElem_mem hI hFa hb)
        · refine (th16 hI hFa hxB hb).mpr ((FILTER_0.th15 (FILTER_0.def7 hI hxB hb).1).mpr ?_)
          refine (FILTER_0.def7 hI hxB hb).2.2 a ha ?_
          rw [hax]
          exact meet_le_left_l hL hb ha
        · refine (th16 hI hFa hb hxB).mpr ((FILTER_0.th15 (FILTER_0.def7 hI hb hxB).1).mpr ?_)
          refine (FILTER_0.def7 hI hb hxB).2.2 a ha ?_
          rw [← hax]
          exact meet_le_left_l hL hxB ha
      have hxdom : x ∈ RELAT_1.dom F := by rw [hFdom, hFB]; exact hxB
      refine (FUNCT_1.def3 hFfun.2).mpr ⟨x, hxdom, ?_⟩
      rw [hFspec x hxB, hxb_eq, hxa]
  refine ⟨F, hFfun, hFdom, hFrng, hFinj, fun b1 b2 => ?_⟩
  constructor
  · intro h12
    have hmem := (Classical.choose_spec (XBOOLE_0.sch_separation
      (ZFMISC_1.product B.carrier B.carrier)
      (fun z => LATTICES.le B.toJoinSemiLattStr (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
      (TARSKI.pair b1 b2)).mp h12
    have ⟨hb1, hb2⟩ := ZFMISC_1.th87.mp hmem.1
    exact ⟨hFB.symm ▸ hb1, hFB.symm ▸ hb2,
      (th31 (FUNCT_2.th5 hF hP.1 hb1) (FUNCT_2.th5 hF hP.1 hb2)).mpr
        ((horder b1 b2 hb1 hb2).mp ((th31 hb1 hb2).mp h12))⟩
  · intro ⟨hb1, hb2, hF12⟩
    rw [hFB] at hb1 hb2
    exact (th31 hb1 hb2).mpr
      ((horder b1 b2 hb1 hb2).mpr ((th31 (FUNCT_2.th5 hF hP.1 hb1) (FUNCT_2.th5 hF hP.1 hb2)).mp hF12))

end FILTER_1
