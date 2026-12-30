/-
Copyright (c) 1996-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*` and the notices in `vendor/mml/yellow_0.miz`.
Authors: Grzegorz Bancerek (Mizar), Lars Warren Ericson (Lean 4).
-/

module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.FINSET_1
public import MizarCCL.WELLORD1
public import MizarCCL.STRUCT_0
public import MizarCCL.LATTICES
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3

/-!
# Bounds in Posets and Relational Substructures

1–1 Lean 4 translation of Mizar article `YELLOW_0`
(`vendor/mml/yellow_0.miz`, Mizar 7.13.01 / MML 4.181.1147,
index 232 in `mizarccl_translation_order.yaml`).

Covers:
- Scheme `sch_RelStrEx`;
- Reexamination of poset attributes and bounds (`def1`–`def6`, `th1`–`th13`);
- `ex_sup_of`, `ex_inf_of` (`def7`–`def8`), `sup` / `inf` (`def9`–`def10`),
  `Bottom L`, `Top L` (`def11`–`def12`), and theorems `th14`–`th55`;
- `SubRelStr` (`def13`), `full` (`def14`), `subrelstr X` (`def15`),
  `meet-inheriting`, `join-inheriting`, `infs-inheriting`, `sups-inheriting` (`def16`–`def19`),
  theorems `th56`–`th70`, and all cluster registrations.
-/

@[expose] public section

universe u

namespace YELLOW_0

attribute [local instance] Classical.propDecidable

open TarskiSet ORDERS_2 LATTICE3
open scoped XBOOLE_0

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => (hall ⟨x, hx⟩).elim, fun hx => (not_mem_empty x hx).elim⟩)

private theorem relStr_eq {P1 P2 : RelStr.{u}}
    (hc : P1.carrier = P2.carrier) (hr : P1.InternalRel = P2.InternalRel) : P1 = P2 := by
  cases P1 with | mk os1 r1 hr1 =>
  cases P2 with | mk os2 r2 hr2 =>
  cases os1; cases os2
  simp only at hc hr
  subst hc; subst hr; rfl

/-! ## Reexamination of Poset Concepts (`RelStrEx`, `Def1`–`Def6`, `Th1`–`Th13`) -/

/-- Scheme `YELLOW_0:RelStrEx`: existence of a `RelStr` on `X` with `a ≤ b ↔ P a b`. -/
theorem sch_RelStrEx {X : TarskiSet.{u}} (_hX : X ≠ (∅ : TarskiSet.{u}))
    (P : TarskiSet.{u} → TarskiSet.{u} → Prop) :
    ∃ L : RelStr.{u}, L.carrier = X ∧
      ∀ a b, a ∈ L.carrier → b ∈ L.carrier → (ORDERS_2.le L a b ↔ P a b) := by
  let R := AXIOMS.sep (ZFMISC_1.product X X)
    (fun p => ∃ a b, a ∈ X ∧ b ∈ X ∧ p = TARSKI.pair a b ∧ P a b)
  have hR : RELSET_1.isRelationOf R X X := fun p hp => ((AXIOMS.sep_iff _ _ p).mp hp).1
  refine ⟨⟨⟨X⟩, R, hR⟩, rfl, fun a b ha hb => ?_⟩
  change TARSKI.pair a b ∈ R ↔ P a b
  rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, a', b', _, _, heq, hP⟩
    rcases TARSKI.pair_inj.mp heq with ⟨rfl, rfl⟩
    exact hP
  · intro hP
    exact ⟨(ZFMISC_1.th87).mpr ⟨ha, hb⟩, a, b, ha, hb, rfl, hP⟩

/-- Mizar `YELLOW_0:def 1` (redefinition of `reflexive`). -/
theorem def1 (A : RelStr.{u}) :
    ORDERS_2.isReflexive A ↔ ∀ x, x ∈ A.carrier → ORDERS_2.le A x x := Iff.rfl

/-- Mizar `YELLOW_0:def 2` (redefinition of `transitive`). -/
theorem def2 (A : RelStr.{u}) :
    ORDERS_2.isTransitive A ↔
      ∀ x y z, x ∈ A.carrier → y ∈ A.carrier → z ∈ A.carrier →
        ORDERS_2.le A x y → ORDERS_2.le A y z → ORDERS_2.le A x z := Iff.rfl

/-- Mizar `YELLOW_0:def 3` (redefinition of `antisymmetric`). -/
theorem def3 (A : RelStr.{u}) :
    ORDERS_2.isAntisymmetric A ↔
      ∀ x y, x ∈ A.carrier → y ∈ A.carrier →
        ORDERS_2.le A x y → ORDERS_2.le A y x → x = y := Iff.rfl

/-- Mizar `YELLOW_0:1` (`Th1`): equality of `RelStr` preserves `≤` and `<`. -/
theorem th1 {P1 P2 : RelStr.{u}} (hP : P1 = P2) {a1 b1 a2 b2 : TarskiSet.{u}}
    (ha : a1 = a2) (hb : b1 = b2) :
    (ORDERS_2.le P1 a1 b1 → ORDERS_2.le P2 a2 b2) ∧
    (ORDERS_2.lt P1 a1 b1 → ORDERS_2.lt P2 a2 b2) := by
  subst hP; subst ha; subst hb; exact ⟨id, id⟩

/-- Mizar `YELLOW_0:2` (`Th2`): equality of `RelStr` preserves `is_<=_than` and `is_>=_than`. -/
theorem th2 {P1 P2 : RelStr.{u}} (hP : P1 = P2) (X : TarskiSet.{u}) {a1 a2 : TarskiSet.{u}}
    (ha : a1 = a2) :
    (LATTICE3.isSetLEThan P1 X a1 → LATTICE3.isSetLEThan P2 X a2) ∧
    (LATTICE3.isLEThan P1 a1 X → LATTICE3.isLEThan P2 a2 X) := by
  subst hP; subst ha; exact ⟨id, id⟩

/-- Mizar `YELLOW_0:3`: equality of `RelStr` preserves completeness. -/
theorem th3 {P1 P2 : RelStr.{u}} (hP : P1 = P2) (hc : LATTICE3.isCompletePoset P1) :
    LATTICE3.isCompletePoset P2 := hP ▸ hc

/-- Mizar `YELLOW_0:4` (`Th4`): monotonicity of lower/upper bounds in a transitive `RelStr`. -/
theorem th4 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxy : ORDERS_2.le L x y) (X : TarskiSet.{u}) :
    (LATTICE3.isLEThan L y X → LATTICE3.isLEThan L x X) ∧
    (LATTICE3.isSetLEThan L X x → LATTICE3.isSetLEThan L X y) :=
  ⟨fun hyX b hb hbX => ht x y b hx hy hb hxy (hyX b hb hbX),
   fun hXx b hb hbX => ht b x y hb hx hy (hXx b hb hbX) hxy⟩

/-- Mizar `YELLOW_0:5` (`Th5`): bounds on `X` depend only on `X ∩ L.carrier`. -/
theorem th5 (L : RelStr.{u}) (X x : TarskiSet.{u}) :
    (LATTICE3.isSetLEThan L X x ↔ LATTICE3.isSetLEThan L (X ∩ L.carrier) x) ∧
    (LATTICE3.isLEThan L x X ↔ LATTICE3.isLEThan L x (X ∩ L.carrier)) :=
  ⟨⟨fun h b hb hbI => h b hb ((XBOOLE_0.def4 X L.carrier b).mp hbI).1,
    fun h b hb hbX => h b hb ((XBOOLE_0.def4 X L.carrier b).mpr ⟨hbX, hb⟩)⟩,
   ⟨fun h b hb hbI => h b hb ((XBOOLE_0.def4 X L.carrier b).mp hbI).1,
    fun h b hb hbX => h b hb ((XBOOLE_0.def4 X L.carrier b).mpr ⟨hbX, hb⟩)⟩⟩

/-- Mizar `YELLOW_0:6` (`Th6`): every element is both a lower and upper bound of `∅`. -/
theorem th6 (L : RelStr.{u}) (a : TarskiSet.{u}) :
    LATTICE3.isSetLEThan L (∅ : TarskiSet.{u}) a ∧
    LATTICE3.isLEThan L a (∅ : TarskiSet.{u}) :=
  ⟨fun _ _ h => (not_mem_empty _ h).elim, fun _ _ h => (not_mem_empty _ h).elim⟩

/-- Mizar `YELLOW_0:7` (`Th7`): bounds of a singleton `{b}`. -/
theorem th7 {L : RelStr.{u}} {a b : TarskiSet.{u}} (hb : b ∈ L.carrier) :
    (LATTICE3.isLEThan L a (TARSKI.singleton b) ↔ ORDERS_2.le L a b) ∧
    (LATTICE3.isSetLEThan L (TARSKI.singleton b) a ↔ ORDERS_2.le L b a) :=
  ⟨⟨fun h => h b hb ((TARSKI.def1 b b).mpr rfl),
    fun h c _ hc => (TARSKI.def1 b c).mp hc ▸ h⟩,
   ⟨fun h => h b hb ((TARSKI.def1 b b).mpr rfl),
    fun h c _ hc => (TARSKI.def1 b c).mp hc ▸ h⟩⟩

/-- Mizar `YELLOW_0:8` (`Th8`): bounds of a pair `{b, c}`. -/
theorem th8 {L : RelStr.{u}} {a b c : TarskiSet.{u}} (hb : b ∈ L.carrier) (hc : c ∈ L.carrier) :
    (LATTICE3.isLEThan L a (TARSKI.upair b c) ↔ ORDERS_2.le L a b ∧ ORDERS_2.le L a c) ∧
    (LATTICE3.isSetLEThan L (TARSKI.upair b c) a ↔ ORDERS_2.le L b a ∧ ORDERS_2.le L c a) :=
  ⟨⟨fun h => ⟨h b hb ((TARSKI.def2 b c b).mpr (Or.inl rfl)),
              h c hc ((TARSKI.def2 b c c).mpr (Or.inr rfl))⟩,
    fun ⟨hab, hac⟩ d _ hd => (TARSKI.def2 b c d).mp hd |>.elim (· ▸ hab) (· ▸ hac)⟩,
   ⟨fun h => ⟨h b hb ((TARSKI.def2 b c b).mpr (Or.inl rfl)),
              h c hc ((TARSKI.def2 b c c).mpr (Or.inr rfl))⟩,
    fun ⟨hba, hca⟩ d _ hd => (TARSKI.def2 b c d).mp hd |>.elim (· ▸ hba) (· ▸ hca)⟩⟩

/-- Mizar `YELLOW_0:9` (`Th9`): bounds are antimonotone in the set. -/
theorem th9 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) (x : TarskiSet.{u}) :
    (LATTICE3.isLEThan L x Y → LATTICE3.isLEThan L x X) ∧
    (LATTICE3.isSetLEThan L Y x → LATTICE3.isSetLEThan L X x) :=
  ⟨fun h b hb hbX => h b hb (hXY b hbX), fun h b hb hbX => h b hb (hXY b hbX)⟩

/-- Mizar `YELLOW_0:10` (`Th10`): bounds on `X ∪ Y`. -/
theorem th10 (L : RelStr.{u}) (X Y x : TarskiSet.{u}) :
    (LATTICE3.isLEThan L x X ∧ LATTICE3.isLEThan L x Y → LATTICE3.isLEThan L x (X ∪ Y)) ∧
    (LATTICE3.isSetLEThan L X x ∧ LATTICE3.isSetLEThan L Y x → LATTICE3.isSetLEThan L (X ∪ Y) x) :=
  ⟨fun ⟨hX, hY⟩ b hb hbU => ((XBOOLE_0.def3 X Y b).mp hbU).elim (hX b hb) (hY b hb),
   fun ⟨hX, hY⟩ b hb hbU => ((XBOOLE_0.def3 X Y b).mp hbU).elim (hX b hb) (hY b hb)⟩

/-- Mizar `YELLOW_0:11` (`Th11`): `X is_<=_than x ∧ x ≤ y → X is_<=_than y`. -/
theorem th11 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (X : TarskiSet.{u})
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hX : LATTICE3.isSetLEThan L X x) (hxy : ORDERS_2.le L x y) :
    LATTICE3.isSetLEThan L X y :=
  (th4 ht hx hy hxy X).2 hX

/-- Mizar `YELLOW_0:12` (`Th12`): `x is_<=_than X ∧ y ≤ x → y is_<=_than X`. -/
theorem th12 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (X : TarskiSet.{u})
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hX : LATTICE3.isLEThan L x X) (hyx : ORDERS_2.le L y x) :
    LATTICE3.isLEThan L y X :=
  (th4 ht hy hx hyx X).1 hX

/-- Mizar `YELLOW_0:def 4`: `L is lower-bounded`. -/
def isLowerBounded (L : RelStr.{u}) : Prop :=
  ∃ x, x ∈ L.carrier ∧ LATTICE3.isLEThan L x L.carrier

/-- Mizar `YELLOW_0:def 5`: `L is upper-bounded`. -/
def isUpperBounded (L : RelStr.{u}) : Prop :=
  ∃ x, x ∈ L.carrier ∧ LATTICE3.isSetLEThan L L.carrier x

/-- Mizar `YELLOW_0:def 6`: `L is bounded`. -/
def isBounded (L : RelStr.{u}) : Prop :=
  isLowerBounded L ∧ isUpperBounded L

/-- Mizar `YELLOW_0:13`: equality of `RelStr` preserves `lower-bounded` and `upper-bounded`. -/
theorem th13 {P1 P2 : RelStr.{u}} (hP : P1 = P2) :
    (isLowerBounded P1 → isLowerBounded P2) ∧ (isUpperBounded P1 → isUpperBounded P2) := by
  subst hP; exact ⟨id, id⟩

/-- Cluster registration: a complete poset is bounded (lower-bounded and upper-bounded). -/
theorem complete_isBounded {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) : isBounded L := by
  rcases hc (∅ : TarskiSet.{u}) with ⟨bot, hbot, _, hleast⟩
  rcases hc L.carrier with ⟨top, htop, hub, _⟩
  exact ⟨⟨bot, hbot, fun b hb _ => hleast b hb (th6 L b).1⟩, ⟨top, htop, hub⟩⟩

/-! ## Existence and Properties of Suprema and Infima (`Def7`–`Def12`, `Th14`–`Th55`) -/

/-- Mizar `YELLOW_0:def 7`: `ex_sup_of X, L`. -/
def exSupOf (X : TarskiSet.{u}) (L : RelStr.{u}) : Prop :=
  ∃ a, a ∈ L.carrier ∧ LATTICE3.isSetLEThan L X a ∧
    (∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L a b) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isSetLEThan L X c →
      (∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L c b) → c = a

/-- Mizar `YELLOW_0:def 8`: `ex_inf_of X, L`. -/
def exInfOf (X : TarskiSet.{u}) (L : RelStr.{u}) : Prop :=
  ∃ a, a ∈ L.carrier ∧ LATTICE3.isLEThan L a X ∧
    (∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b a) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isLEThan L c X →
      (∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b c) → c = a

/-- Mizar `YELLOW_0:14` (`Th14`): equality of `RelStr` preserves `ex_sup_of` and `ex_inf_of`. -/
theorem th14 {L1 L2 : RelStr.{u}} (hL : L1 = L2) (X : TarskiSet.{u}) :
    (exSupOf X L1 → exSupOf X L2) ∧ (exInfOf X L1 → exInfOf X L2) := by
  subst hL; exact ⟨id, id⟩

/-- Mizar `YELLOW_0:15` (`Th15`): in an antisymmetric `RelStr`, `ex_sup_of X, L` simplifies. -/
theorem th15 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (X : TarskiSet.{u}) :
    exSupOf X L ↔ ∃ a, a ∈ L.carrier ∧ LATTICE3.isSetLEThan L X a ∧
      ∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L a b :=
  ⟨fun ⟨a, ham, hub, hl, _⟩ => ⟨a, ham, hub, hl⟩,
   fun ⟨a, ham, hub, hl⟩ => ⟨a, ham, hub, hl, fun c hcm hc_ub hc_l =>
     ha c a hcm ham (hc_l a ham hub) (hl c hcm hc_ub)⟩⟩

/-- Mizar `YELLOW_0:16` (`Th16`): in an antisymmetric `RelStr`, `ex_inf_of X, L` simplifies. -/
theorem th16 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (X : TarskiSet.{u}) :
    exInfOf X L ↔ ∃ a, a ∈ L.carrier ∧ LATTICE3.isLEThan L a X ∧
      ∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b a :=
  ⟨fun ⟨a, ham, hlb, hg, _⟩ => ⟨a, ham, hlb, hg⟩,
   fun ⟨a, ham, hlb, hg⟩ => ⟨a, ham, hlb, hg, fun c hcm hc_lb hc_g =>
     ha c a hcm ham (hg c hcm hc_lb) (hc_g a ham hlb)⟩⟩

/-- Mizar `YELLOW_0:17` (`Th17`): in a complete antisymmetric `RelStr`, every set has sup and inf. -/
theorem th17 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    (X : TarskiSet.{u}) : exSupOf X L ∧ exInfOf X L := by
  constructor
  · exact (th15 ha X).mpr (hc X)
  · apply (th16 ha X).mpr
    let LB := AXIOMS.sep L.carrier (fun b => LATTICE3.isLEThan L b X)
    rcases hc LB with ⟨a, ham, hub, hl⟩
    refine ⟨a, ham, fun x hx hxX => ?_, fun b hb hlb => ?_⟩
    · exact hl x hx (fun c _ hcLB => ((AXIOMS.sep_iff _ _ c).mp hcLB).2 x hx hxX)
    · exact hub b hb ((AXIOMS.sep_iff _ _ b).mpr ⟨hb, hlb⟩)

/-- Mizar `YELLOW_0:18` (`Th18`): characterization of `c = a "/" b ∧ ex_sup_of {a, b}, L`. -/
theorem th18 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) {a b c : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) :
    (c = LATTICE3.posetJoin L a b ∧ exSupOf (TARSKI.upair a b) L) ↔
      (ORDERS_2.le L a c ∧ ORDERS_2.le L b c ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L a d → ORDERS_2.le L b d → ORDERS_2.le L c d) := by
  constructor
  · rintro ⟨rfl, hex⟩
    rcases (th15 ha _).mp hex with ⟨z, hz, hub, hl⟩
    have h1 := (th8 ham hbm).2.mp hub
    have hex' : ∃ z', z' ∈ L.carrier ∧ ORDERS_2.le L a z' ∧ ORDERS_2.le L b z' ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L a d → ORDERS_2.le L b d → ORDERS_2.le L z' d :=
      ⟨z, hz, h1.1, h1.2, fun d hd had hbd => hl d hd ((th8 ham hbm).2.mpr ⟨had, hbd⟩)⟩
    have hj : LATTICE3.posetJoin L a b = Classical.choose hex' := by
      unfold LATTICE3.posetJoin; rw [dite_eq_left hex']
    rw [hj]; exact (Classical.choose_spec hex').2
  · rintro ⟨hac, hbc, hl⟩
    have hex' : ∃ z', z' ∈ L.carrier ∧ ORDERS_2.le L a z' ∧ ORDERS_2.le L b z' ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L a d → ORDERS_2.le L b d → ORDERS_2.le L z' d :=
      ⟨c, hcm, hac, hbc, hl⟩
    have hspec := Classical.choose_spec hex'
    have hj : LATTICE3.posetJoin L a b = Classical.choose hex' := by
      unfold LATTICE3.posetJoin; rw [dite_eq_left hex']
    have hceq : c = LATTICE3.posetJoin L a b := by
      rw [hj]
      exact ha c _ hcm hspec.1 (hl _ hspec.1 hspec.2.1 hspec.2.2.1) (hspec.2.2.2 c hcm hac hbc)
    exact ⟨hceq, (th15 ha _).mpr ⟨c, hcm, (th8 ham hbm).2.mpr ⟨hac, hbc⟩,
      fun d hd hdub => hl d hd ((th8 ham hbm).2.mp hdub).1 ((th8 ham hbm).2.mp hdub).2⟩⟩

/-- Mizar `YELLOW_0:19` (`Th19`): characterization of `c = a "/" b ∧ ex_inf_of {a, b}, L`. -/
theorem th19 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) {a b c : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) :
    (c = LATTICE3.posetMeet L a b ∧ exInfOf (TARSKI.upair a b) L) ↔
      (ORDERS_2.le L c a ∧ ORDERS_2.le L c b ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L d a → ORDERS_2.le L d b → ORDERS_2.le L d c) := by
  constructor
  · rintro ⟨rfl, hex⟩
    rcases (th16 ha _).mp hex with ⟨z, hz, hlb, hg⟩
    have h1 := (th8 ham hbm).1.mp hlb
    have hex' : ∃ z', z' ∈ L.carrier ∧ ORDERS_2.le L z' a ∧ ORDERS_2.le L z' b ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L d a → ORDERS_2.le L d b → ORDERS_2.le L d z' :=
      ⟨z, hz, h1.1, h1.2, fun d hd hda hdb => hg d hd ((th8 ham hbm).1.mpr ⟨hda, hdb⟩)⟩
    have hm : LATTICE3.posetMeet L a b = Classical.choose hex' := by
      unfold LATTICE3.posetMeet; rw [dite_eq_left hex']
    rw [hm]; exact (Classical.choose_spec hex').2
  · rintro ⟨hca, hcb, hg⟩
    have hex' : ∃ z', z' ∈ L.carrier ∧ ORDERS_2.le L z' a ∧ ORDERS_2.le L z' b ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L d a → ORDERS_2.le L d b → ORDERS_2.le L d z' :=
      ⟨c, hcm, hca, hcb, hg⟩
    have hspec := Classical.choose_spec hex'
    have hm : LATTICE3.posetMeet L a b = Classical.choose hex' := by
      unfold LATTICE3.posetMeet; rw [dite_eq_left hex']
    have hceq : c = LATTICE3.posetMeet L a b := by
      rw [hm]
      exact ha c _ hcm hspec.1 (hspec.2.2.2 c hcm hca hcb) (hg _ hspec.1 hspec.2.1 hspec.2.2.1)
    exact ⟨hceq, (th16 ha _).mpr ⟨c, hcm, (th8 ham hbm).1.mpr ⟨hca, hcb⟩,
      fun d hd hdlb => hg d hd ((th8 ham hbm).1.mp hdlb).1 ((th8 ham hbm).1.mp hdlb).2⟩⟩

/-- Mizar `YELLOW_0:20` (`Th20`): `L is with_suprema ↔ ∀ a b ∈ L, ex_sup_of {a, b}, L` (for non-empty antisymmetric `L`). -/
theorem th20 {L : RelStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (ha : ORDERS_2.isAntisymmetric L) :
    LATTICE3.withSuprema L ↔
      ∀ a b, a ∈ L.carrier → b ∈ L.carrier → exSupOf (TARSKI.upair a b) L := by
  constructor
  · intro hS a b ham hbm
    rcases hS.2 a b ham hbm with ⟨z, hz, haz, hbz, hl⟩
    exact ((th18 ha ham hbm hz).mpr ⟨haz, hbz, hl⟩).2
  · intro hall
    refine ⟨hne, fun a b ham hbm => ?_⟩
    rcases (th15 ha _).mp (hall a b ham hbm) with ⟨z, hz, hub, hl⟩
    have h1 := (th8 ham hbm).2.mp hub
    exact ⟨z, hz, h1.1, h1.2, fun d hd had hbd => hl d hd ((th8 ham hbm).2.mpr ⟨had, hbd⟩)⟩

/-- Mizar `YELLOW_0:21` (`Th21`): `L is with_infima ↔ ∀ a b ∈ L, ex_inf_of {a, b}, L` (for non-empty antisymmetric `L`). -/
theorem th21 {L : RelStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (ha : ORDERS_2.isAntisymmetric L) :
    LATTICE3.withInfima L ↔
      ∀ a b, a ∈ L.carrier → b ∈ L.carrier → exInfOf (TARSKI.upair a b) L := by
  constructor
  · intro hI a b ham hbm
    rcases hI.2 a b ham hbm with ⟨z, hz, hza, hzb, hg⟩
    exact ((th19 ha ham hbm hz).mpr ⟨hza, hzb, hg⟩).2
  · intro hall
    refine ⟨hne, fun a b ham hbm => ?_⟩
    rcases (th16 ha _).mp (hall a b ham hbm) with ⟨z, hz, hlb, hg⟩
    have h1 := (th8 ham hbm).1.mp hlb
    exact ⟨z, hz, h1.1, h1.2, fun d hd hda hdb => hg d hd ((th8 ham hbm).1.mpr ⟨hda, hdb⟩)⟩

/-- Mizar `YELLOW_0:22` (`Th22`): characterization of `c = a "/" b` in an antisymmetric `with_suprema RelStr`. -/
theorem th22 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L)
    {a b c : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) :
    c = LATTICE3.posetJoin L a b ↔
      ORDERS_2.le L a c ∧ ORDERS_2.le L b c ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L a d → ORDERS_2.le L b d → ORDERS_2.le L c d :=
  ⟨fun h => (th18 ha ham hbm hcm).mp ⟨h, ((th20 hS.1 ha).mp hS) a b ham hbm⟩,
   fun h => ((th18 ha ham hbm hcm).mpr h).1⟩

/-- Mizar `YELLOW_0:23` (`Th23`): characterization of `c = a "/" b` in an antisymmetric `with_infima RelStr`. -/
theorem th23 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {a b c : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) (hcm : c ∈ L.carrier) :
    c = LATTICE3.posetMeet L a b ↔
      ORDERS_2.le L c a ∧ ORDERS_2.le L c b ∧
        ∀ d, d ∈ L.carrier → ORDERS_2.le L d a → ORDERS_2.le L d b → ORDERS_2.le L d c :=
  ⟨fun h => (th19 ha ham hbm hcm).mp ⟨h, ((th21 hI.1 ha).mp hI) a b ham hbm⟩,
   fun h => ((th19 ha ham hbm hcm).mpr h).1⟩

/-- Mizar `YELLOW_0:24`: `a = a "/" b ↔ b ≤ a`. -/
theorem th24 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hr : ORDERS_2.isReflexive L)
    (hS : LATTICE3.withSuprema L) {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    a = LATTICE3.posetJoin L a b ↔ ORDERS_2.le L b a :=
  ⟨fun h => ((th22 ha hS ham hbm ham).mp h).2.1,
   fun hba => (th22 ha hS ham hbm ham).mpr ⟨hr a ham, hba, fun _ _ had _ => had⟩⟩

/-- Mizar `YELLOW_0:25`: `a = a "/" b ↔ a ≤ b`. -/
theorem th25 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hr : ORDERS_2.isReflexive L)
    (hI : LATTICE3.withInfima L) {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    a = LATTICE3.posetMeet L a b ↔ ORDERS_2.le L a b :=
  ⟨fun h => ((th23 ha hI ham hbm ham).mp h).2.1,
   fun hab => (th23 ha hI ham hbm ham).mpr ⟨hr a ham, hab, fun _ _ hda _ => hda⟩⟩

/-- Mizar `YELLOW_0:def 9`: `"/"(X, L)` (supremum of `X` in `L`). -/
noncomputable def sup (X : TarskiSet.{u}) (L : RelStr.{u}) : TarskiSet.{u} :=
  if h : exSupOf X L then Classical.choose h else (∅ : TarskiSet.{u})

theorem def9 {X : TarskiSet.{u}} {L : RelStr.{u}} (h : exSupOf X L) :
    sup X L ∈ L.carrier ∧ LATTICE3.isSetLEThan L X (sup X L) ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isSetLEThan L X a → ORDERS_2.le L (sup X L) a) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isSetLEThan L X c →
      (∀ a, a ∈ L.carrier → LATTICE3.isSetLEThan L X a → ORDERS_2.le L c a) → c = sup X L := by
  unfold sup; rw [dite_eq_left h]; exact Classical.choose_spec h

/-- Mizar `YELLOW_0:def 10`: `"/"(X, L)` (infimum of `X` in `L`). -/
noncomputable def inf (X : TarskiSet.{u}) (L : RelStr.{u}) : TarskiSet.{u} :=
  if h : exInfOf X L then Classical.choose h else (∅ : TarskiSet.{u})

theorem def10 {X : TarskiSet.{u}} {L : RelStr.{u}} (h : exInfOf X L) :
    inf X L ∈ L.carrier ∧ LATTICE3.isLEThan L (inf X L) X ∧
    (∀ a, a ∈ L.carrier → LATTICE3.isLEThan L a X → ORDERS_2.le L a (inf X L)) ∧
    ∀ c, c ∈ L.carrier → LATTICE3.isLEThan L c X →
      (∀ a, a ∈ L.carrier → LATTICE3.isLEThan L a X → ORDERS_2.le L a c) → c = inf X L := by
  unfold inf; rw [dite_eq_left h]; exact Classical.choose_spec h

/-- Mizar `YELLOW_0:26`: equality of `RelStr` preserves `sup`. -/
theorem th26 {L1 L2 : RelStr.{u}} (hL : L1 = L2) (X : TarskiSet.{u}) (_h : exSupOf X L1) :
    sup X L1 = sup X L2 := hL ▸ rfl

/-- Mizar `YELLOW_0:27`: equality of `RelStr` preserves `inf`. -/
theorem th27 {L1 L2 : RelStr.{u}} (hL : L1 = L2) (X : TarskiSet.{u}) (_h : exInfOf X L1) :
    inf X L1 = inf X L2 := hL ▸ rfl

/-- Mizar `YELLOW_0:28`: in a complete Poset `L`, `sup X L = Sup X (latt L)` and `inf X L = Inf X (latt L)`. -/
theorem th28 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hc : LATTICE3.isCompletePoset L) (X : TarskiSet.{u}) :
    let hSI := LATTICE3.th12 hc
    sup X L = LATTICE3.Sup X (LATTICE3.latt hSI.1 hSI.2) ∧
    inf X L = LATTICE3.Inf X (LATTICE3.latt hSI.1 hSI.2) := by
  intro hSI
  have h19 := LATTICE3.th19 ⟨hr, ht, ha⟩ hSI.1 hSI.2
  have hCL := LATTICE3.latt_isComplete ⟨hr, ht, ha⟩ hc
  have hLat := h19.1
  have hLP := h19.2
  have hS := LATTICE3.Sup_spec hCL X
  have hI := LATTICE3.Sup_spec hCL (AXIOMS.sep (LATTICE3.latt hSI.1 hSI.2).carrier
    (fun p => LATTICE3.isLessThan (LATTICE3.latt hSI.1 hSI.2) p X))
  have ha' : ORDERS_2.isAntisymmetric (LATTICE3.LattPOSet (LATTICE3.latt hSI.1 hSI.2)) :=
    (LATTICE3.LattPOSet_isPoset hLat).2.2
  have hexS : exSupOf X (LATTICE3.LattPOSet (LATTICE3.latt hSI.1 hSI.2)) := (th15 ha' X).mpr
    ⟨LATTICE3.Sup X (LATTICE3.latt hSI.1 hSI.2), hS.1,
      fun b hb hbX => (LATTICE3.th7 hb hS.1).mp (hS.2.1 b hb hbX),
      fun r hr' hrub => (LATTICE3.th7 hS.1 hr').mp
        (hS.2.2 r hr' (fun b hb hbX => (LATTICE3.th7 hb hr').mpr (hrub b hb hbX)))⟩
  have hexI : exInfOf X (LATTICE3.LattPOSet (LATTICE3.latt hSI.1 hSI.2)) := (th16 ha' X).mpr
    ⟨LATTICE3.Inf X (LATTICE3.latt hSI.1 hSI.2), hI.1,
      fun b hb hbX => (LATTICE3.th7 hI.1 hb).mp
        (hI.2.2 b hb (fun q _ hqLB => ((AXIOMS.sep_iff _ _ q).mp hqLB).2 b hb hbX)),
      fun r hr' hrlb => (LATTICE3.th7 hr' hI.1).mp
        (hI.2.1 r hr' ((AXIOMS.sep_iff _ _ r).mpr ⟨hr', fun b hb hbX => (LATTICE3.th7 hr' hb).mpr (hrlb b hb hbX)⟩))⟩
  constructor
  · exact (congrArg (sup X) hLP).trans ((def9 hexS).2.2.2 (LATTICE3.Sup X (LATTICE3.latt hSI.1 hSI.2)) hS.1
      (fun b hb hbX => (LATTICE3.th7 hb hS.1).mp (hS.2.1 b hb hbX))
      (fun r hr' hrub => (LATTICE3.th7 hS.1 hr').mp
        (hS.2.2 r hr' (fun b hb hbX => (LATTICE3.th7 hb hr').mpr (hrub b hb hbX))))).symm
  · exact (congrArg (inf X) hLP).trans ((def10 hexI).2.2.2 (LATTICE3.Inf X (LATTICE3.latt hSI.1 hSI.2)) hI.1
      (fun b hb hbX => (LATTICE3.th7 hI.1 hb).mp
        (hI.2.2 b hb (fun q _ hqLB => ((AXIOMS.sep_iff _ _ q).mp hqLB).2 b hb hbX)))
      (fun r hr' hrlb => (LATTICE3.th7 hr' hI.1).mp
        (hI.2.1 r hr' ((AXIOMS.sep_iff _ _ r).mpr ⟨hr', fun b hb hbX => (LATTICE3.th7 hr' hb).mpr (hrlb b hb hbX)⟩)))).symm

/-- Mizar `YELLOW_0:29`: in a complete Lattice `L`, `Sup X L = sup X (LattPOSet L)` and `Inf X L = inf X (LattPOSet L)`. -/
theorem th29 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (X : TarskiSet.{u}) :
    LATTICE3.Sup X L = sup X (LATTICE3.LattPOSet L) ∧
    LATTICE3.Inf X L = inf X (LATTICE3.LattPOSet L) := by
  have ha : ORDERS_2.isAntisymmetric (LATTICE3.LattPOSet L) :=
    (LATTICE3.LattPOSet_isPoset hL).2.2
  have hS := LATTICE3.Sup_spec hC X
  have hexS : exSupOf X (LATTICE3.LattPOSet L) := (th15 ha X).mpr
    ⟨LATTICE3.Sup X L, hS.1,
      fun b hb hbX => (LATTICE3.th7 hb hS.1).mp (hS.2.1 b hb hbX),
      fun r hr hrub => (LATTICE3.th7 hS.1 hr).mp
        (hS.2.2 r hr (fun b hb hbX => (LATTICE3.th7 hb hr).mpr (hrub b hb hbX)))⟩
  have hI := LATTICE3.Sup_spec hC (AXIOMS.sep L.carrier (fun p => LATTICE3.isLessThan L p X))
  have hexI : exInfOf X (LATTICE3.LattPOSet L) := (th16 ha X).mpr
    ⟨LATTICE3.Inf X L, hI.1,
      fun b hb hbX => (LATTICE3.th7 hI.1 hb).mp
        (hI.2.2 b hb (fun q _ hqLB => ((AXIOMS.sep_iff _ _ q).mp hqLB).2 b hb hbX)),
      fun r hr hrlb => (LATTICE3.th7 hr hI.1).mp
        (hI.2.1 r hr ((AXIOMS.sep_iff _ _ r).mpr ⟨hr, fun b hb hbX => (LATTICE3.th7 hr hb).mpr (hrlb b hb hbX)⟩))⟩
  constructor
  · exact (def9 hexS).2.2.2 (LATTICE3.Sup X L) hS.1
      (fun b hb hbX => (LATTICE3.th7 hb hS.1).mp (hS.2.1 b hb hbX))
      (fun r hr hrub => (LATTICE3.th7 hS.1 hr).mp
        (hS.2.2 r hr (fun b hb hbX => (LATTICE3.th7 hb hr).mpr (hrub b hb hbX))))
  · exact (def10 hexI).2.2.2 (LATTICE3.Inf X L) hI.1
      (fun b hb hbX => (LATTICE3.th7 hI.1 hb).mp
        (hI.2.2 b hb (fun q _ hqLB => ((AXIOMS.sep_iff _ _ q).mp hqLB).2 b hb hbX)))
      (fun r hr hrlb => (LATTICE3.th7 hr hI.1).mp
        (hI.2.1 r hr ((AXIOMS.sep_iff _ _ r).mpr ⟨hr, fun b hb hbX => (LATTICE3.th7 hr hb).mpr (hrlb b hb hbX)⟩)))

/-- Mizar `YELLOW_0:30` (`Th30`): characterization of `a = sup X L ∧ ex_sup_of X, L`. -/
theorem th30 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) {a : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (X : TarskiSet.{u}) :
    (a = sup X L ∧ exSupOf X L) ↔
      (LATTICE3.isSetLEThan L X a ∧
        ∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L a b) :=
  ⟨fun ⟨heq, hex⟩ => ⟨heq ▸ (def9 hex).2.1, heq ▸ (def9 hex).2.2.1⟩,
   fun ⟨hub, hl⟩ =>
     have hex : exSupOf X L := (th15 ha X).mpr ⟨a, ham, hub, hl⟩
     ⟨(def9 hex).2.2.2 a ham hub hl, hex⟩⟩

/-- Mizar `YELLOW_0:31` (`Th31`): characterization of `a = inf X L ∧ ex_inf_of X, L`. -/
theorem th31 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) {a : TarskiSet.{u}}
    (ham : a ∈ L.carrier) (X : TarskiSet.{u}) :
    (a = inf X L ∧ exInfOf X L) ↔
      (LATTICE3.isLEThan L a X ∧
        ∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b a) :=
  ⟨fun ⟨heq, hex⟩ => ⟨heq ▸ (def10 hex).2.1, heq ▸ (def10 hex).2.2.1⟩,
   fun ⟨hlb, hg⟩ =>
     have hex : exInfOf X L := (th16 ha X).mpr ⟨a, ham, hlb, hg⟩
     ⟨(def10 hex).2.2.2 a ham hlb hg, hex⟩⟩

/-- Mizar `YELLOW_0:32`: characterization of `a = sup X L` in a complete antisymmetric `RelStr`. -/
theorem th32 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    {a : TarskiSet.{u}} (ham : a ∈ L.carrier) (X : TarskiSet.{u}) :
    a = sup X L ↔ LATTICE3.isSetLEThan L X a ∧
      ∀ b, b ∈ L.carrier → LATTICE3.isSetLEThan L X b → ORDERS_2.le L a b :=
  ⟨fun h => (th30 ha ham X).mp ⟨h, (th17 hc ha X).1⟩,
   fun h => ((th30 ha ham X).mpr h).1⟩

/-- Mizar `YELLOW_0:33`: characterization of `a = inf X L` in a complete antisymmetric `RelStr`. -/
theorem th33 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L)
    {a : TarskiSet.{u}} (ham : a ∈ L.carrier) (X : TarskiSet.{u}) :
    a = inf X L ↔ LATTICE3.isLEThan L a X ∧
      ∀ b, b ∈ L.carrier → LATTICE3.isLEThan L b X → ORDERS_2.le L b a :=
  ⟨fun h => (th31 ha ham X).mp ⟨h, (th17 hc ha X).2⟩,
   fun h => ((th31 ha ham X).mpr h).1⟩

/-- Mizar `YELLOW_0:34` (`Th34`): `X ⊆ Y → sup X L ≤ sup Y L`. -/
theorem th34 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hXY : X ⊆ Y)
    (hX : exSupOf X L) (hY : exSupOf Y L) :
    ORDERS_2.le L (sup X L) (sup Y L) :=
  (def9 hX).2.2.1 _ (def9 hY).1 ((th9 hXY _).2 (def9 hY).2.1)

/-- Mizar `YELLOW_0:35` (`Th35`): `X ⊆ Y → inf Y L ≤ inf X L`. -/
theorem th35 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hXY : X ⊆ Y)
    (hX : exInfOf X L) (hY : exInfOf Y L) :
    ORDERS_2.le L (inf Y L) (inf X L) :=
  (def10 hX).2.2.1 _ (def10 hY).1 ((th9 hXY _).1 (def10 hY).2.1)

/-- Mizar `YELLOW_0:36`: `sup (X ∪ Y) L = sup X L "/" sup Y L`. -/
theorem th36 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    {X Y : TarskiSet.{u}} (hX : exSupOf X L) (hY : exSupOf Y L) (hU : exSupOf (X ∪ Y) L) :
    sup (X ∪ Y) L = LATTICE3.posetJoin L (sup X L) (sup Y L) := by
  have hdX := def9 hX; have hdY := def9 hY; have hdU := def9 hU
  exact ((th18 ha hdX.1 hdY.1 hdU.1).mpr
    ⟨th34 XBOOLE_1.th7 hX hU, th34 (XBOOLE_0.union_comm Y X ▸ XBOOLE_1.th7) hY hU,
      fun d hd hXd hYd => hdU.2.2.1 d hd ((th10 L X Y d).2
        ⟨th11 ht X hdX.1 hd hdX.2.1 hXd, th11 ht Y hdY.1 hd hdY.2.1 hYd⟩)⟩).1

/-- Mizar `YELLOW_0:37`: `inf (X ∪ Y) L = inf X L "/" inf Y L`. -/
theorem th37 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    {X Y : TarskiSet.{u}} (hX : exInfOf X L) (hY : exInfOf Y L) (hU : exInfOf (X ∪ Y) L) :
    inf (X ∪ Y) L = LATTICE3.posetMeet L (inf X L) (inf Y L) := by
  have hdX := def10 hX; have hdY := def10 hY; have hdU := def10 hU
  exact ((th19 ha hdX.1 hdY.1 hdU.1).mpr
    ⟨th35 XBOOLE_1.th7 hX hU, th35 (XBOOLE_0.union_comm Y X ▸ XBOOLE_1.th7) hY hU,
      fun d hd hdX' hdY' => hdU.2.2.1 d hd ((th10 L X Y d).1
        ⟨th12 ht X hdX.1 hd hdX.2.1 hdX', th12 ht Y hdY.1 hd hdY.2.1 hdY'⟩)⟩).1

/-- Mizar `YELLOW_0:38` (`Th38`): in a reflexive antisymmetric `RelStr`, singletons have sup and inf. -/
theorem th38 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {a : TarskiSet.{u}} (ham : a ∈ L.carrier) :
    exSupOf (TARSKI.singleton a) L ∧ exInfOf (TARSKI.singleton a) L :=
  ⟨(th15 ha _).mpr ⟨a, ham, (th7 ham).2.mpr (hr a ham), fun _ _ hb => (th7 ham).2.mp hb⟩,
   (th16 ha _).mpr ⟨a, ham, (th7 ham).1.mpr (hr a ham), fun _ _ hb => (th7 ham).1.mp hb⟩⟩

/-- Mizar `YELLOW_0:39`: `sup {a} L = a ∧ inf {a} L = a`. -/
theorem th39 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    {a : TarskiSet.{u}} (ham : a ∈ L.carrier) :
    sup (TARSKI.singleton a) L = a ∧ inf (TARSKI.singleton a) L = a :=
  ⟨((th30 ha ham _).mpr ⟨(th7 ham).2.mpr (hr a ham), fun _ _ hb => (th7 ham).2.mp hb⟩).1.symm,
   ((th31 ha ham _).mpr ⟨(th7 ham).1.mpr (hr a ham), fun _ _ hb => (th7 ham).1.mp hb⟩).1.symm⟩

/-- Mizar `YELLOW_0:40` (`Th40`): `inf {a, b} L = a "/" b`. -/
theorem th40 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    inf (TARSKI.upair a b) L = LATTICE3.posetMeet L a b := by
  have hs := LATTICE3.posetMeet_spec hI ham hbm
  exact ((th31 ha hs.1 _).mpr ⟨(th8 ham hbm).1.mpr ⟨hs.2.1, hs.2.2.1⟩,
    fun d hd hdlb => hs.2.2.2 d hd ((th8 ham hbm).1.mp hdlb).1 ((th8 ham hbm).1.mp hdlb).2⟩).1.symm

/-- Mizar `YELLOW_0:41` (`Th41`): `sup {a, b} L = a "/" b`. -/
theorem th41 {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L)
    {a b : TarskiSet.{u}} (ham : a ∈ L.carrier) (hbm : b ∈ L.carrier) :
    sup (TARSKI.upair a b) L = LATTICE3.posetJoin L a b := by
  have hs := LATTICE3.posetJoin_spec hS ham hbm
  exact ((th30 ha hs.1 _).mpr ⟨(th8 ham hbm).2.mpr ⟨hs.2.1, hs.2.2.1⟩,
    fun d hd hdub => hs.2.2.2 d hd ((th8 ham hbm).2.mp hdub).1 ((th8 ham hbm).2.mp hdub).2⟩).1.symm

/-- Mizar `YELLOW_0:42` (`Th42`): lower-bounded antisymmetric `RelStr` has `sup ∅` and `inf L.carrier`. -/
theorem th42 {L : RelStr.{u}} (hlb : isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    exSupOf (∅ : TarskiSet.{u}) L ∧ exInfOf L.carrier L := by
  rcases hlb with ⟨bot, hbot, hbot_le⟩
  exact ⟨(th15 ha _).mpr ⟨bot, hbot, (th6 L bot).1, fun b hb _ => hbot_le b hb hb⟩,
         (th16 ha _).mpr ⟨bot, hbot, hbot_le, fun b _ hble => hble bot hbot hbot⟩⟩

/-- Mizar `YELLOW_0:43` (`Th43`): upper-bounded antisymmetric `RelStr` has `inf ∅` and `sup L.carrier`. -/
theorem th43 {L : RelStr.{u}} (hub : isUpperBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    exInfOf (∅ : TarskiSet.{u}) L ∧ exSupOf L.carrier L := by
  rcases hub with ⟨top, htop, htop_ge⟩
  exact ⟨(th16 ha _).mpr ⟨top, htop, (th6 L top).2, fun b hb _ => htop_ge b hb hb⟩,
         (th15 ha _).mpr ⟨top, htop, htop_ge, fun b _ hbge => hbge top htop htop⟩⟩

/-- Mizar `YELLOW_0:def 11`: `Bottom L = sup ∅ L`. -/
noncomputable def Bottom (L : RelStr.{u}) : TarskiSet.{u} := sup (∅ : TarskiSet.{u}) L

/-- Mizar `YELLOW_0:def 12`: `Top L = inf ∅ L`. -/
noncomputable def Top (L : RelStr.{u}) : TarskiSet.{u} := inf (∅ : TarskiSet.{u}) L

/-- Mizar `YELLOW_0:44`: `Bottom L ≤ x` for all `x ∈ L.carrier`. -/
theorem th44 {L : RelStr.{u}} (hlb : isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) : ORDERS_2.le L (Bottom L) x :=
  (def9 (th42 hlb ha).1).2.2.1 x hx (th6 L x).1

/-- Mizar `YELLOW_0:45`: `x ≤ Top L` for all `x ∈ L.carrier`. -/
theorem th45 {L : RelStr.{u}} (hub : isUpperBounded L) (ha : ORDERS_2.isAntisymmetric L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) : ORDERS_2.le L x (Top L) :=
  (def10 (th43 hub ha).1).2.2.1 x hx (th6 L x).2

/-- Mizar `YELLOW_0:46` (`Th46`): sets with identical upper bounds have the same `ex_sup_of`. -/
theorem th46 {L : RelStr.{u}} {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ L.carrier → (LATTICE3.isSetLEThan L X x ↔ LATTICE3.isSetLEThan L Y x))
    (hX : exSupOf X L) : exSupOf Y L := by
  rcases hX with ⟨a, ham, hub, hl, hu⟩
  exact ⟨a, ham, (h a ham).mp hub, fun b hb hYb => hl b hb ((h b hb).mpr hYb),
    fun c hc hYc hcl => hu c hc ((h c hc).mpr hYc) (fun b hb hXb => hcl b hb ((h b hb).mp hXb))⟩

/-- Mizar `YELLOW_0:47` (`Th47`): sets with identical upper bounds have the same `sup`. -/
theorem th47 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hX : exSupOf X L)
    (h : ∀ x, x ∈ L.carrier → (LATTICE3.isSetLEThan L X x ↔ LATTICE3.isSetLEThan L Y x)) :
    sup X L = sup Y L := by
  have hY : exSupOf Y L := th46 h hX
  have hdX := def9 hX
  exact (def9 hY).2.2.2 (sup X L) hdX.1 ((h _ hdX.1).mp hdX.2.1)
    (fun b hb hYb => hdX.2.2.1 b hb ((h b hb).mpr hYb))

/-- Mizar `YELLOW_0:48` (`Th48`): sets with identical lower bounds have the same `ex_inf_of`. -/
theorem th48 {L : RelStr.{u}} {X Y : TarskiSet.{u}}
    (h : ∀ x, x ∈ L.carrier → (LATTICE3.isLEThan L x X ↔ LATTICE3.isLEThan L x Y))
    (hX : exInfOf X L) : exInfOf Y L := by
  rcases hX with ⟨a, ham, hlb, hg, hu⟩
  exact ⟨a, ham, (h a ham).mp hlb, fun b hb hYb => hg b hb ((h b hb).mpr hYb),
    fun c hc hYc hcg => hu c hc ((h c hc).mpr hYc) (fun b hb hXb => hcg b hb ((h b hb).mp hXb))⟩

/-- Mizar `YELLOW_0:49` (`Th49`): sets with identical lower bounds have the same `inf`. -/
theorem th49 {L : RelStr.{u}} {X Y : TarskiSet.{u}} (hX : exInfOf X L)
    (h : ∀ x, x ∈ L.carrier → (LATTICE3.isLEThan L x X ↔ LATTICE3.isLEThan L x Y)) :
    inf X L = inf Y L := by
  have hY : exInfOf Y L := th48 h hX
  have hdX := def10 hX
  exact (def10 hY).2.2.2 (inf X L) hdX.1 ((h _ hdX.1).mp hdX.2.1)
    (fun b hb hYb => hdX.2.2.1 b hb ((h b hb).mpr hYb))

/-- Mizar `YELLOW_0:50` (`Th50`): `ex_sup_of X, L ↔ ex_sup_of X ∩ L.carrier, L` (and for `inf`). -/
theorem th50 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    (exSupOf X L ↔ exSupOf (X ∩ L.carrier) L) ∧
    (exInfOf X L ↔ exInfOf (X ∩ L.carrier) L) :=
  ⟨⟨th46 (fun x _ => (th5 L X x).1), th46 (fun x _ => (th5 L X x).1.symm)⟩,
   ⟨th48 (fun x _ => (th5 L X x).2), th48 (fun x _ => (th5 L X x).2.symm)⟩⟩

/-- Mizar `YELLOW_0:51`: `sup X L = sup (X ∩ L.carrier) L`. -/
theorem th51 {L : RelStr.{u}} {X : TarskiSet.{u}}
    (h : exSupOf X L ∨ exSupOf (X ∩ L.carrier) L) :
    sup X L = sup (X ∩ L.carrier) L :=
  th47 (h.elim id (th50 L X).1.mpr) (fun x _ => (th5 L X x).1)

/-- Mizar `YELLOW_0:52`: `inf X L = inf (X ∩ L.carrier) L`. -/
theorem th52 {L : RelStr.{u}} {X : TarskiSet.{u}}
    (h : exInfOf X L ∨ exInfOf (X ∩ L.carrier) L) :
    inf X L = inf (X ∩ L.carrier) L :=
  th49 (h.elim id (th50 L X).2.mpr) (fun x _ => (th5 L X x).2)

/-- Mizar `YELLOW_0:53`: if every subset of `L` has a supremum, then `L` is complete. -/
theorem th53 {L : RelStr.{u}} (h : ∀ X, X ⊆ L.carrier → exSupOf X L) :
    LATTICE3.isCompletePoset L := fun X => by
  have hex := (th50 L X).1.mpr (h (X ∩ L.carrier) (XBOOLE_0.inter_comm X L.carrier ▸ XBOOLE_1.th17))
  rcases hex with ⟨a, ham, hub, hl, _⟩
  exact ⟨a, ham, hub, hl⟩

/-- Mizar `YELLOW_0:54`: a non-empty Poset has suprema iff every finite non-empty subset has a supremum. -/
theorem th54 {L : RelStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L) :
    LATTICE3.withSuprema L ↔
      ∀ X, FINSET_1.isFinite X → X ≠ (∅ : TarskiSet.{u}) → X ⊆ L.carrier → exSupOf X L := by
  constructor
  · intro hS X hfin hXne hXsub
    exact FINSET_1.sch_Finite (A := X) (fun B => B ≠ ∅ → B ⊆ L.carrier → exSupOf B L) hfin
      (fun h0 _ => (h0 rfl).elim)
      (fun x B _ _ hih _ hBUsub => by
        have hxL : x ∈ L.carrier := hBUsub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        have hBsub : B ⊆ L.carrier := fun y hy => hBUsub y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
        by_cases hB0 : B = (∅ : TarskiSet.{u})
        · have hU : B ∪ TARSKI.singleton x = TARSKI.singleton x := by rw [hB0]; exact TARSKI.extensionality fun z => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h0 => (not_mem_empty _ h0).elim) id, Or.inr⟩
          rw [hU]
          exact (th38 hr ha hxL).1
        · have hBsup := hih hB0 hBsub
          have hBd := def9 hBsup
          have hj := LATTICE3.posetJoin_spec hS hBd.1 hxL
          refine (th15 ha _).mpr ⟨LATTICE3.posetJoin L (sup B L) x, hj.1,
            (th10 L B (TARSKI.singleton x) _).2
              ⟨th11 ht B hBd.1 hj.1 hBd.2.1 hj.2.1, (th7 hxL).2.mpr hj.2.2.1⟩,
            fun b hb hbub => hj.2.2.2 b hb
              (hBd.2.2.1 b hb ((th9 XBOOLE_1.th7 b).2 hbub))
              ((th7 hxL).2.mp ((th9 (XBOOLE_0.union_comm _ B ▸ XBOOLE_1.th7) b).2 hbub))⟩)
      hXne hXsub
  · intro hall
    refine (th20 hne ha).mpr fun a b ham hbm => hall (TARSKI.upair a b)
      (FINSET_1.upair_isFinite a b)
      (fun h0 => by
        have hm : a ∈ TARSKI.upair a b := (TARSKI.def2 a b a).mpr (Or.inl rfl)
        rw [h0] at hm; exact not_mem_empty _ hm)
      (fun x hx => (TARSKI.def2 a b x).mp hx |>.elim (· ▸ ham) (· ▸ hbm))

/-- Mizar `YELLOW_0:55`: a non-empty Poset has infima iff every finite non-empty subset has an infimum. -/
theorem th55 {L : RelStr.{u}} (hne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L) :
    LATTICE3.withInfima L ↔
      ∀ X, FINSET_1.isFinite X → X ≠ (∅ : TarskiSet.{u}) → X ⊆ L.carrier → exInfOf X L := by
  constructor
  · intro hI X hfin hXne hXsub
    exact FINSET_1.sch_Finite (A := X) (fun B => B ≠ ∅ → B ⊆ L.carrier → exInfOf B L) hfin
      (fun h0 _ => (h0 rfl).elim)
      (fun x B _ _ hih _ hBUsub => by
        have hxL : x ∈ L.carrier := hBUsub x ((XBOOLE_0.def3 _ _ x).mpr (Or.inr ((TARSKI.def1 x x).mpr rfl)))
        have hBsub : B ⊆ L.carrier := fun y hy => hBUsub y ((XBOOLE_0.def3 _ _ y).mpr (Or.inl hy))
        by_cases hB0 : B = (∅ : TarskiSet.{u})
        · have hU : B ∪ TARSKI.singleton x = TARSKI.singleton x := by rw [hB0]; exact TARSKI.extensionality fun z => by rw [XBOOLE_0.def3]; exact ⟨fun h => h.elim (fun h0 => (not_mem_empty _ h0).elim) id, Or.inr⟩
          rw [hU]
          exact (th38 hr ha hxL).2
        · have hBinf := hih hB0 hBsub
          have hBd := def10 hBinf
          have hm := LATTICE3.posetMeet_spec hI hBd.1 hxL
          refine (th16 ha _).mpr ⟨LATTICE3.posetMeet L (inf B L) x, hm.1,
            (th10 L B (TARSKI.singleton x) _).1
              ⟨th12 ht B hBd.1 hm.1 hBd.2.1 hm.2.1, (th7 hxL).1.mpr hm.2.2.1⟩,
            fun b hb hblb => hm.2.2.2 b hb
              (hBd.2.2.1 b hb ((th9 XBOOLE_1.th7 b).1 hblb))
              ((th7 hxL).1.mp ((th9 (XBOOLE_0.union_comm _ B ▸ XBOOLE_1.th7) b).1 hblb))⟩)
      hXne hXsub
  · intro hall
    refine (th21 hne ha).mpr fun a b ham hbm => hall (TARSKI.upair a b)
      (FINSET_1.upair_isFinite a b)
      (fun h0 => by
        have hm : a ∈ TARSKI.upair a b := (TARSKI.def2 a b a).mpr (Or.inl rfl)
        rw [h0] at hm; exact not_mem_empty _ hm)
      (fun x hx => (TARSKI.def2 a b x).mp hx |>.elim (· ▸ ham) (· ▸ hbm))

/-! ## Relational Substructures (`Def13`–`Def19`, `Th56`–`Th70`) -/

/-- Mizar `YELLOW_0:def 13`: `S is SubRelStr of L`. -/
def isSubRelStr (L S : RelStr.{u}) : Prop :=
  S.carrier ⊆ L.carrier ∧ S.InternalRel ⊆ L.InternalRel

/-- Mizar `YELLOW_0:def 14`: `S is full` (for `S : SubRelStr of L`). -/
def isFull (L S : RelStr.{u}) : Prop :=
  S.InternalRel = WELLORD1.restrict2 L.InternalRel S.carrier

/-- Mizar `YELLOW_0:def 15`: `subrelstr X` for `X ⊆ L.carrier`. -/
noncomputable def subrelstr (L : RelStr.{u}) (X : TarskiSet.{u}) : RelStr.{u} where
  carrier := X
  InternalRel := WELLORD1.restrict2 L.InternalRel X
  internalRel_rel := fun p hp => by
    unfold WELLORD1.restrict2 at hp
    exact ((XBOOLE_0.def4 _ _ p).mp hp).2

/-- Mizar `YELLOW_0:56` (`Th56`): `subrelstr X` is a full `SubRelStr of L`. -/
theorem th56 {L : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    isSubRelStr L (subrelstr L X) ∧ isFull L (subrelstr L X) :=
  ⟨⟨hX, fun p hp => ((XBOOLE_0.def4 _ _ p).mp hp).1⟩, rfl⟩

/-- Mizar `YELLOW_0:57` (`Th57`): full `SubRelStr`s with equal carrier are equal. -/
theorem th57 {L S1 S2 : RelStr.{u}} (hf1 : isFull L S1) (hf2 : isFull L S2)
    (hc : S1.carrier = S2.carrier) : S1 = S2 :=
  relStr_eq hc (hf1.trans ((congrArg (WELLORD1.restrict2 L.InternalRel) hc).trans hf2.symm))

/-- Specification of `YELLOW_0:def 15` (`subrelstr X`). -/
theorem def15 {L : RelStr.{u}} {X : TarskiSet.{u}} (hX : X ⊆ L.carrier) :
    isSubRelStr L (subrelstr L X) ∧ isFull L (subrelstr L X) ∧ (subrelstr L X).carrier = X :=
  ⟨(th56 hX).1, (th56 hX).2, rfl⟩

/-- Mizar `YELLOW_0:58` (`Th58`): every element of a `SubRelStr` is an element of `L`. -/
theorem th58 {L S : RelStr.{u}} (hS : isSubRelStr L S) {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    x ∈ L.carrier := hS.1 x hx

/-- Mizar `YELLOW_0:59` (`Th59`): `x ≤_S y → x ≤_L y`. -/
theorem th59 {L S : RelStr.{u}} (hS : isSubRelStr L S) {x y : TarskiSet.{u}}
    (hxy : ORDERS_2.le S x y) : ORDERS_2.le L x y :=
  hS.2 _ hxy

/-- Mizar `YELLOW_0:60` (`Th60`): in a full `SubRelStr`, `x ≤_L y ∧ x, y ∈ S → x ≤_S y`. -/
theorem th60 {L S : RelStr.{u}} (hf : isFull L S) {x y : TarskiSet.{u}}
    (hxy : ORDERS_2.le L x y) (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    ORDERS_2.le S x y := by
  change TARSKI.pair x y ∈ S.InternalRel
  rw [hf]
  exact (WELLORD1.restrict2_iff L.InternalRel S.carrier x y).mpr ⟨hxy, hx, hy⟩

/-- Cluster registrations: full `SubRelStr` inherits reflexivity, transitivity, and antisymmetry. -/
theorem full_isReflexive {L S : RelStr.{u}} (hS : isSubRelStr L S) (hf : isFull L S)
    (hr : ORDERS_2.isReflexive L) : ORDERS_2.isReflexive S := fun x hx =>
  th60 hf (hr x (hS.1 x hx)) hx hx

theorem full_isTransitive {L S : RelStr.{u}} (hS : isSubRelStr L S) (hf : isFull L S)
    (ht : ORDERS_2.isTransitive L) : ORDERS_2.isTransitive S := fun x y z hx hy hz hxy hyz =>
  th60 hf (ht x y z (hS.1 x hx) (hS.1 y hy) (hS.1 z hz) (th59 hS hxy) (th59 hS hyz)) hx hz

theorem subRelStr_isAntisymmetric {L S : RelStr.{u}} (hS : isSubRelStr L S)
    (ha : ORDERS_2.isAntisymmetric L) : ORDERS_2.isAntisymmetric S := fun x y hx hy hxy hyx =>
  ha x y (hS.1 x hx) (hS.1 y hy) (th59 hS hxy) (th59 hS hyx)

/-- Mizar `YELLOW_0:61` (`Th61`): in a full `SubRelStr`, bounds in `L` restrict to bounds in `S`. -/
theorem th61 {L S : RelStr.{u}} (hS : isSubRelStr L S) (hf : isFull L S)
    (X : TarskiSet.{u}) {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    (LATTICE3.isLEThan L x X → LATTICE3.isLEThan S x X) ∧
    (LATTICE3.isSetLEThan L X x → LATTICE3.isSetLEThan S X x) :=
  ⟨fun h b hb hbX => th60 hf (h b (hS.1 b hb) hbX) hx hb,
   fun h b hb hbX => th60 hf (h b (hS.1 b hb) hbX) hb hx⟩

/-- Mizar `YELLOW_0:62` (`Th62`): for `X ⊆ S.carrier`, bounds in `S` lift to bounds in `L`. -/
theorem th62 {L S : RelStr.{u}} (hS : isSubRelStr L S) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier)
    (x : TarskiSet.{u}) :
    (LATTICE3.isLEThan S x X → LATTICE3.isLEThan L x X) ∧
    (LATTICE3.isSetLEThan S X x → LATTICE3.isSetLEThan L X x) :=
  ⟨fun h b _ hbX => th59 hS (h b (hX b hbX) hbX),
   fun h b _ hbX => th59 hS (h b (hX b hbX) hbX)⟩

/-- Mizar `YELLOW_0:def 16`: `S is meet-inheriting`. -/
def isMeetInheriting (L S : RelStr.{u}) : Prop :=
  ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
    exInfOf (TARSKI.upair x y) L → inf (TARSKI.upair x y) L ∈ S.carrier

/-- Mizar `YELLOW_0:def 17`: `S is join-inheriting`. -/
def isJoinInheriting (L S : RelStr.{u}) : Prop :=
  ∀ x y, x ∈ S.carrier → y ∈ S.carrier →
    exSupOf (TARSKI.upair x y) L → sup (TARSKI.upair x y) L ∈ S.carrier

/-- Mizar `YELLOW_0:def 18`: `S is infs-inheriting`. -/
def isInfsInheriting (L S : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ S.carrier → exInfOf X L → inf X L ∈ S.carrier

/-- Mizar `YELLOW_0:def 19`: `S is sups-inheriting`. -/
def isSupsInheriting (L S : RelStr.{u}) : Prop :=
  ∀ X, X ⊆ S.carrier → exSupOf X L → sup X L ∈ S.carrier

/-- Cluster registrations: `infs-inheriting → meet-inheriting` and `sups-inheriting → join-inheriting`. -/
theorem infsInheriting_to_meetInheriting {L S : RelStr.{u}} (h : isInfsInheriting L S) :
    isMeetInheriting L S := fun x y hx hy hex =>
  h (TARSKI.upair x y) (fun z hz => (TARSKI.def2 x y z).mp hz |>.elim (· ▸ hx) (· ▸ hy)) hex

theorem supsInheriting_to_joinInheriting {L S : RelStr.{u}} (h : isSupsInheriting L S) :
    isJoinInheriting L S := fun x y hx hy hex =>
  h (TARSKI.upair x y) (fun z hz => (TARSKI.def2 x y z).mp hz |>.elim (· ▸ hx) (· ▸ hy)) hex

/-- Mizar `YELLOW_0:63` (`Th63`): if `inf X L ∈ S.carrier` in a full `SubRelStr` of a transitive `RelStr`,
then `ex_inf_of X, S` and `inf X S = inf X L`. -/
theorem th63 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : isSubRelStr L S) (hf : isFull L S) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier)
    (hex : exInfOf X L) (hmem : inf X L ∈ S.carrier) :
    exInfOf X S ∧ inf X S = inf X L := by
  have hd := def10 hex
  have hlbS : LATTICE3.isLEThan S (inf X L) X := (th61 hS hf X hmem).1 hd.2.1
  have hgS : ∀ b, b ∈ S.carrier → LATTICE3.isLEThan S b X → ORDERS_2.le S b (inf X L) :=
    fun b hb hblb => th60 hf (hd.2.2.1 b (hS.1 b hb) ((th62 hS hX b).1 hblb)) hb hmem
  have huS : ∀ c, c ∈ S.carrier → LATTICE3.isLEThan S c X →
      (∀ b, b ∈ S.carrier → LATTICE3.isLEThan S b X → ORDERS_2.le S b c) → c = inf X L := by
    intro c hc hclb hcg
    have hci : ORDERS_2.le L c (inf X L) := hd.2.2.1 c (hS.1 c hc) ((th62 hS hX c).1 hclb)
    have hic : ORDERS_2.le L (inf X L) c := th59 hS (hcg (inf X L) hmem hlbS)
    exact hd.2.2.2 c (hS.1 c hc) ((th62 hS hX c).1 hclb)
      (fun b hb hblb => ht b (inf X L) c hb hd.1 (hS.1 c hc) (hd.2.2.1 b hb hblb) hic)
  have hexS : exInfOf X S := ⟨inf X L, hmem, hlbS, hgS, huS⟩
  exact ⟨hexS, ((def10 hexS).2.2.2 (inf X L) hmem hlbS hgS).symm⟩

/-- Mizar `YELLOW_0:64` (`Th64`): if `sup X L ∈ S.carrier` in a full `SubRelStr` of a transitive `RelStr`,
then `ex_sup_of X, S` and `sup X S = sup X L`. -/
theorem th64 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : isSubRelStr L S) (hf : isFull L S) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier)
    (hex : exSupOf X L) (hmem : sup X L ∈ S.carrier) :
    exSupOf X S ∧ sup X S = sup X L := by
  have hd := def9 hex
  have hubS : LATTICE3.isSetLEThan S X (sup X L) := (th61 hS hf X hmem).2 hd.2.1
  have hlS : ∀ b, b ∈ S.carrier → LATTICE3.isSetLEThan S X b → ORDERS_2.le S (sup X L) b :=
    fun b hb hbub => th60 hf (hd.2.2.1 b (hS.1 b hb) ((th62 hS hX b).2 hbub)) hmem hb
  have huS : ∀ c, c ∈ S.carrier → LATTICE3.isSetLEThan S X c →
      (∀ b, b ∈ S.carrier → LATTICE3.isSetLEThan S X b → ORDERS_2.le S c b) → c = sup X L := by
    intro c hc hcub hcl
    have hcs : ORDERS_2.le L c (sup X L) := th59 hS (hcl (sup X L) hmem hubS)
    exact hd.2.2.2 c (hS.1 c hc) ((th62 hS hX c).2 hcub)
      (fun b hb hbub => ht c (sup X L) b (hS.1 c hc) hd.1 hb hcs (hd.2.2.1 b hb hbub))
  have hexS : exSupOf X S := ⟨sup X L, hmem, hubS, hlS, huS⟩
  exact ⟨hexS, ((def9 hexS).2.2.2 (sup X L) hmem hubS hlS).symm⟩

/-- Mizar `YELLOW_0:65`: binary specialization of `Th63`. -/
theorem th65 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : isSubRelStr L S) (hf : isFull L S) {x y : TarskiSet.{u}}
    (hx : x ∈ S.carrier) (hy : y ∈ S.carrier)
    (hex : exInfOf (TARSKI.upair x y) L) (hmem : inf (TARSKI.upair x y) L ∈ S.carrier) :
    exInfOf (TARSKI.upair x y) S ∧ inf (TARSKI.upair x y) S = inf (TARSKI.upair x y) L :=
  th63 ht hS hf (fun z hz => (TARSKI.def2 x y z).mp hz |>.elim (· ▸ hx) (· ▸ hy)) hex hmem

/-- Mizar `YELLOW_0:66`: binary specialization of `Th64`. -/
theorem th66 {L S : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : isSubRelStr L S) (hf : isFull L S) {x y : TarskiSet.{u}}
    (hx : x ∈ S.carrier) (hy : y ∈ S.carrier)
    (hex : exSupOf (TARSKI.upair x y) L) (hmem : sup (TARSKI.upair x y) L ∈ S.carrier) :
    exSupOf (TARSKI.upair x y) S ∧ sup (TARSKI.upair x y) S = sup (TARSKI.upair x y) L :=
  th64 ht hS hf (fun z hz => (TARSKI.def2 x y z).mp hz |>.elim (· ▸ hx) (· ▸ hy)) hex hmem

/-- Cluster registrations: meet-inheriting/join-inheriting full `SubRelStr` inherits `with_infima`/`with_suprema`,
and sups-inheriting full `SubRelStr` of a complete Poset is complete. -/
theorem meetInheriting_withInfima {L S : RelStr.{u}}
    (hI : LATTICE3.withInfima L) (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hS : isSubRelStr L S) (hf : isFull L S)
    (hmi : isMeetInheriting L S) : LATTICE3.withInfima S :=
  (th21 hSne (subRelStr_isAntisymmetric hS ha)).mpr fun x y hx hy => by
    have hexL := (th21 hI.1 ha).mp hI x y (hS.1 x hx) (hS.1 y hy)
    exact (th65 ht hS hf hx hy hexL (hmi x y hx hy hexL)).1

theorem joinInheriting_withSuprema {L S : RelStr.{u}}
    (hS_L : LATTICE3.withSuprema L) (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hS : isSubRelStr L S) (hf : isFull L S)
    (hji : isJoinInheriting L S) : LATTICE3.withSuprema S :=
  (th20 hSne (subRelStr_isAntisymmetric hS ha)).mpr fun x y hx hy => by
    have hexL := (th20 hS_L.1 ha).mp hS_L x y (hS.1 x hx) (hS.1 y hy)
    exact (th66 ht hS hf hx hy hexL (hji x y hx hy hexL)).1

theorem supsInheriting_isComplete {L S : RelStr.{u}}
    (hc : LATTICE3.isCompletePoset L) (ha : ORDERS_2.isAntisymmetric L) (ht : ORDERS_2.isTransitive L)
    (hS : isSubRelStr L S) (hf : isFull L S) (hsi : isSupsInheriting L S) :
    LATTICE3.isCompletePoset S :=
  th53 fun X hX =>
    have hexL := (th17 hc ha X).1
    (th64 ht hS hf hX hexL (hsi X hX hexL)).1

/-- Mizar `YELLOW_0:67`: in a complete Poset, `inf X L ∈ S.carrier → inf X S = inf X L`. -/
theorem th67 {L S : RelStr.{u}} (hc : LATTICE3.isCompletePoset L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : isSubRelStr L S) (hf : isFull L S) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier)
    (hmem : inf X L ∈ S.carrier) : inf X S = inf X L :=
  (th63 ht hS hf hX (th17 hc ha X).2 hmem).2

/-- Mizar `YELLOW_0:68`: in a complete Poset, `sup X L ∈ S.carrier → sup X S = sup X L`. -/
theorem th68 {L S : RelStr.{u}} (hc : LATTICE3.isCompletePoset L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : isSubRelStr L S) (hf : isFull L S) {X : TarskiSet.{u}} (hX : X ⊆ S.carrier)
    (hmem : sup X L ∈ S.carrier) : sup X S = sup X L :=
  (th64 ht hS hf hX (th17 hc ha X).1 hmem).2

/-- Mizar `YELLOW_0:69`: in a meet-inheriting full `SubRelStr` of a `with_infima` Poset,
`x "/"_S y = x "/"_L y`. -/
theorem th69 {L S : RelStr.{u}} (hI : LATTICE3.withInfima L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hS : isSubRelStr L S) (hf : isFull L S)
    (hmi : isMeetInheriting L S) {x y : TarskiSet.{u}} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    LATTICE3.posetMeet S x y = LATTICE3.posetMeet L x y := by
  have hIS := meetInheriting_withInfima hI ha ht hSne hS hf hmi
  have haS := subRelStr_isAntisymmetric hS ha
  have hexL := (th21 hI.1 ha).mp hI x y (hS.1 x hx) (hS.1 y hy)
  rw [← th40 haS hIS hx hy, ← th40 ha hI (hS.1 x hx) (hS.1 y hy)]
  exact (th65 ht hS hf hx hy hexL (hmi x y hx hy hexL)).2

/-- Mizar `YELLOW_0:70`: in a join-inheriting full `SubRelStr` of a `with_suprema` Poset,
`x "/"_S y = x "/"_L y`. -/
theorem th70 {L S : RelStr.{u}} (hS_L : LATTICE3.withSuprema L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted) (hS : isSubRelStr L S) (hf : isFull L S)
    (hji : isJoinInheriting L S) {x y : TarskiSet.{u}} (hx : x ∈ S.carrier) (hy : y ∈ S.carrier) :
    LATTICE3.posetJoin S x y = LATTICE3.posetJoin L x y := by
  have hSS := joinInheriting_withSuprema hS_L ha ht hSne hS hf hji
  have haS := subRelStr_isAntisymmetric hS ha
  have hexL := (th20 hS_L.1 ha).mp hS_L x y (hS.1 x hx) (hS.1 y hy)
  rw [← th41 haS hSS hx hy, ← th41 ha hS_L (hS.1 x hx) (hS.1 y hy)]
  exact (th66 ht hS hf hx hy hexL (hji x y hx hy hexL)).2

end YELLOW_0
