module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.YELLOW_0
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.YELLOW_3

@[expose] public section

/-!
# Mizar `YELLOW_4` — Definitions and Properties of the Join and Meet of Subsets

Translation of Mizar Mathematical Library article `YELLOW_4` (Artur Korniłowicz, 1996)
into standalone Lean 4 over `TarskiSet`.

Covers:
- `isFinerThan` (`Def1`) and `isCoarserThan` (`Def2`) on subsets of a `RelStr`,
  reflexivity, transitivity, empty-set properties, and interactions with lower/upper sets
  (`th1`–`th8`).
- Pointwise join of subsets `subsetJoin L D1 D2` (`D1 "\/" D2`, `Def3`), commutativity,
  associativity, cluster registrations (non-empty, directed, filtered, upper),
  distributivity over `∪`, monotonicity, bounds, suprema, ideals in `InclPoset (Ids L)`,
  product projections, and `downarrow`/`uparrow` stability (`th9`–`th35`, `lm1`–`lm2`).
- Pointwise meet of subsets `subsetMeet L D1 D2` (`D1 "/\" D2`, `Def4`), commutativity,
  associativity, cluster registrations (non-empty, directed, filtered, lower),
  distributivity over `∪`, monotonicity, intersection of lower sets, bounds, infima,
  ideals in `InclPoset (Ids L)`, product projections, and `downarrow`/`uparrow` stability
  (`th36`–`th64`, `lm3`–`lm4`).
-/

namespace YELLOW_4

universe u

open ORDERS_2 (RelStr)

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nonempty_of_mem {X x : TarskiSet.{u}} (hx : x ∈ X) :
    X ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty x (h ▸ hx)

/-! ## Preliminaries (`Th1`–`Th8`, `Def1`–`Def2`) -/

/-- Mizar `YELLOW_4:1` (`Th1`): if `a ∈ X` and `ex_sup_of X, L`, then `a ≤ sup X L`. -/
theorem th1 {L : RelStr.{u}} {X a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (haX : a ∈ X) (hsup : YELLOW_0.exSupOf X L) :
    ORDERS_2.le L a (YELLOW_0.sup X L) :=
  (YELLOW_0.def9 hsup).2.1 a ha haX

/-- Mizar `YELLOW_4:2` (`Th2`): if `a ∈ X` and `ex_inf_of X, L`, then `inf X L ≤ a`. -/
theorem th2 {L : RelStr.{u}} {X a : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (haX : a ∈ X) (hinf : YELLOW_0.exInfOf X L) :
    ORDERS_2.le L (YELLOW_0.inf X L) a :=
  (YELLOW_0.def10 hinf).2.1 a ha haX

/-- Mizar `YELLOW_4:def 1`: `A is_finer_than B`. -/
def isFinerThan (L : RelStr.{u}) (A B : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ L.carrier → a ∈ A → ∃ b, b ∈ L.carrier ∧ b ∈ B ∧ ORDERS_2.le L a b

/-- Mizar `YELLOW_4:def 2`: `B is_coarser_than A`. -/
def isCoarserThan (L : RelStr.{u}) (B A : TarskiSet.{u}) : Prop :=
  ∀ b, b ∈ L.carrier → b ∈ B → ∃ a, a ∈ L.carrier ∧ a ∈ A ∧ ORDERS_2.le L a b

/-- Redefinition reflexivity of `isFinerThan` in a reflexive `RelStr`. -/
theorem isFinerThan_refl {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (A : TarskiSet.{u}) :
    isFinerThan L A A :=
  fun a ha haA => ⟨a, ha, haA, hr a ha⟩

/-- Redefinition reflexivity of `isCoarserThan` in a reflexive `RelStr`. -/
theorem isCoarserThan_refl {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (A : TarskiSet.{u}) :
    isCoarserThan L A A :=
  fun a ha haA => ⟨a, ha, haA, hr a ha⟩

/-- Mizar `YELLOW_4:3`: `∅ is_finer_than B`. -/
theorem th3 (L : RelStr.{u}) (B : TarskiSet.{u}) :
    isFinerThan L (∅ : TarskiSet.{u}) B :=
  fun _ _ h => (not_mem_empty _ h).elim

/-- Mizar `YELLOW_4:4`: transitivity of `isFinerThan` in a transitive `RelStr`. -/
theorem th4 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {A B C : TarskiSet.{u}}
    (hAB : isFinerThan L A B) (hBC : isFinerThan L B C) :
    isFinerThan L A C := by
  intro a ha haA
  rcases hAB a ha haA with ⟨b, hb, hbB, hab⟩
  rcases hBC b hb hbB with ⟨c, hc, hcC, hbc⟩
  exact ⟨c, hc, hcC, ht a b c ha hb hc hab hbc⟩

/-- Mizar `YELLOW_4:5`: if `B is_finer_than A` and `A` is lower, then `B ⊆ A`. -/
theorem th5 {L : RelStr.{u}} {A B : TarskiSet.{u}} (hB : B ⊆ L.carrier)
    (hfin : isFinerThan L B A) (hlow : WAYBEL_0.isLower L A) :
    B ⊆ A := by
  intro a haB
  have ha : a ∈ L.carrier := hB a haB
  rcases hfin a ha haB with ⟨b, hb, hbA, hab⟩
  exact hlow b a hb ha hbA hab

/-- Mizar `YELLOW_4:6`: `∅ is_coarser_than A`. -/
theorem th6 (L : RelStr.{u}) (A : TarskiSet.{u}) :
    isCoarserThan L (∅ : TarskiSet.{u}) A :=
  fun _ _ h => (not_mem_empty _ h).elim

/-- Mizar `YELLOW_4:7`: transitivity of `isCoarserThan` in a transitive `RelStr`. -/
theorem th7 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) {A B C : TarskiSet.{u}}
    (hCB : isCoarserThan L C B) (hBA : isCoarserThan L B A) :
    isCoarserThan L C A := by
  intro c hc hcC
  rcases hCB c hc hcC with ⟨b, hb, hbB, hbc⟩
  rcases hBA b hb hbB with ⟨a, ha, haA, hab⟩
  exact ⟨a, ha, haA, ht a b c ha hb hc hab hbc⟩

/-- Mizar `YELLOW_4:8`: if `A is_coarser_than B` and `B` is upper, then `A ⊆ B`. -/
theorem th8 {L : RelStr.{u}} {A B : TarskiSet.{u}} (hA : A ⊆ L.carrier)
    (hcoa : isCoarserThan L A B) (hup : WAYBEL_0.isUpper L B) :
    A ⊆ B := by
  intro a haA
  have ha : a ∈ L.carrier := hA a haA
  rcases hcoa a ha haA with ⟨b, hb, hbB, hba⟩
  exact hup b a hb ha hbB hba

/-! ## The Join of Subsets (`Def3`, `Th9`–`Th35`) -/

/-- Mizar `YELLOW_4:def 3`: `D1 "\/" D2 = { x "\/" y : x ∈ D1 ∧ y ∈ D2 }`. -/
noncomputable def subsetJoin (L : RelStr.{u}) (D1 D2 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z =>
    ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧ x ∈ D1 ∧ y ∈ D2 ∧ z = LATTICE3.posetJoin L x y)

theorem subsetJoin_sub (L : RelStr.{u}) (D1 D2 : TarskiSet.{u}) :
    subsetJoin L D1 D2 ⊆ L.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

theorem mem_subsetJoin_iff {L : RelStr.{u}} (hS : LATTICE3.withSuprema L)
    {D1 D2 z : TarskiSet.{u}} :
    z ∈ subsetJoin L D1 D2 ↔
      ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧ x ∈ D1 ∧ y ∈ D2 ∧ z = LATTICE3.posetJoin L x y := by
  unfold subsetJoin
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    exact ⟨(LATTICE3.posetJoin_spec hS hx hy).1, x, y, hx, hy, hx1, hy2, rfl⟩

/-- Helper: commutativity of `posetJoin` in an antisymmetric `with_suprema RelStr`. -/
theorem posetJoin_comm {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetJoin L x y = LATTICE3.posetJoin L y x := by
  have h1 := LATTICE3.posetJoin_spec hS hx hy
  have h2 := LATTICE3.posetJoin_spec hS hy hx
  exact ha _ _ h1.1 h2.1 (h1.2.2.2 _ h2.1 h2.2.2.1 h2.2.1) (h2.2.2.2 _ h1.1 h1.2.2.1 h1.2.1)

/-- Helper: idempotence of `posetJoin` in a reflexive antisymmetric `with_suprema RelStr`. -/
theorem posetJoin_idem {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L) {x : TarskiSet.{u}}
    (hx : x ∈ L.carrier) :
    LATTICE3.posetJoin L x x = x := by
  have h1 := LATTICE3.posetJoin_spec hS hx hx
  exact ha _ _ h1.1 hx (h1.2.2.2 x hx (hr x hx) (hr x hx)) h1.2.1

/-- Helper: associativity of `posetJoin` in a transitive antisymmetric `with_suprema RelStr`. -/
theorem posetJoin_assoc {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    LATTICE3.posetJoin L (LATTICE3.posetJoin L x y) z =
    LATTICE3.posetJoin L x (LATTICE3.posetJoin L y z) := by
  have hxy := LATTICE3.posetJoin_spec hS hx hy
  have hyz := LATTICE3.posetJoin_spec hS hy hz
  have hL := LATTICE3.posetJoin_spec hS hxy.1 hz
  have hR := LATTICE3.posetJoin_spec hS hx hyz.1
  have h1 : ORDERS_2.le L (LATTICE3.posetJoin L x y) (LATTICE3.posetJoin L x (LATTICE3.posetJoin L y z)) :=
    hxy.2.2.2 _ hR.1 hR.2.1 (ht _ _ _ hy hyz.1 hR.1 hyz.2.1 hR.2.2.1)
  have h2 : ORDERS_2.le L z (LATTICE3.posetJoin L x (LATTICE3.posetJoin L y z)) :=
    ht _ _ _ hz hyz.1 hR.1 hyz.2.2.1 hR.2.2.1
  have h3 : ORDERS_2.le L (LATTICE3.posetJoin L y z) (LATTICE3.posetJoin L (LATTICE3.posetJoin L x y) z) :=
    hyz.2.2.2 _ hL.1 (ht _ _ _ hy hxy.1 hL.1 hxy.2.2.1 hL.2.1) hL.2.2.1
  have h4 : ORDERS_2.le L x (LATTICE3.posetJoin L (LATTICE3.posetJoin L x y) z) :=
    ht _ _ _ hx hxy.1 hL.1 hxy.2.1 hL.2.1
  exact ha _ _ hL.1 hR.1 (hL.2.2.2 _ hR.1 h1 h2) (hR.2.2.2 _ hL.1 h4 h3)

/-- Helper: monotonicity of `posetJoin` in a transitive `with_suprema RelStr`. -/
theorem posetJoin_mono {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ L.carrier) (hy1 : y1 ∈ L.carrier) (hx2 : x2 ∈ L.carrier) (hy2 : y2 ∈ L.carrier)
    (hx : ORDERS_2.le L x1 x2) (hy : ORDERS_2.le L y1 y2) :
    ORDERS_2.le L (LATTICE3.posetJoin L x1 y1) (LATTICE3.posetJoin L x2 y2) := by
  have h1 := LATTICE3.posetJoin_spec hS hx1 hy1
  have h2 := LATTICE3.posetJoin_spec hS hx2 hy2
  exact h1.2.2.2 _ h2.1 (ht _ _ _ hx1 hx2 h2.1 hx h2.2.1) (ht _ _ _ hy1 hy2 h2.1 hy h2.2.2.1)

/-- Redefinition commutativity of `subsetJoin` in an antisymmetric `with_suprema RelStr`. -/
theorem subsetJoin_comm {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) (D1 D2 : TarskiSet.{u}) :
    subsetJoin L D1 D2 = subsetJoin L D2 D1 := by
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    rcases (mem_subsetJoin_iff hS).mp hz with ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    exact (mem_subsetJoin_iff hS).mpr ⟨y, x, hy, hx, hy2, hx1, posetJoin_comm ha hS hx hy⟩
  · intro hz
    rcases (mem_subsetJoin_iff hS).mp hz with ⟨y, x, hy, hx, hy2, hx1, rfl⟩
    exact (mem_subsetJoin_iff hS).mpr ⟨x, y, hx, hy, hx1, hy2, posetJoin_comm ha hS hy hx⟩

/-- Mizar `YELLOW_4:9`: `X "\/" ∅ = ∅`. -/
theorem th9 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    subsetJoin L X (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    rcases ((AXIOMS.sep_iff _ _ _).mp hz).2 with ⟨_, _, _, _, _, hy, _⟩
    exact (not_mem_empty _ hy).elim
  · intro hz; exact (not_mem_empty _ hz).elim

/-- Mizar `YELLOW_4:10`: if `x ∈ X` and `y ∈ Y`, then `x "\/" y ∈ X "\/" Y`. -/
theorem th10 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {X Y x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxX : x ∈ X) (hyY : y ∈ Y) :
    LATTICE3.posetJoin L x y ∈ subsetJoin L X Y :=
  (mem_subsetJoin_iff hS).mpr ⟨x, y, hx, hy, hxX, hyY, rfl⟩

/-- Mizar `YELLOW_4:11`: if `B` is non-empty, then `A is_finer_than A "\/" B`. -/
theorem th11 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {A B : TarskiSet.{u}}
    (hB : B ⊆ L.carrier) (hBne : B ≠ (∅ : TarskiSet.{u})) :
    isFinerThan L A (subsetJoin L A B) := by
  rcases XBOOLE_0.th7 hBne with ⟨b, hbB⟩
  have hb : b ∈ L.carrier := hB b hbB
  intro a ha haA
  have hj := LATTICE3.posetJoin_spec hS ha hb
  exact ⟨LATTICE3.posetJoin L a b, hj.1, th10 hS ha hb haA hbB, hj.2.1⟩

/-- Mizar `YELLOW_4:12`: `A "\/" B is_coarser_than A`. -/
theorem th12 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) (A B : TarskiSet.{u}) :
    isCoarserThan L (subsetJoin L A B) A := by
  intro c _ hc
  rcases (mem_subsetJoin_iff hS).mp hc with ⟨a, b, ha, hb, haA, _, rfl⟩
  exact ⟨a, ha, haA, (LATTICE3.posetJoin_spec hS ha hb).2.1⟩

/-- Mizar `YELLOW_4:13`: in a reflexive antisymmetric `with_suprema RelStr`, `A ⊆ A "\/" A`. -/
theorem th13 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {A : TarskiSet.{u}} (hA : A ⊆ L.carrier) :
    A ⊆ subsetJoin L A A := by
  intro x hxA
  have hx : x ∈ L.carrier := hA x hxA
  have h := th10 hS hx hx hxA hxA
  rw [posetJoin_idem hr ha hS hx] at h
  exact h

/-- Mizar `YELLOW_4:14`: associativity of `subsetJoin`. -/
theorem th14 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) (D1 D2 D3 : TarskiSet.{u}) :
    subsetJoin L (subsetJoin L D1 D2) D3 = subsetJoin L D1 (subsetJoin L D2 D3) := by
  apply TARSKI.extensionality; intro q
  constructor
  · intro hq
    rcases (mem_subsetJoin_iff hS).mp hq with ⟨xy, z, _, hz, hxy, hz3, rfl⟩
    rcases (mem_subsetJoin_iff hS).mp hxy with ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    have hyz := LATTICE3.posetJoin_spec hS hy hz
    exact (mem_subsetJoin_iff hS).mpr ⟨x, LATTICE3.posetJoin L y z, hx, hyz.1, hx1,
      th10 hS hy hz hy2 hz3, posetJoin_assoc ht ha hS hx hy hz⟩
  · intro hq
    rcases (mem_subsetJoin_iff hS).mp hq with ⟨x, yz, hx, _, hx1, hyz, rfl⟩
    rcases (mem_subsetJoin_iff hS).mp hyz with ⟨y, z, hy, hz, hy2, hz3, rfl⟩
    have hxy := LATTICE3.posetJoin_spec hS hx hy
    exact (mem_subsetJoin_iff hS).mpr ⟨LATTICE3.posetJoin L x y, z, hxy.1, hz,
      th10 hS hx hy hx1 hy2, hz3, (posetJoin_assoc ht ha hS hx hy hz).symm⟩

/-- Cluster registration: `D1 "\/" D2` is non-empty when `D1` and `D2` are non-empty. -/
theorem subsetJoin_nonempty {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier)
    (hne1 : D1 ≠ (∅ : TarskiSet.{u})) (hne2 : D2 ≠ (∅ : TarskiSet.{u})) :
    subsetJoin L D1 D2 ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hne1 with ⟨x, hx⟩
  rcases XBOOLE_0.th7 hne2 with ⟨y, hy⟩
  exact nonempty_of_mem (th10 hS (h1 x hx) (h2 y hy) hx hy)

/-- Cluster registration: `D1 "\/" D2` is directed when `D1` and `D2` are directed. -/
theorem subsetJoin_directed {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {D1 D2 : TarskiSet.{u}}
    (hd1 : WAYBEL_0.isDirected L D1) (hd2 : WAYBEL_0.isDirected L D2) :
    WAYBEL_0.isDirected L (subsetJoin L D1 D2) := by
  intro x y _ _ hxJ hyJ
  rcases (mem_subsetJoin_iff hS).mp hxJ with ⟨x1, x2, hx1, hx2, hx1D, hx2D, rfl⟩
  rcases (mem_subsetJoin_iff hS).mp hyJ with ⟨y1, y2, hy1, hy2, hy1D, hy2D, rfl⟩
  rcases hd1 x1 y1 hx1 hy1 hx1D hy1D with ⟨z1, hz1, hz1D, hx1z1, hy1z1⟩
  rcases hd2 x2 y2 hx2 hy2 hx2D hy2D with ⟨z2, hz2, hz2D, hx2z2, hy2z2⟩
  have hzj := LATTICE3.posetJoin_spec hS hz1 hz2
  exact ⟨LATTICE3.posetJoin L z1 z2, hzj.1, th10 hS hz1 hz2 hz1D hz2D,
    posetJoin_mono ht hS hx1 hx2 hz1 hz2 hx1z1 hx2z2,
    posetJoin_mono ht hS hy1 hy2 hz1 hz2 hy1z1 hy2z2⟩

/-- Cluster registration: `D1 "\/" D2` is filtered when `D1` and `D2` are filtered. -/
theorem subsetJoin_filtered {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {D1 D2 : TarskiSet.{u}}
    (hf1 : WAYBEL_0.isFiltered L D1) (hf2 : WAYBEL_0.isFiltered L D2) :
    WAYBEL_0.isFiltered L (subsetJoin L D1 D2) := by
  intro x y _ _ hxJ hyJ
  rcases (mem_subsetJoin_iff hS).mp hxJ with ⟨x1, x2, hx1, hx2, hx1D, hx2D, rfl⟩
  rcases (mem_subsetJoin_iff hS).mp hyJ with ⟨y1, y2, hy1, hy2, hy1D, hy2D, rfl⟩
  rcases hf1 x1 y1 hx1 hy1 hx1D hy1D with ⟨z1, hz1, hz1D, hz1x1, hz1y1⟩
  rcases hf2 x2 y2 hx2 hy2 hx2D hy2D with ⟨z2, hz2, hz2D, hz2x2, hz2y2⟩
  have hzj := LATTICE3.posetJoin_spec hS hz1 hz2
  exact ⟨LATTICE3.posetJoin L z1 z2, hzj.1, th10 hS hz1 hz2 hz1D hz2D,
    posetJoin_mono ht hS hz1 hz2 hx1 hx2 hz1x1 hz2x2,
    posetJoin_mono ht hS hz1 hz2 hy1 hy2 hz1y1 hz2y2⟩

/-- Cluster registration: `D1 "\/" D2` is upper when `D1` and `D2` are upper in a
reflexive antisymmetric `with_suprema RelStr`. -/
theorem subsetJoin_upper {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {D1 D2 : TarskiSet.{u}}
    (hu1 : WAYBEL_0.isUpper L D1) (hu2 : WAYBEL_0.isUpper L D2) :
    WAYBEL_0.isUpper L (subsetJoin L D1 D2) := by
  intro x y _ hy hxJ hxy
  rcases (mem_subsetJoin_iff hS).mp hxJ with ⟨a, b, haL, hbL, ha1, hb2, rfl⟩
  have hab := LATTICE3.posetJoin_spec hS haL hbL
  have hay : ORDERS_2.le L a y := ht _ _ _ haL hab.1 hy hab.2.1 hxy
  have hby : ORDERS_2.le L b y := ht _ _ _ hbL hab.1 hy hab.2.2.1 hxy
  have hy1 : y ∈ D1 := hu1 a y haL hy ha1 hay
  have hy2 : y ∈ D2 := hu2 b y hbL hy hb2 hby
  have h := th10 hS hy hy hy1 hy2
  rw [posetJoin_idem hr ha hS hy] at h
  exact h

/-- Mizar `YELLOW_4:15` (`Th15`): `{x} "\/" Y = { x "\/" y : y ∈ Y }`. -/
theorem th15 {L : RelStr.{u}} {Y x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    subsetJoin L (TARSKI.singleton x) Y =
      AXIOMS.sep L.carrier (fun q => ∃ y, y ∈ L.carrier ∧ y ∈ Y ∧ q = LATTICE3.posetJoin L x y) := by
  apply TARSKI.extensionality; intro q
  unfold subsetJoin
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hqL, a, b, _, hb, ha1, hbY, rfl⟩
    have hax := (TARSKI.def1 x a).mp ha1
    subst hax
    exact ⟨hqL, b, hb, hbY, rfl⟩
  · rintro ⟨hqL, b, hb, hbY, rfl⟩
    exact ⟨hqL, x, b, hx, hb, (TARSKI.def1 x x).mpr rfl, hbY, rfl⟩

/-- Mizar `YELLOW_4:16`: `A "\/" (B ∪ C) = (A "\/" B) ∪ (A "\/" C)`. -/
theorem th16 (L : RelStr.{u}) (A B C : TarskiSet.{u}) :
    subsetJoin L A (B ∪ C) = subsetJoin L A B ∪ subsetJoin L A C := by
  apply TARSKI.extensionality; intro q
  unfold subsetJoin
  rw [AXIOMS.sep_iff, XBOOLE_0.def3, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hqL, x, y, hx, hy, hxA, hyBC, rfl⟩
    rcases (XBOOLE_0.def3 B C y).mp hyBC with hyB | hyC
    · exact Or.inl ⟨hqL, x, y, hx, hy, hxA, hyB, rfl⟩
    · exact Or.inr ⟨hqL, x, y, hx, hy, hxA, hyC, rfl⟩
  · rintro (⟨hqL, x, y, hx, hy, hxA, hyB, rfl⟩ | ⟨hqL, x, y, hx, hy, hxA, hyC, rfl⟩)
    · exact ⟨hqL, x, y, hx, hy, hxA, (XBOOLE_0.def3 B C y).mpr (Or.inl hyB), rfl⟩
    · exact ⟨hqL, x, y, hx, hy, hxA, (XBOOLE_0.def3 B C y).mpr (Or.inr hyC), rfl⟩

/-- Mizar `YELLOW_4:17`: `A ∪ (B "\/" C) ⊆ (A ∪ B) "\/" (A ∪ C)`. -/
theorem th17 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {A : TarskiSet.{u}} (hA : A ⊆ L.carrier) (B C : TarskiSet.{u}) :
    A ∪ subsetJoin L B C ⊆ subsetJoin L (A ∪ B) (A ∪ C) := by
  intro q hq
  rcases (XBOOLE_0.def3 A (subsetJoin L B C) q).mp hq with hqA | hqBC
  · have hqL : q ∈ L.carrier := hA q hqA
    have h := th10 hS hqL hqL ((XBOOLE_0.def3 A B q).mpr (Or.inl hqA))
      ((XBOOLE_0.def3 A C q).mpr (Or.inl hqA))
    rw [posetJoin_idem hr ha hS hqL] at h
    exact h
  · rcases (mem_subsetJoin_iff hS).mp hqBC with ⟨x, y, hx, hy, hxB, hyC, rfl⟩
    exact th10 hS hx hy ((XBOOLE_0.def3 A B x).mpr (Or.inr hxB))
      ((XBOOLE_0.def3 A C y).mpr (Or.inr hyC))

/-- Mizar `YELLOW_4:18`: if `A` is upper, then `(A ∪ B) "\/" (A ∪ C) ⊆ A ∪ (B "\/" C)`. -/
theorem th18 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {A : TarskiSet.{u}}
    (hup : WAYBEL_0.isUpper L A) (B C : TarskiSet.{u}) :
    subsetJoin L (A ∪ B) (A ∪ C) ⊆ A ∪ subsetJoin L B C := by
  intro q hq
  rcases (mem_subsetJoin_iff hS).mp hq with ⟨x, y, hx, hy, hxAB, hyAC, rfl⟩
  have hxy := LATTICE3.posetJoin_spec hS hx hy
  rcases (XBOOLE_0.def3 A B x).mp hxAB with hxA | hxB
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hup x _ hx hxy.1 hxA hxy.2.1))
  · rcases (XBOOLE_0.def3 A C y).mp hyAC with hyA | hyC
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hup y _ hy hxy.1 hyA hxy.2.2.1))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th10 hS hx hy hxB hyC))

/-- Mizar `YELLOW_4:Lm1`: `{x} "\/" {y} = {x "\/" y}`. -/
theorem lm1 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    subsetJoin L (TARSKI.singleton x) (TARSKI.singleton y) =
      TARSKI.singleton (LATTICE3.posetJoin L x y) := by
  apply TARSKI.extensionality; intro q
  rw [mem_subsetJoin_iff hS, TARSKI.def1]
  constructor
  · rintro ⟨u, v, _, _, hu, hv, rfl⟩
    rw [(TARSKI.def1 x u).mp hu, (TARSKI.def1 y v).mp hv]
  · rintro rfl
    exact ⟨x, y, hx, hy, (TARSKI.def1 x x).mpr rfl, (TARSKI.def1 y y).mpr rfl, rfl⟩

/-- Mizar `YELLOW_4:Lm2`: `{x} "\/" {y, z} = {x "\/" y, x "\/" z}`. -/
theorem lm2 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    subsetJoin L (TARSKI.singleton x) (TARSKI.upair y z) =
      TARSKI.upair (LATTICE3.posetJoin L x y) (LATTICE3.posetJoin L x z) := by
  apply TARSKI.extensionality; intro q
  rw [mem_subsetJoin_iff hS, TARSKI.def2]
  constructor
  · rintro ⟨u, v, _, _, hu, hv, rfl⟩
    rw [(TARSKI.def1 x u).mp hu]
    rcases (TARSKI.def2 y z v).mp hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, y, hx, hy, (TARSKI.def1 x x).mpr rfl, (TARSKI.def2 y z y).mpr (Or.inl rfl), rfl⟩
    · exact ⟨x, z, hx, hz, (TARSKI.def1 x x).mpr rfl, (TARSKI.def2 y z z).mpr (Or.inr rfl), rfl⟩

/-- Mizar `YELLOW_4:19`: `{x} "\/" {y} = {x "\/" y}`. -/
theorem th19 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    subsetJoin L (TARSKI.singleton x) (TARSKI.singleton y) =
      TARSKI.singleton (LATTICE3.posetJoin L x y) :=
  lm1 hS hx hy

/-- Mizar `YELLOW_4:20`: `{x} "\/" {y, z} = {x "\/" y, x "\/" z}`. -/
theorem th20 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    subsetJoin L (TARSKI.singleton x) (TARSKI.upair y z) =
      TARSKI.upair (LATTICE3.posetJoin L x y) (LATTICE3.posetJoin L x z) :=
  lm2 hS hx hy hz

/-- Mizar `YELLOW_4:21`: monotonicity of `subsetJoin`. -/
theorem th21 {L : RelStr.{u}} {X1 X2 Y1 Y2 : TarskiSet.{u}}
    (h1 : X1 ⊆ Y1) (h2 : X2 ⊆ Y2) :
    subsetJoin L X1 X2 ⊆ subsetJoin L Y1 Y2 := by
  intro q hq
  rcases (AXIOMS.sep_iff _ _ _).mp hq with ⟨hqL, x, y, hx, hy, hx1, hy2, rfl⟩
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hqL, x, y, hx, hy, h1 x hx1, h2 y hy2, rfl⟩

/-- Mizar `YELLOW_4:22`: if `x is_<=_than D`, then `{x} "\/" D = D`. -/
theorem th22 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hS : LATTICE3.withSuprema L) {D x : TarskiSet.{u}} (hD : D ⊆ L.carrier)
    (hx : x ∈ L.carrier) (hle : LATTICE3.isLEThan L x D) :
    subsetJoin L (TARSKI.singleton x) D = D := by
  apply TARSKI.extensionality; intro q
  rw [mem_subsetJoin_iff hS]
  constructor
  · rintro ⟨a, b, _, hb, ha1, hbD, rfl⟩
    rw [(TARSKI.def1 x a).mp ha1]
    have hxb : ORDERS_2.le L x b := hle b hb hbD
    have hj := LATTICE3.posetJoin_spec hS hx hb
    have heq : LATTICE3.posetJoin L x b = b :=
      ha _ _ hj.1 hb (hj.2.2.2 b hb hxb (hr b hb)) hj.2.2.1
    rw [heq]; exact hbD
  · intro hqD
    have hq : q ∈ L.carrier := hD q hqD
    have hxq : ORDERS_2.le L x q := hle q hq hqD
    have hj := LATTICE3.posetJoin_spec hS hx hq
    have heq : LATTICE3.posetJoin L x q = q :=
      ha _ _ hj.1 hq (hj.2.2.2 q hq hxq (hr q hq)) hj.2.2.1
    exact ⟨x, q, hx, hq, (TARSKI.def1 x x).mpr rfl, hqD, heq.symm⟩

/-- Mizar `YELLOW_4:23`: `x is_<=_than {x} "\/" D`. -/
theorem th23 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) (D : TarskiSet.{u})
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    LATTICE3.isLEThan L x (subsetJoin L (TARSKI.singleton x) D) := by
  intro q _ hq
  rcases (mem_subsetJoin_iff hS).mp hq with ⟨a, b, _, hb, ha1, _, rfl⟩
  rw [(TARSKI.def1 x a).mp ha1]
  exact (LATTICE3.posetJoin_spec hS hx hb).2.1

/-- Mizar `YELLOW_4:24`: `x "\/" inf X ≤ inf ({x} "\/" X)` when both infs exist. -/
theorem th24 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {X x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hinf1 : YELLOW_0.exInfOf (subsetJoin L (TARSKI.singleton x) X) L)
    (hinf2 : YELLOW_0.exInfOf X L) :
    ORDERS_2.le L (LATTICE3.posetJoin L x (YELLOW_0.inf X L))
      (YELLOW_0.inf (subsetJoin L (TARSKI.singleton x) X) L) := by
  have hi2 := YELLOW_0.def10 hinf2
  have hi1 := YELLOW_0.def10 hinf1
  have hj := LATTICE3.posetJoin_spec hS hx hi2.1
  refine hi1.2.2.1 _ hj.1 (fun q _ hq => ?_)
  rcases (mem_subsetJoin_iff hS).mp hq with ⟨a, b, _, hb, ha1, hbX, rfl⟩
  rw [(TARSKI.def1 x a).mp ha1]
  have hxb := LATTICE3.posetJoin_spec hS hx hb
  exact hj.2.2.2 _ hxb.1 hxb.2.1 (ht _ _ _ hi2.1 hb hxb.1 (hi2.2.1 b hb hbX) hxb.2.2.1)

/-- Mizar `YELLOW_4:25` (`Th25`): in a complete transitive antisymmetric `RelStr`,
if `B` is non-empty then `A is_<=_than sup (A "\/" B)`. -/
theorem th25 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L)
    {A B : TarskiSet.{u}} (hB : B ⊆ L.carrier) (hBne : B ≠ (∅ : TarskiSet.{u})) :
    LATTICE3.isSetLEThan L A (YELLOW_0.sup (subsetJoin L A B) L) := by
  have hsup := (YELLOW_0.th17 hc ha (subsetJoin L A B)).1
  have hs := YELLOW_0.def9 hsup
  intro a haL haA
  rcases th11 hS hB hBne a haL haA with ⟨c, hcL, hcJ, hac⟩
  exact ht a c _ haL hcL hs.1 hac (hs.2.1 c hcL hcJ)

/-- Mizar `YELLOW_4:26`: if `a is_<=_than A` and `b is_<=_than B`, then `a "\/" b is_<=_than A "\/" B`. -/
theorem th26 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hS : LATTICE3.withSuprema L)
    {a b A B : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier)
    (haA : LATTICE3.isLEThan L a A) (hbB : LATTICE3.isLEThan L b B) :
    LATTICE3.isLEThan L (LATTICE3.posetJoin L a b) (subsetJoin L A B) := by
  intro q _ hq
  rcases (mem_subsetJoin_iff hS).mp hq with ⟨x, y, hx, hy, hxA, hyB, rfl⟩
  exact posetJoin_mono ht hS haL hbL hx hy (haA x hx hxA) (hbB y hy hyB)

/-- Mizar `YELLOW_4:27` (`Th27`): if `A is_<=_than a` and `B is_<=_than b`, then `A "\/" B is_<=_than a "\/" b`. -/
theorem th27 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hS : LATTICE3.withSuprema L)
    {a b A B : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier)
    (haA : LATTICE3.isSetLEThan L A a) (hbB : LATTICE3.isSetLEThan L B b) :
    LATTICE3.isSetLEThan L (subsetJoin L A B) (LATTICE3.posetJoin L a b) := by
  intro q _ hq
  rcases (mem_subsetJoin_iff hS).mp hq with ⟨x, y, hx, hy, hxA, hyB, rfl⟩
  exact posetJoin_mono ht hS hx hy haL hbL (haA x hx hxA) (hbB y hy hyB)

/-- Mizar `YELLOW_4:28`: in a complete poset, for non-empty `A, B`, `sup (A "\/" B) = sup A "\/" sup B`. -/
theorem th28 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L)
    {A B : TarskiSet.{u}} (hA : A ⊆ L.carrier) (hB : B ⊆ L.carrier)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.sup (subsetJoin L A B) L =
      LATTICE3.posetJoin L (YELLOW_0.sup A L) (YELLOW_0.sup B L) := by
  have hsA := YELLOW_0.def9 (YELLOW_0.th17 hc ha A).1
  have hsB := YELLOW_0.def9 (YELLOW_0.th17 hc ha B).1
  have hsAB := YELLOW_0.def9 (YELLOW_0.th17 hc ha (subsetJoin L A B)).1
  have hj := LATTICE3.posetJoin_spec hS hsA.1 hsB.1
  have h1 : ORDERS_2.le L (YELLOW_0.sup (subsetJoin L A B) L)
      (LATTICE3.posetJoin L (YELLOW_0.sup A L) (YELLOW_0.sup B L)) :=
    hsAB.2.2.1 _ hj.1 (th27 ht hS hsA.1 hsB.1 hsA.2.1 hsB.2.1)
  have hA_le : ORDERS_2.le L (YELLOW_0.sup A L) (YELLOW_0.sup (subsetJoin L A B) L) :=
    hsA.2.2.1 _ hsAB.1 (th25 hc ht ha hS hB hBne)
  have hB_le : ORDERS_2.le L (YELLOW_0.sup B L) (YELLOW_0.sup (subsetJoin L A B) L) := by
    rw [subsetJoin_comm ha hS A B]
    exact hsB.2.2.1 _ (by rw [subsetJoin_comm ha hS B A]; exact hsAB.1) (th25 hc ht ha hS hA hAne)
  have h2 : ORDERS_2.le L (LATTICE3.posetJoin L (YELLOW_0.sup A L) (YELLOW_0.sup B L))
      (YELLOW_0.sup (subsetJoin L A B) L) :=
    hj.2.2.2 _ hsAB.1 hA_le hB_le
  exact ha _ _ hsAB.1 hj.1 h1 h2

/-- Mizar `YELLOW_4:29` (`Th29`): if `Y` is non-empty, `X ⊆ downarrow (X "\/" Y)`. -/
theorem th29 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {X Y : TarskiSet.{u}}
    (hX : X ⊆ L.carrier) (hY : Y ⊆ L.carrier) (hYne : Y ≠ (∅ : TarskiSet.{u})) :
    X ⊆ WAYBEL_0.downarrow L (subsetJoin L X Y) := by
  rcases XBOOLE_0.th7 hYne with ⟨y, hyY⟩
  have hy : y ∈ L.carrier := hY y hyY
  intro x hxX
  have hx : x ∈ L.carrier := hX x hxX
  have hj := LATTICE3.posetJoin_spec hS hx hy
  exact (WAYBEL_0.def15 hx).mpr ⟨LATTICE3.posetJoin L x y, hj.1, hj.2.1, th10 hS hx hy hxX hyY⟩

/-- Mizar `YELLOW_4:30`: in `InclPoset (Ids L)` for a `with_suprema Poset`,
`x "\/" y = downarrow (X "\/" Y)`. -/
theorem th30 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hS : LATTICE3.withSuprema L)
    {X Y : TarskiSet.{u}}
    (hX : X ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier)
    (hY : Y ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier) :
    LATTICE3.posetJoin (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) X Y =
      WAYBEL_0.downarrow L (subsetJoin L X Y) := by
  have hIdX : WAYBEL_0.isIdeal L X := YELLOW_2.th41.mp hX
  have hIdY : WAYBEL_0.isIdeal L Y := YELLOW_2.th41.mp hY
  have hXsub : X ⊆ L.carrier := hIdX.1
  have hYsub : Y ⊆ L.carrier := hIdY.1
  have hXne : X ≠ (∅ : TarskiSet.{u}) := hIdX.2.1
  have hYne : Y ≠ (∅ : TarskiSet.{u}) := hIdY.2.1
  have hLne : L.carrier ≠ (∅ : TarskiSet.{u}) := by
    rcases XBOOLE_0.th7 hXne with ⟨x, hx⟩
    exact nonempty_of_mem (hXsub x hx)
  have hIdsNe : WAYBEL_0.Ids L ≠ (∅ : TarskiSet.{u}) := YELLOW_2.Ids_nonempty hLne hr ht
  have hJsub : subsetJoin L X Y ⊆ L.carrier := subsetJoin_sub L X Y
  have hJne : subsetJoin L X Y ≠ (∅ : TarskiSet.{u}) := subsetJoin_nonempty hS hXsub hYsub hXne hYne
  have hJdir : WAYBEL_0.isDirected L (subsetJoin L X Y) :=
    subsetJoin_directed ht hS hIdX.2.2.2 hIdY.2.2.2
  have hDsub : WAYBEL_0.downarrow L (subsetJoin L X Y) ⊆ L.carrier := WAYBEL_0.downarrow_sub L _
  have hDne : WAYBEL_0.downarrow L (subsetJoin L X Y) ≠ (∅ : TarskiSet.{u}) :=
    WAYBEL_0.downarrow_nonempty hr hJsub hJne
  have hDlow : WAYBEL_0.isLower L (WAYBEL_0.downarrow L (subsetJoin L X Y)) := by
    intro a b haL hbL haD hba
    rcases (WAYBEL_0.def15 haL).mp haD with ⟨c, hcL, hac, hcJ⟩
    exact (WAYBEL_0.def15 hbL).mpr ⟨c, hcL, ht b a c hbL haL hcL hba hac, hcJ⟩
  have hDdir : WAYBEL_0.isDirected L (WAYBEL_0.downarrow L (subsetJoin L X Y)) := by
    intro a b haL hbL haD hbD
    rcases (WAYBEL_0.def15 haL).mp haD with ⟨a', ha'L, haa', ha'J⟩
    rcases (WAYBEL_0.def15 hbL).mp hbD with ⟨b', hb'L, hbb', hb'J⟩
    rcases hJdir a' b' ha'L hb'L ha'J hb'J with ⟨c, hcL, hcJ, ha'c, hb'c⟩
    exact ⟨c, hcL, (WAYBEL_0.def15 hcL).mpr ⟨c, hcL, hr c hcL, hcJ⟩,
      ht a a' c haL ha'L hcL haa' ha'c, ht b b' c hbL hb'L hcL hbb' hb'c⟩
  have hDmem : WAYBEL_0.downarrow L (subsetJoin L X Y) ∈
      (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
    YELLOW_2.th41.mpr ⟨hDsub, hDne, hDlow, hDdir⟩
  have hPids := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have hSids : LATTICE3.withSuprema (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
    refine ⟨hIdsNe, fun A B hA hB => ?_⟩
    rcases YELLOW_2.th44 hS ⟨hr, ht, ha⟩ hA hB with ⟨_, _, _, hex, _⟩
    rcases (YELLOW_0.th15 hPids.2.2 _).mp hex with ⟨z, hz, hub, hl⟩
    have h1 := (YELLOW_0.th8 hA hB).2.mp hub
    exact ⟨z, hz, h1.1, h1.2, fun c hc hAc hBc => hl c hc ((YELLOW_0.th8 hA hB).2.mpr ⟨hAc, hBc⟩)⟩
  have hXle : ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) X
      (WAYBEL_0.downarrow L (subsetJoin L X Y)) :=
    (YELLOW_1.th3 hIdsNe hX hDmem).mpr (th29 hS hXsub hYsub hYne)
  have hYle : ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) Y
      (WAYBEL_0.downarrow L (subsetJoin L X Y)) := by
    have hDmem' : WAYBEL_0.downarrow L (subsetJoin L Y X) ∈
        (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier := by
      rw [subsetJoin_comm ha hS Y X]; exact hDmem
    have hle' := (YELLOW_1.th3 hIdsNe hY hDmem').mpr (th29 hS hYsub hXsub hXne)
    rw [subsetJoin_comm ha hS Y X] at hle'
    exact hle'
  refine LATTICE3.posetJoin_unique hPids.2.2 hSids hX hY hDmem hXle hYle (fun C hC hXC hYC => ?_)
  have hXCsub : X ⊆ C := (YELLOW_1.th3 hIdsNe hX hC).mp hXC
  have hYCsub : Y ⊆ C := (YELLOW_1.th3 hIdsNe hY hC).mp hYC
  have hIdC : WAYBEL_0.isIdeal L C := YELLOW_2.th41.mp hC
  refine (YELLOW_1.th3 hIdsNe hDmem hC).mpr (fun q hqD => ?_)
  have hqL : q ∈ L.carrier := hDsub q hqD
  rcases (WAYBEL_0.def15 hqL).mp hqD with ⟨c, hcL, hqc, hcJ⟩
  rcases (mem_subsetJoin_iff hS).mp hcJ with ⟨a, b, haL, hbL, haX, hbY, rfl⟩
  rcases hIdC.2.2.2 a b haL hbL (hXCsub a haX) (hYCsub b hbY) with ⟨d, hdL, hdC, had, hbd⟩
  have hcd : ORDERS_2.le L (LATTICE3.posetJoin L a b) d :=
    (LATTICE3.posetJoin_spec hS haL hbL).2.2.2 d hdL had hbd
  exact hIdC.2.2.1 d q hdL hqL hdC (ht q _ d hqL hcL hdL hqc hcd)

/-- Mizar `YELLOW_4:31`: for `D ⊆ [:L, L:]`,
`⋃ { {x} "\/" proj2 D : x ∈ proj1 D } = proj1 D "\/" proj2 D`. -/
theorem th31 {L : RelStr.{u}} (hS : LATTICE3.withSuprema L) {D : TarskiSet.{u}}
    (hD : D ⊆ ZFMISC_1.product L.carrier L.carrier) :
    TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun X =>
      ∃ x, x ∈ L.carrier ∧ x ∈ XTUPLE_0.proj1 D ∧
        X = subsetJoin L (TARSKI.singleton x) (XTUPLE_0.proj2 D))) =
      subsetJoin L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) := by
  have hp1sub : XTUPLE_0.proj1 D ⊆ L.carrier := by
    intro x hx
    rcases (RELAT_1.dom_iff D x).mp hx with ⟨y, hxy⟩
    exact (ZFMISC_1.th87.mp (hD _ hxy)).1
  apply TARSKI.extensionality; intro q
  rw [TARSKI.def4, mem_subsetJoin_iff hS]
  constructor
  · rintro ⟨X, hqX, hX⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp hX).2 with ⟨x, hxL, hx1, rfl⟩
    rcases (mem_subsetJoin_iff hS).mp hqX with ⟨a, b, _, hb, ha, hb2, rfl⟩
    rw [(TARSKI.def1 x a).mp ha]
    exact ⟨x, b, hxL, hb, hx1, hb2, rfl⟩
  · rintro ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    refine ⟨subsetJoin L (TARSKI.singleton x) (XTUPLE_0.proj2 D),
      th10 hS hx hy ((TARSKI.def1 x x).mpr rfl) hy2,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (subsetJoin_sub L _ _),
        x, hp1sub x hx1, hx1, rfl⟩⟩

/-- Mizar `YELLOW_4:32` (`Th32`): `downarrow ((downarrow D1) "\/" (downarrow D2)) ⊆ downarrow (D1 "\/" D2)`. -/
theorem th32 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hS : LATTICE3.withSuprema L)
    (D1 D2 : TarskiSet.{u}) :
    WAYBEL_0.downarrow L (subsetJoin L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2)) ⊆
      WAYBEL_0.downarrow L (subsetJoin L D1 D2) := by
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.downarrow_sub L _ q hq
  rcases (WAYBEL_0.def15 hqL).mp hq with ⟨c, hcL, hqc, hcJ⟩
  rcases (mem_subsetJoin_iff hS).mp hcJ with ⟨x, y, hx, hy, hxD1, hyD2, rfl⟩
  rcases (WAYBEL_0.def15 hx).mp hxD1 with ⟨a, haL, hxa, ha1⟩
  rcases (WAYBEL_0.def15 hy).mp hyD2 with ⟨b, hbL, hyb, hb2⟩
  have hab := LATTICE3.posetJoin_spec hS haL hbL
  have hle : ORDERS_2.le L (LATTICE3.posetJoin L x y) (LATTICE3.posetJoin L a b) :=
    posetJoin_mono ht hS hx hy haL hbL hxa hyb
  exact (WAYBEL_0.def15 hqL).mpr ⟨LATTICE3.posetJoin L a b, hab.1,
    ht q _ _ hqL hcL hab.1 hqc hle, th10 hS haL hbL ha1 hb2⟩

/-- Mizar `YELLOW_4:33`: in a `with_suprema Poset`,
`downarrow ((downarrow D1) "\/" (downarrow D2)) = downarrow (D1 "\/" D2)`. -/
theorem th33 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier) :
    WAYBEL_0.downarrow L (subsetJoin L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2)) =
      WAYBEL_0.downarrow L (subsetJoin L D1 D2) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨th32 ht hS D1 D2, ?_⟩
  have hsub : subsetJoin L D1 D2 ⊆ subsetJoin L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2) :=
    th21 (WAYBEL_0.th16 hr h1).1 (WAYBEL_0.th16 hr h2).1
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.downarrow_sub L _ q hq
  rcases (WAYBEL_0.def15 hqL).mp hq with ⟨c, hcL, hqc, hcJ⟩
  exact (WAYBEL_0.def15 hqL).mpr ⟨c, hcL, hqc, hsub c hcJ⟩

/-- Mizar `YELLOW_4:34` (`Th34`): `uparrow ((uparrow D1) "\/" (uparrow D2)) ⊆ uparrow (D1 "\/" D2)`. -/
theorem th34 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hS : LATTICE3.withSuprema L)
    (D1 D2 : TarskiSet.{u}) :
    WAYBEL_0.uparrow L (subsetJoin L (WAYBEL_0.uparrow L D1) (WAYBEL_0.uparrow L D2)) ⊆
      WAYBEL_0.uparrow L (subsetJoin L D1 D2) := by
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.uparrow_sub L _ q hq
  rcases (WAYBEL_0.def16 hqL).mp hq with ⟨c, hcL, hcq, hcJ⟩
  rcases (mem_subsetJoin_iff hS).mp hcJ with ⟨x, y, hx, hy, hxU1, hyU2, rfl⟩
  rcases (WAYBEL_0.def16 hx).mp hxU1 with ⟨a, haL, hax, ha1⟩
  rcases (WAYBEL_0.def16 hy).mp hyU2 with ⟨b, hbL, hby, hb2⟩
  have hab := LATTICE3.posetJoin_spec hS haL hbL
  have hle : ORDERS_2.le L (LATTICE3.posetJoin L a b) (LATTICE3.posetJoin L x y) :=
    posetJoin_mono ht hS haL hbL hx hy hax hby
  exact (WAYBEL_0.def16 hqL).mpr ⟨LATTICE3.posetJoin L a b, hab.1,
    ht _ _ q hab.1 hcL hqL hle hcq, th10 hS haL hbL ha1 hb2⟩

/-- Mizar `YELLOW_4:35`: in a `with_suprema Poset`,
`uparrow ((uparrow D1) "\/" (uparrow D2)) = uparrow (D1 "\/" D2)`. -/
theorem th35 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (hS : LATTICE3.withSuprema L) {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier) :
    WAYBEL_0.uparrow L (subsetJoin L (WAYBEL_0.uparrow L D1) (WAYBEL_0.uparrow L D2)) =
      WAYBEL_0.uparrow L (subsetJoin L D1 D2) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨th34 ht hS D1 D2, ?_⟩
  have hsub : subsetJoin L D1 D2 ⊆ subsetJoin L (WAYBEL_0.uparrow L D1) (WAYBEL_0.uparrow L D2) :=
    th21 (WAYBEL_0.th16 hr h1).2 (WAYBEL_0.th16 hr h2).2
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.uparrow_sub L _ q hq
  rcases (WAYBEL_0.def16 hqL).mp hq with ⟨c, hcL, hcq, hcJ⟩
  exact (WAYBEL_0.def16 hqL).mpr ⟨c, hcL, hcq, hsub c hcJ⟩

/-! ## The Meet of Subsets (`Def4`, `Th36`–`Th64`) -/

/-- Mizar `YELLOW_4:def 4`: `D1 "/\" D2 = { x "/\" y : x ∈ D1 ∧ y ∈ D2 }`. -/
noncomputable def subsetMeet (L : RelStr.{u}) (D1 D2 : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z =>
    ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧ x ∈ D1 ∧ y ∈ D2 ∧ z = LATTICE3.posetMeet L x y)

theorem subsetMeet_sub (L : RelStr.{u}) (D1 D2 : TarskiSet.{u}) :
    subsetMeet L D1 D2 ⊆ L.carrier :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

theorem mem_subsetMeet_iff {L : RelStr.{u}} (hI : LATTICE3.withInfima L)
    {D1 D2 z : TarskiSet.{u}} :
    z ∈ subsetMeet L D1 D2 ↔
      ∃ x y, x ∈ L.carrier ∧ y ∈ L.carrier ∧ x ∈ D1 ∧ y ∈ D2 ∧ z = LATTICE3.posetMeet L x y := by
  unfold subsetMeet
  rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    exact ⟨(LATTICE3.posetMeet_spec hI hx hy).1, x, y, hx, hy, hx1, hy2, rfl⟩

/-- Helper: commutativity of `posetMeet` in an antisymmetric `with_infima RelStr`. -/
theorem posetMeet_comm {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    LATTICE3.posetMeet L x y = LATTICE3.posetMeet L y x := by
  have h1 := LATTICE3.posetMeet_spec hI hx hy
  have h2 := LATTICE3.posetMeet_spec hI hy hx
  exact ha _ _ h1.1 h2.1 (h2.2.2.2 _ h1.1 h1.2.2.1 h1.2.1) (h1.2.2.2 _ h2.1 h2.2.2.1 h2.2.1)

/-- Helper: idempotence of `posetMeet` in a reflexive antisymmetric `with_infima RelStr`. -/
theorem posetMeet_idem {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L) {x : TarskiSet.{u}}
    (hx : x ∈ L.carrier) :
    LATTICE3.posetMeet L x x = x := by
  have h1 := LATTICE3.posetMeet_spec hI hx hx
  exact ha _ _ h1.1 hx h1.2.1 (h1.2.2.2 x hx (hr x hx) (hr x hx))

/-- Helper: associativity of `posetMeet` in a transitive antisymmetric `with_infima RelStr`. -/
theorem posetMeet_assoc {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    LATTICE3.posetMeet L (LATTICE3.posetMeet L x y) z =
    LATTICE3.posetMeet L x (LATTICE3.posetMeet L y z) := by
  have hxy := LATTICE3.posetMeet_spec hI hx hy
  have hyz := LATTICE3.posetMeet_spec hI hy hz
  have hL := LATTICE3.posetMeet_spec hI hxy.1 hz
  have hR := LATTICE3.posetMeet_spec hI hx hyz.1
  have h1 : ORDERS_2.le L (LATTICE3.posetMeet L x (LATTICE3.posetMeet L y z)) (LATTICE3.posetMeet L x y) :=
    hxy.2.2.2 _ hR.1 hR.2.1 (ht _ _ _ hR.1 hyz.1 hy hR.2.2.1 hyz.2.1)
  have h2 : ORDERS_2.le L (LATTICE3.posetMeet L x (LATTICE3.posetMeet L y z)) z :=
    ht _ _ _ hR.1 hyz.1 hz hR.2.2.1 hyz.2.2.1
  have h3 : ORDERS_2.le L (LATTICE3.posetMeet L (LATTICE3.posetMeet L x y) z) (LATTICE3.posetMeet L y z) :=
    hyz.2.2.2 _ hL.1 (ht _ _ _ hL.1 hxy.1 hy hL.2.1 hxy.2.2.1) hL.2.2.1
  have h4 : ORDERS_2.le L (LATTICE3.posetMeet L (LATTICE3.posetMeet L x y) z) x :=
    ht _ _ _ hL.1 hxy.1 hx hL.2.1 hxy.2.1
  exact ha _ _ hL.1 hR.1 (hR.2.2.2 _ hL.1 h4 h3) (hL.2.2.2 _ hR.1 h1 h2)

/-- Helper: monotonicity of `posetMeet` in a transitive `with_infima RelStr`. -/
theorem posetMeet_mono {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {x1 y1 x2 y2 : TarskiSet.{u}}
    (hx1 : x1 ∈ L.carrier) (hy1 : y1 ∈ L.carrier) (hx2 : x2 ∈ L.carrier) (hy2 : y2 ∈ L.carrier)
    (hx : ORDERS_2.le L x1 x2) (hy : ORDERS_2.le L y1 y2) :
    ORDERS_2.le L (LATTICE3.posetMeet L x1 y1) (LATTICE3.posetMeet L x2 y2) := by
  have h1 := LATTICE3.posetMeet_spec hI hx1 hy1
  have h2 := LATTICE3.posetMeet_spec hI hx2 hy2
  exact h2.2.2.2 _ h1.1 (ht _ _ _ h1.1 hx1 hx2 h1.2.1 hx) (ht _ _ _ h1.1 hy1 hy2 h1.2.2.1 hy)

/-- Redefinition commutativity of `subsetMeet` in an antisymmetric `with_infima RelStr`. -/
theorem subsetMeet_comm {L : RelStr.{u}} (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) (D1 D2 : TarskiSet.{u}) :
    subsetMeet L D1 D2 = subsetMeet L D2 D1 := by
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    rcases (mem_subsetMeet_iff hI).mp hz with ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    exact (mem_subsetMeet_iff hI).mpr ⟨y, x, hy, hx, hy2, hx1, posetMeet_comm ha hI hx hy⟩
  · intro hz
    rcases (mem_subsetMeet_iff hI).mp hz with ⟨y, x, hy, hx, hy2, hx1, rfl⟩
    exact (mem_subsetMeet_iff hI).mpr ⟨x, y, hx, hy, hx1, hy2, posetMeet_comm ha hI hy hx⟩

/-- Mizar `YELLOW_4:36`: `X "/\" ∅ = ∅`. -/
theorem th36 (L : RelStr.{u}) (X : TarskiSet.{u}) :
    subsetMeet L X (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    rcases ((AXIOMS.sep_iff _ _ _).mp hz).2 with ⟨_, _, _, _, _, hy, _⟩
    exact (not_mem_empty _ hy).elim
  · intro hz; exact (not_mem_empty _ hz).elim

/-- Mizar `YELLOW_4:37`: if `x ∈ X` and `y ∈ Y`, then `x "/\" y ∈ X "/\" Y`. -/
theorem th37 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {X Y x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hxX : x ∈ X) (hyY : y ∈ Y) :
    LATTICE3.posetMeet L x y ∈ subsetMeet L X Y :=
  (mem_subsetMeet_iff hI).mpr ⟨x, y, hx, hy, hxX, hyY, rfl⟩

/-- Mizar `YELLOW_4:38`: if `B` is non-empty, then `A is_coarser_than A "/\" B`. -/
theorem th38 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {A B : TarskiSet.{u}}
    (hB : B ⊆ L.carrier) (hBne : B ≠ (∅ : TarskiSet.{u})) :
    isCoarserThan L A (subsetMeet L A B) := by
  rcases XBOOLE_0.th7 hBne with ⟨b, hbB⟩
  have hb : b ∈ L.carrier := hB b hbB
  intro a ha haA
  have hm := LATTICE3.posetMeet_spec hI ha hb
  exact ⟨LATTICE3.posetMeet L a b, hm.1, th37 hI ha hb haA hbB, hm.2.1⟩

/-- Mizar `YELLOW_4:39`: `A "/\" B is_finer_than A`. -/
theorem th39 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) (A B : TarskiSet.{u}) :
    isFinerThan L (subsetMeet L A B) A := by
  intro c _ hc
  rcases (mem_subsetMeet_iff hI).mp hc with ⟨a, b, ha, hb, haA, _, rfl⟩
  exact ⟨a, ha, haA, (LATTICE3.posetMeet_spec hI ha hb).2.1⟩

/-- Mizar `YELLOW_4:40`: in a reflexive antisymmetric `with_infima RelStr`, `A ⊆ A "/\" A`. -/
theorem th40 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {A : TarskiSet.{u}} (hA : A ⊆ L.carrier) :
    A ⊆ subsetMeet L A A := by
  intro x hxA
  have hx : x ∈ L.carrier := hA x hxA
  have h := th37 hI hx hx hxA hxA
  rw [posetMeet_idem hr ha hI hx] at h
  exact h

/-- Mizar `YELLOW_4:41`: associativity of `subsetMeet`. -/
theorem th41 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) (D1 D2 D3 : TarskiSet.{u}) :
    subsetMeet L (subsetMeet L D1 D2) D3 = subsetMeet L D1 (subsetMeet L D2 D3) := by
  apply TARSKI.extensionality; intro q
  constructor
  · intro hq
    rcases (mem_subsetMeet_iff hI).mp hq with ⟨xy, z, _, hz, hxy, hz3, rfl⟩
    rcases (mem_subsetMeet_iff hI).mp hxy with ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    have hyz := LATTICE3.posetMeet_spec hI hy hz
    exact (mem_subsetMeet_iff hI).mpr ⟨x, LATTICE3.posetMeet L y z, hx, hyz.1, hx1,
      th37 hI hy hz hy2 hz3, posetMeet_assoc ht ha hI hx hy hz⟩
  · intro hq
    rcases (mem_subsetMeet_iff hI).mp hq with ⟨x, yz, hx, _, hx1, hyz, rfl⟩
    rcases (mem_subsetMeet_iff hI).mp hyz with ⟨y, z, hy, hz, hy2, hz3, rfl⟩
    have hxy := LATTICE3.posetMeet_spec hI hx hy
    exact (mem_subsetMeet_iff hI).mpr ⟨LATTICE3.posetMeet L x y, z, hxy.1, hz,
      th37 hI hx hy hx1 hy2, hz3, (posetMeet_assoc ht ha hI hx hy hz).symm⟩

/-- Cluster registration: `D1 "/\" D2` is non-empty when `D1` and `D2` are non-empty. -/
theorem subsetMeet_nonempty {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier)
    (hne1 : D1 ≠ (∅ : TarskiSet.{u})) (hne2 : D2 ≠ (∅ : TarskiSet.{u})) :
    subsetMeet L D1 D2 ≠ (∅ : TarskiSet.{u}) := by
  rcases XBOOLE_0.th7 hne1 with ⟨x, hx⟩
  rcases XBOOLE_0.th7 hne2 with ⟨y, hy⟩
  exact nonempty_of_mem (th37 hI (h1 x hx) (h2 y hy) hx hy)

/-- Cluster registration: `D1 "/\" D2` is directed when `D1` and `D2` are directed. -/
theorem subsetMeet_directed {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {D1 D2 : TarskiSet.{u}}
    (hd1 : WAYBEL_0.isDirected L D1) (hd2 : WAYBEL_0.isDirected L D2) :
    WAYBEL_0.isDirected L (subsetMeet L D1 D2) := by
  intro x y _ _ hxM hyM
  rcases (mem_subsetMeet_iff hI).mp hxM with ⟨x1, x2, hx1, hx2, hx1D, hx2D, rfl⟩
  rcases (mem_subsetMeet_iff hI).mp hyM with ⟨y1, y2, hy1, hy2, hy1D, hy2D, rfl⟩
  rcases hd1 x1 y1 hx1 hy1 hx1D hy1D with ⟨z1, hz1, hz1D, hx1z1, hy1z1⟩
  rcases hd2 x2 y2 hx2 hy2 hx2D hy2D with ⟨z2, hz2, hz2D, hx2z2, hy2z2⟩
  have hzm := LATTICE3.posetMeet_spec hI hz1 hz2
  exact ⟨LATTICE3.posetMeet L z1 z2, hzm.1, th37 hI hz1 hz2 hz1D hz2D,
    posetMeet_mono ht hI hx1 hx2 hz1 hz2 hx1z1 hx2z2,
    posetMeet_mono ht hI hy1 hy2 hz1 hz2 hy1z1 hy2z2⟩

/-- Cluster registration: `D1 "/\" D2` is filtered when `D1` and `D2` are filtered. -/
theorem subsetMeet_filtered {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {D1 D2 : TarskiSet.{u}}
    (hf1 : WAYBEL_0.isFiltered L D1) (hf2 : WAYBEL_0.isFiltered L D2) :
    WAYBEL_0.isFiltered L (subsetMeet L D1 D2) := by
  intro x y _ _ hxM hyM
  rcases (mem_subsetMeet_iff hI).mp hxM with ⟨x1, x2, hx1, hx2, hx1D, hx2D, rfl⟩
  rcases (mem_subsetMeet_iff hI).mp hyM with ⟨y1, y2, hy1, hy2, hy1D, hy2D, rfl⟩
  rcases hf1 x1 y1 hx1 hy1 hx1D hy1D with ⟨z1, hz1, hz1D, hz1x1, hz1y1⟩
  rcases hf2 x2 y2 hx2 hy2 hx2D hy2D with ⟨z2, hz2, hz2D, hz2x2, hz2y2⟩
  have hzm := LATTICE3.posetMeet_spec hI hz1 hz2
  exact ⟨LATTICE3.posetMeet L z1 z2, hzm.1, th37 hI hz1 hz2 hz1D hz2D,
    posetMeet_mono ht hI hz1 hz2 hx1 hx2 hz1x1 hz2x2,
    posetMeet_mono ht hI hz1 hz2 hy1 hy2 hz1y1 hz2y2⟩

/-- Cluster registration: `D1 "/\" D2` is lower when `D1` and `D2` are lower in a
reflexive antisymmetric `with_infima RelStr`. -/
theorem subsetMeet_lower {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L)
    (ht : ORDERS_2.isTransitive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {D1 D2 : TarskiSet.{u}}
    (hl1 : WAYBEL_0.isLower L D1) (hl2 : WAYBEL_0.isLower L D2) :
    WAYBEL_0.isLower L (subsetMeet L D1 D2) := by
  intro x y _ hy hxM hyx
  rcases (mem_subsetMeet_iff hI).mp hxM with ⟨a, b, haL, hbL, ha1, hb2, rfl⟩
  have hab := LATTICE3.posetMeet_spec hI haL hbL
  have hya : ORDERS_2.le L y a := ht _ _ _ hy hab.1 haL hyx hab.2.1
  have hyb : ORDERS_2.le L y b := ht _ _ _ hy hab.1 hbL hyx hab.2.2.1
  have hy1 : y ∈ D1 := hl1 a y haL hy ha1 hya
  have hy2 : y ∈ D2 := hl2 b y hbL hy hb2 hyb
  have h := th37 hI hy hy hy1 hy2
  rw [posetMeet_idem hr ha hI hy] at h
  exact h

/-- Mizar `YELLOW_4:42` (`Th42`): `{x} "/\" Y = { x "/\" y : y ∈ Y }`. -/
theorem th42 {L : RelStr.{u}} {Y x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    subsetMeet L (TARSKI.singleton x) Y =
      AXIOMS.sep L.carrier (fun q => ∃ y, y ∈ L.carrier ∧ y ∈ Y ∧ q = LATTICE3.posetMeet L x y) := by
  apply TARSKI.extensionality; intro q
  unfold subsetMeet
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hqL, a, b, _, hb, ha1, hbY, rfl⟩
    have hax := (TARSKI.def1 x a).mp ha1
    subst hax
    exact ⟨hqL, b, hb, hbY, rfl⟩
  · rintro ⟨hqL, b, hb, hbY, rfl⟩
    exact ⟨hqL, x, b, hx, hb, (TARSKI.def1 x x).mpr rfl, hbY, rfl⟩

/-- Mizar `YELLOW_4:43`: `A "/\" (B ∪ C) = (A "/\" B) ∪ (A "/\" C)`. -/
theorem th43 (L : RelStr.{u}) (A B C : TarskiSet.{u}) :
    subsetMeet L A (B ∪ C) = subsetMeet L A B ∪ subsetMeet L A C := by
  apply TARSKI.extensionality; intro q
  unfold subsetMeet
  rw [AXIOMS.sep_iff, XBOOLE_0.def3, AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hqL, x, y, hx, hy, hxA, hyBC, rfl⟩
    rcases (XBOOLE_0.def3 B C y).mp hyBC with hyB | hyC
    · exact Or.inl ⟨hqL, x, y, hx, hy, hxA, hyB, rfl⟩
    · exact Or.inr ⟨hqL, x, y, hx, hy, hxA, hyC, rfl⟩
  · rintro (⟨hqL, x, y, hx, hy, hxA, hyB, rfl⟩ | ⟨hqL, x, y, hx, hy, hxA, hyC, rfl⟩)
    · exact ⟨hqL, x, y, hx, hy, hxA, (XBOOLE_0.def3 B C y).mpr (Or.inl hyB), rfl⟩
    · exact ⟨hqL, x, y, hx, hy, hxA, (XBOOLE_0.def3 B C y).mpr (Or.inr hyC), rfl⟩

/-- Mizar `YELLOW_4:44`: `A ∪ (B "/\" C) ⊆ (A ∪ B) "/\" (A ∪ C)`. -/
theorem th44 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {A : TarskiSet.{u}} (hA : A ⊆ L.carrier) (B C : TarskiSet.{u}) :
    A ∪ subsetMeet L B C ⊆ subsetMeet L (A ∪ B) (A ∪ C) := by
  intro q hq
  rcases (XBOOLE_0.def3 A (subsetMeet L B C) q).mp hq with hqA | hqBC
  · have hqL : q ∈ L.carrier := hA q hqA
    have h := th37 hI hqL hqL ((XBOOLE_0.def3 A B q).mpr (Or.inl hqA))
      ((XBOOLE_0.def3 A C q).mpr (Or.inl hqA))
    rw [posetMeet_idem hr ha hI hqL] at h
    exact h
  · rcases (mem_subsetMeet_iff hI).mp hqBC with ⟨x, y, hx, hy, hxB, hyC, rfl⟩
    exact th37 hI hx hy ((XBOOLE_0.def3 A B x).mpr (Or.inr hxB))
      ((XBOOLE_0.def3 A C y).mpr (Or.inr hyC))

/-- Mizar `YELLOW_4:45`: if `A` is lower, then `(A ∪ B) "/\" (A ∪ C) ⊆ A ∪ (B "/\" C)`. -/
theorem th45 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {A : TarskiSet.{u}}
    (hlow : WAYBEL_0.isLower L A) (B C : TarskiSet.{u}) :
    subsetMeet L (A ∪ B) (A ∪ C) ⊆ A ∪ subsetMeet L B C := by
  intro q hq
  rcases (mem_subsetMeet_iff hI).mp hq with ⟨x, y, hx, hy, hxAB, hyAC, rfl⟩
  have hxy := LATTICE3.posetMeet_spec hI hx hy
  rcases (XBOOLE_0.def3 A B x).mp hxAB with hxA | hxB
  · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hlow x _ hx hxy.1 hxA hxy.2.1))
  · rcases (XBOOLE_0.def3 A C y).mp hyAC with hyA | hyC
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl (hlow y _ hy hxy.1 hyA hxy.2.2.1))
    · exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr (th37 hI hx hy hxB hyC))

/-- Mizar `YELLOW_4:Lm3`: `{x} "/\" {y} = {x "/\" y}`. -/
theorem lm3 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    subsetMeet L (TARSKI.singleton x) (TARSKI.singleton y) =
      TARSKI.singleton (LATTICE3.posetMeet L x y) := by
  apply TARSKI.extensionality; intro q
  rw [mem_subsetMeet_iff hI, TARSKI.def1]
  constructor
  · rintro ⟨u, v, _, _, hu, hv, rfl⟩
    rw [(TARSKI.def1 x u).mp hu, (TARSKI.def1 y v).mp hv]
  · rintro rfl
    exact ⟨x, y, hx, hy, (TARSKI.def1 x x).mpr rfl, (TARSKI.def1 y y).mpr rfl, rfl⟩

/-- Mizar `YELLOW_4:Lm4`: `{x} "/\" {y, z} = {x "/\" y, x "/\" z}`. -/
theorem lm4 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    subsetMeet L (TARSKI.singleton x) (TARSKI.upair y z) =
      TARSKI.upair (LATTICE3.posetMeet L x y) (LATTICE3.posetMeet L x z) := by
  apply TARSKI.extensionality; intro q
  rw [mem_subsetMeet_iff hI, TARSKI.def2]
  constructor
  · rintro ⟨u, v, _, _, hu, hv, rfl⟩
    rw [(TARSKI.def1 x u).mp hu]
    rcases (TARSKI.def2 y z v).mp hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, y, hx, hy, (TARSKI.def1 x x).mpr rfl, (TARSKI.def2 y z y).mpr (Or.inl rfl), rfl⟩
    · exact ⟨x, z, hx, hz, (TARSKI.def1 x x).mpr rfl, (TARSKI.def2 y z z).mpr (Or.inr rfl), rfl⟩

/-- Mizar `YELLOW_4:46`: `{x} "/\" {y} = {x "/\" y}`. -/
theorem th46 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {x y : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) :
    subsetMeet L (TARSKI.singleton x) (TARSKI.singleton y) =
      TARSKI.singleton (LATTICE3.posetMeet L x y) :=
  lm3 hI hx hy

/-- Mizar `YELLOW_4:47`: `{x} "/\" {y, z} = {x "/\" y, x "/\" z}`. -/
theorem th47 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {x y z : TarskiSet.{u}}
    (hx : x ∈ L.carrier) (hy : y ∈ L.carrier) (hz : z ∈ L.carrier) :
    subsetMeet L (TARSKI.singleton x) (TARSKI.upair y z) =
      TARSKI.upair (LATTICE3.posetMeet L x y) (LATTICE3.posetMeet L x z) :=
  lm4 hI hx hy hz

/-- Mizar `YELLOW_4:48`: monotonicity of `subsetMeet`. -/
theorem th48 {L : RelStr.{u}} {X1 X2 Y1 Y2 : TarskiSet.{u}}
    (h1 : X1 ⊆ Y1) (h2 : X2 ⊆ Y2) :
    subsetMeet L X1 X2 ⊆ subsetMeet L Y1 Y2 := by
  intro q hq
  rcases (AXIOMS.sep_iff _ _ _).mp hq with ⟨hqL, x, y, hx, hy, hx1, hy2, rfl⟩
  exact (AXIOMS.sep_iff _ _ _).mpr ⟨hqL, x, y, hx, hy, h1 x hx1, h2 y hy2, rfl⟩

/-- Mizar `YELLOW_4:49` (`Th49`): `A ∩ B ⊆ A "/\" B`. -/
theorem th49 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {A B : TarskiSet.{u}} (hA : A ⊆ L.carrier) :
    A ∩ B ⊆ subsetMeet L A B := by
  intro q hq
  have hq' := (XBOOLE_0.def4 A B q).mp hq
  have hqL : q ∈ L.carrier := hA q hq'.1
  have h := th37 hI hqL hqL hq'.1 hq'.2
  rw [posetMeet_idem hr ha hI hqL] at h
  exact h

/-- Mizar `YELLOW_4:50` (`Th50`): for lower subsets `A, B`, `A "/\" B = A ∩ B`. -/
theorem th50 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {A B : TarskiSet.{u}} (hA : A ⊆ L.carrier)
    (hlA : WAYBEL_0.isLower L A) (hlB : WAYBEL_0.isLower L B) :
    subsetMeet L A B = A ∩ B := by
  apply XBOOLE_0.def10.mpr
  refine ⟨fun q hq => ?_, th49 hr ha hI hA⟩
  rcases (mem_subsetMeet_iff hI).mp hq with ⟨x, y, hx, hy, hxA, hyB, rfl⟩
  have hm := LATTICE3.posetMeet_spec hI hx hy
  exact (XBOOLE_0.def4 A B _).mpr ⟨hlA x _ hx hm.1 hxA hm.2.1, hlB y _ hy hm.1 hyB hm.2.2.1⟩

/-- Mizar `YELLOW_4:51`: if `D is_<=_than x`, then `{x} "/\" D = D`. -/
theorem th51 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ha : ORDERS_2.isAntisymmetric L)
    (hI : LATTICE3.withInfima L) {D x : TarskiSet.{u}} (hD : D ⊆ L.carrier)
    (hx : x ∈ L.carrier) (hge : LATTICE3.isSetLEThan L D x) :
    subsetMeet L (TARSKI.singleton x) D = D := by
  apply TARSKI.extensionality; intro q
  rw [mem_subsetMeet_iff hI]
  constructor
  · rintro ⟨a, b, _, hb, ha1, hbD, rfl⟩
    rw [(TARSKI.def1 x a).mp ha1]
    have hbx : ORDERS_2.le L b x := hge b hb hbD
    have hm := LATTICE3.posetMeet_spec hI hx hb
    have heq : LATTICE3.posetMeet L x b = b :=
      ha _ _ hm.1 hb hm.2.2.1 (hm.2.2.2 b hb hbx (hr b hb))
    rw [heq]; exact hbD
  · intro hqD
    have hq : q ∈ L.carrier := hD q hqD
    have hqx : ORDERS_2.le L q x := hge q hq hqD
    have hm := LATTICE3.posetMeet_spec hI hx hq
    have heq : LATTICE3.posetMeet L x q = q :=
      ha _ _ hm.1 hq hm.2.2.1 (hm.2.2.2 q hq hqx (hr q hq))
    exact ⟨x, q, hx, hq, (TARSKI.def1 x x).mpr rfl, hqD, heq.symm⟩

/-- Mizar `YELLOW_4:52`: `{x} "/\" D is_<=_than x`. -/
theorem th52 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) (D : TarskiSet.{u})
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    LATTICE3.isSetLEThan L (subsetMeet L (TARSKI.singleton x) D) x := by
  intro q _ hq
  rcases (mem_subsetMeet_iff hI).mp hq with ⟨a, b, _, hb, ha1, _, rfl⟩
  rw [(TARSKI.def1 x a).mp ha1]
  exact (LATTICE3.posetMeet_spec hI hx hb).2.1

/-- Mizar `YELLOW_4:53`: `sup ({x} "/\" X) ≤ x "/\" sup X` when both sups exist. -/
theorem th53 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {X x : TarskiSet.{u}} (hx : x ∈ L.carrier)
    (hsup1 : YELLOW_0.exSupOf (subsetMeet L (TARSKI.singleton x) X) L)
    (hsup2 : YELLOW_0.exSupOf X L) :
    ORDERS_2.le L (YELLOW_0.sup (subsetMeet L (TARSKI.singleton x) X) L)
      (LATTICE3.posetMeet L x (YELLOW_0.sup X L)) := by
  have hs2 := YELLOW_0.def9 hsup2
  have hs1 := YELLOW_0.def9 hsup1
  have hm := LATTICE3.posetMeet_spec hI hx hs2.1
  refine hs1.2.2.1 _ hm.1 (fun q _ hq => ?_)
  rcases (mem_subsetMeet_iff hI).mp hq with ⟨a, b, _, hb, ha1, hbX, rfl⟩
  rw [(TARSKI.def1 x a).mp ha1]
  have hxb := LATTICE3.posetMeet_spec hI hx hb
  exact hm.2.2.2 _ hxb.1 hxb.2.1 (ht _ _ _ hxb.1 hb hs2.1 hxb.2.2.1 (hs2.2.1 b hb hbX))

/-- Mizar `YELLOW_4:54` (`Th54`): in a complete transitive antisymmetric `RelStr`,
if `B` is non-empty then `inf (A "/\" B) is_<=_than A`. -/
theorem th54 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {A B : TarskiSet.{u}} (hB : B ⊆ L.carrier) (hBne : B ≠ (∅ : TarskiSet.{u})) :
    LATTICE3.isLEThan L (YELLOW_0.inf (subsetMeet L A B) L) A := by
  have hinf := (YELLOW_0.th17 hc ha (subsetMeet L A B)).2
  have hi := YELLOW_0.def10 hinf
  intro a haL haA
  rcases th38 hI hB hBne a haL haA with ⟨c, hcL, hcM, hca⟩
  exact ht _ c a hi.1 hcL haL (hi.2.1 c hcL hcM) hca

/-- Mizar `YELLOW_4:55` (`Th55`): if `a is_<=_than A` and `b is_<=_than B`,
then `a "/\" b is_<=_than A "/\" B`. -/
theorem th55 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hI : LATTICE3.withInfima L)
    {a b A B : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier)
    (haA : LATTICE3.isLEThan L a A) (hbB : LATTICE3.isLEThan L b B) :
    LATTICE3.isLEThan L (LATTICE3.posetMeet L a b) (subsetMeet L A B) := by
  intro q _ hq
  rcases (mem_subsetMeet_iff hI).mp hq with ⟨x, y, hx, hy, hxA, hyB, rfl⟩
  exact posetMeet_mono ht hI haL hbL hx hy (haA x hx hxA) (hbB y hy hyB)

/-- Mizar `YELLOW_4:56`: if `A is_<=_than a` and `B is_<=_than b`,
then `A "/\" B is_<=_than a "/\" b`. -/
theorem th56 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hI : LATTICE3.withInfima L)
    {a b A B : TarskiSet.{u}} (haL : a ∈ L.carrier) (hbL : b ∈ L.carrier)
    (haA : LATTICE3.isSetLEThan L A a) (hbB : LATTICE3.isSetLEThan L B b) :
    LATTICE3.isSetLEThan L (subsetMeet L A B) (LATTICE3.posetMeet L a b) := by
  intro q _ hq
  rcases (mem_subsetMeet_iff hI).mp hq with ⟨x, y, hx, hy, hxA, hyB, rfl⟩
  exact posetMeet_mono ht hI hx hy haL hbL (haA x hx hxA) (hbB y hy hyB)

/-- Mizar `YELLOW_4:57`: in a complete poset, for non-empty `A, B`,
`inf (A "/\" B) = inf A "/\" inf B`. -/
theorem th57 {L : RelStr.{u}} (hc : LATTICE3.isCompletePoset L) (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {A B : TarskiSet.{u}} (hA : A ⊆ L.carrier) (hB : B ⊆ L.carrier)
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.inf (subsetMeet L A B) L =
      LATTICE3.posetMeet L (YELLOW_0.inf A L) (YELLOW_0.inf B L) := by
  have hiA := YELLOW_0.def10 (YELLOW_0.th17 hc ha A).2
  have hiB := YELLOW_0.def10 (YELLOW_0.th17 hc ha B).2
  have hiAB := YELLOW_0.def10 (YELLOW_0.th17 hc ha (subsetMeet L A B)).2
  have hm := LATTICE3.posetMeet_spec hI hiA.1 hiB.1
  have h1 : ORDERS_2.le L (LATTICE3.posetMeet L (YELLOW_0.inf A L) (YELLOW_0.inf B L))
      (YELLOW_0.inf (subsetMeet L A B) L) :=
    hiAB.2.2.1 _ hm.1 (th55 ht hI hiA.1 hiB.1 hiA.2.1 hiB.2.1)
  have hA_ge : ORDERS_2.le L (YELLOW_0.inf (subsetMeet L A B) L) (YELLOW_0.inf A L) :=
    hiA.2.2.1 _ hiAB.1 (th54 hc ht ha hI hB hBne)
  have hB_ge : ORDERS_2.le L (YELLOW_0.inf (subsetMeet L A B) L) (YELLOW_0.inf B L) := by
    rw [subsetMeet_comm ha hI A B]
    exact hiB.2.2.1 _ (by rw [subsetMeet_comm ha hI B A]; exact hiAB.1) (th54 hc ht ha hI hA hAne)
  have h2 : ORDERS_2.le L (YELLOW_0.inf (subsetMeet L A B) L)
      (LATTICE3.posetMeet L (YELLOW_0.inf A L) (YELLOW_0.inf B L)) :=
    hm.2.2.2 _ hiAB.1 hA_ge hB_ge
  exact ha _ _ hiAB.1 hm.1 h2 h1

/-- Mizar `YELLOW_4:58`: in `InclPoset (Ids L)` for a `Semilattice`,
`x "/\" y = x1 "/\" y1`. -/
theorem th58 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (ha : ORDERS_2.isAntisymmetric L) (hI : LATTICE3.withInfima L)
    {X Y : TarskiSet.{u}}
    (hX : X ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier)
    (hY : Y ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier) :
    LATTICE3.posetMeet (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) X Y =
      subsetMeet L X Y := by
  have hIdX : WAYBEL_0.isIdeal L X := YELLOW_2.th41.mp hX
  have hIdY : WAYBEL_0.isIdeal L Y := YELLOW_2.th41.mp hY
  have hLne : ¬ STRUCT_0.isEmpty L.toOneSorted := by
    rcases XBOOLE_0.th7 hIdX.2.1 with ⟨x, hx⟩
    exact nonempty_of_mem (hIdX.1 x hx)
  rw [YELLOW_2.th43 hLne hI ⟨hr, ht, ha⟩ hX hY]
  exact (th50 hr ha hI hIdX.1 hIdX.2.2.1 hIdY.2.2.1).symm

/-- Mizar `YELLOW_4:59`: if `Y` is non-empty, `X ⊆ uparrow (X "/\" Y)`. -/
theorem th59 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {X Y : TarskiSet.{u}}
    (hX : X ⊆ L.carrier) (hY : Y ⊆ L.carrier) (hYne : Y ≠ (∅ : TarskiSet.{u})) :
    X ⊆ WAYBEL_0.uparrow L (subsetMeet L X Y) := by
  rcases XBOOLE_0.th7 hYne with ⟨y, hyY⟩
  have hy : y ∈ L.carrier := hY y hyY
  intro x hxX
  have hx : x ∈ L.carrier := hX x hxX
  have hm := LATTICE3.posetMeet_spec hI hx hy
  exact (WAYBEL_0.def16 hx).mpr ⟨LATTICE3.posetMeet L x y, hm.1, hm.2.1, th37 hI hx hy hxX hyY⟩

/-- Mizar `YELLOW_4:60`: for `D ⊆ [:L, L:]`,
`⋃ { {x} "/\" proj2 D : x ∈ proj1 D } = proj1 D "/\" proj2 D`. -/
theorem th60 {L : RelStr.{u}} (hI : LATTICE3.withInfima L) {D : TarskiSet.{u}}
    (hD : D ⊆ ZFMISC_1.product L.carrier L.carrier) :
    TARSKI.union (AXIOMS.sep (ZFMISC_1.bool L.carrier) (fun X =>
      ∃ x, x ∈ L.carrier ∧ x ∈ XTUPLE_0.proj1 D ∧
        X = subsetMeet L (TARSKI.singleton x) (XTUPLE_0.proj2 D))) =
      subsetMeet L (XTUPLE_0.proj1 D) (XTUPLE_0.proj2 D) := by
  have hp1sub : XTUPLE_0.proj1 D ⊆ L.carrier := by
    intro x hx
    rcases (RELAT_1.dom_iff D x).mp hx with ⟨y, hxy⟩
    exact (ZFMISC_1.th87.mp (hD _ hxy)).1
  apply TARSKI.extensionality; intro q
  rw [TARSKI.def4, mem_subsetMeet_iff hI]
  constructor
  · rintro ⟨X, hqX, hX⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp hX).2 with ⟨x, hxL, hx1, rfl⟩
    rcases (mem_subsetMeet_iff hI).mp hqX with ⟨a, b, _, hb, ha, hb2, rfl⟩
    rw [(TARSKI.def1 x a).mp ha]
    exact ⟨x, b, hxL, hb, hx1, hb2, rfl⟩
  · rintro ⟨x, y, hx, hy, hx1, hy2, rfl⟩
    refine ⟨subsetMeet L (TARSKI.singleton x) (XTUPLE_0.proj2 D),
      th37 hI hx hy ((TARSKI.def1 x x).mpr rfl) hy2,
      (AXIOMS.sep_iff _ _ _).mpr ⟨(ZFMISC_1.def1 L.carrier _).mpr (subsetMeet_sub L _ _),
        x, hp1sub x hx1, hx1, rfl⟩⟩

/-- Mizar `YELLOW_4:61` (`Th61`):
`downarrow ((downarrow D1) "/\" (downarrow D2)) ⊆ downarrow (D1 "/\" D2)`. -/
theorem th61 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hI : LATTICE3.withInfima L)
    (D1 D2 : TarskiSet.{u}) :
    WAYBEL_0.downarrow L (subsetMeet L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2)) ⊆
      WAYBEL_0.downarrow L (subsetMeet L D1 D2) := by
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.downarrow_sub L _ q hq
  rcases (WAYBEL_0.def15 hqL).mp hq with ⟨c, hcL, hqc, hcM⟩
  rcases (mem_subsetMeet_iff hI).mp hcM with ⟨x, y, hx, hy, hxD1, hyD2, rfl⟩
  rcases (WAYBEL_0.def15 hx).mp hxD1 with ⟨a, haL, hxa, ha1⟩
  rcases (WAYBEL_0.def15 hy).mp hyD2 with ⟨b, hbL, hyb, hb2⟩
  have hab := LATTICE3.posetMeet_spec hI haL hbL
  have hle : ORDERS_2.le L (LATTICE3.posetMeet L x y) (LATTICE3.posetMeet L a b) :=
    posetMeet_mono ht hI hx hy haL hbL hxa hyb
  exact (WAYBEL_0.def15 hqL).mpr ⟨LATTICE3.posetMeet L a b, hab.1,
    ht q _ _ hqL hcL hab.1 hqc hle, th37 hI haL hbL ha1 hb2⟩

/-- Mizar `YELLOW_4:62`: in a `Semilattice`,
`downarrow ((downarrow D1) "/\" (downarrow D2)) = downarrow (D1 "/\" D2)`. -/
theorem th62 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier) :
    WAYBEL_0.downarrow L (subsetMeet L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2)) =
      WAYBEL_0.downarrow L (subsetMeet L D1 D2) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨th61 ht hI D1 D2, ?_⟩
  have hsub : subsetMeet L D1 D2 ⊆ subsetMeet L (WAYBEL_0.downarrow L D1) (WAYBEL_0.downarrow L D2) :=
    th48 (WAYBEL_0.th16 hr h1).1 (WAYBEL_0.th16 hr h2).1
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.downarrow_sub L _ q hq
  rcases (WAYBEL_0.def15 hqL).mp hq with ⟨c, hcL, hqc, hcM⟩
  exact (WAYBEL_0.def15 hqL).mpr ⟨c, hcL, hqc, hsub c hcM⟩

/-- Mizar `YELLOW_4:63` (`Th63`):
`uparrow ((uparrow D1) "/\" (uparrow D2)) ⊆ uparrow (D1 "/\" D2)`. -/
theorem th63 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L) (hI : LATTICE3.withInfima L)
    (D1 D2 : TarskiSet.{u}) :
    WAYBEL_0.uparrow L (subsetMeet L (WAYBEL_0.uparrow L D1) (WAYBEL_0.uparrow L D2)) ⊆
      WAYBEL_0.uparrow L (subsetMeet L D1 D2) := by
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.uparrow_sub L _ q hq
  rcases (WAYBEL_0.def16 hqL).mp hq with ⟨c, hcL, hcq, hcM⟩
  rcases (mem_subsetMeet_iff hI).mp hcM with ⟨x, y, hx, hy, hxU1, hyU2, rfl⟩
  rcases (WAYBEL_0.def16 hx).mp hxU1 with ⟨a, haL, hax, ha1⟩
  rcases (WAYBEL_0.def16 hy).mp hyU2 with ⟨b, hbL, hby, hb2⟩
  have hab := LATTICE3.posetMeet_spec hI haL hbL
  have hle : ORDERS_2.le L (LATTICE3.posetMeet L a b) (LATTICE3.posetMeet L x y) :=
    posetMeet_mono ht hI haL hbL hx hy hax hby
  exact (WAYBEL_0.def16 hqL).mpr ⟨LATTICE3.posetMeet L a b, hab.1,
    ht _ _ q hab.1 hcL hqL hle hcq, th37 hI haL hbL ha1 hb2⟩

/-- Mizar `YELLOW_4:64`: in a `Semilattice`,
`uparrow ((uparrow D1) "/\" (uparrow D2)) = uparrow (D1 "/\" D2)`. -/
theorem th64 {L : RelStr.{u}} (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    (hI : LATTICE3.withInfima L) {D1 D2 : TarskiSet.{u}}
    (h1 : D1 ⊆ L.carrier) (h2 : D2 ⊆ L.carrier) :
    WAYBEL_0.uparrow L (subsetMeet L (WAYBEL_0.uparrow L D1) (WAYBEL_0.uparrow L D2)) =
      WAYBEL_0.uparrow L (subsetMeet L D1 D2) := by
  apply XBOOLE_0.def10.mpr
  refine ⟨th63 ht hI D1 D2, ?_⟩
  have hsub : subsetMeet L D1 D2 ⊆ subsetMeet L (WAYBEL_0.uparrow L D1) (WAYBEL_0.uparrow L D2) :=
    th48 (WAYBEL_0.th16 hr h1).2 (WAYBEL_0.th16 hr h2).2
  intro q hq
  have hqL : q ∈ L.carrier := WAYBEL_0.uparrow_sub L _ q hq
  rcases (WAYBEL_0.def16 hqL).mp hq with ⟨c, hcL, hcq, hcM⟩
  exact (WAYBEL_0.def16 hqL).mpr ⟨c, hcL, hcq, hsub c hcM⟩

end YELLOW_4
