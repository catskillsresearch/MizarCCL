module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_4
public import MizarCCL.FUNCOP_1
public import MizarCCL.BINOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.SETWISEO
public import MizarCCL.SETWOP_2
public import MizarCCL.STRUCT_0
public import MizarCCL.LATTICES
public import MizarCCL.FILTER_0

/-!
# LATTICE2 — Finite Joins and Meets, Dual Lattices, and Heyting Lattices

Lean 4 translation of Mizar `LATTICE2` (`vendor/mml/lattice2.miz`).
-/

@[expose] public section

namespace LATTICE2

universe u

-- ============================================================================
-- Helper lemmas for function restriction and override (LATTICE2:1–10)
-- ============================================================================

/-- Nonempty carrier inequality from `¬ STRUCT_0.isEmpty L.toOneSorted`. -/
theorem ne_empty_of_not_isEmpty {L : LATTICES.LattStr.{u}}
    (hne : ¬ STRUCT_0.isEmpty L.toOneSorted) : L.carrier ≠ ∅ :=
  hne

private theorem mem_of_isElement {X x : TarskiSet.{u}}
    (hX : X ≠ ∅) (hx : SUBSET_1.isElement x X) : x ∈ X :=
  SUBSET_1.isElement_mem (fun h => hX (XBOOLE_0.empty_eq h)) hx

private theorem mem_of_Fin {A B x : TarskiSet.{u}}
    (hB : B ∈ FINSUB_1.Fin A) (hxB : x ∈ B) : x ∈ A :=
  ((FINSUB_1.def5 A B).mp hB).1 x hxB

/-- `LATTICE2:1` (`Th1`): `dom (g|B) = B` for `g : A → C` (with `C ≠ ∅`) and `B ⊆ A`. -/
theorem th1 {A C B g : TarskiSet.{u}} (hC : C ≠ ∅)
    (hBA : B ⊆ A) (hg : FUNCT_2.isFunctionOf g A C) :
    RELAT_1.dom (RELAT_1.restrict g B) = B := by
  have hdom : RELAT_1.dom g = A := hg.2.1 hC
  exact RELAT_1.th62 (by rw [hdom]; exact hBA)

/-- `LATTICE2:2` (`Th2`): `f|B = g|B ↔ ∀ x ∈ B, g.x = f.x`. -/
theorem th2 {A C B f g : TarskiSet.{u}} (hC : C ≠ ∅)
    (hBA : B ⊆ A) (hf : FUNCT_2.isFunctionOf f A C) (hg : FUNCT_2.isFunctionOf g A C) :
    RELAT_1.restrict f B = RELAT_1.restrict g B ↔
      ∀ x, x ∈ B → FUNCT_1.apply g x = FUNCT_1.apply f x := by
  have hdomf : RELAT_1.dom (RELAT_1.restrict f B) = B := th1 hC hBA hf
  have hdomg : RELAT_1.dom (RELAT_1.restrict g B) = B := th1 hC hBA hg
  have hfnf : FUNCT_1.isFunction (RELAT_1.restrict f B) := FUNCT_1.restrict_isFunction hf.1.1
  have hfng : FUNCT_1.isFunction (RELAT_1.restrict g B) := FUNCT_1.restrict_isFunction hg.1.1
  constructor
  · intro heq x hxB
    have h1 : FUNCT_1.apply (RELAT_1.restrict f B) x = FUNCT_1.apply f x :=
      FUNCT_1.th49 hf.1.1.2 hxB
    have h2 : FUNCT_1.apply (RELAT_1.restrict g B) x = FUNCT_1.apply g x :=
      FUNCT_1.th49 hg.1.1.2 hxB
    rw [← h2, ← heq, h1]
  · intro hall
    apply FUNCT_1.th2 hfnf hfng
    · rw [hdomf, hdomg]
    · intro x hx
      have hxB : x ∈ B := by rwa [hdomf] at hx
      rw [FUNCT_1.th49 hf.1.1.2 hxB, FUNCT_1.th49 hg.1.1.2 hxB]
      exact (hall x hxB).symm

/-- `LATTICE2:3` (`Th3`): `f +* g|B` is a function from `A` to `C`. -/
theorem th3 {A C f g B : TarskiSet.{u}} (hC : C ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A C) (hg : FUNCT_2.isFunctionOf g A C) :
    FUNCT_2.isFunctionOf (FUNCT_4.override f (RELAT_1.restrict g B)) A C := by
  have hfn : FUNCT_1.isFunction (FUNCT_4.override f (RELAT_1.restrict g B)) :=
    (FUNCT_4.def1 f (RELAT_1.restrict g B)).1
  have hdomf : RELAT_1.dom f = A := hf.2.1 hC
  have hdomg : RELAT_1.dom g = A := hg.2.1 hC
  have hsub_dom : RELAT_1.dom (RELAT_1.restrict g B) ⊆ A := by
    rw [RELAT_1.th61, hdomg]
    exact XBOOLE_1.th17
  have hdom_ov : RELAT_1.dom (FUNCT_4.override f (RELAT_1.restrict g B)) = A := by
    rw [(FUNCT_4.def1 f (RELAT_1.restrict g B)).2.1, hdomf, XBOOLE_0.union_comm]
    exact XBOOLE_1.th12 hsub_dom
  have hrng_ov : RELAT_1.rng (FUNCT_4.override f (RELAT_1.restrict g B)) ⊆ C := by
    intro y hy
    have hsub := FUNCT_4.th17 hf.1.1 (FUNCT_1.restrict_isFunction hg.1.1) y hy
    rcases (XBOOLE_0.def3 _ _ _).mp hsub with hyf | hyg
    · exact FUNCT_2.functionOf_rng_sub hf y hyf
    · exact FUNCT_2.functionOf_rng_sub hg y (RELAT_1.th70 y hyg)
  have hrel : RELSET_1.isRelationOf (FUNCT_4.override f (RELAT_1.restrict g B)) A C := by
    intro z hz
    have ⟨x, y, hxy⟩ := hfn.1 z hz
    subst hxy
    have hx : x ∈ A := by
      rw [← hdom_ov]
      exact (RELAT_1.dom_iff (FUNCT_4.override f (RELAT_1.restrict g B)) x).mpr ⟨y, hz⟩
    have hy : y ∈ C :=
      hrng_ov y ((RELAT_1.rng_iff (FUNCT_4.override f (RELAT_1.restrict g B)) y).mpr ⟨x, hz⟩)
    exact ZFMISC_1.th87.mpr ⟨hx, hy⟩
  exact ⟨⟨hfn, hrel⟩, fun _ => hdom_ov, fun hCe => absurd hCe hC⟩

/-- `LATTICE2:4` (`Th4`): `g|B +* f = f`. -/
theorem th4 {A C f g B : TarskiSet.{u}} (hC : C ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A C) (hg : FUNCT_2.isFunctionOf g A C) :
    FUNCT_4.override (RELAT_1.restrict g B) f = f := by
  have hdomf : RELAT_1.dom f = A := hf.2.1 hC
  have hdomg : RELAT_1.dom g = A := hg.2.1 hC
  have hsub : RELAT_1.dom (RELAT_1.restrict g B) ⊆ RELAT_1.dom f := by
    rw [RELAT_1.th61, hdomg, hdomf]
    exact XBOOLE_1.th17
  exact FUNCT_4.th19 hf.1.1 hsub

/-- `LATTICE2:5` (`Th5`): `g ⊆ f → f +* g = f`. -/
theorem th5 {f g : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (_hg : FUNCT_1.isFunction g)
    (hgf : g ⊆ f) :
    FUNCT_4.override f g = f := by
  have hsub_dom : RELAT_1.dom g ⊆ RELAT_1.dom f := (RELAT_1.th11 hgf).1
  have hfn : FUNCT_1.isFunction (FUNCT_4.override f g) := (FUNCT_4.def1 f g).1
  apply FUNCT_1.th2 hfn hf
  · rw [(FUNCT_4.def1 f g).2.1, XBOOLE_0.union_comm]
    exact XBOOLE_1.th12 hsub_dom
  · intro x hx
    rw [(FUNCT_4.def1 f g).2.1] at hx
    rcases Classical.em (x ∈ RELAT_1.dom g) with hxg | hxg
    · rw [FUNCT_4.th13 hxg]
      have hpair : TARSKI.pair x (FUNCT_1.apply g x) ∈ g := FUNCT_1.def2.1 hxg
      have hpair_f : TARSKI.pair x (FUNCT_1.apply g x) ∈ f := hgf _ hpair
      have hpair_fa : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := FUNCT_1.def2.1 (hsub_dom x hxg)
      exact hf.2 x (FUNCT_1.apply g x) (FUNCT_1.apply f x) hpair_f hpair_fa
    · rw [FUNCT_4.th11 hxg]

/-- `LATTICE2:6`: `f +* f|B = f`. -/
theorem th6 {f B : TarskiSet.{u}} (hf : FUNCT_1.isFunction f) :
    FUNCT_4.override f (RELAT_1.restrict f B) = f :=
  th5 hf (FUNCT_1.restrict_isFunction hf) RELAT_1.th59

/-- `LATTICE2:7` (`Th7`): `(∀ x ∈ B, g.x = f.x) → f +* g|B = f`. -/
theorem th7 {A C B f g : TarskiSet.{u}} (hC : C ≠ ∅)
    (hBA : B ⊆ A) (hf : FUNCT_2.isFunctionOf f A C) (hg : FUNCT_2.isFunctionOf g A C)
    (hall : ∀ x, x ∈ B → FUNCT_1.apply g x = FUNCT_1.apply f x) :
    FUNCT_4.override f (RELAT_1.restrict g B) = f := by
  have heq : RELAT_1.restrict f B = RELAT_1.restrict g B := (th2 hC hBA hf hg).mpr hall
  rw [← heq]
  exact th6 hf.1.1

/-- `LATTICE2:8`: `g|B +* f = f` (specialized to `B ⊆ A`). -/
theorem th8 {A C B f g : TarskiSet.{u}} (hC : C ≠ ∅)
    (_hBA : B ⊆ A) (hf : FUNCT_2.isFunctionOf f A C) (hg : FUNCT_2.isFunctionOf g A C) :
    FUNCT_4.override (RELAT_1.restrict g B) f = f :=
  th4 hC hf hg

/-- `LATTICE2:9` (`Th9`): `dom (g|B) = B` for `B ∈ Fin A`. -/
theorem th9 {A C B g : TarskiSet.{u}} (hC : C ≠ ∅)
    (hB : B ∈ FINSUB_1.Fin A) (hg : FUNCT_2.isFunctionOf g A C) :
    RELAT_1.dom (RELAT_1.restrict g B) = B :=
  th1 hC ((FINSUB_1.def5 A B).mp hB).1 hg

/-- `LATTICE2:10` (`Th10`): `(∀ x ∈ B, g.x = f.x) → f +* g|B = f` for `B ∈ Fin A`. -/
theorem th10 {A C B f g : TarskiSet.{u}} (hC : C ≠ ∅)
    (hB : B ∈ FINSUB_1.Fin A) (hf : FUNCT_2.isFunctionOf f A C) (hg : FUNCT_2.isFunctionOf g A C)
    (hall : ∀ x, x ∈ B → FUNCT_1.apply g x = FUNCT_1.apply f x) :
    FUNCT_4.override f (RELAT_1.restrict g B) = f :=
  th7 hC ((FINSUB_1.def5 A B).mp hB).1 hf hg hall

-- ============================================================================
-- Absorption and Dual Lattices (LATTICE2:Def1, Th11, Def2, Th12–Th13)
-- ============================================================================

/-- `LATTICE2:Def1`: binary operation `o` absorbs `o'` on `D`:
    `∀ x y ∈ D, o.(x, o'.(x, y)) = x`. -/
def absorbs (o o' D : TarskiSet.{u}) : Prop :=
  ∀ x y, x ∈ D → y ∈ D → BINOP_1.apply2 o x (BINOP_1.apply2 o' x y) = x

/-- `LATTICE2:11` (`Th11`): algebraic characterization of `Lattice-like` via commutativity,
    associativity, and absorption. -/
theorem th11 {L : LATTICES.LattStr.{u}}
    (hjc : BINOP_1.isCommutative L.L_join L.carrier)
    (hja : BINOP_1.isAssociative L.L_join L.carrier)
    (hmc : BINOP_1.isCommutative L.L_meet L.carrier)
    (hma : BINOP_1.isAssociative L.L_meet L.carrier)
    (hja_abs : absorbs L.L_join L.L_meet L.carrier)
    (hma_abs : absorbs L.L_meet L.L_join L.carrier) :
    LATTICES.isLatticeLike L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact hjc a b (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)
  · intro a b c ha hb hc
    exact hja a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)
      (SUBSET_1.isElement_of hc)
  · intro a b ha hb
    have h1 : BINOP_1.apply2 L.L_meet a b = BINOP_1.apply2 L.L_meet b a :=
      hmc a b (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)
    have hba_el : SUBSET_1.isElement (BINOP_1.apply2 L.L_meet b a) L.carrier :=
      BINOP_1.apply2_binop_isElement L.hMeet
        (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of ha)
    have h2 : BINOP_1.apply2 L.L_join (BINOP_1.apply2 L.L_meet b a) b =
        BINOP_1.apply2 L.L_join b (BINOP_1.apply2 L.L_meet b a) :=
      hjc (BINOP_1.apply2 L.L_meet b a) b hba_el (SUBSET_1.isElement_of hb)
    change BINOP_1.apply2 L.L_join (BINOP_1.apply2 L.L_meet a b) b = b
    rw [h1, h2]
    exact hja_abs b a hb ha
  · intro a b ha hb
    exact hmc a b (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)
  · intro a b c ha hb hc
    exact hma a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb)
      (SUBSET_1.isElement_of hc)
  · intro a b ha hb
    exact hma_abs a b ha hb

/-- `LATTICE2:Def2`: the dual lattice structure `L.:`, swapping `L_join` and `L_meet`. -/
def dual (L : LATTICES.LattStr.{u}) : LATTICES.LattStr.{u} where
  carrier := L.carrier
  L_join := L.L_meet
  L_meet := L.L_join
  hJoin := L.hMeet
  hMeet := L.hJoin

/-- `LATTICE2:12`: carrier, join, and meet of the dual `L.:`. -/
theorem th12 (L : LATTICES.LattStr.{u}) :
    L.carrier = (dual L).carrier ∧
    L.L_join = (dual L).L_meet ∧
    L.L_meet = (dual L).L_join :=
  ⟨rfl, rfl, rfl⟩

/-- `LATTICE2:13`: `(L.:).: = L`. -/
theorem th13 (L : LATTICES.LattStr.{u}) :
    dual (dual L) = L := by
  cases L
  rfl

-- ============================================================================
-- General Lattices: Bottom/Top, Unity, Distributivity, Absorption (LATTICE2:14–27)
-- ============================================================================

private theorem join_mem {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.join L.toJoinSemiLattStr a b ∈ L.carrier :=
  mem_of_isElement (ne_empty_of_not_isEmpty hL.1)
    (BINOP_1.apply2_binop_isElement L.hJoin
      (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb))

private theorem meet_mem {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr a b ∈ L.carrier :=
  mem_of_isElement (ne_empty_of_not_isEmpty hL.1)
    (BINOP_1.apply2_binop_isElement L.hMeet
      (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb))

private theorem join_comm_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isCommutative L.L_join L.carrier :=
  fun a b ha hb =>
    hL.2.1 a b (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) ha)
      (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) hb)

private theorem join_assoc_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isAssociative L.L_join L.carrier :=
  fun a b c ha hb hc =>
    hL.2.2.1 a b c (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) ha)
      (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) hb)
      (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) hc)

private theorem join_idemp_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isIdempotent L.L_join L.carrier :=
  fun _a ha =>
    LATTICES.join_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1
      (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) ha)

private theorem meet_comm_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isCommutative L.L_meet L.carrier :=
  fun a b ha hb =>
    hL.2.2.2.2.1 a b (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) ha)
      (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) hb)

private theorem meet_assoc_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isAssociative L.L_meet L.carrier :=
  fun a b c ha hb hc =>
    hL.2.2.2.2.2.1 a b c (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) ha)
      (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) hb)
      (mem_of_isElement (ne_empty_of_not_isEmpty hL.1) hc)

private theorem bot_mem {L : LATTICES.LattStr.{u}}
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    LATTICES.Bottom L.toMeetSemiLattStr ∈ L.carrier :=
  (LATTICES.Bottom_spec hLB).1

private theorem top_mem {L : LATTICES.LattStr.{u}}
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    LATTICES.Top L.toJoinSemiLattStr ∈ L.carrier :=
  (LATTICES.Top_spec hUB).1

/-- `LATTICE2:14` (`Th14`): if `∀ v, u \/ v = v`, then `u = Bottom L`. -/
theorem th14 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {u : TarskiSet.{u}} (hu : u ∈ L.carrier)
    (h : ∀ v, v ∈ L.carrier → LATTICES.join L.toJoinSemiLattStr u v = v) :
    u = LATTICES.Bottom L.toMeetSemiLattStr := by
  have hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr := by
    refine ⟨u, hu, fun a ha => ?_⟩
    have hle : LATTICES.le L.toJoinSemiLattStr u a := h a ha
    have hm : LATTICES.meet L.toMeetSemiLattStr u a = u :=
      (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hu ha).mp hle
    exact ⟨hm, (hL.2.2.2.2.1 a u ha hu).trans hm⟩
  have hbot : LATTICES.Bottom L.toMeetSemiLattStr ∈ L.carrier := bot_mem hLB
  have h1 : LATTICES.join L.toJoinSemiLattStr u (LATTICES.Bottom L.toMeetSemiLattStr) =
      LATTICES.Bottom L.toMeetSemiLattStr := h _ hbot
  have h2 : LATTICES.join L.toJoinSemiLattStr u (LATTICES.Bottom L.toMeetSemiLattStr) = u := by
    rw [hL.2.1 u (LATTICES.Bottom L.toMeetSemiLattStr) hu hbot]
    exact LATTICES.th14 hL hLB hu
  exact h2.symm.trans h1

/-- `LATTICE2:15` (`Th15`): if `∀ v, (the L_join of L).(u, v) = v`, then `u = Bottom L`. -/
theorem th15 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {u : TarskiSet.{u}} (hu : u ∈ L.carrier)
    (h : ∀ v, v ∈ L.carrier → BINOP_1.apply2 L.L_join u v = v) :
    u = LATTICES.Bottom L.toMeetSemiLattStr :=
  th14 hL hu h

/-- `LATTICE2:16` (`Th16`): if `∀ v, u /\ v = v`, then `u = Top L`. -/
theorem th16 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {u : TarskiSet.{u}} (hu : u ∈ L.carrier)
    (h : ∀ v, v ∈ L.carrier → LATTICES.meet L.toMeetSemiLattStr u v = v) :
    u = LATTICES.Top L.toJoinSemiLattStr := by
  have hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr := by
    refine ⟨u, hu, fun a ha => ?_⟩
    have hle : LATTICES.le L.toJoinSemiLattStr a u :=
      (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 ha hu).mpr
        ((hL.2.2.2.2.1 a u ha hu).trans (h a ha))
    exact ⟨(hL.2.1 u a hu ha).trans hle, hle⟩
  have htop : LATTICES.Top L.toJoinSemiLattStr ∈ L.carrier := top_mem hUB
  have h1 : LATTICES.meet L.toMeetSemiLattStr u (LATTICES.Top L.toJoinSemiLattStr) =
      LATTICES.Top L.toJoinSemiLattStr := h _ htop
  have h2 : LATTICES.meet L.toMeetSemiLattStr u (LATTICES.Top L.toJoinSemiLattStr) = u := by
    rw [hL.2.2.2.2.1 u (LATTICES.Top L.toJoinSemiLattStr) hu htop]
    exact LATTICES.th17 hL hUB hu
  exact h2.symm.trans h1

/-- `LATTICE2:17` (`Th17`): if `∀ v, (the L_meet of L).(u, v) = v`, then `u = Top L`. -/
theorem th17 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {u : TarskiSet.{u}} (hu : u ∈ L.carrier)
    (h : ∀ v, v ∈ L.carrier → BINOP_1.apply2 L.L_meet u v = v) :
    u = LATTICES.Top L.toJoinSemiLattStr :=
  th16 hL hu h

/-- `LATTICE2:18` (`Th18`): if `L_join` has a unity, then `Bottom L = unity L_join`. -/
theorem th18 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hu : SETWISEO.isHavingAUnity L.L_join L.carrier) :
    LATTICES.Bottom L.toMeetSemiLattStr = SETWISEO.unity L.L_join L.carrier := by
  have hne : L.carrier ≠ ∅ := ne_empty_of_not_isEmpty hL.1
  have he_mem : SETWISEO.unity L.L_join L.carrier ∈ L.carrier :=
    mem_of_isElement hne (SETWISEO.unity_isElement hu)
  have hspec := SETWISEO.unity_spec hu
  exact (th15 hL he_mem (fun v hv => hspec.1 v (SUBSET_1.isElement_of hv))).symm

/-- `LATTICE2:19` (`Th19`): if `L_meet` has a unity, then `Top L = unity L_meet`. -/
theorem th19 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hu : SETWISEO.isHavingAUnity L.L_meet L.carrier) :
    LATTICES.Top L.toJoinSemiLattStr = SETWISEO.unity L.L_meet L.carrier := by
  have hne : L.carrier ≠ ∅ := ne_empty_of_not_isEmpty hL.1
  have he_mem : SETWISEO.unity L.L_meet L.carrier ∈ L.carrier :=
    mem_of_isElement hne (SETWISEO.unity_isElement hu)
  have hspec := SETWISEO.unity_spec hu
  exact (th17 hL he_mem (fun v hv => hspec.1 v (SUBSET_1.isElement_of hv))).symm

/-- `LATTICE2:20` (`Th20`): `L_join` is distributive wrt `L_join`. -/
theorem th20 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.is_distributive_wrt L.L_join L.L_join L.carrier := by
  have hne : L.carrier ≠ ∅ := ne_empty_of_not_isEmpty hL.1
  constructor
  · intro a b c ha hb hc
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    have hc' := mem_of_isElement hne hc
    change LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr b c) =
      LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b)
        (LATTICES.join L.toJoinSemiLattStr a c)
    calc LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr b c)
        = LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a a)
            (LATTICES.join L.toJoinSemiLattStr b c) := by
            rw [LATTICES.join_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha']
      _ = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a a) b) c := by
            rw [hL.2.2.1 (LATTICES.join L.toJoinSemiLattStr a a) b c
              (join_mem hL ha' ha') hb' hc']
      _ = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a b)) c := by
            rw [← hL.2.2.1 a a b ha' ha' hb']
      _ = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b) a) c := by
            rw [hL.2.1 a (LATTICES.join L.toJoinSemiLattStr a b) ha' (join_mem hL ha' hb')]
      _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b)
            (LATTICES.join L.toJoinSemiLattStr a c) := by
            rw [← hL.2.2.1 (LATTICES.join L.toJoinSemiLattStr a b) a c
              (join_mem hL ha' hb') ha' hc']
  · intro b c a hb hc ha
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    have hc' := mem_of_isElement hne hc
    change LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr b c) a =
      LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr b a)
        (LATTICES.join L.toJoinSemiLattStr c a)
    calc LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr b c) a
        = LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr b c)
            (LATTICES.join L.toJoinSemiLattStr a a) := by
            rw [LATTICES.join_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha']
      _ = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr b c) a) a := by
            rw [hL.2.2.1 (LATTICES.join L.toJoinSemiLattStr b c) a a
              (join_mem hL hb' hc') ha' ha']
      _ = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr b (LATTICES.join L.toJoinSemiLattStr c a)) a := by
            rw [← hL.2.2.1 b c a hb' hc' ha']
      _ = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr b (LATTICES.join L.toJoinSemiLattStr a c)) a := by
            rw [hL.2.1 c a hc' ha']
      _ = LATTICES.join L.toJoinSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr b a) c) a := by
            rw [hL.2.2.1 b a c hb' ha' hc']
      _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr b a)
            (LATTICES.join L.toJoinSemiLattStr c a) := by
            rw [← hL.2.2.1 (LATTICES.join L.toJoinSemiLattStr b a) c a
              (join_mem hL hb' ha') hc' ha']

/-- `LATTICE2:21`: in a distributive lattice, `L_join` is distributive wrt `L_meet`. -/
theorem th21 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hD : LATTICES.isDistributive L) :
    BINOP_1.is_distributive_wrt L.L_join L.L_meet L.carrier := by
  have hne : L.carrier ≠ ∅ := ne_empty_of_not_isEmpty hL.1
  constructor
  · intro a b c ha hb hc
    exact LATTICES.th11 hL hD
      (mem_of_isElement hne ha) (mem_of_isElement hne hb) (mem_of_isElement hne hc)
  · intro b c a hb hc ha
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    have hc' := mem_of_isElement hne hc
    change LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b c) a =
      LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr b a)
        (LATTICES.join L.toJoinSemiLattStr c a)
    calc LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b c) a
        = LATTICES.join L.toJoinSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr b c) :=
            hL.2.1 (LATTICES.meet L.toMeetSemiLattStr b c) a (meet_mem hL hb' hc') ha'
      _ = LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b)
            (LATTICES.join L.toJoinSemiLattStr a c) :=
            LATTICES.th11 hL hD ha' hb' hc'
      _ = LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr b a)
            (LATTICES.join L.toJoinSemiLattStr c a) := by
            rw [hL.2.1 a b ha' hb', hL.2.1 a c ha' hc']

/-- `LATTICE2:22` (`Th22`): if `L_join` is distributive wrt `L_meet`, then `L` is distributive. -/
theorem th22 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hdist : BINOP_1.is_distributive_wrt L.L_join L.L_meet L.carrier) :
    LATTICES.isDistributive L := by
  have h11 : ∀ a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
      LATTICES.join L.toJoinSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr b c) =
        LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b)
          (LATTICES.join L.toJoinSemiLattStr a c) :=
    fun a b c ha hb hc =>
      hdist.1 a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)
  intro a b c ha hb hc
  have hab := meet_mem hL ha hb
  symm
  calc LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b)
          (LATTICES.meet L.toMeetSemiLattStr a c)
      = LATTICES.meet L.toMeetSemiLattStr
          (LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) a)
          (LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) c) :=
          h11 (LATTICES.meet L.toMeetSemiLattStr a b) a c hab ha hc
    _ = LATTICES.meet L.toMeetSemiLattStr a
          (LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) c) := by
          rw [hL.2.2.2.2.1 a b ha hb, hL.2.2.2.1 b a hb ha]
    _ = LATTICES.meet L.toMeetSemiLattStr a
          (LATTICES.join L.toJoinSemiLattStr c (LATTICES.meet L.toMeetSemiLattStr a b)) := by
          rw [hL.2.1 (LATTICES.meet L.toMeetSemiLattStr a b) c hab hc]
    _ = LATTICES.meet L.toMeetSemiLattStr a
          (LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr c a)
            (LATTICES.join L.toJoinSemiLattStr c b)) := by
          rw [h11 c a b hc ha hb]
    _ = LATTICES.meet L.toMeetSemiLattStr
          (LATTICES.meet L.toMeetSemiLattStr a (LATTICES.join L.toJoinSemiLattStr c a))
          (LATTICES.join L.toJoinSemiLattStr c b) := by
          rw [hL.2.2.2.2.2.1 a (LATTICES.join L.toJoinSemiLattStr c a)
            (LATTICES.join L.toJoinSemiLattStr c b)
            ha (join_mem hL hc ha) (join_mem hL hc hb)]
    _ = LATTICES.meet L.toMeetSemiLattStr a (LATTICES.join L.toJoinSemiLattStr c b) := by
          rw [hL.2.1 c a hc ha, hL.2.2.2.2.2.2 a c ha hc]
    _ = LATTICES.meet L.toMeetSemiLattStr a (LATTICES.join L.toJoinSemiLattStr b c) := by
          rw [hL.2.1 c b hc hb]

/-- `LATTICE2:23` (`Th23`): in a distributive lattice, `L_meet` is distributive wrt `L_join`. -/
theorem th23 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hD : LATTICES.isDistributive L) :
    BINOP_1.is_distributive_wrt L.L_meet L.L_join L.carrier := by
  have hne : L.carrier ≠ ∅ := ne_empty_of_not_isEmpty hL.1
  constructor
  · intro a b c ha hb hc
    exact hD a b c
      (mem_of_isElement hne ha) (mem_of_isElement hne hb) (mem_of_isElement hne hc)
  · intro b c a hb hc ha
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    have hc' := mem_of_isElement hne hc
    change LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr b c) a =
      LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b a)
        (LATTICES.meet L.toMeetSemiLattStr c a)
    calc LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr b c) a
        = LATTICES.meet L.toMeetSemiLattStr a (LATTICES.join L.toJoinSemiLattStr b c) :=
            hL.2.2.2.2.1 (LATTICES.join L.toJoinSemiLattStr b c) a (join_mem hL hb' hc') ha'
      _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b)
            (LATTICES.meet L.toMeetSemiLattStr a c) :=
            hD a b c ha' hb' hc'
      _ = LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b a)
            (LATTICES.meet L.toMeetSemiLattStr c a) := by
            rw [hL.2.2.2.2.1 a b ha' hb', hL.2.2.2.2.1 a c ha' hc']

/-- `LATTICE2:24`: if `L_meet` is distributive wrt `L_join`, then `L` is distributive. -/
theorem th24 {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L)
    (hdist : BINOP_1.is_distributive_wrt L.L_meet L.L_join L.carrier) :
    LATTICES.isDistributive L :=
  fun a b c ha hb hc =>
    hdist.1 a b c (SUBSET_1.isElement_of ha) (SUBSET_1.isElement_of hb) (SUBSET_1.isElement_of hc)

/-- `LATTICE2:25` (`Th25`): `L_meet` is distributive wrt `L_meet`. -/
theorem th25 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.is_distributive_wrt L.L_meet L.L_meet L.carrier := by
  have hne : L.carrier ≠ ∅ := ne_empty_of_not_isEmpty hL.1
  constructor
  · intro a b c ha hb hc
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    have hc' := mem_of_isElement hne hc
    change LATTICES.meet L.toMeetSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr b c) =
      LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b)
        (LATTICES.meet L.toMeetSemiLattStr a c)
    calc LATTICES.meet L.toMeetSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr b c)
        = LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a a)
            (LATTICES.meet L.toMeetSemiLattStr b c) := by
            rw [LATTICES.meet_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha']
      _ = LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a a) b) c := by
            rw [hL.2.2.2.2.2.1 (LATTICES.meet L.toMeetSemiLattStr a a) b c
              (meet_mem hL ha' ha') hb' hc']
      _ = LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr a (LATTICES.meet L.toMeetSemiLattStr a b)) c := by
            rw [← hL.2.2.2.2.2.1 a a b ha' ha' hb']
      _ = LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) a) c := by
            rw [hL.2.2.2.2.1 a (LATTICES.meet L.toMeetSemiLattStr a b) ha' (meet_mem hL ha' hb')]
      _ = LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b)
            (LATTICES.meet L.toMeetSemiLattStr a c) := by
            rw [← hL.2.2.2.2.2.1 (LATTICES.meet L.toMeetSemiLattStr a b) a c
              (meet_mem hL ha' hb') ha' hc']
  · intro b c a hb hc ha
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    have hc' := mem_of_isElement hne hc
    change LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b c) a =
      LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b a)
        (LATTICES.meet L.toMeetSemiLattStr c a)
    calc LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b c) a
        = LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b c)
            (LATTICES.meet L.toMeetSemiLattStr a a) := by
            rw [LATTICES.meet_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha']
      _ = LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b c) a) a := by
            rw [hL.2.2.2.2.2.1 (LATTICES.meet L.toMeetSemiLattStr b c) a a
              (meet_mem hL hb' hc') ha' ha']
      _ = LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr b (LATTICES.meet L.toMeetSemiLattStr c a)) a := by
            rw [← hL.2.2.2.2.2.1 b c a hb' hc' ha']
      _ = LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr b (LATTICES.meet L.toMeetSemiLattStr a c)) a := by
            rw [hL.2.2.2.2.1 c a hc' ha']
      _ = LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b a) c) a := by
            rw [hL.2.2.2.2.2.1 b a c hb' ha' hc']
      _ = LATTICES.meet L.toMeetSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b a)
            (LATTICES.meet L.toMeetSemiLattStr c a) := by
            rw [← hL.2.2.2.2.2.1 (LATTICES.meet L.toMeetSemiLattStr b a) c a
              (meet_mem hL hb' ha') hc' ha']

/-- `LATTICE2:26` (`Th26`): `L_join` absorbs `L_meet`. -/
theorem th26 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    absorbs L.L_join L.L_meet L.carrier := by
  intro x y hx hy
  show LATTICES.join L.toJoinSemiLattStr x (LATTICES.meet L.toMeetSemiLattStr x y) = x
  rw [hL.2.1 x (LATTICES.meet L.toMeetSemiLattStr x y) hx (meet_mem hL hx hy),
      hL.2.2.2.2.1 x y hx hy]
  exact hL.2.2.2.1 y x hy hx

/-- `LATTICE2:27` (`Th27`): `L_meet` absorbs `L_join`. -/
theorem th27 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    absorbs L.L_meet L.L_join L.carrier :=
  fun x y hx hy => hL.2.2.2.2.2.2 x y hx hy

-- ============================================================================
-- Finite Joins and Meets (LATTICE2:Def3, Def4, Th28–Th35)
-- ============================================================================

/-- `LATTICE2:Def3`: finite join `FinJoin(B, f) = (the L_join of L) $$ (B, f)`. -/
noncomputable def FinJoin (L : LATTICES.LattStr.{u}) {A B : TarskiSet.{u}}
    (hLne : L.carrier ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  SETWISEO.setwiseFold L.L_join B f A L.carrier hLne hB

/-- `LATTICE2:Def4`: finite meet `FinMeet(B, f) = (the L_meet of L) $$ (B, f)`. -/
noncomputable def FinMeet (L : LATTICES.LattStr.{u}) {A B : TarskiSet.{u}}
    (hLne : L.carrier ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (f : TarskiSet.{u}) : TarskiSet.{u} :=
  SETWISEO.setwiseFold L.L_meet B f A L.carrier hLne hB

private theorem setwiseFold_mem_any {F X Y B f : TarskiSet.{u}}
    (hY : Y ≠ ∅) (hB : B ∈ FINSUB_1.Fin X)
    (hF : BINOP_1.isBinOp F Y) (hf : FUNCT_2.isFunctionOf f X Y) :
    SETWISEO.setwiseFold F B f X Y hY hB ∈ Y := by
  rcases Classical.em (B = ∅) with hBe | hBne
  · subst hBe
    unfold SETWISEO.setwiseFold
    have hnil : SETWISEO.elems (∅ : TarskiSet.{u}) ((FINSUB_1.def5 X ∅).mp hB).2 = [] := by
      have hspec := (Classical.choose_spec
        (SETWISEO.finite_has_nodup_list ((FINSUB_1.def5 X ∅).mp hB).2)).2
      cases h : SETWISEO.elems (∅ : TarskiSet.{u}) ((FINSUB_1.def5 X ∅).mp hB).2 with
      | nil => rfl
      | cons a _ =>
          have hmem : a ∈ (∅ : TarskiSet.{u}) := by
            have := (hspec a).mp
            unfold SETWISEO.elems at h
            rw [h] at this
            exact this List.mem_cons_self
          exact False.elim ((XBOOLE_0.empty_iff a).mp hmem)
    rw [hnil]
    change SETWISEO.finishFold F Y hY none ∈ Y
    unfold SETWISEO.finishFold
    by_cases hu : SETWISEO.isHavingAUnity F Y
    · rw [dite_eq_left hu]
      exact mem_of_isElement hY (SETWISEO.unity_isElement hu)
    · rw [dite_eq_right hu]
      exact Classical.choose_spec (XBOOLE_0.th7 hY)
  · exact SETWISEO.setwiseFold_mem hY hB hBne hF hf

/-- `FinJoin(B, f) ∈ L.carrier`. -/
theorem FinJoin_mem {L : LATTICES.LattStr.{u}} {A B f : TarskiSet.{u}}
    (hLne : L.carrier ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) :
    FinJoin L hLne hB f ∈ L.carrier :=
  setwiseFold_mem_any hLne hB L.hJoin hf

/-- `FinMeet(B, f) ∈ L.carrier`. -/
theorem FinMeet_mem {L : LATTICES.LattStr.{u}} {A B f : TarskiSet.{u}}
    (hLne : L.carrier ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) :
    FinMeet L hLne hB f ∈ L.carrier :=
  setwiseFold_mem_any hLne hB L.hMeet hf

/-- `LATTICE2:28` (`Th28`): `x ∈ B → f.x ⊑ FinJoin(B, f)`. -/
theorem th28 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f x : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hxB : x ∈ B) :
    LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x)
      (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f) :=
  SETWISEO.th22 hA (ne_empty_of_not_isEmpty hL.1) hB hxB L.hJoin hf
    (join_idemp_binop hL) (join_comm_binop hL) (join_assoc_binop hL)

/-- `LATTICE2:29` (`Th29`): `(∃ x ∈ B, u ⊑ f.x) → u ⊑ FinJoin(B, f)`. -/
theorem th29 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hex : ∃ x, x ∈ B ∧ LATTICES.le L.toJoinSemiLattStr u (FUNCT_1.apply f x)) :
    LATTICES.le L.toJoinSemiLattStr u (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  rcases hex with ⟨x, hxB, hux⟩
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  exact LATTICES.th7 hL.2.2.1 hu hfx (FinJoin_mem hne hB hf) hux (th28 hL hA hB hf hxB)

/-- `LATTICE2:30`: if `∀ x ∈ B, f.x = u` and `B ≠ ∅`, then `FinJoin(B, f) = u`. -/
theorem th30 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hconst : ∀ x, x ∈ B → FUNCT_1.apply f x = u) :
    FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f = u :=
  SETWISEO.th24 hA (ne_empty_of_not_isEmpty hL.1) hB hneB hu L.hJoin hf
    (join_idemp_binop hL) (join_comm_binop hL) (join_assoc_binop hL) hconst

/-- `LATTICE2:31`: `FinJoin(B, f) ⊑ u → ∀ x ∈ B, f.x ⊑ u`. -/
theorem th31 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hle : LATTICES.le L.toJoinSemiLattStr (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f) u) :
    ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) u := by
  have hne := ne_empty_of_not_isEmpty hL.1
  intro x hxB
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  exact LATTICES.th7 hL.2.2.1 hfx (FinJoin_mem hne hB hf) hu (th28 hL hA hB hf hxB) hle

/-- `LATTICE2:32` (`Th32`): `B ≠ ∅ ∧ (∀ x ∈ B, f.x ⊑ u) → FinJoin(B, f) ⊑ u`. -/
theorem th32 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) u) :
    LATTICES.le L.toJoinSemiLattStr (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f) u := by
  have hne := ne_empty_of_not_isEmpty hL.1
  have hdist := th20 hL
  have h1 : LATTICES.join L.toJoinSemiLattStr (FinJoin L hne hB f) u =
      FinJoin L hne hB (FUNCOP_1.appliedRight L.L_join f u) :=
    SETWISEO.th28 hA hne hB hneB L.hJoin L.hJoin hf hu
      (join_idemp_binop hL) (join_comm_binop hL) (join_assoc_binop hL) hdist
  have hq : FUNCT_2.isFunctionOf (FUNCOP_1.appliedRight L.L_join f u) A L.carrier :=
    FUNCOP_1.appliedRight_isFunctionOf hne L.hJoin hf (SUBSET_1.isElement_of hu)
  have h2 : FinJoin L hne hB (FUNCOP_1.appliedRight L.L_join f u) = u := by
    apply th30 hL hA hB hneB hq hu
    intro x hxB
    have hxA : x ∈ A := mem_of_Fin hB hxB
    rw [FUNCOP_1.th48 hne hA L.hJoin hf (SUBSET_1.isElement_of hu) hxA]
    exact hall x hxB
  exact h1.trans h2

/-- `LATTICE2:33`: `B ≠ ∅ ∧ (∀ x ∈ B, f.x ⊑ g.x) → FinJoin(B, f) ⊑ FinJoin(B, g)`. -/
theorem th33 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) (FUNCT_1.apply g x)) :
    LATTICES.le L.toJoinSemiLattStr
      (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f)
      (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB g) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  apply th32 hL hA hB hneB hf (FinJoin_mem hne hB hg)
  intro x hxB
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  have hgx : FUNCT_1.apply g x ∈ L.carrier := FUNCT_2.th5 hg hne hxA
  exact LATTICES.th7 hL.2.2.1 hfx hgx (FinJoin_mem hne hB hg) (hall x hxB) (th28 hL hA hB hg hxB)

/-- `LATTICE2:34` (`Th34`): `B ≠ ∅ ∧ f|B = g|B → FinJoin(B, f) = FinJoin(B, g)`. -/
theorem th34 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (heq : RELAT_1.restrict f B = RELAT_1.restrict g B) :
    FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f =
      FinJoin L (ne_empty_of_not_isEmpty hL.1) hB g :=
  SETWOP_2.th7 hA (ne_empty_of_not_isEmpty hL.1) L.hJoin hf hg hB
    (join_comm_binop hL) (join_assoc_binop hL) (Or.inl hneB) heq

/-- `LATTICE2:35`: `B ≠ ∅ → v \/ FinJoin(B, f) = FinJoin(B, L_join[;](v, f))`. -/
theorem th35 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f v : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hv : v ∈ L.carrier) :
    LATTICES.join L.toJoinSemiLattStr v (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f) =
      FinJoin L (ne_empty_of_not_isEmpty hL.1) hB (FUNCOP_1.appliedLeft L.L_join v f) :=
  SETWISEO.th27 hA (ne_empty_of_not_isEmpty hL.1) hB hneB L.hJoin L.hJoin hf hv
    (join_idemp_binop hL) (join_comm_binop hL) (join_assoc_binop hL) (th20 hL)

-- ============================================================================
-- Dual Lattice Properties and FinMeet (LATTICE2:36–50)
-- ============================================================================

/-- Registration: if `L` is a lattice, then `dual L` is a lattice. -/
theorem dual_isLattice {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    LATTICES.isLattice (dual L) :=
  ⟨hL.1, th11 (meet_comm_binop hL) (meet_assoc_binop hL)
    (join_comm_binop hL) (join_assoc_binop hL) (th27 hL) (th26 hL)⟩

/-- `LATTICE2:36`: `FinJoin(B, f)` in `L` equals `FinMeet(B, f)` in `L.:`, and vice versa. -/
theorem th36 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f : TarskiSet.{u}} (hB : B ∈ FINSUB_1.Fin A) :
    FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f =
      FinMeet (dual L) (ne_empty_of_not_isEmpty hL.1) hB f ∧
    FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f =
      FinJoin (dual L) (ne_empty_of_not_isEmpty hL.1) hB f :=
  ⟨rfl, rfl⟩

/-- `LATTICE2:37` (`Th37`): meet and join swap between `L` and `L.:`. -/
theorem th37 (L : LATTICES.LattStr.{u}) (a b : TarskiSet.{u}) :
    LATTICES.meet L.toMeetSemiLattStr a b = LATTICES.join (dual L).toJoinSemiLattStr a b ∧
    LATTICES.join L.toJoinSemiLattStr a b = LATTICES.meet (dual L).toMeetSemiLattStr a b :=
  ⟨rfl, rfl⟩

/-- `LATTICE2:38` (`Th38`): `a ⊑_L b → b ⊑_{L.:} a`. -/
theorem th38 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hle : LATTICES.le L.toJoinSemiLattStr a b) :
    LATTICES.le (dual L).toJoinSemiLattStr b a := by
  have hm : LATTICES.meet L.toMeetSemiLattStr a b = a :=
    (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 ha hb).mp hle
  change LATTICES.meet L.toMeetSemiLattStr b a = a
  exact (hL.2.2.2.2.1 b a hb ha).trans hm

/-- `LATTICE2:39` (`Th39`): `a ⊑_{L.:} b → b ⊑_L a`. -/
theorem th39 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hle : LATTICES.le (dual L).toJoinSemiLattStr a b) :
    LATTICES.le L.toJoinSemiLattStr b a := by
  have h1 : LATTICES.le (dual (dual L)).toJoinSemiLattStr b a :=
    th38 (dual_isLattice hL) ha hb hle
  rwa [th13] at h1

/-- `LATTICE2:40` (`Th40`): `x ∈ B → FinMeet(B, f) ⊑ f.x`. -/
theorem th40 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f x : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hxB : x ∈ B) :
    LATTICES.le L.toJoinSemiLattStr
      (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f) (FUNCT_1.apply f x) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  have hdual : LATTICES.le (dual L).toJoinSemiLattStr
      (FUNCT_1.apply f x) (FinJoin (dual L) hne hB f) :=
    th28 (dual_isLattice hL) hA hB hf hxB
  exact th39 hL hfx (FinMeet_mem hne hB hf) hdual

/-- `LATTICE2:41` (`Th41`): `(∃ x ∈ B, f.x ⊑ u) → FinMeet(B, f) ⊑ u`. -/
theorem th41 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hex : ∃ x, x ∈ B ∧ LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) u) :
    LATTICES.le L.toJoinSemiLattStr (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f) u := by
  have hne := ne_empty_of_not_isEmpty hL.1
  rcases hex with ⟨x, hxB, hxu⟩
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  exact LATTICES.th7 hL.2.2.1 (FinMeet_mem hne hB hf) hfx hu (th40 hL hA hB hf hxB) hxu

/-- `LATTICE2:42`: `(∀ x ∈ B, f.x = u) ∧ B ≠ ∅ → FinMeet(B, f) = u`. -/
theorem th42 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hconst : ∀ x, x ∈ B → FUNCT_1.apply f x = u) :
    FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f = u :=
  th30 (dual_isLattice hL) hA hB hneB hf hu hconst

/-- `LATTICE2:43`: `B ≠ ∅ → v /\ FinMeet(B, f) = FinMeet(B, L_meet[;](v, f))`. -/
theorem th43 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f v : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hv : v ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr v (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f) =
      FinMeet L (ne_empty_of_not_isEmpty hL.1) hB (FUNCOP_1.appliedLeft L.L_meet v f) :=
  th35 (dual_isLattice hL) hA hB hneB hf hv

/-- `LATTICE2:44`: `u ⊑ FinMeet(B, f) → ∀ x ∈ B, u ⊑ f.x`. -/
theorem th44 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hle : LATTICES.le L.toJoinSemiLattStr u (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f)) :
    ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr u (FUNCT_1.apply f x) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  intro x hxB
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  exact LATTICES.th7 hL.2.2.1 hu (FinMeet_mem hne hB hf) hfx hle (th40 hL hA hB hf hxB)

/-- `LATTICE2:45`: `B ≠ ∅ ∧ f|B = g|B → FinMeet(B, f) = FinMeet(B, g)`. -/
theorem th45 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (heq : RELAT_1.restrict f B = RELAT_1.restrict g B) :
    FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f =
      FinMeet L (ne_empty_of_not_isEmpty hL.1) hB g :=
  th34 (dual_isLattice hL) hA hB hneB hf hg heq

/-- `LATTICE2:46` (`Th46`): `B ≠ ∅ ∧ (∀ x ∈ B, u ⊑ f.x) → u ⊑ FinMeet(B, f)`. -/
theorem th46 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr u (FUNCT_1.apply f x)) :
    LATTICES.le L.toJoinSemiLattStr u (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  have hdual : LATTICES.le (dual L).toJoinSemiLattStr (FinJoin (dual L) hne hB f) u := by
    apply th32 (dual_isLattice hL) hA hB hneB hf hu
    intro x hxB
    have hxA : x ∈ A := mem_of_Fin hB hxB
    exact th38 hL hu (FUNCT_2.th5 hf hne hxA) (hall x hxB)
  exact th39 hL (FinMeet_mem hne hB hf) hu hdual

/-- `LATTICE2:47`: `B ≠ ∅ ∧ (∀ x ∈ B, f.x ⊑ g.x) → FinMeet(B, f) ⊑ FinMeet(B, g)`. -/
theorem th47 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hneB : B ≠ ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) (FUNCT_1.apply g x)) :
    LATTICES.le L.toJoinSemiLattStr
      (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f)
      (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB g) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  apply th46 hL hA hB hneB hg (FinMeet_mem hne hB hf)
  intro x hxB
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  have hgx : FUNCT_1.apply g x ∈ L.carrier := FUNCT_2.th5 hg hne hxA
  exact LATTICES.th7 hL.2.2.1 (FinMeet_mem hne hB hf) hfx hgx (th40 hL hA hB hf hxB) (hall x hxB)

/-- `LATTICE2:48`: `L is lower-bounded ↔ L.: is upper-bounded`. -/
theorem th48 {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L) :
    LATTICES.isLowerBounded L.toMeetSemiLattStr ↔
      LATTICES.isUpperBounded (dual L).toJoinSemiLattStr :=
  Iff.rfl

/-- `LATTICE2:49` (`Th49`): `L is upper-bounded ↔ L.: is lower-bounded`. -/
theorem th49 {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L) :
    LATTICES.isUpperBounded L.toJoinSemiLattStr ↔
      LATTICES.isLowerBounded (dual L).toMeetSemiLattStr :=
  Iff.rfl

/-- `LATTICE2:50`: `L is distributive ↔ L.: is distributive`. -/
theorem th50 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    LATTICES.isDistributive L ↔ LATTICES.isDistributive (dual L) := by
  constructor
  · intro hD
    exact th22 (dual_isLattice hL) (th23 hL hD)
  · intro hD
    have h1 := th22 (dual_isLattice (dual_isLattice hL)) (th23 (dual_isLattice hL) hD)
    rwa [th13] at h1

-- ============================================================================
-- 0_Lattice (lower-bounded) and 1_Lattice (upper-bounded) (LATTICE2:51–62)
-- ============================================================================

/-- `LATTICE2:51` (`Th51`): in a lower-bounded lattice, `Bottom L` is a unity wrt `L_join`. -/
theorem th51 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    BINOP_1.is_a_unity_wrt (LATTICES.Bottom L.toMeetSemiLattStr) L.L_join L.carrier := by
  have hne := ne_empty_of_not_isEmpty hL.1
  constructor
  · intro a ha
    exact LATTICES.th14 hL hLB (mem_of_isElement hne ha)
  · intro a ha
    have ha' := mem_of_isElement hne ha
    exact (hL.2.1 a (LATTICES.Bottom L.toMeetSemiLattStr) ha' (bot_mem hLB)).trans
      (LATTICES.th14 hL hLB ha')

/-- `LATTICE2:51` corollary: in a lower-bounded lattice, `L_join` has a unity. -/
theorem join_isHavingAUnity {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    SETWISEO.isHavingAUnity L.L_join L.carrier :=
  ⟨LATTICES.Bottom L.toMeetSemiLattStr, SUBSET_1.isElement_of (bot_mem hLB), th51 hL hLB⟩

/-- `LATTICE2:52`: in a lower-bounded lattice, `Bottom L = unity L_join`. -/
theorem th52 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    LATTICES.Bottom L.toMeetSemiLattStr = SETWISEO.unity L.L_join L.carrier :=
  th18 hL (join_isHavingAUnity hL hLB)

/-- `LATTICE2:53` (`Th53`): in a lower-bounded lattice, `f|B = g|B → FinJoin(B, f) = FinJoin(B, g)`. -/
theorem th53 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (heq : RELAT_1.restrict f B = RELAT_1.restrict g B) :
    FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f =
      FinJoin L (ne_empty_of_not_isEmpty hL.1) hB g :=
  SETWOP_2.th7 hA (ne_empty_of_not_isEmpty hL.1) L.hJoin hf hg hB
    (join_comm_binop hL) (join_assoc_binop hL) (Or.inr (join_isHavingAUnity hL hLB)) heq

private theorem FinJoin_empty {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {A B f : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A) (hBe : B = ∅)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) :
    FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f = LATTICES.Bottom L.toMeetSemiLattStr := by
  subst hBe
  have h1 := SETWISEO.th31 hA (ne_empty_of_not_isEmpty hL.1) L.hJoin hf
    (join_comm_binop hL) (join_assoc_binop hL) (join_isHavingAUnity hL hLB)
  exact h1.trans (th52 hL hLB).symm

/-- `LATTICE2:54` (`Th54`): in a lower-bounded lattice, `(∀ x ∈ B, f.x ⊑ u) → FinJoin(B, f) ⊑ u`. -/
theorem th54 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) u) :
    LATTICES.le L.toJoinSemiLattStr (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f) u := by
  rcases Classical.em (B = ∅) with hBe | hBne
  · rw [FinJoin_empty hL hLB hA hB hBe hf]
    exact LATTICES.th14 hL hLB hu
  · exact th32 hL hA hB hBne hf hu hall

/-- `LATTICE2:55`: in a lower-bounded lattice,
    `(∀ x ∈ B, f.x ⊑ g.x) → FinJoin(B, f) ⊑ FinJoin(B, g)`. -/
theorem th55 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) (FUNCT_1.apply g x)) :
    LATTICES.le L.toJoinSemiLattStr
      (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB f)
      (FinJoin L (ne_empty_of_not_isEmpty hL.1) hB g) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  apply th54 hL hLB hA hB hf (FinJoin_mem hne hB hg)
  intro x hxB
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  have hgx : FUNCT_1.apply g x ∈ L.carrier := FUNCT_2.th5 hg hne hxA
  exact LATTICES.th7 hL.2.2.1 hfx hgx (FinJoin_mem hne hB hg) (hall x hxB) (th28 hL hA hB hg hxB)

/-- `LATTICE2:56` (`Th56`): in an upper-bounded lattice, `Top L` is a unity wrt `L_meet`. -/
theorem th56 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    BINOP_1.is_a_unity_wrt (LATTICES.Top L.toJoinSemiLattStr) L.L_meet L.carrier := by
  have hne := ne_empty_of_not_isEmpty hL.1
  constructor
  · intro a ha
    exact LATTICES.th17 hL hUB (mem_of_isElement hne ha)
  · intro a ha
    have ha' := mem_of_isElement hne ha
    exact (hL.2.2.2.2.1 a (LATTICES.Top L.toJoinSemiLattStr) ha' (top_mem hUB)).trans
      (LATTICES.th17 hL hUB ha')

/-- `LATTICE2:56` corollary: in an upper-bounded lattice, `L_meet` has a unity. -/
theorem meet_isHavingAUnity {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    SETWISEO.isHavingAUnity L.L_meet L.carrier :=
  ⟨LATTICES.Top L.toJoinSemiLattStr, SUBSET_1.isElement_of (top_mem hUB), th56 hL hUB⟩

/-- `LATTICE2:57`: in an upper-bounded lattice, `Top L = unity L_meet`. -/
theorem th57 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    LATTICES.Top L.toJoinSemiLattStr = SETWISEO.unity L.L_meet L.carrier :=
  th19 hL (meet_isHavingAUnity hL hUB)

/-- `LATTICE2:58`: in an upper-bounded lattice, `f|B = g|B → FinMeet(B, f) = FinMeet(B, g)`. -/
theorem th58 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (heq : RELAT_1.restrict f B = RELAT_1.restrict g B) :
    FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f =
      FinMeet L (ne_empty_of_not_isEmpty hL.1) hB g :=
  th53 (dual_isLattice hL) hUB hA hB hf hg heq

/-- `LATTICE2:59` (`Th59`): in an upper-bounded lattice, `(∀ x ∈ B, u ⊑ f.x) → u ⊑ FinMeet(B, f)`. -/
theorem th59 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr u (FUNCT_1.apply f x)) :
    LATTICES.le L.toJoinSemiLattStr u (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  have hdual : LATTICES.le (dual L).toJoinSemiLattStr (FinJoin (dual L) hne hB f) u := by
    apply th54 (dual_isLattice hL) hUB hA hB hf hu
    intro x hxB
    have hxA : x ∈ A := mem_of_Fin hB hxB
    exact th38 hL hu (FUNCT_2.th5 hf hne hxA) (hall x hxB)
  exact th39 hL (FinMeet_mem hne hB hf) hu hdual

/-- `LATTICE2:60`: in an upper-bounded lattice,
    `(∀ x ∈ B, f.x ⊑ g.x) → FinMeet(B, f) ⊑ FinMeet(B, g)`. -/
theorem th60 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {A B f g : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (hall : ∀ x, x ∈ B → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f x) (FUNCT_1.apply g x)) :
    LATTICES.le L.toJoinSemiLattStr
      (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB f)
      (FinMeet L (ne_empty_of_not_isEmpty hL.1) hB g) := by
  have hne := ne_empty_of_not_isEmpty hL.1
  apply th59 hL hUB hA hB hg (FinMeet_mem hne hB hf)
  intro x hxB
  have hxA : x ∈ A := mem_of_Fin hB hxB
  have hfx : FUNCT_1.apply f x ∈ L.carrier := FUNCT_2.th5 hf hne hxA
  have hgx : FUNCT_1.apply g x ∈ L.carrier := FUNCT_2.th5 hg hne hxA
  exact LATTICES.th7 hL.2.2.1 (FinMeet_mem hne hB hf) hfx hgx (th40 hL hA hB hf hxB) (hall x hxB)

/-- `LATTICE2:61`: in a lower-bounded lattice, `Bottom L = Top (L.:)`. -/
theorem th61 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    LATTICES.Bottom L.toMeetSemiLattStr = LATTICES.Top (dual L).toJoinSemiLattStr :=
  th16 (dual_isLattice hL) (bot_mem hLB) (fun _v hv => LATTICES.th14 hL hLB hv)

/-- `LATTICE2:62`: in an upper-bounded lattice, `Top L = Bottom (L.:)`. -/
theorem th62 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hUB : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    LATTICES.Top L.toJoinSemiLattStr = LATTICES.Bottom (dual L).toMeetSemiLattStr :=
  th14 (dual_isLattice hL) (top_mem hUB) (fun _v hv => LATTICES.th17 hL hUB hv)

-- ============================================================================
-- D0_Lattice (Distributive Lower-Bounded) and Heyting Lattices (LATTICE2:63–68)
-- ============================================================================

/-- Mode `D0_Lattice`: distributive lower-bounded lattice. -/
def isD0Lattice (L : LATTICES.LattStr.{u}) : Prop :=
  LATTICES.isLattice L ∧ LATTICES.isDistributive L ∧
    LATTICES.isLowerBounded L.toMeetSemiLattStr

/-- `LATTICE2:63`: in a `D0_Lattice`, `L_meet` is distributive wrt `L_join`. -/
theorem th63 {L : LATTICES.LattStr.{u}} (hD0 : isD0Lattice L) :
    BINOP_1.is_distributive_wrt L.L_meet L.L_join L.carrier :=
  th23 hD0.1 hD0.2.1

/-- `LATTICE2:64` (`Th64`): in a `D0_Lattice`,
    `(L_meet).(u, FinJoin(B, f)) = FinJoin(B, L_meet[;](u, f))`. -/
theorem th64 {L : LATTICES.LattStr.{u}} (hD0 : isD0Lattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier) :
    BINOP_1.apply2 L.L_meet u (FinJoin L (ne_empty_of_not_isEmpty hD0.1.1) hB f) =
      FinJoin L (ne_empty_of_not_isEmpty hD0.1.1) hB (FUNCOP_1.appliedLeft L.L_meet u f) := by
  have hne := ne_empty_of_not_isEmpty hD0.1.1
  rcases Classical.em (B = ∅) with hBe | hBne
  · rw [FinJoin_empty hD0.1 hD0.2.2 hA hB hBe hf]
    have hq : FUNCT_2.isFunctionOf (FUNCOP_1.appliedLeft L.L_meet u f) A L.carrier :=
      FUNCOP_1.appliedLeft_isFunctionOf hne L.hMeet hf (SUBSET_1.isElement_of hu)
    rw [FinJoin_empty hD0.1 hD0.2.2 hA hB hBe hq]
    exact ((LATTICES.Bottom_spec hD0.2.2).2 u hu).2
  · exact SETWISEO.th27 hA hne hB hBne L.hJoin L.hMeet hf hu
      (join_idemp_binop hD0.1) (join_comm_binop hD0.1) (join_assoc_binop hD0.1)
      (th23 hD0.1 hD0.2.1)

/-- `LATTICE2:65`: if `∀ x ∈ B, g.x = u /\ f.x`, then `u /\ FinJoin(B, f) = FinJoin(B, g)`. -/
theorem th65 {L : LATTICES.LattStr.{u}} (hD0 : isD0Lattice L)
    {A B f g u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hg : FUNCT_2.isFunctionOf g A L.carrier)
    (hu : u ∈ L.carrier)
    (hall : ∀ x, x ∈ B → FUNCT_1.apply g x = LATTICES.meet L.toMeetSemiLattStr u (FUNCT_1.apply f x)) :
    LATTICES.meet L.toMeetSemiLattStr u (FinJoin L (ne_empty_of_not_isEmpty hD0.1.1) hB f) =
      FinJoin L (ne_empty_of_not_isEmpty hD0.1.1) hB g := by
  have hne := ne_empty_of_not_isEmpty hD0.1.1
  have hq : FUNCT_2.isFunctionOf (FUNCOP_1.appliedLeft L.L_meet u f) A L.carrier :=
    FUNCOP_1.appliedLeft_isFunctionOf hne L.hMeet hf (SUBSET_1.isElement_of hu)
  have hres : RELAT_1.restrict (FUNCOP_1.appliedLeft L.L_meet u f) B = RELAT_1.restrict g B := by
    rw [th2 hne ((FINSUB_1.def5 A B).mp hB).1 hq hg]
    intro x hxB
    have hxA : x ∈ A := mem_of_Fin hB hxB
    rw [FUNCOP_1.th53 hne hA L.hMeet hf (SUBSET_1.isElement_of hu) hxA]
    exact hall x hxB
  exact (th64 hD0 hA hB hf hu).trans (th53 hD0.1 hD0.2.2 hA hB hq hg hres)

/-- `LATTICE2:66`: `u /\ FinJoin(B, f) = FinJoin(B, L_meet[;](u, f))`. -/
theorem th66 {L : LATTICES.LattStr.{u}} (hD0 : isD0Lattice L)
    {A B f u : TarskiSet.{u}} (hA : A ≠ ∅) (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) (hu : u ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr u (FinJoin L (ne_empty_of_not_isEmpty hD0.1.1) hB f) =
      FinJoin L (ne_empty_of_not_isEmpty hD0.1.1) hB (FUNCOP_1.appliedLeft L.L_meet u f) :=
  th64 hD0 hA hB hf hu

/-- `LATTICE2:Def5`: a lattice is `Heyting` iff it is implicative and lower-bounded. -/
def isHeyting (L : LATTICES.LattStr.{u}) : Prop :=
  FILTER_0.isImplicative L ∧ LATTICES.isLowerBounded L.toMeetSemiLattStr

/-- Mode `H_Lattice`: a Heyting lattice. -/
def isHLattice (L : LATTICES.LattStr.{u}) : Prop :=
  LATTICES.isLattice L ∧ isHeyting L

/-- `LATTICE2:67`: a `0_Lattice` is an `H_Lattice` iff for every `x, z` there exists
    `y` with `x /\ y ⊑ z` and `∀ v, x /\ v ⊑ z → v ⊑ y`. -/
theorem th67 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    isHLattice L ↔
      ∀ x z, x ∈ L.carrier → z ∈ L.carrier →
        ∃ y, y ∈ L.carrier ∧
          LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr x y) z ∧
          ∀ v, v ∈ L.carrier →
            LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr x v) z →
            LATTICES.le L.toJoinSemiLattStr v y := by
  constructor
  · intro hH
    exact hH.2.1
  · intro hImp
    exact ⟨hL, hImp, hLB⟩

/-- `LATTICE2:68`: `L` is finite iff `L.:` is finite. -/
theorem th68 {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L) :
    FINSET_1.isFinite L.carrier ↔ FINSET_1.isFinite (dual L).carrier :=
  Iff.rfl

-- ============================================================================
-- Finite Lattice Registrations (LATTICE2: end)
-- ============================================================================

/-- Registration: every finite lattice is lower-bounded. -/
theorem finite_isLowerBounded {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hfin : FINSET_1.isFinite L.carrier) :
    LATTICES.isLowerBounded L.toMeetSemiLattStr := by
  have hne := ne_empty_of_not_isEmpty hL.1
  have hB : L.carrier ∈ FINSUB_1.Fin L.carrier :=
    (FINSUB_1.def5 L.carrier L.carrier).mpr ⟨fun _ h => h, hfin⟩
  have hid : FUNCT_2.isFunctionOf (RELAT_1.id L.carrier) L.carrier L.carrier :=
    (FUNCT_2.id_isPermutation L.carrier).1
  refine ⟨FinMeet L hne hB (RELAT_1.id L.carrier), FinMeet_mem hne hB hid, fun a ha => ?_⟩
  have hle : LATTICES.le L.toJoinSemiLattStr (FinMeet L hne hB (RELAT_1.id L.carrier)) a := by
    apply th41 hL hne hB hid ha
    refine ⟨a, ha, ?_⟩
    rw [FUNCT_1.th18 ha]
    exact LATTICES.le_refl hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha
  have hm : LATTICES.meet L.toMeetSemiLattStr (FinMeet L hne hB (RELAT_1.id L.carrier)) a =
      FinMeet L hne hB (RELAT_1.id L.carrier) :=
    (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 (FinMeet_mem hne hB hid) ha).mp hle
  exact ⟨hm, (hL.2.2.2.2.1 a (FinMeet L hne hB (RELAT_1.id L.carrier)) ha (FinMeet_mem hne hB hid)).trans hm⟩

/-- Registration: every finite lattice is upper-bounded. -/
theorem finite_isUpperBounded {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hfin : FINSET_1.isFinite L.carrier) :
    LATTICES.isUpperBounded L.toJoinSemiLattStr := by
  have hne := ne_empty_of_not_isEmpty hL.1
  have hB : L.carrier ∈ FINSUB_1.Fin L.carrier :=
    (FINSUB_1.def5 L.carrier L.carrier).mpr ⟨fun _ h => h, hfin⟩
  have hid : FUNCT_2.isFunctionOf (RELAT_1.id L.carrier) L.carrier L.carrier :=
    (FUNCT_2.id_isPermutation L.carrier).1
  refine ⟨FinJoin L hne hB (RELAT_1.id L.carrier), FinJoin_mem hne hB hid, fun a ha => ?_⟩
  have hle : LATTICES.le L.toJoinSemiLattStr a (FinJoin L hne hB (RELAT_1.id L.carrier)) := by
    apply th29 hL hne hB hid ha
    refine ⟨a, ha, ?_⟩
    rw [FUNCT_1.th18 ha]
    exact LATTICES.le_refl hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha
  exact ⟨(hL.2.1 (FinJoin L hne hB (RELAT_1.id L.carrier)) a (FinJoin_mem hne hB hid) ha).trans hle, hle⟩

/-- Registration: every finite lattice is bounded. -/
theorem finite_isBounded {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hfin : FINSET_1.isFinite L.carrier) :
    LATTICES.isBounded L :=
  ⟨finite_isLowerBounded hL hfin, finite_isUpperBounded hL hfin⟩

/-- Registration: every finite distributive lattice is Heyting. -/
theorem distributive_finite_isHeyting {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hD : LATTICES.isDistributive L) (hfin : FINSET_1.isFinite L.carrier) :
    isHeyting L := by
  have hne := ne_empty_of_not_isEmpty hL.1
  have hLB : LATTICES.isLowerBounded L.toMeetSemiLattStr := finite_isLowerBounded hL hfin
  have hD0 : isD0Lattice L := ⟨hL, hD, hLB⟩
  refine ⟨?_, hLB⟩
  intro p q hp hq
  rcases XBOOLE_0.sch_separation L.carrier (fun x =>
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr p x) q) with ⟨B, hBspec⟩
  have hBsub : B ⊆ L.carrier := fun x hx => (hBspec x).mp hx |>.1
  have hBfin : FINSET_1.isFinite B := FINSET_1.th1 hBsub hfin
  have hB : B ∈ FINSUB_1.Fin L.carrier := (FINSUB_1.def5 L.carrier B).mpr ⟨hBsub, hBfin⟩
  have hid : FUNCT_2.isFunctionOf (RELAT_1.id L.carrier) L.carrier L.carrier :=
    (FUNCT_2.id_isPermutation L.carrier).1
  let r := FinJoin L hne hB (RELAT_1.id L.carrier)
  refine ⟨r, FinJoin_mem hne hB hid, ?_, ?_⟩
  · have hstep : LATTICES.meet L.toMeetSemiLattStr p r =
        FinJoin L hne hB (FUNCOP_1.appliedLeft L.L_meet p (RELAT_1.id L.carrier)) :=
      th64 hD0 hne hB hid hp
    rw [hstep]
    have hqfn : FUNCT_2.isFunctionOf (FUNCOP_1.appliedLeft L.L_meet p (RELAT_1.id L.carrier))
        L.carrier L.carrier :=
      FUNCOP_1.appliedLeft_isFunctionOf hne L.hMeet hid (SUBSET_1.isElement_of hp)
    apply th54 hL hLB hne hB hqfn hq
    intro x hxB
    have ⟨hxC, hpxq⟩ := (hBspec x).mp hxB
    rw [FUNCOP_1.th53 hne hne L.hMeet hid (SUBSET_1.isElement_of hp) hxC, FUNCT_1.th18 hxC]
    exact hpxq
  · intro r1 hr1 hpr1
    have hr1B : r1 ∈ B := (hBspec r1).mpr ⟨hr1, hpr1⟩
    have h1 := th28 hL hne hB hid hr1B
    rwa [FUNCT_1.th18 hr1] at h1

end LATTICE2
