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
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.AXIOMS
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE2
public import MizarCCL.FILTER_0
public import MizarCCL.FILTER_1

/-!
# LATTICE3 — Complete Lattices

1–1 translation of Mizar's `LATTICE3` (`vendor/mml/lattice3.miz`,
*Complete Lattices*, by Grzegorz Bancerek, 1991).

Covers:
1. Boolean lattice of subsets `BooleLatt X` (`Def1`, registrations, `th1`–`th5`).
2. Correspondence between lattices and posets (`Def2`–`Def15`, registrations, `th6`–`th20`).
3. Complete lattices, suprema, infima, infinite distributivity, and monadic sup-map construction
   (`Def16`–`Def22`, registrations, `th21`–`th55`, schemes `SingleFraenkel` and `FuncFraenkel`).
-/

@[expose] public section

namespace LATTICE3

open TARSKI XBOOLE_0 XBOOLE_1 ZFMISC_1 SUBSET_1 SETFAM_1 RELAT_1 RELAT_2 RELSET_1
open FUNCT_1 FUNCT_2 BINOP_1 AXIOMS STRUCT_0 ORDERS_2 LATTICES LATTICE2 FILTER_0 FILTER_1

universe u

-- ============================================================================
-- Local Helpers
-- ============================================================================

private theorem subset_antisymm {A B : TarskiSet.{u}} (h1 : A ⊆ B) (h2 : B ⊆ A) : A = B :=
  TARSKI.extensionality fun x => ⟨h1 x, h2 x⟩

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem nonempty_exists {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

noncomputable def mkBinOp (X : TarskiSet.{u})
    (f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (ZFMISC_1.product X X) X)
    (fun z => ∃ a b, a ∈ X ∧ b ∈ X ∧ z = TARSKI.pair (TARSKI.pair a b) (f a b))

theorem mkBinOp_isBinOp {X : TarskiSet.{u}}
    {f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hf : ∀ a b, a ∈ X → b ∈ X → f a b ∈ X) :
    BINOP_1.isBinOp (mkBinOp X f) X := by
  have hsub : mkBinOp X f ⊆ ZFMISC_1.product (ZFMISC_1.product X X) X :=
    fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hrel : RELAT_1.isRelation (mkBinOp X f) := fun z hz => by
    rcases ((AXIOMS.sep_iff _ _ z).mp hz).2 with ⟨a, b, _, _, rfl⟩
    exact ⟨TARSKI.pair a b, f a b, rfl⟩
  have hfun : FUNCT_1.isFunction (mkBinOp X f) := ⟨hrel, fun x y1 y2 h1 h2 => by
    rcases ((AXIOMS.sep_iff _ _ _).mp h1).2 with ⟨a1, b1, _, _, he1⟩
    rcases ((AXIOMS.sep_iff _ _ _).mp h2).2 with ⟨a2, b2, _, _, he2⟩
    have hp1 := TARSKI.pair_inj.mp he1
    have hp2 := TARSKI.pair_inj.mp he2
    have hab := TARSKI.pair_inj.mp (hp1.1.symm.trans hp2.1)
    rw [hp1.2, hp2.2, hab.1, hab.2]⟩
  have hdom : RELAT_1.dom (mkBinOp X f) = ZFMISC_1.product X X := by
    apply TARSKI.extensionality; intro p
    rw [RELAT_1.dom_iff]
    constructor
    · rintro ⟨y, hy⟩; exact (ZFMISC_1.th87.mp (hsub _ hy)).1
    · intro hp
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      refine ⟨f a b, (AXIOMS.sep_iff _ _ _).mpr ⟨ZFMISC_1.th87.mpr ⟨hp, hf a b ha hb⟩, a, b, ha, hb, rfl⟩⟩
  exact ⟨⟨hfun, hsub⟩, fun _ => hdom, fun h => by
    subst h
    have hp0 : ZFMISC_1.product (ZFMISC_1.product (∅ : TarskiSet.{u}) ∅) (∅ : TarskiSet.{u}) = ∅ :=
      (ZFMISC_1.th90 (X := _) (Y := ∅)).mpr (Or.inr rfl)
    rw [hp0] at hsub
    exact subset_antisymm hsub (fun _ hx => False.elim (not_mem_empty _ hx))⟩

private theorem mkBinOp_apply {X : TarskiSet.{u}}
    {f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u}}
    (hf : ∀ a b, a ∈ X → b ∈ X → f a b ∈ X)
    {a b : TarskiSet.{u}} (ha : a ∈ X) (hb : b ∈ X) :
    BINOP_1.apply2 (mkBinOp X f) a b = f a b := by
  have hbo := mkBinOp_isBinOp hf
  have hmem : TARSKI.pair (TARSKI.pair a b) (f a b) ∈ mkBinOp X f :=
    (AXIOMS.sep_iff _ _ _).mpr
      ⟨ZFMISC_1.th87.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, hf a b ha hb⟩, a, b, ha, hb, rfl⟩
  exact ((FUNCT_1.th1 hbo.1.1.2).mp hmem).2.symm

private theorem binop_ext {X F G : TarskiSet.{u}}
    (hF : BINOP_1.isBinOp F X) (hG : BINOP_1.isBinOp G X)
    (heq : ∀ a b, a ∈ X → b ∈ X → BINOP_1.apply2 F a b = BINOP_1.apply2 G a b) :
    F = G := by
  by_cases hX : X = (∅ : TarskiSet.{u})
  · subst hX
    have h0 : ZFMISC_1.product (ZFMISC_1.product (∅ : TarskiSet.{u}) ∅) ∅ = ∅ :=
      (ZFMISC_1.th90 (X := _) (Y := ∅)).mpr (Or.inr rfl)
    exact (subset_antisymm (h0 ▸ hF.1.2) (fun _ h => False.elim (not_mem_empty _ h))).trans
      (subset_antisymm (h0 ▸ hG.1.2) (fun _ h => False.elim (not_mem_empty _ h))).symm
  · apply FUNCT_1.th2 hF.1.1 hG.1.1
    · exact (hF.2.1 hX).trans (hG.2.1 hX).symm
    · intro p hp
      rw [hF.2.1 hX] at hp
      rcases (ZFMISC_1.def2 _ _ _).mp hp with ⟨a, b, ha, hb, rfl⟩
      exact heq a b ha hb

private theorem lat_join_mem {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.join L.toJoinSemiLattStr a b ∈ L.carrier := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product L.carrier L.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  have hdom : RELAT_1.dom L.L_join = ZFMISC_1.product L.carrier L.carrier := L.hJoin.2.1 hL.1
  have hpair : TARSKI.pair (TARSKI.pair a b) (FUNCT_1.apply L.L_join (TARSKI.pair a b)) ∈ L.L_join :=
    (FUNCT_1.th1 L.hJoin.1.1.2).mpr ⟨hdom.symm ▸ hp, rfl⟩
  exact (ZFMISC_1.th87.mp (L.hJoin.1.2 _ hpair)).2

private theorem lat_meet_mem {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr a b ∈ L.carrier := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product L.carrier L.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  have hdom : RELAT_1.dom L.L_meet = ZFMISC_1.product L.carrier L.carrier := L.hMeet.2.1 hL.1
  have hpair : TARSKI.pair (TARSKI.pair a b) (FUNCT_1.apply L.L_meet (TARSKI.pair a b)) ∈ L.L_meet :=
    (FUNCT_1.th1 L.hMeet.1.1.2).mpr ⟨hdom.symm ▸ hp, rfl⟩
  exact (ZFMISC_1.th87.mp (L.hMeet.1.2 _ hpair)).2

private theorem lat_le_refl {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr a a := by
  unfold LATTICES.le
  have hja : LATTICES.meet L.toMeetSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a a) = a :=
    hL.2.2.2.2.2.2 a a ha ha
  have hmc : LATTICES.meet L.toMeetSemiLattStr (LATTICES.join L.toJoinSemiLattStr a a) a = a :=
    (hL.2.2.2.2.1 _ a (lat_join_mem hL ha ha) ha).trans hja
  have hma := hL.2.2.2.1 (LATTICES.join L.toJoinSemiLattStr a a) a (lat_join_mem hL ha ha) ha
  rw [hmc] at hma
  exact hma

private theorem lat_le_trans {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hbc : LATTICES.le L.toJoinSemiLattStr b c) :
    LATTICES.le L.toJoinSemiLattStr a c := by
  unfold LATTICES.le at hab hbc ⊢
  rw [← hbc, hL.2.2.1 a b c ha hb hc, hab]

private theorem lat_le_antisymm {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hba : LATTICES.le L.toJoinSemiLattStr b a) :
    a = b := by
  unfold LATTICES.le at hab hba
  rw [← hba, hL.2.1 b a hb ha, hab]

private theorem lat_le_join_left {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a b) := by
  unfold LATTICES.le
  rw [hL.2.2.1 a a b ha ha hb, lat_le_refl hL ha]

private theorem lat_le_join_right {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr b (LATTICES.join L.toJoinSemiLattStr a b) := by
  rw [hL.2.1 a b ha hb]; exact lat_le_join_left hL hb ha

private theorem lat_join_le {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hac : LATTICES.le L.toJoinSemiLattStr a c) (hbc : LATTICES.le L.toJoinSemiLattStr b c) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b) c := by
  unfold LATTICES.le at hac hbc ⊢
  rw [← hL.2.2.1 a b c ha hb hc, hbc, hac]

private theorem lat_meet_le_right {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) b :=
  hL.2.2.2.1 a b ha hb

private theorem lat_meet_le_left {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) a := by
  rw [hL.2.2.2.2.1 a b ha hb]; exact lat_meet_le_right hL hb ha

private theorem lat_le_iff_meet {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr a b ↔ LATTICES.meet L.toMeetSemiLattStr a b = a := by
  constructor
  · intro hab
    unfold LATTICES.le at hab
    rw [← hab]
    exact hL.2.2.2.2.2.2 a b ha hb
  · intro hm
    rw [← hm]
    exact lat_meet_le_right hL ha hb

private theorem lat_le_meet {L : LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hca : LATTICES.le L.toJoinSemiLattStr c a) (hcb : LATTICES.le L.toJoinSemiLattStr c b) :
    LATTICES.le L.toJoinSemiLattStr c (LATTICES.meet L.toMeetSemiLattStr a b) := by
  apply (lat_le_iff_meet hL hc (lat_meet_mem hL ha hb)).mpr
  rw [hL.2.2.2.2.2.1 c a b hc ha hb, (lat_le_iff_meet hL hc ha).mp hca, (lat_le_iff_meet hL hc hb).mp hcb]

-- ============================================================================
-- 1. Boolean Lattice of Subsets (Def1, Th1–Th5)
-- ============================================================================

/-- Mizar `LATTICE3:def 1`: `BooleLatt X`, the Boolean lattice of all subsets of `X`. -/
noncomputable def BooleLatt (X : TarskiSet.{u}) : LATTICES.LattStr.{u} :=
  { carrier := ZFMISC_1.bool X
    L_join := mkBinOp (ZFMISC_1.bool X) (fun Y Z => Y ∪ Z)
    hJoin := mkBinOp_isBinOp fun Y Z hY hZ =>
      (ZFMISC_1.def1 X (Y ∪ Z)).mpr fun x hx =>
        ((XBOOLE_0.def3 Y Z x).mp hx).elim
          ((ZFMISC_1.def1 X Y).mp hY x) ((ZFMISC_1.def1 X Z).mp hZ x)
    L_meet := mkBinOp (ZFMISC_1.bool X) (fun Y Z => Y ∩ Z)
    hMeet := mkBinOp_isBinOp fun Y Z hY _ =>
      (ZFMISC_1.def1 X (Y ∩ Z)).mpr fun x hx =>
        (ZFMISC_1.def1 X Y).mp hY x ((XBOOLE_0.def4 Y Z x).mp hx).1 }

theorem BooleLatt_nonempty (X : TarskiSet.{u}) :
    ¬ STRUCT_0.isEmpty (BooleLatt X).toOneSorted := by
  intro h
  have hm : (∅ : TarskiSet.{u}) ∈ (BooleLatt X).carrier :=
    (ZFMISC_1.def1 X ∅).mpr fun _ hx => False.elim (not_mem_empty _ hx)
  rw [h] at hm
  exact not_mem_empty _ hm

/-- Mizar `LATTICE3:1`: join and meet in `BooleLatt X` are `∪` and `∩`. -/
theorem th1 {X x y : TarskiSet.{u}}
    (hx : x ∈ (BooleLatt X).carrier) (hy : y ∈ (BooleLatt X).carrier) :
    LATTICES.join (BooleLatt X).toJoinSemiLattStr x y = x ∪ y ∧
    LATTICES.meet (BooleLatt X).toMeetSemiLattStr x y = x ∩ y :=
  ⟨mkBinOp_apply (fun Y Z hY hZ => (ZFMISC_1.def1 X (Y ∪ Z)).mpr fun z hz =>
      ((XBOOLE_0.def3 Y Z z).mp hz).elim ((ZFMISC_1.def1 X Y).mp hY z) ((ZFMISC_1.def1 X Z).mp hZ z)) hx hy,
   mkBinOp_apply (fun Y Z hY _ => (ZFMISC_1.def1 X (Y ∩ Z)).mpr fun z hz =>
      (ZFMISC_1.def1 X Y).mp hY z ((XBOOLE_0.def4 Y Z z).mp hz).1) hx hy⟩

/-- Mizar `LATTICE3:2`: order in `BooleLatt X` is subset inclusion `⊆`. -/
theorem th2 {X x y : TarskiSet.{u}}
    (hx : x ∈ (BooleLatt X).carrier) (hy : y ∈ (BooleLatt X).carrier) :
    LATTICES.le (BooleLatt X).toJoinSemiLattStr x y ↔ x ⊆ y := by
  unfold LATTICES.le
  rw [(th1 hx hy).1]
  constructor
  · intro heq z hz; rw [← heq]; exact (XBOOLE_0.def3 x y z).mpr (Or.inl hz)
  · intro hsub
    apply subset_antisymm
    · intro z hz; exact ((XBOOLE_0.def3 x y z).mp hz).elim (hsub z) id
    · intro z hz; exact (XBOOLE_0.def3 x y z).mpr (Or.inr hz)

theorem BooleLatt_isLattice (X : TarskiSet.{u}) : LATTICES.isLattice (BooleLatt X) := by
  refine ⟨BooleLatt_nonempty X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; rw [(th1 ha hb).1, (th1 hb ha).1, XBOOLE_0.union_comm]
  · intro a b c ha hb hc
    have hab : a ∪ b ∈ (BooleLatt X).carrier := (th1 ha hb).1 ▸
      ((ZFMISC_1.def1 X (a ∪ b)).mpr fun z hz => ((XBOOLE_0.def3 a b z).mp hz).elim
        ((ZFMISC_1.def1 X a).mp ha z) ((ZFMISC_1.def1 X b).mp hb z))
    have hbc : b ∪ c ∈ (BooleLatt X).carrier := (th1 hb hc).1 ▸
      ((ZFMISC_1.def1 X (b ∪ c)).mpr fun z hz => ((XBOOLE_0.def3 b c z).mp hz).elim
        ((ZFMISC_1.def1 X b).mp hb z) ((ZFMISC_1.def1 X c).mp hc z))
    rw [(th1 ha hb).1, (th1 hb hc).1, (th1 hab hc).1, (th1 ha hbc).1, XBOOLE_1.th4]
  · intro a b ha hb
    have hab : a ∩ b ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (a ∩ b)).mpr fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1
    rw [(th1 ha hb).2, (th1 hab hb).1]
    apply subset_antisymm
    · intro z hz; exact ((XBOOLE_0.def3 _ _ z).mp hz).elim (fun h => ((XBOOLE_0.def4 a b z).mp h).2) id
    · intro z hz; exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz)
  · intro a b ha hb; rw [(th1 ha hb).2, (th1 hb ha).2, XBOOLE_0.inter_comm]
  · intro a b c ha hb hc
    have hab : a ∩ b ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (a ∩ b)).mpr fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1
    have hbc : b ∩ c ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (b ∩ c)).mpr fun z hz => (ZFMISC_1.def1 X b).mp hb z ((XBOOLE_0.def4 b c z).mp hz).1
    rw [(th1 ha hb).2, (th1 hb hc).2, (th1 hab hc).2, (th1 ha hbc).2, XBOOLE_1.th16]
  · intro a b ha hb
    have hab : a ∪ b ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (a ∪ b)).mpr fun z hz => ((XBOOLE_0.def3 a b z).mp hz).elim
        ((ZFMISC_1.def1 X a).mp ha z) ((ZFMISC_1.def1 X b).mp hb z)
    rw [(th1 ha hb).1, (th1 ha hab).2]
    apply subset_antisymm (fun z hz => ((XBOOLE_0.def4 _ _ z).mp hz).1)
      (fun z hz => (XBOOLE_0.def4 _ _ z).mpr ⟨hz, (XBOOLE_0.def3 a b z).mpr (Or.inl hz)⟩)

/-- Mizar `LATTICE3:3`: `BooleLatt X` is lower-bounded with `Bottom = ∅`. -/
theorem th3 (X : TarskiSet.{u}) :
    LATTICES.isLowerBounded (BooleLatt X).toMeetSemiLattStr ∧
    LATTICES.Bottom (BooleLatt X).toMeetSemiLattStr = (∅ : TarskiSet.{u}) := by
  have h0 : (∅ : TarskiSet.{u}) ∈ (BooleLatt X).carrier :=
    (ZFMISC_1.def1 X ∅).mpr fun _ h => False.elim (not_mem_empty _ h)
  have hspec : ∀ a, a ∈ (BooleLatt X).carrier →
      LATTICES.meet (BooleLatt X).toMeetSemiLattStr ∅ a = ∅ ∧
      LATTICES.meet (BooleLatt X).toMeetSemiLattStr a ∅ = ∅ := fun a ha => by
    rw [(th1 h0 ha).2, (th1 ha h0).2]
    have h1 : (∅ : TarskiSet.{u}) ∩ a = ∅ := by
      apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4, XBOOLE_0.empty_iff]
      exact ⟨fun h => h.1, False.elim⟩
    exact ⟨h1, (XBOOLE_0.inter_comm a ∅).trans h1⟩
  have hLB : LATTICES.isLowerBounded (BooleLatt X).toMeetSemiLattStr := ⟨∅, h0, hspec⟩
  exact ⟨hLB, (LATTICES.Bottom_unique hLB h0 hspec).symm⟩

/-- Mizar `LATTICE3:4`: `BooleLatt X` is upper-bounded with `Top = X`. -/
theorem th4 (X : TarskiSet.{u}) :
    LATTICES.isUpperBounded (BooleLatt X).toJoinSemiLattStr ∧
    LATTICES.Top (BooleLatt X).toJoinSemiLattStr = X := by
  have h1 : X ∈ (BooleLatt X).carrier := (ZFMISC_1.def1 X X).mpr (TARSKI.subset_refl X)
  have hspec : ∀ a, a ∈ (BooleLatt X).carrier →
      LATTICES.join (BooleLatt X).toJoinSemiLattStr X a = X ∧
      LATTICES.join (BooleLatt X).toJoinSemiLattStr a X = X := fun a ha => by
    rw [(th1 h1 ha).1, (th1 ha h1).1]
    have hu : X ∪ a = X := by
      apply subset_antisymm (fun z hz => ((XBOOLE_0.def3 X a z).mp hz).elim id ((ZFMISC_1.def1 X a).mp ha z))
        (fun z hz => (XBOOLE_0.def3 X a z).mpr (Or.inl hz))
    exact ⟨hu, (XBOOLE_0.union_comm a X).trans hu⟩
  have hUB : LATTICES.isUpperBounded (BooleLatt X).toJoinSemiLattStr := ⟨X, h1, hspec⟩
  exact ⟨hUB, (LATTICES.Top_unique hUB h1 hspec).symm⟩

theorem BooleLatt_isBoolean (X : TarskiSet.{u}) : LATTICES.isBoolean (BooleLatt X) := by
  refine ⟨⟨(th3 X).1, (th4 X).1⟩, ?_, ?_⟩
  · intro b hb
    have hcomp : X \ b ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (X \ b)).mpr fun z hz => ((XBOOLE_0.def5 X b z).mp hz).1
    have hu : (X \ b) ∪ b = X := by
      apply subset_antisymm
      · intro z hz; exact ((XBOOLE_0.def3 _ _ z).mp hz).elim (fun h => ((XBOOLE_0.def5 X b z).mp h).1) ((ZFMISC_1.def1 X b).mp hb z)
      · intro z hz; by_cases hzb : z ∈ b
        · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr hzb)
        · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl ((XBOOLE_0.def5 X b z).mpr ⟨hz, hzb⟩))
    have hi : (X \ b) ∩ b = (∅ : TarskiSet.{u}) := by
      apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.empty_iff]
      exact ⟨fun ⟨⟨_, hn⟩, hzb⟩ => hn hzb, False.elim⟩
    refine ⟨X \ b, hcomp, ?_, ?_, ?_, ?_⟩
    · rw [(th1 hcomp hb).1, hu, (th4 X).2]
    · rw [(th1 hb hcomp).1, XBOOLE_0.union_comm, hu, (th4 X).2]
    · rw [(th1 hcomp hb).2, hi, (th3 X).2]
    · rw [(th1 hb hcomp).2, XBOOLE_0.inter_comm, hi, (th3 X).2]
  · intro a b c ha hb hc
    have hbc : b ∪ c ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (b ∪ c)).mpr fun z hz => ((XBOOLE_0.def3 b c z).mp hz).elim
        ((ZFMISC_1.def1 X b).mp hb z) ((ZFMISC_1.def1 X c).mp hc z)
    have hab : a ∩ b ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (a ∩ b)).mpr fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a b z).mp hz).1
    have hac : a ∩ c ∈ (BooleLatt X).carrier :=
      (ZFMISC_1.def1 X (a ∩ c)).mpr fun z hz => (ZFMISC_1.def1 X a).mp ha z ((XBOOLE_0.def4 a c z).mp hz).1
    rw [(th1 hb hc).1, (th1 ha hbc).2, (th1 ha hb).2, (th1 ha hc).2, (th1 hab hac).1, XBOOLE_1.th23]

/-- Mizar `LATTICE3:5`: the complement of `x` in `BooleLatt X` is `X \ x`. -/
theorem th5 {X x : TarskiSet.{u}} (hx : x ∈ (BooleLatt X).carrier) :
    LATTICES.isComplementOf (BooleLatt X) (X \ x) x := by
  have hcomp : X \ x ∈ (BooleLatt X).carrier :=
    (ZFMISC_1.def1 X (X \ x)).mpr fun z hz => ((XBOOLE_0.def5 X x z).mp hz).1
  have hu : (X \ x) ∪ x = X := by
    apply subset_antisymm
    · intro z hz; exact ((XBOOLE_0.def3 _ _ z).mp hz).elim (fun h => ((XBOOLE_0.def5 X x z).mp h).1) ((ZFMISC_1.def1 X x).mp hx z)
    · intro z hz; by_cases hzx : z ∈ x
      · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inr hzx)
      · exact (XBOOLE_0.def3 _ _ z).mpr (Or.inl ((XBOOLE_0.def5 X x z).mpr ⟨hz, hzx⟩))
  have hi : (X \ x) ∩ x = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro z; rw [XBOOLE_0.def4, XBOOLE_0.def5, XBOOLE_0.empty_iff]
    exact ⟨fun ⟨⟨_, hn⟩, hzx⟩ => hn hzx, False.elim⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(th1 hcomp hx).1, hu, (th4 X).2]
  · rw [(th1 hx hcomp).1, XBOOLE_0.union_comm, hu, (th4 X).2]
  · rw [(th1 hcomp hx).2, hi, (th3 X).2]
  · rw [(th1 hx hcomp).2, XBOOLE_0.inter_comm, hi, (th3 X).2]

-- ============================================================================
-- 2. Correspondence Between Lattices and Posets (Def2–Def15, Th6–Th20)
-- ============================================================================

theorem LattRel_isRelOf (L : LATTICES.LattStr.{u}) :
    RELSET_1.isRelationOf (FILTER_1.LattRel L) L.carrier L.carrier := by
  have hspec := Classical.choose_spec (XBOOLE_0.sch_separation (ZFMISC_1.product L.carrier L.carrier)
    (fun z => LATTICES.le L.toJoinSemiLattStr (XTUPLE_0.fst z) (XTUPLE_0.snd z)))
  exact fun z hz => ((hspec z).mp hz).1

/-- Mizar `LATTICE3:def 2`: `LattPOSet L = RelStr(# the carrier of L, LattRel L #)`. -/
noncomputable def LattPOSet (L : LATTICES.LattStr.{u}) : ORDERS_2.RelStr.{u} :=
  { carrier := L.carrier
    InternalRel := FILTER_1.LattRel L
    internalRel_rel := LattRel_isRelOf L }

theorem LattPOSet_isPoset {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    ORDERS_2.isPoset (LattPOSet L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (FILTER_1.th31 hx hx).mpr (lat_le_refl hL hx)
  · intro x y z hx hy hz hxy hyz
    exact (FILTER_1.th31 hx hz).mpr (lat_le_trans hL hx hy hz
      ((FILTER_1.th31 hx hy).mp hxy) ((FILTER_1.th31 hy hz).mp hyz))
  · intro x y hx hy hxy hyx
    exact lat_le_antisymm hL hx hy
      ((FILTER_1.th31 hx hy).mp hxy) ((FILTER_1.th31 hy hx).mp hyx)

theorem LattPOSet_nonempty {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    ¬ STRUCT_0.isEmpty (LattPOSet L).toOneSorted :=
  hL.1

/-- Mizar `LATTICE3:def 3`: `p%` (element of `L` viewed in `LattPOSet L`). -/
def toPosetElem (p : TarskiSet.{u}) : TarskiSet.{u} := p

/-- Mizar `LATTICE3:def 4`: `%p` (element of `LattPOSet L` viewed in `L`). -/
def toLattElem (p : TarskiSet.{u}) : TarskiSet.{u} := p

/-- Mizar `LATTICE3:7`: `p [= q ↔ p% <= q%`. -/
theorem th7 {L : LATTICES.LattStr.{u}} {p q : TarskiSet.{u}}
    (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr p q ↔ ORDERS_2.le (LattPOSet L) (toPosetElem p) (toPosetElem q) :=
  (FILTER_1.th31 hp hq).symm

/-- Mizar `LATTICE3:6`: lattices with the same `LattPOSet` are equal. -/
theorem th6 {L1 L2 : LATTICES.LattStr.{u}}
    (h1 : LATTICES.isLattice L1) (h2 : LATTICES.isLattice L2)
    (heq : LattPOSet L1 = LattPOSet L2) : L1 = L2 := by
  have hcar : L1.carrier = L2.carrier := congrArg (fun R => R.carrier) heq
  have hrel : FILTER_1.LattRel L1 = FILTER_1.LattRel L2 := congrArg (fun R => R.InternalRel) heq
  have hle : ∀ a b, a ∈ L1.carrier → b ∈ L1.carrier →
      (LATTICES.le L1.toJoinSemiLattStr a b ↔ LATTICES.le L2.toJoinSemiLattStr a b) := fun a b ha hb => by
    rw [← FILTER_1.th31 ha hb, hrel, FILTER_1.th31 (hcar ▸ ha) (hcar ▸ hb)]
  have hjoin : L1.L_join = L2.L_join := by
    apply binop_ext L1.hJoin (hcar ▸ L2.hJoin)
    intro a b ha hb
    have h1ab := lat_join_mem h1 ha hb
    have h2ab : LATTICES.join L2.toJoinSemiLattStr a b ∈ L1.carrier :=
      hcar ▸ lat_join_mem h2 (hcar ▸ ha) (hcar ▸ hb)
    apply lat_le_antisymm h1 h1ab h2ab
    · exact lat_join_le h1 ha hb h2ab
        ((hle a _ ha h2ab).mpr (lat_le_join_left h2 (hcar ▸ ha) (hcar ▸ hb)))
        ((hle b _ hb h2ab).mpr (lat_le_join_right h2 (hcar ▸ ha) (hcar ▸ hb)))
    · exact (hle _ _ h2ab h1ab).mpr (lat_join_le h2 (hcar ▸ ha) (hcar ▸ hb) (hcar ▸ h1ab)
        ((hle a _ ha h1ab).mp (lat_le_join_left h1 ha hb))
        ((hle b _ hb h1ab).mp (lat_le_join_right h1 ha hb)))
  have hmeet : L1.L_meet = L2.L_meet := by
    apply binop_ext L1.hMeet (hcar ▸ L2.hMeet)
    intro a b ha hb
    have h1ab := lat_meet_mem h1 ha hb
    have h2ab : LATTICES.meet L2.toMeetSemiLattStr a b ∈ L1.carrier :=
      hcar ▸ lat_meet_mem h2 (hcar ▸ ha) (hcar ▸ hb)
    apply lat_le_antisymm h1 h1ab h2ab
    · exact (hle _ _ h1ab h2ab).mpr (lat_le_meet h2 (hcar ▸ ha) (hcar ▸ hb) (hcar ▸ h1ab)
        ((hle _ a h1ab ha).mp (lat_meet_le_left h1 ha hb))
        ((hle _ b h1ab hb).mp (lat_meet_le_right h1 ha hb)))
    · exact lat_le_meet h1 ha hb h2ab
        ((hle _ a h2ab ha).mpr (lat_meet_le_left h2 (hcar ▸ ha) (hcar ▸ hb)))
        ((hle _ b h2ab hb).mpr (lat_meet_le_right h2 (hcar ▸ ha) (hcar ▸ hb)))
  cases L1 with | mk m1 j1 hj1 =>
  cases m1 with | mk os1 me1 hme1 =>
  cases os1 with | mk c1 =>
  cases L2 with | mk m2 j2 hj2 =>
  cases m2 with | mk os2 me2 hme2 =>
  cases os2 with | mk c2 =>
  dsimp only at hcar hjoin hmeet
  subst hcar; subst hjoin; subst hmeet
  rfl

/-- Mizar `LATTICE3:def 5`: dual relational structure `A~`. -/
noncomputable def dualRelStr (A : ORDERS_2.RelStr.{u}) : ORDERS_2.RelStr.{u} :=
  { carrier := A.carrier
    InternalRel := RELAT_1.converse A.InternalRel
    internalRel_rel := fun z hz => by
      rcases (RELAT_1.converse_isRelation A.InternalRel) z hz with ⟨x, y, rfl⟩
      have hxy := (RELAT_1.def7 A.InternalRel x y).mp hz
      have hp := ZFMISC_1.th87.mp (A.internalRel_rel _ hxy)
      exact ZFMISC_1.th87.mpr ⟨hp.2, hp.1⟩ }

theorem dualRelStr_isPoset {A : ORDERS_2.RelStr.{u}} (hA : ORDERS_2.isPoset A) :
    ORDERS_2.isPoset (dualRelStr A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (RELAT_1.def7 A.InternalRel x x).mpr (hA.1 x hx)
  · intro x y z hx hy hz hxy hyz
    have h1 := (RELAT_1.def7 A.InternalRel x y).mp hxy
    have h2 := (RELAT_1.def7 A.InternalRel y z).mp hyz
    exact (RELAT_1.def7 A.InternalRel x z).mpr (hA.2.1 z y x hz hy hx h2 h1)
  · intro x y hx hy hxy hyx
    have h1 := (RELAT_1.def7 A.InternalRel x y).mp hxy
    have h2 := (RELAT_1.def7 A.InternalRel y x).mp hyx
    exact (hA.2.2 y x hy hx h1 h2).symm

/-- Mizar `LATTICE3:8`: `(A~)~ = A`. -/
theorem th8 (A : ORDERS_2.RelStr.{u}) : dualRelStr (dualRelStr A) = A := by
  cases A with | mk os rel hrel =>
  cases os with | mk car =>
  unfold dualRelStr
  dsimp only
  congr 1
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    rcases (RELAT_1.converse_isRelation _) z hz with ⟨x, y, rfl⟩
    exact (RELAT_1.def7 rel y x).mp ((RELAT_1.def7 _ x y).mp hz)
  · intro hz
    rcases (ZFMISC_1.def2 car car z).mp (hrel z hz) with ⟨x, y, _, _, rfl⟩
    exact (RELAT_1.def7 _ x y).mpr ((RELAT_1.def7 rel y x).mpr hz)

/-- Mizar `LATTICE3:def 6` / `def 7`: dual element casts. -/
def toDualElem (a : TarskiSet.{u}) : TarskiSet.{u} := a
def fromDualElem (a : TarskiSet.{u}) : TarskiSet.{u} := a

/-- Mizar `LATTICE3:9`: `a <= b ↔ b~ <= a~`. -/
theorem th9 {A : ORDERS_2.RelStr.{u}} {a b : TarskiSet.{u}} :
    ORDERS_2.le A a b ↔ ORDERS_2.le (dualRelStr A) (toDualElem b) (toDualElem a) :=
  (RELAT_1.def7 A.InternalRel b a).symm

/-- Mizar `LATTICE3:def 8`: `a is_<=_than X`. -/
def isLEThan (A : ORDERS_2.RelStr.{u}) (a X : TarskiSet.{u}) : Prop :=
  ∀ b, b ∈ A.carrier → b ∈ X → ORDERS_2.le A a b

/-- Mizar `LATTICE3:def 9`: `X is_<=_than a`. -/
def isSetLEThan (A : ORDERS_2.RelStr.{u}) (X a : TarskiSet.{u}) : Prop :=
  ∀ b, b ∈ A.carrier → b ∈ X → ORDERS_2.le A b a

/-- Mizar `LATTICE3:def 10`: `IT is with_suprema`. -/
def withSuprema (A : ORDERS_2.RelStr.{u}) : Prop :=
  ¬ STRUCT_0.isEmpty A.toOneSorted ∧
  ∀ x y, x ∈ A.carrier → y ∈ A.carrier →
    ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A x z ∧ ORDERS_2.le A y z ∧
      ∀ z', z' ∈ A.carrier → ORDERS_2.le A x z' → ORDERS_2.le A y z' → ORDERS_2.le A z z'

/-- Mizar `LATTICE3:def 11`: `IT is with_infima`. -/
def withInfima (A : ORDERS_2.RelStr.{u}) : Prop :=
  ¬ STRUCT_0.isEmpty A.toOneSorted ∧
  ∀ x y, x ∈ A.carrier → y ∈ A.carrier →
    ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A z x ∧ ORDERS_2.le A z y ∧
      ∀ z', z' ∈ A.carrier → ORDERS_2.le A z' x → ORDERS_2.le A z' y → ORDERS_2.le A z' z

/-- Mizar `LATTICE3:10`: `A is with_suprema ↔ A~ is with_infima`. -/
theorem th10 (A : ORDERS_2.RelStr.{u}) :
    withSuprema A ↔ withInfima (dualRelStr A) := by
  constructor
  · rintro ⟨hne, hsup⟩
    refine ⟨hne, fun x y hx hy => ?_⟩
    rcases hsup x y hx hy with ⟨z, hz, hxz, hyz, hleast⟩
    exact ⟨z, hz, th9.mp hxz, th9.mp hyz, fun z' hz' hx' hy' => th9.mp (hleast z' hz' (th9.mpr hx') (th9.mpr hy'))⟩
  · rintro ⟨hne, hinf⟩
    refine ⟨hne, fun x y hx hy => ?_⟩
    rcases hinf x y hx hy with ⟨z, hz, hzx, hzy, hgreat⟩
    exact ⟨z, hz, th9.mpr hzx, th9.mpr hzy, fun z' hz' hx' hy' => th9.mpr (hgreat z' hz' (th9.mp hx') (th9.mp hy'))⟩

/-- Mizar `LATTICE3:11`: `LattPOSet L` has suprema and infima. -/
theorem th11 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    withSuprema (LattPOSet L) ∧ withInfima (LattPOSet L) := by
  constructor
  · refine ⟨hL.1, fun x y hx hy => ?_⟩
    refine ⟨LATTICES.join L.toJoinSemiLattStr x y, lat_join_mem hL hx hy,
      (th7 hx (lat_join_mem hL hx hy)).mp (lat_le_join_left hL hx hy),
      (th7 hy (lat_join_mem hL hx hy)).mp (lat_le_join_right hL hx hy),
      fun z hz hxz hyz => (th7 (lat_join_mem hL hx hy) hz).mp
        (lat_join_le hL hx hy hz ((th7 hx hz).mpr hxz) ((th7 hy hz).mpr hyz))⟩
  · refine ⟨hL.1, fun x y hx hy => ?_⟩
    refine ⟨LATTICES.meet L.toMeetSemiLattStr x y, lat_meet_mem hL hx hy,
      (th7 (lat_meet_mem hL hx hy) hx).mp (lat_meet_le_left hL hx hy),
      (th7 (lat_meet_mem hL hx hy) hy).mp (lat_meet_le_right hL hx hy),
      fun z hz hzx hzy => (th7 hz (lat_meet_mem hL hx hy)).mp
        (lat_le_meet hL hx hy hz ((th7 hz hx).mpr hzx) ((th7 hz hy).mpr hzy))⟩

/-- Mizar `LATTICE3:def 12`: `IT is complete` Poset. -/
def isCompletePoset (A : ORDERS_2.RelStr.{u}) : Prop :=
  ∀ X, ∃ a, a ∈ A.carrier ∧ isSetLEThan A X a ∧
    ∀ b, b ∈ A.carrier → isSetLEThan A X b → ORDERS_2.le A a b

/-- Mizar `LATTICE3:12`: a complete poset has suprema and infima. -/
theorem th12 {A : ORDERS_2.RelStr.{u}} (hcomp : isCompletePoset A) :
    withSuprema A ∧ withInfima A := by
  have hne : ¬ STRUCT_0.isEmpty A.toOneSorted := by
    rcases hcomp (∅ : TarskiSet.{u}) with ⟨a, ha, _, _⟩
    intro h; rw [h] at ha; exact not_mem_empty _ ha
  constructor
  · refine ⟨hne, fun x y hx hy => ?_⟩
    rcases hcomp (TARSKI.upair x y) with ⟨z, hz, hub, hleast⟩
    refine ⟨z, hz, hub x hx ((TARSKI.def2 x y x).mpr (Or.inl rfl)),
      hub y hy ((TARSKI.def2 x y y).mpr (Or.inr rfl)), fun z' hz' hxz' hyz' => ?_⟩
    apply hleast z' hz'
    intro b _ hb
    rcases (TARSKI.def2 x y b).mp hb with rfl | rfl
    · exact hxz'
    · exact hyz'
  · refine ⟨hne, fun x y hx hy => ?_⟩
    let L := AXIOMS.sep A.carrier (fun c => ORDERS_2.le A c x ∧ ORDERS_2.le A c y)
    rcases hcomp L with ⟨z, hz, hub, hleast⟩
    refine ⟨z, hz,
      hleast x hx (fun b _ hb => ((AXIOMS.sep_iff _ _ b).mp hb).2.1),
      hleast y hy (fun b _ hb => ((AXIOMS.sep_iff _ _ b).mp hb).2.2),
      fun z' hz' hzx hzy => hub z' hz' ((AXIOMS.sep_iff _ _ z').mpr ⟨hz', hzx, hzy⟩)⟩

/-- Mizar `LATTICE3:def 13`: join `a "/" b` in a poset with suprema. -/
noncomputable def posetJoin (A : ORDERS_2.RelStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A a z ∧ ORDERS_2.le A b z ∧
      ∀ c, c ∈ A.carrier → ORDERS_2.le A a c → ORDERS_2.le A b c → ORDERS_2.le A z c
    then Classical.choose h else (∅ : TarskiSet.{u})

theorem posetJoin_spec {A : ORDERS_2.RelStr.{u}} (hS : withSuprema A)
    {a b : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier) :
    posetJoin A a b ∈ A.carrier ∧ ORDERS_2.le A a (posetJoin A a b) ∧ ORDERS_2.le A b (posetJoin A a b) ∧
    ∀ c, c ∈ A.carrier → ORDERS_2.le A a c → ORDERS_2.le A b c → ORDERS_2.le A (posetJoin A a b) c := by
  classical
  have hex := hS.2 a b ha hb
  unfold posetJoin; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem posetJoin_unique {A : ORDERS_2.RelStr.{u}} (hAnti : ORDERS_2.isAntisymmetric A)
    (hS : withSuprema A) {a b z : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hz : z ∈ A.carrier) (haz : ORDERS_2.le A a z) (hbz : ORDERS_2.le A b z)
    (hl : ∀ c, c ∈ A.carrier → ORDERS_2.le A a c → ORDERS_2.le A b c → ORDERS_2.le A z c) :
    posetJoin A a b = z := by
  have hs := posetJoin_spec hS ha hb
  exact hAnti _ z hs.1 hz (hs.2.2.2 z hz haz hbz) (hl _ hs.1 hs.2.1 hs.2.2.1)

/-- Mizar `LATTICE3:def 14`: meet `a "/" b` in a poset with infima. -/
noncomputable def posetMeet (A : ORDERS_2.RelStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ z, z ∈ A.carrier ∧ ORDERS_2.le A z a ∧ ORDERS_2.le A z b ∧
      ∀ c, c ∈ A.carrier → ORDERS_2.le A c a → ORDERS_2.le A c b → ORDERS_2.le A c z
    then Classical.choose h else (∅ : TarskiSet.{u})

theorem posetMeet_spec {A : ORDERS_2.RelStr.{u}} (hI : withInfima A)
    {a b : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier) :
    posetMeet A a b ∈ A.carrier ∧ ORDERS_2.le A (posetMeet A a b) a ∧ ORDERS_2.le A (posetMeet A a b) b ∧
    ∀ c, c ∈ A.carrier → ORDERS_2.le A c a → ORDERS_2.le A c b → ORDERS_2.le A c (posetMeet A a b) := by
  classical
  have hex := hI.2 a b ha hb
  unfold posetMeet; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem posetMeet_unique {A : ORDERS_2.RelStr.{u}} (hAnti : ORDERS_2.isAntisymmetric A)
    (hI : withInfima A) {a b z : TarskiSet.{u}} (ha : a ∈ A.carrier) (hb : b ∈ A.carrier)
    (hz : z ∈ A.carrier) (hza : ORDERS_2.le A z a) (hzb : ORDERS_2.le A z b)
    (hg : ∀ c, c ∈ A.carrier → ORDERS_2.le A c a → ORDERS_2.le A c b → ORDERS_2.le A c z) :
    posetMeet A a b = z := by
  have hs := posetMeet_spec hI ha hb
  exact hAnti _ z hs.1 hz (hg _ hs.1 hs.2.1 hs.2.2.1) (hs.2.2.2 z hz hza hzb)

/-- Mizar `LATTICE3:13`: commutativity of `posetJoin`. -/
theorem th13 {A : ORDERS_2.RelStr.{u}} (hAnti : ORDERS_2.isAntisymmetric A) (hS : withSuprema A)
    {u1 u2 : TarskiSet.{u}} (h1 : u1 ∈ A.carrier) (h2 : u2 ∈ A.carrier) :
    posetJoin A u1 u2 = posetJoin A u2 u1 := by
  have hs := posetJoin_spec hS h2 h1
  exact posetJoin_unique hAnti hS h1 h2 hs.1 hs.2.2.1 hs.2.1 (fun c hc h1c h2c => hs.2.2.2 c hc h2c h1c)

/-- Mizar `LATTICE3:14`: associativity of `posetJoin`. -/
theorem th14 {A : ORDERS_2.RelStr.{u}} (hTrans : ORDERS_2.isTransitive A)
    (hAnti : ORDERS_2.isAntisymmetric A) (hS : withSuprema A)
    {u1 u2 u3 : TarskiSet.{u}} (h1 : u1 ∈ A.carrier) (h2 : u2 ∈ A.carrier) (h3 : u3 ∈ A.carrier) :
    posetJoin A (posetJoin A u1 u2) u3 = posetJoin A u1 (posetJoin A u2 u3) := by
  have s12 := posetJoin_spec hS h1 h2
  have s23 := posetJoin_spec hS h2 h3
  have sR := posetJoin_spec hS h1 s23.1
  apply posetJoin_unique hAnti hS s12.1 h3 sR.1
  · exact s12.2.2.2 _ sR.1 sR.2.1 (hTrans u2 _ _ h2 s23.1 sR.1 s23.2.1 sR.2.2.1)
  · exact hTrans u3 _ _ h3 s23.1 sR.1 s23.2.2.1 sR.2.2.1
  · intro c hc h12c h3c
    exact sR.2.2.2 c hc (hTrans u1 _ c h1 s12.1 hc s12.2.1 h12c)
      (s23.2.2.2 c hc (hTrans u2 _ c h2 s12.1 hc s12.2.2.1 h12c) h3c)

/-- Mizar `LATTICE3:15`: commutativity of `posetMeet`. -/
theorem th15 {A : ORDERS_2.RelStr.{u}} (hAnti : ORDERS_2.isAntisymmetric A) (hI : withInfima A)
    {n1 n2 : TarskiSet.{u}} (h1 : n1 ∈ A.carrier) (h2 : n2 ∈ A.carrier) :
    posetMeet A n1 n2 = posetMeet A n2 n1 := by
  have hs := posetMeet_spec hI h2 h1
  exact posetMeet_unique hAnti hI h1 h2 hs.1 hs.2.2.1 hs.2.1 (fun c hc hc1 hc2 => hs.2.2.2 c hc hc2 hc1)

/-- Mizar `LATTICE3:16`: associativity of `posetMeet`. -/
theorem th16 {A : ORDERS_2.RelStr.{u}} (hTrans : ORDERS_2.isTransitive A)
    (hAnti : ORDERS_2.isAntisymmetric A) (hI : withInfima A)
    {n1 n2 n3 : TarskiSet.{u}} (h1 : n1 ∈ A.carrier) (h2 : n2 ∈ A.carrier) (h3 : n3 ∈ A.carrier) :
    posetMeet A (posetMeet A n1 n2) n3 = posetMeet A n1 (posetMeet A n2 n3) := by
  have s12 := posetMeet_spec hI h1 h2
  have s23 := posetMeet_spec hI h2 h3
  have sR := posetMeet_spec hI h1 s23.1
  apply posetMeet_unique hAnti hI s12.1 h3 sR.1
  · exact s12.2.2.2 _ sR.1 sR.2.1 (hTrans _ _ n2 sR.1 s23.1 h2 sR.2.2.1 s23.2.1)
  · exact hTrans _ _ n3 sR.1 s23.1 h3 sR.2.2.1 s23.2.2.1
  · intro c hc hc12 hc3
    exact sR.2.2.2 c hc (hTrans c _ n1 hc s12.1 h1 hc12 s12.2.1)
      (s23.2.2.2 c hc (hTrans c _ n2 hc s12.1 h2 hc12 s12.2.2.1) hc3)

/-- Mizar `LATTICE3:17`: absorption `(k1 "/" k2) "/" k2 = k2`. -/
theorem th17 {A : ORDERS_2.RelStr.{u}} (hRefl : ORDERS_2.isReflexive A)
    (hAnti : ORDERS_2.isAntisymmetric A) (hS : withSuprema A) (hI : withInfima A)
    {k1 k2 : TarskiSet.{u}} (h1 : k1 ∈ A.carrier) (h2 : k2 ∈ A.carrier) :
    posetJoin A (posetMeet A k1 k2) k2 = k2 := by
  have sm := posetMeet_spec hI h1 h2
  exact posetJoin_unique hAnti hS sm.1 h2 h2 sm.2.2.1 (hRefl k2 h2) (fun _ _ _ h => h)

/-- Mizar `LATTICE3:18`: absorption `k1 "/" (k1 "/" k2) = k1`. -/
theorem th18 {A : ORDERS_2.RelStr.{u}} (hRefl : ORDERS_2.isReflexive A)
    (hAnti : ORDERS_2.isAntisymmetric A) (hS : withSuprema A) (hI : withInfima A)
    {k1 k2 : TarskiSet.{u}} (h1 : k1 ∈ A.carrier) (h2 : k2 ∈ A.carrier) :
    posetMeet A k1 (posetJoin A k1 k2) = k1 := by
  have sj := posetJoin_spec hS h1 h2
  exact posetMeet_unique hAnti hI h1 sj.1 h1 (hRefl k1 h1) sj.2.1 (fun _ _ h _ => h)

/-- Mizar `LATTICE3:def 15`: `latt A`, the lattice induced by a poset with suprema and infima. -/
noncomputable def latt {A : ORDERS_2.RelStr.{u}} (hS : withSuprema A) (hI : withInfima A) :
    LATTICES.LattStr.{u} :=
  { carrier := A.carrier
    L_join := mkBinOp A.carrier (posetJoin A)
    hJoin := mkBinOp_isBinOp fun _ _ ha hb => (posetJoin_spec hS ha hb).1
    L_meet := mkBinOp A.carrier (posetMeet A)
    hMeet := mkBinOp_isBinOp fun _ _ ha hb => (posetMeet_spec hI ha hb).1 }

/-- Mizar `LATTICE3:19`: `latt A` is a lattice with `LattPOSet (latt A) = A`. -/
theorem th19 {A : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset A)
    (hS : withSuprema A) (hI : withInfima A) :
    LATTICES.isLattice (latt hS hI) ∧ A = LattPOSet (latt hS hI) := by
  have hJ : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      LATTICES.join (latt hS hI).toJoinSemiLattStr a b = posetJoin A a b :=
    fun a b ha hb => mkBinOp_apply (fun x y hx hy => (posetJoin_spec hS hx hy).1) ha hb
  have hM : ∀ a b, a ∈ A.carrier → b ∈ A.carrier →
      LATTICES.meet (latt hS hI).toMeetSemiLattStr a b = posetMeet A a b :=
    fun a b ha hb => mkBinOp_apply (fun x y hx hy => (posetMeet_spec hI hx hy).1) ha hb
  have hLat : LATTICES.isLattice (latt hS hI) := by
    refine ⟨hS.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb; rw [hJ a b ha hb, hJ b a hb ha]; exact th13 hP.2.2 hS ha hb
    · intro a b c ha hb hc
      rw [hJ a b ha hb, hJ b c hb hc, hJ _ c (posetJoin_spec hS ha hb).1 hc,
          hJ a _ ha (posetJoin_spec hS hb hc).1]
      exact (th14 hP.2.1 hP.2.2 hS ha hb hc).symm
    · intro a b ha hb
      rw [hM a b ha hb, hJ _ b (posetMeet_spec hI ha hb).1 hb]
      exact th17 hP.1 hP.2.2 hS hI ha hb
    · intro a b ha hb; rw [hM a b ha hb, hM b a hb ha]; exact th15 hP.2.2 hI ha hb
    · intro a b c ha hb hc
      rw [hM a b ha hb, hM b c hb hc, hM _ c (posetMeet_spec hI ha hb).1 hc,
          hM a _ ha (posetMeet_spec hI hb hc).1]
      exact (th16 hP.2.1 hP.2.2 hI ha hb hc).symm
    · intro a b ha hb
      rw [hJ a b ha hb, hM a _ ha (posetJoin_spec hS ha hb).1]
      exact th18 hP.1 hP.2.2 hS hI ha hb
  refine ⟨hLat, ?_⟩
  cases A with | mk os rel hrel =>
  cases os with | mk car =>
  unfold LattPOSet
  congr 1
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    rcases (ZFMISC_1.def2 car car z).mp (hrel z hz) with ⟨a, b, ha, hb, rfl⟩
    apply (FILTER_1.th31 ha hb).mpr
    unfold LATTICES.le
    rw [hJ a b ha hb]
    exact posetJoin_unique hP.2.2 hS ha hb hb hz (hP.1 b hb) (fun _ _ _ h => h)
  · intro hz
    rcases FILTER_1.LattRel_isRelation (latt hS hI) z hz with ⟨a, b, rfl⟩
    have hp := ZFMISC_1.th87.mp (LattRel_isRelOf (latt hS hI) _ hz)
    have hle := (FILTER_1.th31 hp.1 hp.2).mp hz
    unfold LATTICES.le at hle
    rw [hJ a b hp.1 hp.2] at hle
    have sj := posetJoin_spec hS hp.1 hp.2
    rw [hle] at sj
    exact sj.2.1

/-- Mizar `LATTICE3:20`: `(LattRel L)~ = LattRel (L.:)` and `(LattPOSet L)~ = LattPOSet (L.:)`. -/
theorem th20 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    RELAT_1.converse (FILTER_1.LattRel L) = FILTER_1.LattRel (LATTICE2.dual L) ∧
    dualRelStr (LattPOSet L) = LattPOSet (LATTICE2.dual L) := by
  have hrel : RELAT_1.converse (FILTER_1.LattRel L) = FILTER_1.LattRel (LATTICE2.dual L) := by
    apply TARSKI.extensionality; intro z
    constructor
    · intro hz
      rcases (RELAT_1.converse_isRelation _) z hz with ⟨a, b, rfl⟩
      have hba := (RELAT_1.def7 (FILTER_1.LattRel L) a b).mp hz
      have hp := ZFMISC_1.th87.mp (LattRel_isRelOf L _ hba)
      apply (@FILTER_1.th31 (LATTICE2.dual L) _ _ hp.2 hp.1).mpr
      have hm := (lat_le_iff_meet hL hp.1 hp.2).mp ((FILTER_1.th31 hp.1 hp.2).mp hba)
      unfold LATTICES.le LATTICES.join LATTICE2.dual
      dsimp only
      change LATTICES.meet L.toMeetSemiLattStr a b = b
      rw [hL.2.2.2.2.1 a b hp.2 hp.1]
      exact hm
    · intro hz
      rcases FILTER_1.LattRel_isRelation (LATTICE2.dual L) z hz with ⟨a, b, rfl⟩
      have hp := ZFMISC_1.th87.mp (LattRel_isRelOf (LATTICE2.dual L) _ hz)
      apply (RELAT_1.def7 (FILTER_1.LattRel L) a b).mpr
      apply (@FILTER_1.th31 L _ _ hp.2 hp.1).mpr
      have hle := (@FILTER_1.th31 (LATTICE2.dual L) _ _ hp.1 hp.2).mp hz
      apply (lat_le_iff_meet hL hp.2 hp.1).mpr
      rw [hL.2.2.2.2.1 b a hp.2 hp.1]
      exact hle
  refine ⟨hrel, ?_⟩
  unfold dualRelStr LattPOSet
  dsimp only
  congr 1


-- ============================================================================
-- 3. Complete Lattices (Def16–Def22, Th21–Th55, Schemes)
-- ============================================================================

/-- Mizar `LATTICE3:def 16`: `p is_less_than X`. -/
def isLessThan (L : LATTICES.LattStr.{u}) (p X : TarskiSet.{u}) : Prop :=
  ∀ q, q ∈ L.carrier → q ∈ X → LATTICES.le L.toJoinSemiLattStr p q

/-- Mizar `LATTICE3:def 17`: `X is_less_than p` (synonym: `p is_greater_than X`). -/
def isSetLessThan (L : LATTICES.LattStr.{u}) (X p : TarskiSet.{u}) : Prop :=
  ∀ q, q ∈ L.carrier → q ∈ X → LATTICES.le L.toJoinSemiLattStr q p

/-- Mizar `LATTICE3:21`: `p is_less_than {q, r} ↔ p [= q "/" r`. -/
theorem th21 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p q r : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier) :
    isLessThan L p (TARSKI.upair q r) ↔
      LATTICES.le L.toJoinSemiLattStr p (LATTICES.meet L.toMeetSemiLattStr q r) := by
  constructor
  · intro h
    exact lat_le_meet hL hq hr hp
      (h q hq ((TARSKI.def2 q r q).mpr (Or.inl rfl)))
      (h r hr ((TARSKI.def2 q r r).mpr (Or.inr rfl)))
  · intro h s _ hs
    rcases (TARSKI.def2 q r s).mp hs with rfl | rfl
    · exact lat_le_trans hL hp (lat_meet_mem hL hq hr) hq h (lat_meet_le_left hL hq hr)
    · exact lat_le_trans hL hp (lat_meet_mem hL hq hr) hr h (lat_meet_le_right hL hq hr)

/-- Mizar `LATTICE3:22`: `{q, r} is_less_than p ↔ q "/" r [= p`. -/
theorem th22 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p q r : TarskiSet.{u}} (hp : p ∈ L.carrier) (hq : q ∈ L.carrier) (hr : r ∈ L.carrier) :
    isSetLessThan L (TARSKI.upair q r) p ↔
      LATTICES.le L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr q r) p := by
  constructor
  · intro h
    exact lat_join_le hL hq hr hp
      (h q hq ((TARSKI.def2 q r q).mpr (Or.inl rfl)))
      (h r hr ((TARSKI.def2 q r r).mpr (Or.inr rfl)))
  · intro h s _ hs
    rcases (TARSKI.def2 q r s).mp hs with rfl | rfl
    · exact lat_le_trans hL hq (lat_join_mem hL hq hr) hp (lat_le_join_left hL hq hr) h
    · exact lat_le_trans hL hr (lat_join_mem hL hq hr) hp (lat_le_join_right hL hq hr) h

/-- Mizar `LATTICE3:def 18`: `IT is complete` Lattice. -/
def isCompleteLattice (L : LATTICES.LattStr.{u}) : Prop :=
  ∀ X, ∃ p, p ∈ L.carrier ∧ isSetLessThan L X p ∧
    ∀ r, r ∈ L.carrier → isSetLessThan L X r → LATTICES.le L.toJoinSemiLattStr p r

/-- Helper: `{ b "/" a' | a' ∈ L ∧ a' ∈ X }`. -/
noncomputable def meetImage (L : LATTICES.LattStr.{u}) (b X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z => ∃ a', a' ∈ L.carrier ∧ a' ∈ X ∧ z = LATTICES.meet L.toMeetSemiLattStr b a')

/-- Helper: `{ b "/" a' | a' ∈ L ∧ a' ∈ X }`. -/
noncomputable def joinImage (L : LATTICES.LattStr.{u}) (b X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep L.carrier (fun z => ∃ a', a' ∈ L.carrier ∧ a' ∈ X ∧ z = LATTICES.join L.toJoinSemiLattStr b a')

/-- Mizar `LATTICE3:def 19`: `IT is join-distributive`. -/
def isJoinDistributive (L : LATTICES.LattStr.{u}) : Prop :=
  ∀ X a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
    isSetLessThan L X a →
    (∀ d, d ∈ L.carrier → isSetLessThan L X d → LATTICES.le L.toJoinSemiLattStr a d) →
    isSetLessThan L (meetImage L b X) c →
    (∀ d, d ∈ L.carrier → isSetLessThan L (meetImage L b X) d → LATTICES.le L.toJoinSemiLattStr c d) →
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr b a) c

/-- Mizar `LATTICE3:def 20`: `IT is meet-distributive`. -/
def isMeetDistributive (L : LATTICES.LattStr.{u}) : Prop :=
  ∀ X a b c, a ∈ L.carrier → b ∈ L.carrier → c ∈ L.carrier →
    isLessThan L a X →
    (∀ d, d ∈ L.carrier → isLessThan L d X → LATTICES.le L.toJoinSemiLattStr d a) →
    isLessThan L c (joinImage L b X) →
    (∀ d, d ∈ L.carrier → isLessThan L d (joinImage L b X) → LATTICES.le L.toJoinSemiLattStr d c) →
    LATTICES.le L.toJoinSemiLattStr c (LATTICES.join L.toJoinSemiLattStr b a)

/-- Helper: `{ b` | b ∈ B ∧ b ∈ X }`. -/
noncomputable def complImage (B : LATTICES.LattStr.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep B.carrier (fun z => ∃ b, b ∈ B.carrier ∧ b ∈ X ∧ z = LATTICES.compl B b)

/-- Mizar `LATTICE3:23`: in a Boolean lattice, `X is_less_than a ↔ {b` : b ∈ X} is_greater_than a``. -/
theorem th23 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {X a : TarskiSet.{u}} (ha : a ∈ B.carrier) :
    isSetLessThan B X a ↔ isLessThan B (LATTICES.compl B a) (complImage B X) := by
  have hca : LATTICES.compl B a ∈ B.carrier := (LATTICES.compl_spec hB.2.1 ha).1
  constructor
  · intro h q _ hq
    rcases ((AXIOMS.sep_iff _ _ q).mp hq).2 with ⟨b, hb, hbX, rfl⟩
    exact LATTICES.th26 hL hB hb ha (h b hb hbX)
  · intro h b hb hbX
    have hcb : LATTICES.compl B b ∈ B.carrier := (LATTICES.compl_spec hB.2.1 hb).1
    have hmem : LATTICES.compl B b ∈ complImage B X :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hcb, b, hb, hbX, rfl⟩
    have hle := LATTICES.th26 hL hB hca hcb (h _ hcb hmem)
    rw [LATTICES.th22 hL hB hb, LATTICES.th22 hL hB ha] at hle
    exact hle

/-- Mizar `LATTICE3:24`: in a Boolean lattice, `a is_less_than X ↔ {b` : b ∈ X} is_less_than a``. -/
theorem th24 {B : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice B) (hB : LATTICES.isBoolean B)
    {X a : TarskiSet.{u}} (ha : a ∈ B.carrier) :
    isLessThan B a X ↔ isSetLessThan B (complImage B X) (LATTICES.compl B a) := by
  have hca : LATTICES.compl B a ∈ B.carrier := (LATTICES.compl_spec hB.2.1 ha).1
  constructor
  · intro h q _ hq
    rcases ((AXIOMS.sep_iff _ _ q).mp hq).2 with ⟨b, hb, hbX, rfl⟩
    exact LATTICES.th26 hL hB ha hb (h b hb hbX)
  · intro h b hb hbX
    have hcb : LATTICES.compl B b ∈ B.carrier := (LATTICES.compl_spec hB.2.1 hb).1
    have hmem : LATTICES.compl B b ∈ complImage B X :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hcb, b, hb, hbX, rfl⟩
    have hle := LATTICES.th26 hL hB hcb hca (h _ hcb hmem)
    rw [LATTICES.th22 hL hB ha, LATTICES.th22 hL hB hb] at hle
    exact hle

/-- Mizar `LATTICE3:25`: `BooleLatt X` is a complete lattice. -/
theorem th25 (X : TarskiSet.{u}) : isCompleteLattice (BooleLatt X) := by
  intro Y
  let S := TARSKI.union (Y ∩ ZFMISC_1.bool X)
  have hS : S ∈ (BooleLatt X).carrier := (ZFMISC_1.def1 X S).mpr fun z hz => by
    rcases (TARSKI.def4 _ z).mp hz with ⟨A, hzA, hA⟩
    exact (ZFMISC_1.def1 X A).mp ((XBOOLE_0.def4 Y _ A).mp hA).2 z hzA
  refine ⟨S, hS, ?_, ?_⟩
  · intro q hq hqY
    apply (th2 hq hS).mpr
    intro z hzq
    exact (TARSKI.def4 _ z).mpr ⟨q, hzq, (XBOOLE_0.def4 Y _ q).mpr ⟨hqY, hq⟩⟩
  · intro r hr hYr
    apply (th2 hS hr).mpr
    intro z hzS
    rcases (TARSKI.def4 _ z).mp hzS with ⟨A, hzA, hA⟩
    rcases (XBOOLE_0.def4 Y _ A).mp hA with ⟨hAY, hAB⟩
    exact ((th2 hAB hr).mp (hYr A hAB hAY)) z hzA

/-- Mizar `LATTICE3:26`: `BooleLatt X` is `\/`-distributive. -/
theorem th26 (X : TarskiSet.{u}) : isJoinDistributive (BooleLatt X) := by
  intro Y a b c ha hb hc hYa hleast hMc _
  have hba : LATTICES.meet (BooleLatt X).toMeetSemiLattStr b a ∈ (BooleLatt X).carrier :=
    lat_meet_mem (BooleLatt_isLattice X) hb ha
  apply (th2 hba hc).mpr
  rw [(th1 hb ha).2]
  have hU : TARSKI.union (Y ∩ ZFMISC_1.bool X) ∈ (BooleLatt X).carrier :=
    (ZFMISC_1.def1 X _).mpr fun z hz => by
      rcases (TARSKI.def4 _ z).mp hz with ⟨A, hzA, hA⟩
      exact (ZFMISC_1.def1 X A).mp ((XBOOLE_0.def4 Y _ A).mp hA).2 z hzA
  have haU : a ⊆ TARSKI.union (Y ∩ ZFMISC_1.bool X) :=
    (th2 ha hU).mp (hleast _ hU fun q hq hqY => (th2 hq hU).mpr fun z hzq =>
      (TARSKI.def4 _ z).mpr ⟨q, hzq, (XBOOLE_0.def4 Y _ q).mpr ⟨hqY, hq⟩⟩)
  intro z hz
  rcases (XBOOLE_0.def4 b a z).mp hz with ⟨hzb, hza⟩
  rcases (TARSKI.def4 _ z).mp (haU z hza) with ⟨A, hzA, hA⟩
  rcases (XBOOLE_0.def4 Y _ A).mp hA with ⟨hAY, hAB⟩
  have hbA : LATTICES.meet (BooleLatt X).toMeetSemiLattStr b A ∈ (BooleLatt X).carrier :=
    lat_meet_mem (BooleLatt_isLattice X) hb hAB
  have hmem : LATTICES.meet (BooleLatt X).toMeetSemiLattStr b A ∈ meetImage (BooleLatt X) b Y :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨hbA, A, hAB, hAY, rfl⟩
  have hsub := (th2 hbA hc).mp (hMc _ hbA hmem)
  rw [(th1 hb hAB).2] at hsub
  exact hsub z ((XBOOLE_0.def4 b A z).mpr ⟨hzb, hzA⟩)

/-- Mizar `LATTICE3:27`: `BooleLatt X` is `/\`-distributive. -/
theorem th27 (X : TarskiSet.{u}) : isMeetDistributive (BooleLatt X) := by
  intro Y a b c ha hb hc haY hgreat hcJ _
  have hba : LATTICES.join (BooleLatt X).toJoinSemiLattStr b a ∈ (BooleLatt X).carrier :=
    lat_join_mem (BooleLatt_isLattice X) hb ha
  apply (th2 hc hba).mpr
  rw [(th1 hb ha).1]
  let I := AXIOMS.sep X (fun z => ∀ A, A ∈ (BooleLatt X).carrier → A ∈ Y → z ∈ A)
  have hI : I ∈ (BooleLatt X).carrier := (ZFMISC_1.def1 X I).mpr fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hIa : I ⊆ a := (th2 hI ha).mp (hgreat I hI fun q hq hqY => (th2 hI hq).mpr fun z hz =>
    ((AXIOMS.sep_iff _ _ z).mp hz).2 q hq hqY)
  intro z hzc
  by_cases hzb : z ∈ b
  · exact (XBOOLE_0.def3 b a z).mpr (Or.inl hzb)
  · apply (XBOOLE_0.def3 b a z).mpr; right
    apply hIa z
    refine (AXIOMS.sep_iff _ _ z).mpr ⟨(ZFMISC_1.def1 X c).mp hc z hzc, fun A hA hAY => ?_⟩
    have hbA : LATTICES.join (BooleLatt X).toJoinSemiLattStr b A ∈ (BooleLatt X).carrier :=
      lat_join_mem (BooleLatt_isLattice X) hb hA
    have hmem : LATTICES.join (BooleLatt X).toJoinSemiLattStr b A ∈ joinImage (BooleLatt X) b Y :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hbA, A, hA, hAY, rfl⟩
    have hsub := (th2 hc hbA).mp (hcJ _ hbA hmem)
    rw [(th1 hb hA).1] at hsub
    rcases (XBOOLE_0.def3 b A z).mp (hsub z hzc) with h | h
    · exact False.elim (hzb h)
    · exact h

/-- Mizar `LATTICE3:28` / `29`: `p is_less_than X ↔ p% is_<=_than X`. -/
theorem th28 {L : LATTICES.LattStr.{u}} {p X : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    isLessThan L p X ↔ isLEThan (LattPOSet L) (toPosetElem p) X :=
  ⟨fun h q hq hqX => (th7 hp hq).mp (h q hq hqX),
   fun h q hq hqX => (th7 hp hq).mpr (h q hq hqX)⟩

theorem th29 {L : LATTICES.LattStr.{u}} {p X : TarskiSet.{u}} (hp : p ∈ (LattPOSet L).carrier) :
    isLEThan (LattPOSet L) p X ↔ isLessThan L (toLattElem p) X :=
  (th28 hp).symm

/-- Mizar `LATTICE3:30` / `31`: `X is_less_than p ↔ X is_<=_than p%`. -/
theorem th30 {L : LATTICES.LattStr.{u}} {p X : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    isSetLessThan L X p ↔ isSetLEThan (LattPOSet L) X (toPosetElem p) :=
  ⟨fun h q hq hqX => (th7 hq hp).mp (h q hq hqX),
   fun h q hq hqX => (th7 hq hp).mpr (h q hq hqX)⟩

theorem th31 {L : LATTICES.LattStr.{u}} {p X : TarskiSet.{u}} (hp : p ∈ (LattPOSet L).carrier) :
    isSetLEThan (LattPOSet L) X p ↔ isSetLessThan L X (toLattElem p) :=
  (th30 hp).symm

/-- Registration: `latt A` is complete for a complete poset `A`. -/
theorem latt_isComplete {A : ORDERS_2.RelStr.{u}} (hP : ORDERS_2.isPoset A)
    (hcomp : isCompletePoset A) :
    isCompleteLattice (latt (th12 hcomp).1 (th12 hcomp).2) := by
  have h19 := th19 hP (th12 hcomp).1 (th12 hcomp).2
  intro X
  rcases hcomp X with ⟨a, ha, hub, hleast⟩
  refine ⟨a, ha, ?_, ?_⟩
  · apply (th30 ha).mpr; rw [← h19.2]; exact hub
  · intro r hr hXr
    have hr' : isSetLEThan A X r := by rw [h19.2]; exact (th30 hr).mp hXr
    have hle : ORDERS_2.le A a r := hleast r hr hr'
    rw [h19.2] at hle
    exact (th7 ha hr).mpr hle

/-- Mizar `LATTICE3:def 21`: supremum `"\/"(X, L)` in a complete lattice. -/
noncomputable def Sup (X : TarskiSet.{u}) (L : LATTICES.LattStr.{u}) : TarskiSet.{u} := by
  classical
  exact if h : ∃ p, p ∈ L.carrier ∧ isSetLessThan L X p ∧
      ∀ r, r ∈ L.carrier → isSetLessThan L X r → LATTICES.le L.toJoinSemiLattStr p r
    then Classical.choose h else (∅ : TarskiSet.{u})

theorem Sup_spec {L : LATTICES.LattStr.{u}} (hC : isCompleteLattice L) (X : TarskiSet.{u}) :
    Sup X L ∈ L.carrier ∧ isSetLessThan L X (Sup X L) ∧
    ∀ r, r ∈ L.carrier → isSetLessThan L X r → LATTICES.le L.toJoinSemiLattStr (Sup X L) r := by
  classical
  have hex := hC X
  unfold Sup; rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem Sup_unique {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) (hC : isCompleteLattice L)
    {X p : TarskiSet.{u}} (hp : p ∈ L.carrier) (hub : isSetLessThan L X p)
    (hl : ∀ r, r ∈ L.carrier → isSetLessThan L X r → LATTICES.le L.toJoinSemiLattStr p r) :
    Sup X L = p := by
  have hs := Sup_spec hC X
  exact lat_le_antisymm hL hs.1 hp (hs.2.2 p hp hub) (hl _ hs.1 hs.2.1)

/-- Mizar `LATTICE3:def 22`: infimum `"/\"(X, L) = "\/"({p : p is_less_than X}, L)`. -/
noncomputable def Inf (X : TarskiSet.{u}) (L : LATTICES.LattStr.{u}) : TarskiSet.{u} :=
  Sup (AXIOMS.sep L.carrier (fun p => isLessThan L p X)) L

/-- Mizar `LATTICE3:32`: `"\/"({a "/\" b : b ∈ X}, C) [= a "/\" "\/"(X, C)`. -/
theorem th32 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    (X : TarskiSet.{u}) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    LATTICES.le C.toJoinSemiLattStr (Sup (meetImage C a X) C)
      (LATTICES.meet C.toMeetSemiLattStr a (Sup X C)) := by
  have hsX := Sup_spec hC X
  have hsM := Sup_spec hC (meetImage C a X)
  apply hsM.2.2 _ (lat_meet_mem hL ha hsX.1)
  intro q _ hq
  rcases ((AXIOMS.sep_iff _ _ q).mp hq).2 with ⟨b, hb, hbX, rfl⟩
  exact lat_le_meet hL ha hsX.1 (lat_meet_mem hL ha hb)
    (lat_meet_le_left hL ha hb)
    (lat_le_trans hL (lat_meet_mem hL ha hb) hb hsX.1 (lat_meet_le_right hL ha hb) (hsX.2.1 b hb hbX))

/-- Mizar `LATTICE3:33`: `C is join-distributive ↔ ∀ X a, a "/\" "\/"(X, C) [= "\/"({a "/\" b : b ∈ X}, C)`. -/
theorem th33 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C) :
    isJoinDistributive C ↔
      ∀ X a, a ∈ C.carrier →
        LATTICES.le C.toJoinSemiLattStr (LATTICES.meet C.toMeetSemiLattStr a (Sup X C))
          (Sup (meetImage C a X) C) := by
  constructor
  · intro hjd X a ha
    have hsX := Sup_spec hC X
    have hsM := Sup_spec hC (meetImage C a X)
    exact hjd X (Sup X C) a (Sup (meetImage C a X) C) hsX.1 ha hsM.1 hsX.2.1 hsX.2.2 hsM.2.1 hsM.2.2
  · intro hall X a b c ha hb hc hXa hleast hMc hleastM
    have heqA : Sup X C = a := Sup_unique hL hC ha hXa hleast
    have heqC : Sup (meetImage C b X) C = c := Sup_unique hL hC hc hMc hleastM
    rw [← heqA, ← heqC]
    exact hall X b hb

/-- Mizar `LATTICE3:34`: characterization of `"/\"(X, C)`. -/
theorem th34 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    a = Inf X C ↔ isLessThan C a X ∧ ∀ b, b ∈ C.carrier → isLessThan C b X → LATTICES.le C.toJoinSemiLattStr b a := by
  have hs := Sup_spec hC (AXIOMS.sep C.carrier (fun p => isLessThan C p X))
  have hInf_lb : isLessThan C (Inf X C) X := fun q hq hqX =>
    hs.2.2 q hq fun p hp hpS => ((AXIOMS.sep_iff _ _ p).mp hpS).2 q hq hqX
  have hInf_gt : ∀ b, b ∈ C.carrier → isLessThan C b X → LATTICES.le C.toJoinSemiLattStr b (Inf X C) :=
    fun b hb hbX => hs.2.1 b hb ((AXIOMS.sep_iff _ _ b).mpr ⟨hb, hbX⟩)
  constructor
  · rintro rfl; exact ⟨hInf_lb, hInf_gt⟩
  · rintro ⟨hlb, hgt⟩
    exact lat_le_antisymm hL ha hs.1 (hInf_gt a ha hlb) (hgt _ hs.1 hInf_lb)

theorem Inf_spec {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    (X : TarskiSet.{u}) :
    Inf X C ∈ C.carrier ∧ isLessThan C (Inf X C) X ∧
    ∀ b, b ∈ C.carrier → isLessThan C b X → LATTICES.le C.toJoinSemiLattStr b (Inf X C) := by
  have hmem : Inf X C ∈ C.carrier := (Sup_spec hC _).1
  exact ⟨hmem, ((th34 hL hC hmem).mp rfl)⟩

/-- Mizar `LATTICE3:35`: `a "/" "/\"(X, C) [= "/\"({a "/" b : b ∈ X}, C)`. -/
theorem th35 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    (X : TarskiSet.{u}) {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    LATTICES.le C.toJoinSemiLattStr (LATTICES.join C.toJoinSemiLattStr a (Inf X C))
      (Inf (joinImage C a X) C) := by
  have hiX := Inf_spec hL hC X
  have hiJ := Inf_spec hL hC (joinImage C a X)
  apply hiJ.2.2 _ (lat_join_mem hL ha hiX.1)
  intro q _ hq
  rcases ((AXIOMS.sep_iff _ _ q).mp hq).2 with ⟨b, hb, hbX, rfl⟩
  exact lat_join_le hL ha hiX.1 (lat_join_mem hL ha hb)
    (lat_le_join_left hL ha hb)
    (lat_le_trans hL hiX.1 hb (lat_join_mem hL ha hb) (hiX.2.1 b hb hbX) (lat_le_join_right hL ha hb))

/-- Mizar `LATTICE3:36`: `C is meet-distributive ↔ ∀ X a, "/\"({a "/" b : b ∈ X}, C) [= a "/" "/\"(X, C)`. -/
theorem th36 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C) :
    isMeetDistributive C ↔
      ∀ X a, a ∈ C.carrier →
        LATTICES.le C.toJoinSemiLattStr (Inf (joinImage C a X) C)
          (LATTICES.join C.toJoinSemiLattStr a (Inf X C)) := by
  constructor
  · intro hmd X a ha
    have hiX := Inf_spec hL hC X
    have hiJ := Inf_spec hL hC (joinImage C a X)
    exact hmd X (Inf X C) a (Inf (joinImage C a X) C) hiX.1 ha hiJ.1 hiX.2.1 hiX.2.2 hiJ.2.1 hiJ.2.2
  · intro hall X a b c ha hb hc haX hgreat hcJ hgreatJ
    have heqA : a = Inf X C := (th34 hL hC ha).mpr ⟨haX, hgreat⟩
    have heqC : c = Inf (joinImage C b X) C := (th34 hL hC hc).mpr ⟨hcJ, hgreatJ⟩
    rw [heqA, heqC]
    exact hall X b hb

/-- Mizar `LATTICE3:37`: `"\/"(X, C) = "/\"({a : X is_less_than a}, C)`. -/
theorem th37 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    (X : TarskiSet.{u}) :
    Sup X C = Inf (AXIOMS.sep C.carrier (fun a => isSetLessThan C X a)) C := by
  have hs := Sup_spec hC X
  apply (th34 hL hC hs.1).mpr
  exact ⟨fun q hq hqS => hs.2.2 q hq ((AXIOMS.sep_iff _ _ q).mp hqS).2,
    fun b hb hbS => hbS (Sup X C) hs.1 ((AXIOMS.sep_iff _ _ _).mpr ⟨hs.1, hs.2.1⟩)⟩

/-- Mizar `LATTICE3:38`: `a ∈ X → a [= "\/"(X, C) ∧ "/\"(X, C) [= a`. -/
theorem th38 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X a : TarskiSet.{u}} (ha : a ∈ C.carrier) (haX : a ∈ X) :
    LATTICES.le C.toJoinSemiLattStr a (Sup X C) ∧ LATTICES.le C.toJoinSemiLattStr (Inf X C) a :=
  ⟨(Sup_spec hC X).2.1 a ha haX, (Inf_spec hL hC X).2.1 a ha haX⟩

/-- Mizar `LATTICE3:39`: `a is_less_than X → a [= "/\"(X, C)`. -/
theorem th39 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X a : TarskiSet.{u}} (ha : a ∈ C.carrier) (h : isLessThan C a X) :
    LATTICES.le C.toJoinSemiLattStr a (Inf X C) :=
  (Inf_spec hL hC X).2.2 a ha h

/-- Mizar `LATTICE3:40`: `a ∈ X ∧ X is_less_than a → "\/"(X, C) = a`. -/
theorem th40 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X a : TarskiSet.{u}} (ha : a ∈ C.carrier) (haX : a ∈ X) (hub : isSetLessThan C X a) :
    Sup X C = a :=
  Sup_unique hL hC ha hub fun _ _ hXr => hXr a ha haX

/-- Mizar `LATTICE3:41`: `a ∈ X ∧ a is_less_than X → "/\"(X, C) = a`. -/
theorem th41 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X a : TarskiSet.{u}} (ha : a ∈ C.carrier) (haX : a ∈ X) (hlb : isLessThan C a X) :
    Inf X C = a :=
  ((th34 hL hC ha).mpr ⟨hlb, fun _ _ hbX => hbX a ha haX⟩).symm

/-- Mizar `LATTICE3:42`: `"\/"({a}, C) = a ∧ "/\"({a}, C) = a`. -/
theorem th42 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    Sup (TARSKI.singleton a) C = a ∧ Inf (TARSKI.singleton a) C = a :=
  ⟨th40 hL hC ha ((TARSKI.def1 a a).mpr rfl) fun q hq hqs =>
      ((TARSKI.def1 a q).mp hqs) ▸ lat_le_refl hL hq,
   th41 hL hC ha ((TARSKI.def1 a a).mpr rfl) fun q hq hqs =>
      ((TARSKI.def1 a q).mp hqs) ▸ lat_le_refl hL hq⟩

/-- Mizar `LATTICE3:43`: `a "/" b = "\/"({a, b}, C) ∧ a "/\" b = "/\"({a, b}, C)`. -/
theorem th43 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    LATTICES.join C.toJoinSemiLattStr a b = Sup (TARSKI.upair a b) C ∧
    LATTICES.meet C.toMeetSemiLattStr a b = Inf (TARSKI.upair a b) C := by
  constructor
  · exact (Sup_unique hL hC (lat_join_mem hL ha hb)
      ((th22 hL (lat_join_mem hL ha hb) ha hb).mpr (lat_le_refl hL (lat_join_mem hL ha hb)))
      fun r hr h => (th22 hL hr ha hb).mp h).symm
  · exact (th34 hL hC (lat_meet_mem hL ha hb)).mpr
      ⟨(th21 hL (lat_meet_mem hL ha hb) ha hb).mpr (lat_le_refl hL (lat_meet_mem hL ha hb)),
       fun r hr h => (th21 hL hr ha hb).mp h⟩

/-- Mizar `LATTICE3:44`: `a = "\/"({b : b [= a}, C) ∧ a = "/\"({c : a [= c}, C)`. -/
theorem th44 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {a : TarskiSet.{u}} (ha : a ∈ C.carrier) :
    a = Sup (AXIOMS.sep C.carrier (fun b => LATTICES.le C.toJoinSemiLattStr b a)) C ∧
    a = Inf (AXIOMS.sep C.carrier (fun c => LATTICES.le C.toJoinSemiLattStr a c)) C :=
  ⟨(th40 hL hC ha ((AXIOMS.sep_iff C.carrier (fun b => LATTICES.le C.toJoinSemiLattStr b a) a).mpr ⟨ha, lat_le_refl hL ha⟩)
      fun q _ hq => ((AXIOMS.sep_iff C.carrier (fun b => LATTICES.le C.toJoinSemiLattStr b a) q).mp hq).2).symm,
   (th41 hL hC ha ((AXIOMS.sep_iff C.carrier (fun c => LATTICES.le C.toJoinSemiLattStr a c) a).mpr ⟨ha, lat_le_refl hL ha⟩)
      fun q _ hq => ((AXIOMS.sep_iff C.carrier (fun c => LATTICES.le C.toJoinSemiLattStr a c) q).mp hq).2).symm⟩

/-- Mizar `LATTICE3:45`: monotonicity of `Sup` and antitonicity of `Inf`. -/
theorem th45 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X Y : TarskiSet.{u}} (hXY : X ⊆ Y) :
    LATTICES.le C.toJoinSemiLattStr (Sup X C) (Sup Y C) ∧
    LATTICES.le C.toJoinSemiLattStr (Inf Y C) (Inf X C) :=
  ⟨(Sup_spec hC X).2.2 _ (Sup_spec hC Y).1 fun q hq hqX => (Sup_spec hC Y).2.1 q hq (hXY q hqX),
   (Inf_spec hL hC X).2.2 _ (Inf_spec hL hC Y).1 fun q hq hqX => (Inf_spec hL hC Y).2.1 q hq (hXY q hqX)⟩

/-- Mizar `LATTICE3:46`: downward/upward closure invariance of `Sup`/`Inf`. -/
theorem th46 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    (X : TarskiSet.{u}) :
    Sup X C = Sup (AXIOMS.sep C.carrier (fun a => ∃ b, b ∈ C.carrier ∧ LATTICES.le C.toJoinSemiLattStr a b ∧ b ∈ X)) C ∧
    Inf X C = Inf (AXIOMS.sep C.carrier (fun b => ∃ a, a ∈ C.carrier ∧ LATTICES.le C.toJoinSemiLattStr a b ∧ a ∈ X)) C := by
  constructor
  · have hs := Sup_spec hC X
    exact (Sup_unique hL hC hs.1
      (fun a ha haS => by
        rcases ((AXIOMS.sep_iff _ _ a).mp haS).2 with ⟨b, hb, hab, hbX⟩
        exact lat_le_trans hL ha hb hs.1 hab (hs.2.1 b hb hbX))
      (fun r hr hrS => hs.2.2 r hr fun b hb hbX =>
        hrS b hb ((AXIOMS.sep_iff _ _ b).mpr ⟨hb, b, hb, lat_le_refl hL hb, hbX⟩))).symm
  · have hi := Inf_spec hL hC X
    exact (th34 hL hC hi.1).mpr
      ⟨fun b hb hbS => by
        rcases ((AXIOMS.sep_iff _ _ b).mp hbS).2 with ⟨a, ha, hab, haX⟩
        exact lat_le_trans hL hi.1 ha hb (hi.2.1 a ha haX) hab,
       fun r hr hrS => hi.2.2 r hr fun a ha haX =>
        hrS a ha ((AXIOMS.sep_iff _ _ a).mpr ⟨ha, a, ha, lat_le_refl hL ha, haX⟩)⟩

/-- Mizar `LATTICE3:47`: cofinal domination implies `Sup X C [= Sup Y C`. -/
theorem th47 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X Y : TarskiSet.{u}}
    (hdom : ∀ a, a ∈ C.carrier → a ∈ X → ∃ b, b ∈ C.carrier ∧ LATTICES.le C.toJoinSemiLattStr a b ∧ b ∈ Y) :
    LATTICES.le C.toJoinSemiLattStr (Sup X C) (Sup Y C) := by
  have hsY := Sup_spec hC Y
  exact (Sup_spec hC X).2.2 _ hsY.1 fun a ha haX => by
    rcases hdom a ha haX with ⟨b, hb, hab, hbY⟩
    exact lat_le_trans hL ha hb hsY.1 hab (hsY.2.1 b hb hbY)

/-- Mizar `LATTICE3:48`: associativity of arbitrary suprema `"\/"(union X, C) = "\/"({"\/"(Y, C) : Y ∈ X}, C)`. -/
theorem th48 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C)
    {X : TarskiSet.{u}} (hX : X ⊆ ZFMISC_1.bool C.carrier) :
    Sup (TARSKI.union X) C =
      Sup (AXIOMS.sep C.carrier (fun z => ∃ Y, Y ⊆ C.carrier ∧ Y ∈ X ∧ z = Sup Y C)) C := by
  have hsU := Sup_spec hC (TARSKI.union X)
  have hsS := Sup_spec hC (AXIOMS.sep C.carrier (fun z => ∃ Y, Y ⊆ C.carrier ∧ Y ∈ X ∧ z = Sup Y C))
  apply lat_le_antisymm hL hsU.1 hsS.1
  · apply hsU.2.2 _ hsS.1
    intro a ha haU
    rcases (TARSKI.def4 X a).mp haU with ⟨Y, haY, hYX⟩
    have hYC := (ZFMISC_1.def1 C.carrier Y).mp (hX Y hYX)
    have hsY := Sup_spec hC Y
    exact lat_le_trans hL ha hsY.1 hsS.1 (hsY.2.1 a ha haY)
      (hsS.2.1 _ hsY.1 ((AXIOMS.sep_iff _ _ _).mpr ⟨hsY.1, Y, hYC, hYX, rfl⟩))
  · apply hsS.2.2 _ hsU.1
    intro z _ hz
    rcases ((AXIOMS.sep_iff _ _ z).mp hz).2 with ⟨Y, _, hYX, rfl⟩
    exact (th45 hL hC fun a haY => (TARSKI.def4 X a).mpr ⟨Y, haY, hYX⟩).1

/-- Mizar `LATTICE3:49`: every complete lattice is lower-bounded with `Bottom C = "\/"(∅, C)`. -/
theorem th49 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C) :
    LATTICES.isLowerBounded C.toMeetSemiLattStr ∧
    LATTICES.Bottom C.toMeetSemiLattStr = Sup (∅ : TarskiSet.{u}) C := by
  have hs := Sup_spec hC (∅ : TarskiSet.{u})
  have hspec : ∀ a, a ∈ C.carrier →
      LATTICES.meet C.toMeetSemiLattStr (Sup ∅ C) a = Sup ∅ C ∧
      LATTICES.meet C.toMeetSemiLattStr a (Sup ∅ C) = Sup ∅ C := fun a ha => by
    have hle : LATTICES.le C.toJoinSemiLattStr (Sup ∅ C) a :=
      hs.2.2 a ha fun _ _ h => False.elim (not_mem_empty _ h)
    have h1 := (lat_le_iff_meet hL hs.1 ha).mp hle
    exact ⟨h1, (hL.2.2.2.2.1 a (Sup ∅ C) ha hs.1).trans h1⟩
  have hLB : LATTICES.isLowerBounded C.toMeetSemiLattStr := ⟨Sup ∅ C, hs.1, hspec⟩
  exact ⟨hLB, (LATTICES.Bottom_unique hLB hs.1 hspec).symm⟩

/-- Mizar `LATTICE3:50`: every complete lattice is upper-bounded with `Top C = "\/"([#]C, C)`. -/
theorem th50 {C : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice C) (hC : isCompleteLattice C) :
    LATTICES.isUpperBounded C.toJoinSemiLattStr ∧
    LATTICES.Top C.toJoinSemiLattStr = Sup C.carrier C := by
  have hs := Sup_spec hC C.carrier
  have hspec : ∀ a, a ∈ C.carrier →
      LATTICES.join C.toJoinSemiLattStr (Sup C.carrier C) a = Sup C.carrier C ∧
      LATTICES.join C.toJoinSemiLattStr a (Sup C.carrier C) = Sup C.carrier C := fun a ha => by
    have hle : LATTICES.le C.toJoinSemiLattStr a (Sup C.carrier C) := hs.2.1 a ha ha
    exact ⟨(hL.2.1 (Sup C.carrier C) a hs.1 ha).trans hle, hle⟩
  have hUB : LATTICES.isUpperBounded C.toJoinSemiLattStr := ⟨Sup C.carrier C, hs.1, hspec⟩
  exact ⟨hUB, (LATTICES.Top_unique hUB hs.1 hspec).symm⟩

/-- Mizar `LATTICE3:51`: in a complete implicative lattice, `a => b = "\/"({c : a "/\" c [= b}, C)`. -/
theorem th51 {C : LATTICES.LattStr.{u}} (hI : FILTER_0.isILattice C) (hC : isCompleteLattice C)
    {a b : TarskiSet.{u}} (ha : a ∈ C.carrier) (hb : b ∈ C.carrier) :
    FILTER_0.impl C a b =
      Sup (AXIOMS.sep C.carrier (fun c => LATTICES.le C.toJoinSemiLattStr (LATTICES.meet C.toMeetSemiLattStr a c) b)) C := by
  have hi := FILTER_0.def7 hI ha hb
  exact (th40 hI.1 hC hi.1 ((AXIOMS.sep_iff _ _ _).mpr ⟨hi.1, hi.2.1⟩)
    fun q hq hqS => hi.2.2 q hq ((AXIOMS.sep_iff _ _ q).mp hqS).2).symm

/-- Mizar `LATTICE3:52`: every complete implicative lattice is `\/`-distributive. -/
theorem th52 {C : LATTICES.LattStr.{u}} (hI : FILTER_0.isILattice C) (hC : isCompleteLattice C) :
    isJoinDistributive C := by
  apply (th33 hI.1 hC).mpr
  intro X a ha
  have hsX := Sup_spec hC X
  have hsM := Sup_spec hC (meetImage C a X)
  have hi := FILTER_0.def7 hI ha hsM.1
  have hXle : LATTICES.le C.toJoinSemiLattStr (Sup X C) (FILTER_0.impl C a (Sup (meetImage C a X) C)) :=
    hsX.2.2 _ hi.1 fun b hb hbX =>
      hi.2.2 b hb (hsM.2.1 _ (lat_meet_mem hI.1 ha hb)
        ((AXIOMS.sep_iff _ _ _).mpr ⟨lat_meet_mem hI.1 ha hb, b, hb, hbX, rfl⟩))
  have hmon : LATTICES.le C.toJoinSemiLattStr
      (LATTICES.meet C.toMeetSemiLattStr a (Sup X C))
      (LATTICES.meet C.toMeetSemiLattStr a (FILTER_0.impl C a (Sup (meetImage C a X) C))) :=
    lat_le_meet hI.1 ha hi.1 (lat_meet_mem hI.1 ha hsX.1)
      (lat_meet_le_left hI.1 ha hsX.1)
      (lat_le_trans hI.1 (lat_meet_mem hI.1 ha hsX.1) hsX.1 hi.1 (lat_meet_le_right hI.1 ha hsX.1) hXle)
  exact lat_le_trans hI.1 (lat_meet_mem hI.1 ha hsX.1) (lat_meet_mem hI.1 ha hi.1) hsM.1 hmon hi.2.1

/-- Mizar `LATTICE3:53`: infinite meet-over-join distributivity in complete `\/`-distributive lattices. -/
theorem th53 {D : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice D) (hC : isCompleteLattice D)
    (hjd : isJoinDistributive D) (X : TarskiSet.{u}) {a : TarskiSet.{u}} (ha : a ∈ D.carrier) :
    LATTICES.meet D.toMeetSemiLattStr a (Sup X D) = Sup (meetImage D a X) D ∧
    LATTICES.meet D.toMeetSemiLattStr (Sup X D) a =
      Sup (AXIOMS.sep D.carrier (fun z => ∃ b, b ∈ D.carrier ∧ b ∈ X ∧ z = LATTICES.meet D.toMeetSemiLattStr b a)) D := by
  have hsX := Sup_spec hC X
  have hsM := Sup_spec hC (meetImage D a X)
  have h1 : LATTICES.meet D.toMeetSemiLattStr a (Sup X D) = Sup (meetImage D a X) D :=
    lat_le_antisymm hL (lat_meet_mem hL ha hsX.1) hsM.1
      (((th33 hL hC).mp hjd) X a ha) (th32 hL hC X ha)
  have hset : meetImage D a X =
      AXIOMS.sep D.carrier (fun z => ∃ b, b ∈ D.carrier ∧ b ∈ X ∧ z = LATTICES.meet D.toMeetSemiLattStr b a) := by
    apply TARSKI.extensionality; intro z
    unfold meetImage
    rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hz, b, hb, hbX, rfl⟩
      exact ⟨hz, b, hb, hbX, hL.2.2.2.2.1 a b ha hb⟩
    · rintro ⟨hz, b, hb, hbX, rfl⟩
      exact ⟨hz, b, hb, hbX, hL.2.2.2.2.1 b a hb ha⟩
  exact ⟨h1, (hL.2.2.2.2.1 (Sup X D) a hsX.1 ha).trans (h1.trans (congrArg (fun S => Sup S D) hset))⟩

/-- Mizar `LATTICE3:54`: infinite join-over-meet distributivity in complete `/\`-distributive lattices. -/
theorem th54 {D : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice D) (hC : isCompleteLattice D)
    (hmd : isMeetDistributive D) (X : TarskiSet.{u}) {a : TarskiSet.{u}} (ha : a ∈ D.carrier) :
    LATTICES.join D.toJoinSemiLattStr a (Inf X D) = Inf (joinImage D a X) D ∧
    LATTICES.join D.toJoinSemiLattStr (Inf X D) a =
      Inf (AXIOMS.sep D.carrier (fun z => ∃ b, b ∈ D.carrier ∧ b ∈ X ∧ z = LATTICES.join D.toJoinSemiLattStr b a)) D := by
  have hiX := Inf_spec hL hC X
  have hiJ := Inf_spec hL hC (joinImage D a X)
  have h1 : LATTICES.join D.toJoinSemiLattStr a (Inf X D) = Inf (joinImage D a X) D :=
    lat_le_antisymm hL (lat_join_mem hL ha hiX.1) hiJ.1
      (th35 hL hC X ha) (((th36 hL hC).mp hmd) X a ha)
  have hset : joinImage D a X =
      AXIOMS.sep D.carrier (fun z => ∃ b, b ∈ D.carrier ∧ b ∈ X ∧ z = LATTICES.join D.toJoinSemiLattStr b a) := by
    apply TARSKI.extensionality; intro z
    unfold joinImage
    rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hz, b, hb, hbX, rfl⟩
      exact ⟨hz, b, hb, hbX, hL.2.1 a b ha hb⟩
    · rintro ⟨hz, b, hb, hbX, rfl⟩
      exact ⟨hz, b, hb, hbX, hL.2.1 b a hb ha⟩
  exact ⟨h1, (hL.2.1 (Inf X D) a hiX.1 ha).trans (h1.trans (congrArg (fun S => Inf S D) hset))⟩

/-- Mizar `LATTICE3:sch 1` (`SingleFraenkel`): `{ A | a ∈ B ∧ P a } = { A }` when `∃ a ∈ B, P a`. -/
theorem sch_SingleFraenkel {A B : TarskiSet.{u}} {P : TarskiSet.{u} → Prop}
    (hex : ∃ a, a ∈ B ∧ P a) :
    AXIOMS.sep (TARSKI.singleton A) (fun z => ∃ a, a ∈ B ∧ P a ∧ z = A) = TARSKI.singleton A := by
  apply TARSKI.extensionality; intro z
  rw [AXIOMS.sep_iff, TARSKI.def1]
  constructor
  · exact fun h => h.1
  · rintro rfl
    rcases hex with ⟨a, ha, hPa⟩
    exact ⟨rfl, a, ha, hPa, rfl⟩

/-- Mizar `LATTICE3:sch 2` (`FuncFraenkel`): image of a Fraenkel set under a function `f`. -/
theorem sch_FuncFraenkel {B C f : TarskiSet.{u}} {A : TarskiSet.{u} → TarskiSet.{u}}
    {P : TarskiSet.{u} → Prop}
    (hf : FUNCT_1.isFunction f) (hCdom : C ⊆ RELAT_1.dom f)
    (hAC : ∀ x, x ∈ B → A x ∈ C) :
    RELAT_1.image f (AXIOMS.sep C (fun z => ∃ x, x ∈ B ∧ P x ∧ z = A x)) =
      AXIOMS.sep (RELAT_1.rng f) (fun y => ∃ x, x ∈ B ∧ P x ∧ y = FUNCT_1.apply f (A x)) := by
  apply TARSKI.extensionality; intro y
  rw [AXIOMS.sep_iff, RELAT_1.def13]
  constructor
  · rintro ⟨z, hzy, hz⟩
    rcases (AXIOMS.sep_iff _ _ z).mp hz with ⟨_, x, hxB, hPx, rfl⟩
    have hya : y = FUNCT_1.apply f (A x) := ((FUNCT_1.th1 hf.2).mp hzy).2
    exact ⟨(RELAT_1.rng_iff f y).mpr ⟨A x, hzy⟩, x, hxB, hPx, hya⟩
  · rintro ⟨_, x, hxB, hPx, rfl⟩
    have hAxC := hAC x hxB
    exact ⟨A x, (FUNCT_1.th1 hf.2).mpr ⟨hCdom _ hAxC, rfl⟩,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hAxC, x, hxB, hPx, rfl⟩⟩

/-- Mizar `LATTICE3:55`: monadic sup-map `f : bool D → D` induces a complete lattice on `D`. -/
theorem th55 {D f : TarskiSet.{u}} (hDne : D ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f (ZFMISC_1.bool D) D)
    (hunit : ∀ a, a ∈ D → FUNCT_1.apply f (TARSKI.singleton a) = a)
    (hmult : ∀ X, X ⊆ ZFMISC_1.bool D →
      FUNCT_1.apply f (RELAT_1.image f X) = FUNCT_1.apply f (TARSKI.union X)) :
    ∃ L : LATTICES.LattStr.{u}, LATTICES.isLattice L ∧ isCompleteLattice L ∧
      L.carrier = D ∧ ∀ X, X ⊆ D → Sup X L = FUNCT_1.apply f X := by
  have hdom : RELAT_1.dom f = ZFMISC_1.bool D := hf.2.1 hDne
  have hfmem : ∀ Y, Y ⊆ D → FUNCT_1.apply f Y ∈ D := fun Y hY => by
    have hYb : Y ∈ ZFMISC_1.bool D := (ZFMISC_1.def1 D Y).mpr hY
    have hpair := (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hYb, rfl⟩
    exact (ZFMISC_1.th87.mp (hf.1.2 _ hpair)).2
  have hpair_apply : ∀ a b, a ∈ D → b ∈ D →
      FUNCT_1.apply f (TARSKI.upair a b) ∈ D := fun a b ha hb =>
    hfmem (TARSKI.upair a b) fun z hz => ((TARSKI.def2 a b z).mp hz).elim (· ▸ ha) (· ▸ hb)
  have hsing_img : ∀ X, X ⊆ D →
      RELAT_1.image f (AXIOMS.sep (ZFMISC_1.bool D) (fun Y => ∃ a, a ∈ X ∧ Y = TARSKI.singleton a)) = X := by
    intro X hX
    apply TARSKI.extensionality; intro y
    rw [RELAT_1.def13]
    constructor
    · rintro ⟨Y, hYy, hY⟩
      rcases ((AXIOMS.sep_iff _ _ Y).mp hY).2 with ⟨a, haX, rfl⟩
      have heq := ((FUNCT_1.th1 hf.1.1.2).mp hYy).2
      rw [heq, hunit a (hX a haX)]
      exact haX
    · intro hyX
      have hs : TARSKI.singleton y ∈ ZFMISC_1.bool D :=
        (ZFMISC_1.def1 D _).mpr fun z hz => ((TARSKI.def1 y z).mp hz) ▸ hX y hyX
      exact ⟨TARSKI.singleton y,
        (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hs, (hunit y (hX y hyX)).symm⟩,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hs, y, hyX, rfl⟩⟩
  have hjoin_bin : ∀ A B, A ⊆ D → B ⊆ D →
      FUNCT_1.apply f (TARSKI.upair (FUNCT_1.apply f A) (FUNCT_1.apply f B)) =
        FUNCT_1.apply f (A ∪ B) := by
    intro A B hA hB
    have hXsub : TARSKI.upair A B ⊆ ZFMISC_1.bool D := fun Y hY =>
      ((TARSKI.def2 A B Y).mp hY).elim
        (fun e => e ▸ (ZFMISC_1.def1 D A).mpr hA)
        (fun e => e ▸ (ZFMISC_1.def1 D B).mpr hB)
    have himg : RELAT_1.image f (TARSKI.upair A B) =
        TARSKI.upair (FUNCT_1.apply f A) (FUNCT_1.apply f B) := by
      apply TARSKI.extensionality; intro y
      rw [RELAT_1.def13, TARSKI.def2]
      constructor
      · rintro ⟨Y, hYy, hY⟩
        have hy := ((FUNCT_1.th1 hf.1.1.2).mp hYy).2
        rcases (TARSKI.def2 A B Y).mp hY with rfl | rfl
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (rfl | rfl)
        · exact ⟨A, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ (ZFMISC_1.def1 D A).mpr hA, rfl⟩,
            (TARSKI.def2 A B A).mpr (Or.inl rfl)⟩
        · exact ⟨B, (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ (ZFMISC_1.def1 D B).mpr hB, rfl⟩,
            (TARSKI.def2 A B B).mpr (Or.inr rfl)⟩
    have hun : TARSKI.union (TARSKI.upair A B) = A ∪ B := by
      apply TARSKI.extensionality; intro z
      rw [TARSKI.def4, XBOOLE_0.def3]
      constructor
      · rintro ⟨Y, hzY, hY⟩
        rcases (TARSKI.def2 A B Y).mp hY with rfl | rfl
        · exact Or.inl hzY
        · exact Or.inr hzY
      · rintro (h | h)
        · exact ⟨A, h, (TARSKI.def2 A B A).mpr (Or.inl rfl)⟩
        · exact ⟨B, h, (TARSKI.def2 A B B).mpr (Or.inr rfl)⟩
    rw [← himg, hmult _ hXsub, hun]
  let R : TarskiSet.{u} :=
    AXIOMS.sep (ZFMISC_1.product D D)
      (fun z => ∃ a b, a ∈ D ∧ b ∈ D ∧ z = TARSKI.pair a b ∧ FUNCT_1.apply f (TARSKI.upair a b) = b)
  let A : ORDERS_2.RelStr.{u} :=
    { carrier := D
      InternalRel := R
      internalRel_rel := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1 }
  have hle_iff : ∀ a b, a ∈ D → b ∈ D →
      (ORDERS_2.le A a b ↔ FUNCT_1.apply f (TARSKI.upair a b) = b) := fun a b ha hb => by
    unfold ORDERS_2.le
    change TARSKI.pair a b ∈ R ↔ _
    rw [AXIOMS.sep_iff]
    constructor
    · rintro ⟨_, a', b', _, _, heq, hfab⟩
      rcases TARSKI.pair_inj.mp heq with ⟨rfl, rfl⟩
      exact hfab
    · intro hfab
      exact ⟨ZFMISC_1.th87.mpr ⟨ha, hb⟩, a, b, ha, hb, rfl, hfab⟩
  have hP : ORDERS_2.isPoset A := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      apply (hle_iff x x hx hx).mpr
      have hu : TARSKI.upair x x = TARSKI.singleton x := by
        apply TARSKI.extensionality; intro z; rw [TARSKI.def2, TARSKI.def1]; exact ⟨fun h => h.elim id id, Or.inl⟩
      rw [hu]; exact hunit x hx
    · intro x y z hx hy hz hxy hyz
      have h1 := (hle_iff x y hx hy).mp hxy
      have h2 := (hle_iff y z hy hz).mp hyz
      apply (hle_iff x z hx hz).mpr
      have hxz : TARSKI.upair x z = TARSKI.singleton x ∪ TARSKI.singleton z := by
        apply TARSKI.extensionality; intro w; rw [TARSKI.def2, XBOOLE_0.def3, TARSKI.def1, TARSKI.def1]
      have hxyu : TARSKI.upair x y ∪ TARSKI.singleton z = TARSKI.singleton x ∪ TARSKI.upair y z := by
        apply TARSKI.extensionality; intro w; rw [XBOOLE_0.def3, XBOOLE_0.def3, TARSKI.def2, TARSKI.def2, TARSKI.def1, TARSKI.def1]
        exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) (fun h3 => Or.inr (Or.inr h3)),
          fun h => h.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr)⟩
      have hsx : TARSKI.singleton x ⊆ D := fun w hw => ((TARSKI.def1 x w).mp hw) ▸ hx
      have hsz : TARSKI.singleton z ⊆ D := fun w hw => ((TARSKI.def1 z w).mp hw) ▸ hz
      have hxyS : TARSKI.upair x y ⊆ D := fun w hw => ((TARSKI.def2 x y w).mp hw).elim (· ▸ hx) (· ▸ hy)
      have hyzS : TARSKI.upair y z ⊆ D := fun w hw => ((TARSKI.def2 y z w).mp hw).elim (· ▸ hy) (· ▸ hz)
      have step1 := hjoin_bin (TARSKI.upair x y) (TARSKI.singleton z) hxyS hsz
      rw [h1, hunit z hz, h2, hxyu] at step1
      have step2 := hjoin_bin (TARSKI.singleton x) (TARSKI.upair y z) hsx hyzS
      rw [hunit x hx, h2] at step2
      exact step2.trans step1.symm
    · intro x y hx hy hxy hyx
      have h1 := (hle_iff x y hx hy).mp hxy
      have h2 := (hle_iff y x hy hx).mp hyx
      have hcomm : TARSKI.upair x y = TARSKI.upair y x := by
        apply TARSKI.extensionality; intro w; rw [TARSKI.def2, TARSKI.def2]; exact Or.comm
      rw [hcomm] at h1
      exact h2.symm.trans h1
  have hcomp : isCompletePoset A := by
    intro X
    let X' := X ∩ D
    have hX' : X' ⊆ D := fun z hz => ((XBOOLE_0.def4 X D z).mp hz).2
    refine ⟨FUNCT_1.apply f X', hfmem X' hX', ?_, ?_⟩
    · intro b hb hbX
      have hbX' : b ∈ X' := (XBOOLE_0.def4 X D b).mpr ⟨hbX, hb⟩
      apply (hle_iff b (FUNCT_1.apply f X') hb (hfmem X' hX')).mpr
      have hsb : TARSKI.singleton b ⊆ D := fun w hw => ((TARSKI.def1 b w).mp hw) ▸ hb
      have hu : TARSKI.singleton b ∪ X' = X' := by
        apply subset_antisymm
        · intro w hw; exact ((XBOOLE_0.def3 _ _ w).mp hw).elim (fun e => ((TARSKI.def1 b w).mp e) ▸ hbX') id
        · intro w hw; exact (XBOOLE_0.def3 _ _ w).mpr (Or.inr hw)
      have hstep := hjoin_bin (TARSKI.singleton b) X' hsb hX'
      rw [hunit b hb, hu] at hstep
      exact hstep
    · intro r hr hXr
      apply (hle_iff (FUNCT_1.apply f X') r (hfmem X' hX') hr).mpr
      let F := AXIOMS.sep (ZFMISC_1.bool D) (fun Y => (∃ b, b ∈ X' ∧ Y = TARSKI.upair b r) ∨ Y = TARSKI.singleton r)
      have hFsub : F ⊆ ZFMISC_1.bool D := fun Y hY => ((AXIOMS.sep_iff _ _ Y).mp hY).1
      have hFimg : RELAT_1.image f F = TARSKI.singleton r := by
        apply TARSKI.extensionality; intro y
        rw [RELAT_1.def13, TARSKI.def1]
        constructor
        · rintro ⟨Y, hYy, hYF⟩
          have hy := ((FUNCT_1.th1 hf.1.1.2).mp hYy).2
          rcases ((AXIOMS.sep_iff _ _ Y).mp hYF).2 with ⟨b, hbX', rfl⟩ | rfl
          · have hbD := hX' b hbX'
            have hbX := ((XBOOLE_0.def4 X D b).mp hbX').1
            rw [hy]; exact (hle_iff b r hbD hr).mp (hXr b hbD hbX)
          · rw [hy]; exact hunit r hr
        · intro hy; rw [hy]
          have hsr : TARSKI.singleton r ∈ ZFMISC_1.bool D :=
            (ZFMISC_1.def1 D _).mpr fun w hw => ((TARSKI.def1 r w).mp hw) ▸ hr
          exact ⟨TARSKI.singleton r,
            (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hsr, (hunit r hr).symm⟩,
            (AXIOMS.sep_iff _ _ _).mpr ⟨hsr, Or.inr rfl⟩⟩
      have hFun : TARSKI.union F = X' ∪ TARSKI.singleton r := by
        apply TARSKI.extensionality; intro w
        rw [TARSKI.def4, XBOOLE_0.def3, TARSKI.def1]
        constructor
        · rintro ⟨Y, hwY, hYF⟩
          rcases ((AXIOMS.sep_iff _ _ Y).mp hYF).2 with ⟨b, hbX', rfl⟩ | rfl
          · rcases (TARSKI.def2 b r w).mp hwY with rfl | rfl
            · exact Or.inl hbX'
            · exact Or.inr rfl
          · exact Or.inr ((TARSKI.def1 r w).mp hwY)
        · rintro (hwX' | hwr)
          · have hbr : TARSKI.upair w r ∈ ZFMISC_1.bool D :=
              (ZFMISC_1.def1 D _).mpr fun z hz => ((TARSKI.def2 w r z).mp hz).elim (· ▸ hX' w hwX') (· ▸ hr)
            exact ⟨TARSKI.upair w r, (TARSKI.def2 w r w).mpr (Or.inl rfl),
              (AXIOMS.sep_iff _ _ _).mpr ⟨hbr, Or.inl ⟨w, hwX', rfl⟩⟩⟩
          · rw [hwr]
            have hsr : TARSKI.singleton r ∈ ZFMISC_1.bool D :=
              (ZFMISC_1.def1 D _).mpr fun z hz => ((TARSKI.def1 r z).mp hz) ▸ hr
            exact ⟨TARSKI.singleton r, (TARSKI.def1 r r).mpr rfl,
              (AXIOMS.sep_iff _ _ _).mpr ⟨hsr, Or.inr rfl⟩⟩
      have hsr : TARSKI.singleton r ⊆ D := fun w hw => ((TARSKI.def1 r w).mp hw) ▸ hr
      have hstep := hjoin_bin X' (TARSKI.singleton r) hX' hsr
      rw [hunit r hr] at hstep
      rw [hstep, ← hFun, ← hmult F hFsub, hFimg, hunit r hr]
  let L := latt (th12 hcomp).1 (th12 hcomp).2
  have h19 := th19 hP (th12 hcomp).1 (th12 hcomp).2
  have hCL := latt_isComplete hP hcomp
  refine ⟨L, h19.1, hCL, rfl, fun X hX => ?_⟩
  apply Sup_unique h19.1 hCL (hfmem X hX)
  · apply (th30 (hfmem X hX)).mpr
    rw [← h19.2]
    intro b hb hbX
    apply (hle_iff b (FUNCT_1.apply f X) hb (hfmem X hX)).mpr
    have hsb : TARSKI.singleton b ⊆ D := fun w hw => ((TARSKI.def1 b w).mp hw) ▸ hb
    have hu : TARSKI.singleton b ∪ X = X := by
      apply subset_antisymm
      · intro w hw; exact ((XBOOLE_0.def3 _ _ w).mp hw).elim (fun e => ((TARSKI.def1 b w).mp e) ▸ hbX) id
      · intro w hw; exact (XBOOLE_0.def3 _ _ w).mpr (Or.inr hw)
    have hstep := hjoin_bin (TARSKI.singleton b) X hsb hX
    rw [hunit b hb, hu] at hstep
    exact hstep
  · intro r hr hXr
    have hrA : isSetLEThan A X r := by rw [h19.2]; exact (th30 hr).mp hXr
    have hXeq : X ∩ D = X := subset_antisymm (fun z hz => ((XBOOLE_0.def4 X D z).mp hz).1)
      (fun z hz => (XBOOLE_0.def4 X D z).mpr ⟨hz, hX z hz⟩)
    rcases hcomp X with ⟨_, _, _, _⟩
    -- Directly apply the same upper-bound argument on X
    have hleA : ORDERS_2.le A (FUNCT_1.apply f X) r := by
      apply (hle_iff (FUNCT_1.apply f X) r (hfmem X hX) hr).mpr
      let F := AXIOMS.sep (ZFMISC_1.bool D) (fun Y => (∃ b, b ∈ X ∧ Y = TARSKI.upair b r) ∨ Y = TARSKI.singleton r)
      have hFsub : F ⊆ ZFMISC_1.bool D := fun Y hY => ((AXIOMS.sep_iff _ _ Y).mp hY).1
      have hFimg : RELAT_1.image f F = TARSKI.singleton r := by
        apply TARSKI.extensionality; intro y
        rw [RELAT_1.def13, TARSKI.def1]
        constructor
        · rintro ⟨Y, hYy, hYF⟩
          have hy := ((FUNCT_1.th1 hf.1.1.2).mp hYy).2
          rcases ((AXIOMS.sep_iff _ _ Y).mp hYF).2 with ⟨b, hbX, rfl⟩ | rfl
          · rw [hy]; exact (hle_iff b r (hX b hbX) hr).mp (hrA b (hX b hbX) hbX)
          · rw [hy]; exact hunit r hr
        · intro hy; rw [hy]
          have hsr : TARSKI.singleton r ∈ ZFMISC_1.bool D :=
            (ZFMISC_1.def1 D _).mpr fun w hw => ((TARSKI.def1 r w).mp hw) ▸ hr
          exact ⟨TARSKI.singleton r,
            (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom.symm ▸ hsr, (hunit r hr).symm⟩,
            (AXIOMS.sep_iff _ _ _).mpr ⟨hsr, Or.inr rfl⟩⟩
      have hFun : TARSKI.union F = X ∪ TARSKI.singleton r := by
        apply TARSKI.extensionality; intro w
        rw [TARSKI.def4, XBOOLE_0.def3, TARSKI.def1]
        constructor
        · rintro ⟨Y, hwY, hYF⟩
          rcases ((AXIOMS.sep_iff _ _ Y).mp hYF).2 with ⟨b, hbX, rfl⟩ | rfl
          · rcases (TARSKI.def2 b r w).mp hwY with rfl | rfl
            · exact Or.inl hbX
            · exact Or.inr rfl
          · exact Or.inr ((TARSKI.def1 r w).mp hwY)
        · rintro (hwX | hwr)
          · have hbr : TARSKI.upair w r ∈ ZFMISC_1.bool D :=
              (ZFMISC_1.def1 D _).mpr fun z hz => ((TARSKI.def2 w r z).mp hz).elim (· ▸ hX w hwX) (· ▸ hr)
            exact ⟨TARSKI.upair w r, (TARSKI.def2 w r w).mpr (Or.inl rfl),
              (AXIOMS.sep_iff _ _ _).mpr ⟨hbr, Or.inl ⟨w, hwX, rfl⟩⟩⟩
          · rw [hwr]
            have hsr : TARSKI.singleton r ∈ ZFMISC_1.bool D :=
              (ZFMISC_1.def1 D _).mpr fun z hz => ((TARSKI.def1 r z).mp hz) ▸ hr
            exact ⟨TARSKI.singleton r, (TARSKI.def1 r r).mpr rfl,
              (AXIOMS.sep_iff _ _ _).mpr ⟨hsr, Or.inr rfl⟩⟩
      have hsr : TARSKI.singleton r ⊆ D := fun w hw => ((TARSKI.def1 r w).mp hw) ▸ hr
      have hstep := hjoin_bin X (TARSKI.singleton r) hX hsr
      rw [hunit r hr] at hstep
      rw [hstep, ← hFun, ← hmult F hFsub, hFimg, hunit r hr]
    rw [h19.2] at hleA
    exact (th7 (hfmem X hX) hr).mpr hleA

end LATTICE3

