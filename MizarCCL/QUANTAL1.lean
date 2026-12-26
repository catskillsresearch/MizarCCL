/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See doc/COPYING.* and the notices in vendor/mml/quantal1.miz.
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
public import MizarCCL.RELSET_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FINSET_1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.GROUP_1
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3

@[expose] public section

universe u

namespace QUANTAL1

theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

/-! ## Fraenkel Schemes and Basic Lattice Lemmas -/

/-- Mizar `QUANTAL1:sch DenestFraenkel`. -/
theorem sch_DenestFraenkel {A B : TarskiSet.{u}}
    (F G : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (hG : ∀ b, b ∈ A → G b ∈ B) (U : TarskiSet.{u})
    (hU : ∀ x, x ∈ B → F x ∈ U) :
    AXIOMS.sep U (fun z => ∃ a, a ∈ B ∧ z = F a ∧
        a ∈ AXIOMS.sep B (fun w => ∃ b, b ∈ A ∧ w = G b ∧ P b)) =
      AXIOMS.sep U (fun z => ∃ b, b ∈ A ∧ z = F (G b) ∧ P b) := by
  apply TARSKI.extensionality; intro z
  rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hzU, a, _, rfl, ha⟩
    obtain ⟨_, b, hbA, rfl, hPb⟩ := (AXIOMS.sep_iff _ _ a).mp ha
    exact ⟨hzU, b, hbA, rfl, hPb⟩
  · rintro ⟨hzU, b, hbA, rfl, hPb⟩
    exact ⟨hU (G b) (hG b hbA), G b, hG b hbA, rfl,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hG b hbA, b, hbA, rfl, hPb⟩⟩

/-- Mizar `QUANTAL1:sch EmptyFraenkel`. -/
theorem sch_EmptyFraenkel {A U : TarskiSet.{u}}
    (f : TarskiSet.{u} → TarskiSet.{u}) (P : TarskiSet.{u} → Prop)
    (hnone : ¬ ∃ a, a ∈ A ∧ P a) :
    AXIOMS.sep U (fun z => ∃ a, a ∈ A ∧ z = f a ∧ P a) = (∅ : TarskiSet.{u}) := by
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    obtain ⟨_, a, haA, _, hPa⟩ := (AXIOMS.sep_iff _ _ z).mp hz
    exact (hnone ⟨a, haA, hPa⟩).elim
  · intro hz; exact (not_mem_empty z hz).elim

/-- Mizar `QUANTAL1:1`: join, meet, and order depend only on the underlying `LattStr`. -/
theorem th1 {L1 L2 : LATTICES.LattStr.{u}} (hL : L1 = L2)
    {a1 b1 a2 b2 : TarskiSet.{u}} (ha : a1 = a2) (hb : b1 = b2) :
    LATTICES.join L1.toJoinSemiLattStr a1 b1 = LATTICES.join L2.toJoinSemiLattStr a2 b2 ∧
      LATTICES.meet L1.toMeetSemiLattStr a1 b1 = LATTICES.meet L2.toMeetSemiLattStr a2 b2 ∧
      (LATTICES.le L1.toJoinSemiLattStr a1 b1 ↔ LATTICES.le L2.toJoinSemiLattStr a2 b2) := by
  subst hL; subst ha; subst hb
  exact ⟨rfl, rfl, Iff.rfl⟩

/-- Mizar `QUANTAL1:2`: `isLessThan` and `isSetLessThan` depend only on the underlying `LattStr`. -/
theorem th2 {L1 L2 : LATTICES.LattStr.{u}} (hL : L1 = L2)
    {a b : TarskiSet.{u}} (hab : a = b) (X : TarskiSet.{u}) :
    (LATTICE3.isLessThan L1 a X ↔ LATTICE3.isLessThan L2 b X) ∧
      (LATTICE3.isSetLessThan L1 X a ↔ LATTICE3.isSetLessThan L2 X b) := by
  subst hL; subst hab
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Mizar `QUANTAL1:def 1`: directed subset of a `LattStr`. -/
def isDirected (L : LATTICES.LattStr.{u}) (X : TarskiSet.{u}) : Prop :=
  ∀ Y, FINSET_1.isFinite Y → Y ⊆ X →
    ∃ x, x ∈ L.carrier ∧ LATTICES.le L.toJoinSemiLattStr (LATTICE3.Sup Y L) x ∧ x ∈ X

/-- Mizar `QUANTAL1:3`: a directed subset of a `LattStr` is non-empty. -/
theorem th3 {L : LATTICES.LattStr.{u}} {X : TarskiSet.{u}} (hd : isDirected L X) :
    X ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, _, _, hxX⟩ := hd ∅ FINSET_1.empty_isFinite (fun _ h => (not_mem_empty _ h).elim)
  intro h; rw [h] at hxX; exact not_mem_empty x hxX

/-! ## Quantale, QuasiNet, and Girard-Quantale Structures -/

/-- Mizar `QUANTAL1:struct QuantaleStr`. -/
structure QuantaleStr extends LATTICES.LattStr.{u} where
  multF : TarskiSet.{u}
  multF_binOp : BINOP_1.isBinOp multF carrier

def QuantaleStr.toMultMagma (Q : QuantaleStr.{u}) : ALGSTR_0.MultMagma.{u} where
  carrier := Q.carrier
  multF := Q.multF
  multF_binOp := Q.multF_binOp

/-- Multiplication `a [*] b` in a `QuantaleStr`. -/
noncomputable def qmul (Q : QuantaleStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  BINOP_1.apply2 Q.multF a b

theorem qmul_mem (Q : QuantaleStr.{u}) (hne : ¬ STRUCT_0.isEmpty Q.toOneSorted)
    {a b : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) :
    qmul Q a b ∈ Q.carrier :=
  FUNCT_2.th5 Q.multF_binOp hne (ZFMISC_1.th87.mpr ⟨ha, hb⟩)

/-- Mizar `QUANTAL1:struct QuasiNetStr`. -/
structure QuasiNetStr extends QuantaleStr.{u} where
  OneF : TarskiSet.{u}
  OneF_mem : STRUCT_0.isElement OneF toOneSorted

/-- Mizar `QUANTAL1:def 2`–`def 4`: left-zero, right-zero, zero in a `MultMagma`. -/
def isWithLeftZero (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  ∃ a, a ∈ M.carrier ∧ ∀ b, b ∈ M.carrier → ALGSTR_0.mul M a b = a

def isWithRightZero (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  ∃ b, b ∈ M.carrier ∧ ∀ a, a ∈ M.carrier → ALGSTR_0.mul M a b = b

def isWithZero (M : ALGSTR_0.MultMagma.{u}) : Prop :=
  isWithLeftZero M ∧ isWithRightZero M

/-- Helper: `{ F a | a ∈ Q.carrier ∧ a ∈ X }`. -/
noncomputable def imgSet (Q : LATTICES.LattStr.{u}) (F : TarskiSet.{u} → TarskiSet.{u})
    (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep Q.carrier (fun z => ∃ a, a ∈ Q.carrier ∧ a ∈ X ∧ z = F a)

/-- Helper: `{ F a b | a, b ∈ Q.carrier ∧ a ∈ X ∧ b ∈ Y }`. -/
noncomputable def imgSet2 (Q : LATTICES.LattStr.{u}) (F : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (X Y : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep Q.carrier (fun z => ∃ a b, a ∈ Q.carrier ∧ b ∈ Q.carrier ∧ a ∈ X ∧ b ∈ Y ∧ z = F a b)

/-- Mizar `QUANTAL1:def 5`: `Q is right-distributive`. -/
def isRightDistributive (Q : QuantaleStr.{u}) : Prop :=
  ∀ a X, a ∈ Q.carrier →
    qmul Q a (LATTICE3.Sup X Q.toLattStr) = LATTICE3.Sup (imgSet Q.toLattStr (qmul Q a) X) Q.toLattStr

/-- Mizar `QUANTAL1:def 6`: `Q is left-distributive`. -/
def isLeftDistributive (Q : QuantaleStr.{u}) : Prop :=
  ∀ a X, a ∈ Q.carrier →
    qmul Q (LATTICE3.Sup X Q.toLattStr) a = LATTICE3.Sup (imgSet Q.toLattStr (fun b => qmul Q b a) X) Q.toLattStr

/-- Mizar `QUANTAL1:def 7`: `Q is times-additive`. -/
def isTimesAdditive (Q : QuantaleStr.{u}) : Prop :=
  ∀ a b c, a ∈ Q.carrier → b ∈ Q.carrier → c ∈ Q.carrier →
    qmul Q (LATTICES.join Q.toJoinSemiLattStr a b) c =
      LATTICES.join Q.toJoinSemiLattStr (qmul Q a c) (qmul Q b c) ∧
    qmul Q c (LATTICES.join Q.toJoinSemiLattStr a b) =
      LATTICES.join Q.toJoinSemiLattStr (qmul Q c a) (qmul Q c b)

/-- Mizar `QUANTAL1:def 8`: `Q is times-continuous`. -/
def isTimesContinuous (Q : QuantaleStr.{u}) : Prop :=
  ∀ X1 X2, X1 ⊆ Q.carrier → X2 ⊆ Q.carrier →
    isDirected Q.toLattStr X1 → isDirected Q.toLattStr X2 →
      qmul Q (LATTICE3.Sup X1 Q.toLattStr) (LATTICE3.Sup X2 Q.toLattStr) =
        LATTICE3.Sup (imgSet2 Q.toLattStr (qmul Q) X1 X2) Q.toLattStr

/-- Helper: every element of `(BooleLatt ∅).carrier` is `∅`. -/
theorem mem_booleEmpty_eq {x : TarskiSet.{u}} (hx : x ∈ (LATTICE3.BooleLatt (∅ : TarskiSet.{u})).carrier) :
    x = (∅ : TarskiSet.{u}) := by
  have hsub := (ZFMISC_1.def1 (∅ : TarskiSet.{u}) x).mp hx
  exact TARSKI.extensionality fun w => ⟨fun hw => hsub w hw, fun hw => (not_mem_empty w hw).elim⟩


/-- Helper: reflexivity, transitivity, and antisymmetry of lattice order `LATTICES.le`. -/
theorem lat_le_refl {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) : LATTICES.le L.toJoinSemiLattStr a a := by
  change LATTICES.join L.toJoinSemiLattStr a a = a
  have hj : LATTICES.join L.toJoinSemiLattStr a a ∈ L.carrier :=
    FUNCT_2.th5 L.hJoin hL.1 (ZFMISC_1.th87.mpr ⟨ha, ha⟩)
  have h1 : LATTICES.meet L.toMeetSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a a) = a :=
    hL.2.2.2.2.2.2 a a ha ha
  have h2 : LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a a)) a = a :=
    by rw [hL.2.2.2.2.1 a _ ha hj]; exact hL.2.2.2.1 _ a hj ha
  rw [h1] at h2; exact h2

theorem lat_le_trans {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hbc : LATTICES.le L.toJoinSemiLattStr b c) :
    LATTICES.le L.toJoinSemiLattStr a c := by
  change LATTICES.join L.toJoinSemiLattStr a c = c
  rw [← hbc, hL.2.2.1 a b c ha hb hc, hab]

theorem lat_le_antisymm {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hba : LATTICES.le L.toJoinSemiLattStr b a) :
    a = b := by
  have h1 : LATTICES.join L.toJoinSemiLattStr a b = b := hab
  have h2 : LATTICES.join L.toJoinSemiLattStr b a = a := hba
  rw [← h2, hL.2.1 b a hb ha, h1]


theorem not_xboole_empty {X : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u})) :
    ¬ XBOOLE_0.isEmpty X := fun h =>
  hne (TARSKI.extensionality fun w => ⟨fun hw => (h ⟨w, hw⟩).elim, fun hw => (not_mem_empty w hw).elim⟩)

theorem isElement_of_mem {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hne : ¬ STRUCT_0.isEmpty S) (hx : x ∈ S.carrier) : STRUCT_0.isElement x S :=
  Or.inr ⟨not_xboole_empty hne, hx⟩

theorem mem_of_isElement {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}}
    (hne : ¬ STRUCT_0.isEmpty S) (hx : STRUCT_0.isElement x S) : x ∈ S.carrier :=
  (hx.resolve_left (fun h => not_xboole_empty hne h.1)).2

theorem qmul_assoc {Q : QuantaleStr.{u}} (hAss : GROUP_1.isAssociative Q.toMultMagma)
    (hne : ¬ STRUCT_0.isEmpty Q.toOneSorted)
    {a b c : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) (hc : c ∈ Q.carrier) :
    qmul Q (qmul Q a b) c = qmul Q a (qmul Q b c) :=
  hAss a b c (isElement_of_mem hne ha) (isElement_of_mem hne hb) (isElement_of_mem hne hc)

/-- Mizar `QUANTAL1:4`: any `QuantaleStr` with `toLattStr = BooleLatt ∅` satisfies all quantale axioms. -/
theorem th4 (Q : QuantaleStr.{u}) (hB : Q.toLattStr = LATTICE3.BooleLatt (∅ : TarskiSet.{u})) :
    GROUP_1.isAssociative Q.toMultMagma ∧
      GROUP_1.isCommutative Q.toMultMagma ∧
      GROUP_1.isUnital Q.toMultMagma ∧
      isWithZero Q.toMultMagma ∧
      LATTICE3.isCompleteLattice Q.toLattStr ∧
      isRightDistributive Q ∧
      isLeftDistributive Q ∧
      LATTICES.isLattice Q.toLattStr := by
  have hC : Q.carrier = (LATTICE3.BooleLatt (∅ : TarskiSet.{u})).carrier := congrArg (·.carrier) hB
  have h0 : (∅ : TarskiSet.{u}) ∈ Q.carrier :=
    hC ▸ (ZFMISC_1.def1 (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u})).mpr (fun _ h => h)
  have hne : ¬ STRUCT_0.isEmpty Q.toOneSorted := fun h => by
    change Q.carrier = (∅ : TarskiSet.{u}) at h; rw [h] at h0; exact not_mem_empty _ h0
  have hall : ∀ x, x ∈ Q.carrier → x = (∅ : TarskiSet.{u}) := fun x hx => mem_booleEmpty_eq (hC ▸ hx)
  have hlat : LATTICES.isLattice Q.toLattStr := hB ▸ LATTICE3.BooleLatt_isLattice (∅ : TarskiSet.{u})
  have hcomp : LATTICE3.isCompleteLattice Q.toLattStr := by
    intro X
    refine ⟨∅, h0, fun q hq _ => ?_, fun r hr _ => ?_⟩
    · rw [hall q hq]; exact lat_le_refl hlat h0
    · rw [hall r hr]; exact lat_le_refl hlat h0
  have hmul0 : ∀ a b, a ∈ Q.carrier → b ∈ Q.carrier → qmul Q a b = (∅ : TarskiSet.{u}) :=
    fun a b ha hb => hall _ (qmul_mem Q hne ha hb)
  refine ⟨?_, ?_, ?_, ?_, hcomp, ?_, ?_, hlat⟩
  · intro a b c ha hb hc
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    have hc' := mem_of_isElement hne hc
    change qmul Q (qmul Q a b) c = qmul Q a (qmul Q b c)
    rw [hmul0 _ _ (qmul_mem Q hne ha' hb') hc', hmul0 _ _ ha' (qmul_mem Q hne hb' hc')]
  · intro a b ha hb
    have ha' := mem_of_isElement hne ha
    have hb' := mem_of_isElement hne hb
    change qmul Q a b = qmul Q b a
    rw [hmul0 a b ha' hb', hmul0 b a hb' ha']
  · refine ⟨∅, isElement_of_mem hne h0, fun a ha => ?_⟩
    have ha' := mem_of_isElement hne ha
    exact ⟨by change qmul Q a ∅ = a; rw [hmul0 a ∅ ha' h0, hall a ha'],
           by change qmul Q ∅ a = a; rw [hmul0 ∅ a h0 ha', hall a ha']⟩
  · exact ⟨⟨∅, h0, fun b hb => hmul0 ∅ b h0 hb⟩, ⟨∅, h0, fun a ha => hmul0 a ∅ ha h0⟩⟩
  · intro a X ha
    rw [hmul0 a _ ha (LATTICE3.Sup_spec hcomp X).1, hall _ (LATTICE3.Sup_spec hcomp _).1]
  · intro a X ha
    rw [hmul0 _ a (LATTICE3.Sup_spec hcomp X).1 ha, hall _ (LATTICE3.Sup_spec hcomp _).1]

/-- Mizar `QUANTAL1:sch LUBFraenkelDistr`. -/
theorem sch_LUBFraenkelDistr {Q : LATTICES.LattStr.{u}}
    (hL : LATTICES.isLattice Q) (hC : LATTICE3.isCompleteLattice Q)
    (f : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u})
    (hf : ∀ a b, a ∈ Q.carrier → b ∈ Q.carrier → f a b ∈ Q.carrier)
    (X Y : TarskiSet.{u}) :
    LATTICE3.Sup (imgSet Q (fun a => LATTICE3.Sup (imgSet Q (f a) Y) Q) X) Q =
      LATTICE3.Sup (imgSet2 Q f X Y) Q := by
  have hs1 := LATTICE3.Sup_spec hC (imgSet Q (fun a => LATTICE3.Sup (imgSet Q (f a) Y) Q) X)
  have hs2 := LATTICE3.Sup_spec hC (imgSet2 Q f X Y)
  refine lat_le_antisymm hL hs1.1 hs2.1 ?_ ?_
  · refine hs1.2.2 _ hs2.1 fun p hp hpI => ?_
    obtain ⟨_, a, haQ, haX, rfl⟩ := (AXIOMS.sep_iff _ _ p).mp hpI
    have hsa := LATTICE3.Sup_spec hC (imgSet Q (f a) Y)
    refine hsa.2.2 _ hs2.1 fun q hq hqI => ?_
    obtain ⟨_, b, hbQ, hbY, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
    exact hs2.2.1 _ hq ((AXIOMS.sep_iff _ _ _).mpr ⟨hq, a, b, haQ, hbQ, haX, hbY, rfl⟩)
  · refine hs2.2.2 _ hs1.1 fun q hq hqI => ?_
    obtain ⟨_, a, b, haQ, hbQ, haX, hbY, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
    have hsa := LATTICE3.Sup_spec hC (imgSet Q (f a) Y)
    have h1 : LATTICES.le Q.toJoinSemiLattStr (f a b) (LATTICE3.Sup (imgSet Q (f a) Y) Q) :=
      hsa.2.1 _ (hf a b haQ hbQ) ((AXIOMS.sep_iff _ _ _).mpr ⟨hf a b haQ hbQ, b, hbQ, hbY, rfl⟩)
    have h2 : LATTICES.le Q.toJoinSemiLattStr (LATTICE3.Sup (imgSet Q (f a) Y) Q)
        (LATTICE3.Sup (imgSet Q (fun a => LATTICE3.Sup (imgSet Q (f a) Y) Q) X) Q) :=
      hs1.2.1 _ hsa.1 ((AXIOMS.sep_iff _ _ _).mpr ⟨hsa.1, a, haQ, haX, rfl⟩)
    exact lat_le_trans hL (hf a b haQ hbQ) hsa.1 hs1.1 h1 h2

/-- Mizar `QUANTAL1:5`: `Sup X [*] Sup Y = Sup { a [*] b | a ∈ X, b ∈ Y }`. -/
theorem th5 {Q : QuantaleStr.{u}} (hL : LATTICES.isLattice Q.toLattStr)
    (hC : LATTICE3.isCompleteLattice Q.toLattStr)
    (hLD : isLeftDistributive Q) (hRD : isRightDistributive Q) (X Y : TarskiSet.{u}) :
    qmul Q (LATTICE3.Sup X Q.toLattStr) (LATTICE3.Sup Y Q.toLattStr) =
      LATTICE3.Sup (imgSet2 Q.toLattStr (qmul Q) X Y) Q.toLattStr := by
  have hsY := LATTICE3.Sup_spec hC Y
  rw [hLD _ X hsY.1]
  have heq : imgSet Q.toLattStr (fun b => qmul Q b (LATTICE3.Sup Y Q.toLattStr)) X =
      imgSet Q.toLattStr (fun a => LATTICE3.Sup (imgSet Q.toLattStr (qmul Q a) Y) Q.toLattStr) X := by
    apply TARSKI.extensionality; intro z
    rw [imgSet, imgSet, AXIOMS.sep_iff, AXIOMS.sep_iff]
    constructor
    · rintro ⟨hz, a, haQ, haX, rfl⟩
      exact ⟨hz, a, haQ, haX, hRD a Y haQ⟩
    · rintro ⟨hz, a, haQ, haX, rfl⟩
      exact ⟨hz, a, haQ, haX, (hRD a Y haQ).symm⟩
  rw [heq]
  exact sch_LUBFraenkelDistr hL hC (qmul Q) (fun a b ha hb => qmul_mem Q hL.1 ha hb) X Y

/-- Helper: `Sup {a, b} L = a ⊔ b` in a complete lattice. -/
theorem Sup_upair {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.Sup (TARSKI.upair a b) L = LATTICES.join L.toJoinSemiLattStr a b := by
  have hs := LATTICE3.Sup_spec hC (TARSKI.upair a b)
  have hj : LATTICES.join L.toJoinSemiLattStr a b ∈ L.carrier :=
    FUNCT_2.th5 L.hJoin hL.1 (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
  refine lat_le_antisymm hL hs.1 hj ?_ ?_
  · refine hs.2.2 _ hj fun q _ hqU => ?_
    rcases (TARSKI.def2 a b q).mp hqU with hq | hq
    · rw [hq]
      change LATTICES.join L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a b) = _
      rw [hL.2.2.1 a a b ha ha hb, lat_le_refl hL ha]
    · rw [hq]
      change LATTICES.join L.toJoinSemiLattStr b (LATTICES.join L.toJoinSemiLattStr a b) = _
      rw [hL.2.1 a b ha hb, hL.2.2.1 b b a hb hb ha, lat_le_refl hL hb]
  · have haS : LATTICES.le L.toJoinSemiLattStr a (LATTICE3.Sup (TARSKI.upair a b) L) :=
      hs.2.1 a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl))
    have hbS : LATTICES.le L.toJoinSemiLattStr b (LATTICE3.Sup (TARSKI.upair a b) L) :=
      hs.2.1 b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl))
    change LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b) _ = _
    rw [← hL.2.2.1 a b _ ha hb hs.1, hbS, haS]

/-- Helper: `imgSet Q f {a, b} = {f a, f b}`. -/
theorem imgSet_upair {Q : LATTICES.LattStr.{u}} (f : TarskiSet.{u} → TarskiSet.{u})
    (hf : ∀ x, x ∈ Q.carrier → f x ∈ Q.carrier)
    {a b : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) :
    imgSet Q f (TARSKI.upair a b) = TARSKI.upair (f a) (f b) := by
  apply TARSKI.extensionality; intro z
  unfold imgSet; rw [AXIOMS.sep_iff, TARSKI.def2]
  constructor
  · rintro ⟨_, x, _, hxU, rfl⟩
    rcases (TARSKI.def2 a b x).mp hxU with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hf a ha, a, ha, (TARSKI.def2 a b a).mpr (Or.inl rfl), rfl⟩
    · exact ⟨hf b hb, b, hb, (TARSKI.def2 a b b).mpr (Or.inr rfl), rfl⟩

/-- Mizar `QUANTAL1:6`: binary distributivity of `[*]` over `\/`. -/
theorem th6 {Q : QuantaleStr.{u}} (hL : LATTICES.isLattice Q.toLattStr)
    (hC : LATTICE3.isCompleteLattice Q.toLattStr)
    (hLD : isLeftDistributive Q) (hRD : isRightDistributive Q)
    {a b c : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) (hc : c ∈ Q.carrier) :
    qmul Q (LATTICES.join Q.toJoinSemiLattStr a b) c =
      LATTICES.join Q.toJoinSemiLattStr (qmul Q a c) (qmul Q b c) ∧
    qmul Q c (LATTICES.join Q.toJoinSemiLattStr a b) =
      LATTICES.join Q.toJoinSemiLattStr (qmul Q c a) (qmul Q c b) := by
  rw [← Sup_upair hL hC ha hb]
  constructor
  · rw [hLD c (TARSKI.upair a b) hc,
      imgSet_upair (fun x => qmul Q x c) (fun x hx => qmul_mem Q hL.1 hx hc) ha hb,
      Sup_upair hL hC (qmul_mem Q hL.1 ha hc) (qmul_mem Q hL.1 hb hc)]
  · rw [hRD c (TARSKI.upair a b) hc,
      imgSet_upair (qmul Q c) (fun x hx => qmul_mem Q hL.1 hc hx) ha hb,
      Sup_upair hL hC (qmul_mem Q hL.1 hc ha) (qmul_mem Q hL.1 hc hb)]

/-- Cluster registration: left- & right-distributive complete lattice `QuantaleStr` is times-continuous and times-additive. -/
theorem dist_to_continuous_additive {Q : QuantaleStr.{u}}
    (hL : LATTICES.isLattice Q.toLattStr) (hC : LATTICE3.isCompleteLattice Q.toLattStr)
    (hLD : isLeftDistributive Q) (hRD : isRightDistributive Q) :
    isTimesContinuous Q ∧ isTimesAdditive Q :=
  ⟨fun X1 X2 _ _ _ _ => th5 hL hC hLD hRD X1 X2,
   fun _ _ _ ha hb hc => th6 hL hC hLD hRD ha hb hc⟩

/-- Modes: `isQuantale`, `isQuasiNet`, `isBlikleNet`. -/
def isQuantale (Q : QuantaleStr.{u}) : Prop :=
  GROUP_1.isAssociative Q.toMultMagma ∧ isLeftDistributive Q ∧ isRightDistributive Q ∧
    LATTICE3.isCompleteLattice Q.toLattStr ∧ LATTICES.isLattice Q.toLattStr

def isQuasiNet (Q : QuasiNetStr.{u}) : Prop :=
  GROUP_1.isUnital Q.toMultMagma ∧ GROUP_1.isAssociative Q.toMultMagma ∧
    isWithLeftZero Q.toMultMagma ∧ isTimesContinuous Q.toQuantaleStr ∧
    isTimesAdditive Q.toQuantaleStr ∧ LATTICE3.isCompleteLattice Q.toLattStr ∧
    LATTICES.isLattice Q.toLattStr

def isBlikleNet (Q : QuasiNetStr.{u}) : Prop :=
  isWithZero Q.toMultMagma ∧ isQuasiNet Q

/-- Mizar `QUANTAL1:7`: a unital quantale is a Blikle net. -/
theorem th7 {Q : QuasiNetStr.{u}} (hu : GROUP_1.isUnital Q.toMultMagma)
    (hQ : isQuantale Q.toQuantaleStr) : isBlikleNet Q := by
  have ⟨hAss, hLD, hRD, hC, hL⟩ := hQ
  have ⟨hTC, hTA⟩ := dist_to_continuous_additive hL hC hLD hRD
  have h0 : LATTICE3.Sup (∅ : TarskiSet.{u}) Q.toLattStr ∈ Q.carrier := (LATTICE3.Sup_spec hC ∅).1
  have hEmp : ∀ f, imgSet Q.toLattStr f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := fun f => by
    apply TARSKI.extensionality; intro z
    unfold imgSet; rw [AXIOMS.sep_iff]
    exact ⟨fun ⟨_, _, _, h, _⟩ => (not_mem_empty _ h).elim, fun h => (not_mem_empty _ h).elim⟩
  have hlz : isWithLeftZero Q.toMultMagma :=
    ⟨LATTICE3.Sup ∅ Q.toLattStr, h0, fun b hb => by
      change qmul Q.toQuantaleStr (LATTICE3.Sup ∅ Q.toLattStr) b = LATTICE3.Sup ∅ Q.toLattStr
      rw [hLD b ∅ hb, hEmp]⟩
  have hrz : isWithRightZero Q.toMultMagma :=
    ⟨LATTICE3.Sup ∅ Q.toLattStr, h0, fun a ha => by
      change qmul Q.toQuantaleStr a (LATTICE3.Sup ∅ Q.toLattStr) = LATTICE3.Sup ∅ Q.toLattStr
      rw [hRD a ∅ ha, hEmp]⟩
  exact ⟨⟨hlz, hrz⟩, hu, hAss, hlz, hTC, hTA, hC, hL⟩

/-- Mizar `QUANTAL1:8`: multiplication in a quantale is monotone in each argument. -/
theorem th8 {Q : QuantaleStr.{u}} (hQ : isQuantale Q)
    {a b c : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) (hc : c ∈ Q.carrier)
    (hab : LATTICES.le Q.toJoinSemiLattStr a b) :
    LATTICES.le Q.toJoinSemiLattStr (qmul Q a c) (qmul Q b c) ∧
      LATTICES.le Q.toJoinSemiLattStr (qmul Q c a) (qmul Q c b) := by
  have h6 := th6 hQ.2.2.2.2 hQ.2.2.2.1 hQ.2.1 hQ.2.2.1 ha hb hc
  constructor
  · change LATTICES.join Q.toJoinSemiLattStr (qmul Q a c) (qmul Q b c) = qmul Q b c
    rw [← h6.1]; exact congrArg (fun x => qmul Q x c) hab
  · change LATTICES.join Q.toJoinSemiLattStr (qmul Q c a) (qmul Q c b) = qmul Q c b
    rw [← h6.2]; exact congrArg (qmul Q c) hab

/-- Mizar `QUANTAL1:9`: multiplication in a quantale is jointly monotone. -/
theorem th9 {Q : QuantaleStr.{u}} (hQ : isQuantale Q)
    {a b c d : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier)
    (hc : c ∈ Q.carrier) (hd : d ∈ Q.carrier)
    (hab : LATTICES.le Q.toJoinSemiLattStr a b) (hcd : LATTICES.le Q.toJoinSemiLattStr c d) :
    LATTICES.le Q.toJoinSemiLattStr (qmul Q a c) (qmul Q b d) :=
  lat_le_trans hQ.2.2.2.2
    (qmul_mem Q hQ.2.2.2.2.1 ha hc) (qmul_mem Q hQ.2.2.2.2.1 hb hc) (qmul_mem Q hQ.2.2.2.2.1 hb hd)
    (th8 hQ ha hb hc hab).1 (th8 hQ hc hd hb hcd).2

/-! ## Unary Operators, Residuation, Dualizing and Cyclic Elements -/

/-- Mizar `QUANTAL1:def 9`: `f is idempotent`. -/
def isIdempotent (f : TarskiSet.{u}) : Prop :=
  RELAT_1.comp f f = f

/-- Mizar `QUANTAL1:Lm1`. -/
theorem lm1 {A f a : TarskiSet.{u}} (hA : A ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f A A) (hid : isIdempotent f) (ha : a ∈ A) :
    FUNCT_1.apply f (FUNCT_1.apply f a) = FUNCT_1.apply f a := by
  have hdom : RELAT_1.dom f = A := hf.2.1 hA
  have hcomp := FUNCT_1.th13 hf.1.1.2 hf.1.1.2 (hdom.symm ▸ ha)
  rw [← hcomp, hid]

/-- Mizar `QUANTAL1:def 10`–`def 13`. -/
def isInflationary (L : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ p, p ∈ L.carrier → LATTICES.le L.toJoinSemiLattStr p (FUNCT_1.apply f p)

def isDeflationary (L : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ p, p ∈ L.carrier → LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f p) p

def isMonotoneOp (L : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ p q, p ∈ L.carrier → q ∈ L.carrier → LATTICES.le L.toJoinSemiLattStr p q →
    LATTICES.le L.toJoinSemiLattStr (FUNCT_1.apply f p) (FUNCT_1.apply f q)

def isJoinDistributiveOp (L : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ X, X ⊆ L.carrier →
    LATTICES.le L.toJoinSemiLattStr
      (FUNCT_1.apply f (LATTICE3.Sup X L))
      (LATTICE3.Sup (imgSet L (FUNCT_1.apply f) X) L)

/-- Mizar `QUANTAL1:10`: a monotone `UnOp` is `\/`-distributive iff it preserves all sups. -/
theorem th10 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) {j : TarskiSet.{u}}
    (hj : FUNCT_2.isFunctionOf j L.carrier L.carrier) (hmon : isMonotoneOp L j) :
    isJoinDistributiveOp L j ↔
      ∀ X, X ⊆ L.carrier →
        FUNCT_1.apply j (LATTICE3.Sup X L) = LATTICE3.Sup (imgSet L (FUNCT_1.apply j) X) L := by
  constructor
  · intro hdist X hX
    have hsX := LATTICE3.Sup_spec hC X
    have hsI := LATTICE3.Sup_spec hC (imgSet L (FUNCT_1.apply j) X)
    have hjsX : FUNCT_1.apply j (LATTICE3.Sup X L) ∈ L.carrier := FUNCT_2.th5 hj hL.1 hsX.1
    refine lat_le_antisymm hL hjsX hsI.1 (hdist X hX) ?_
    refine hsI.2.2 _ hjsX fun q hq hqI => ?_
    obtain ⟨_, a, haL, haX, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
    exact hmon a _ haL hsX.1 (hsX.2.1 a haL haX)
  · intro heq X hX
    have hsX := LATTICE3.Sup_spec hC X
    rw [heq X hX]
    exact lat_le_refl hL (LATTICE3.Sup_spec hC _).1

/-- Mizar `QUANTAL1:def 14`: `j is times-monotone`. -/
def isTimesMonotone (Q : QuantaleStr.{u}) (j : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ Q.carrier → b ∈ Q.carrier →
    LATTICES.le Q.toJoinSemiLattStr (qmul Q (FUNCT_1.apply j a) (FUNCT_1.apply j b))
      (FUNCT_1.apply j (qmul Q a b))

/-- Mizar `QUANTAL1:def 15`: right residuation `a -r> b`. -/
noncomputable def resR (Q : QuantaleStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  LATTICE3.Sup (AXIOMS.sep Q.carrier (fun c => LATTICES.le Q.toJoinSemiLattStr (qmul Q c a) b)) Q.toLattStr

/-- Mizar `QUANTAL1:def 16`: left residuation `a -l> b`. -/
noncomputable def resL (Q : QuantaleStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  LATTICE3.Sup (AXIOMS.sep Q.carrier (fun c => LATTICES.le Q.toJoinSemiLattStr (qmul Q a c) b)) Q.toLattStr

theorem resR_mem {Q : QuantaleStr.{u}} (hC : LATTICE3.isCompleteLattice Q.toLattStr) (a b : TarskiSet.{u}) :
    resR Q a b ∈ Q.carrier := (LATTICE3.Sup_spec hC _).1

theorem resL_mem {Q : QuantaleStr.{u}} (hC : LATTICE3.isCompleteLattice Q.toLattStr) (a b : TarskiSet.{u}) :
    resL Q a b ∈ Q.carrier := (LATTICE3.Sup_spec hC _).1

/-- Mizar `QUANTAL1:11`: `a [*] b [= c ↔ b [= a -l> c`. -/
theorem th11 {Q : QuantaleStr.{u}} (hQ : isQuantale Q)
    {a b c : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) (hc : c ∈ Q.carrier) :
    LATTICES.le Q.toJoinSemiLattStr (qmul Q a b) c ↔
      LATTICES.le Q.toJoinSemiLattStr b (resL Q a c) := by
  have ⟨_, _, hRD, hC, hL⟩ := hQ
  have hs := LATTICE3.Sup_spec hC (AXIOMS.sep Q.carrier (fun x => LATTICES.le Q.toJoinSemiLattStr (qmul Q a x) c))
  constructor
  · intro habc
    exact hs.2.1 b hb ((AXIOMS.sep_iff _ _ b).mpr ⟨hb, habc⟩)
  · intro hbl
    have h1 := (th8 hQ hb hs.1 ha hbl).2
    have h2 : LATTICES.le Q.toJoinSemiLattStr (qmul Q a (resL Q a c)) c := by
      unfold resL
      rw [hRD a _ ha]
      refine (LATTICE3.Sup_spec hC _).2.2 c hc fun q hq hqI => ?_
      obtain ⟨_, x, _, hxS, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
      exact ((AXIOMS.sep_iff _ _ x).mp hxS).2
    exact lat_le_trans hL (qmul_mem Q hL.1 ha hb) (qmul_mem Q hL.1 ha hs.1) hc h1 h2

/-- Mizar `QUANTAL1:12`: `a [*] b [= c ↔ a [= b -r> c`. -/
theorem th12 {Q : QuantaleStr.{u}} (hQ : isQuantale Q)
    {a b c : TarskiSet.{u}} (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) (hc : c ∈ Q.carrier) :
    LATTICES.le Q.toJoinSemiLattStr (qmul Q a b) c ↔
      LATTICES.le Q.toJoinSemiLattStr a (resR Q b c) := by
  have ⟨_, hLD, _, hC, hL⟩ := hQ
  have hs := LATTICE3.Sup_spec hC (AXIOMS.sep Q.carrier (fun x => LATTICES.le Q.toJoinSemiLattStr (qmul Q x b) c))
  constructor
  · intro habc
    exact hs.2.1 a ha ((AXIOMS.sep_iff _ _ a).mpr ⟨ha, habc⟩)
  · intro har
    have h1 := (th8 hQ ha hs.1 hb har).1
    have h2 : LATTICES.le Q.toJoinSemiLattStr (qmul Q (resR Q b c) b) c := by
      unfold resR
      rw [hLD b _ hb]
      refine (LATTICE3.Sup_spec hC _).2.2 c hc fun q hq hqI => ?_
      obtain ⟨_, x, _, hxS, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
      exact ((AXIOMS.sep_iff _ _ x).mp hxS).2
    exact lat_le_trans hL (qmul_mem Q hL.1 ha hb) (qmul_mem Q hL.1 hs.1 hb) hc h1 h2

/-- Mizar `QUANTAL1:13`: `a [= b → b -r> s [= a -r> s ∧ b -l> s [= a -l> s`. -/
theorem th13 {Q : QuantaleStr.{u}} (hQ : isQuantale Q)
    {s a b : TarskiSet.{u}} (hs : s ∈ Q.carrier) (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier)
    (hab : LATTICES.le Q.toJoinSemiLattStr a b) :
    LATTICES.le Q.toJoinSemiLattStr (resR Q b s) (resR Q a s) ∧
      LATTICES.le Q.toJoinSemiLattStr (resL Q b s) (resL Q a s) := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hr : resR Q b s ∈ Q.carrier := resR_mem hC b s
  have hl : resL Q b s ∈ Q.carrier := resL_mem hC b s
  constructor
  · refine (th12 hQ hr ha hs).mp ?_
    have h1 := (th8 hQ ha hb hr hab).2
    have h2 := (th12 hQ hr hb hs).mpr (lat_le_refl hL hr)
    exact lat_le_trans hL (qmul_mem Q hL.1 hr ha) (qmul_mem Q hL.1 hr hb) hs h1 h2
  · refine (th11 hQ ha hl hs).mp ?_
    have h1 := (th8 hQ ha hb hl hab).1
    have h2 := (th11 hQ hb hl hs).mpr (lat_le_refl hL hl)
    exact lat_le_trans hL (qmul_mem Q hL.1 ha hl) (qmul_mem Q hL.1 hb hl) hs h1 h2

/-- Mizar `QUANTAL1:14`: `a ↦ (a -r> s) -r> s` is monotone. -/
theorem th14 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {s j : TarskiSet.{u}}
    (hs : s ∈ Q.carrier)
    (hj : ∀ a, a ∈ Q.carrier → FUNCT_1.apply j a = resR Q (resR Q a s) s) :
    isMonotoneOp Q.toLattStr j := by
  intro a b ha hb hab
  rw [hj a ha, hj b hb]
  exact (th13 hQ hs (resR_mem hQ.2.2.2.1 b s) (resR_mem hQ.2.2.2.1 a s) (th13 hQ hs ha hb hab).1).1

/-- Mizar `QUANTAL1:def 17`: `s is dualizing`. -/
def isDualizing (Q : QuantaleStr.{u}) (s : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ Q.carrier → resL Q (resR Q a s) s = a ∧ resR Q (resL Q a s) s = a

/-- Mizar `QUANTAL1:def 18`: `s is cyclic`. -/
def isCyclic (Q : QuantaleStr.{u}) (s : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ Q.carrier → resR Q a s = resL Q a s

/-- Mizar `QUANTAL1:15`: `c is cyclic ↔ ∀ a b, a [*] b [= c → b [*] a [= c`. -/
theorem th15 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {c : TarskiSet.{u}} (hc : c ∈ Q.carrier) :
    isCyclic Q c ↔ ∀ a b, a ∈ Q.carrier → b ∈ Q.carrier →
      LATTICES.le Q.toJoinSemiLattStr (qmul Q a b) c →
      LATTICES.le Q.toJoinSemiLattStr (qmul Q b a) c := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  constructor
  · intro hcyc a b ha hb habc
    have h1 : LATTICES.le Q.toJoinSemiLattStr a (resR Q b c) := (th12 hQ ha hb hc).mp habc
    rw [hcyc b hb] at h1
    exact (th11 hQ hb ha hc).mpr h1
  · intro hcomm a ha
    have hr := resR_mem hC a c
    have hl := resL_mem hC a c
    refine lat_le_antisymm hL hr hl ?_ ?_
    · exact (th11 hQ ha hr hc).mp (hcomm _ a hr ha ((th12 hQ hr ha hc).mpr (lat_le_refl hL hr)))
    · exact (th12 hQ hl ha hc).mp (hcomm a _ ha hl ((th11 hQ ha hl hc).mpr (lat_le_refl hL hl)))

/-- Mizar `QUANTAL1:16`: for cyclic `s`, `a [= (a -r> s) -r> s` and `a [= (a -l> s) -l> s`. -/
theorem th16 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {s a : TarskiSet.{u}}
    (hs : s ∈ Q.carrier) (ha : a ∈ Q.carrier) (hcyc : isCyclic Q s) :
    LATTICES.le Q.toJoinSemiLattStr a (resR Q (resR Q a s) s) ∧
      LATTICES.le Q.toJoinSemiLattStr a (resL Q (resL Q a s) s) := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hr := resR_mem hC a s
  have hl := resL_mem hC a s
  have hcomm := (th15 hQ hs).mp hcyc
  constructor
  · exact (th12 hQ ha hr hs).mp (hcomm _ a hr ha ((th12 hQ hr ha hs).mpr (lat_le_refl hL hr)))
  · exact (th11 hQ hl ha hs).mp (hcomm a _ ha hl ((th11 hQ ha hl hs).mpr (lat_le_refl hL hl)))

/-- Mizar `QUANTAL1:17`: for cyclic `s`, `a -r> s = ((a -r> s) -r> s) -r> s` and dual. -/
theorem th17 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {s a : TarskiSet.{u}}
    (hs : s ∈ Q.carrier) (ha : a ∈ Q.carrier) (hcyc : isCyclic Q s) :
    resR Q a s = resR Q (resR Q (resR Q a s) s) s ∧
      resL Q a s = resL Q (resL Q (resL Q a s) s) s := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hr := resR_mem hC a s
  have hrr := resR_mem hC (resR Q a s) s
  have hrrr := resR_mem hC (resR Q (resR Q a s) s) s
  have hl := resL_mem hC a s
  have hll := resL_mem hC (resL Q a s) s
  have hlll := resL_mem hC (resL Q (resL Q a s) s) s
  have h16a := th16 hQ hs ha hcyc
  constructor
  · exact lat_le_antisymm hL hr hrrr (th16 hQ hs hr hcyc).1 (th13 hQ hs ha hrr h16a.1).1
  · exact lat_le_antisymm hL hl hlll (th16 hQ hs hl hcyc).2 (th13 hQ hs ha hll h16a.2).2

/-- Mizar `QUANTAL1:18`: `((a -r> s) -r> s) [*] ((b -r> s) -r> s) [= ((a [*] b) -r> s) -r> s`. -/
theorem th18 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {s a b : TarskiSet.{u}}
    (hs : s ∈ Q.carrier) (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) (hcyc : isCyclic Q s) :
    LATTICES.le Q.toJoinSemiLattStr
      (qmul Q (resR Q (resR Q a s) s) (resR Q (resR Q b s) s))
      (resR Q (resR Q (qmul Q a b) s) s) := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hAss := hQ.1
  have hcomm := (th15 hQ hs).mp hcyc
  have hab := qmul_mem Q hL.1 ha hb
  let rrA := resR Q (resR Q a s) s
  let rrB := resR Q (resR Q b s) s
  let rAB := resR Q (qmul Q a b) s
  have hrrA : rrA ∈ Q.carrier := resR_mem hC (resR Q a s) s
  have hrrB : rrB ∈ Q.carrier := resR_mem hC (resR Q b s) s
  have hrAB : rAB ∈ Q.carrier := resR_mem hC (qmul Q a b) s
  refine (th12 hQ (qmul_mem Q hL.1 hrrA hrrB) hrAB hs).mp ?_
  have hstep1 : LATTICES.le Q.toJoinSemiLattStr (qmul Q (qmul Q rAB a) b) s := by
    rw [qmul_assoc hAss hL.1 hrAB ha hb]
    exact (th12 hQ hrAB hab hs).mpr (lat_le_refl hL hrAB)
  have hstep2 : LATTICES.le Q.toJoinSemiLattStr (qmul Q rAB a) (resR Q b s) :=
    (th12 hQ (qmul_mem Q hL.1 hrAB ha) hb hs).mp hstep1
  have hstep3 : LATTICES.le Q.toJoinSemiLattStr (qmul Q rrB (qmul Q rAB a)) s := by
    have h1 := (th8 hQ (qmul_mem Q hL.1 hrAB ha) (resR_mem hC b s) hrrB hstep2).2
    have h2 := (th12 hQ hrrB (resR_mem hC b s) hs).mpr (lat_le_refl hL hrrB)
    exact lat_le_trans hL (qmul_mem Q hL.1 hrrB (qmul_mem Q hL.1 hrAB ha))
      (qmul_mem Q hL.1 hrrB (resR_mem hC b s)) hs h1 h2
  have hstep4 : LATTICES.le Q.toJoinSemiLattStr (qmul Q (qmul Q rrB rAB) a) s := by
    rw [qmul_assoc hAss hL.1 hrrB hrAB ha]; exact hstep3
  have hstep5 : LATTICES.le Q.toJoinSemiLattStr (qmul Q rrB rAB) (resR Q a s) :=
    (th12 hQ (qmul_mem Q hL.1 hrrB hrAB) ha hs).mp hstep4
  have hstep6 : LATTICES.le Q.toJoinSemiLattStr (qmul Q rrA (qmul Q rrB rAB)) s := by
    have h1 := (th8 hQ (qmul_mem Q hL.1 hrrB hrAB) (resR_mem hC a s) hrrA hstep5).2
    have h2 := (th12 hQ hrrA (resR_mem hC a s) hs).mpr (lat_le_refl hL hrrA)
    exact lat_le_trans hL (qmul_mem Q hL.1 hrrA (qmul_mem Q hL.1 hrrB hrAB))
      (qmul_mem Q hL.1 hrrA (resR_mem hC a s)) hs h1 h2
  have _ := hcomm
  rw [qmul_assoc hAss hL.1 hrrA hrrB hrAB]; exact hstep6

/-- Mizar `QUANTAL1:19`: a dualizing element `D` makes `Q` unital with unity `D -r> D = D -l> D`. -/
theorem th19 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {D : TarskiSet.{u}}
    (hD : D ∈ Q.carrier) (hdual : isDualizing Q D) :
    GROUP_1.isUnital Q.toMultMagma ∧
      (∀ a, a ∈ Q.carrier → qmul Q (resR Q D D) a = a ∧ qmul Q a (resR Q D D) = a) ∧
      resR Q D D = resL Q D D := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hAss := hQ.1
  let I := resL Q D D
  let J := resR Q D D
  have hI : I ∈ Q.carrier := resL_mem hC D D
  have hJ : J ∈ Q.carrier := resR_mem hC D D
  have hIr : resR Q I D = D := (hdual D hD).2
  have hJl : resL Q J D = D := (hdual D hD).1
  have hright : ∀ a, a ∈ Q.carrier → qmul Q a I = a := by
    intro a ha
    have hres_eq : resR Q (qmul Q a I) D = resR Q a D := by
      unfold resR
      congr 1
      apply TARSKI.extensionality; intro b
      rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
      refine ⟨fun ⟨hb, hle⟩ => ⟨hb, ?_⟩, fun ⟨hb, hle⟩ => ⟨hb, ?_⟩⟩
      · have heq : qmul Q (qmul Q b a) I = qmul Q b (qmul Q a I) := qmul_assoc hAss hL.1 hb ha hI
        have h1 := (th12 hQ (qmul_mem Q hL.1 hb ha) hI hD).mp (heq.symm ▸ hle)
        exact hIr ▸ h1
      · have heq : qmul Q (qmul Q b a) I = qmul Q b (qmul Q a I) := qmul_assoc hAss hL.1 hb ha hI
        rw [← heq]
        exact (th12 hQ (qmul_mem Q hL.1 hb ha) hI hD).mpr (hIr.symm ▸ hle)
    calc qmul Q a I = resL Q (resR Q (qmul Q a I) D) D := ((hdual _ (qmul_mem Q hL.1 ha hI)).1).symm
      _ = resL Q (resR Q a D) D := by rw [hres_eq]
      _ = a := (hdual a ha).1
  have hleft : ∀ a, a ∈ Q.carrier → qmul Q J a = a := by
    intro a ha
    have hres_eq : resL Q (qmul Q J a) D = resL Q a D := by
      unfold resL
      congr 1
      apply TARSKI.extensionality; intro b
      rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
      refine ⟨fun ⟨hb, hle⟩ => ⟨hb, ?_⟩, fun ⟨hb, hle⟩ => ⟨hb, ?_⟩⟩
      · have heq : qmul Q (qmul Q J a) b = qmul Q J (qmul Q a b) := qmul_assoc hAss hL.1 hJ ha hb
        have h1 := (th11 hQ hJ (qmul_mem Q hL.1 ha hb) hD).mp (heq ▸ hle)
        exact hJl ▸ h1
      · have heq : qmul Q (qmul Q J a) b = qmul Q J (qmul Q a b) := qmul_assoc hAss hL.1 hJ ha hb
        rw [heq]
        exact (th11 hQ hJ (qmul_mem Q hL.1 ha hb) hD).mpr (hJl.symm ▸ hle)
    calc qmul Q J a = resR Q (resL Q (qmul Q J a) D) D := ((hdual _ (qmul_mem Q hL.1 hJ ha)).2).symm
      _ = resR Q (resL Q a D) D := by rw [hres_eq]
      _ = a := (hdual a ha).2
  have hJI : J = I := by
    calc J = qmul Q J I := (hright J hJ).symm
      _ = I := hleft I hI
  have hunit : ∀ a, a ∈ Q.carrier → qmul Q J a = a ∧ qmul Q a J = a :=
    fun a ha => ⟨hleft a ha, hJI.symm ▸ hright a ha⟩
  exact ⟨⟨J, isElement_of_mem hL.1 hJ, fun a ha => let ha' := mem_of_isElement hL.1 ha; ⟨(hunit a ha').2, (hunit a ha').1⟩⟩, hunit, hJI⟩

/-- Mizar `QUANTAL1:20`: residuation formulas via a dualizing element `a`. -/
theorem th20 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {a b c : TarskiSet.{u}}
    (ha : a ∈ Q.carrier) (hb : b ∈ Q.carrier) (hc : c ∈ Q.carrier)
    (hdual : isDualizing Q a) :
    resR Q b c = resR Q (qmul Q b (resL Q c a)) a ∧
      resL Q b c = resL Q (qmul Q (resR Q c a) b) a := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hAss := hQ.1
  have hcl := resL_mem hC c a
  have hcr := resR_mem hC c a
  constructor
  · unfold resR
    congr 1
    apply TARSKI.extensionality; intro d
    rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
    refine ⟨fun ⟨hd, hle⟩ => ⟨hd, ?_⟩, fun ⟨hd, hle⟩ => ⟨hd, ?_⟩⟩
    · have heq : qmul Q (qmul Q d b) (resL Q c a) = qmul Q d (qmul Q b (resL Q c a)) := qmul_assoc hAss hL.1 hd hb hcl
      rw [← heq]
      exact (th12 hQ (qmul_mem Q hL.1 hd hb) hcl ha).mpr ((hdual c hc).2.symm ▸ hle)
    · have heq : qmul Q (qmul Q d b) (resL Q c a) = qmul Q d (qmul Q b (resL Q c a)) := qmul_assoc hAss hL.1 hd hb hcl
      have h1 := (th12 hQ (qmul_mem Q hL.1 hd hb) hcl ha).mp (heq.symm ▸ hle)
      exact (hdual c hc).2 ▸ h1
  · unfold resL
    congr 1
    apply TARSKI.extensionality; intro d
    rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
    refine ⟨fun ⟨hd, hle⟩ => ⟨hd, ?_⟩, fun ⟨hd, hle⟩ => ⟨hd, ?_⟩⟩
    · have heq : qmul Q (qmul Q (resR Q c a) b) d = qmul Q (resR Q c a) (qmul Q b d) := qmul_assoc hAss hL.1 hcr hb hd
      rw [heq]
      exact (th11 hQ hcr (qmul_mem Q hL.1 hb hd) ha).mpr ((hdual c hc).1.symm ▸ hle)
    · have heq : qmul Q (qmul Q (resR Q c a) b) d = qmul Q (resR Q c a) (qmul Q b d) := qmul_assoc hAss hL.1 hcr hb hd
      have h1 := (th11 hQ hcr (qmul_mem Q hL.1 hb hd) ha).mp (heq ▸ hle)
      exact (hdual c hc).1 ▸ h1

/-! ## Girard Quantales -/

/-- Mizar `QUANTAL1:struct Girard-QuantaleStr`. -/
structure GirardQuantaleStr extends QuasiNetStr.{u} where
  absurd : TarskiSet.{u}
  absurd_mem : STRUCT_0.isElement absurd toOneSorted

/-- Mizar `QUANTAL1:def 19`–`def 20`: cyclic and dualized `GirardQuantaleStr`. -/
def isCyclicGirard (G : GirardQuantaleStr.{u}) : Prop :=
  isCyclic G.toQuantaleStr G.absurd

def isDualizedGirard (G : GirardQuantaleStr.{u}) : Prop :=
  isDualizing G.toQuantaleStr G.absurd

/-- Mizar `QUANTAL1:21`: any `GirardQuantaleStr` over `BooleLatt ∅` is cyclic and dualized. -/
theorem th21 (G : GirardQuantaleStr.{u})
    (hB : G.toLattStr = LATTICE3.BooleLatt (∅ : TarskiSet.{u})) :
    isCyclicGirard G ∧ isDualizedGirard G := by
  have h4 := th4 G.toQuantaleStr hB
  have hC : G.carrier = (LATTICE3.BooleLatt (∅ : TarskiSet.{u})).carrier := congrArg (·.carrier) hB
  have hall : ∀ x, x ∈ G.carrier → x = (∅ : TarskiSet.{u}) := fun x hx => mem_booleEmpty_eq (hC ▸ hx)
  refine ⟨fun a _ => (hall _ (resR_mem h4.2.2.2.2.1 _ _)).trans (hall _ (resL_mem h4.2.2.2.2.1 _ _)).symm,
    fun a ha => ⟨(hall _ (resL_mem h4.2.2.2.2.1 _ _)).trans (hall a ha).symm,
                 (hall _ (resR_mem h4.2.2.2.2.1 _ _)).trans (hall a ha).symm⟩⟩

/-- Mode: `isGirardQuantale`. -/
def isGirardQuantale (G : GirardQuantaleStr.{u}) : Prop :=
  GROUP_1.isUnital G.toMultMagma ∧ isQuantale G.toQuantaleStr ∧
    isCyclicGirard G ∧ isDualizedGirard G

/-- Mizar `QUANTAL1:def 21`–`def 23`: `Bottom G`, `Top G`, `Bottom a`. -/
def BottomG (G : GirardQuantaleStr.{u}) : TarskiSet.{u} := G.absurd

noncomputable def TopG (G : GirardQuantaleStr.{u}) : TarskiSet.{u} :=
  resR G.toQuantaleStr (BottomG G) (BottomG G)

noncomputable def neg (G : GirardQuantaleStr.{u}) (a : TarskiSet.{u}) : TarskiSet.{u} :=
  resR G.toQuantaleStr a (BottomG G)

theorem BottomG_mem {G : GirardQuantaleStr.{u}} (hne : ¬ STRUCT_0.isEmpty G.toOneSorted) :
    BottomG G ∈ G.carrier := mem_of_isElement hne G.absurd_mem

theorem neg_mem {G : GirardQuantaleStr.{u}} (hC : LATTICE3.isCompleteLattice G.toLattStr)
    (a : TarskiSet.{u}) : neg G a ∈ G.carrier := resR_mem hC a (BottomG G)

/-- Mizar `QUANTAL1:def 24`: `Negation G`. -/
noncomputable def Negation (G : GirardQuantaleStr.{u}) : TarskiSet.{u} :=
  (FUNCT_1.sch_Lambda G.carrier (neg G)).choose

theorem def24 {G : GirardQuantaleStr.{u}} (hC : LATTICE3.isCompleteLattice G.toLattStr)
    (hne : ¬ STRUCT_0.isEmpty G.toOneSorted) :
    FUNCT_2.isFunctionOf (Negation G) G.carrier G.carrier ∧
      ∀ a, a ∈ G.carrier → FUNCT_1.apply (Negation G) a = neg G a := by
  have hspec := (FUNCT_1.sch_Lambda G.carrier (neg G)).choose_spec
  refine ⟨⟨⟨hspec.1, ?_⟩, fun _ => hspec.2.1, fun h => (hne h).elim⟩, hspec.2.2⟩
  intro p hp
  obtain ⟨a, b, rfl⟩ := hspec.1.1 p hp
  have ha : a ∈ G.carrier := hspec.2.1 ▸ (RELAT_1.dom_iff _ a).mpr ⟨b, hp⟩
  have hb : b = neg G a := ((FUNCT_1.th1 hspec.1.2).mp hp).2.trans (hspec.2.2 a ha)
  exact ZFMISC_1.th87.mpr ⟨ha, hb ▸ neg_mem hC a⟩

/-- Mizar `QUANTAL1:def 25`–`def 26`: `Bottom u` and `Bottom o`. -/
noncomputable def negUnOp (G : GirardQuantaleStr.{u}) (u : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp u (Negation G)

noncomputable def negBinOp (G : GirardQuantaleStr.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp o (Negation G)

/-- Mizar `QUANTAL1:22`: `Bottom (Bottom a) = a`. -/
theorem th22 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    neg G (neg G a) = a := by
  unfold neg BottomG
  rw [hG.2.2.1 (resR G.toQuantaleStr a G.absurd) (resR_mem hG.2.1.2.2.2.1 a G.absurd)]
  exact (hG.2.2.2 a ha).1

/-- Mizar `QUANTAL1:23`: `a [= b → Bottom b [= Bottom a`. -/
theorem th23 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier)
    (hab : LATTICES.le G.toJoinSemiLattStr a b) :
    LATTICES.le G.toJoinSemiLattStr (neg G b) (neg G a) :=
  (th13 hG.2.1 (BottomG_mem hG.2.1.2.2.2.2.1) ha hb hab).1

/-- Mizar `QUANTAL1:24`: `Bottom (Sup X) = Inf { Bottom a | a ∈ X }`. -/
theorem th24 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G) (X : TarskiSet.{u}) :
    neg G (LATTICE3.Sup X G.toLattStr) =
      LATTICE3.Inf (imgSet G.toLattStr (neg G) X) G.toLattStr := by
  have hQ := hG.2.1
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hsX := LATTICE3.Sup_spec hC X
  have hiI := LATTICE3.Inf_spec hL hC (imgSet G.toLattStr (neg G) X)
  have hnsX := neg_mem hC (LATTICE3.Sup X G.toLattStr)
  refine lat_le_antisymm hL hnsX hiI.1 ?_ ?_
  · refine hiI.2.2 _ hnsX fun q hq hqI => ?_
    obtain ⟨_, a, haG, haX, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
    exact th23 hG haG hsX.1 (hsX.2.1 a haG haX)
  · have hstep : LATTICES.le G.toJoinSemiLattStr (LATTICE3.Sup X G.toLattStr) (neg G (LATTICE3.Inf (imgSet G.toLattStr (neg G) X) G.toLattStr)) := by
      refine hsX.2.2 _ (neg_mem hC _) fun a ha haX => ?_
      have hna_in : neg G a ∈ imgSet G.toLattStr (neg G) X :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨neg_mem hC a, a, ha, haX, rfl⟩
      have h1 := hiI.2.1 (neg G a) (neg_mem hC a) hna_in
      have h2 := th23 hG hiI.1 (neg_mem hC a) h1
      rwa [th22 hG ha] at h2
    have h3 := th23 hG hsX.1 (neg_mem hC _) hstep
    rwa [th22 hG hiI.1] at h3

/-- Mizar `QUANTAL1:25`: `Bottom (Inf X) = Sup { Bottom a | a ∈ X }`. -/
theorem th25 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G) (X : TarskiSet.{u}) :
    neg G (LATTICE3.Inf X G.toLattStr) =
      LATTICE3.Sup (imgSet G.toLattStr (neg G) X) G.toLattStr := by
  have hQ := hG.2.1
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  have hiX := LATTICE3.Inf_spec hL hC X
  have hsI := LATTICE3.Sup_spec hC (imgSet G.toLattStr (neg G) X)
  have hniX := neg_mem hC (LATTICE3.Inf X G.toLattStr)
  refine lat_le_antisymm hL hniX hsI.1 ?_ ?_
  · have hstep : LATTICES.le G.toJoinSemiLattStr (neg G (LATTICE3.Sup (imgSet G.toLattStr (neg G) X) G.toLattStr)) (LATTICE3.Inf X G.toLattStr) := by
      refine hiX.2.2 _ (neg_mem hC _) fun a ha haX => ?_
      have hna_in : neg G a ∈ imgSet G.toLattStr (neg G) X :=
        (AXIOMS.sep_iff _ _ _).mpr ⟨neg_mem hC a, a, ha, haX, rfl⟩
      have h1 := hsI.2.1 (neg G a) (neg_mem hC a) hna_in
      have h2 := th23 hG (neg_mem hC a) hsI.1 h1
      rwa [th22 hG ha] at h2
    have h3 := th23 hG (neg_mem hC _) hiX.1 hstep
    rwa [th22 hG hsI.1] at h3
  · refine hsI.2.2 _ hniX fun q hq hqI => ?_
    obtain ⟨_, a, haG, haX, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
    exact th23 hG hiX.1 haG (hiX.2.1 a haG haX)

/-- Helper: `Inf {a, b} L = a ⊓ b` in a complete lattice. -/
theorem Inf_upair {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) {a b : TarskiSet.{u}}
    (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICE3.Inf (TARSKI.upair a b) L = LATTICES.meet L.toMeetSemiLattStr a b := by
  have hi := LATTICE3.Inf_spec hL hC (TARSKI.upair a b)
  have hm : LATTICES.meet L.toMeetSemiLattStr a b ∈ L.carrier :=
    FUNCT_2.th5 L.hMeet hL.1 (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
  refine lat_le_antisymm hL hi.1 hm ?_ ?_
  · have haI : LATTICES.le L.toJoinSemiLattStr (LATTICE3.Inf (TARSKI.upair a b) L) a :=
      hi.2.1 a ha ((TARSKI.def2 a b a).mpr (Or.inl rfl))
    have hbI : LATTICES.le L.toJoinSemiLattStr (LATTICE3.Inf (TARSKI.upair a b) L) b :=
      hi.2.1 b hb ((TARSKI.def2 a b b).mpr (Or.inr rfl))
    have hma : LATTICES.meet L.toMeetSemiLattStr (LATTICE3.Inf (TARSKI.upair a b) L) a =
        LATTICE3.Inf (TARSKI.upair a b) L := by
      have := hL.2.2.2.2.2.2 _ a hi.1 ha; rwa [haI] at this
    have hmb : LATTICES.meet L.toMeetSemiLattStr (LATTICE3.Inf (TARSKI.upair a b) L) b =
        LATTICE3.Inf (TARSKI.upair a b) L := by
      have := hL.2.2.2.2.2.2 _ b hi.1 hb; rwa [hbI] at this
    have hmab : LATTICES.meet L.toMeetSemiLattStr (LATTICE3.Inf (TARSKI.upair a b) L)
        (LATTICES.meet L.toMeetSemiLattStr a b) = LATTICE3.Inf (TARSKI.upair a b) L := by
      rw [hL.2.2.2.2.2.1 _ a b hi.1 ha hb, hma, hmb]
    change LATTICES.join L.toJoinSemiLattStr (LATTICE3.Inf (TARSKI.upair a b) L) (LATTICES.meet L.toMeetSemiLattStr a b) = LATTICES.meet L.toMeetSemiLattStr a b
    rw [← hmab]; exact hL.2.2.2.1 _ _ hi.1 hm
  · refine hi.2.2 _ hm fun q _ hqU => ?_
    rcases (TARSKI.def2 a b q).mp hqU with hq | hq
    · rw [hq]
      change LATTICES.join L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) a = a
      rw [hL.2.2.2.2.1 a b ha hb]; exact hL.2.2.2.1 b a hb ha
    · rw [hq]; exact hL.2.2.2.1 a b ha hb

/-- Mizar `QUANTAL1:26`: De Morgan laws for `Bottom`. -/
theorem th26 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a b : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) :
    neg G (LATTICES.join G.toJoinSemiLattStr a b) =
      LATTICES.meet G.toMeetSemiLattStr (neg G a) (neg G b) ∧
    neg G (LATTICES.meet G.toMeetSemiLattStr a b) =
      LATTICES.join G.toJoinSemiLattStr (neg G a) (neg G b) := by
  have hC := hG.2.1.2.2.2.1
  have hL := hG.2.1.2.2.2.2
  have himg := imgSet_upair (neg G) (fun x _ => neg_mem hC x) ha hb
  constructor
  · rw [← Sup_upair hL hC ha hb, th24 hG, himg, Inf_upair hL hC (neg_mem hC a) (neg_mem hC b)]
  · rw [← Inf_upair hL hC ha hb, th25 hG, himg, Sup_upair hL hC (neg_mem hC a) (neg_mem hC b)]

/-- Mizar `QUANTAL1:def 27`: `a delta b = Bottom (Bottom a [*] Bottom b)`. -/
noncomputable def delta (G : GirardQuantaleStr.{u}) (a b : TarskiSet.{u}) : TarskiSet.{u} :=
  neg G (qmul G.toQuantaleStr (neg G a) (neg G b))

theorem delta_mem {G : GirardQuantaleStr.{u}} (hC : LATTICE3.isCompleteLattice G.toLattStr)
    (a b : TarskiSet.{u}) : delta G a b ∈ G.carrier := neg_mem hC _

/-- Mizar `QUANTAL1:27`: right distributivity of `[*]` over `Sup` and `delta` over `Inf`. -/
theorem th27 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) (X : TarskiSet.{u}) :
    qmul G.toQuantaleStr a (LATTICE3.Sup X G.toLattStr) =
      LATTICE3.Sup (imgSet G.toLattStr (qmul G.toQuantaleStr a) X) G.toLattStr ∧
    delta G a (LATTICE3.Inf X G.toLattStr) =
      LATTICE3.Inf (imgSet G.toLattStr (delta G a) X) G.toLattStr := by
  have hQ := hG.2.1
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  refine ⟨hQ.2.2.1 a X ha, ?_⟩
  unfold delta
  rw [th25 hG X, hQ.2.2.1 (neg G a) _ (neg_mem hC a), th24 hG]
  congr 1
  apply TARSKI.extensionality; intro z
  unfold imgSet; rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hz, u, _, huI, rfl⟩
    obtain ⟨_, v, _, hvI, rfl⟩ := (AXIOMS.sep_iff _ _ u).mp huI
    obtain ⟨_, c, hcG, hcX, rfl⟩ := (AXIOMS.sep_iff _ _ v).mp hvI
    exact ⟨hz, c, hcG, hcX, rfl⟩
  · rintro ⟨hz, c, hcG, hcX, rfl⟩
    have hnc := neg_mem hC c
    have hmul := qmul_mem G.toQuantaleStr hL.1 (neg_mem hC a) hnc
    refine ⟨hz, qmul G.toQuantaleStr (neg G a) (neg G c), hmul,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hmul, neg G c, hnc,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hnc, c, hcG, hcX, rfl⟩, rfl⟩, rfl⟩

/-- Mizar `QUANTAL1:28`: left distributivity of `[*]` over `Sup` and `delta` over `Inf`. -/
theorem th28 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) (X : TarskiSet.{u}) :
    qmul G.toQuantaleStr (LATTICE3.Sup X G.toLattStr) a =
      LATTICE3.Sup (imgSet G.toLattStr (fun b => qmul G.toQuantaleStr b a) X) G.toLattStr ∧
    delta G (LATTICE3.Inf X G.toLattStr) a =
      LATTICE3.Inf (imgSet G.toLattStr (fun c => delta G c a) X) G.toLattStr := by
  have hQ := hG.2.1
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  refine ⟨hQ.2.1 a X ha, ?_⟩
  unfold delta
  rw [th25 hG X, hQ.2.1 (neg G a) _ (neg_mem hC a), th24 hG]
  congr 1
  apply TARSKI.extensionality; intro z
  unfold imgSet; rw [AXIOMS.sep_iff, AXIOMS.sep_iff]
  constructor
  · rintro ⟨hz, u, _, huI, rfl⟩
    obtain ⟨_, v, _, hvI, rfl⟩ := (AXIOMS.sep_iff _ _ u).mp huI
    obtain ⟨_, c, hcG, hcX, rfl⟩ := (AXIOMS.sep_iff _ _ v).mp hvI
    exact ⟨hz, c, hcG, hcX, rfl⟩
  · rintro ⟨hz, c, hcG, hcX, rfl⟩
    have hnc := neg_mem hC c
    have hmul := qmul_mem G.toQuantaleStr hL.1 hnc (neg_mem hC a)
    refine ⟨hz, qmul G.toQuantaleStr (neg G c) (neg G a), hmul,
      (AXIOMS.sep_iff _ _ _).mpr ⟨hmul, neg G c, hnc,
        (AXIOMS.sep_iff _ _ _).mpr ⟨hnc, c, hcG, hcX, rfl⟩, rfl⟩, rfl⟩

/-- Mizar `QUANTAL1:29`: binary distributivity of `delta` over meet. -/
theorem th29 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a b c : TarskiSet.{u}} (ha : a ∈ G.carrier) (hb : b ∈ G.carrier) (hc : c ∈ G.carrier) :
    delta G a (LATTICES.meet G.toMeetSemiLattStr b c) =
      LATTICES.meet G.toMeetSemiLattStr (delta G a b) (delta G a c) ∧
    delta G (LATTICES.meet G.toMeetSemiLattStr b c) a =
      LATTICES.meet G.toMeetSemiLattStr (delta G b a) (delta G c a) := by
  have hC := hG.2.1.2.2.2.1
  have hL := hG.2.1.2.2.2.2
  rw [← Inf_upair hL hC hb hc]
  constructor
  · rw [(th27 hG ha _).2, imgSet_upair (delta G a) (fun x _ => delta_mem hC a x) hb hc,
      Inf_upair hL hC (delta_mem hC a b) (delta_mem hC a c)]
  · rw [(th28 hG ha _).2, imgSet_upair (fun x => delta G x a) (fun x _ => delta_mem hC x a) hb hc,
      Inf_upair hL hC (delta_mem hC b a) (delta_mem hC c a)]

/-- Mizar `QUANTAL1:30`: monotonicity of `delta`. -/
theorem th30 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a1 b1 a2 b2 : TarskiSet.{u}}
    (ha1 : a1 ∈ G.carrier) (hb1 : b1 ∈ G.carrier) (ha2 : a2 ∈ G.carrier) (hb2 : b2 ∈ G.carrier)
    (h1 : LATTICES.le G.toJoinSemiLattStr a1 b1) (h2 : LATTICES.le G.toJoinSemiLattStr a2 b2) :
    LATTICES.le G.toJoinSemiLattStr (delta G a1 a2) (delta G b1 b2) := by
  have hC := hG.2.1.2.2.2.1
  have hL := hG.2.1.2.2.2.2
  have hm := th9 hG.2.1 (neg_mem hC b1) (neg_mem hC a1) (neg_mem hC b2) (neg_mem hC a2)
    (th23 hG ha1 hb1 h1) (th23 hG ha2 hb2 h2)
  exact th23 hG (qmul_mem G.toQuantaleStr hL.1 (neg_mem hC b1) (neg_mem hC b2))
    (qmul_mem G.toQuantaleStr hL.1 (neg_mem hC a1) (neg_mem hC a2)) hm

/-- Mizar `QUANTAL1:31`: associativity of `delta`. -/
theorem th31 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a b c : TarskiSet.{u}} (_ha : a ∈ G.carrier) (_hb : b ∈ G.carrier) (_hc : c ∈ G.carrier) :
    delta G (delta G a b) c = delta G a (delta G b c) := by
  have hC := hG.2.1.2.2.2.1
  have hL := hG.2.1.2.2.2.2
  have hAss := hG.2.1.1
  unfold delta
  rw [th22 hG (qmul_mem G.toQuantaleStr hL.1 (neg_mem hC a) (neg_mem hC b)),
      th22 hG (qmul_mem G.toQuantaleStr hL.1 (neg_mem hC b) (neg_mem hC c))]
  have heq : qmul G.toQuantaleStr (qmul G.toQuantaleStr (neg G a) (neg G b)) (neg G c) =
      qmul G.toQuantaleStr (neg G a) (qmul G.toQuantaleStr (neg G b) (neg G c)) :=
    qmul_assoc hAss hL.1 (neg_mem hC a) (neg_mem hC b) (neg_mem hC c)
  rw [heq]

/-- Mizar `QUANTAL1:32`: `Top G` is the multiplicative identity in a Girard quantale. -/
theorem th32 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    qmul G.toQuantaleStr a (TopG G) = a ∧ qmul G.toQuantaleStr (TopG G) a = a := by
  have h19 := th19 hG.2.1 (BottomG_mem hG.2.1.2.2.2.2.1) hG.2.2.2
  exact ⟨(h19.2.1 a ha).2, (h19.2.1 a ha).1⟩

/-- Mizar `QUANTAL1:33`: `Bottom G` is the identity for `delta`. -/
theorem th33 {G : GirardQuantaleStr.{u}} (hG : isGirardQuantale G)
    {a : TarskiSet.{u}} (ha : a ∈ G.carrier) :
    delta G a (BottomG G) = a ∧ delta G (BottomG G) a = a := by
  have hC := hG.2.1.2.2.2.1
  have hnegB : neg G (BottomG G) = TopG G := rfl
  unfold delta
  rw [hnegB, (th32 hG (neg_mem hC a)).1, (th32 hG (neg_mem hC a)).2, th22 hG ha]
  exact ⟨rfl, rfl⟩

/-- Mizar `QUANTAL1:34`: the image of a monotone, idempotent, `\/`-distributive `UnOp`
on a quantale carries a complete lattice with `Sup X = j (Sup_Q X)`. -/
theorem th34 {Q : QuantaleStr.{u}} (hQ : isQuantale Q) {j : TarskiSet.{u}}
    (hj : FUNCT_2.isFunctionOf j Q.carrier Q.carrier)
    (hmon : isMonotoneOp Q.toLattStr j) (hid : isIdempotent j)
    (hdist : isJoinDistributiveOp Q.toLattStr j) :
    ∃ L : LATTICES.LattStr.{u}, LATTICES.isLattice L ∧ LATTICE3.isCompleteLattice L ∧
      L.carrier = RELAT_1.rng j ∧
      ∀ X, X ⊆ L.carrier → LATTICE3.Sup X L = FUNCT_1.apply j (LATTICE3.Sup X Q.toLattStr) := by
  have hC := hQ.2.2.2.1
  have hL := hQ.2.2.2.2
  let D := RELAT_1.rng j
  have hDsub : D ⊆ Q.carrier := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hj.1.1.2).mp hy
    exact FUNCT_2.th5 hj hL.1 (hj.2.1 hL.1 ▸ hx)
  have hDne : D ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨q0, hq0⟩ := XBOOLE_0.th7 hL.1
    have hmem : FUNCT_1.apply j q0 ∈ D := (FUNCT_1.def3 hj.1.1.2).mpr ⟨q0, hj.2.1 hL.1 ▸ hq0, rfl⟩
    intro h; rw [h] at hmem; exact not_mem_empty _ hmem
  have hfix : ∀ a, a ∈ D → FUNCT_1.apply j a = a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 hj.1.1.2).mp ha
    exact lm1 hL.1 hj hid (hj.2.1 hL.1 ▸ hx)
  let hlam := FUNCT_1.sch_Lambda (ZFMISC_1.bool D) (fun X => FUNCT_1.apply j (LATTICE3.Sup X Q.toLattStr))
  let f := hlam.choose
  have hf_fn : FUNCT_1.isFunction f := hlam.choose_spec.1
  have hf_dom : RELAT_1.dom f = ZFMISC_1.bool D := hlam.choose_spec.2.1
  have hf_app : ∀ X, X ∈ ZFMISC_1.bool D → FUNCT_1.apply f X = FUNCT_1.apply j (LATTICE3.Sup X Q.toLattStr) :=
    hlam.choose_spec.2.2
  have hf_of : FUNCT_2.isFunctionOf f (ZFMISC_1.bool D) D := by
    refine ⟨⟨hf_fn, ?_⟩, fun _ => hf_dom, fun h => (hDne h).elim⟩
    intro p hp
    obtain ⟨X, y, rfl⟩ := hf_fn.1 p hp
    have hX : X ∈ ZFMISC_1.bool D := hf_dom ▸ (RELAT_1.dom_iff f X).mpr ⟨y, hp⟩
    have hy : y = FUNCT_1.apply j (LATTICE3.Sup X Q.toLattStr) :=
      ((FUNCT_1.th1 hf_fn.2).mp hp).2.trans (hf_app X hX)
    have hsX := (LATTICE3.Sup_spec hC X).1
    refine ZFMISC_1.th87.mpr ⟨hX, hy ▸ (FUNCT_1.def3 hj.1.1.2).mpr ⟨_, hj.2.1 hL.1 ▸ hsX, rfl⟩⟩
  have hunit : ∀ a, a ∈ D → FUNCT_1.apply f (TARSKI.singleton a) = a := by
    intro a ha
    have hsing : TARSKI.singleton a ∈ ZFMISC_1.bool D :=
      (ZFMISC_1.def1 D _).mpr fun w hw => (TARSKI.def1 a w).mp hw ▸ ha
    rw [hf_app _ hsing]
    have hs : LATTICE3.Sup (TARSKI.singleton a) Q.toLattStr = a := by
      have haQ := hDsub a ha
      have hspec := LATTICE3.Sup_spec hC (TARSKI.singleton a)
      exact lat_le_antisymm hL hspec.1 haQ
        (hspec.2.2 a haQ fun q _ hq => by rw [(TARSKI.def1 a q).mp hq]; exact lat_le_refl hL haQ)
        (hspec.2.1 a haQ ((TARSKI.def1 a a).mpr rfl))
    rw [hs, hfix a ha]
  have hmult : ∀ X, X ⊆ ZFMISC_1.bool D →
      FUNCT_1.apply f (RELAT_1.image f X) = FUNCT_1.apply f (TARSKI.union X) := by
    intro X hX
    have himg_mem : RELAT_1.image f X ∈ ZFMISC_1.bool D := by
      refine (ZFMISC_1.def1 D _).mpr fun y hy => ?_
      obtain ⟨Y, hYp, _⟩ := (RELAT_1.def13 f X y).mp hy
      exact (ZFMISC_1.th87.mp (hf_of.1.2 _ hYp)).2
    have hunion_mem : TARSKI.union X ∈ ZFMISC_1.bool D := by
      refine (ZFMISC_1.def1 D _).mpr fun y hy => ?_
      obtain ⟨Y, hyY, hYX⟩ := (TARSKI.def4 X y).mp hy
      exact (ZFMISC_1.def1 D Y).mp (hX Y hYX) y hyY
    rw [hf_app _ himg_mem, hf_app _ hunion_mem]
    have hpres := (th10 hL hC hj hmon).mp hdist
    have hsub_img : RELAT_1.image f X ⊆ Q.carrier := fun y hy => hDsub y ((ZFMISC_1.def1 D _).mp himg_mem y hy)
    have hsub_uni : TARSKI.union X ⊆ Q.carrier := fun y hy => hDsub y ((ZFMISC_1.def1 D _).mp hunion_mem y hy)
    have hs1 := LATTICE3.Sup_spec hC (RELAT_1.image f X)
    have hs2 := LATTICE3.Sup_spec hC (TARSKI.union X)
    have hj1 : FUNCT_1.apply j (LATTICE3.Sup (RELAT_1.image f X) Q.toLattStr) ∈ Q.carrier := FUNCT_2.th5 hj hL.1 hs1.1
    have hj2 : FUNCT_1.apply j (LATTICE3.Sup (TARSKI.union X) Q.toLattStr) ∈ Q.carrier := FUNCT_2.th5 hj hL.1 hs2.1
    refine lat_le_antisymm hL hj1 hj2 ?_ ?_
    · rw [hpres _ hsub_img]
      refine (LATTICE3.Sup_spec hC _).2.2 _ hj2 fun q hq hqI => ?_
      obtain ⟨_, a, haQ, haIm, rfl⟩ := (AXIOMS.sep_iff _ _ q).mp hqI
      obtain ⟨Y, hYp, hYX⟩ := (RELAT_1.def13 f X a).mp haIm
      have hYD : Y ∈ ZFMISC_1.bool D := hX Y hYX
      have ha_eq : a = FUNCT_1.apply j (LATTICE3.Sup Y Q.toLattStr) :=
        ((FUNCT_1.th1 hf_fn.2).mp hYp).2.trans (hf_app Y hYD)
      have hsY := LATTICE3.Sup_spec hC Y
      have hYle : LATTICES.le Q.toJoinSemiLattStr (LATTICE3.Sup Y Q.toLattStr) (LATTICE3.Sup (TARSKI.union X) Q.toLattStr) :=
        hsY.2.2 _ hs2.1 fun b hb hbY => hs2.2.1 b hb ((TARSKI.def4 X b).mpr ⟨Y, hbY, hYX⟩)
      rw [ha_eq, lm1 hL.1 hj hid hsY.1]
      exact hmon _ _ hsY.1 hs2.1 hYle
    · refine hmon _ _ hs2.1 hs1.1 (hs2.2.2 _ hs1.1 fun b hb hbU => ?_)
      obtain ⟨Y, hbY, hYX⟩ := (TARSKI.def4 X b).mp hbU
      have hYD : Y ∈ ZFMISC_1.bool D := hX Y hYX
      have hbD : b ∈ D := (ZFMISC_1.def1 D Y).mp hYD b hbY
      have hsY := LATTICE3.Sup_spec hC Y
      have h1 : LATTICES.le Q.toJoinSemiLattStr b (FUNCT_1.apply j (LATTICE3.Sup Y Q.toLattStr)) := by
        rw [← hfix b hbD]
        exact hmon b _ hb hsY.1 (hsY.2.1 b hb hbY)
      have hfY_mem : FUNCT_1.apply f Y ∈ RELAT_1.image f X :=
        (RELAT_1.def13 f X _).mpr ⟨Y, (FUNCT_1.th1 hf_fn.2).mpr ⟨hf_dom.symm ▸ hYD, rfl⟩, hYX⟩
      have h2 : LATTICES.le Q.toJoinSemiLattStr (FUNCT_1.apply j (LATTICE3.Sup Y Q.toLattStr)) (LATTICE3.Sup (RELAT_1.image f X) Q.toLattStr) := by
        rw [← hf_app Y hYD]
        exact hs1.2.1 _ (hsub_img _ hfY_mem) hfY_mem
      exact lat_le_trans hL hb (FUNCT_2.th5 hj hL.1 hsY.1) hs1.1 h1 h2
  obtain ⟨L, hLL, hLC, hLcarr, hLsup⟩ := LATTICE3.th55 hDne hf_of hunit hmult
  refine ⟨L, hLL, hLC, hLcarr, fun X hX => ?_⟩
  have hXD : X ⊆ D := hLcarr ▸ hX
  rw [hLsup X hXD, hf_app X ((ZFMISC_1.def1 D X).mpr hXD)]

end QUANTAL1
