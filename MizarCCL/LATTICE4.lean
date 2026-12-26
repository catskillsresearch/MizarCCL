module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.FINSUB_1
public import MizarCCL.FUNCOP_1
public import MizarCCL.STRUCT_0
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE2
public import MizarCCL.FILTER_0
public import MizarCCL.SETWISEO
public import MizarCCL.WELLORD1
public import MizarCCL.ORDERS_1
public import MizarCCL.FILTER_1

@[expose] public section

/-!
# LATTICE4 — Homomorphisms of Lattices, Subfields of Boolean Lattices

Standalone Lean 4 translation of vendor/mml/lattice4.miz (Grzegorz Bancerek, 1990).

Translates all 43 theorems (th1–th43), all 12 definitions (isHomomorphism/Def1,
areIsomorphic_iff/Def2, preservesImplication/Def3, preservesTop/Def4,
preservesBottom/Def5, preservesComplement/Def6, isClosedSubset, FinJoinId/Def7,
FinMeetId/Def8, isField/Def9, fieldBy/Def10, SetImp/Def11, compMap/Def12),
lm1–lm2, and all cluster registrations.
-/

namespace LATTICE4

open TARSKI XBOOLE_0 XBOOLE_1

/-! ## Internal Helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem singleton_iff {x y : TarskiSet.{u}} : x ∈ TARSKI.singleton y ↔ x = y :=
  TARSKI.def1 y x

private theorem set_eq {A B : TarskiSet.{u}} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  XBOOLE_0.def10.mpr ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

noncomputable def sep (X : TarskiSet.{u}) (P : TarskiSet.{u} → Prop) : TarskiSet.{u} :=
  Classical.choose (XBOOLE_0.sch_separation X P)

theorem mem_sep_iff {X : TarskiSet.{u}} {P : TarskiSet.{u} → Prop} {x : TarskiSet.{u}} :
    x ∈ sep X P ↔ x ∈ X ∧ P x :=
  Classical.choose_spec (XBOOLE_0.sch_separation X P) x

theorem ne_empty_of_isLattice {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    L.carrier ≠ (∅ : TarskiSet.{u}) :=
  LATTICE2.ne_empty_of_not_isEmpty hL.1

private theorem mem_of_isElement {X x : TarskiSet.{u}} (hne : X ≠ (∅ : TarskiSet.{u}))
    (hx : SUBSET_1.isElement x X) : x ∈ X :=
  SUBSET_1.isElement_mem (fun he => hne (XBOOLE_0.empty_eq he)) hx

private theorem join_mem {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.join L.toJoinSemiLattStr a b ∈ L.carrier :=
  FUNCT_2.th5 L.hJoin (ne_empty_of_isLattice hL) (ZFMISC_1.th87.mpr ⟨ha, hb⟩)

private theorem meet_mem {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr a b ∈ L.carrier :=
  FUNCT_2.th5 L.hMeet (ne_empty_of_isLattice hL) (ZFMISC_1.th87.mpr ⟨ha, hb⟩)


private theorem le_refl {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a : TarskiSet.{u}} (ha : a ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr a a :=
  LATTICES.le_refl hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 ha

private theorem le_join_left {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr a (LATTICES.join L.toJoinSemiLattStr a b) :=
  LATTICES.th5 hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.1 hL.2.2.2.2.1 ha hb

private theorem le_meet_left {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a b) a :=
  LATTICES.th6 hL.2.2.2.1 hL.2.2.2.2.1 ha hb

private theorem join_le_of {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier) (hc : c ∈ L.carrier)
    (hac : LATTICES.le L.toJoinSemiLattStr a c) (hbc : LATTICES.le L.toJoinSemiLattStr b c) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b) c := by
  change LATTICES.join L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a b) c = c
  rw [← hL.2.2.1 a b c ha hb hc, hbc, hac]

private theorem le_meet_of {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {c a b : TarskiSet.{u}} (hc : c ∈ L.carrier) (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hca : LATTICES.le L.toJoinSemiLattStr c a) (hcb : LATTICES.le L.toJoinSemiLattStr c b) :
    LATTICES.le L.toJoinSemiLattStr c (LATTICES.meet L.toMeetSemiLattStr a b) := by
  have hm1 : LATTICES.meet L.toMeetSemiLattStr c a = c :=
    (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hc ha).mp hca
  have hm2 : LATTICES.meet L.toMeetSemiLattStr c b = c :=
    (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hc hb).mp hcb
  refine (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hc (meet_mem hL ha hb)).mpr ?_
  rw [hL.2.2.2.2.2.1 c a b hc ha hb, hm1, hm2]

private theorem meet_le_meet {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c d : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hc : c ∈ L.carrier) (hd : d ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hcd : LATTICES.le L.toJoinSemiLattStr c d) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr a c)
      (LATTICES.meet L.toMeetSemiLattStr b d) := by
  have h1 := LATTICES.th9 hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1 ha hb hc hab
  have h2 := LATTICES.th9 hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.2.1 hc hd hb hcd
  rw [hL.2.2.2.2.1 c b hc hb, hL.2.2.2.2.1 d b hd hb] at h2
  exact LATTICES.th7 hL.2.2.1 (meet_mem hL ha hc) (meet_mem hL hb hc) (meet_mem hL hb hd) h1 h2

theorem id_isFunctionOf (X : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (RELAT_1.id X) X X := by
  have hidSub : RELAT_1.id X ⊆ ZFMISC_1.product X X := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation X) p hp
    have hab := (RELAT_1.def10 X a b).mp hp
    exact ZFMISC_1.th87.mpr ⟨hab.1, hab.2 ▸ hab.1⟩
  have hidFun : FUNCT_1.isFunction (RELAT_1.id X) :=
    ⟨RELAT_1.id_isRelation _, fun _ _ _ h1 h2 =>
      ((RELAT_1.def10 _ _ _).mp h1).2.symm.trans ((RELAT_1.def10 _ _ _).mp h2).2⟩
  refine ⟨⟨hidFun, hidSub⟩, fun _ => RELAT_1.th45.1, fun h0 => ?_⟩
  rw [h0]; exact set_eq fun p => ⟨fun hp => by
    obtain ⟨a, b, rfl⟩ := (RELAT_1.id_isRelation ∅) p hp
    exact False.elim (not_mem_empty a ((RELAT_1.def10 ∅ a b).mp hp).1),
    fun hp => False.elim (not_mem_empty p hp)⟩

private theorem join_idemp_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isIdempotent L.L_join L.carrier := fun _ ha =>
  LATTICES.join_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 (mem_of_isElement (ne_empty_of_isLattice hL) ha)

private theorem join_comm_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isCommutative L.L_join L.carrier := fun a b ha hb =>
  hL.2.1 a b (mem_of_isElement (ne_empty_of_isLattice hL) ha)
    (mem_of_isElement (ne_empty_of_isLattice hL) hb)

private theorem join_assoc_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isAssociative L.L_join L.carrier := fun a b c ha hb hc =>
  hL.2.2.1 a b c (mem_of_isElement (ne_empty_of_isLattice hL) ha)
    (mem_of_isElement (ne_empty_of_isLattice hL) hb)
    (mem_of_isElement (ne_empty_of_isLattice hL) hc)

private theorem meet_idemp_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isIdempotent L.L_meet L.carrier := fun _ ha =>
  LATTICES.meet_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 (mem_of_isElement (ne_empty_of_isLattice hL) ha)

private theorem meet_comm_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isCommutative L.L_meet L.carrier := fun a b ha hb =>
  hL.2.2.2.2.1 a b (mem_of_isElement (ne_empty_of_isLattice hL) ha)
    (mem_of_isElement (ne_empty_of_isLattice hL) hb)

private theorem meet_assoc_binop {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    BINOP_1.isAssociative L.L_meet L.carrier := fun a b c ha hb hc =>
  hL.2.2.2.2.2.1 a b c (mem_of_isElement (ne_empty_of_isLattice hL) ha)
    (mem_of_isElement (ne_empty_of_isLattice hL) hb)
    (mem_of_isElement (ne_empty_of_isLattice hL) hc)

private theorem join_havingAUnity {L : LATTICES.LattStr.{u}}
    (hL : LATTICES.isLattice L) (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    SETWISEO.isHavingAUnity L.L_join L.carrier := by
  have hne := ne_empty_of_isLattice hL
  have hbot : LATTICES.Bottom L.toMeetSemiLattStr ∈ L.carrier := (LATTICES.Bottom_spec h0).1
  refine ⟨LATTICES.Bottom L.toMeetSemiLattStr, SUBSET_1.isElement_of hbot, ?_⟩
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact LATTICES.th16 hL h0 (mem_of_isElement hne ha)
  · have ha' := mem_of_isElement hne ha
    exact (hL.2.1 a _ ha' hbot).trans (LATTICES.th16 hL h0 ha')

private theorem join_unity_eq_Bottom {L : LATTICES.LattStr.{u}}
    (hL : LATTICES.isLattice L) (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    SETWISEO.unity L.L_join L.carrier = LATTICES.Bottom L.toMeetSemiLattStr := by
  have hne := ne_empty_of_isLattice hL
  have hu := join_havingAUnity hL h0
  have hbot : LATTICES.Bottom L.toMeetSemiLattStr ∈ L.carrier := (LATTICES.Bottom_spec h0).1
  have huMem : SETWISEO.unity L.L_join L.carrier ∈ L.carrier :=
    mem_of_isElement hne (SETWISEO.unity_isElement hu)
  have h1 := (SETWISEO.unity_spec hu).1 _ (SUBSET_1.isElement_of hbot)
  have h2 : LATTICES.join L.toJoinSemiLattStr (LATTICES.Bottom L.toMeetSemiLattStr)
      (SETWISEO.unity L.L_join L.carrier) = SETWISEO.unity L.L_join L.carrier :=
    LATTICES.th16 hL h0 huMem
  exact h2.symm.trans ((hL.2.1 _ _ hbot huMem).trans h1)

private theorem meet_havingAUnity {L : LATTICES.LattStr.{u}}
    (hL : LATTICES.isLattice L) (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    SETWISEO.isHavingAUnity L.L_meet L.carrier := by
  have hne := ne_empty_of_isLattice hL
  have htop : LATTICES.Top L.toJoinSemiLattStr ∈ L.carrier := (LATTICES.Top_spec h1).1
  refine ⟨LATTICES.Top L.toJoinSemiLattStr, SUBSET_1.isElement_of htop, ?_⟩
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have ha' := mem_of_isElement hne ha
    have hm : LATTICES.meet L.toMeetSemiLattStr a (LATTICES.Top L.toJoinSemiLattStr) = a :=
      (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 ha' htop).mp (LATTICES.th19 h1 ha')
    exact (hL.2.2.2.2.1 _ _ htop ha').trans hm
  · have ha' := mem_of_isElement hne ha
    exact (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 ha' htop).mp (LATTICES.th19 h1 ha')

private theorem meet_unity_eq_Top {L : LATTICES.LattStr.{u}}
    (hL : LATTICES.isLattice L) (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    SETWISEO.unity L.L_meet L.carrier = LATTICES.Top L.toJoinSemiLattStr := by
  have hne := ne_empty_of_isLattice hL
  have hu := meet_havingAUnity hL h1
  have htop : LATTICES.Top L.toJoinSemiLattStr ∈ L.carrier := (LATTICES.Top_spec h1).1
  have huMem : SETWISEO.unity L.L_meet L.carrier ∈ L.carrier :=
    mem_of_isElement hne (SETWISEO.unity_isElement hu)
  have hA := (SETWISEO.unity_spec hu).1 _ (SUBSET_1.isElement_of htop)
  have hB : LATTICES.meet L.toMeetSemiLattStr (SETWISEO.unity L.L_meet L.carrier)
      (LATTICES.Top L.toJoinSemiLattStr) = SETWISEO.unity L.L_meet L.carrier :=
    (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 huMem htop).mp (LATTICES.th19 h1 huMem)
  exact hB.symm.trans hA

theorem singleton_mem_Fin {X x : TarskiSet.{u}} (hx : x ∈ X) :
    TARSKI.singleton x ∈ FINSUB_1.Fin X :=
  (FINSUB_1.def5 X _).mpr ⟨fun _ hy => singleton_iff.mp hy ▸ hx, FINSET_1.singleton_isFinite x⟩

theorem union_mem_Fin {X B1 B2 : TarskiSet.{u}}
    (h1 : B1 ∈ FINSUB_1.Fin X) (h2 : B2 ∈ FINSUB_1.Fin X) :
    B1 ∪ B2 ∈ FINSUB_1.Fin X :=
  (FINSUB_1.def5 X _).mpr
    ⟨XBOOLE_1.th8 ((FINSUB_1.def5 X B1).mp h1).1 ((FINSUB_1.def5 X B2).mp h2).1,
     FINSET_1.union_isFinite ((FINSUB_1.def5 X B1).mp h1).2 ((FINSUB_1.def5 X B2).mp h2).2⟩

theorem empty_mem_Fin (X : TarskiSet.{u}) :
    (∅ : TarskiSet.{u}) ∈ FINSUB_1.Fin X :=
  (FINSUB_1.def5 X ∅).mpr ⟨XBOOLE_1.th2, FINSET_1.empty_isFinite⟩

private theorem mem_of_Fin {X B x : TarskiSet.{u}} (hB : B ∈ FINSUB_1.Fin X) (hx : x ∈ B) :
    x ∈ X :=
  ((FINSUB_1.def5 X B).mp hB).1 x hx

private theorem finMeet_congr {L : LATTICES.LattStr.{u}} {X B1 B2 f : TarskiSet.{u}}
    (hne : L.carrier ≠ (∅ : TarskiSet.{u}))
    (h1 : B1 ∈ FINSUB_1.Fin X) (h2 : B2 ∈ FINSUB_1.Fin X) (heq : B1 = B2) :
    LATTICE2.FinMeet L hne h1 f = LATTICE2.FinMeet L hne h2 f := by
  subst heq; rfl

private theorem join_le_join {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {a b c d : TarskiSet.{u}} (ha : a ∈ L.carrier) (hb : b ∈ L.carrier)
    (hc : c ∈ L.carrier) (hd : d ∈ L.carrier)
    (hab : LATTICES.le L.toJoinSemiLattStr a b) (hcd : LATTICES.le L.toJoinSemiLattStr c d) :
    LATTICES.le L.toJoinSemiLattStr (LATTICES.join L.toJoinSemiLattStr a c)
      (LATTICES.join L.toJoinSemiLattStr b d) :=
  FILTER_0.th4 hL.1 hL.2.1 hL.2.2.1 ha hb hc hd hab hcd

/-! ## Preliminaries (Th1–Th3, Cluster <.L.) -> prime) -/

/-- LATTICE4:1 (unlabeled): Zorn Lemma for non-empty c=-linear chains. -/
theorem th1 {X : TarskiSet.{u}} (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hchain : ∀ Z, Z ≠ (∅ : TarskiSet.{u}) → Z ⊆ X → ORDINAL1.isCLinear Z →
      ∃ Y, Y ∈ X ∧ ∀ X1, X1 ∈ Z → X1 ⊆ Y) :
    ∃ Y, Y ∈ X ∧ ∀ Z, Z ∈ X → Z ≠ Y → ¬ Y ⊆ Z := by
  refine ORDERS_1.th65 hXne fun Z hZX hlin => ?_
  by_cases hZ : Z = (∅ : TarskiSet.{u})
  · obtain ⟨Y, hY⟩ := XBOOLE_0.th7 hXne
    exact ⟨Y, hY, fun X1 hX1 => False.elim (not_mem_empty X1 (hZ ▸ hX1))⟩
  · exact hchain Z hZ hZX hlin

/-- Cluster registration: <.L.) (the top filter L.carrier) is prime. -/
theorem topFilter_isPrime {L : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L) :
    FILTER_0.isPrime L (FILTER_0.topFilter L) := by
  intro p _ hp _
  exact ⟨fun _ => Or.inl hp, fun _ => join_mem _hL hp ‹_›⟩

/-- LATTICE4:2 (unlabeled): F ⊆ <.F ∪ H.) ∧ H ⊆ <.F ∪ H.). -/
theorem th2 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F H : TarskiSet.{u}} (hF : FILTER_0.isFilter L F) (hH : FILTER_0.isFilter L H) :
    F ⊆ FILTER_0.filterGen L (F ∪ H) ∧ H ⊆ FILTER_0.filterGen L (F ∪ H) := by
  have hSub : F ∪ H ⊆ L.carrier := XBOOLE_1.th8 hF.1 hH.1
  have hne : F ∪ H ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hF.2.1
    exact not_mem_empty x (h0 ▸ (XBOOLE_0.def3 F H x).mpr (Or.inl hx))
  have hGen : F ∪ H ⊆ FILTER_0.filterGen L (F ∪ H) :=
    (FILTER_0.def4 hL hSub hne).2.1
  exact ⟨XBOOLE_1.th1 XBOOLE_1.th7 hGen,
    XBOOLE_1.th1 (fun x hx => (XBOOLE_0.def3 F H x).mpr (Or.inr hx)) hGen⟩

/-- LATTICE4:3 (unlabeled): For a distributive lattice L, p ∈ <.<.q.) ∪ F.) implies
    ∃ r ∈ F, q /\ r ⊑ p. -/
theorem th3 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (_hD : LATTICES.isDistributive L) {F p q : TarskiSet.{u}}
    (hF : FILTER_0.isFilter L F) (hq : q ∈ L.carrier)
    (hp : p ∈ FILTER_0.filterGen L (FILTER_0.principalFilter L q ∪ F)) :
    ∃ r, r ∈ F ∧ LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr q r) p := by
  let G := sep L.carrier (fun x =>
    ∃ r, r ∈ F ∧ LATTICES.le L.toJoinSemiLattStr (LATTICES.meet L.toMeetSemiLattStr q r) x)
  have hGsub : G ⊆ L.carrier := fun _ hx => (mem_sep_iff.mp hx).1
  obtain ⟨r0, hr0⟩ := XBOOLE_0.th7 hF.2.1
  have hGne : G ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hqG : q ∈ G := mem_sep_iff.mpr ⟨hq, r0, hr0, le_meet_left hL hq (hF.1 r0 hr0)⟩
    exact not_mem_empty q (h0 ▸ hqG)
  have hGfilt : FILTER_0.isFilter L G := by
    refine (FILTER_0.th8 hL hGsub hGne).mpr fun a b ha hb => ⟨?_, ?_⟩
    · rintro ⟨haG, hbG⟩
      obtain ⟨_, r1, hr1, hle1⟩ := mem_sep_iff.mp haG
      obtain ⟨_, r2, hr2, hle2⟩ := mem_sep_iff.mp hbG
      have hr12 : LATTICES.meet L.toMeetSemiLattStr r1 r2 ∈ F :=
        ((FILTER_0.th8 hL hF.1 hF.2.1).mp hF r1 r2 (hF.1 r1 hr1) (hF.1 r2 hr2)).1 ⟨hr1, hr2⟩
      have hr1L := hF.1 r1 hr1; have hr2L := hF.1 r2 hr2
      have hqr1L := meet_mem hL hq hr1L; have hqr2L := meet_mem hL hq hr2L
      have hqr12L := meet_mem hL hq (meet_mem hL hr1L hr2L)
      have h1 : LATTICES.le L.toJoinSemiLattStr
          (LATTICES.meet L.toMeetSemiLattStr q (LATTICES.meet L.toMeetSemiLattStr r1 r2))
          (LATTICES.meet L.toMeetSemiLattStr q r1) :=
        meet_le_meet hL hq hq (meet_mem hL hr1L hr2L) hr1L (le_refl hL hq) (le_meet_left hL hr1L hr2L)
      have h2 : LATTICES.le L.toJoinSemiLattStr
          (LATTICES.meet L.toMeetSemiLattStr q (LATTICES.meet L.toMeetSemiLattStr r1 r2))
          (LATTICES.meet L.toMeetSemiLattStr q r2) :=
        meet_le_meet hL hq hq (meet_mem hL hr1L hr2L) hr2L (le_refl hL hq)
          (by rw [hL.2.2.2.2.1 r1 r2 hr1L hr2L]; exact le_meet_left hL hr2L hr1L)
      refine mem_sep_iff.mpr ⟨meet_mem hL ha hb, LATTICES.meet L.toMeetSemiLattStr r1 r2, hr12, ?_⟩
      exact le_meet_of hL hqr12L ha hb
        (LATTICES.th7 hL.2.2.1 hqr12L hqr1L ha h1 hle1)
        (LATTICES.th7 hL.2.2.1 hqr12L hqr2L hb h2 hle2)
    · intro habG
      obtain ⟨_, r, hr, hle⟩ := mem_sep_iff.mp habG
      have hrL := hF.1 r hr; have hqrL := meet_mem hL hq hrL
      exact ⟨mem_sep_iff.mpr ⟨ha, r, hr, LATTICES.th7 hL.2.2.1 hqrL (meet_mem hL ha hb) ha hle (le_meet_left hL ha hb)⟩,
             mem_sep_iff.mpr ⟨hb, r, hr, LATTICES.th7 hL.2.2.1 hqrL (meet_mem hL ha hb) hb hle
               (by rw [hL.2.2.2.2.1 a b ha hb]; exact le_meet_left hL hb ha)⟩⟩
  have hUF : FILTER_0.principalFilter L q ∪ F ⊆ G := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ x).mp hx with hxq | hxF
    · have hxL : x ∈ L.carrier := FILTER_0.principalFilter_subset L q x hxq
      have hqx : LATTICES.le L.toJoinSemiLattStr q x := (FILTER_0.th15 hxL).mp hxq
      refine mem_sep_iff.mpr ⟨hxL, r0, hr0, ?_⟩
      exact LATTICES.th7 hL.2.2.1 (meet_mem hL hq (hF.1 r0 hr0)) hq hxL
        (le_meet_left hL hq (hF.1 r0 hr0)) hqx
    · have hxL : x ∈ L.carrier := hF.1 x hxF
      refine mem_sep_iff.mpr ⟨hxL, x, hxF, ?_⟩
      rw [hL.2.2.2.2.1 q x hq hxL]; exact le_meet_left hL hxL hq
  have hSubL : FILTER_0.principalFilter L q ∪ F ⊆ L.carrier :=
    XBOOLE_1.th8 (FILTER_0.principalFilter_subset L q) hF.1
  have hneUF : FILTER_0.principalFilter L q ∪ F ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty r0 (h0 ▸ (XBOOLE_0.def3 _ _ r0).mpr (Or.inr hr0))
  have hGenSub : FILTER_0.filterGen L (FILTER_0.principalFilter L q ∪ F) ⊆ G :=
    (FILTER_0.def4 hL hSubL hneUF).2.2 G hGfilt hUF
  exact (mem_sep_iff.mp (hGenSub p hp)).2

/-! ## Lattice Homomorphisms & Isomorphisms (Def1–Def6, Th4–Th6) -/

/-- LATTICE4:def 1 (Def1): Homomorphism of L1, L2. -/
def isHomomorphism (L1 L2 : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f L1.carrier L2.carrier ∧
  ∀ a b, a ∈ L1.carrier → b ∈ L1.carrier →
    FUNCT_1.apply f (LATTICES.join L1.toJoinSemiLattStr a b) =
      LATTICES.join L2.toJoinSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b) ∧
    FUNCT_1.apply f (LATTICES.meet L1.toMeetSemiLattStr a b) =
      LATTICES.meet L2.toMeetSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b)

/-- LATTICE4:4 (Th4): A homomorphism preserves ⊑. -/
theorem th4 {L1 L2 : LATTICES.LattStr.{u}} {f a1 b1 : TarskiSet.{u}}
    (hf : isHomomorphism L1 L2 f) (ha : a1 ∈ L1.carrier) (hb : b1 ∈ L1.carrier)
    (hle : LATTICES.le L1.toJoinSemiLattStr a1 b1) :
    LATTICES.le L2.toJoinSemiLattStr (FUNCT_1.apply f a1) (FUNCT_1.apply f b1) := by
  change LATTICES.join L2.toJoinSemiLattStr (FUNCT_1.apply f a1) (FUNCT_1.apply f b1) = FUNCT_1.apply f b1
  rw [← (hf.2 a1 b1 ha hb).1, hle]

/-- LATTICE4:5 (Th5): A one-to-one homomorphism reflects and preserves ⊑. -/
theorem th5 {L1 L2 : LATTICES.LattStr.{u}} (hL1 : LATTICES.isLattice L1)
    (hL2 : LATTICES.isLattice L2) {f a1 b1 : TarskiSet.{u}}
    (hf : isHomomorphism L1 L2 f) (hinj : FUNCT_1.isOneToOne f)
    (ha : a1 ∈ L1.carrier) (hb : b1 ∈ L1.carrier) :
    LATTICES.le L1.toJoinSemiLattStr a1 b1 ↔
      LATTICES.le L2.toJoinSemiLattStr (FUNCT_1.apply f a1) (FUNCT_1.apply f b1) := by
  refine ⟨th4 hf ha hb, fun hle => ?_⟩
  have hdom : RELAT_1.dom f = L1.carrier := hf.1.2.1 (ne_empty_of_isLattice hL2)
  have hEq : FUNCT_1.apply f (LATTICES.join L1.toJoinSemiLattStr a1 b1) = FUNCT_1.apply f b1 :=
    ((hf.2 a1 b1 ha hb).1).trans hle
  exact hinj (LATTICES.join L1.toJoinSemiLattStr a1 b1) b1
    (hdom.symm ▸ join_mem hL1 ha hb) (hdom.symm ▸ hb) hEq

/-- LATTICE4:6 (Th6): Onto function characterization. -/
theorem th6 {L1 L2 : LATTICES.LattStr.{u}} (hL2 : LATTICES.isLattice L2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (honto : RELAT_1.rng f = L2.carrier) {a2 : TarskiSet.{u}} (ha2 : a2 ∈ L2.carrier) :
    ∃ a1, a1 ∈ L1.carrier ∧ a2 = FUNCT_1.apply f a1 := by
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 (ne_empty_of_isLattice hL2)
  obtain ⟨a1, ha1Dom, ha2Eq⟩ := (FUNCT_1.def3 hf.1.1.2).mp (honto.symm ▸ ha2)
  exact ⟨a1, hdom ▸ ha1Dom, ha2Eq⟩

/-- LATTICE4:def 2 (Def2): L1, L2 are_isomorphic ↔ ∃ f : Homomorphism L1 L2, f is bijective. -/
theorem def2 {L1 L2 : LATTICES.LattStr.{u}}
    (hL1 : LATTICES.isLattice L1) (hL2 : LATTICES.isLattice L2) :
    FILTER_1.areIsomorphic L1 L2 ↔
      ∃ f, isHomomorphism L1 L2 f ∧ FUNCT_1.isOneToOne f ∧ RELAT_1.rng f = L2.carrier := by
  have hne2 := ne_empty_of_isLattice hL2
  have hfld1 : RELAT_1.field (FILTER_1.LattRel L1) = L1.carrier := (FILTER_1.th32 hL1).2.2
  have hfld2 : RELAT_1.field (FILTER_1.LattRel L2) = L2.carrier := (FILTER_1.th32 hL2).2.2
  constructor
  · rintro ⟨f, hIso⟩
    have hfFun : FUNCT_1.isFunction f := hIso.1
    have hdom : RELAT_1.dom f = L1.carrier := hIso.2.1.trans hfld1
    have hrng : RELAT_1.rng f = L2.carrier := hIso.2.2.1.trans hfld2
    have hinj : FUNCT_1.isOneToOne f := hIso.2.2.2.1
    have hSub : f ⊆ ZFMISC_1.product L1.carrier L2.carrier := by
      intro p hp
      obtain ⟨a, b, rfl⟩ := hfFun.1 p hp
      have ha : a ∈ L1.carrier := hdom ▸ (RELAT_1.dom_iff f a).mpr ⟨b, hp⟩
      have hb : b ∈ L2.carrier := hrng ▸ (RELAT_1.rng_iff f b).mpr ⟨a, hp⟩
      exact ZFMISC_1.th87.mpr ⟨ha, hb⟩
    have hfOf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier :=
      ⟨⟨hfFun, hSub⟩, fun _ => hdom, fun h0 => False.elim (hne2 h0)⟩
    have hord : ∀ a b, a ∈ L1.carrier → b ∈ L1.carrier →
        (LATTICES.le L1.toJoinSemiLattStr a b ↔
          LATTICES.le L2.toJoinSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b)) := by
      intro a b ha hb
      have h1 := hIso.2.2.2.2 a b
      have hfa : FUNCT_1.apply f a ∈ L2.carrier := FUNCT_2.th5 hfOf hne2 ha
      have hfb : FUNCT_1.apply f b ∈ L2.carrier := FUNCT_2.th5 hfOf hne2 hb
      rw [FILTER_1.th31 ha hb, FILTER_1.th31 hfa hfb, hfld1] at h1
      exact ⟨fun h => (h1.mp h).2.2, fun h => h1.mpr ⟨ha, hb, h⟩⟩
    refine ⟨f, ⟨hfOf, fun a b ha hb => ⟨?_, ?_⟩⟩, hinj, hrng⟩
    · have hfa := FUNCT_2.th5 hfOf hne2 ha; have hfb := FUNCT_2.th5 hfOf hne2 hb
      have hab := join_mem hL1 ha hb; have hfab := FUNCT_2.th5 hfOf hne2 hab
      have h1 : LATTICES.le L2.toJoinSemiLattStr
          (LATTICES.join L2.toJoinSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b))
          (FUNCT_1.apply f (LATTICES.join L1.toJoinSemiLattStr a b)) :=
        join_le_of hL2 hfa hfb hfab
          ((hord a _ ha hab).mp (le_join_left hL1 ha hb))
          ((hord b _ hb hab).mp (by rw [hL1.2.1 a b ha hb]; exact le_join_left hL1 hb ha))
      obtain ⟨c, hc, hfcEq⟩ := th6 hL2 hfOf hrng (join_mem hL2 hfa hfb)
      have hac : LATTICES.le L1.toJoinSemiLattStr a c :=
        (hord a c ha hc).mpr (hfcEq ▸ le_join_left hL2 hfa hfb)
      have hbc : LATTICES.le L1.toJoinSemiLattStr b c :=
        (hord b c hb hc).mpr (hfcEq ▸ by rw [hL2.2.1 _ _ hfa hfb]; exact le_join_left hL2 hfb hfa)
      have habc : LATTICES.le L1.toJoinSemiLattStr (LATTICES.join L1.toJoinSemiLattStr a b) c :=
        join_le_of hL1 ha hb hc hac hbc
      have h2 : LATTICES.le L2.toJoinSemiLattStr (FUNCT_1.apply f (LATTICES.join L1.toJoinSemiLattStr a b))
          (LATTICES.join L2.toJoinSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b)) :=
        hfcEq.symm ▸ (hord _ c hab hc).mp habc
      exact LATTICES.th8 hL2.2.1 hfab (join_mem hL2 hfa hfb) h2 h1
    · have hfa := FUNCT_2.th5 hfOf hne2 ha; have hfb := FUNCT_2.th5 hfOf hne2 hb
      have hab := meet_mem hL1 ha hb; have hfab := FUNCT_2.th5 hfOf hne2 hab
      have h1 : LATTICES.le L2.toJoinSemiLattStr (FUNCT_1.apply f (LATTICES.meet L1.toMeetSemiLattStr a b))
          (LATTICES.meet L2.toMeetSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b)) :=
        le_meet_of hL2 hfab hfa hfb
          ((hord _ a hab ha).mp (le_meet_left hL1 ha hb))
          ((hord _ b hab hb).mp (by rw [hL1.2.2.2.2.1 a b ha hb]; exact le_meet_left hL1 hb ha))
      obtain ⟨c, hc, hfcEq⟩ := th6 hL2 hfOf hrng (meet_mem hL2 hfa hfb)
      have hca : LATTICES.le L1.toJoinSemiLattStr c a :=
        (hord c a hc ha).mpr (hfcEq ▸ le_meet_left hL2 hfa hfb)
      have hcb : LATTICES.le L1.toJoinSemiLattStr c b :=
        (hord c b hc hb).mpr (hfcEq ▸ by rw [hL2.2.2.2.2.1 _ _ hfa hfb]; exact le_meet_left hL2 hfb hfa)
      have hcab : LATTICES.le L1.toJoinSemiLattStr c (LATTICES.meet L1.toMeetSemiLattStr a b) :=
        le_meet_of hL1 hc ha hb hca hcb
      have h2 : LATTICES.le L2.toJoinSemiLattStr
          (LATTICES.meet L2.toMeetSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b))
          (FUNCT_1.apply f (LATTICES.meet L1.toMeetSemiLattStr a b)) :=
        hfcEq.symm ▸ (hord c _ hc hab).mp hcab
      exact LATTICES.th8 hL2.2.1 hfab (meet_mem hL2 hfa hfb) h1 h2
  · rintro ⟨f, hf, hinj, honto⟩
    have hdom : RELAT_1.dom f = L1.carrier := hf.1.2.1 hne2
    refine ⟨f, hf.1.1.1, hdom.trans hfld1.symm, honto.trans hfld2.symm, hinj, ?_⟩
    intro a b
    rw [hfld1]
    constructor
    · intro hpair
      have ha1 : a ∈ L1.carrier := hfld1 ▸ (RELAT_1.th15 hpair).1
      have hb1 : b ∈ L1.carrier := hfld1 ▸ (RELAT_1.th15 hpair).2
      have hfa := FUNCT_2.th5 hf.1 hne2 ha1; have hfb := FUNCT_2.th5 hf.1 hne2 hb1
      rw [FILTER_1.th31 ha1 hb1] at hpair
      exact ⟨ha1, hb1, (FILTER_1.th31 hfa hfb).mpr (th4 hf ha1 hb1 hpair)⟩
    · rintro ⟨ha1, hb1, hpair⟩
      have hfa := FUNCT_2.th5 hf.1 hne2 ha1; have hfb := FUNCT_2.th5 hf.1 hne2 hb1
      rw [FILTER_1.th31 hfa hfb] at hpair
      exact (FILTER_1.th31 ha1 hb1).mpr ((th5 hL1 hL2 hf hinj ha1 hb1).mpr hpair)

/-- LATTICE4:def 3 (Def3): f preserves_implication. -/
def preservesImplication (L1 L2 : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ a b, a ∈ L1.carrier → b ∈ L1.carrier →
    FUNCT_1.apply f (FILTER_0.impl L1 a b) =
      FILTER_0.impl L2 (FUNCT_1.apply f a) (FUNCT_1.apply f b)

/-- LATTICE4:def 4 (Def4): f preserves_top. -/
def preservesTop (L1 L2 : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_1.apply f (LATTICES.Top L1.toJoinSemiLattStr) = LATTICES.Top L2.toJoinSemiLattStr

/-- LATTICE4:def 5 (Def5): f preserves_bottom. -/
def preservesBottom (L1 L2 : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_1.apply f (LATTICES.Bottom L1.toMeetSemiLattStr) = LATTICES.Bottom L2.toMeetSemiLattStr

/-- LATTICE4:def 6 (Def6): f preserves_complement. -/
def preservesComplement (L1 L2 : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  ∀ a, a ∈ L1.carrier →
    FUNCT_1.apply f (LATTICES.compl L1 a) = LATTICES.compl L2 (FUNCT_1.apply f a)

/-! ## ClosedSubset, FinJoin, FinMeet (Def7–Def8, Th7–Th25, Lm1–Lm2) -/

/-- LATTICE4:mode ClosedSubset of L — meet-closed join-closed subset of L. -/
def isClosedSubset (L : LATTICES.LattStr.{u}) (S : TarskiSet.{u}) : Prop :=
  S ⊆ L.carrier ∧ LATTICES.isMeetClosed L S ∧ LATTICES.isJoinClosed L S

/-- LATTICE4:7 (Th7): the carrier of L is a ClosedSubset of L. -/
theorem th7 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    isClosedSubset L L.carrier :=
  ⟨fun _ h => h, fun _ _ ha hb _ _ => meet_mem hL ha hb, fun _ _ ha hb _ _ => join_mem hL ha hb⟩

/-- Cluster registration: existence of a non-empty ClosedSubset of L. -/
theorem exists_nonEmpty_ClosedSubset {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    ∃ S, isClosedSubset L S ∧ S ≠ (∅ : TarskiSet.{u}) :=
  ⟨L.carrier, th7 hL, ne_empty_of_isLattice hL⟩

/-- LATTICE4:8 (unlabeled): Every Filter of L is a ClosedSubset of L. -/
theorem th8 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {F : TarskiSet.{u}} (hF : FILTER_0.isFilter L F) :
    isClosedSubset L F := by
  refine ⟨hF.1, fun a b haL hbL ha hb => ?_, fun a b haL hbL ha _ => ?_⟩
  · exact ((FILTER_0.th8 hL hF.1 hF.2.1).mp hF a b haL hbL).1 ⟨ha, hb⟩
  · exact ((FILTER_0.th9 hF.1 hF.2.1).mp hF).2 a (LATTICES.join L.toJoinSemiLattStr a b) haL (join_mem hL haL hbL) ha (le_join_left hL haL hbL)

/-- LATTICE4:def 7 (Def7): FinJoin B := FinJoin(B, id L). -/
noncomputable def FinJoinId (L : LATTICES.LattStr.{u}) {B : TarskiSet.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hB : B ∈ FINSUB_1.Fin L.carrier) : TarskiSet.{u} :=
  LATTICE2.FinJoin L hLne hB (RELAT_1.id L.carrier)

/-- LATTICE4:def 8 (Def8): FinMeet B := FinMeet(B, id L). -/
noncomputable def FinMeetId (L : LATTICES.LattStr.{u}) {B : TarskiSet.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hB : B ∈ FINSUB_1.Fin L.carrier) : TarskiSet.{u} :=
  LATTICE2.FinMeet L hLne hB (RELAT_1.id L.carrier)

theorem FinJoinId_mem {L : LATTICES.LattStr.{u}} {B : TarskiSet.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hB : B ∈ FINSUB_1.Fin L.carrier) :
    FinJoinId L hLne hB ∈ L.carrier :=
  LATTICE2.FinJoin_mem hLne hB (id_isFunctionOf L.carrier)

theorem FinMeetId_mem {L : LATTICES.LattStr.{u}} {B : TarskiSet.{u}}
    (hLne : L.carrier ≠ (∅ : TarskiSet.{u})) (hB : B ∈ FINSUB_1.Fin L.carrier) :
    FinMeetId L hLne hB ∈ L.carrier :=
  LATTICE2.FinMeet_mem hLne hB (id_isFunctionOf L.carrier)

/-- LATTICE4:9 (Th9): FinJoin {.p.} = p. -/
theorem th9 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    FinJoinId L (ne_empty_of_isLattice hL) (singleton_mem_Fin hp) = p := by
  have hne := ne_empty_of_isLattice hL
  have h1 := SETWISEO.th17 hne hne hp L.hJoin (id_isFunctionOf L.carrier)
    (join_comm_binop hL) (join_assoc_binop hL)
  exact h1.trans (FUNCT_1.id_apply hp)

/-- LATTICE4:10 (Th10): FinMeet {.p.} = p. -/
theorem th10 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    {p : TarskiSet.{u}} (hp : p ∈ L.carrier) :
    FinMeetId L (ne_empty_of_isLattice hL) (singleton_mem_Fin hp) = p := by
  have hne := ne_empty_of_isLattice hL
  have h1 := SETWISEO.th17 hne hne hp L.hMeet (id_isFunctionOf L.carrier)
    (meet_comm_binop hL) (meet_assoc_binop hL)
  exact h1.trans (FUNCT_1.id_apply hp)

/-- LATTICE4:11 (Th11): Onto homomorphic image of a distributive lattice is distributive. -/
theorem th11 {L1 L2 : LATTICES.LattStr.{u}}
    (hL1 : LATTICES.isLattice L1) (hD1 : LATTICES.isDistributive L1)
    (hL2 : LATTICES.isLattice L2) {f : TarskiSet.{u}}
    (hf : isHomomorphism L1 L2 f) (honto : RELAT_1.rng f = L2.carrier) :
    LATTICES.isDistributive L2 := by
  intro a2 b2 c2 ha2 hb2 hc2
  obtain ⟨a1, ha1, rfl⟩ := th6 hL2 hf.1 honto ha2
  obtain ⟨b1, hb1, rfl⟩ := th6 hL2 hf.1 honto hb2
  obtain ⟨c1, hc1, rfl⟩ := th6 hL2 hf.1 honto hc2
  rw [← (hf.2 b1 c1 hb1 hc1).1, ← (hf.2 a1 _ ha1 (join_mem hL1 hb1 hc1)).2,
      hD1 a1 b1 c1 ha1 hb1 hc1, (hf.2 _ _ (meet_mem hL1 ha1 hb1) (meet_mem hL1 ha1 hc1)).1,
      (hf.2 a1 b1 ha1 hb1).2, (hf.2 a1 c1 ha1 hc1).2]

/-- LATTICE4:12 (Th12): Onto homomorphic image of a lower-bounded lattice is lower-bounded
    and f preserves_bottom. -/
theorem th12 {L1 L2 : LATTICES.LattStr.{u}}
    (hL1 : LATTICES.isLattice L1) (h0 : LATTICES.isLowerBounded L1.toMeetSemiLattStr)
    (hL2 : LATTICES.isLattice L2) {f : TarskiSet.{u}}
    (hf : isHomomorphism L1 L2 f) (honto : RELAT_1.rng f = L2.carrier) :
    LATTICES.isLowerBounded L2.toMeetSemiLattStr ∧ preservesBottom L1 L2 f := by
  have hne2 := ne_empty_of_isLattice hL2
  have hbot1 : LATTICES.Bottom L1.toMeetSemiLattStr ∈ L1.carrier := (LATTICES.Bottom_spec h0).1
  have hfbot : FUNCT_1.apply f (LATTICES.Bottom L1.toMeetSemiLattStr) ∈ L2.carrier := FUNCT_2.th5 hf.1 hne2 hbot1
  have hlb2 : LATTICES.isLowerBounded L2.toMeetSemiLattStr := by
    refine ⟨FUNCT_1.apply f (LATTICES.Bottom L1.toMeetSemiLattStr), hfbot, fun a2 ha2 => ?_⟩
    obtain ⟨a1, ha1, rfl⟩ := th6 hL2 hf.1 honto ha2
    have hm1 : LATTICES.meet L1.toMeetSemiLattStr (LATTICES.Bottom L1.toMeetSemiLattStr) a1 = LATTICES.Bottom L1.toMeetSemiLattStr :=
      (LATTICES.th4 hL1.2.2.2.1 hL1.2.2.2.2.2.2 hbot1 ha1).mp (LATTICES.th16 hL1 h0 ha1)
    have hEq : LATTICES.meet L2.toMeetSemiLattStr (FUNCT_1.apply f (LATTICES.Bottom L1.toMeetSemiLattStr)) (FUNCT_1.apply f a1) =
        FUNCT_1.apply f (LATTICES.Bottom L1.toMeetSemiLattStr) := by
      rw [← (hf.2 _ a1 hbot1 ha1).2, hm1]
    exact ⟨hEq, (hL2.2.2.2.2.1 _ _ ha2 hfbot).trans hEq⟩
  refine ⟨hlb2, ?_⟩
  have hbot2 : LATTICES.Bottom L2.toMeetSemiLattStr ∈ L2.carrier := (LATTICES.Bottom_spec hlb2).1
  exact LATTICES.th8 hL2.2.1 hfbot hbot2
    (by
      obtain ⟨a1, ha1, ha1Eq⟩ := th6 hL2 hf.1 honto hbot2
      rw [ha1Eq]; exact th4 hf hbot1 ha1 (LATTICES.th16 hL1 h0 ha1))
    (LATTICES.th16 hL2 hlb2 hfbot)

/-- LATTICE4:Lm1: FinJoin({}.0L, f) = Bottom 0L. -/
theorem lm1 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) {A f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f A L.carrier) :
    LATTICE2.FinJoin L (ne_empty_of_isLattice hL) (empty_mem_Fin A) f = LATTICES.Bottom L.toMeetSemiLattStr := by
  have hne := ne_empty_of_isLattice hL
  exact (SETWISEO.th31 hA hne L.hJoin hf (join_comm_binop hL) (join_assoc_binop hL)
    (join_havingAUnity hL h0)).trans (join_unity_eq_Bottom hL h0)

/-- LATTICE4:13 (Th13): FinJoin(B ∪ {.b.}, f) = FinJoin(B, f) \/ f.b. -/
theorem th13 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) {A B b f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ∈ FINSUB_1.Fin A) (hb : b ∈ A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) :
    LATTICE2.FinJoin L (ne_empty_of_isLattice hL) (union_mem_Fin hB (singleton_mem_Fin hb)) f =
      LATTICES.join L.toJoinSemiLattStr
        (LATTICE2.FinJoin L (ne_empty_of_isLattice hL) hB f) (FUNCT_1.apply f b) :=
  SETWISEO.th32 hA (ne_empty_of_isLattice hL) hB hb L.hJoin hf
    (join_idemp_binop hL) (join_comm_binop hL) (join_assoc_binop hL) (join_havingAUnity hL h0)

/-- LATTICE4:14 (Th14): FinJoin(B ∪ {.b.}) = FinJoin B \/ b. -/
theorem th14 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) {B b : TarskiSet.{u}}
    (hB : B ∈ FINSUB_1.Fin L.carrier) (hb : b ∈ L.carrier) :
    FinJoinId L (ne_empty_of_isLattice hL) (union_mem_Fin hB (singleton_mem_Fin hb)) =
      LATTICES.join L.toJoinSemiLattStr (FinJoinId L (ne_empty_of_isLattice hL) hB) b := by
  have h1 := th13 hL h0 (ne_empty_of_isLattice hL) hB hb (id_isFunctionOf L.carrier)
  rwa [FUNCT_1.id_apply hb] at h1

/-- LATTICE4:15 (unlabeled): FinJoin B1 \/ FinJoin B2 = FinJoin (B1 ∪ B2). -/
theorem th15 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) {B1 B2 : TarskiSet.{u}}
    (hB1 : B1 ∈ FINSUB_1.Fin L.carrier) (hB2 : B2 ∈ FINSUB_1.Fin L.carrier) :
    LATTICES.join L.toJoinSemiLattStr
      (FinJoinId L (ne_empty_of_isLattice hL) hB1)
      (FinJoinId L (ne_empty_of_isLattice hL) hB2) =
    FinJoinId L (ne_empty_of_isLattice hL) (union_mem_Fin hB1 hB2) :=
  (SETWISEO.th33 (ne_empty_of_isLattice hL) (ne_empty_of_isLattice hL) hB1 hB2
    L.hJoin (id_isFunctionOf L.carrier)
    (join_idemp_binop hL) (join_comm_binop hL) (join_assoc_binop hL) (join_havingAUnity hL h0)).symm

/-- LATTICE4:16 (unlabeled): FinJoin {}.0L = Bottom 0L. -/
theorem th16 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) :
    FinJoinId L (ne_empty_of_isLattice hL) (empty_mem_Fin L.carrier) = LATTICES.Bottom L.toMeetSemiLattStr :=
  lm1 hL h0 (ne_empty_of_isLattice hL) (id_isFunctionOf L.carrier)

/-- LATTICE4:17 (Th17): For a ClosedSubset A of 0L with Bottom 0L ∈ A, B ⊆ A → FinJoin B ∈ A. -/
theorem th17 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h0 : LATTICES.isLowerBounded L.toMeetSemiLattStr) {A B : TarskiSet.{u}}
    (hA : isClosedSubset L A) (hbotA : LATTICES.Bottom L.toMeetSemiLattStr ∈ A)
    (hB : B ∈ FINSUB_1.Fin L.carrier) (hBA : B ⊆ A) :
    FinJoinId L (ne_empty_of_isLattice hL) hB ∈ A := by
  have hne := ne_empty_of_isLattice hL
  refine SETWISEO.FinSubInd3 hne
    (fun C => ∀ (hC : C ∈ FINSUB_1.Fin L.carrier), C ⊆ A → FinJoinId L hne hC ∈ A)
    (fun h0F _ => by
      have heq : FinJoinId L hne h0F = FinJoinId L hne (empty_mem_Fin L.carrier) := rfl
      rw [heq, th16 hL h0]; exact hbotA)
    (fun C b hC hb ih hCb hCbA => by
      have hCA : C ⊆ A := fun x hx => hCbA x ((XBOOLE_0.def3 C _ x).mpr (Or.inl hx))
      have hbA : b ∈ A := hCbA b ((XBOOLE_0.def3 C _ b).mpr (Or.inr (singleton_iff.mpr rfl)))
      have heq : FinJoinId L hne hCb = FinJoinId L hne (union_mem_Fin hC (singleton_mem_Fin hb)) := rfl
      rw [heq, th14 hL h0 hC hb]
      exact hA.2.2 _ b (FinJoinId_mem hne hC) hb (ih hC hCA) hbA)
    B hB hB hBA

/-- LATTICE4:18 (Th18): Onto homomorphic image of an upper-bounded lattice is upper-bounded
    and f preserves_top. -/
theorem th18 {L1 L2 : LATTICES.LattStr.{u}}
    (_hL1 : LATTICES.isLattice L1) (h1 : LATTICES.isUpperBounded L1.toJoinSemiLattStr)
    (hL2 : LATTICES.isLattice L2) {f : TarskiSet.{u}}
    (hf : isHomomorphism L1 L2 f) (honto : RELAT_1.rng f = L2.carrier) :
    LATTICES.isUpperBounded L2.toJoinSemiLattStr ∧ preservesTop L1 L2 f := by
  have hne2 := ne_empty_of_isLattice hL2
  have htop1 : LATTICES.Top L1.toJoinSemiLattStr ∈ L1.carrier := (LATTICES.Top_spec h1).1
  have hftop : FUNCT_1.apply f (LATTICES.Top L1.toJoinSemiLattStr) ∈ L2.carrier := FUNCT_2.th5 hf.1 hne2 htop1
  have hub2 : LATTICES.isUpperBounded L2.toJoinSemiLattStr := by
    refine ⟨FUNCT_1.apply f (LATTICES.Top L1.toJoinSemiLattStr), hftop, fun a2 ha2 => ?_⟩
    obtain ⟨a1, ha1, rfl⟩ := th6 hL2 hf.1 honto ha2
    have hj1 : LATTICES.join L1.toJoinSemiLattStr a1 (LATTICES.Top L1.toJoinSemiLattStr) = LATTICES.Top L1.toJoinSemiLattStr :=
      LATTICES.th19 h1 ha1
    have hEq : LATTICES.join L2.toJoinSemiLattStr (FUNCT_1.apply f a1) (FUNCT_1.apply f (LATTICES.Top L1.toJoinSemiLattStr)) =
        FUNCT_1.apply f (LATTICES.Top L1.toJoinSemiLattStr) := by
      rw [← (hf.2 a1 _ ha1 htop1).1, hj1]
    exact ⟨(hL2.2.1 _ _ hftop ha2).trans hEq, hEq⟩
  refine ⟨hub2, ?_⟩
  have htop2 : LATTICES.Top L2.toJoinSemiLattStr ∈ L2.carrier := (LATTICES.Top_spec hub2).1
  exact LATTICES.th8 hL2.2.1 hftop htop2
    (LATTICES.th19 hub2 hftop)
    (by
      obtain ⟨a1, ha1, ha1Eq⟩ := th6 hL2 hf.1 honto htop2
      rw [ha1Eq]; exact th4 hf ha1 htop1 (LATTICES.th19 h1 ha1))

/-- LATTICE4:Lm2: FinMeet({}.1L, f) = Top 1L. -/
theorem lm2 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) {A f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f A L.carrier) :
    LATTICE2.FinMeet L (ne_empty_of_isLattice hL) (empty_mem_Fin A) f = LATTICES.Top L.toJoinSemiLattStr := by
  have hne := ne_empty_of_isLattice hL
  exact (SETWISEO.th31 hA hne L.hMeet hf (meet_comm_binop hL) (meet_assoc_binop hL)
    (meet_havingAUnity hL h1)).trans (meet_unity_eq_Top hL h1)

/-- LATTICE4:19 (unlabeled): FinMeet {}.1L = Top 1L. -/
theorem th19 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) :
    FinMeetId L (ne_empty_of_isLattice hL) (empty_mem_Fin L.carrier) = LATTICES.Top L.toJoinSemiLattStr :=
  lm2 hL h1 (ne_empty_of_isLattice hL) (id_isFunctionOf L.carrier)

/-- LATTICE4:20 (Th20): FinMeet(B ∪ {.b.}, f) = FinMeet(B, f) /\ f.b. -/
theorem th20 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) {A B b f : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hB : B ∈ FINSUB_1.Fin A) (hb : b ∈ A)
    (hf : FUNCT_2.isFunctionOf f A L.carrier) :
    LATTICE2.FinMeet L (ne_empty_of_isLattice hL) (union_mem_Fin hB (singleton_mem_Fin hb)) f =
      LATTICES.meet L.toMeetSemiLattStr
        (LATTICE2.FinMeet L (ne_empty_of_isLattice hL) hB f) (FUNCT_1.apply f b) :=
  SETWISEO.th32 hA (ne_empty_of_isLattice hL) hB hb L.hMeet hf
    (meet_idemp_binop hL) (meet_comm_binop hL) (meet_assoc_binop hL) (meet_havingAUnity hL h1)

/-- LATTICE4:21 (Th21): FinMeet(B ∪ {.b.}) = FinMeet B /\ b. -/
theorem th21 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) {B b : TarskiSet.{u}}
    (hB : B ∈ FINSUB_1.Fin L.carrier) (hb : b ∈ L.carrier) :
    FinMeetId L (ne_empty_of_isLattice hL) (union_mem_Fin hB (singleton_mem_Fin hb)) =
      LATTICES.meet L.toMeetSemiLattStr (FinMeetId L (ne_empty_of_isLattice hL) hB) b := by
  have hM := th20 hL h1 (ne_empty_of_isLattice hL) hB hb (id_isFunctionOf L.carrier)
  rwa [FUNCT_1.id_apply hb] at hM

/-- LATTICE4:22 (Th22): FinMeet(f.:B, g) = FinMeet(B, g * f). -/
theorem th22 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) {A C B f g : TarskiSet.{u}}
    (hA : A ≠ (∅ : TarskiSet.{u})) (hC : C ≠ (∅ : TarskiSet.{u}))
    (hB : B ∈ FINSUB_1.Fin A)
    (hf : FUNCT_2.isFunctionOf f A C) (hg : FUNCT_2.isFunctionOf g C L.carrier) :
    LATTICE2.FinMeet L (ne_empty_of_isLattice hL) (SETWISEO.lm1_aux hB hf) g =
      LATTICE2.FinMeet L (ne_empty_of_isLattice hL) hB (RELAT_1.comp f g) := by
  have hne := ne_empty_of_isLattice hL
  by_cases hBe : B = (∅ : TarskiSet.{u})
  · subst hBe
    have himg0 : RELAT_1.image f (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := set_eq fun y => ⟨fun hy => by obtain ⟨x, _, _, hx⟩ := RELAT_1.th110.mp hy; exact False.elim (not_mem_empty x hx), fun hy => False.elim (not_mem_empty y hy)⟩
    have hcomp := SETWISEO.comp_functionOf hC hne hf hg
    have hLhs := finMeet_congr hne (SETWISEO.lm1_aux (empty_mem_Fin A) hf)
      (empty_mem_Fin C) himg0 (f := g)
    exact hLhs.trans ((lm2 hL h1 hC hg).trans (lm2 hL h1 hA hcomp).symm)
  · exact SETWISEO.th29 hA hC hne hB hBe L.hMeet hf hg
      (meet_idemp_binop hL) (meet_comm_binop hL) (meet_assoc_binop hL)

/-- LATTICE4:23 (Th23): FinMeet B1 /\ FinMeet B2 = FinMeet (B1 ∪ B2). -/
theorem th23 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) {B1 B2 : TarskiSet.{u}}
    (hB1 : B1 ∈ FINSUB_1.Fin L.carrier) (hB2 : B2 ∈ FINSUB_1.Fin L.carrier) :
    LATTICES.meet L.toMeetSemiLattStr
      (FinMeetId L (ne_empty_of_isLattice hL) hB1)
      (FinMeetId L (ne_empty_of_isLattice hL) hB2) =
    FinMeetId L (ne_empty_of_isLattice hL) (union_mem_Fin hB1 hB2) :=
  (SETWISEO.th33 (ne_empty_of_isLattice hL) (ne_empty_of_isLattice hL) hB1 hB2
    L.hMeet (id_isFunctionOf L.carrier)
    (meet_idemp_binop hL) (meet_comm_binop hL) (meet_assoc_binop hL) (meet_havingAUnity hL h1)).symm

/-- LATTICE4:24 (Th24): For a ClosedSubset F of 1L with Top 1L ∈ F, B ⊆ F → FinMeet B ∈ F. -/
theorem th24 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr) {F B : TarskiSet.{u}}
    (hF : isClosedSubset L F) (htopF : LATTICES.Top L.toJoinSemiLattStr ∈ F)
    (hB : B ∈ FINSUB_1.Fin L.carrier) (hBF : B ⊆ F) :
    FinMeetId L (ne_empty_of_isLattice hL) hB ∈ F := by
  have hne := ne_empty_of_isLattice hL
  refine SETWISEO.FinSubInd3 hne
    (fun C => ∀ (hC : C ∈ FINSUB_1.Fin L.carrier), C ⊆ F → FinMeetId L hne hC ∈ F)
    (fun h0F _ => by
      have heq : FinMeetId L hne h0F = FinMeetId L hne (empty_mem_Fin L.carrier) := rfl
      rw [heq, th19 hL h1]; exact htopF)
    (fun C b hC hb ih hCb hCbF => by
      have hCF : C ⊆ F := fun x hx => hCbF x ((XBOOLE_0.def3 C _ x).mpr (Or.inl hx))
      have hbF : b ∈ F := hCbF b ((XBOOLE_0.def3 C _ b).mpr (Or.inr (singleton_iff.mpr rfl)))
      have heq : FinMeetId L hne hCb = FinMeetId L hne (union_mem_Fin hC (singleton_mem_Fin hb)) := rfl
      rw [heq, th21 hL h1 hC hb]
      exact hF.2.1 _ b (FinMeetId_mem hne hC) hb (ih hC hCF) hbF)
    B hB hB hBF

/-- LATTICE4:25 (Th25): In an upper-bounded distributive lattice DL,
    FinMeet B \/ p = FinMeet ((L_join[:](id DL, p)).:B). -/
theorem th25 {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hD : LATTICES.isDistributive L) (h1 : LATTICES.isUpperBounded L.toJoinSemiLattStr)
    {B p : TarskiSet.{u}} (hB : B ∈ FINSUB_1.Fin L.carrier) (hp : p ∈ L.carrier) :
    LATTICES.join L.toJoinSemiLattStr (FinMeetId L (ne_empty_of_isLattice hL) hB) p =
      FinMeetId L (ne_empty_of_isLattice hL)
        (SETWISEO.lm1_aux hB (FUNCOP_1.appliedRight_isFunctionOf (ne_empty_of_isLattice hL)
          L.hJoin (id_isFunctionOf L.carrier) (SUBSET_1.isElement_of hp))) := by
  have hne := ne_empty_of_isLattice hL
  let g := FUNCOP_1.appliedRight L.L_join (RELAT_1.id L.carrier) p
  have hg : FUNCT_2.isFunctionOf g L.carrier L.carrier :=
    FUNCOP_1.appliedRight_isFunctionOf hne L.hJoin (id_isFunctionOf L.carrier) (SUBSET_1.isElement_of hp)
  refine SETWISEO.FinSubInd3 hne
    (fun C => ∀ (hC : C ∈ FINSUB_1.Fin L.carrier),
      LATTICES.join L.toJoinSemiLattStr (FinMeetId L hne hC) p =
        FinMeetId L hne (SETWISEO.lm1_aux hC hg))
    (fun h0F => by
      have heq : FinMeetId L hne h0F = LATTICES.Top L.toJoinSemiLattStr := th19 hL h1
      rw [heq]
      have himg0 : RELAT_1.image g (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := set_eq fun y => ⟨fun hy => by obtain ⟨x, _, _, hx⟩ := RELAT_1.th110.mp hy; exact False.elim (not_mem_empty x hx), fun hy => False.elim (not_mem_empty y hy)⟩
      have hRhs : FinMeetId L hne (SETWISEO.lm1_aux h0F hg) = LATTICES.Top L.toJoinSemiLattStr :=
        (finMeet_congr hne (SETWISEO.lm1_aux h0F hg) (empty_mem_Fin L.carrier) himg0).trans
          (th19 hL h1)
      rw [hRhs, hL.2.1 _ p ((LATTICES.Top_spec h1)).1 hp]
      exact LATTICES.th19 h1 hp)
    (fun C b hC hb ih hCb => by
      have hCbEq : FinMeetId L hne hCb =
          LATTICES.meet L.toMeetSemiLattStr (FinMeetId L hne hC) b :=
        th21 hL h1 hC hb
      rw [hCbEq]
      have hDistJ : LATTICES.join L.toJoinSemiLattStr
          (LATTICES.meet L.toMeetSemiLattStr (FinMeetId L hne hC) b) p =
          LATTICES.meet L.toMeetSemiLattStr
            (LATTICES.join L.toJoinSemiLattStr (FinMeetId L hne hC) p)
            (LATTICES.join L.toJoinSemiLattStr b p) := by
        have hMC := FinMeetId_mem hne hC
        have h11 := LATTICES.th11 hL hD hp hMC hb
        rw [hL.2.1 _ p (meet_mem hL hMC hb) hp, h11,
            hL.2.1 p _ hp hMC, hL.2.1 p b hp hb]
      rw [hDistJ, ih hC]
      have hgb : FUNCT_1.apply g b = LATTICES.join L.toJoinSemiLattStr b p := by
        have h48 := FUNCOP_1.th48 hne hne L.hJoin (id_isFunctionOf L.carrier)
          (SUBSET_1.isElement_of hp) hb
        rwa [FUNCT_1.id_apply hb] at h48
      have hgbMem : FUNCT_1.apply g b ∈ L.carrier := FUNCT_2.th5 hg hne hb
      have himgU : RELAT_1.image g (C ∪ TARSKI.singleton b) =
          RELAT_1.image g C ∪ TARSKI.singleton (FUNCT_1.apply g b) := by
        rw [RELAT_1.th120]
        have hdomg : RELAT_1.dom g = L.carrier := hg.2.1 hne
        have hsing : RELAT_1.image g (TARSKI.singleton b) = TARSKI.singleton (FUNCT_1.apply g b) :=
          set_eq fun y => ⟨fun hy => by
            obtain ⟨x, hxdom, hpair, hxs⟩ := RELAT_1.th110.mp hy
            have rflx : x = b := singleton_iff.mp hxs
            subst rflx
            exact singleton_iff.mpr ((FUNCT_1.th1 hg.1.1.2).mp hpair).2,
          fun hy => by
            rw [singleton_iff.mp hy]
            exact RELAT_1.th110.mpr ⟨b, hdomg.symm ▸ hb,
              (FUNCT_1.th1 hg.1.1.2).mpr ⟨hdomg.symm ▸ hb, rfl⟩, singleton_iff.mpr rfl⟩⟩
        rw [hsing]
      have hRhs : FinMeetId L hne (SETWISEO.lm1_aux hCb hg) =
          FinMeetId L hne (union_mem_Fin (SETWISEO.lm1_aux hC hg) (singleton_mem_Fin hgbMem)) :=
        finMeet_congr hne (SETWISEO.lm1_aux hCb hg) _ himgU
      rw [hRhs, th21 hL h1 (SETWISEO.lm1_aux hC hg) hgbMem, hgb])
    B hB hB

/-! ## Implicative & Boolean Lattice Homomorphisms (Th26–Th31) -/

/-- LATTICE4:26 (Th26): For an implicative lattice IL and homomorphism f : IL -> L2,
    f.i /\ f.(i => j) ⊑ f.j. -/
theorem th26 {L1 L2 : LATTICES.LattStr.{u}} (hI : FILTER_0.isILattice L1)
    {f i j : TarskiSet.{u}} (hf : isHomomorphism L1 L2 f)
    (hi : i ∈ L1.carrier) (hj : j ∈ L1.carrier) :
    LATTICES.le L2.toJoinSemiLattStr
      (LATTICES.meet L2.toMeetSemiLattStr (FUNCT_1.apply f i) (FUNCT_1.apply f (FILTER_0.impl L1 i j)))
      (FUNCT_1.apply f j) := by
  have himpMem : FILTER_0.impl L1 i j ∈ L1.carrier := (FILTER_0.def7 hI hi hj).1
  rw [← (hf.2 i _ hi himpMem).2]
  exact th4 hf (meet_mem hI.1 hi himpMem) hj (FILTER_0.def7 hI hi hj).2.1

/-- LATTICE4:27 (Th27): For one-to-one homomorphism f : IL -> L2,
    f.i /\ f.k ⊑ f.j → f.k ⊑ f.(i => j). -/
theorem th27 {L1 L2 : LATTICES.LattStr.{u}} (hI : FILTER_0.isILattice L1)
    (hL2 : LATTICES.isLattice L2) {f i j k : TarskiSet.{u}}
    (hf : isHomomorphism L1 L2 f) (hinj : FUNCT_1.isOneToOne f)
    (hi : i ∈ L1.carrier) (hj : j ∈ L1.carrier) (hk : k ∈ L1.carrier)
    (hle : LATTICES.le L2.toJoinSemiLattStr
      (LATTICES.meet L2.toMeetSemiLattStr (FUNCT_1.apply f i) (FUNCT_1.apply f k))
      (FUNCT_1.apply f j)) :
    LATTICES.le L2.toJoinSemiLattStr (FUNCT_1.apply f k) (FUNCT_1.apply f (FILTER_0.impl L1 i j)) := by
  have himpMem : FILTER_0.impl L1 i j ∈ L1.carrier := (FILTER_0.def7 hI hi hj).1
  rw [← (hf.2 i k hi hk).2] at hle
  have hle1 : LATTICES.le L1.toJoinSemiLattStr (LATTICES.meet L1.toMeetSemiLattStr i k) j :=
    (th5 hI.1 hL2 hf hinj (meet_mem hI.1 hi hk) hj).mpr hle
  have hkImp : LATTICES.le L1.toJoinSemiLattStr k (FILTER_0.impl L1 i j) :=
    (FILTER_0.def7 hI hi hj).2.2 k hk hle1
  exact th4 hf hk himpMem hkImp

/-- LATTICE4:28 (unlabeled): Bijective homomorphic image of an implicative lattice is
    implicative and f preserves_implication. -/
theorem th28 {L1 L2 : LATTICES.LattStr.{u}} (hI : FILTER_0.isILattice L1)
    (hL2 : LATTICES.isLattice L2) {f : TarskiSet.{u}}
    (hf : isHomomorphism L1 L2 f) (hinj : FUNCT_1.isOneToOne f)
    (honto : RELAT_1.rng f = L2.carrier) :
    FILTER_0.isImplicative L2 ∧ preservesImplication L1 L2 f := by
  have hne2 := ne_empty_of_isLattice hL2
  have himp2 : FILTER_0.isImplicative L2 := by
    intro a2 b2 ha2 hb2
    obtain ⟨a1, ha1, rfl⟩ := th6 hL2 hf.1 honto ha2
    obtain ⟨b1, hb1, rfl⟩ := th6 hL2 hf.1 honto hb2
    have himp1Mem : FILTER_0.impl L1 a1 b1 ∈ L1.carrier := (FILTER_0.def7 hI ha1 hb1).1
    refine ⟨FUNCT_1.apply f (FILTER_0.impl L1 a1 b1), FUNCT_2.th5 hf.1 hne2 himp1Mem,
      th26 hI hf ha1 hb1, fun c2 hc2 hle => ?_⟩
    obtain ⟨c1, hc1, rfl⟩ := th6 hL2 hf.1 honto hc2
    exact th27 hI hL2 hf hinj ha1 hb1 hc1 hle
  refine ⟨himp2, fun a1 b1 ha1 hb1 => ?_⟩
  have hfa := FUNCT_2.th5 hf.1 hne2 ha1
  have hfb := FUNCT_2.th5 hf.1 hne2 hb1
  have himp1Mem : FILTER_0.impl L1 a1 b1 ∈ L1.carrier := (FILTER_0.def7 hI ha1 hb1).1
  have hfimp1 := FUNCT_2.th5 hf.1 hne2 himp1Mem
  exact FILTER_0.impl_unique ⟨hL2, himp2⟩ hfa hfb hfimp1 (th26 hI hf ha1 hb1) fun c2 hc2 hle => by
    obtain ⟨c1, hc1, rfl⟩ := th6 hL2 hf.1 honto hc2
    exact th27 hI hL2 hf hinj ha1 hb1 hc1 hle

/-- LATTICE4:29 (Th29): In a Boolean lattice BL, compl (Top BL) = Bottom BL. -/
theorem th29 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL) :
    LATTICES.compl BL (LATTICES.Top BL.toJoinSemiLattStr) = LATTICES.Bottom BL.toMeetSemiLattStr := by
  have htop : LATTICES.Top BL.toJoinSemiLattStr ∈ BL.carrier := (LATTICES.Top_spec hB.1.2).1
  have hbot : LATTICES.Bottom BL.toMeetSemiLattStr ∈ BL.carrier := (LATTICES.Bottom_spec hB.1.1).1
  exact (LATTICES.compl_unique hL hB.2.2 hB.2.1 htop hbot
    ⟨LATTICES.th19 hB.1.2 hbot,
     (hL.2.1 _ _ htop hbot).trans (LATTICES.th19 hB.1.2 hbot),
     (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hbot htop).mp (LATTICES.th16 hL hB.1.1 htop),
     (hL.2.2.2.2.1 _ _ htop hbot).trans ((LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hbot htop).mp (LATTICES.th16 hL hB.1.1 htop))⟩).symm

/-- LATTICE4:30 (Th30): In a Boolean lattice BL, compl (Bottom BL) = Top BL. -/
theorem th30 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL) :
    LATTICES.compl BL (LATTICES.Bottom BL.toMeetSemiLattStr) = LATTICES.Top BL.toJoinSemiLattStr := by
  have htop : LATTICES.Top BL.toJoinSemiLattStr ∈ BL.carrier := (LATTICES.Top_spec hB.1.2).1
  have hbot : LATTICES.Bottom BL.toMeetSemiLattStr ∈ BL.carrier := (LATTICES.Bottom_spec hB.1.1).1
  exact (LATTICES.compl_unique hL hB.2.2 hB.2.1 hbot htop
    ⟨(hL.2.1 _ _ htop hbot).trans (LATTICES.th19 hB.1.2 hbot),
     LATTICES.th19 hB.1.2 hbot,
     (hL.2.2.2.2.1 _ _ htop hbot).trans ((LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hbot htop).mp (LATTICES.th16 hL hB.1.1 htop)),
     (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hbot htop).mp (LATTICES.th16 hL hB.1.1 htop)⟩).symm

/-- LATTICE4:31 (unlabeled): Onto homomorphic image of a Boolean lattice is Boolean
    and f preserves_complement. -/
theorem th31 {BL CL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    (hCL : LATTICES.isLattice CL) {f : TarskiSet.{u}}
    (hf : isHomomorphism BL CL f) (honto : RELAT_1.rng f = CL.carrier) :
    LATTICES.isBoolean CL ∧ preservesComplement BL CL f := by
  have hne2 := ne_empty_of_isLattice hCL
  have hD2 : LATTICES.isDistributive CL := th11 hL hB.2.2 hCL hf honto
  have ⟨h02, hbotEq⟩ := th12 hL hB.1.1 hCL hf honto
  have ⟨h12, htopEq⟩ := th18 hL hB.1.2 hCL hf honto
  have hCompPair : ∀ a1, a1 ∈ BL.carrier →
      LATTICES.isComplementOf CL (FUNCT_1.apply f (LATTICES.compl BL a1)) (FUNCT_1.apply f a1) := by
    intro a1 ha1
    have hac := LATTICES.compl_spec hB.2.1 ha1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← (hf.2 _ a1 hac.1 ha1).1, hac.2.1, htopEq]
    · rw [← (hf.2 a1 _ ha1 hac.1).1, hac.2.2.1, htopEq]
    · rw [← (hf.2 _ a1 hac.1 ha1).2, hac.2.2.2.1, hbotEq]
    · rw [← (hf.2 a1 _ ha1 hac.1).2, hac.2.2.2.2, hbotEq]
  have hC2 : LATTICES.isComplemented CL := by
    intro a2 ha2
    obtain ⟨a1, ha1, rfl⟩ := th6 hCL hf.1 honto ha2
    have hac := LATTICES.compl_spec hB.2.1 ha1
    exact ⟨FUNCT_1.apply f (LATTICES.compl BL a1), FUNCT_2.th5 hf.1 hne2 hac.1, hCompPair a1 ha1⟩
  refine ⟨⟨⟨h02, h12⟩, hC2, hD2⟩, fun a1 ha1 => ?_⟩
  have hfa := FUNCT_2.th5 hf.1 hne2 ha1
  have hac := LATTICES.compl_spec hB.2.1 ha1
  have hfac := FUNCT_2.th5 hf.1 hne2 hac.1
  exact LATTICES.compl_unique hCL hD2 hC2 hfa hfac (hCompPair a1 ha1)

/-! ## Subfields of Boolean Lattices (Def9–Def12, Th32–Th43) -/

/-- LATTICE4:def 9 (Def9): Field of BL — non-empty subset closed under meet and complement. -/
def isField (BL : LATTICES.LattStr.{u}) (F : TarskiSet.{u}) : Prop :=
  F ⊆ BL.carrier ∧ F ≠ (∅ : TarskiSet.{u}) ∧
  ∀ a b, a ∈ F → b ∈ F →
    LATTICES.meet BL.toMeetSemiLattStr a b ∈ F ∧ LATTICES.compl BL a ∈ F

private theorem bool_compl_compl {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {a : TarskiSet.{u}} (ha : a ∈ BL.carrier) :
    LATTICES.compl BL (LATTICES.compl BL a) = a :=
  LATTICES.th22 hL hB ha

private theorem bool_demorgan_join {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {a b : TarskiSet.{u}} (ha : a ∈ BL.carrier) (hb : b ∈ BL.carrier) :
    LATTICES.compl BL (LATTICES.join BL.toJoinSemiLattStr a b) =
      LATTICES.meet BL.toMeetSemiLattStr (LATTICES.compl BL a) (LATTICES.compl BL b) :=
  LATTICES.th24 hL hB ha hb

private theorem bool_demorgan_meet {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {a b : TarskiSet.{u}} (ha : a ∈ BL.carrier) (hb : b ∈ BL.carrier) :
    LATTICES.compl BL (LATTICES.meet BL.toMeetSemiLattStr a b) =
      LATTICES.join BL.toJoinSemiLattStr (LATTICES.compl BL a) (LATTICES.compl BL b) :=
  LATTICES.th23 hL hB ha hb

private theorem bool_isImplicative {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL) :
    FILTER_0.isImplicative BL := by
  have hD := hB.2.2
  intro a b ha hb
  have hac := LATTICES.compl_spec hB.2.1 ha
  refine ⟨LATTICES.join BL.toJoinSemiLattStr (LATTICES.compl BL a) b, join_mem hL hac.1 hb, ?_, ?_⟩
  · rw [hD a (LATTICES.compl BL a) b ha hac.1 hb, hac.2.2.2.2,
        LATTICES.th16 hL hB.1.1 (meet_mem hL ha hb)]
    rw [hL.2.2.2.2.1 a b ha hb]; exact le_meet_left hL hb ha
  · intro c hc hle
    have htop := (LATTICES.Top_spec hB.1.2).1
    have h1 : LATTICES.le BL.toJoinSemiLattStr c
        (LATTICES.join BL.toJoinSemiLattStr (LATTICES.meet BL.toMeetSemiLattStr c (LATTICES.compl BL a))
          (LATTICES.meet BL.toMeetSemiLattStr c a)) := by
      rw [← hD c (LATTICES.compl BL a) a hc hac.1 ha, hac.2.1,
          (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hc htop).mp (LATTICES.th19 hB.1.2 hc)]
      exact le_refl hL hc
    have h2 : LATTICES.le BL.toJoinSemiLattStr
        (LATTICES.meet BL.toMeetSemiLattStr c (LATTICES.compl BL a)) (LATTICES.compl BL a) := by
      rw [hL.2.2.2.2.1 c _ hc hac.1]; exact le_meet_left hL hac.1 hc
    have h3 : LATTICES.le BL.toJoinSemiLattStr (LATTICES.meet BL.toMeetSemiLattStr c a) b := by
      rwa [hL.2.2.2.2.1 c a hc ha]
    exact LATTICES.th7 hL.2.2.1 hc
      (join_mem hL (meet_mem hL hc hac.1) (meet_mem hL hc ha))
      (join_mem hL hac.1 hb) h1
      (join_le_join hL (meet_mem hL hc hac.1) hac.1 (meet_mem hL hc ha) hb h2 h3)

private theorem bool_impl_eq {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {a b : TarskiSet.{u}} (ha : a ∈ BL.carrier) (hb : b ∈ BL.carrier) :
    FILTER_0.impl BL a b = LATTICES.join BL.toJoinSemiLattStr (LATTICES.compl BL a) b := by
  have hI : FILTER_0.isILattice BL := ⟨hL, bool_isImplicative hL hB⟩
  have hD := hB.2.2
  have hac := LATTICES.compl_spec hB.2.1 ha
  refine (FILTER_0.impl_unique hI ha hb (join_mem hL hac.1 hb) ?_ ?_).symm
  · rw [hD a (LATTICES.compl BL a) b ha hac.1 hb, hac.2.2.2.2,
        LATTICES.th16 hL hB.1.1 (meet_mem hL ha hb)]
    rw [hL.2.2.2.2.1 a b ha hb]; exact le_meet_left hL hb ha
  · intro c hc hle
    have htop := (LATTICES.Top_spec hB.1.2).1
    have h1 : LATTICES.le BL.toJoinSemiLattStr c
        (LATTICES.join BL.toJoinSemiLattStr (LATTICES.meet BL.toMeetSemiLattStr c (LATTICES.compl BL a))
          (LATTICES.meet BL.toMeetSemiLattStr c a)) := by
      rw [← hD c (LATTICES.compl BL a) a hc hac.1 ha, hac.2.1,
          (LATTICES.th4 hL.2.2.2.1 hL.2.2.2.2.2.2 hc htop).mp (LATTICES.th19 hB.1.2 hc)]
      exact le_refl hL hc
    have h2 : LATTICES.le BL.toJoinSemiLattStr
        (LATTICES.meet BL.toMeetSemiLattStr c (LATTICES.compl BL a)) (LATTICES.compl BL a) := by
      rw [hL.2.2.2.2.1 c _ hc hac.1]; exact le_meet_left hL hac.1 hc
    have h3 : LATTICES.le BL.toJoinSemiLattStr (LATTICES.meet BL.toMeetSemiLattStr c a) b := by
      rwa [hL.2.2.2.2.1 c a hc ha]
    exact LATTICES.th7 hL.2.2.1 hc
      (join_mem hL (meet_mem hL hc hac.1) (meet_mem hL hc ha))
      (join_mem hL hac.1 hb) h1
      (join_le_join hL (meet_mem hL hc hac.1) hac.1 (meet_mem hL hc ha) hb h2 h3)

/-- LATTICE4:32 (Th32): A Field of BL is closed under join. -/
theorem th32 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {F a b : TarskiSet.{u}} (hF : isField BL F) (ha : a ∈ F) (hb : b ∈ F) :
    LATTICES.join BL.toJoinSemiLattStr a b ∈ F := by
  have hac : LATTICES.compl BL a ∈ F := (hF.2.2 a a ha ha).2
  have hbc : LATTICES.compl BL b ∈ F := (hF.2.2 b b hb hb).2
  have hm : LATTICES.meet BL.toMeetSemiLattStr (LATTICES.compl BL a) (LATTICES.compl BL b) ∈ F :=
    (hF.2.2 _ _ hac hbc).1
  have hmc : LATTICES.compl BL (LATTICES.meet BL.toMeetSemiLattStr (LATTICES.compl BL a) (LATTICES.compl BL b)) ∈ F :=
    (hF.2.2 _ _ hm hm).2
  have haL := hF.1 a ha; have hbL := hF.1 b hb
  rwa [← bool_demorgan_join hL hB haL hbL, bool_compl_compl hL hB (join_mem hL haL hbL)] at hmc

/-- LATTICE4:33 (Th33): A Field of BL is closed under implication. -/
theorem th33 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {F a b : TarskiSet.{u}} (hF : isField BL F) (ha : a ∈ F) (hb : b ∈ F) :
    FILTER_0.impl BL a b ∈ F := by
  rw [bool_impl_eq hL hB (hF.1 a ha) (hF.1 b hb)]
  exact th32 hL hB hF (hF.2.2 a a ha ha).2 hb

/-- LATTICE4:34 (Th34): the carrier of BL is a Field of BL. -/
theorem th34 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL) :
    isField BL BL.carrier :=
  ⟨fun _ h => h, ne_empty_of_isLattice hL, fun _ _ ha hb =>
    ⟨meet_mem hL ha hb, (LATTICES.compl_spec hB.2.1 ha).1⟩⟩

/-- LATTICE4:35 (Th35): Every Field of BL is a ClosedSubset of BL. -/
theorem th35 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {F : TarskiSet.{u}} (hF : isField BL F) :
    isClosedSubset BL F :=
  ⟨hF.1, fun _ _ _ _ ha hb => (hF.2.2 _ _ ha hb).1, fun _ _ _ _ ha hb => th32 hL hB hF ha hb⟩

/-- LATTICE4:def 10 (Def10): field_by A, the smallest Field of BL containing A. -/
noncomputable def fieldBy (BL : LATTICES.LattStr.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  SETFAM_1.meet (sep (ZFMISC_1.bool BL.carrier) (fun F => isField BL F ∧ A ⊆ F))

theorem fieldBy_isField {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {A : TarskiSet.{u}} (hA : A ⊆ BL.carrier) :
    isField BL (fieldBy BL A) := by
  let SF := sep (ZFMISC_1.bool BL.carrier) (fun F => isField BL F ∧ A ⊆ F)
  have hCarrIn : BL.carrier ∈ SF :=
    mem_sep_iff.mpr ⟨(ZFMISC_1.def1 _ _).mpr fun _ h => h, th34 hL hB, hA⟩
  have hSFne : SF ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hCarrIn)
  have hSub : fieldBy BL A ⊆ BL.carrier := SETFAM_1.th3 hCarrIn
  have hBotIn : LATTICES.Bottom BL.toMeetSemiLattStr ∈ fieldBy BL A := by
    refine (SETFAM_1.def1 hSFne).mpr fun F hF => ?_
    have hFf := (mem_sep_iff.mp hF).2.1
    obtain ⟨x, hx⟩ := XBOOLE_0.th7 hFf.2.1
    have hxc := (hFf.2.2 x x hx hx).2
    have hxm := (hFf.2.2 x _ hx hxc).1
    have hspec := LATTICES.compl_spec hB.2.1 (hFf.1 x hx)
    rwa [hspec.2.2.2.2] at hxm
  have hNe : fieldBy BL A ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hBotIn)
  refine ⟨hSub, hNe, fun a b ha hb => ⟨?_, ?_⟩⟩
  · refine (SETFAM_1.def1 hSFne).mpr fun F hF => ?_
    have hFf := (mem_sep_iff.mp hF).2.1
    exact (hFf.2.2 a b ((SETFAM_1.def1 hSFne).mp ha F hF)
      ((SETFAM_1.def1 hSFne).mp hb F hF)).1
  · refine (SETFAM_1.def1 hSFne).mpr fun F hF => ?_
    have hFf := (mem_sep_iff.mp hF).2.1
    exact (hFf.2.2 a a ((SETFAM_1.def1 hSFne).mp ha F hF)
      ((SETFAM_1.def1 hSFne).mp ha F hF)).2

theorem def10 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {A : TarskiSet.{u}} (hA : A ⊆ BL.carrier) :
    A ⊆ fieldBy BL A ∧ ∀ F, isField BL F → A ⊆ F → fieldBy BL A ⊆ F := by
  let SF := sep (ZFMISC_1.bool BL.carrier) (fun F => isField BL F ∧ A ⊆ F)
  have hCarrIn : BL.carrier ∈ SF :=
    mem_sep_iff.mpr ⟨(ZFMISC_1.def1 _ _).mpr fun _ h => h, th34 hL hB, hA⟩
  have hSFne : SF ≠ (∅ : TarskiSet.{u}) := fun h0 => not_mem_empty _ (h0 ▸ hCarrIn)
  refine ⟨fun x hx => (SETFAM_1.def1 hSFne).mpr fun F hF => (mem_sep_iff.mp hF).2.2 x hx,
    fun F hF hAF => SETFAM_1.th3 (mem_sep_iff.mpr ⟨(ZFMISC_1.def1 _ _).mpr hF.1, hF, hAF⟩)⟩

/-- LATTICE4:def 11 (Def11): SetImp A := { a => b | a ∈ A ∧ b ∈ A }. -/
noncomputable def SetImp (BL : LATTICES.LattStr.{u}) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  sep BL.carrier (fun x => ∃ p q, x = FILTER_0.impl BL p q ∧ p ∈ A ∧ q ∈ A)

/-- LATTICE4:36 (unlabeled): x ∈ SetImp A ↔ ∃ p q, x = p => q ∧ p ∈ A ∧ q ∈ A. -/
theorem th36 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {A x : TarskiSet.{u}} (hA : A ⊆ BL.carrier) :
    x ∈ SetImp BL A ↔ ∃ p q, x = FILTER_0.impl BL p q ∧ p ∈ A ∧ q ∈ A := by
  rw [SetImp, mem_sep_iff]
  refine ⟨fun h => h.2, fun ⟨p, q, hx, hp, hq⟩ => ⟨?_, p, q, hx, hp, hq⟩⟩
  rw [hx, bool_impl_eq hL hB (hA p hp) (hA q hq)]
  exact join_mem hL (LATTICES.compl_spec hB.2.1 (hA p hp)).1 (hA q hq)

/-- Cluster registration: for non-empty A ⊆ BL, SetImp A is non-empty. -/
theorem SetImp_isNonEmpty {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {A : TarskiSet.{u}} (hA : A ⊆ BL.carrier) (hAne : A ≠ (∅ : TarskiSet.{u})) :
    SetImp BL A ≠ (∅ : TarskiSet.{u}) := fun h0 => by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAne
  have hmem : FILTER_0.impl BL a a ∈ SetImp BL A := (th36 hL hB hA).mpr ⟨a, a, rfl, ha, ha⟩
  exact not_mem_empty _ (h0 ▸ hmem)

/-- LATTICE4:37 (Th37): c ∈ SetImp A ↔ ∃ p q, c = compl p \/ q ∧ p ∈ A ∧ q ∈ A. -/
theorem th37 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {A c : TarskiSet.{u}} (hA : A ⊆ BL.carrier) :
    c ∈ SetImp BL A ↔
      ∃ p q, c = LATTICES.join BL.toJoinSemiLattStr (LATTICES.compl BL p) q ∧ p ∈ A ∧ q ∈ A := by
  rw [th36 hL hB hA]
  constructor
  · rintro ⟨p, q, rfl, hp, hq⟩
    exact ⟨p, q, bool_impl_eq hL hB (hA p hp) (hA q hq), hp, hq⟩
  · rintro ⟨p, q, rfl, hp, hq⟩
    exact ⟨p, q, (bool_impl_eq hL hB (hA p hp) (hA q hq)).symm, hp, hq⟩

/-- LATTICE4:def 12 (Def12): comp BL, the complement function a ↦ compl a. -/
noncomputable def compMap (BL : LATTICES.LattStr.{u}) : TarskiSet.{u} :=
  sep (ZFMISC_1.product BL.carrier BL.carrier)
    (fun p => ∃ a, a ∈ BL.carrier ∧ p = TARSKI.pair a (LATTICES.compl BL a))

theorem compMap_isFunctionOf {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL) :
    FUNCT_2.isFunctionOf (compMap BL) BL.carrier BL.carrier := by
  have hne := ne_empty_of_isLattice hL
  have hSub : compMap BL ⊆ ZFMISC_1.product BL.carrier BL.carrier := fun _ hp => (mem_sep_iff.mp hp).1
  have hRel : RELAT_1.isRelation (compMap BL) := fun p hp => by
    obtain ⟨a, _, rfl⟩ := (mem_sep_iff.mp hp).2
    exact ⟨a, LATTICES.compl BL a, rfl⟩
  have hFun : FUNCT_1.isFunction (compMap BL) := ⟨hRel, fun x y1 y2 h1 h2 => by
    obtain ⟨a1, _, he1⟩ := (mem_sep_iff.mp h1).2
    obtain ⟨a2, _, he2⟩ := (mem_sep_iff.mp h2).2
    have ⟨hx1, hy1⟩ := TARSKI.pair_inj.mp he1
    have ⟨hx2, hy2⟩ := TARSKI.pair_inj.mp he2
    rw [hy1, hy2, ← hx1, hx2]⟩
  have hDom : RELAT_1.dom (compMap BL) = BL.carrier := set_eq fun a => ⟨fun ha => by
    obtain ⟨y, hy⟩ := (RELAT_1.dom_iff _ a).mp ha
    obtain ⟨a', ha', he⟩ := (mem_sep_iff.mp hy).2
    exact (TARSKI.pair_inj.mp he).1 ▸ ha', fun ha =>
    (RELAT_1.dom_iff _ a).mpr ⟨LATTICES.compl BL a, mem_sep_iff.mpr
      ⟨ZFMISC_1.th87.mpr ⟨ha, (LATTICES.compl_spec hB.2.1 ha).1⟩, a, ha, rfl⟩⟩⟩
  exact ⟨⟨hFun, hSub⟩, fun _ => hDom, fun h0 => False.elim (hne h0)⟩

theorem def12 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {a : TarskiSet.{u}} (ha : a ∈ BL.carrier) :
    FUNCT_1.apply (compMap BL) a = LATTICES.compl BL a := by
  have hf := compMap_isFunctionOf hL hB
  have hpair : TARSKI.pair a (LATTICES.compl BL a) ∈ compMap BL :=
    mem_sep_iff.mpr ⟨ZFMISC_1.th87.mpr ⟨ha, (LATTICES.compl_spec hB.2.1 ha).1⟩, a, ha, rfl⟩
  exact (((FUNCT_1.th1 hf.1.1.2).mp hpair).2).symm

/-- LATTICE4:38 (Th38): FinJoin(B ∪ {.b.}, comp BL) = FinJoin(B, comp BL) \/ compl b. -/
theorem th38 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {B b : TarskiSet.{u}} (hBF : B ∈ FINSUB_1.Fin BL.carrier) (hb : b ∈ BL.carrier) :
    LATTICE2.FinJoin BL (ne_empty_of_isLattice hL) (union_mem_Fin hBF (singleton_mem_Fin hb)) (compMap BL) =
      LATTICES.join BL.toJoinSemiLattStr
        (LATTICE2.FinJoin BL (ne_empty_of_isLattice hL) hBF (compMap BL))
        (LATTICES.compl BL b) := by
  have h1 := th13 hL hB.1.1 (ne_empty_of_isLattice hL) hBF hb (compMap_isFunctionOf hL hB)
  rwa [def12 hL hB hb] at h1

/-- LATTICE4:39 (unlabeled): compl (FinJoin B) = FinMeet(B, comp BL). -/
theorem th39 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {B : TarskiSet.{u}} (hBF : B ∈ FINSUB_1.Fin BL.carrier) :
    LATTICES.compl BL (FinJoinId BL (ne_empty_of_isLattice hL) hBF) =
      LATTICE2.FinMeet BL (ne_empty_of_isLattice hL) hBF (compMap BL) := by
  have hne := ne_empty_of_isLattice hL
  refine SETWISEO.FinSubInd3 hne
    (fun C => ∀ (hC : C ∈ FINSUB_1.Fin BL.carrier),
      LATTICES.compl BL (FinJoinId BL hne hC) = LATTICE2.FinMeet BL hne hC (compMap BL))
    (fun h0F => by
      have hLhs : FinJoinId BL hne h0F = LATTICES.Bottom BL.toMeetSemiLattStr := th16 hL hB.1.1
      have hR : LATTICE2.FinMeet BL hne h0F (compMap BL) = LATTICES.Top BL.toJoinSemiLattStr :=
        lm2 hL hB.1.2 hne (compMap_isFunctionOf hL hB)
      rw [hLhs, hR, th30 hL hB])
    (fun C b hC hb ih hCb => by
      have hLhs : FinJoinId BL hne hCb =
          LATTICES.join BL.toJoinSemiLattStr (FinJoinId BL hne hC) b := th14 hL hB.1.1 hC hb
      have hR : LATTICE2.FinMeet BL hne hCb (compMap BL) =
          LATTICES.meet BL.toMeetSemiLattStr (LATTICE2.FinMeet BL hne hC (compMap BL)) (LATTICES.compl BL b) := by
        have hM := th20 hL hB.1.2 hne hC hb (compMap_isFunctionOf hL hB)
        rwa [def12 hL hB hb] at hM
      rw [hLhs, hR, bool_demorgan_join hL hB (FinJoinId_mem hne hC) hb, ih hC])
    B hBF hBF

/-- LATTICE4:40 (unlabeled): FinMeet(B ∪ {.b.}, comp BL) = FinMeet(B, comp BL) /\ compl b. -/
theorem th40 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {B b : TarskiSet.{u}} (hBF : B ∈ FINSUB_1.Fin BL.carrier) (hb : b ∈ BL.carrier) :
    LATTICE2.FinMeet BL (ne_empty_of_isLattice hL) (union_mem_Fin hBF (singleton_mem_Fin hb)) (compMap BL) =
      LATTICES.meet BL.toMeetSemiLattStr
        (LATTICE2.FinMeet BL (ne_empty_of_isLattice hL) hBF (compMap BL))
        (LATTICES.compl BL b) := by
  have h1 := th20 hL hB.1.2 (ne_empty_of_isLattice hL) hBF hb (compMap_isFunctionOf hL hB)
  rwa [def12 hL hB hb] at h1

/-- LATTICE4:41 (Th41): compl (FinMeet B) = FinJoin(B, comp BL). -/
theorem th41 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {B : TarskiSet.{u}} (hBF : B ∈ FINSUB_1.Fin BL.carrier) :
    LATTICES.compl BL (FinMeetId BL (ne_empty_of_isLattice hL) hBF) =
      LATTICE2.FinJoin BL (ne_empty_of_isLattice hL) hBF (compMap BL) := by
  have hne := ne_empty_of_isLattice hL
  refine SETWISEO.FinSubInd3 hne
    (fun C => ∀ (hC : C ∈ FINSUB_1.Fin BL.carrier),
      LATTICES.compl BL (FinMeetId BL hne hC) = LATTICE2.FinJoin BL hne hC (compMap BL))
    (fun h0F => by
      have hLhs : FinMeetId BL hne h0F = LATTICES.Top BL.toJoinSemiLattStr := th19 hL hB.1.2
      have hR : LATTICE2.FinJoin BL hne h0F (compMap BL) = LATTICES.Bottom BL.toMeetSemiLattStr :=
        lm1 hL hB.1.1 hne (compMap_isFunctionOf hL hB)
      rw [hLhs, hR, th29 hL hB])
    (fun C b hC hb ih hCb => by
      have hLhs : FinMeetId BL hne hCb =
          LATTICES.meet BL.toMeetSemiLattStr (FinMeetId BL hne hC) b := th21 hL hB.1.2 hC hb
      have hR : LATTICE2.FinJoin BL hne hCb (compMap BL) =
          LATTICES.join BL.toJoinSemiLattStr (LATTICE2.FinJoin BL hne hC (compMap BL)) (LATTICES.compl BL b) :=
        th38 hL hB hC hb
      rw [hLhs, hR, bool_demorgan_meet hL hB (FinMeetId_mem hne hC) hb, ih hC])
    B hBF hBF

private theorem finMeet_join_imp_compl {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {AF : TarskiSet.{u}} (hAF : isClosedSubset BL AF)
    {B0 p q : TarskiSet.{u}} (hB0F : B0 ∈ FINSUB_1.Fin BL.carrier) (hB0Sub : B0 ⊆ SetImp BL AF)
    (hp : p ∈ AF) (hq : q ∈ AF) :
    ∃ (B' : TarskiSet.{u}) (hB'F : B' ∈ FINSUB_1.Fin BL.carrier),
      B' ⊆ SetImp BL AF ∧
      LATTICES.join BL.toJoinSemiLattStr (FinMeetId BL (ne_empty_of_isLattice hL) hB0F)
        (LATTICES.meet BL.toMeetSemiLattStr p (LATTICES.compl BL q)) =
      FinMeetId BL (ne_empty_of_isLattice hL) hB'F := by
  have hD := hB.2.2; have hne := ne_empty_of_isLattice hL
  have hpL := hAF.1 p hp; have hqL := hAF.1 q hq
  have hqcL := (LATTICES.compl_spec hB.2.1 hqL).1
  have hM0 := FinMeetId_mem hne hB0F
  have hSplit : LATTICES.join BL.toJoinSemiLattStr (FinMeetId BL hne hB0F)
      (LATTICES.meet BL.toMeetSemiLattStr p (LATTICES.compl BL q)) =
      LATTICES.meet BL.toMeetSemiLattStr
        (LATTICES.join BL.toJoinSemiLattStr (FinMeetId BL hne hB0F) p)
        (LATTICES.join BL.toJoinSemiLattStr (FinMeetId BL hne hB0F) (LATTICES.compl BL q)) :=
    LATTICES.th11 hL hD hM0 hpL hqcL
  let g1 := FUNCOP_1.appliedRight BL.L_join (RELAT_1.id BL.carrier) p
  let g2 := FUNCOP_1.appliedRight BL.L_join (RELAT_1.id BL.carrier) (LATTICES.compl BL q)
  have hg1 : FUNCT_2.isFunctionOf g1 BL.carrier BL.carrier :=
    FUNCOP_1.appliedRight_isFunctionOf hne BL.hJoin (id_isFunctionOf BL.carrier) (SUBSET_1.isElement_of hpL)
  have hg2 : FUNCT_2.isFunctionOf g2 BL.carrier BL.carrier :=
    FUNCOP_1.appliedRight_isFunctionOf hne BL.hJoin (id_isFunctionOf BL.carrier) (SUBSET_1.isElement_of hqcL)
  have hB1F := SETWISEO.lm1_aux hB0F hg1
  have hB2F := SETWISEO.lm1_aux hB0F hg2
  have hEq1 := th25 hL hD hB.1.2 hB0F hpL
  have hEq2 := th25 hL hD hB.1.2 hB0F hqcL
  have hSub1 : RELAT_1.image g1 B0 ⊆ SetImp BL AF := by
    intro y hy
    obtain ⟨x, _, hxB0, rfl⟩ := (FUNCT_1.def6 hg1.1.1.2).mp hy
    have hxL := mem_of_Fin hB0F hxB0
    have h48 := FUNCOP_1.th48 hne hne BL.hJoin (id_isFunctionOf BL.carrier) (SUBSET_1.isElement_of hpL) hxL
    rw [FUNCT_1.id_apply hxL] at h48
    obtain ⟨r, s, rfl, hr, hs⟩ := (th37 hL hB hAF.1).mp (hB0Sub x hxB0)
    have hrL := hAF.1 r hr; have hsL := hAF.1 s hs
    have hrcL := (LATTICES.compl_spec hB.2.1 hrL).1
    rw [h48]
    change LATTICES.join BL.toJoinSemiLattStr (LATTICES.join BL.toJoinSemiLattStr (LATTICES.compl BL r) s) p ∈ SetImp BL AF
    rw [← hL.2.2.1 _ s p hrcL hsL hpL]
    exact (th37 hL hB hAF.1).mpr ⟨r, LATTICES.join BL.toJoinSemiLattStr s p, rfl, hr, hAF.2.2 s p hsL hpL hs hp⟩
  have hSub2 : RELAT_1.image g2 B0 ⊆ SetImp BL AF := by
    intro y hy
    obtain ⟨x, _, hxB0, rfl⟩ := (FUNCT_1.def6 hg2.1.1.2).mp hy
    have hxL := mem_of_Fin hB0F hxB0
    have h48 := FUNCOP_1.th48 hne hne BL.hJoin (id_isFunctionOf BL.carrier) (SUBSET_1.isElement_of hqcL) hxL
    rw [FUNCT_1.id_apply hxL] at h48
    obtain ⟨r, s, rfl, hr, hs⟩ := (th37 hL hB hAF.1).mp (hB0Sub x hxB0)
    have hrL := hAF.1 r hr; have hsL := hAF.1 s hs
    have hrcL := (LATTICES.compl_spec hB.2.1 hrL).1
    rw [h48]
    change LATTICES.join BL.toJoinSemiLattStr (LATTICES.join BL.toJoinSemiLattStr (LATTICES.compl BL r) s) (LATTICES.compl BL q) ∈ SetImp BL AF
    rw [hL.2.1 _ s hrcL hsL, ← hL.2.2.1 s _ _ hsL hrcL hqcL,
        hL.2.1 s _ hsL (join_mem hL hrcL hqcL), ← bool_demorgan_meet hL hB hrL hqL]
    exact (th37 hL hB hAF.1).mpr ⟨LATTICES.meet BL.toMeetSemiLattStr r q, s, rfl, hAF.2.1 r q hrL hqL hr hq, hs⟩
  refine ⟨RELAT_1.image g1 B0 ∪ RELAT_1.image g2 B0, union_mem_Fin hB1F hB2F,
    XBOOLE_1.th8 hSub1 hSub2, ?_⟩
  rw [hSplit, hEq1, hEq2, th23 hL hB.1.2 hB1F hB2F]

/-- LATTICE4:42 (Th42): For a non-empty ClosedSubset AF of BL with Bottom BL ∈ AF and Top BL ∈ AF,
    if B ⊆ SetImp AF is finite, then ∃ finite B0 ⊆ SetImp AF with FinJoin(B, comp BL) = FinMeet B0. -/
theorem th42 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {AF B : TarskiSet.{u}} (hAF : isClosedSubset BL AF)
    (hbotAF : LATTICES.Bottom BL.toMeetSemiLattStr ∈ AF) (htopAF : LATTICES.Top BL.toJoinSemiLattStr ∈ AF)
    (hBF : B ∈ FINSUB_1.Fin BL.carrier) (hBSub : B ⊆ SetImp BL AF) :
    ∃ (B0 : TarskiSet.{u}) (hB0F : B0 ∈ FINSUB_1.Fin BL.carrier),
      B0 ⊆ SetImp BL AF ∧
      LATTICE2.FinJoin BL (ne_empty_of_isLattice hL) hBF (compMap BL) =
        FinMeetId BL (ne_empty_of_isLattice hL) hB0F := by
  have hne := ne_empty_of_isLattice hL
  refine SETWISEO.FinSubInd3 hne
    (fun C => ∀ (hC : C ∈ FINSUB_1.Fin BL.carrier), C ⊆ SetImp BL AF →
      ∃ (B0 : TarskiSet.{u}) (hB0F : B0 ∈ FINSUB_1.Fin BL.carrier),
        B0 ⊆ SetImp BL AF ∧ LATTICE2.FinJoin BL hne hC (compMap BL) = FinMeetId BL hne hB0F)
    (fun h0F _ => by
      have hBotInSetImp : LATTICES.Bottom BL.toMeetSemiLattStr ∈ SetImp BL AF := by
        refine (th37 hL hB hAF.1).mpr ⟨LATTICES.Top BL.toJoinSemiLattStr, LATTICES.Bottom BL.toMeetSemiLattStr, ?_, htopAF, hbotAF⟩
        rw [th29 hL hB, LATTICES.join_idem hL.1 hL.2.2.2.1 hL.2.2.2.2.2.2 hL.2.2.2.2.1 (LATTICES.Bottom_spec hB.1.1).1]
      refine ⟨TARSKI.singleton (LATTICES.Bottom BL.toMeetSemiLattStr),
        singleton_mem_Fin (LATTICES.Bottom_spec hB.1.1).1,
        fun _ hx => singleton_iff.mp hx ▸ hBotInSetImp, ?_⟩
      exact (lm1 hL hB.1.1 hne (compMap_isFunctionOf hL hB)).trans
        (th10 hL (LATTICES.Bottom_spec hB.1.1).1).symm)
    (fun C b hC hb ih hCb hCbSub => by
      have hCSub : C ⊆ SetImp BL AF := fun x hx => hCbSub x ((XBOOLE_0.def3 C _ x).mpr (Or.inl hx))
      have hbIn : b ∈ SetImp BL AF := hCbSub b ((XBOOLE_0.def3 C _ b).mpr (Or.inr (singleton_iff.mpr rfl)))
      obtain ⟨B0, hB0F, hB0Sub, hEqC⟩ := ih hC hCSub
      obtain ⟨p, q, rfl, hp, hq⟩ := (th37 hL hB hAF.1).mp hbIn
      have hpL := hAF.1 p hp; have hqL := hAF.1 q hq
      have hpcL := (LATTICES.compl_spec hB.2.1 hpL).1
      have hStep : LATTICE2.FinJoin BL hne hCb (compMap BL) =
          LATTICES.join BL.toJoinSemiLattStr (FinMeetId BL hne hB0F)
            (LATTICES.meet BL.toMeetSemiLattStr p (LATTICES.compl BL q)) := by
        have h38 := th38 hL hB hC hb
        rw [h38, hEqC, bool_demorgan_join hL hB hpcL hqL, bool_compl_compl hL hB hpL]
      obtain ⟨B', hB'F, hB'Sub, hEqB'⟩ := finMeet_join_imp_compl hL hB hAF hB0F hB0Sub hp hq
      exact ⟨B', hB'F, hB'Sub, hStep.trans hEqB'⟩)
    B hBF hBF hBSub

/-- LATTICE4:43 (unlabeled): For a non-empty ClosedSubset AF of BL with Bottom BL ∈ AF and
    Top BL ∈ AF, { FinMeet B | finite B ⊆ SetImp AF } = field_by AF. -/
theorem th43 {BL : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice BL) (hB : LATTICES.isBoolean BL)
    {AF : TarskiSet.{u}} (hAF : isClosedSubset BL AF)
    (hbotAF : LATTICES.Bottom BL.toMeetSemiLattStr ∈ AF) (htopAF : LATTICES.Top BL.toJoinSemiLattStr ∈ AF) :
    sep BL.carrier (fun x =>
      ∃ (B : TarskiSet.{u}) (hBF : B ∈ FINSUB_1.Fin BL.carrier),
        B ⊆ SetImp BL AF ∧ x = FinMeetId BL (ne_empty_of_isLattice hL) hBF) =
    fieldBy BL AF := by
  have hne := ne_empty_of_isLattice hL
  let K := sep BL.carrier (fun x =>
    ∃ (B : TarskiSet.{u}) (hBF : B ∈ FINSUB_1.Fin BL.carrier),
      B ⊆ SetImp BL AF ∧ x = FinMeetId BL hne hBF)
  have hKsub : K ⊆ BL.carrier := fun _ hx => (mem_sep_iff.mp hx).1
  have hAFsubK : AF ⊆ K := by
    intro a ha
    have haL := hAF.1 a ha
    have haIn : a ∈ SetImp BL AF := by
      refine (th37 hL hB hAF.1).mpr ⟨LATTICES.Top BL.toJoinSemiLattStr, a, ?_, htopAF, ha⟩
      rw [th29 hL hB, LATTICES.th16 hL hB.1.1 haL]
    exact mem_sep_iff.mpr ⟨haL, TARSKI.singleton a, singleton_mem_Fin haL,
      fun _ hx => singleton_iff.mp hx ▸ haIn, (th10 hL haL).symm⟩
  have hKne : K ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    not_mem_empty _ (h0 ▸ hAFsubK _ hbotAF)
  have hKfield : isField BL K := by
    refine ⟨hKsub, hKne, fun a b ha hb => ⟨?_, ?_⟩⟩
    · obtain ⟨haL, B1, hB1F, hB1Sub, rfl⟩ := mem_sep_iff.mp ha
      obtain ⟨hbL, B2, hB2F, hB2Sub, rfl⟩ := mem_sep_iff.mp hb
      exact mem_sep_iff.mpr ⟨meet_mem hL haL hbL, B1 ∪ B2, union_mem_Fin hB1F hB2F,
        XBOOLE_1.th8 hB1Sub hB2Sub, th23 hL hB.1.2 hB1F hB2F⟩
    · obtain ⟨haL, B1, hB1F, hB1Sub, rfl⟩ := mem_sep_iff.mp ha
      obtain ⟨B0, hB0F, hB0Sub, hEq⟩ := th42 hL hB hAF hbotAF htopAF hB1F hB1Sub
      exact mem_sep_iff.mpr ⟨(LATTICES.compl_spec hB.2.1 haL).1, B0, hB0F, hB0Sub,
        (th41 hL hB hB1F).trans hEq⟩
  have hDef10 := def10 hL hB hAF.1
  refine XBOOLE_0.def10.mpr ⟨?_, hDef10.2 K hKfield hAFsubK⟩
  intro x hx
  obtain ⟨_, B1, hB1F, hB1Sub, rfl⟩ := mem_sep_iff.mp hx
  have hFbyField := fieldBy_isField hL hB hAF.1
  have hFbyClosed := th35 hL hB hFbyField
  have hTopIn : LATTICES.Top BL.toJoinSemiLattStr ∈ fieldBy BL AF := hDef10.1 _ htopAF
  have hSetImpSub : SetImp BL AF ⊆ fieldBy BL AF := by
    intro y hy
    obtain ⟨p, q, rfl, hp, hq⟩ := (th36 hL hB hAF.1).mp hy
    exact th33 hL hB hFbyField (hDef10.1 p hp) (hDef10.1 q hq)
  exact th24 hL hB.1.2 hFbyClosed hTopIn hB1F (XBOOLE_1.th1 hB1Sub hSetImpSub)

end LATTICE4