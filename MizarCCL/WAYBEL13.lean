module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SETFAM_1
public import MizarCCL.FINSET_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.CARD_3
public import MizarCCL.STRUCT_0
public import MizarCCL.ORDERS_2
public import MizarCCL.LATTICE3
public import MizarCCL.ORDERS_3
public import MizarCCL.YELLOW_0
public import MizarCCL.WAYBEL_0
public import MizarCCL.YELLOW_1
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_1
public import MizarCCL.WAYBEL_3
public import MizarCCL.WAYBEL_5
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL10

/-
Copyright (c) 1997-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# WAYBEL13 — Algebraic and Arithmetic Lattices

1–1 translation of Mizar `WAYBEL13` (Robert Milewski, 1997) into standalone Lean 4 over `TarskiSet`.
-/

@[expose] public section

namespace WAYBEL13

universe u

open ORDERS_2 (RelStr)

private theorem BoolePoset_le {X a b : TarskiSet.{u}} :
    ORDERS_2.le (YELLOW_1.BoolePoset X) a b ↔ a ⊆ X ∧ b ⊆ X ∧ a ⊆ b := by
  rw [YELLOW_1.th4 X, YELLOW_1.InclPoset_le, ZFMISC_1.def1, ZFMISC_1.def1]

private theorem BoolePoset_inf {X Y : TarskiSet.{u}}
    (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier) (hYne : Y ≠ (∅ : TarskiSet.{u})) :
    YELLOW_0.inf Y (YELLOW_1.BoolePoset X) = SETFAM_1.meet Y :=
  YELLOW_1.th20 hYne hY

private theorem BoolePoset_sup {X Y : TarskiSet.{u}}
    (hY : Y ⊆ (YELLOW_1.BoolePoset X).carrier) :
    YELLOW_0.sup Y (YELLOW_1.BoolePoset X) = TARSKI.union Y :=
  YELLOW_1.th21 hY

private theorem downarrowPt_isIdeal {L : RelStr.{u}}
    (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L)
    {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isIdeal L (WAYBEL_0.downarrowPt L x) := by
  refine ⟨WAYBEL_0.downarrow_sub L _, fun h0 => ?_, ?_, ?_⟩
  · exact (XBOOLE_0.empty_iff x).mp (h0 ▸ (WAYBEL_0.th17 hx hx).mpr (hr x hx))
  · intro a b haL hbL ha hba
    exact (WAYBEL_0.th17 hx hbL).mpr (ht b a x hbL haL hx hba ((WAYBEL_0.th17 hx haL).mp ha))
  · intro a b haL hbL ha hb
    exact ⟨x, hx, (WAYBEL_0.th17 hx hx).mpr (hr x hx),
      (WAYBEL_0.th17 hx haL).mp ha, (WAYBEL_0.th17 hx hbL).mp hb⟩

private theorem Bottom_mem {L : RelStr.{u}}
    (hlb : YELLOW_0.isLowerBounded L) (ha : ORDERS_2.isAntisymmetric L) :
    YELLOW_0.Bottom L ∈ L.carrier :=
  (YELLOW_0.def9 (YELLOW_0.th42 hlb ha).1).1

private theorem rng_sub_cod {f A B : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A B) :
    RELAT_1.rng f ⊆ B := fun y hy => by
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp hy
  have hxy : TARSKI.pair x (FUNCT_1.apply f x) ∈ f := (FUNCT_1.def2 (f := f) (x := x)).1 hxdom
  obtain ⟨_, b, _, hb, heq⟩ := (ZFMISC_1.def2 A B _).mp (hf.1.2 _ hxy)
  exact (TARSKI.pair_inj.mp heq).2 ▸ hb

private theorem lift_cod {f A B C : TarskiSet.{u}}
    (hBne : B ≠ (∅ : TarskiSet.{u})) (hBC : B ⊆ C)
    (hf : FUNCT_2.isFunctionOf f A B) : FUNCT_2.isFunctionOf f A C := by
  have hCne : C ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hBne
    exact (XBOOLE_0.empty_iff b).mp (h0 ▸ hBC b hb)
  refine ⟨⟨hf.1.1, fun p hp => ?_⟩, fun _ => hf.2.1 hBne, fun h0 => False.elim (hCne h0)⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 A B p).mp (hf.1.2 p hp)
  exact (ZFMISC_1.def2 A C _).mpr ⟨a, b, ha, hBC b hb, rfl⟩

/-! ## Preliminaries (`Th1`–`Th5`) -/

/-- `WAYBEL13:1` (`Th1`) — `x ≤ y → compactbelow x ⊆ compactbelow y`. -/
theorem th1 {L : RelStr.{u}} (ht : ORDERS_2.isTransitive L)
    {x y : TarskiSet.{u}} (hx : x ∈ L.carrier) (hy : y ∈ L.carrier)
    (hxy : ORDERS_2.le L x y) :
    WAYBEL_8.compactbelow L x ⊆ WAYBEL_8.compactbelow L y := by
  intro z hz
  have ⟨hzL, hzx, hzc⟩ := (AXIOMS.sep_iff _ _ z).mp hz
  exact (WAYBEL_8.th4 hzL).mpr ⟨ht z x y hzL hx hy hzx hxy, hzc⟩

/-- `WAYBEL13:2` (`Th2`) — `compactbelow x ⊆ (CompactSublatt L).carrier`. -/
theorem th2 {L : RelStr.{u}} (x : TarskiSet.{u}) :
    WAYBEL_8.compactbelow L x ⊆ (WAYBEL_8.CompactSublatt L).carrier := fun z hz => by
  have ⟨hzL, _, hzc⟩ := (AXIOMS.sep_iff _ _ z).mp hz
  exact (AXIOMS.sep_iff _ _ z).mpr ⟨hzL, hzc⟩

/-- `WAYBEL13:3` (`Th3`) — a subset of a `SubRelStr` `S` of `L` is a subset of `L`. -/
theorem th3 {L S : RelStr.{u}} (hS : YELLOW_0.isSubRelStr L S) {X : TarskiSet.{u}}
    (hX : X ⊆ S.carrier) : X ⊆ L.carrier :=
  XBOOLE_1.th1 hX hS.1

/-- `WAYBEL13:4` (`Th4`) — in a non-empty `with_suprema` `RelStr` `L`,
`L.carrier` is an `Ideal` of `L`. -/
theorem th4 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hS : LATTICE3.withSuprema L) :
    WAYBEL_0.isIdeal L L.carrier := by
  refine ⟨fun _ h => h, hLne, fun _ _ _ hy _ _ => hy, ?_⟩
  intro x y hx hy _ _
  have hs := LATTICE3.posetJoin_spec hS hx hy
  exact ⟨LATTICE3.posetJoin L x y, hs.1, hs.1, hs.2.1, hs.2.2.1⟩

/-- `WAYBEL13:5` (`Th5`) — if `L1 = L2` as `RelStr`s, then `CompactSublatt L1` and `CompactSublatt L2`
have the same carrier. -/
theorem th5 {L1 L2 : RelStr.{u}} (heq : L1 = L2) :
    (WAYBEL_8.CompactSublatt L1).carrier = (WAYBEL_8.CompactSublatt L2).carrier := by
  rw [heq]

/-! ## Algebraic and Arithmetic Lattices (`Th6`–`Th17`) -/

/-- `WAYBEL13:6` (`Th6`, Corollary 4.10) — every `CLSubFrame` `S` of a complete algebraic lattice `L`
is algebraic. -/
theorem th6 {L S : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hC : LATTICE3.isCompletePoset L)
    (halg : WAYBEL_8.isAlgebraic L) (hCL : WAYBEL_5.isCLSubFrame L S) :
    WAYBEL_8.isAlgebraic S := by
  have hP := hL.2.2
  have hcs : WAYBEL10.isClosureSystem L S := ⟨⟨hCL.1, hCL.2.1⟩, hCL.2.2.2.1⟩
  have hD5 := WAYBEL10.def5 (S := S) hLne hP hC
  have hclo := WAYBEL10.closureOp_isClosure hLne hP hC hcs
  have hdsp := WAYBEL10.closureOp_isDirectedSupsPreserving hLne hP hC hcs hCL.2.2.2.2
  have hIm : YELLOW_2.Image L (WAYBEL10.closureOp L S) = S := WAYBEL10.th18 hLne hP hC hcs
  have hIm_alg : WAYBEL_8.isAlgebraic (YELLOW_2.Image L (WAYBEL10.closureOp L S)) :=
    (WAYBEL_8.th24 hL halg hLne hD5.1 hclo hdsp).2
  rwa [hIm] at hIm_alg

/-- `WAYBEL13:7` (`Th7`, Examples 4.11(2)) — for a `CLSubFrame` `L` of `BoolePoset X`,
`E ∈ (CompactSublatt L).carrier` iff there is a finite `F ⊆ X` with `F ⊆ E` and
`E = meet { Y ∈ L.carrier | F ⊆ Y }`. -/
theorem th7 {X E : TarskiSet.{u}} {L : RelStr.{u}}
    (hCL : WAYBEL_5.isCLSubFrame (YELLOW_1.BoolePoset X) L) :
    E ∈ (WAYBEL_8.CompactSublatt L).carrier ↔
      ∃ F, F ∈ (YELLOW_1.BoolePoset X).carrier ∧ FINSET_1.isFinite F ∧
        E = SETFAM_1.meet (AXIOMS.sep L.carrier (fun Y => F ⊆ Y)) ∧ F ⊆ E := by
  have hB := WAYBEL_1.BoolePoset_isBoolean X
  have hBL : WAYBEL_0.isLATTICE (YELLOW_1.BoolePoset X) := hB.1
  have hBP : ORDERS_2.isPoset (YELLOW_1.BoolePoset X) := hBL.2.2
  have hBC : LATTICE3.isCompletePoset (YELLOW_1.BoolePoset X) := YELLOW_1.BoolePoset_complete X
  have hBne : ¬ STRUCT_0.isEmpty (YELLOW_1.BoolePoset X).toOneSorted := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBalg : WAYBEL_8.isAlgebraic (YELLOW_1.BoolePoset X) := WAYBEL_8.th31 X
  have hcs : WAYBEL10.isClosureSystem (YELLOW_1.BoolePoset X) L := ⟨⟨hCL.1, hCL.2.1⟩, hCL.2.2.2.1⟩
  let c := WAYBEL10.closureOp (YELLOW_1.BoolePoset X) L
  have hD5 := WAYBEL10.def5 (S := L) hBne hBP hBC
  have hclo := WAYBEL10.closureOp_isClosure hBne hBP hBC hcs
  have hdsp := WAYBEL10.closureOp_isDirectedSupsPreserving hBne hBP hBC hcs hCL.2.2.2.2
  have hIm : YELLOW_2.Image (YELLOW_1.BoolePoset X) c = L := WAYBEL10.th18 hBne hBP hBC hcs
  have h25 : RELAT_1.image c (WAYBEL_8.CompactSublatt (YELLOW_1.BoolePoset X)).carrier =
      (WAYBEL_8.CompactSublatt L).carrier := by
    rw [← hIm]; exact WAYBEL_8.th25 hBL hBalg hBne hD5.1 hclo hdsp
  have hX_in_L : X ∈ L.carrier := by
    have htop := hCL.2.2.2.1 ∅ XBOOLE_1.th2 (YELLOW_0.th17 hBC hBP.2.2 ∅).2
    have hinf_eq : YELLOW_0.inf (∅ : TarskiSet.{u}) (YELLOW_1.BoolePoset X) = X := by
      have hex := (YELLOW_0.th17 hBC hBP.2.2 (∅ : TarskiSet.{u})).2
      have hXmem : X ∈ (YELLOW_1.BoolePoset X).carrier := WAYBEL_8.th26.mpr (fun _ h => h)
      have h1 : ORDERS_2.le (YELLOW_1.BoolePoset X) (YELLOW_0.inf ∅ (YELLOW_1.BoolePoset X)) X :=
        BoolePoset_le.mpr ⟨WAYBEL_8.th26.mp (YELLOW_0.def10 hex).1, fun _ h => h, WAYBEL_8.th26.mp (YELLOW_0.def10 hex).1⟩
      have h2 : ORDERS_2.le (YELLOW_1.BoolePoset X) X (YELLOW_0.inf ∅ (YELLOW_1.BoolePoset X)) :=
        (YELLOW_0.def10 hex).2.2.1 X hXmem fun _ _ h0 => False.elim ((XBOOLE_0.empty_iff _).mp h0)
      exact hBP.2.2 _ _ (YELLOW_0.def10 hex).1 hXmem h1 h2
    rwa [hinf_eq] at htop
  have hc_val : ∀ F, F ∈ (YELLOW_1.BoolePoset X).carrier →
      FUNCT_1.apply c F = SETFAM_1.meet (AXIOMS.sep L.carrier (fun Y => F ⊆ Y)) := by
    intro F hF
    rw [hD5.2 F hF]
    have hset_eq : WAYBEL_0.uparrowPt (YELLOW_1.BoolePoset X) F ∩ L.carrier =
        AXIOMS.sep L.carrier (fun Y => F ⊆ Y) := by
      apply TARSKI.th1; intro Y
      rw [XBOOLE_0.def4, AXIOMS.sep_iff]
      constructor
      · intro ⟨hYUp, hYL⟩
        exact ⟨hYL, (BoolePoset_le.mp ((WAYBEL_0.th18 hF (hCL.1.1 Y hYL)).mp hYUp)).2.2⟩
      · intro ⟨hYL, hFY⟩
        exact ⟨(WAYBEL_0.th18 hF (hCL.1.1 Y hYL)).mpr
          (BoolePoset_le.mpr ⟨WAYBEL_8.th26.mp hF, WAYBEL_8.th26.mp (hCL.1.1 Y hYL), hFY⟩), hYL⟩
    rw [hset_eq]
    have hne : AXIOMS.sep L.carrier (fun Y => F ⊆ Y) ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      have hm : X ∈ AXIOMS.sep L.carrier (fun Y => F ⊆ Y) :=
        (AXIOMS.sep_iff _ _ X).mpr ⟨hX_in_L, WAYBEL_8.th26.mp hF⟩
      exact (XBOOLE_0.empty_iff X).mp (h0 ▸ hm)
    exact BoolePoset_inf (fun Y hY => hCL.1.1 Y ((AXIOMS.sep_iff _ _ Y).mp hY).1) hne
  rw [← h25]
  constructor
  · intro hE
    obtain ⟨F, hFdom, hFc, hFE⟩ := (FUNCT_1.def6 hD5.1.1.1.2).mp hE
    have hFB : F ∈ (YELLOW_1.BoolePoset X).carrier := (hD5.1.2.1 hBne) ▸ hFdom
    have hFfin : FINSET_1.isFinite F := (WAYBEL_8.th30 (WAYBEL_8.th26.mp hFB)).mp hFc
    have hE_eq : E = SETFAM_1.meet (AXIOMS.sep L.carrier (fun Y => F ⊆ Y)) := by
      rw [hFE, hc_val F hFB]
    have hFsubE : F ⊆ E := by
      rw [hFE]
      exact (BoolePoset_le.mp (WAYBEL10.th5 hBne hD5.1 hclo hFB)).2.2
    exact ⟨F, hFB, hFfin, hE_eq, hFsubE⟩
  · rintro ⟨F, hFB, hFfin, hE_eq, _⟩
    have hFc : F ∈ (WAYBEL_8.CompactSublatt (YELLOW_1.BoolePoset X)).carrier :=
      (WAYBEL_8.th30 (WAYBEL_8.th26.mp hFB)).mpr hFfin
    have hFE : E = FUNCT_1.apply c F := by rw [hc_val F hFB, hE_eq]
    exact (FUNCT_1.def6 hD5.1.1.1.2).mpr ⟨F, (hD5.1.2.1 hBne).symm ▸ hFB, hFc, hFE⟩

/-- `WAYBEL13:8` (`Th8`) — for a lower-bounded sup-semilattice `L`, `InclPoset (Ids L)`
is a `CLSubFrame` of `BoolePoset L.carrier`. -/
theorem th8 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L) :
    WAYBEL_5.isCLSubFrame (YELLOW_1.BoolePoset L.carrier) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
  have hIds_sub : WAYBEL_0.Ids L ⊆ (YELLOW_1.BoolePoset L.carrier).carrier := fun I hI =>
    WAYBEL_8.th26.mpr (YELLOW_2.th41.mp hI).1
  have hFull : YELLOW_0.isSubRelStr (YELLOW_1.BoolePoset L.carrier) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) ∧
      YELLOW_0.isFull (YELLOW_1.BoolePoset L.carrier) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
    rw [YELLOW_1.th4 L.carrier]
    have hIds_sub' : WAYBEL_0.Ids L ⊆ ZFMISC_1.bool L.carrier := fun I hI =>
      (ZFMISC_1.def1 L.carrier I).mpr (YELLOW_2.th41.mp hI).1
    refine ⟨⟨hIds_sub', fun p hp => ?_⟩, ?_⟩
    · obtain ⟨a, b, ha, hb, heq⟩ :=
        (ZFMISC_1.def2 _ _ p).mp ((YELLOW_1.InclPoset (WAYBEL_0.Ids L)).internalRel_rel p hp)
      subst heq
      have hab : a ⊆ b := (YELLOW_1.InclPoset_le.mp hp).2.2
      exact YELLOW_1.InclPoset_le.mpr ⟨hIds_sub' a ha, hIds_sub' b hb, hab⟩
    · exact YELLOW_1.InclPoset_rel_eq_restrict hIds_sub'
  have hIds_ne : ¬ STRUCT_0.isEmpty (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).toOneSorted :=
    YELLOW_2.Ids_nonempty hLne hP.1 hP.2.1
  have hInfs : YELLOW_0.isInfsInheriting (YELLOW_1.BoolePoset L.carrier) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
    intro X hX _
    by_cases hX0 : X = (∅ : TarskiSet.{u})
    · subst hX0
      have hBC := YELLOW_1.BoolePoset_complete L.carrier
      have hBP := (YELLOW_1.BoolePoset_nonempty_poset L.carrier).2
      have hex := (YELLOW_0.th17 hBC hBP.2.2 (∅ : TarskiSet.{u})).2
      have htop : YELLOW_0.inf (∅ : TarskiSet.{u}) (YELLOW_1.BoolePoset L.carrier) = L.carrier := by
        have hLm : L.carrier ∈ (YELLOW_1.BoolePoset L.carrier).carrier := WAYBEL_8.th26.mpr (fun _ h => h)
        exact hBP.2.2 _ _ (YELLOW_0.def10 hex).1 hLm
          (BoolePoset_le.mpr ⟨WAYBEL_8.th26.mp (YELLOW_0.def10 hex).1, fun _ h => h, WAYBEL_8.th26.mp (YELLOW_0.def10 hex).1⟩)
          ((YELLOW_0.def10 hex).2.2.1 L.carrier hLm fun _ _ h0 => False.elim ((XBOOLE_0.empty_iff _).mp h0))
      rw [htop]
      exact YELLOW_2.th41.mpr (th4 hLne hS)
    · rw [BoolePoset_inf (XBOOLE_1.th1 hX hIds_sub) hX0]
      refine YELLOW_2.th41.mpr ⟨?_, ?_, ?_, ?_⟩
      · intro z hz
        obtain ⟨I0, hI0⟩ := XBOOLE_0.th7 hX0
        exact (YELLOW_2.th41.mp (hX I0 hI0)).1 z ((SETFAM_1.def1 hX0).mp hz I0 hI0)
      · have hbot := Bottom_mem hlb hP.2.2
        have hbot_in : YELLOW_0.Bottom L ∈ SETFAM_1.meet X := by
          refine (SETFAM_1.def1 hX0).mpr fun I hIX => ?_
          have hIid := YELLOW_2.th41.mp (hX I hIX)
          obtain ⟨a, haI⟩ := XBOOLE_0.th7 hIid.2.1
          exact hIid.2.2.1 a (YELLOW_0.Bottom L) (hIid.1 a haI) hbot haI (YELLOW_0.th44 hlb hP.2.2 (hIid.1 a haI))
        intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hbot_in)
      · intro x y hxL hyL hxM hyx
        refine (SETFAM_1.def1 hX0).mpr fun I hIX => ?_
        exact (YELLOW_2.th41.mp (hX I hIX)).2.2.1 x y hxL hyL ((SETFAM_1.def1 hX0).mp hxM I hIX) hyx
      · intro x y hxL hyL hxM hyM
        have hs := LATTICE3.posetJoin_spec hS hxL hyL
        have hjoinM : LATTICE3.posetJoin L x y ∈ SETFAM_1.meet X := by
          refine (SETFAM_1.def1 hX0).mpr fun I hIX => ?_
          have hIid := YELLOW_2.th41.mp (hX I hIX)
          obtain ⟨z, hzL, hzI, hxz, hyz⟩ := hIid.2.2.2 x y hxL hyL
            ((SETFAM_1.def1 hX0).mp hxM I hIX) ((SETFAM_1.def1 hX0).mp hyM I hIX)
          exact hIid.2.2.1 z _ hzL hs.1 hzI (hs.2.2.2 z hzL hxz hyz)
        exact ⟨LATTICE3.posetJoin L x y, hs.1, hjoinM, hs.2.1, hs.2.2.1⟩
  have hDsup : WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.BoolePoset L.carrier) (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) := by
    intro X hX hXdir hXne _
    rw [BoolePoset_sup (XBOOLE_1.th1 hX hIds_sub)]
    refine YELLOW_2.th41.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨I, hzI, hIX⟩ := (TARSKI.def4 X z).mp hz
      exact (YELLOW_2.th41.mp (hX I hIX)).1 z hzI
    · obtain ⟨I0, hI0⟩ := XBOOLE_0.th7 hXne
      obtain ⟨a, haI0⟩ := XBOOLE_0.th7 (YELLOW_2.th41.mp (hX I0 hI0)).2.1
      intro h0
      exact (XBOOLE_0.empty_iff a).mp (h0 ▸ (TARSKI.def4 X a).mpr ⟨I0, haI0, hI0⟩)
    · intro x y hxL hyL hxU hyx
      obtain ⟨I, hxI, hIX⟩ := (TARSKI.def4 X x).mp hxU
      exact (TARSKI.def4 X y).mpr ⟨I, (YELLOW_2.th41.mp (hX I hIX)).2.2.1 x y hxL hyL hxI hyx, hIX⟩
    · intro x y hxL hyL hxU hyU
      obtain ⟨I1, hxI1, hI1X⟩ := (TARSKI.def4 X x).mp hxU
      obtain ⟨I2, hyI2, hI2X⟩ := (TARSKI.def4 X y).mp hyU
      obtain ⟨I3, hI3C, hI3X, h13, h23⟩ := hXdir I1 I2 (hX I1 hI1X) (hX I2 hI2X) hI1X hI2X
      have hxI3 : x ∈ I3 := (YELLOW_1.InclPoset_le.mp h13).2.2 x hxI1
      have hyI3 : y ∈ I3 := (YELLOW_1.InclPoset_le.mp h23).2.2 y hyI2
      obtain ⟨z, hzL, hzI3, hxz, hyz⟩ := (YELLOW_2.th41.mp hI3C).2.2.2 x y hxL hyL hxI3 hyI3
      exact ⟨z, hzL, (TARSKI.def4 X z).mpr ⟨I3, hzI3, hI3X⟩, hxz, hyz⟩
  exact ⟨hFull.1, hFull.2, hIds_ne, hInfs, hDsup⟩

/-- Cluster registration: existence of a principal ideal in a non-empty reflexive transitive `RelStr`. -/
theorem exists_principal_ideal {L : RelStr.{u}}
    (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hr : ORDERS_2.isReflexive L) (ht : ORDERS_2.isTransitive L) :
    ∃ I, WAYBEL_0.isIdeal L I ∧ WAYBEL_0.isPrincipalIdeal L I := by
  obtain ⟨x, hx⟩ := XBOOLE_0.th7 hLne
  exact ⟨WAYBEL_0.downarrowPt L x, downarrowPt_isIdeal hr ht hx,
    (WAYBEL_0.th48 hr ht (downarrowPt_isIdeal hr ht hx)).mpr ⟨x, hx, rfl⟩⟩

/-- `WAYBEL13:9` (`Th9`) — for a non-empty directed subset `X` of `InclPoset (Ids L)`,
`sup X = union X`. -/
theorem th9 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hS : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    {X : TarskiSet.{u}}
    (hX : X ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier)
    (hXne : X ≠ (∅ : TarskiSet.{u}))
    (hXdir : WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) X) :
    YELLOW_0.sup X (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) = TARSKI.union X := by
  have hCL := th8 hLne hP hS hlb
  have hB := YELLOW_1.BoolePoset_complete L.carrier
  have hBP := (YELLOW_1.BoolePoset_nonempty_poset L.carrier).2
  have hXB : X ⊆ (YELLOW_1.BoolePoset L.carrier).carrier := XBOOLE_1.th1 hX hCL.1.1
  have hexB := (YELLOW_0.th17 hB hBP.2.2 X).1
  have hU_mem : TARSKI.union X ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier := by
    rw [← BoolePoset_sup hXB]
    exact hCL.2.2.2.2 X hX hXdir hXne hexB
  have hIP := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids L)
  have h30 := (YELLOW_0.th30 hIP.2.2 hU_mem X).mpr ⟨
    fun I hI hIX => YELLOW_1.InclPoset_le.mpr ⟨hI, hU_mem, fun z hz => (TARSKI.def4 X z).mpr ⟨I, hz, hIX⟩⟩,
    fun J hJ hXJ => YELLOW_1.InclPoset_le.mpr ⟨hU_mem, hJ, fun z hz => by
      obtain ⟨I, hzI, hIX⟩ := (TARSKI.def4 X z).mp hz
      exact (YELLOW_1.InclPoset_le.mp (hXJ I (hX I hIX) hIX)).2.2 z hzI⟩⟩
  exact h30.1.symm

/-- `WAYBEL13:10` (`Th10`, Proposition 4.12(i)) — `InclPoset (Ids S)` is algebraic
for any lower-bounded sup-semilattice `S`. -/
theorem th10 {S : RelStr.{u}} (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hP : ORDERS_2.isPoset S) (hSup : LATTICE3.withSuprema S) (hlb : YELLOW_0.isLowerBounded S) :
    WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) :=
  th6 (YELLOW_1.BoolePoset_nonempty_poset S.carrier).1
    (WAYBEL_1.BoolePoset_isBoolean S.carrier).1
    (YELLOW_1.BoolePoset_complete S.carrier)
    (WAYBEL_8.th31 S.carrier)
    (th8 hSne hP hSup hlb)

/-- `WAYBEL13:11` (`Th11`, Proposition 4.12(i)) — an element `x` of `InclPoset (Ids S)`
is compact iff `x` is a principal ideal of `S`. -/
theorem th11 {S : RelStr.{u}} (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hP : ORDERS_2.isPoset S) (hSup : LATTICE3.withSuprema S) (hlb : YELLOW_0.isLowerBounded S)
    {x : TarskiSet.{u}} (hx : x ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids S)).carrier) :
    WAYBEL_3.isCompact (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) x ↔ WAYBEL_0.isPrincipalIdeal S x := by
  have hxId : WAYBEL_0.isIdeal S x := YELLOW_2.th41.mp hx
  rw [WAYBEL_0.th48 hP.1 hP.2.1 hxId]
  constructor
  · intro hcomp
    let D := AXIOMS.sep (WAYBEL_0.Ids S) (fun I => ∃ a, a ∈ x ∧ I = WAYBEL_0.downarrowPt S a)
    have hDsub : D ⊆ (YELLOW_1.InclPoset (WAYBEL_0.Ids S)).carrier :=
      fun I hI => ((AXIOMS.sep_iff _ _ I).mp hI).1
    have hDne : D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
      obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hxId.2.1
      have ha0S : a0 ∈ S.carrier := hxId.1 a0 ha0
      have hm : WAYBEL_0.downarrowPt S a0 ∈ D := (AXIOMS.sep_iff _ _ _).mpr
        ⟨YELLOW_2.th41.mpr (downarrowPt_isIdeal hP.1 hP.2.1 ha0S), a0, ha0, rfl⟩
      exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
    have hDdir : WAYBEL_0.isDirected (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) D := by
      intro I1 I2 _ _ hI1 hI2
      obtain ⟨_, a1, ha1, rfl⟩ := (AXIOMS.sep_iff _ _ I1).mp hI1
      obtain ⟨_, a2, ha2, rfl⟩ := (AXIOMS.sep_iff _ _ I2).mp hI2
      obtain ⟨a3, ha3S, ha3x, h13, h23⟩ := hxId.2.2.2 a1 a2 (hxId.1 a1 ha1) (hxId.1 a2 ha2) ha1 ha2
      have hI3_mem : WAYBEL_0.downarrowPt S a3 ∈ WAYBEL_0.Ids S :=
        YELLOW_2.th41.mpr (downarrowPt_isIdeal hP.1 hP.2.1 ha3S)
      have hI3D : WAYBEL_0.downarrowPt S a3 ∈ D := (AXIOMS.sep_iff _ _ _).mpr ⟨hI3_mem, a3, ha3x, rfl⟩
      refine ⟨WAYBEL_0.downarrowPt S a3, hI3_mem, hI3D,
        YELLOW_1.InclPoset_le.mpr ⟨hDsub _ hI1, hI3_mem, fun z hz =>
          (WAYBEL_0.th17 ha3S (WAYBEL_0.downarrow_sub S _ z hz)).mpr
            (hP.2.1 z a1 a3 (WAYBEL_0.downarrow_sub S _ z hz) (hxId.1 a1 ha1) ha3S
              ((WAYBEL_0.th17 (hxId.1 a1 ha1) (WAYBEL_0.downarrow_sub S _ z hz)).mp hz) h13)⟩,
        YELLOW_1.InclPoset_le.mpr ⟨hDsub _ hI2, hI3_mem, fun z hz =>
          (WAYBEL_0.th17 ha3S (WAYBEL_0.downarrow_sub S _ z hz)).mpr
            (hP.2.1 z a2 a3 (WAYBEL_0.downarrow_sub S _ z hz) (hxId.1 a2 ha2) ha3S
              ((WAYBEL_0.th17 (hxId.1 a2 ha2) (WAYBEL_0.downarrow_sub S _ z hz)).mp hz) h23)⟩⟩
    have hsupD : YELLOW_0.sup D (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) = TARSKI.union D :=
      th9 hSne hP hSup hlb hDsub hDne hDdir
    have hUD_eq : TARSKI.union D = x := by
      apply TARSKI.th1; intro z
      constructor
      · intro hz
        obtain ⟨I, hzI, hID⟩ := (TARSKI.def4 D z).mp hz
        obtain ⟨_, a, hax, rfl⟩ := (AXIOMS.sep_iff _ _ I).mp hID
        have hzS := WAYBEL_0.downarrow_sub S _ z hzI
        exact hxId.2.2.1 a z (hxId.1 a hax) hzS hax ((WAYBEL_0.th17 (hxId.1 a hax) hzS).mp hzI)
      · intro hzx
        have hzS := hxId.1 z hzx
        have hIzD : WAYBEL_0.downarrowPt S z ∈ D := (AXIOMS.sep_iff _ _ _).mpr
          ⟨YELLOW_2.th41.mpr (downarrowPt_isIdeal hP.1 hP.2.1 hzS), z, hzx, rfl⟩
        exact (TARSKI.def4 D z).mpr ⟨WAYBEL_0.downarrowPt S z, (WAYBEL_0.th17 hzS hzS).mpr (hP.1 z hzS), hIzD⟩
    have hle : ORDERS_2.le (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) x (YELLOW_0.sup D (YELLOW_1.InclPoset (WAYBEL_0.Ids S))) := by
      rw [hsupD, hUD_eq]
      exact (YELLOW_1.InclPoset_poset (WAYBEL_0.Ids S)).1 x hx
    obtain ⟨I, _, hID, hxI⟩ := hcomp D hDsub hDne hDdir hle
    obtain ⟨_, a, hax, rfl⟩ := (AXIOMS.sep_iff _ _ I).mp hID
    have hsub1 : x ⊆ WAYBEL_0.downarrowPt S a := (YELLOW_1.InclPoset_le.mp hxI).2.2
    have hsub2 : WAYBEL_0.downarrowPt S a ⊆ x := fun z hz =>
      let hzS := WAYBEL_0.downarrow_sub S _ z hz
      hxId.2.2.1 a z (hxId.1 a hax) hzS hax ((WAYBEL_0.th17 (hxId.1 a hax) hzS).mp hz)
    exact ⟨a, hxId.1 a hax, XBOOLE_0.def10.mpr ⟨hsub1, hsub2⟩⟩
  · rintro ⟨a, haS, rfl⟩ D hDsub hDne hDdir hle
    rw [th9 hSne hP hSup hlb hDsub hDne hDdir] at hle
    have ha_in : a ∈ TARSKI.union D :=
      (YELLOW_1.InclPoset_le.mp hle).2.2 a ((WAYBEL_0.th17 haS haS).mpr (hP.1 a haS))
    obtain ⟨I, haI, hID⟩ := (TARSKI.def4 D a).mp ha_in
    have hIid := YELLOW_2.th41.mp (hDsub I hID)
    refine ⟨I, hDsub I hID, hID, YELLOW_1.InclPoset_le.mpr ⟨hx, hDsub I hID, fun z hz => ?_⟩⟩
    have hzS := WAYBEL_0.downarrow_sub S _ z hz
    exact hIid.2.2.1 a z haS hzS haI ((WAYBEL_0.th17 haS hzS).mp hz)

/-- `WAYBEL13:12` (`Th12`) — `x ∈ InclPoset (Ids S)` is compact iff `∃ a ∈ S, x = downarrow a`. -/
theorem th12 {S : RelStr.{u}} (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hP : ORDERS_2.isPoset S) (hSup : LATTICE3.withSuprema S) (hlb : YELLOW_0.isLowerBounded S)
    {x : TarskiSet.{u}} (hx : x ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids S)).carrier) :
    WAYBEL_3.isCompact (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) x ↔
      ∃ a, a ∈ S.carrier ∧ x = WAYBEL_0.downarrowPt S a :=
  (th11 hSne hP hSup hlb hx).trans (WAYBEL_0.th48 hP.1 hP.2.1 (YELLOW_2.th41.mp hx))

/-- `WAYBEL13:13` (`Th13`, Proposition 4.12(ii)) — for a lower-bounded sup-semilattice `L`,
`x ↦ downarrow x` is an isomorphism from `L` onto `CompactSublatt (InclPoset (Ids L))`. -/
theorem th13 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier (WAYBEL_8.CompactSublatt (YELLOW_1.InclPoset (WAYBEL_0.Ids L))).carrier)
    (hval : ∀ x, x ∈ L.carrier → FUNCT_1.apply f x = WAYBEL_0.downarrowPt L x) :
    WAYBEL_0.isIsomorphic L (WAYBEL_8.CompactSublatt (YELLOW_1.InclPoset (WAYBEL_0.Ids L))) f := by
  let K := WAYBEL_8.CompactSublatt (YELLOW_1.InclPoset (WAYBEL_0.Ids L))
  have hKsub : YELLOW_0.isSubRelStr (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) K := WAYBEL_8.CompactSublatt_isSubRelStr _
  have hKfull : YELLOW_0.isFull (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) K := WAYBEL_8.CompactSublatt_isFull _
  have hKne : ¬ STRUCT_0.isEmpty K.toOneSorted := by
    obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hLne
    have hd_I : WAYBEL_0.downarrowPt L x0 ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier :=
      YELLOW_2.th41.mpr (downarrowPt_isIdeal hP.1 hP.2.1 hx0)
    have hd_K : WAYBEL_0.downarrowPt L x0 ∈ K.carrier :=
      (AXIOMS.sep_iff _ _ _).mpr ⟨hd_I, (th12 hLne hP hSup hlb hd_I).mpr ⟨x0, hx0, rfl⟩⟩
    intro h0; exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hd_K)
  have hdom : RELAT_1.dom f = L.carrier := hf.2.1 hKne
  have hiff : ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
      (ORDERS_2.le L x y ↔ ORDERS_2.le K (FUNCT_1.apply f x) (FUNCT_1.apply f y)) := by
    intro x y hx hy
    have hfxK : FUNCT_1.apply f x ∈ K.carrier := FUNCT_2.th5 hf hKne hx
    have hfyK : FUNCT_1.apply f y ∈ K.carrier := FUNCT_2.th5 hf hKne hy
    have hfxI : FUNCT_1.apply f x ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier := hKsub.1 _ hfxK
    have hfyI : FUNCT_1.apply f y ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier := hKsub.1 _ hfyK
    constructor
    · intro hxy
      have hsub : WAYBEL_0.downarrowPt L x ⊆ WAYBEL_0.downarrowPt L y :=
        WAYBEL_0.th21 hP.2.1 hx hy hxy
      rw [← hval x hx, ← hval y hy] at hsub
      exact YELLOW_0.th60 hKfull (YELLOW_1.InclPoset_le.mpr ⟨hfxI, hfyI, hsub⟩) hfxK hfyK
    · intro hfxy
      have hsub : WAYBEL_0.downarrowPt L x ⊆ WAYBEL_0.downarrowPt L y := by
        rw [← hval x hx, ← hval y hy]
        exact (YELLOW_1.InclPoset_le.mp (YELLOW_0.th59 hKsub hfxy)).2.2
      exact (WAYBEL_0.th17 hy hx).mp (hsub x ((WAYBEL_0.th17 hx hx).mpr (hP.1 x hx)))
  have hrng : RELAT_1.rng f = K.carrier := by
    apply TARSKI.th1; intro y
    constructor
    · intro hy; exact rng_sub_cod hf y hy
    · intro hyK
      have hyI : y ∈ (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).carrier := hKsub.1 y hyK
      have hyc : WAYBEL_3.isCompact (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) y :=
        ((AXIOMS.sep_iff _ _ y).mp hyK).2
      obtain ⟨x, hxL, rfl⟩ := (th12 hLne hP hSup hlb hyI).mp hyc
      exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hdom.symm ▸ hxL, (hval x hxL).symm⟩
  have hinj : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    have hx1L : x1 ∈ L.carrier := hdom ▸ hx1
    have hx2L : x2 ∈ L.carrier := hdom ▸ hx2
    rw [hval x1 hx1L, hval x2 hx2L] at heq
    exact WAYBEL_0.th19 hP.1 hP.2.2 hx1L hx2L heq
  exact (WAYBEL_0.th66 hLne hKne hf).mpr ⟨hinj, hrng, hiff⟩

/-- `WAYBEL13:14` (`Th14`, Proposition 4.12(iii)) — for a lower-bounded lattice `S`,
`InclPoset (Ids S)` is arithmetic. -/
theorem th14 {S : RelStr.{u}} (hSne : ¬ STRUCT_0.isEmpty S.toOneSorted)
    (hL : WAYBEL_0.isLATTICE S) (hlb : YELLOW_0.isLowerBounded S) :
    WAYBEL_8.isArithmetic (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) := by
  have hP := hL.2.2
  have halg : WAYBEL_8.isAlgebraic (YELLOW_1.InclPoset (WAYBEL_0.Ids S)) := th10 hSne hP hL.2.1 hlb
  refine ⟨halg, ?_⟩
  let I := YELLOW_1.InclPoset (WAYBEL_0.Ids S)
  let K := WAYBEL_8.CompactSublatt I
  have hKsub := WAYBEL_8.CompactSublatt_isSubRelStr I
  intro x y hxK hyK hex
  have hxI : x ∈ I.carrier := hKsub.1 x hxK
  have hyI : y ∈ I.carrier := hKsub.1 y hyK
  obtain ⟨a, haS, rfl⟩ := (th12 hSne hP hL.2.1 hlb hxI).mp ((AXIOMS.sep_iff _ _ x).mp hxK).2
  obtain ⟨b, hbS, rfl⟩ := (th12 hSne hP hL.2.1 hlb hyI).mp ((AXIOMS.sep_iff _ _ y).mp hyK).2
  have hm := LATTICE3.posetMeet_spec hL.1 haS hbS
  have hd_mem : WAYBEL_0.downarrowPt S (LATTICE3.posetMeet S a b) ∈ I.carrier :=
    YELLOW_2.th41.mpr (downarrowPt_isIdeal hP.1 hP.2.1 hm.1)
  have hd_K : WAYBEL_0.downarrowPt S (LATTICE3.posetMeet S a b) ∈ K.carrier :=
    (AXIOMS.sep_iff _ _ _).mpr ⟨hd_mem, (th12 hSne hP hL.2.1 hlb hd_mem).mpr ⟨_, hm.1, rfl⟩⟩
  have hIP := YELLOW_1.InclPoset_poset (WAYBEL_0.Ids S)
  have hinf_eq : YELLOW_0.inf (TARSKI.upair (WAYBEL_0.downarrowPt S a) (WAYBEL_0.downarrowPt S b)) I =
      WAYBEL_0.downarrowPt S (LATTICE3.posetMeet S a b) := by
    have h31 := (YELLOW_0.th31 hIP.2.2 hd_mem (TARSKI.upair (WAYBEL_0.downarrowPt S a) (WAYBEL_0.downarrowPt S b))).mpr ⟨
      fun z _ hz => by
        rcases (TARSKI.def2 _ _ z).mp hz with rfl | rfl
        · exact YELLOW_1.InclPoset_le.mpr ⟨hd_mem, hxI, WAYBEL_0.th21 hP.2.1 hm.1 haS hm.2.1⟩
        · exact YELLOW_1.InclPoset_le.mpr ⟨hd_mem, hyI, WAYBEL_0.th21 hP.2.1 hm.1 hbS hm.2.2.1⟩,
      fun z hzI hzle => by
        have hza : z ⊆ WAYBEL_0.downarrowPt S a :=
          (YELLOW_1.InclPoset_le.mp (hzle _ hxI ((TARSKI.def2 _ _ _).mpr (Or.inl rfl)))).2.2
        have hzb : z ⊆ WAYBEL_0.downarrowPt S b :=
          (YELLOW_1.InclPoset_le.mp (hzle _ hyI ((TARSKI.def2 _ _ _).mpr (Or.inr rfl)))).2.2
        refine YELLOW_1.InclPoset_le.mpr ⟨hzI, hd_mem, fun w hw => ?_⟩
        have hwS : w ∈ S.carrier := (YELLOW_2.th41.mp hzI).1 w hw
        exact (WAYBEL_0.th17 hm.1 hwS).mpr
          (hm.2.2.2 w hwS ((WAYBEL_0.th17 haS hwS).mp (hza w hw)) ((WAYBEL_0.th17 hbS hwS).mp (hzb w hw)))⟩
    exact h31.1.symm
  have _ := hex
  rw [hinf_eq]; exact hd_K

/-- `WAYBEL13:15` (`Th15`, Proposition 4.12(iv)) — for a lower-bounded sup-semilattice `L`,
`CompactSublatt L` is a lower-bounded sup-semilattice. -/
theorem th15 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L) :
    ¬ STRUCT_0.isEmpty (WAYBEL_8.CompactSublatt L).toOneSorted ∧
      ORDERS_2.isPoset (WAYBEL_8.CompactSublatt L) ∧
      LATTICE3.withSuprema (WAYBEL_8.CompactSublatt L) ∧
      YELLOW_0.isLowerBounded (WAYBEL_8.CompactSublatt L) := by
  let K := WAYBEL_8.CompactSublatt L
  have hKsub := WAYBEL_8.CompactSublatt_isSubRelStr L
  have hKfull := WAYBEL_8.CompactSublatt_isFull L
  have hbotL : YELLOW_0.Bottom L ∈ L.carrier := Bottom_mem hlb hP.2.2
  have hbotC : WAYBEL_3.isCompact L (YELLOW_0.Bottom L) := by
    intro D hDsub hDne _ _
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hDsub d hd, hd, YELLOW_0.th44 hlb hP.2.2 (hDsub d hd)⟩
  have hbotK : YELLOW_0.Bottom L ∈ K.carrier := (AXIOMS.sep_iff _ _ _).mpr ⟨hbotL, hbotC⟩
  have hKne : ¬ STRUCT_0.isEmpty K.toOneSorted := fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hbotK)
  have hKP : ORDERS_2.isPoset K :=
    ⟨YELLOW_0.full_isReflexive hKsub hKfull hP.1,
     YELLOW_0.full_isTransitive hKsub hKfull hP.2.1,
     YELLOW_0.subRelStr_isAntisymmetric hKsub hP.2.2⟩
  have hKlb : YELLOW_0.isLowerBounded K :=
    ⟨YELLOW_0.Bottom L, hbotK, fun x hxK _ => YELLOW_0.th60 hKfull (YELLOW_0.th44 hlb hP.2.2 (hKsub.1 x hxK)) hbotK hxK⟩
  have hKsup : LATTICE3.withSuprema K := by
    refine ⟨hKne, fun x y hxK hyK => ?_⟩
    have hxL := hKsub.1 x hxK
    have hyL := hKsub.1 y hyK
    have hxc := ((AXIOMS.sep_iff _ _ x).mp hxK).2
    have hyc := ((AXIOMS.sep_iff _ _ y).mp hyK).2
    have hj := LATTICE3.posetJoin_spec hSup hxL hyL
    have hjc : WAYBEL_3.isCompact L (LATTICE3.posetJoin L x y) := by
      intro D hDsub hDne hDdir hle
      have hsupL : YELLOW_0.sup D L ∈ L.carrier := by
        obtain ⟨a, b, _, hb, heq⟩ := (ZFMISC_1.def2 _ _ _).mp (L.internalRel_rel _ hle)
        exact (TARSKI.pair_inj.mp heq).2 ▸ hb
      obtain ⟨d1, hd1L, hd1D, hxd1⟩ := hxc D hDsub hDne hDdir (hP.2.1 x _ _ hxL hj.1 hsupL hj.2.1 hle)
      obtain ⟨d2, hd2L, hd2D, hyd2⟩ := hyc D hDsub hDne hDdir (hP.2.1 y _ _ hyL hj.1 hsupL hj.2.2.1 hle)
      obtain ⟨d3, hd3L, hd3D, h13, h23⟩ := hDdir d1 d2 hd1L hd2L hd1D hd2D
      exact ⟨d3, hd3L, hd3D, hj.2.2.2 d3 hd3L (hP.2.1 x d1 d3 hxL hd1L hd3L hxd1 h13) (hP.2.1 y d2 d3 hyL hd2L hd3L hyd2 h23)⟩
    have hjK : LATTICE3.posetJoin L x y ∈ K.carrier := (AXIOMS.sep_iff _ _ _).mpr ⟨hj.1, hjc⟩
    exact ⟨LATTICE3.posetJoin L x y, hjK,
      YELLOW_0.th60 hKfull hj.2.1 hxK hjK,
      YELLOW_0.th60 hKfull hj.2.2.1 hyK hjK,
      fun z hzK hxz hyz => YELLOW_0.th60 hKfull (hj.2.2.2 z (hKsub.1 z hzK) (YELLOW_0.th59 hKsub hxz) (YELLOW_0.th59 hKsub hyz)) hjK hzK⟩
  have _ := hLne
  exact ⟨hKne, hKP, hKsup, hKlb⟩

/-- `WAYBEL13:16` (`Th16`, Proposition 4.12(v)) — for an algebraic lower-bounded sup-semilattice `L`,
`x ↦ compactbelow x` is an isomorphism from `L` onto `InclPoset (Ids (CompactSublatt L))`. -/
theorem th16 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    (halg : WAYBEL_8.isAlgebraic L)
    {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L.carrier (YELLOW_1.InclPoset (WAYBEL_0.Ids (WAYBEL_8.CompactSublatt L))).carrier)
    (hval : ∀ x, x ∈ L.carrier → FUNCT_1.apply f x = WAYBEL_8.compactbelow L x) :
    WAYBEL_0.isIsomorphic L (YELLOW_1.InclPoset (WAYBEL_0.Ids (WAYBEL_8.CompactSublatt L))) f := by
  let K := WAYBEL_8.CompactSublatt L
  let I := YELLOW_1.InclPoset (WAYBEL_0.Ids K)
  have hK := th15 hLne hP hSup hlb
  have hKsub := WAYBEL_8.CompactSublatt_isSubRelStr L
  have hIne : ¬ STRUCT_0.isEmpty I.toOneSorted := YELLOW_2.Ids_nonempty hK.1 hK.2.1.1 hK.2.1.2.1
  have hdom : RELAT_1.dom f = L.carrier := hf.2.1 hIne
  have hiff : ∀ x y, x ∈ L.carrier → y ∈ L.carrier →
      (ORDERS_2.le L x y ↔ ORDERS_2.le I (FUNCT_1.apply f x) (FUNCT_1.apply f y)) := by
    intro x y hx hy
    have hfxI : FUNCT_1.apply f x ∈ I.carrier := FUNCT_2.th5 hf hIne hx
    have hfyI : FUNCT_1.apply f y ∈ I.carrier := FUNCT_2.th5 hf hIne hy
    constructor
    · intro hxy
      refine YELLOW_1.InclPoset_le.mpr ⟨hfxI, hfyI, ?_⟩
      rw [hval x hx, hval y hy]
      exact th1 hP.2.1 hx hy hxy
    · intro hfxy
      have hsub : WAYBEL_8.compactbelow L x ⊆ WAYBEL_8.compactbelow L y := by
        rw [← hval x hx, ← hval y hy]
        exact (YELLOW_1.InclPoset_le.mp hfxy).2.2
      have hcb_x_sub : WAYBEL_8.compactbelow L x ⊆ L.carrier := XBOOLE_1.th1 (th2 x) hKsub.1
      have hcb_y_sub : WAYBEL_8.compactbelow L y ⊆ L.carrier := XBOOLE_1.th1 (th2 y) hKsub.1
      have hdx := halg.1 x hx
      have hdy := halg.1 y hy
      have hex_x : YELLOW_0.exSupOf (WAYBEL_8.compactbelow L x) L :=
        (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ hcb_x_sub hdx.1 hdx.2)
      have hex_y : YELLOW_0.exSupOf (WAYBEL_8.compactbelow L y) L :=
        (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ hcb_y_sub hdy.1 hdy.2)
      rw [halg.2.2 x hx, halg.2.2 y hy]
      exact YELLOW_0.th34 hsub hex_x hex_y
  have hrng : RELAT_1.rng f = I.carrier := by
    apply TARSKI.th1; intro J
    constructor
    · intro hJ; exact rng_sub_cod hf J hJ
    · intro hJI
      have hJid : WAYBEL_0.isIdeal K J := YELLOW_2.th41.mp hJI
      have hJsubL : J ⊆ L.carrier := XBOOLE_1.th1 hJid.1 hKsub.1
      have hJdirL : WAYBEL_0.isDirected L J := by
        intro a b _ _ haJ hbJ
        obtain ⟨c, hcK, hcJ, hac, hbc⟩ := hJid.2.2.2 a b (hJid.1 a haJ) (hJid.1 b hbJ) haJ hbJ
        exact ⟨c, hKsub.1 c hcK, hcJ, YELLOW_0.th59 hKsub hac, YELLOW_0.th59 hKsub hbc⟩
      have hexJ : YELLOW_0.exSupOf J L := (YELLOW_0.th15 hP.2.2 J).mpr (halg.2.1 J hJsubL hJid.2.1 hJdirL)
      let s := YELLOW_0.sup J L
      have hsL : s ∈ L.carrier := (YELLOW_0.def9 hexJ).1
      have hcb_eq : WAYBEL_8.compactbelow L s = J := by
        apply TARSKI.th1; intro z
        constructor
        · intro hz
          have hzL : z ∈ L.carrier := ((AXIOMS.sep_iff _ _ z).mp hz).1
          have ⟨hzs, hzc⟩ := (WAYBEL_8.th4 hzL).mp hz
          obtain ⟨d, _, hdJ, hzd⟩ := hzc J hJsubL hJid.2.1 hJdirL hzs
          have hzK : z ∈ K.carrier := (AXIOMS.sep_iff _ _ z).mpr ⟨hzL, hzc⟩
          have hdK : d ∈ K.carrier := hJid.1 d hdJ
          exact hJid.2.2.1 d z hdK hzK hdJ (YELLOW_0.th60 (WAYBEL_8.CompactSublatt_isFull L) hzd hzK hdK)
        · intro hzJ
          have hzK : z ∈ K.carrier := hJid.1 z hzJ
          have hzL : z ∈ L.carrier := hKsub.1 z hzK
          have hzc : WAYBEL_3.isCompact L z := ((AXIOMS.sep_iff _ _ z).mp hzK).2
          exact (WAYBEL_8.th4 hzL).mpr ⟨(YELLOW_0.def9 hexJ).2.1 z hzL hzJ, hzc⟩
      exact (FUNCT_1.def3 hf.1.1.2).mpr ⟨s, hdom.symm ▸ hsL, by rw [hval s hsL, hcb_eq]⟩
  have hinj : FUNCT_1.isOneToOne f := by
    intro x1 x2 hx1 hx2 heq
    have hx1L : x1 ∈ L.carrier := hdom ▸ hx1
    have hx2L : x2 ∈ L.carrier := hdom ▸ hx2
    have h12 : ORDERS_2.le L x1 x2 := (hiff x1 x2 hx1L hx2L).mpr (by rw [heq]; exact (YELLOW_1.InclPoset_poset _).1 _ (FUNCT_2.th5 hf hIne hx2L))
    have h21 : ORDERS_2.le L x2 x1 := (hiff x2 x1 hx2L hx1L).mpr (by rw [heq]; exact (YELLOW_1.InclPoset_poset _).1 _ (FUNCT_2.th5 hf hIne hx2L))
    exact hP.2.2 x1 x2 hx1L hx2L h12 h21
  exact (WAYBEL_0.th66 hLne hIne hf).mpr ⟨hinj, hrng, hiff⟩

/-- `WAYBEL13:17` (`Th17`, Proposition 4.12(vi)) — in an algebraic lower-bounded sup-semilattice `L`,
`compactbelow x` is a principal ideal of `CompactSublatt L` iff `x` is compact. -/
theorem th17 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L)
    (halg : WAYBEL_8.isAlgebraic L) {x : TarskiSet.{u}} (hx : x ∈ L.carrier) :
    WAYBEL_0.isPrincipalIdeal (WAYBEL_8.CompactSublatt L) (WAYBEL_8.compactbelow L x) ↔
      WAYBEL_3.isCompact L x := by
  let K := WAYBEL_8.CompactSublatt L
  have hKsub := WAYBEL_8.CompactSublatt_isSubRelStr L
  have hKfull := WAYBEL_8.CompactSublatt_isFull L
  have hK := th15 hLne hP hSup hlb
  have hcb_id : WAYBEL_0.isIdeal K (WAYBEL_8.compactbelow L x) := by
    have hdx := halg.1 x hx
    refine ⟨th2 x, hdx.1, ?_, ?_⟩
    · intro a b haK hbK ha hba
      have ⟨hax, _⟩ := (WAYBEL_8.th4 (hKsub.1 a haK)).mp ha
      have hbL := hKsub.1 b hbK
      exact (WAYBEL_8.th4 hbL).mpr ⟨hP.2.1 b a x hbL (hKsub.1 a haK) hx (YELLOW_0.th59 hKsub hba) hax,
        ((AXIOMS.sep_iff _ _ b).mp hbK).2⟩
    · intro a b haK hbK ha hb
      obtain ⟨c, _, hc, hac, hbc⟩ := hdx.2 a b (hKsub.1 a haK) (hKsub.1 b hbK) ha hb
      have hcK : c ∈ K.carrier := th2 x c hc
      exact ⟨c, hcK, hc, YELLOW_0.th60 hKfull hac haK hcK, YELLOW_0.th60 hKfull hbc hbK hcK⟩
  rw [WAYBEL_0.th48 hK.2.1.1 hK.2.1.2.1 hcb_id]
  constructor
  · rintro ⟨a, haK, heq⟩
    have haL : a ∈ L.carrier := hKsub.1 a haK
    have hac : WAYBEL_3.isCompact L a := ((AXIOMS.sep_iff _ _ a).mp haK).2
    have hdx := halg.1 x hx
    have hcb_sub : WAYBEL_8.compactbelow L x ⊆ L.carrier := XBOOLE_1.th1 (th2 x) hKsub.1
    have hex : YELLOW_0.exSupOf (WAYBEL_8.compactbelow L x) L :=
      (YELLOW_0.th15 hP.2.2 _).mpr (halg.2.1 _ hcb_sub hdx.1 hdx.2)
    have hax : ORDERS_2.le L a x := by
      have ha_in : a ∈ WAYBEL_8.compactbelow L x := by
        rw [heq]; exact (WAYBEL_0.th17 haK haK).mpr (hK.2.1.1 a haK)
      exact ((WAYBEL_8.th4 haL).mp ha_in).1
    have hxa : ORDERS_2.le L x a := by
      rw [halg.2.2 x hx]
      refine (YELLOW_0.def9 hex).2.2.1 a haL fun z _ hzcb => ?_
      rw [heq] at hzcb
      exact YELLOW_0.th59 hKsub ((WAYBEL_0.th17 haK (WAYBEL_0.downarrow_sub K _ z hzcb)).mp hzcb)
    have hEq : x = a := hP.2.2 x a hx haL hxa hax
    rwa [hEq]
  · intro hxc
    have hxK : x ∈ K.carrier := (AXIOMS.sep_iff _ _ x).mpr ⟨hx, hxc⟩
    refine ⟨x, hxK, ?_⟩
    apply TARSKI.th1; intro z
    constructor
    · intro hz
      have hzK : z ∈ K.carrier := th2 x z hz
      have hzx : ORDERS_2.le L z x := ((WAYBEL_8.th4 (hKsub.1 z hzK)).mp hz).1
      exact (WAYBEL_0.th17 hxK hzK).mpr (YELLOW_0.th60 hKfull hzx hzK hxK)
    · intro hz
      have hzK : z ∈ K.carrier := WAYBEL_0.downarrow_sub K _ z hz
      have hzx : ORDERS_2.le L z x := YELLOW_0.th59 hKsub ((WAYBEL_0.th17 hxK hzK).mp hz)
      exact (WAYBEL_8.th4 (hKsub.1 z hzK)).mpr ⟨hzx, ((AXIOMS.sep_iff _ _ z).mp hzK).2⟩

/-! ## Maps (`Th18`–`Th24`) -/

/-- `WAYBEL13:18` (`Th18`) — an isomorphism preserves and reflects `isSetGEThan` (`x is_<=_than X`). -/
theorem th18 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    {X x f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f)
    (hx : x ∈ L1.carrier) (hX : X ⊆ L1.carrier) :
    LATTICE3.isLEThan L1 x X ↔ LATTICE3.isLEThan L2 (FUNCT_1.apply f x) (RELAT_1.image f X) := by
  have ⟨_, _, hiff⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  have _ := hX
  constructor
  · intro hle b _ hbIm
    obtain ⟨a, hadom, haX, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hbIm
    have haL : a ∈ L1.carrier := hdom ▸ hadom
    exact (hiff x a hx haL).mp (hle a haL haX)
  · intro hle a haL haX
    have hfaIm : FUNCT_1.apply f a ∈ RELAT_1.image f X :=
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨a, hdom.symm ▸ haL, haX, rfl⟩
    exact (hiff x a hx haL).mpr (hle _ (FUNCT_2.th5 hf h2ne haL) hfaIm)

/-- `WAYBEL13:19` (`Th19`) — an isomorphism preserves and reflects `isSetLEThan` (`x is_>=_than X`). -/
theorem th19 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    {X x f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f)
    (hx : x ∈ L1.carrier) (hX : X ⊆ L1.carrier) :
    LATTICE3.isSetLEThan L1 X x ↔ LATTICE3.isSetLEThan L2 (RELAT_1.image f X) (FUNCT_1.apply f x) := by
  have ⟨_, _, hiff⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  have _ := hX
  constructor
  · intro hle b _ hbIm
    obtain ⟨a, hadom, haX, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hbIm
    have haL : a ∈ L1.carrier := hdom ▸ hadom
    exact (hiff a x haL hx).mp (hle a haL haX)
  · intro hle a haL haX
    have hfaIm : FUNCT_1.apply f a ∈ RELAT_1.image f X :=
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨a, hdom.symm ▸ haL, haX, rfl⟩
    exact (hiff a x haL hx).mpr (hle _ (FUNCT_2.th5 hf h2ne haL) hfaIm)

/-- `WAYBEL13:20` (`Th20`) — every isomorphism between non-empty antisymmetric `RelStr`s
is `infs-preserving` and `sups-preserving`. -/
theorem th20 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (ha1 : ORDERS_2.isAntisymmetric L1) (ha2 : ORDERS_2.isAntisymmetric L2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f) :
    WAYBEL_0.isInfsPreserving L1 L2 f ∧ WAYBEL_0.isSupsPreserving L1 L2 f := by
  have ⟨_, hrng, _⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  have _ := ha1
  constructor
  · intro X hX hex
    have hinf_mem : YELLOW_0.inf X L1 ∈ L1.carrier := (YELLOW_0.def10 hex).1
    have hfinf_mem : FUNCT_1.apply f (YELLOW_0.inf X L1) ∈ L2.carrier := FUNCT_2.th5 hf h2ne hinf_mem
    have h31 := (YELLOW_0.th31 ha2 hfinf_mem (RELAT_1.image f X)).mpr ⟨
      (th18 h1ne h2ne hf hiso hinf_mem hX).mp (YELLOW_0.def10 hex).2.1,
      fun b hb2 hbge => by
        obtain ⟨a, hadom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hrng.symm ▸ hb2)
        have ha1' : a ∈ L1.carrier := hdom ▸ hadom
        have hage := (th18 h1ne h2ne hf hiso ha1' hX).mpr hbge
        have hale := (YELLOW_0.def10 hex).2.2.1 a ha1' hage
        exact ((WAYBEL_0.th66 h1ne h2ne hf).mp hiso).2.2 a _ ha1' hinf_mem |>.mp hale⟩
    exact ⟨h31.2, h31.1.symm⟩
  · intro X hX hex
    have hsup_mem : YELLOW_0.sup X L1 ∈ L1.carrier := (YELLOW_0.def9 hex).1
    have hfsup_mem : FUNCT_1.apply f (YELLOW_0.sup X L1) ∈ L2.carrier := FUNCT_2.th5 hf h2ne hsup_mem
    have h30 := (YELLOW_0.th30 ha2 hfsup_mem (RELAT_1.image f X)).mpr ⟨
      (th19 h1ne h2ne hf hiso hsup_mem hX).mp (YELLOW_0.def9 hex).2.1,
      fun b hb2 hble => by
        obtain ⟨a, hadom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hrng.symm ▸ hb2)
        have ha1' : a ∈ L1.carrier := hdom ▸ hadom
        have hale := (th19 h1ne h2ne hf hiso ha1' hX).mpr hble
        have hsup_le := (YELLOW_0.def9 hex).2.2.1 a ha1' hale
        exact ((WAYBEL_0.th66 h1ne h2ne hf).mp hiso).2.2 _ a hsup_mem ha1' |>.mp hsup_le⟩
    exact ⟨h30.2, h30.1.symm⟩

/-- Cluster registration: `isomorphic → infs-preserving ∧ sups-preserving`. -/
theorem isomorphic_infs_sups_preserving {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (ha1 : ORDERS_2.isAntisymmetric L1) (ha2 : ORDERS_2.isAntisymmetric L2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f) :
    WAYBEL_0.isInfsPreserving L1 L2 f ∧ WAYBEL_0.isSupsPreserving L1 L2 f :=
  th20 h1ne h2ne ha1 ha2 hf hiso

/-- `WAYBEL13:21` (`Th21`) — an `infs-preserving` map into a full `infs-inheriting` `SubRelStr`
of a complete `RelStr` `L3` is `infs-preserving` into `L3`. -/
theorem th21 {L1 L2 L3 : RelStr.{u}}
    (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (ha2 : ORDERS_2.isAntisymmetric L2) (ha3 : ORDERS_2.isAntisymmetric L3)
    (hC3 : LATTICE3.isCompletePoset L3)
    (hsub : YELLOW_0.isSubRelStr L3 L2) (hfull : YELLOW_0.isFull L3 L2)
    (hinfInh : YELLOW_0.isInfsInheriting L3 L2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hfp : WAYBEL_0.isInfsPreserving L1 L2 f) :
    FUNCT_2.isFunctionOf f L1.carrier L3.carrier ∧ WAYBEL_0.isInfsPreserving L1 L3 f := by
  have hf3 : FUNCT_2.isFunctionOf f L1.carrier L3.carrier := lift_cod h2ne hsub.1 hf
  refine ⟨hf3, fun X hX hex1 => ?_⟩
  have ⟨hex2, heq2⟩ := hfp X hX hex1
  have hIm_sub2 : RELAT_1.image f X ⊆ L2.carrier := fun y hy =>
    let ⟨x, hxd, _, hyeq⟩ := (FUNCT_1.def6 hf.1.1.2).mp hy
    rng_sub_cod hf y ((FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hxd, hyeq⟩)
  have hex3 : YELLOW_0.exInfOf (RELAT_1.image f X) L3 := (YELLOW_0.th17 hC3 ha3 _).2
  have hinf3_in2 : YELLOW_0.inf (RELAT_1.image f X) L3 ∈ L2.carrier := hinfInh _ hIm_sub2 hex3
  have hinf_eq : YELLOW_0.inf (RELAT_1.image f X) L2 = YELLOW_0.inf (RELAT_1.image f X) L3 := by
    have hinf2_mem := (YELLOW_0.def10 hex2).1
    have hinf3_mem := (YELLOW_0.def10 hex3).1
    have hle1 : ORDERS_2.le L3 (YELLOW_0.inf (RELAT_1.image f X) L2) (YELLOW_0.inf (RELAT_1.image f X) L3) :=
      (YELLOW_0.def10 hex3).2.2.1 _ (hsub.1 _ hinf2_mem) fun b _ hbIm =>
        YELLOW_0.th59 hsub ((YELLOW_0.def10 hex2).2.1 b (hIm_sub2 b hbIm) hbIm)
    have hle2 : ORDERS_2.le L2 (YELLOW_0.inf (RELAT_1.image f X) L3) (YELLOW_0.inf (RELAT_1.image f X) L2) :=
      (YELLOW_0.def10 hex2).2.2.1 _ hinf3_in2 fun b hb2 hbIm =>
        YELLOW_0.th60 hfull ((YELLOW_0.def10 hex3).2.1 b (hsub.1 b hb2) hbIm) hinf3_in2 hb2
    exact ha3 _ _ (hsub.1 _ hinf2_mem) hinf3_mem hle1 (YELLOW_0.th59 hsub hle2)
  have _ := ha2
  exact ⟨hex3, hinf_eq.symm.trans heq2⟩

/-- `WAYBEL13:22` (`Th22`) — a monotone `directed-sups-preserving` map into a full
`directed-sups-inheriting` `SubRelStr` of a complete `RelStr` `L3` is `directed-sups-preserving` into `L3`. -/
theorem th22 {L1 L2 L3 : RelStr.{u}}
    (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (ha2 : ORDERS_2.isAntisymmetric L2) (ha3 : ORDERS_2.isAntisymmetric L3)
    (hC3 : LATTICE3.isCompletePoset L3)
    (hsub : YELLOW_0.isSubRelStr L3 L2) (hfull : YELLOW_0.isFull L3 L2)
    (hdspInh : WAYBEL_0.isDirectedSupsInheriting L3 L2)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hmono : ORDERS_3.isMonotone L1 L2 f)
    (hfp : WAYBEL_0.isDirectedSupsPreserving L1 L2 f) :
    FUNCT_2.isFunctionOf f L1.carrier L3.carrier ∧ WAYBEL_0.isDirectedSupsPreserving L1 L3 f := by
  have hf3 : FUNCT_2.isFunctionOf f L1.carrier L3.carrier := lift_cod h2ne hsub.1 hf
  refine ⟨hf3, fun X hX hXne hXdir hex1 => ?_⟩
  have ⟨hex2, heq2⟩ := hfp X hX hXne hXdir hex1
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  have hIm_sub2 : RELAT_1.image f X ⊆ L2.carrier := fun y hy =>
    let ⟨x, hxd, _, hyeq⟩ := (FUNCT_1.def6 hf.1.1.2).mp hy
    rng_sub_cod hf y ((FUNCT_1.def3 hf.1.1.2).mpr ⟨x, hxd, hyeq⟩)
  have hIm_ne : RELAT_1.image f X ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨a, haX⟩ := XBOOLE_0.th7 hXne
    have hm : FUNCT_1.apply f a ∈ RELAT_1.image f X :=
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨a, hdom.symm ▸ hX a haX, haX, rfl⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
  have hIm_dir : WAYBEL_0.isDirected L2 (RELAT_1.image f X) := by
    intro y1 y2 _ _ hy1 hy2
    obtain ⟨x1, hx1d, hx1X, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hy1
    obtain ⟨x2, hx2d, hx2X, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hy2
    obtain ⟨x3, hx3L, hx3X, h13, h23⟩ := hXdir x1 x2 (hdom ▸ hx1d) (hdom ▸ hx2d) hx1X hx2X
    exact ⟨FUNCT_1.apply f x3, FUNCT_2.th5 hf h2ne hx3L,
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨x3, hdom.symm ▸ hx3L, hx3X, rfl⟩,
      hmono x1 x3 (hdom ▸ hx1d) hx3L h13, hmono x2 x3 (hdom ▸ hx2d) hx3L h23⟩
  have hex3 : YELLOW_0.exSupOf (RELAT_1.image f X) L3 := (YELLOW_0.th17 hC3 ha3 _).1
  have hsup3_in2 : YELLOW_0.sup (RELAT_1.image f X) L3 ∈ L2.carrier :=
    hdspInh _ hIm_sub2 hIm_dir hIm_ne hex3
  have hsup_eq : YELLOW_0.sup (RELAT_1.image f X) L2 = YELLOW_0.sup (RELAT_1.image f X) L3 := by
    have hsup2_mem := (YELLOW_0.def9 hex2).1
    have hsup3_mem := (YELLOW_0.def9 hex3).1
    have hle1 : ORDERS_2.le L3 (YELLOW_0.sup (RELAT_1.image f X) L3) (YELLOW_0.sup (RELAT_1.image f X) L2) :=
      (YELLOW_0.def9 hex3).2.2.1 _ (hsub.1 _ hsup2_mem) fun b _ hbIm =>
        YELLOW_0.th59 hsub ((YELLOW_0.def9 hex2).2.1 b (hIm_sub2 b hbIm) hbIm)
    have hle2 : ORDERS_2.le L2 (YELLOW_0.sup (RELAT_1.image f X) L2) (YELLOW_0.sup (RELAT_1.image f X) L3) :=
      (YELLOW_0.def9 hex2).2.2.1 _ hsup3_in2 fun b hb2 hbIm =>
        YELLOW_0.th60 hfull ((YELLOW_0.def9 hex3).2.1 b (hsub.1 b hb2) hbIm) hb2 hsup3_in2
    exact ha3 _ _ (hsub.1 _ hsup2_mem) hsup3_mem (YELLOW_0.th59 hsub hle2) hle1
  have _ := ha2
  exact ⟨hex3, hsup_eq.symm.trans heq2⟩

/-- `WAYBEL13:23` (`Th23`) — for a lower-bounded sup-semilattice `L`,
`InclPoset (Ids (CompactSublatt L))` is a `CLSubFrame` of `BoolePoset (CompactSublatt L).carrier`. -/
theorem th23 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hP : ORDERS_2.isPoset L) (hSup : LATTICE3.withSuprema L) (hlb : YELLOW_0.isLowerBounded L) :
    WAYBEL_5.isCLSubFrame
      (YELLOW_1.BoolePoset (WAYBEL_8.CompactSublatt L).carrier)
      (YELLOW_1.InclPoset (WAYBEL_0.Ids (WAYBEL_8.CompactSublatt L))) := by
  have hK := th15 hLne hP hSup hlb
  exact th8 hK.1 hK.2.1 hK.2.2.1 hK.2.2.2

/-- `WAYBEL13:24` (`Th24`, Corollary 4.13) — for an algebraic lower-bounded lattice `L`,
there is a one-to-one `infs-preserving` `directed-sups-preserving` map
`g : L → BoolePoset (CompactSublatt L).carrier` with `g.x = compactbelow x`. -/
theorem th24 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) (halg : WAYBEL_8.isAlgebraic L) :
    ∃ g, FUNCT_2.isFunctionOf g L.carrier (YELLOW_1.BoolePoset (WAYBEL_8.CompactSublatt L).carrier).carrier ∧
      WAYBEL_0.isInfsPreserving L (YELLOW_1.BoolePoset (WAYBEL_8.CompactSublatt L).carrier) g ∧
      WAYBEL_0.isDirectedSupsPreserving L (YELLOW_1.BoolePoset (WAYBEL_8.CompactSublatt L).carrier) g ∧
      FUNCT_1.isOneToOne g ∧
      ∀ x, x ∈ L.carrier → FUNCT_1.apply g x = WAYBEL_8.compactbelow L x := by
  let K := WAYBEL_8.CompactSublatt L
  let I := YELLOW_1.InclPoset (WAYBEL_0.Ids K)
  have hP := hL.2.2
  have hCL := th23 hLne hP hL.2.1 hlb
  have hIne : ¬ STRUCT_0.isEmpty I.toOneSorted := hCL.2.2.1
  have hcb_in_I : ∀ x, x ∈ L.carrier → WAYBEL_8.compactbelow L x ∈ I.carrier := by
    intro x hx
    have hKsub := WAYBEL_8.CompactSublatt_isSubRelStr L
    have hKfull := WAYBEL_8.CompactSublatt_isFull L
    have hdx := halg.1 x hx
    refine YELLOW_2.th41.mpr ⟨th2 x, hdx.1, ?_, ?_⟩
    · intro a b haK hbK ha hba
      have ⟨hax, _⟩ := (WAYBEL_8.th4 (hKsub.1 a haK)).mp ha
      have hbL := hKsub.1 b hbK
      exact (WAYBEL_8.th4 hbL).mpr ⟨hP.2.1 b a x hbL (hKsub.1 a haK) hx (YELLOW_0.th59 hKsub hba) hax,
        ((AXIOMS.sep_iff _ _ b).mp hbK).2⟩
    · intro a b haK hbK ha hb
      obtain ⟨c, _, hc, hac, hbc⟩ := hdx.2 a b (hKsub.1 a haK) (hKsub.1 b hbK) ha hb
      have hcK : c ∈ K.carrier := th2 x c hc
      exact ⟨c, hcK, hc, YELLOW_0.th60 hKfull hac haK hcK, YELLOW_0.th60 hKfull hbc hbK hcK⟩
  obtain ⟨f, hfn_f, hdom_f, hval_f⟩ := FUNCT_1.sch_Lambda L.carrier (fun x => WAYBEL_8.compactbelow L x)
  have hfI : FUNCT_2.isFunctionOf f L.carrier I.carrier := by
    refine ⟨⟨hfn_f, fun p hp => ?_⟩, fun _ => hdom_f, fun h0 => False.elim (hIne h0)⟩
    obtain ⟨x, y, heq⟩ := hfn_f.1 p hp
    subst heq
    have hxdom : x ∈ RELAT_1.dom f := RELAT_1.pair_mem_dom hp
    have hxL : x ∈ L.carrier := hdom_f ▸ hxdom
    have hy : y = FUNCT_1.apply f x := hfn_f.2 x y (FUNCT_1.apply f x) hp ((FUNCT_1.def2 (f := f) (x := x)).1 hxdom)
    exact (ZFMISC_1.def2 L.carrier I.carrier _).mpr ⟨x, y, hxL, hy ▸ (hval_f x hxL).symm ▸ hcb_in_I x hxL, rfl⟩
  have hiso := th16 hLne hP hL.2.1 hlb halg hfI hval_f
  have ⟨hinj, _, hiff⟩ := (WAYBEL_0.th66 hLne hIne hfI).mp hiso
  have hmono : ORDERS_3.isMonotone L I f := fun x y hx hy hxy => (hiff x y hx hy).mp hxy
  have ⟨hfinf, hfsup⟩ := th20 hLne hIne hP.2.2 (YELLOW_1.InclPoset_poset _).2.2 hfI hiso
  have hfdsp : WAYBEL_0.isDirectedSupsPreserving L I f := fun X hX _ _ hex => hfsup X hX hex
  have ⟨hfB, hBinf⟩ := th21 hIne (YELLOW_1.InclPoset_poset _).2.2 (YELLOW_1.BoolePoset_nonempty_poset _).2.2.2
    (YELLOW_1.BoolePoset_complete _) hCL.1 hCL.2.1 hCL.2.2.2.1 hfI hfinf
  have ⟨_, hBdsp⟩ := th22 hIne (YELLOW_1.InclPoset_poset _).2.2 (YELLOW_1.BoolePoset_nonempty_poset _).2.2.2
    (YELLOW_1.BoolePoset_complete _) hCL.1 hCL.2.1 hCL.2.2.2.2 hfI hmono hfdsp
  exact ⟨f, hfB, hBinf, hBdsp, hinj, hval_f⟩


/-! ## Products and Characterization of Algebraic Lattices (`Th25`–`Th35`) -/

/-- `WAYBEL13:25` (`Th25`, Proposition 4.14) — the product of a family of algebraic
lower-bounded lattices is an algebraic lower-bounded lattice. -/
theorem th25 {I J : TarskiSet.{u}}
    (hIne : I ≠ (∅ : TarskiSet.{u}))
    (hJ : PBOOLE.isManySortedSet I J) (hRY : YELLOW_1.isRelStrYielding J)
    (hNE : WAYBEL_3.isNonEmptyYielding J) (hRF : WAYBEL_3.isReflexiveYielding J)
    (hAlg : ∀ i, i ∈ I → WAYBEL_0.isLATTICE (WAYBEL_3.relAt J i) ∧
      YELLOW_0.isLowerBounded (WAYBEL_3.relAt J i) ∧ WAYBEL_8.isAlgebraic (WAYBEL_3.relAt J i)) :
    WAYBEL_0.isLATTICE (YELLOW_1.product I J) ∧
      YELLOW_0.isLowerBounded (YELLOW_1.product I J) ∧
      WAYBEL_8.isAlgebraic (YELLOW_1.product I J) := by
  have _ := hIne
  have hCL : ∀ i, i ∈ I → WAYBEL_0.isLATTICE (WAYBEL_3.relAt J i) ∧
      LATTICE3.isCompletePoset (WAYBEL_3.relAt J i) := fun i hi =>
    let ⟨hLi, hlbi, halgi⟩ := hAlg i hi
    ⟨hLi, WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hLi.2.2 hLi.2.1 hlbi halgi.2.1⟩
  have ⟨hPL, hPC⟩ := WAYBEL_3.th31 hJ hRY hNE hRF hCL
  have hPP := hPL.2.2
  have hPlb : YELLOW_0.isLowerBounded (YELLOW_1.product I J) := by
    have hex := (YELLOW_0.th17 hPC hPP.2.2 (YELLOW_1.product I J).carrier).2
    exact ⟨YELLOW_0.inf _ (YELLOW_1.product I J), (YELLOW_0.def10 hex).1,
      fun x hx _ => (YELLOW_0.def10 hex).2.1 x hx hx⟩
  have hBotMem : ∀ i, i ∈ I → YELLOW_0.Bottom (WAYBEL_3.relAt J i) ∈ (WAYBEL_3.relAt J i).carrier :=
    fun i hi => Bottom_mem (hAlg i hi).2.1 (hCL i hi).1.2.2.2.2
  have hBotComp : ∀ i, i ∈ I → WAYBEL_3.isCompact (WAYBEL_3.relAt J i) (YELLOW_0.Bottom (WAYBEL_3.relAt J i)) := by
    intro i hi D hDsub hDne _ _
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
    exact ⟨d, hDsub d hd, hd, YELLOW_0.th44 (hAlg i hi).2.1 (hCL i hi).1.2.2.2.2 (hDsub d hd)⟩
  have hPuc : WAYBEL_0.isUpComplete (YELLOW_1.product I J) := fun X _ _ _ => hPC X
  -- Helper: make product element from a family F
  have mkProd : ∀ (F : TarskiSet.{u} → TarskiSet.{u}),
      (∀ i, i ∈ I → F i ∈ (WAYBEL_3.relAt J i).carrier) →
      ∃ f, f ∈ (YELLOW_1.product I J).carrier ∧ ∀ i, i ∈ I → FUNCT_1.apply f i = F i := by
    intro F hF
    obtain ⟨f, hfn, hdom, hval⟩ := FUNCT_1.sch_Lambda I F
    refine ⟨f, (WAYBEL_3.th27 hJ hRY).mpr ⟨hfn, hdom, fun i hi => ?_⟩, hval⟩
    rw [hval i hi]; exact hF i hi
  -- Show compactbelow x is non-empty and directed, and x = sup (compactbelow x)
  have hcb_ne_dir : ∀ x, x ∈ (YELLOW_1.product I J).carrier →
      WAYBEL_8.compactbelow (YELLOW_1.product I J) x ≠ (∅ : TarskiSet.{u}) ∧
      WAYBEL_0.isDirected (YELLOW_1.product I J) (WAYBEL_8.compactbelow (YELLOW_1.product I J) x) := by
    intro x hx
    have hbotP : YELLOW_0.Bottom (YELLOW_1.product I J) ∈ (YELLOW_1.product I J).carrier :=
      Bottom_mem hPlb hPP.2.2
    have hbotP_cb : YELLOW_0.Bottom (YELLOW_1.product I J) ∈ WAYBEL_8.compactbelow (YELLOW_1.product I J) x := by
      refine (WAYBEL_8.th4 hbotP).mpr ⟨YELLOW_0.th44 hPlb hPP.2.2 hx, ?_⟩
      intro D hDsub hDne _ _
      obtain ⟨d, hd⟩ := XBOOLE_0.th7 hDne
      exact ⟨d, hDsub d hd, hd, YELLOW_0.th44 hPlb hPP.2.2 (hDsub d hd)⟩
    refine ⟨fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ hbotP_cb), ?_⟩
    intro a b haP hbP ha hb
    have ⟨hax, hac⟩ := (WAYBEL_8.th4 haP).mp ha
    have ⟨hbx, hbc⟩ := (WAYBEL_8.th4 hbP).mp hb
    have hj := LATTICE3.posetJoin_spec hPL.2.1 haP hbP
    have hjx : ORDERS_2.le (YELLOW_1.product I J) (LATTICE3.posetJoin (YELLOW_1.product I J) a b) x :=
      hj.2.2.2 x hx hax hbx
    have hjc : WAYBEL_3.isCompact (YELLOW_1.product I J) (LATTICE3.posetJoin (YELLOW_1.product I J) a b) := by
      intro D hDsub hDne hDdir hle
      have hsupP : YELLOW_0.sup D (YELLOW_1.product I J) ∈ (YELLOW_1.product I J).carrier :=
        (YELLOW_0.def9 (YELLOW_0.th17 hPC hPP.2.2 D).1).1
      obtain ⟨d1, hd1P, hd1D, had1⟩ := hac D hDsub hDne hDdir (hPP.2.1 a _ _ haP hj.1 hsupP hj.2.1 hle)
      obtain ⟨d2, hd2P, hd2D, hbd2⟩ := hbc D hDsub hDne hDdir (hPP.2.1 b _ _ hbP hj.1 hsupP hj.2.2.1 hle)
      obtain ⟨d3, hd3P, hd3D, h13, h23⟩ := hDdir d1 d2 hd1P hd2P hd1D hd2D
      exact ⟨d3, hd3P, hd3D, hj.2.2.2 d3 hd3P (hPP.2.1 a d1 d3 haP hd1P hd3P had1 h13) (hPP.2.1 b d2 d3 hbP hd2P hd3P hbd2 h23)⟩
    exact ⟨LATTICE3.posetJoin (YELLOW_1.product I J) a b, hj.1, (WAYBEL_8.th4 hj.1).mpr ⟨hjx, hjc⟩, hj.2.1, hj.2.2.1⟩
  have haxK : WAYBEL_8.isSatisfyingAxiomK (YELLOW_1.product I J) := by
    intro x hx
    have hcb_sub : WAYBEL_8.compactbelow (YELLOW_1.product I J) x ⊆ (YELLOW_1.product I J).carrier :=
      fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
    have hex := (YELLOW_0.th17 hPC hPP.2.2 (WAYBEL_8.compactbelow (YELLOW_1.product I J) x)).1
    have hsupP : YELLOW_0.sup (WAYBEL_8.compactbelow (YELLOW_1.product I J) x) (YELLOW_1.product I J) ∈
        (YELLOW_1.product I J).carrier := (YELLOW_0.def9 hex).1
    have hle1 : ORDERS_2.le (YELLOW_1.product I J)
        (YELLOW_0.sup (WAYBEL_8.compactbelow (YELLOW_1.product I J) x) (YELLOW_1.product I J)) x :=
      (YELLOW_0.def9 hex).2.2.1 x hx fun z hzP hzcb => ((WAYBEL_8.th4 hzP).mp hzcb).1
    have hle2 : ORDERS_2.le (YELLOW_1.product I J) x
        (YELLOW_0.sup (WAYBEL_8.compactbelow (YELLOW_1.product I J) x) (YELLOW_1.product I J)) := by
      refine (WAYBEL_3.th28 hJ hRY hx hsupP).mpr fun i hi => ?_
      rw [WAYBEL_3.th32 hJ hRY hNE hRF hCL hcb_sub hi]
      have hxi : FUNCT_1.apply x i ∈ (WAYBEL_3.relAt J i).carrier := ((WAYBEL_3.th27 hJ hRY).mp hx).2.2 i hi
      have hLi := (hCL i hi).1
      have hCi := (hCL i hi).2
      have halgi := (hAlg i hi).2.2
      rw [halgi.2.2 (FUNCT_1.apply x i) hxi]
      have hsub_pi : WAYBEL_8.compactbelow (WAYBEL_3.relAt J i) (FUNCT_1.apply x i) ⊆
          CARD_3.pi (WAYBEL_8.compactbelow (YELLOW_1.product I J) x) i := by
        intro c hc
        have hcL : c ∈ (WAYBEL_3.relAt J i).carrier := ((AXIOMS.sep_iff _ _ c).mp hc).1
        have ⟨hcxi, hcc⟩ := (WAYBEL_8.th4 hcL).mp hc
        classical
        let F : TarskiSet.{u} → TarskiSet.{u} := fun j => if j = i then c else YELLOW_0.Bottom (WAYBEL_3.relAt J j)
        have hF : ∀ j, j ∈ I → F j ∈ (WAYBEL_3.relAt J j).carrier := fun j hj => by
          change (if j = i then c else YELLOW_0.Bottom (WAYBEL_3.relAt J j)) ∈ _
          split
          · next heq => subst heq; exact hcL
          · exact hBotMem j hj
        obtain ⟨g, hgP, hgApp⟩ := mkProd F hF
        have hgx : ORDERS_2.le (YELLOW_1.product I J) g x := by
          refine (WAYBEL_3.th28 hJ hRY hgP hx).mpr fun j hj => ?_
          rw [hgApp j hj]
          change ORDERS_2.le (WAYBEL_3.relAt J j) (if j = i then c else YELLOW_0.Bottom (WAYBEL_3.relAt J j)) _
          split
          · next heq => subst heq; exact hcxi
          · exact YELLOW_0.th44 (hAlg j hj).2.1 (hCL j hj).1.2.2.2.2 (((WAYBEL_3.th27 hJ hRY).mp hx).2.2 j hj)
        have hgc : WAYBEL_3.isCompact (YELLOW_1.product I J) g := by
          refine (WAYBEL_3.th33 hJ hRY hNE hRF hCL hgP hgP).mpr ⟨fun j hj => ?_,
            TARSKI.singleton i, FINSET_1.singleton_isFinite i,
            fun z hz => ((TARSKI.def1 i z).mp hz) ▸ hi, fun j hj hjne => ?_⟩
          · rw [hgApp j hj]
            change WAYBEL_3.isWayBelow (WAYBEL_3.relAt J j) (if j = i then c else YELLOW_0.Bottom (WAYBEL_3.relAt J j))
              (if j = i then c else YELLOW_0.Bottom (WAYBEL_3.relAt J j))
            split
            · next heq => subst heq; exact hcc
            · exact hBotComp j hj
          · rw [hgApp j hj]
            change (if j = i then c else YELLOW_0.Bottom (WAYBEL_3.relAt J j)) = _
            have hneq : j ≠ i := fun heq => hjne ((TARSKI.def1 i j).mpr heq)
            simp [hneq]
        have hg_cb : g ∈ WAYBEL_8.compactbelow (YELLOW_1.product I J) x := (WAYBEL_8.th4 hgP).mpr ⟨hgx, hgc⟩
        have hgi : FUNCT_1.apply g i = c := by rw [hgApp i hi]; simp [F]
        exact (CARD_3.def6 _ i c).mpr ⟨g, ((WAYBEL_3.th27 hJ hRY).mp hgP).1, hg_cb, hgi.symm⟩
      exact YELLOW_0.th34 hsub_pi
        (YELLOW_0.th17 hCi hLi.2.2.2.2 _).1
        (YELLOW_0.th17 hCi hLi.2.2.2.2 _).1
    exact hPP.2.2 _ _ hx hsupP hle2 hle1
  exact ⟨hPL, hPlb, hcb_ne_dir, hPuc, haxK⟩

/-- `WAYBEL13:Lm1` — an algebraic lower-bounded lattice is isomorphic to an infs- and
directed-sups-inheriting full `SubRelStr` of `BoolePoset X` for some non-empty `X`. -/
theorem lm1 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) (halg : WAYBEL_8.isAlgebraic L) :
    ∃ X, X ≠ (∅ : TarskiSet.{u}) ∧ ∃ S : RelStr.{u},
      YELLOW_0.isSubRelStr (YELLOW_1.BoolePoset X) S ∧
      YELLOW_0.isFull (YELLOW_1.BoolePoset X) S ∧
      YELLOW_0.isInfsInheriting (YELLOW_1.BoolePoset X) S ∧
      WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.BoolePoset X) S ∧
      WAYBEL_1.areIsomorphic L S := by
  let K := WAYBEL_8.CompactSublatt L
  let I := YELLOW_1.InclPoset (WAYBEL_0.Ids K)
  have hP := hL.2.2
  have hK := th15 hLne hP hL.2.1 hlb
  have hCL := th23 hLne hP hL.2.1 hlb
  have hIne : ¬ STRUCT_0.isEmpty I.toOneSorted := hCL.2.2.1
  have hcb_in_I : ∀ x, x ∈ L.carrier → WAYBEL_8.compactbelow L x ∈ I.carrier := by
    intro x hx
    have hKsub := WAYBEL_8.CompactSublatt_isSubRelStr L
    have hKfull := WAYBEL_8.CompactSublatt_isFull L
    have hdx := halg.1 x hx
    refine YELLOW_2.th41.mpr ⟨th2 x, hdx.1, ?_, ?_⟩
    · intro a b haK hbK ha hba
      have ⟨hax, _⟩ := (WAYBEL_8.th4 (hKsub.1 a haK)).mp ha
      have hbL := hKsub.1 b hbK
      exact (WAYBEL_8.th4 hbL).mpr ⟨hP.2.1 b a x hbL (hKsub.1 a haK) hx (YELLOW_0.th59 hKsub hba) hax,
        ((AXIOMS.sep_iff _ _ b).mp hbK).2⟩
    · intro a b haK hbK ha hb
      obtain ⟨c, _, hc, hac, hbc⟩ := hdx.2 a b (hKsub.1 a haK) (hKsub.1 b hbK) ha hb
      have hcK : c ∈ K.carrier := th2 x c hc
      exact ⟨c, hcK, hc, YELLOW_0.th60 hKfull hac haK hcK, YELLOW_0.th60 hKfull hbc hbK hcK⟩
  obtain ⟨f, hfn_f, hdom_f, hval_f⟩ := FUNCT_1.sch_Lambda L.carrier (fun x => WAYBEL_8.compactbelow L x)
  have hfI : FUNCT_2.isFunctionOf f L.carrier I.carrier := by
    refine ⟨⟨hfn_f, fun p hp => ?_⟩, fun _ => hdom_f, fun h0 => False.elim (hIne h0)⟩
    obtain ⟨x, y, heq⟩ := hfn_f.1 p hp
    subst heq
    have hxdom : x ∈ RELAT_1.dom f := RELAT_1.pair_mem_dom hp
    have hxL : x ∈ L.carrier := hdom_f ▸ hxdom
    have hy : y = FUNCT_1.apply f x := hfn_f.2 x y (FUNCT_1.apply f x) hp ((FUNCT_1.def2 (f := f) (x := x)).1 hxdom)
    exact (ZFMISC_1.def2 L.carrier I.carrier _).mpr ⟨x, y, hxL, hy ▸ (hval_f x hxL).symm ▸ hcb_in_I x hxL, rfl⟩
  exact ⟨K.carrier, hK.1, I, hCL.1, hCL.2.1, hCL.2.2.2.1, hCL.2.2.2.2,
    ⟨f, hfI, th16 hLne hP hL.2.1 hlb halg hfI hval_f⟩⟩

/-- `WAYBEL13:26` (`Th26`) — equal `RelStr`s are isomorphic. -/
theorem th26 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (heq : L1 = L2) :
    WAYBEL_1.areIsomorphic L1 L2 := by
  subst heq
  obtain ⟨idF, hfn, hdom, hval⟩ := FUNCT_1.sch_Lambda L1.carrier (fun x => x)
  have hid : FUNCT_2.isFunctionOf idF L1.carrier L1.carrier := by
    refine ⟨⟨hfn, fun p hp => ?_⟩, fun _ => hdom, fun h0 => False.elim (h1ne h0)⟩
    obtain ⟨x, y, heq'⟩ := hfn.1 p hp
    subst heq'
    have hxdom : x ∈ RELAT_1.dom idF := RELAT_1.pair_mem_dom hp
    have hxL : x ∈ L1.carrier := hdom ▸ hxdom
    have hy : y = x := (hfn.2 x y (FUNCT_1.apply idF x) hp ((FUNCT_1.def2 (f := idF) (x := x)).1 hxdom)).trans (hval x hxL)
    exact (ZFMISC_1.def2 L1.carrier L1.carrier _).mpr ⟨x, y, hxL, hy ▸ hxL, rfl⟩
  refine ⟨idF, hid, (WAYBEL_0.th66 h1ne h1ne hid).mpr ⟨?_, ?_, ?_⟩⟩
  · intro x1 x2 hx1 hx2 heq'
    rw [hval x1 (hdom ▸ hx1), hval x2 (hdom ▸ hx2)] at heq'; exact heq'
  · apply TARSKI.th1; intro y
    constructor
    · intro hy; exact rng_sub_cod hid y hy
    · intro hyL; exact (FUNCT_1.def3 hfn.2).mpr ⟨y, hdom.symm ▸ hyL, (hval y hyL).symm⟩
  · intro x y hx hy; rw [hval x hx, hval y hy]

/-- `WAYBEL13:Lm2` — if `L` is isomorphic to an infs- and directed-sups-inheriting full
`SubRelStr` of `BoolePoset X` (with `X ≠ ∅`), then `L` is isomorphic to `Image c` for a
directed-sups-preserving closure operator `c` on `BoolePoset X`. -/
theorem lm2 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (h : ∃ X, X ≠ (∅ : TarskiSet.{u}) ∧ ∃ S : RelStr.{u},
      YELLOW_0.isSubRelStr (YELLOW_1.BoolePoset X) S ∧
      YELLOW_0.isFull (YELLOW_1.BoolePoset X) S ∧
      YELLOW_0.isInfsInheriting (YELLOW_1.BoolePoset X) S ∧
      WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.BoolePoset X) S ∧
      WAYBEL_1.areIsomorphic L S) :
    ∃ X, X ≠ (∅ : TarskiSet.{u}) ∧ ∃ c,
      FUNCT_2.isFunctionOf c (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
      WAYBEL_1.isClosure (YELLOW_1.BoolePoset X) c ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) c ∧
      WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) c) := by
  obtain ⟨X, hXne, S, hsub, hfull, hinf, hdsp, hiso⟩ := h
  have hBne := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBC := YELLOW_1.BoolePoset_complete X
  have hcs : WAYBEL10.isClosureSystem (YELLOW_1.BoolePoset X) S := ⟨⟨hsub, hfull⟩, hinf⟩
  have hD5 := WAYBEL10.def5 (S := S) hBne hBP hBC
  have hclo := WAYBEL10.closureOp_isClosure hBne hBP hBC hcs
  have hcdsp := WAYBEL10.closureOp_isDirectedSupsPreserving hBne hBP hBC hcs hdsp
  have hIm : YELLOW_2.Image (YELLOW_1.BoolePoset X) (WAYBEL10.closureOp (YELLOW_1.BoolePoset X) S) = S :=
    WAYBEL10.th18 hBne hBP hBC hcs
  have _ := hLne
  exact ⟨X, hXne, WAYBEL10.closureOp (YELLOW_1.BoolePoset X) S, hD5.1, hclo, hcdsp, hIm.symm ▸ hiso⟩

/-- `WAYBEL13:Lm3` — same as `Lm2` without requiring `X ≠ ∅`. -/
theorem lm3 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (h : ∃ X, ∃ S : RelStr.{u},
      YELLOW_0.isSubRelStr (YELLOW_1.BoolePoset X) S ∧
      YELLOW_0.isFull (YELLOW_1.BoolePoset X) S ∧
      YELLOW_0.isInfsInheriting (YELLOW_1.BoolePoset X) S ∧
      WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.BoolePoset X) S ∧
      WAYBEL_1.areIsomorphic L S) :
    ∃ X, ∃ c,
      FUNCT_2.isFunctionOf c (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
      WAYBEL_1.isClosure (YELLOW_1.BoolePoset X) c ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) c ∧
      WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) c) := by
  obtain ⟨X, S, hsub, hfull, hinf, hdsp, hiso⟩ := h
  have hBne := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBP := (YELLOW_1.BoolePoset_nonempty_poset X).2
  have hBC := YELLOW_1.BoolePoset_complete X
  have hcs : WAYBEL10.isClosureSystem (YELLOW_1.BoolePoset X) S := ⟨⟨hsub, hfull⟩, hinf⟩
  have hD5 := WAYBEL10.def5 (S := S) hBne hBP hBC
  have hclo := WAYBEL10.closureOp_isClosure hBne hBP hBC hcs
  have hcdsp := WAYBEL10.closureOp_isDirectedSupsPreserving hBne hBP hBC hcs hdsp
  have hIm : YELLOW_2.Image (YELLOW_1.BoolePoset X) (WAYBEL10.closureOp (YELLOW_1.BoolePoset X) S) = S :=
    WAYBEL10.th18 hBne hBP hBC hcs
  have _ := hLne
  exact ⟨X, WAYBEL10.closureOp (YELLOW_1.BoolePoset X) S, hD5.1, hclo, hcdsp, hIm.symm ▸ hiso⟩

/-- Helper: inverse of an isomorphism `f : L1 → L2` is an isomorphism `L2 → L1`. -/
private theorem iso_inv {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f) :
    ∃ g, FUNCT_2.isFunctionOf g L2.carrier L1.carrier ∧
      WAYBEL_0.isIsomorphic L2 L1 g ∧
      (∀ x, x ∈ L1.carrier → FUNCT_1.apply g (FUNCT_1.apply f x) = x) ∧
      (∀ y, y ∈ L2.carrier → FUNCT_1.apply f (FUNCT_1.apply g y) = y) := by
  have ⟨hinj, hrng, hiff⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  let g := FUNCT_1.inv f
  have hfn_g : FUNCT_1.isFunction g := FUNCT_1.inv_isFunction hf.1.1 hinj
  have hdom_g : RELAT_1.dom g = L2.carrier := (FUNCT_1.th33 hinj).1.symm.trans hrng
  have hrng_g : RELAT_1.rng g = L1.carrier := (FUNCT_1.th33 hinj).2.symm.trans hdom
  have hg_fg : ∀ x, x ∈ L1.carrier → FUNCT_1.apply g (FUNCT_1.apply f x) = x := fun x hx =>
    (FUNCT_1.th34 hf.1.1 hinj (hdom.symm ▸ hx)).1
  have hf_gf : ∀ y, y ∈ L2.carrier → FUNCT_1.apply f (FUNCT_1.apply g y) = y := fun y hy =>
    (FUNCT_1.th35 hf.1.1 hinj (hrng.symm ▸ hy)).1
  have hg : FUNCT_2.isFunctionOf g L2.carrier L1.carrier := by
    refine ⟨⟨hfn_g, fun p hp => ?_⟩, fun _ => hdom_g, fun h0 => False.elim (h1ne h0)⟩
    obtain ⟨y, x, heq⟩ := hfn_g.1 p hp
    subst heq
    have hydom : y ∈ RELAT_1.dom g := RELAT_1.pair_mem_dom hp
    have hyL2 : y ∈ L2.carrier := hdom_g ▸ hydom
    have hx_eq : x = FUNCT_1.apply g y := hfn_g.2 y x (FUNCT_1.apply g y) hp ((FUNCT_1.def2 (f := g) (x := y)).1 hydom)
    have hx_rng : x ∈ RELAT_1.rng g := (FUNCT_1.def3 hfn_g.2).mpr ⟨y, hydom, hx_eq⟩
    exact (ZFMISC_1.def2 L2.carrier L1.carrier _).mpr ⟨y, x, hyL2, hrng_g ▸ hx_rng, rfl⟩
  have hginj : FUNCT_1.isOneToOne g := by
    intro y1 y2 hy1 hy2 heq
    have hy1' := hdom_g ▸ hy1
    have hy2' := hdom_g ▸ hy2
    rw [← hf_gf y1 hy1', ← hf_gf y2 hy2', heq]
  have hgiff : ∀ y1 y2, y1 ∈ L2.carrier → y2 ∈ L2.carrier →
      (ORDERS_2.le L2 y1 y2 ↔ ORDERS_2.le L1 (FUNCT_1.apply g y1) (FUNCT_1.apply g y2)) := by
    intro y1 y2 hy1 hy2
    have hgy1 : FUNCT_1.apply g y1 ∈ L1.carrier := FUNCT_2.th5 hg h1ne hy1
    have hgy2 : FUNCT_1.apply g y2 ∈ L1.carrier := FUNCT_2.th5 hg h1ne hy2
    rw [hiff _ _ hgy1 hgy2, hf_gf y1 hy1, hf_gf y2 hy2]
  exact ⟨g, hg, (WAYBEL_0.th66 h2ne h1ne hg).mpr ⟨hginj, hrng_g, hgiff⟩, hg_fg, hf_gf⟩

/-- `WAYBEL13:Lm4` — an isomorphism between up-complete non-empty posets preserves `<<`. -/
theorem lm4 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (huc1 : WAYBEL_0.isUpComplete L1) (huc2 : WAYBEL_0.isUpComplete L2)
    {f x y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f)
    (hx : x ∈ L1.carrier) (hy : y ∈ L1.carrier)
    (hxy : WAYBEL_3.isWayBelow L1 x y) :
    WAYBEL_3.isWayBelow L2 (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  have ⟨g, hg, hgiso, hg_fg, hf_gf⟩ := iso_inv h1ne h2ne hf hiso
  have ⟨_, _, hiff⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have ⟨_, _, hgiff⟩ := (WAYBEL_0.th66 h2ne h1ne hg).mp hgiso
  have hdom_g : RELAT_1.dom g = L2.carrier := hg.2.1 h1ne
  have ⟨_, hgsup⟩ := th20 h2ne h1ne hP2.2.2 hP1.2.2 hg hgiso
  intro D hDsub hDne hDdir hle
  have hIm_sub : RELAT_1.image g D ⊆ L1.carrier := fun a ha =>
    let ⟨b, hbd, _, haeq⟩ := (FUNCT_1.def6 hg.1.1.2).mp ha
    rng_sub_cod hg a ((FUNCT_1.def3 hg.1.1.2).mpr ⟨b, hbd, haeq⟩)
  have hIm_ne : RELAT_1.image g D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨b, hbD⟩ := XBOOLE_0.th7 hDne
    have hm : FUNCT_1.apply g b ∈ RELAT_1.image g D :=
      (FUNCT_1.def6 hg.1.1.2).mpr ⟨b, hdom_g.symm ▸ hDsub b hbD, hbD, rfl⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
  have hIm_dir : WAYBEL_0.isDirected L1 (RELAT_1.image g D) := by
    intro a1 a2 _ _ ha1 ha2
    obtain ⟨b1, hb1d, hb1D, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp ha1
    obtain ⟨b2, hb2d, hb2D, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp ha2
    obtain ⟨b3, hb3L2, hb3D, h13, h23⟩ := hDdir b1 b2 (hdom_g ▸ hb1d) (hdom_g ▸ hb2d) hb1D hb2D
    exact ⟨FUNCT_1.apply g b3, FUNCT_2.th5 hg h1ne hb3L2,
      (FUNCT_1.def6 hg.1.1.2).mpr ⟨b3, hdom_g.symm ▸ hb3L2, hb3D, rfl⟩,
      (hgiff b1 b3 (hdom_g ▸ hb1d) hb3L2).mp h13, (hgiff b2 b3 (hdom_g ▸ hb2d) hb3L2).mp h23⟩
  have hexD : YELLOW_0.exSupOf D L2 := (YELLOW_0.th15 hP2.2.2 D).mpr (huc2 D hDsub hDne hDdir)
  have ⟨_, hgsup_eq⟩ := hgsup D hDsub hexD
  have hsupD_L2 : YELLOW_0.sup D L2 ∈ L2.carrier := (YELLOW_0.def9 hexD).1
  have hy_le : ORDERS_2.le L1 y (YELLOW_0.sup (RELAT_1.image g D) L1) := by
    rw [hgsup_eq, ← hg_fg y hy]
    exact (hgiff (FUNCT_1.apply f y) (YELLOW_0.sup D L2) (FUNCT_2.th5 hf h2ne hy) hsupD_L2).mp hle
  obtain ⟨a, haL1, haIm, hxa⟩ := hxy (RELAT_1.image g D) hIm_sub hIm_ne hIm_dir hy_le
  obtain ⟨b, hbd, hbD, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp haIm
  have hbL2 : b ∈ L2.carrier := hdom_g ▸ hbd
  have hfx_b : ORDERS_2.le L2 (FUNCT_1.apply f x) b := by
    rw [← hf_gf b hbL2]
    exact (hiff x (FUNCT_1.apply g b) hx haL1).mp hxa
  have _ := huc1
  exact ⟨b, hbL2, hbD, hfx_b⟩

/-- `WAYBEL13:27` (`Th27`) — an isomorphism between up-complete non-empty posets
preserves and reflects `<<`. -/
theorem th27 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (huc1 : WAYBEL_0.isUpComplete L1) (huc2 : WAYBEL_0.isUpComplete L2)
    {f x y : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f)
    (hx : x ∈ L1.carrier) (hy : y ∈ L1.carrier) :
    WAYBEL_3.isWayBelow L1 x y ↔ WAYBEL_3.isWayBelow L2 (FUNCT_1.apply f x) (FUNCT_1.apply f y) := by
  constructor
  · exact lm4 h1ne h2ne hP1 hP2 huc1 huc2 hf hiso hx hy
  · intro hfxy
    have ⟨g, hg, hgiso, hg_fg, _⟩ := iso_inv h1ne h2ne hf hiso
    have h := lm4 h2ne h1ne hP2 hP1 huc2 huc1 hg hgiso (FUNCT_2.th5 hf h2ne hx) (FUNCT_2.th5 hf h2ne hy) hfxy
    rwa [hg_fg x hx, hg_fg y hy] at h

/-- `WAYBEL13:28` (`Th28`) — an isomorphism between up-complete non-empty posets
preserves and reflects compactness. -/
theorem th28 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (huc1 : WAYBEL_0.isUpComplete L1) (huc2 : WAYBEL_0.isUpComplete L2)
    {f x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f)
    (hx : x ∈ L1.carrier) :
    WAYBEL_3.isCompact L1 x ↔ WAYBEL_3.isCompact L2 (FUNCT_1.apply f x) :=
  th27 h1ne h2ne hP1 hP2 huc1 huc2 hf hiso hx hx

/-- `WAYBEL13:29` (`Th29`) — an isomorphism `f` between up-complete non-empty posets
satisfies `f.:(compactbelow x) = compactbelow (f.x)`. -/
theorem th29 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (huc1 : WAYBEL_0.isUpComplete L1) (huc2 : WAYBEL_0.isUpComplete L2)
    {f x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f L1.carrier L2.carrier)
    (hiso : WAYBEL_0.isIsomorphic L1 L2 f)
    (hx : x ∈ L1.carrier) :
    RELAT_1.image f (WAYBEL_8.compactbelow L1 x) = WAYBEL_8.compactbelow L2 (FUNCT_1.apply f x) := by
  have ⟨_, hrng, hiff⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hiso
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  apply TARSKI.th1; intro b
  constructor
  · intro hb
    obtain ⟨a, hadom, hacb, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hb
    have haL1 : a ∈ L1.carrier := hdom ▸ hadom
    have ⟨hax, hac⟩ := (WAYBEL_8.th4 haL1).mp hacb
    exact (WAYBEL_8.th4 (FUNCT_2.th5 hf h2ne haL1)).mpr
      ⟨(hiff a x haL1 hx).mp hax, (th28 h1ne h2ne hP1 hP2 huc1 huc2 hf hiso haL1).mp hac⟩
  · intro hb
    have hbL2 : b ∈ L2.carrier := ((AXIOMS.sep_iff _ _ b).mp hb).1
    have ⟨hbfx, hbc⟩ := (WAYBEL_8.th4 hbL2).mp hb
    obtain ⟨a, hadom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hrng.symm ▸ hbL2)
    have haL1 : a ∈ L1.carrier := hdom ▸ hadom
    have hacb : a ∈ WAYBEL_8.compactbelow L1 x :=
      (WAYBEL_8.th4 haL1).mpr ⟨(hiff a x haL1 hx).mpr hbfx, (th28 h1ne h2ne hP1 hP2 huc1 huc2 hf hiso haL1).mpr hbc⟩
    exact (FUNCT_1.def6 hf.1.1.2).mpr ⟨a, hadom, hacb, rfl⟩

/-- `WAYBEL13:30` (`Th30`) — up-completeness is preserved by order isomorphisms. -/
theorem th30 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (hiso : WAYBEL_1.areIsomorphic L1 L2) (huc1 : WAYBEL_0.isUpComplete L1) :
    WAYBEL_0.isUpComplete L2 := by
  obtain ⟨f, hf, hfiso⟩ := hiso
  have ⟨g, hg, hgiso, _, hf_gf⟩ := iso_inv h1ne h2ne hf hfiso
  have ⟨_, _, hgiff⟩ := (WAYBEL_0.th66 h2ne h1ne hg).mp hgiso
  have hdom_g : RELAT_1.dom g = L2.carrier := hg.2.1 h1ne
  have ⟨_, hfsup⟩ := th20 h1ne h2ne hP1.2.2 hP2.2.2 hf hfiso
  intro D hDsub hDne hDdir
  have hIm_sub : RELAT_1.image g D ⊆ L1.carrier := fun a ha =>
    let ⟨b, hbd, _, haeq⟩ := (FUNCT_1.def6 hg.1.1.2).mp ha
    rng_sub_cod hg a ((FUNCT_1.def3 hg.1.1.2).mpr ⟨b, hbd, haeq⟩)
  have hIm_ne : RELAT_1.image g D ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    obtain ⟨b, hbD⟩ := XBOOLE_0.th7 hDne
    have hm : FUNCT_1.apply g b ∈ RELAT_1.image g D :=
      (FUNCT_1.def6 hg.1.1.2).mpr ⟨b, hdom_g.symm ▸ hDsub b hbD, hbD, rfl⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
  have hIm_dir : WAYBEL_0.isDirected L1 (RELAT_1.image g D) := by
    intro a1 a2 _ _ ha1 ha2
    obtain ⟨b1, hb1d, hb1D, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp ha1
    obtain ⟨b2, hb2d, hb2D, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp ha2
    obtain ⟨b3, hb3L2, hb3D, h13, h23⟩ := hDdir b1 b2 (hdom_g ▸ hb1d) (hdom_g ▸ hb2d) hb1D hb2D
    exact ⟨FUNCT_1.apply g b3, FUNCT_2.th5 hg h1ne hb3L2,
      (FUNCT_1.def6 hg.1.1.2).mpr ⟨b3, hdom_g.symm ▸ hb3L2, hb3D, rfl⟩,
      (hgiff b1 b3 (hdom_g ▸ hb1d) hb3L2).mp h13, (hgiff b2 b3 (hdom_g ▸ hb2d) hb3L2).mp h23⟩
  have hex1 : YELLOW_0.exSupOf (RELAT_1.image g D) L1 :=
    (YELLOW_0.th15 hP1.2.2 _).mpr (huc1 _ hIm_sub hIm_ne hIm_dir)
  have ⟨hex2, _⟩ := hfsup _ hIm_sub hex1
  have hfgD : RELAT_1.image f (RELAT_1.image g D) = D := by
    have hdom_f : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
    apply TARSKI.th1; intro b
    constructor
    · intro hb
      obtain ⟨a, _, haIm, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hb
      obtain ⟨b', hb'd, hb'D, rfl⟩ := (FUNCT_1.def6 hg.1.1.2).mp haIm
      rwa [hf_gf b' (hdom_g ▸ hb'd)]
    · intro hbD
      have hbL2 := hDsub b hbD
      have hgb_Im : FUNCT_1.apply g b ∈ RELAT_1.image g D :=
        (FUNCT_1.def6 hg.1.1.2).mpr ⟨b, hdom_g.symm ▸ hbL2, hbD, rfl⟩
      exact (FUNCT_1.def6 hf.1.1.2).mpr ⟨FUNCT_1.apply g b, hdom_f.symm ▸ FUNCT_2.th5 hg h1ne hbL2, hgb_Im, (hf_gf b hbL2).symm⟩
  rw [hfgD] at hex2
  exact (YELLOW_0.th15 hP2.2.2 D).mp hex2

/-- `WAYBEL13:31` (`Th31`) — axiom K is preserved by order isomorphisms between
non-empty posets when `L1` is complete. -/
theorem th31 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (hiso : WAYBEL_1.areIsomorphic L1 L2)
    (hC1 : LATTICE3.isCompletePoset L1) (hK1 : WAYBEL_8.isSatisfyingAxiomK L1) :
    WAYBEL_8.isSatisfyingAxiomK L2 := by
  have huc1 : WAYBEL_0.isUpComplete L1 := fun X _ _ _ => hC1 X
  have huc2 : WAYBEL_0.isUpComplete L2 := th30 h1ne h2ne hP1 hP2 hiso huc1
  obtain ⟨f, hf, hfiso⟩ := hiso
  have ⟨_, hrng, _⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hfiso
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  have ⟨_, hfsup⟩ := th20 h1ne h2ne hP1.2.2 hP2.2.2 hf hfiso
  intro y hy
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hrng.symm ▸ hy)
  have hxL1 : x ∈ L1.carrier := hdom ▸ hxdom
  have hcb_sub : WAYBEL_8.compactbelow L1 x ⊆ L1.carrier := fun z hz => ((AXIOMS.sep_iff _ _ z).mp hz).1
  have hex1 : YELLOW_0.exSupOf (WAYBEL_8.compactbelow L1 x) L1 := (YELLOW_0.th17 hC1 hP1.2.2 _).1
  have ⟨_, hsup_eq⟩ := hfsup _ hcb_sub hex1
  rw [th29 h1ne h2ne hP1 hP2 huc1 huc2 hf hfiso hxL1] at hsup_eq
  rw [hsup_eq, ← hK1 x hxL1]

/-- `WAYBEL13:32` (`Th32`) — algebraicity is preserved by order isomorphisms between
sup-semilattices when `L1` is lower-bounded and algebraic. -/
theorem th32 {L1 L2 : RelStr.{u}}
    (h1ne : ¬ STRUCT_0.isEmpty L1.toOneSorted) (h2ne : ¬ STRUCT_0.isEmpty L2.toOneSorted)
    (hP1 : ORDERS_2.isPoset L1) (hP2 : ORDERS_2.isPoset L2)
    (hS1 : LATTICE3.withSuprema L1) (hS2 : LATTICE3.withSuprema L2)
    (hlb1 : YELLOW_0.isLowerBounded L1)
    (hiso : WAYBEL_1.areIsomorphic L1 L2) (halg1 : WAYBEL_8.isAlgebraic L1) :
    WAYBEL_8.isAlgebraic L2 := by
  have _ := hS2
  have hC1 : LATTICE3.isCompletePoset L1 :=
    WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hP1 hS1 hlb1 halg1.2.1
  have huc2 : WAYBEL_0.isUpComplete L2 := th30 h1ne h2ne hP1 hP2 hiso halg1.2.1
  have hK2 : WAYBEL_8.isSatisfyingAxiomK L2 := th31 h1ne h2ne hP1 hP2 hiso hC1 halg1.2.2
  obtain ⟨f, hf, hfiso⟩ := hiso
  have ⟨_, hrng, hiff⟩ := (WAYBEL_0.th66 h1ne h2ne hf).mp hfiso
  have hdom : RELAT_1.dom f = L1.carrier := hf.2.1 h2ne
  refine ⟨fun y hy => ?_, huc2, hK2⟩
  obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hf.1.1.2).mp (hrng.symm ▸ hy)
  have hxL1 : x ∈ L1.carrier := hdom ▸ hxdom
  rw [← th29 h1ne h2ne hP1 hP2 halg1.2.1 huc2 hf hfiso hxL1]
  have hdx := halg1.1 x hxL1
  constructor
  · intro h0
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 hdx.1
    have haL1 : a ∈ L1.carrier := ((AXIOMS.sep_iff _ _ a).mp ha).1
    have hm : FUNCT_1.apply f a ∈ RELAT_1.image f (WAYBEL_8.compactbelow L1 x) :=
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨a, hdom.symm ▸ haL1, ha, rfl⟩
    exact (XBOOLE_0.empty_iff _).mp (h0 ▸ hm)
  · intro b1 b2 _ _ hb1 hb2
    obtain ⟨a1, ha1d, ha1cb, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hb1
    obtain ⟨a2, ha2d, ha2cb, rfl⟩ := (FUNCT_1.def6 hf.1.1.2).mp hb2
    obtain ⟨a3, ha3L1, ha3cb, h13, h23⟩ := hdx.2 a1 a2 (hdom ▸ ha1d) (hdom ▸ ha2d) ha1cb ha2cb
    exact ⟨FUNCT_1.apply f a3, FUNCT_2.th5 hf h2ne ha3L1,
      (FUNCT_1.def6 hf.1.1.2).mpr ⟨a3, hdom.symm ▸ ha3L1, ha3cb, rfl⟩,
      (hiff a1 a3 (hdom ▸ ha1d) ha3L1).mp h13, (hiff a2 a3 (hdom ▸ ha2d) ha3L1).mp h23⟩

/-- `WAYBEL13:Lm5` — if a lattice `L` is isomorphic to `Image c` for a directed-sups-preserving
closure operator `c` on `BoolePoset X`, then `L` is algebraic. -/
theorem lm5 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L)
    (h : ∃ X, ∃ c,
      FUNCT_2.isFunctionOf c (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
      WAYBEL_1.isClosure (YELLOW_1.BoolePoset X) c ∧
      WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) c ∧
      WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) c)) :
    WAYBEL_8.isAlgebraic L := by
  obtain ⟨X, c, hc, hclo, hdsp, hiso⟩ := h
  have hBne := (YELLOW_1.BoolePoset_nonempty_poset X).1
  have hBL := (WAYBEL_1.BoolePoset_isBoolean X).1
  have ⟨hImL, hImAlg⟩ := WAYBEL_8.th24 hBL (WAYBEL_8.th31 X) hBne hc hclo hdsp
  have hIm_ne : ¬ STRUCT_0.isEmpty (YELLOW_2.Image (YELLOW_1.BoolePoset X) c).toOneSorted := hImL.1.1
  have hIm_lb : YELLOW_0.isLowerBounded (YELLOW_2.Image (YELLOW_1.BoolePoset X) c) := by
    have hIm_sub : YELLOW_0.isSubRelStr (YELLOW_1.BoolePoset X) (YELLOW_2.Image (YELLOW_1.BoolePoset X) c) :=
      ⟨rng_sub_cod hc, fun p hp => ((XBOOLE_0.def4 _ _ _).mp hp).1⟩
    have hIm_full : YELLOW_0.isFull (YELLOW_1.BoolePoset X) (YELLOW_2.Image (YELLOW_1.BoolePoset X) c) := rfl
    have hbotB : YELLOW_0.Bottom (YELLOW_1.BoolePoset X) ∈ (YELLOW_1.BoolePoset X).carrier :=
      Bottom_mem (WAYBEL_1.BoolePoset_isBoolean X).2.1.1 hBL.2.2.2.2
    have hcbot_Im : FUNCT_1.apply c (YELLOW_0.Bottom (YELLOW_1.BoolePoset X)) ∈
        (YELLOW_2.Image (YELLOW_1.BoolePoset X) c).carrier :=
      (FUNCT_1.def3 hc.1.1.2).mpr ⟨_, (hc.2.1 hBne).symm ▸ hbotB, rfl⟩
    refine ⟨FUNCT_1.apply c (YELLOW_0.Bottom (YELLOW_1.BoolePoset X)), hcbot_Im, fun y hy _ => ?_⟩
    have hyB : y ∈ (YELLOW_1.BoolePoset X).carrier := hIm_sub.1 y hy
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 hc.1.1.2).mp hy
    have hxB : x ∈ (YELLOW_1.BoolePoset X).carrier := (hc.2.1 hBne) ▸ hxdom
    have hleB : ORDERS_2.le (YELLOW_1.BoolePoset X)
        (FUNCT_1.apply c (YELLOW_0.Bottom (YELLOW_1.BoolePoset X))) (FUNCT_1.apply c x) :=
      hclo.1.2 _ x hbotB hxB (YELLOW_0.th44 (WAYBEL_1.BoolePoset_isBoolean X).2.1.1 hBL.2.2.2.2 hxB)
    exact YELLOW_0.th60 hIm_full hleB hcbot_Im hy
  obtain ⟨f, hf, hfiso⟩ := hiso
  have ⟨g, hg, hgiso, _, _⟩ := iso_inv hLne hIm_ne hf hfiso
  exact th32 hIm_ne hLne hImL.2.2 hL.2.2 hImL.2.1 hL.2.1 hIm_lb ⟨g, hg, hgiso⟩ hImAlg

/-- `WAYBEL13:33` (`Th33`) — for a continuous lower-bounded sup-semilattice `L`,
`SupMap L` is `infs-preserving` and `sups-preserving`. -/
theorem th33 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hss : WAYBEL_0.isSupSemilattice L) (hlb : YELLOW_0.isLowerBounded L)
    (hcont : WAYBEL_3.isContinuous L) :
    WAYBEL_0.isInfsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) ∧
      WAYBEL_0.isSupsPreserving (YELLOW_1.InclPoset (WAYBEL_0.Ids L)) L (YELLOW_2.SupMap L) := by
  have hP := hss.2
  have hC : LATTICE3.isCompletePoset L :=
    WAYBEL_0.upComplete_withSuprema_lowerBounded_complete hP hss.1 hlb hcont.2.1
  have hIne : ¬ STRUCT_0.isEmpty (YELLOW_1.InclPoset (WAYBEL_0.Ids L)).toOneSorted :=
    YELLOW_2.Ids_nonempty hLne hP.1 hP.2.1
  have hSup_fn := YELLOW_2.SupMap_isFunctionOf hLne hP hcont.2.1
  have hadj := WAYBEL_5.thm21_1_imp_4 hLne hcont hlb hss
  exact ⟨WAYBEL_1.th12 hIne hLne (YELLOW_1.InclPoset_poset _) hP hSup_fn hadj,
    (WAYBEL_1.th57 hLne hP hC).2⟩

/-- `WAYBEL13:34` (`Th34`, Theorem 4.15 (1) ↔ (2)) — a lower-bounded lattice `L` is algebraic
iff it is isomorphic to an infs- and directed-sups-inheriting full `SubRelStr` of `BoolePoset X`
(with `X ≠ ∅` in the forward direction). -/
theorem th34 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) :
    (WAYBEL_8.isAlgebraic L →
      ∃ X, X ≠ (∅ : TarskiSet.{u}) ∧ ∃ S : RelStr.{u},
        YELLOW_0.isSubRelStr (YELLOW_1.BoolePoset X) S ∧
        YELLOW_0.isFull (YELLOW_1.BoolePoset X) S ∧
        YELLOW_0.isInfsInheriting (YELLOW_1.BoolePoset X) S ∧
        WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.BoolePoset X) S ∧
        WAYBEL_1.areIsomorphic L S) ∧
    ((∃ X, ∃ S : RelStr.{u},
        YELLOW_0.isSubRelStr (YELLOW_1.BoolePoset X) S ∧
        YELLOW_0.isFull (YELLOW_1.BoolePoset X) S ∧
        YELLOW_0.isInfsInheriting (YELLOW_1.BoolePoset X) S ∧
        WAYBEL_0.isDirectedSupsInheriting (YELLOW_1.BoolePoset X) S ∧
        WAYBEL_1.areIsomorphic L S) → WAYBEL_8.isAlgebraic L) :=
  ⟨fun halg => lm1 hLne hL hlb halg, fun h => lm5 hLne hL (lm3 hLne h)⟩

/-- `WAYBEL13:35` (`Th35`, Theorem 4.15 (1) ↔ (3)) — a lower-bounded lattice `L` is algebraic
iff it is isomorphic to `Image c` for a directed-sups-preserving closure operator `c` on `BoolePoset X`
(with `X ≠ ∅` in the forward direction). -/
theorem th35 {L : RelStr.{u}} (hLne : ¬ STRUCT_0.isEmpty L.toOneSorted)
    (hL : WAYBEL_0.isLATTICE L) (hlb : YELLOW_0.isLowerBounded L) :
    (WAYBEL_8.isAlgebraic L →
      ∃ X, X ≠ (∅ : TarskiSet.{u}) ∧ ∃ c,
        FUNCT_2.isFunctionOf c (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
        WAYBEL_1.isClosure (YELLOW_1.BoolePoset X) c ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) c ∧
        WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) c)) ∧
    ((∃ X, ∃ c,
        FUNCT_2.isFunctionOf c (YELLOW_1.BoolePoset X).carrier (YELLOW_1.BoolePoset X).carrier ∧
        WAYBEL_1.isClosure (YELLOW_1.BoolePoset X) c ∧
        WAYBEL_0.isDirectedSupsPreserving (YELLOW_1.BoolePoset X) (YELLOW_1.BoolePoset X) c ∧
        WAYBEL_1.areIsomorphic L (YELLOW_2.Image (YELLOW_1.BoolePoset X) c)) → WAYBEL_8.isAlgebraic L) :=
  ⟨fun halg => lm2 hLne (lm1 hLne hL hlb halg), fun h => lm5 hLne hL h⟩

end WAYBEL13
