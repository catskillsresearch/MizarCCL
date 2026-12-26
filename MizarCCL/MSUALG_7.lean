/-
Copyright (c) 1990-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/
module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.REALSET1
public import MizarCCL.ORDINAL1
public import MizarCCL.CARD_1
public import MizarCCL.NUMBERS
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.XXREAL_2
public import MizarCCL.XCMPLX_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.RCOMP_1
public import MizarCCL.EQREL_1
public import MizarCCL.PBOOLE
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3
public import MizarCCL.NAT_LAT
public import MizarCCL.REAL_LAT
public import MizarCCL.REALSET1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_1
public import MizarCCL.XXREAL_2
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.FUNCT_3
public import MizarCCL.REAL_LAT
public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_4
public import MizarCCL.MSUALG_5
public import MizarCCL.MSSUBFAM
public import MizarCCL.CLOSURE2
public import MizarCCL.VECTSP_8

/-!
# MSUALG_7 — More on the Lattice of Many-Sorted Equivalence Relations

1–1 translation of Mizar `MSUALG_7` (`vendor/mml/msualg_7.miz`).
Covers:
1. Boundedness and completeness of `EqRelLatt M` (`Th1`–`Th10`, `Def1`, 2 registrations).
2. Sublattices inheriting infima (`meet-inheriting`, `Def2`) and suprema (`join-inheriting`, `Def3`)
   and their completeness (`Th11`–`Th19`, 3 registrations).
3. `RealSubLatt(r1, r2)` (`Def4`), its completeness (`Th20`), and counterexamples separating
   `meet-inheriting` and `join-inheriting` sublattices of `RealSubLatt(0, 1)` (`Th21`–`Th24`).
-/

@[expose] public section

namespace MSUALG_7

open AXIOMS TARSKI XBOOLE_0

universe u

/-! ## Private helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem ne_empty_of_mem {x X : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty x (h ▸ hx)

private theorem msProd_apply {I M N i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (PBOOLE.msProd I M N) i = ZFMISC_1.product (FUNCT_1.apply M i) (FUNCT_1.apply N i) :=
  PBOOLE.msLambda_apply _ hi

private theorem msProd_isManySortedSet (I M N : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (PBOOLE.msProd I M N) :=
  PBOOLE.msLambda_isManySortedSet I _

private theorem id_subset_equiv {X R : TarskiSet.{u}}
    (hR : EQREL_1.isEquivalenceRelation X R) : RELAT_1.id X ⊆ R := by
  intro p hp
  rcases (FUNCT_1.id_isFunction X).1 p hp with ⟨x, y, rfl⟩
  rcases (RELAT_1.def10 X x y).mp hp with ⟨hx, rfl⟩
  have ⟨z, hxz⟩ := (RELAT_1.dom_iff R x).mp (hR.2.1.symm ▸ hx)
  have hxf : x ∈ RELAT_1.field R := (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((RELAT_1.dom_iff R x).mpr ⟨z, hxz⟩))
  have hzf : z ∈ RELAT_1.field R := (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((RELAT_1.rng_iff R z).mpr ⟨x, hxz⟩))
  exact hR.2.2.2 x z x hxf hzf hxf hxz (hR.2.2.1 x z hxf hzf hxz)

private theorem msProd_isEquivRel_at {I M i : TarskiSet.{u}} (hi : i ∈ I) :
    EQREL_1.isEquivalenceRelation (FUNCT_1.apply M i) (FUNCT_1.apply (PBOOLE.msProd I M M) i) := by
  rw [msProd_apply hi]
  have hdom : RELAT_1.dom (ZFMISC_1.product (FUNCT_1.apply M i) (FUNCT_1.apply M i)) = FUNCT_1.apply M i := by
    apply TARSKI.extensionality; intro x
    rw [RELAT_1.dom_iff]
    exact ⟨fun ⟨y, hxy⟩ => (ZFMISC_1.th87.mp hxy).1, fun hx => ⟨x, ZFMISC_1.th87.mpr ⟨hx, hx⟩⟩⟩
  refine ⟨TARSKI.subset_refl _, hdom, ?_, ?_⟩
  · intro x y _ _ hxy; have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hxy; exact ZFMISC_1.th87.mpr ⟨hy, hx⟩
  · intro x y z _ _ _ hxy hyz
    exact ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp hxy).1, (ZFMISC_1.th87.mp hyz).2⟩

/-! ## Section 1: Lattice of Many-Sorted Equivalence Relations is Bounded and Complete (`Th1`–`Th10`, `Def1`) -/

/-- `MSUALG_7:1` (`Th1`): `id M` is an `Equivalence_Relation of M`. -/
theorem th1 {I M : TarskiSet.{u}} :
    MSUALG_5.isMSEquivalenceRelation I M (MSUALG_3.msId I M) :=
  MSUALG_5.msId_isMSEquivalenceRelation

/-- `MSUALG_7:2` (`Th2`): `[|M, M|]` is an `Equivalence_Relation of M`. -/
theorem th2 {I M : TarskiSet.{u}} :
    MSUALG_5.isMSEquivalenceRelation I M (PBOOLE.msProd I M M) :=
  ⟨⟨msProd_isManySortedSet I M M, fun _ hi => (msProd_isEquivRel_at hi).1⟩, fun _ hi => msProd_isEquivRel_at hi⟩

/-- Cluster registration: `EqRelLatt M` is bounded (`01_Lattice`). -/
theorem EqRelLattMS_isBounded (I M : TarskiSet.{u}) :
    LATTICES.isBounded (MSUALG_5.EqRelLattMS I M) := by
  have hLat := MSUALG_5.EqRelLattMS_isLattice I M
  refine ⟨?_, ?_⟩
  · -- lower-bounded: Bottom = id M
    refine ⟨MSUALG_3.msId I M, MSUALG_5.EqRelLattMSCarrier_mem.mpr th1, fun a ha => ?_⟩
    have haE := MSUALG_5.EqRelLattMSCarrier_mem.mp ha
    have hsub : PBOOLE.msSub I (MSUALG_3.msId I M) a := by
      intro i hi
      rw [MSUALG_3.def1 hi]
      exact id_subset_equiv (haE.2 i hi)
    have hmeet : LATTICES.meet (MSUALG_5.EqRelLattMS I M).toMeetSemiLattStr (MSUALG_3.msId I M) a =
        MSUALG_3.msId I M := by
      rw [MSUALG_5.EqRelLattMS_meet th1 haE]
      refine PBOOLE.th3 (PBOOLE.msInter_isManySortedSet I _ _) th1.1.1 (fun i hi => ?_)
      rw [PBOOLE.def5 hi]
      exact XBOOLE_1.th28 (hsub i hi)
    exact ⟨hmeet, (hLat.2.2.2.2.1 _ _ ha (MSUALG_5.EqRelLattMSCarrier_mem.mpr th1)).trans hmeet⟩
  · -- upper-bounded: Top = [|M, M|]
    refine ⟨PBOOLE.msProd I M M, MSUALG_5.EqRelLattMSCarrier_mem.mpr th2, fun a ha => ?_⟩
    have haE := MSUALG_5.EqRelLattMSCarrier_mem.mp ha
    have hjoin : LATTICES.join (MSUALG_5.EqRelLattMS I M).toJoinSemiLattStr (PBOOLE.msProd I M M) a =
        PBOOLE.msProd I M M := by
      rw [MSUALG_5.EqRelLattMS_join th2 haE]
      refine PBOOLE.th3 (MSUALG_5.msEqJoin_isMSEquivalenceRelation th2 haE).1.1 th2.1.1 (fun i hi => ?_)
      rw [MSUALG_5.msEqJoin_apply th2 haE hi]
      have hsub : FUNCT_1.apply a i ⊆ FUNCT_1.apply (PBOOLE.msProd I M M) i := by
        rw [msProd_apply hi]; exact (haE.2 i hi).1
      have hEq1 : FUNCT_1.apply (PBOOLE.msProd I M M) i ∪ FUNCT_1.apply a i =
          FUNCT_1.apply (PBOOLE.msProd I M M) i := by
        rw [XBOOLE_0.union_comm]; exact XBOOLE_1.th12 hsub
      rw [MSUALG_5.th1 (th2.2 i hi) (haE.2 i hi), hEq1, MSUALG_5.th2 (th2.2 i hi)]
    exact ⟨hjoin, (hLat.2.1 _ _ (MSUALG_5.EqRelLattMSCarrier_mem.mpr th2) ha).symm.trans hjoin⟩

/-- `MSUALG_7:3` (`Th3`): `Bottom (EqRelLatt M) = id M`. -/
theorem th3 (I M : TarskiSet.{u}) :
    LATTICES.Bottom (MSUALG_5.EqRelLattMS I M).toMeetSemiLattStr = MSUALG_3.msId I M := by
  have hLat := MSUALG_5.EqRelLattMS_isLattice I M
  have hB := EqRelLattMS_isBounded I M
  have hspec := LATTICES.Bottom_spec hB.1
  have h1 := (hspec.2 (MSUALG_3.msId I M) (MSUALG_5.EqRelLattMSCarrier_mem.mpr th1)).1
  have h2 : LATTICES.meet (MSUALG_5.EqRelLattMS I M).toMeetSemiLattStr (MSUALG_3.msId I M)
      (LATTICES.Bottom (MSUALG_5.EqRelLattMS I M).toMeetSemiLattStr) = MSUALG_3.msId I M := by
    have haE := MSUALG_5.EqRelLattMSCarrier_mem.mp hspec.1
    rw [MSUALG_5.EqRelLattMS_meet th1 haE]
    refine PBOOLE.th3 (PBOOLE.msInter_isManySortedSet I _ _) th1.1.1 (fun i hi => ?_)
    rw [PBOOLE.def5 hi, MSUALG_3.def1 hi]
    exact XBOOLE_1.th28 (id_subset_equiv (haE.2 i hi))
  exact h1.symm.trans ((hLat.2.2.2.2.1 _ _ hspec.1 (MSUALG_5.EqRelLattMSCarrier_mem.mpr th1)).trans h2)

/-- `MSUALG_7:4` (`Th4`): `Top (EqRelLatt M) = [|M, M|]`. -/
theorem th4 (I M : TarskiSet.{u}) :
    LATTICES.Top (MSUALG_5.EqRelLattMS I M).toJoinSemiLattStr = PBOOLE.msProd I M M := by
  have hLat := MSUALG_5.EqRelLattMS_isLattice I M
  have hB := EqRelLattMS_isBounded I M
  have hspec := LATTICES.Top_spec hB.2
  have h1 := (hspec.2 (PBOOLE.msProd I M M) (MSUALG_5.EqRelLattMSCarrier_mem.mpr th2)).1
  have h2 : LATTICES.join (MSUALG_5.EqRelLattMS I M).toJoinSemiLattStr (PBOOLE.msProd I M M)
      (LATTICES.Top (MSUALG_5.EqRelLattMS I M).toJoinSemiLattStr) = PBOOLE.msProd I M M := by
    have haE := MSUALG_5.EqRelLattMSCarrier_mem.mp hspec.1
    rw [MSUALG_5.EqRelLattMS_join th2 haE]
    refine PBOOLE.th3 (MSUALG_5.msEqJoin_isMSEquivalenceRelation th2 haE).1.1 th2.1.1 (fun i hi => ?_)
    rw [MSUALG_5.msEqJoin_apply th2 haE hi, MSUALG_5.th1 (th2.2 i hi) (haE.2 i hi)]
    have hsub : FUNCT_1.apply (LATTICES.Top (MSUALG_5.EqRelLattMS I M).toJoinSemiLattStr) i ⊆
        FUNCT_1.apply (PBOOLE.msProd I M M) i := by rw [msProd_apply hi]; exact (haE.2 i hi).1
    rw [XBOOLE_0.union_comm, XBOOLE_1.th12 hsub, MSUALG_5.th2 (th2.2 i hi)]
  exact h1.symm.trans ((hLat.2.1 _ _ hspec.1 (MSUALG_5.EqRelLattMSCarrier_mem.mpr th2)).trans h2)

/-- `MSUALG_7:5` (`Th5`): every subset `X` of `EqRelLatt M` is a `SubsetFamily of [|M, M|]`. -/
theorem th5 {I M X : TarskiSet.{u}} (hX : X ⊆ (MSUALG_5.EqRelLattMS I M).carrier) :
    CLOSURE2.isSubsetFamily I (PBOOLE.msProd I M M) X := by
  intro x hx
  have hxE := MSUALG_5.EqRelLattMSCarrier_mem.mp (hX x hx)
  refine (CLOSURE2.def1 (msProd_isManySortedSet I M M)).mpr ⟨hxE.1.1, fun i hi => ?_⟩
  rw [msProd_apply hi]; exact (hxE.2 i hi).1

/-- `MSUALG_7:6` (`Th6`): in `EqRelLatt M`, `a ⊑ b ↔ A ⊆ B`. -/
theorem th6 {I M a b : TarskiSet.{u}}
    (ha : MSUALG_5.isMSEquivalenceRelation I M a)
    (hb : MSUALG_5.isMSEquivalenceRelation I M b) :
    LATTICES.le (MSUALG_5.EqRelLattMS I M).toJoinSemiLattStr a b ↔ PBOOLE.msSub I a b := by
  change LATTICES.join (MSUALG_5.EqRelLattMS I M).toJoinSemiLattStr a b = b ↔ PBOOLE.msSub I a b
  rw [MSUALG_5.EqRelLattMS_join ha hb]
  constructor
  · intro heq i hi
    have h1 : FUNCT_1.apply a i ⊆ FUNCT_1.apply (MSUALG_5.msEqJoin I M a b) i := by
      rw [MSUALG_5.msEqJoin_apply ha hb hi, MSUALG_5.th1 (ha.2 i hi) (hb.2 i hi)]
      exact fun x hx => (MSUALG_5.EqCl_spec (XBOOLE_1.th8 (ha.2 i hi).1 (hb.2 i hi).1)).2.1 x
        ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hx))
    rwa [heq] at h1
  · intro hsub
    refine PBOOLE.th3 (MSUALG_5.msEqJoin_isMSEquivalenceRelation ha hb).1.1 hb.1.1 (fun i hi => ?_)
    rw [MSUALG_5.msEqJoin_apply ha hb hi, MSUALG_5.th1 (ha.2 i hi) (hb.2 i hi),
        XBOOLE_1.th12 (hsub i hi), MSUALG_5.th2 (hb.2 i hi)]

/-- `MSUALG_7:7` (`Th7`): if `b ∈ X ⊆ EqRelLatt M`, then `meet |:X:| ⊆ b`. -/
theorem th7 {I M X b : TarskiSet.{u}}
    (hX : X ⊆ (MSUALG_5.EqRelLattMS I M).carrier) (hbX : b ∈ X) :
    PBOOLE.msSub I (MSSUBFAM.msMeet I (PBOOLE.msProd I M M) (CLOSURE2.absMS I X)) b := by
  have hXne : X ≠ (∅ : TarskiSet.{u}) := ne_empty_of_mem hbX
  have hSF := th5 hX
  intro i hi
  rw [MSSUBFAM.def1 hi, CLOSURE2.th14 (msProd_isManySortedSet I M M) hSF hXne hi]
  have hbi : FUNCT_1.apply b i ∈ CLOSURE2.evalSet X i :=
    (CLOSURE2.mem_evalSet (S := X) (i := i)).mpr ⟨b, hbX, rfl⟩
  exact MSSUBFAM.th2 hbi

/-- `MSUALG_7:8` (`Th8`): for non-empty `X ⊆ EqRelLatt M`, `meet |:X:|` is an `Equivalence_Relation of M`. -/
theorem th8 {I M X : TarskiSet.{u}}
    (hX : X ⊆ (MSUALG_5.EqRelLattMS I M).carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    MSUALG_5.isMSEquivalenceRelation I M (MSSUBFAM.msMeet I (PBOOLE.msProd I M M) (CLOSURE2.absMS I X)) := by
  have hSF := th5 hX
  have hAt : ∀ i, i ∈ I → EQREL_1.isEquivalenceRelation (FUNCT_1.apply M i)
      (FUNCT_1.apply (MSSUBFAM.msMeet I (PBOOLE.msProd I M M) (CLOSURE2.absMS I X)) i) := by
    intro i hi
    rw [MSSUBFAM.def1 hi, CLOSURE2.th14 (msProd_isManySortedSet I M M) hSF hXne hi]
    have hex : ∃ b, b ∈ X := Classical.byContradiction (fun h => hXne (XBOOLE_0.empty_eq h))
    rcases hex with ⟨b0, hb0⟩
    have hEne : CLOSURE2.evalSet X i ≠ (∅ : TarskiSet.{u}) :=
      ne_empty_of_mem ((CLOSURE2.mem_evalSet (S := X) (i := i)).mpr ⟨b0, hb0, rfl⟩)
    rw [SETFAM_1.def9 hEne]
    refine EQREL_1.th11 hEne (fun Y hY => ?_)
    rcases (CLOSURE2.mem_evalSet (S := X) (i := i)).mp hY with ⟨b, hbX, rfl⟩
    exact (MSUALG_5.EqRelLattMSCarrier_mem.mp (hX b hbX)).2 i hi
  exact ⟨⟨MSSUBFAM.msMeet_isManySortedSet I _ _, fun i hi => (hAt i hi).1⟩, hAt⟩

/-- `MSUALG_7:def 1` (compatibility of subset-restricted `isCompleteLattice`):
    `L` is complete iff every subset `X ⊆ L.carrier` has a least upper bound in `L`. -/
theorem isCompleteLattice_iff_subset {L : LATTICES.LattStr.{u}} :
    LATTICE3.isCompleteLattice L ↔
      ∀ X, X ⊆ L.carrier → ∃ a, a ∈ L.carrier ∧ LATTICE3.isSetLessThan L X a ∧
        ∀ b, b ∈ L.carrier → LATTICE3.isSetLessThan L X b → LATTICES.le L.toJoinSemiLattStr a b := by
  constructor
  · intro hC X _; exact hC X
  · intro hSub X
    let Y := AXIOMS.sep L.carrier (fun c => c ∈ X)
    have hYsub : Y ⊆ L.carrier := fun c hc => ((AXIOMS.sep_iff _ _ _).mp hc).1
    obtain ⟨p, hp, hYp, hmin⟩ := hSub Y hYsub
    refine ⟨p, hp, ?_, ?_⟩
    · intro q hq hqX; exact hYp q hq ((AXIOMS.sep_iff _ _ _).mpr ⟨hq, hqX⟩)
    · intro r hr hXr
      exact hmin r hr (fun q hq hqY => hXr q hq ((AXIOMS.sep_iff _ _ _).mp hqY).2)

/-- `MSUALG_7:9` (`Th9`): `EqRelLatt M` is a complete lattice. -/
theorem th9 (I M : TarskiSet.{u}) :
    LATTICE3.isCompleteLattice (MSUALG_5.EqRelLattMS I M) := by
  rw [VECTSP_8.isCompleteLattice_iff_inf (MSUALG_5.EqRelLattMS_isLattice I M)]
  intro X hXsub
  by_cases hX : X = (∅ : TarskiSet.{u})
  · refine ⟨PBOOLE.msProd I M M, MSUALG_5.EqRelLattMSCarrier_mem.mpr th2, ?_, ?_⟩
    · intro q _ hqX; rw [hX] at hqX; exact (not_mem_empty q hqX).elim
    · intro b hb _
      have hbE := MSUALG_5.EqRelLattMSCarrier_mem.mp hb
      exact (th6 hbE th2).mpr (fun i hi => by rw [msProd_apply hi]; exact (hbE.2 i hi).1)
  · have hM := th8 hXsub hX
    have hSF := th5 hXsub
    refine ⟨MSSUBFAM.msMeet I (PBOOLE.msProd I M M) (CLOSURE2.absMS I X),
      MSUALG_5.EqRelLattMSCarrier_mem.mpr hM, ?_, ?_⟩
    · intro q hq hqX
      exact (th6 hM (MSUALG_5.EqRelLattMSCarrier_mem.mp hq)).mpr (th7 hXsub hqX)
    · intro b hb hbless
      have hbE := MSUALG_5.EqRelLattMSCarrier_mem.mp hb
      refine (th6 hbE hM).mpr (fun i hi => ?_)
      rw [MSSUBFAM.def1 hi, CLOSURE2.th14 (msProd_isManySortedSet I M M) hSF hX hi]
      refine MSSUBFAM.th4 (by rw [msProd_apply hi]; exact (hbE.2 i hi).1) (fun Z hZ => ?_)
      rcases (CLOSURE2.mem_evalSet (S := X) (i := i)).mp hZ with ⟨q, hqX, rfl⟩
      have hqE := MSUALG_5.EqRelLattMSCarrier_mem.mp (hXsub q hqX)
      exact ((th6 hbE hqE).mp (hbless q (hXsub q hqX) hqX)) i hi

/-- Cluster registration: `EqRelLatt M` is complete. -/
theorem EqRelLattMS_isComplete (I M : TarskiSet.{u}) :
    LATTICE3.isCompleteLattice (MSUALG_5.EqRelLattMS I M) := th9 I M

/-- `MSUALG_7:10` (`Th10`): for non-empty `X ⊆ EqRelLatt M`, `Inf X (EqRelLatt M) = meet |:X:|`. -/
theorem th10 {I M X : TarskiSet.{u}}
    (hX : X ⊆ (MSUALG_5.EqRelLattMS I M).carrier) (hXne : X ≠ (∅ : TarskiSet.{u})) :
    LATTICE3.Inf X (MSUALG_5.EqRelLattMS I M) =
      MSSUBFAM.msMeet I (PBOOLE.msProd I M M) (CLOSURE2.absMS I X) := by
  have hLat := MSUALG_5.EqRelLattMS_isLattice I M
  have hComp := th9 I M
  have hM := th8 hX hXne
  have hSF := th5 hX
  symm
  refine (LATTICE3.th34 hLat hComp (MSUALG_5.EqRelLattMSCarrier_mem.mpr hM)).mpr ⟨?_, ?_⟩
  · intro q hq hqX
    exact (th6 hM (MSUALG_5.EqRelLattMSCarrier_mem.mp hq)).mpr (th7 hX hqX)
  · intro b hb hbless
    have hbE := MSUALG_5.EqRelLattMSCarrier_mem.mp hb
    refine (th6 hbE hM).mpr (fun i hi => ?_)
    rw [MSSUBFAM.def1 hi, CLOSURE2.th14 (msProd_isManySortedSet I M M) hSF hXne hi]
    refine MSSUBFAM.th4 (by rw [msProd_apply hi]; exact (hbE.2 i hi).1) (fun Z hZ => ?_)
    rcases (CLOSURE2.mem_evalSet (S := X) (i := i)).mp hZ with ⟨q, hqX, rfl⟩
    have hqE := MSUALG_5.EqRelLattMSCarrier_mem.mp (hX q hqX)
    exact ((th6 hbE hqE).mp (hbless q (hX q hqX) hqX)) i hi

/-! ## Section 2: Sublattices Inheriting Suprema and Infima (`Def2`–`Def3`, `Th11`–`Th19`) -/

/-- `MSUALG_7:def 2` (`meet-inheriting`): a sublattice `L'` of `L` such that every subset
    `X ⊆ L'.carrier` has `Inf X L ∈ L'.carrier`. -/
def isMeetInheriting (L L9 : LATTICES.LattStr.{u}) : Prop :=
  ∀ X, X ⊆ L9.carrier → LATTICE3.Inf X L ∈ L9.carrier

/-- `MSUALG_7:def 3` (`join-inheriting`): a sublattice `L'` of `L` such that every subset
    `X ⊆ L'.carrier` has `Sup X L ∈ L'.carrier`. -/
def isJoinInheriting (L L9 : LATTICES.LattStr.{u}) : Prop :=
  ∀ X, X ⊆ L9.carrier → LATTICE3.Sup X L ∈ L9.carrier

/-- `MSUALG_7:11` (`Th11`): join, meet, and order in a sublattice `L'` agree with `L`. -/
theorem th11 {L L9 : LATTICES.LattStr.{u}} (hSub : NAT_LAT.isSubLattice L L9)
    {a b : TarskiSet.{u}} (ha : a ∈ L9.carrier) (hb : b ∈ L9.carrier) :
    LATTICES.join L.toJoinSemiLattStr a b = LATTICES.join L9.toJoinSemiLattStr a b ∧
    LATTICES.meet L.toMeetSemiLattStr a b = LATTICES.meet L9.toMeetSemiLattStr a b := by
  have hp : TARSKI.pair a b ∈ ZFMISC_1.product L9.carrier L9.carrier := ZFMISC_1.th87.mpr ⟨ha, hb⟩
  refine ⟨?_, ?_⟩
  · change BINOP_1.apply2 L.L_join a b = BINOP_1.apply2 L9.L_join a b
    rw [hSub.2.2.1, REALSET1.def2]
    exact (FUNCT_1.th49 L.hJoin.1.1.2 hp).symm
  · change BINOP_1.apply2 L.L_meet a b = BINOP_1.apply2 L9.L_meet a b
    rw [hSub.2.2.2, REALSET1.def2]
    exact (FUNCT_1.th49 L.hMeet.1.1.2 hp).symm

private theorem sublattice_le_iff {L L9 : LATTICES.LattStr.{u}} (hSub : NAT_LAT.isSubLattice L L9)
    {a b : TarskiSet.{u}} (ha : a ∈ L9.carrier) (hb : b ∈ L9.carrier) :
    LATTICES.le L.toJoinSemiLattStr a b ↔ LATTICES.le L9.toJoinSemiLattStr a b := by
  change LATTICES.join L.toJoinSemiLattStr a b = b ↔ LATTICES.join L9.toJoinSemiLattStr a b = b
  rw [(th11 hSub ha hb).1]

/-- `MSUALG_7:12` (`Th12`): for `X ⊆ L'.carrier` and `a ∈ L'.carrier`,
    `a is_less_than X` in `L` iff in `L'`. -/
theorem th12 {L L9 : LATTICES.LattStr.{u}} (hSub : NAT_LAT.isSubLattice L L9)
    {X a : TarskiSet.{u}} (hX : X ⊆ L9.carrier) (ha : a ∈ L9.carrier) :
    LATTICE3.isLessThan L a X ↔ LATTICE3.isLessThan L9 a X := by
  constructor
  · intro h q hq hqX
    exact (sublattice_le_iff hSub ha hq).mp (h q (hSub.2.1 q hq) hqX)
  · intro h q _ hqX
    have hq9 : q ∈ L9.carrier := hX q hqX
    exact (sublattice_le_iff hSub ha hq9).mpr (h q hq9 hqX)

/-- `MSUALG_7:13` (`Th13`): for `X ⊆ L'.carrier` and `a ∈ L'.carrier`,
    `X is_less_than a` in `L` iff in `L'`. -/
theorem th13 {L L9 : LATTICES.LattStr.{u}} (hSub : NAT_LAT.isSubLattice L L9)
    {X a : TarskiSet.{u}} (hX : X ⊆ L9.carrier) (ha : a ∈ L9.carrier) :
    LATTICE3.isSetLessThan L X a ↔ LATTICE3.isSetLessThan L9 X a := by
  constructor
  · intro h q hq hqX
    exact (sublattice_le_iff hSub hq ha).mp (h q (hSub.2.1 q hq) hqX)
  · intro h q _ hqX
    have hq9 : q ∈ L9.carrier := hX q hqX
    exact (sublattice_le_iff hSub hq9 ha).mpr (h q hq9 hqX)

/-- `MSUALG_7:14` (`Th14`): every `meet-inheriting` sublattice of a complete lattice is complete. -/
theorem th14 {L L9 : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hM : isMeetInheriting L L9) :
    LATTICE3.isCompleteLattice L9 := by
  rw [VECTSP_8.isCompleteLattice_iff_inf hSub.1]
  intro X hX
  have hInf9 : LATTICE3.Inf X L ∈ L9.carrier := hM X hX
  have hSpec := LATTICE3.Inf_spec hL hC X
  refine ⟨LATTICE3.Inf X L, hInf9, (th12 hSub hX hInf9).mp hSpec.2.1, fun b hb hlb => ?_⟩
  exact (sublattice_le_iff hSub hb hInf9).mp (hSpec.2.2 b (hSub.2.1 b hb) ((th12 hSub hX hb).mpr hlb))

/-- `MSUALG_7:15` (`Th15`): every `join-inheriting` sublattice of a complete lattice is complete. -/
theorem th15 {L L9 : LATTICES.LattStr.{u}} (_hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hJ : isJoinInheriting L L9) :
    LATTICE3.isCompleteLattice L9 := by
  rw [isCompleteLattice_iff_subset]
  intro X hX
  have hSup9 : LATTICE3.Sup X L ∈ L9.carrier := hJ X hX
  have hSpec := LATTICE3.Sup_spec hC X
  refine ⟨LATTICE3.Sup X L, hSup9, (th13 hSub hX hSup9).mp hSpec.2.1, fun b hb hub => ?_⟩
  exact (sublattice_le_iff hSub hSup9 hb).mp (hSpec.2.2 b (hSub.2.1 b hb) ((th13 hSub hX hb).mpr hub))

/-- Cluster registration: existence of a complete `SubLattice` of a complete lattice `L`. -/
theorem exists_complete_SubLattice {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) :
    ∃ L9 : LATTICES.LattStr.{u}, NAT_LAT.isSubLattice L L9 ∧ LATTICE3.isCompleteLattice L9 :=
  ⟨L, NAT_LAT.th15 hL, hC⟩

/-- Cluster registration: `meet-inheriting -> complete` for `SubLattice of L`. -/
theorem meetInheriting_isComplete {L L9 : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hM : isMeetInheriting L L9) :
    LATTICE3.isCompleteLattice L9 := th14 hL hC hSub hM

/-- Cluster registration: `join-inheriting -> complete` for `SubLattice of L`. -/
theorem joinInheriting_isComplete {L L9 : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hJ : isJoinInheriting L L9) :
    LATTICE3.isCompleteLattice L9 := th15 hL hC hSub hJ

/-- `MSUALG_7:16` (`Th16`): in a `meet-inheriting` sublattice, `Inf A' L = Inf A' L'`. -/
theorem th16 {L L9 : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hM : isMeetInheriting L L9) {A9 : TarskiSet.{u}} (hA9 : A9 ⊆ L9.carrier) :
    LATTICE3.Inf A9 L = LATTICE3.Inf A9 L9 := by
  have hC9 := th14 hL hC hSub hM
  have hInf9 : LATTICE3.Inf A9 L ∈ L9.carrier := hM A9 hA9
  have hSpec := LATTICE3.Inf_spec hL hC A9
  refine (LATTICE3.th34 hSub.1 hC9 hInf9).mpr ⟨(th12 hSub hA9 hInf9).mp hSpec.2.1, fun b hb hlb => ?_⟩
  exact (sublattice_le_iff hSub hb hInf9).mp (hSpec.2.2 b (hSub.2.1 b hb) ((th12 hSub hA9 hb).mpr hlb))

/-- `MSUALG_7:17` (`Th17`): in a `join-inheriting` sublattice, `Sup A' L = Sup A' L'`. -/
theorem th17 {L L9 : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hJ : isJoinInheriting L L9) {A9 : TarskiSet.{u}} (hA9 : A9 ⊆ L9.carrier) :
    LATTICE3.Sup A9 L = LATTICE3.Sup A9 L9 := by
  have hC9 := th15 hL hC hSub hJ
  have hSup9 : LATTICE3.Sup A9 L ∈ L9.carrier := hJ A9 hA9
  have hSpec := LATTICE3.Sup_spec hC A9
  have hSpec9 := LATTICE3.Sup_spec hC9 A9
  have h1 : LATTICES.le L9.toJoinSemiLattStr (LATTICE3.Sup A9 L) (LATTICE3.Sup A9 L9) :=
    (sublattice_le_iff hSub hSup9 hSpec9.1).mp
      (hSpec.2.2 _ (hSub.2.1 _ hSpec9.1) ((th13 hSub hA9 hSpec9.1).mpr hSpec9.2.1))
  have h2 : LATTICES.le L9.toJoinSemiLattStr (LATTICE3.Sup A9 L9) (LATTICE3.Sup A9 L) :=
    hSpec9.2.2 _ hSup9 ((th13 hSub hA9 hSup9).mp hSpec.2.1)
  have hj1 : LATTICES.join L9.toJoinSemiLattStr (LATTICE3.Sup A9 L) (LATTICE3.Sup A9 L9) = LATTICE3.Sup A9 L9 := h1
  have hj2 : LATTICES.join L9.toJoinSemiLattStr (LATTICE3.Sup A9 L9) (LATTICE3.Sup A9 L) = LATTICE3.Sup A9 L := h2
  exact hj2.symm.trans ((hSub.1.2.1 _ _ hSpec9.1 hSup9).trans hj1)

/-- `MSUALG_7:18` (`Th18`): for `A = A' ⊆ L'.carrier` in a `meet-inheriting` sublattice, `Inf A L = Inf A' L'`. -/
theorem th18 {L L9 : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hM : isMeetInheriting L L9) {A A9 : TarskiSet.{u}} (hA9 : A9 ⊆ L9.carrier) (hEq : A = A9) :
    LATTICE3.Inf A L = LATTICE3.Inf A9 L9 := by
  subst hEq; exact th16 hL hC hSub hM hA9

/-- `MSUALG_7:19` (`Th19`): for `A = A' ⊆ L'.carrier` in a `join-inheriting` sublattice, `Sup A L = Sup A' L'`. -/
theorem th19 {L L9 : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L)
    (hC : LATTICE3.isCompleteLattice L) (hSub : NAT_LAT.isSubLattice L L9)
    (hJ : isJoinInheriting L L9) {A A9 : TarskiSet.{u}} (hA9 : A9 ⊆ L9.carrier) (hEq : A = A9) :
    LATTICE3.Sup A L = LATTICE3.Sup A9 L9 := by
  subst hEq; exact th17 hL hC hSub hJ hA9

/-! ## Sublattices of the Real Lattice (`Def4`, `Th20`–`Th24`) -/

private theorem closedInt_subset_REAL {r1 r2 : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL) :
    XXREAL_1.closedInt r1 r2 ⊆ NUMBERS.REAL := by
  intro t ht
  have htE : XXREAL_0.isExtReal t := XXREAL_1.closedInt_isExtRealMembered r1 r2 t ht
  have ⟨h1, h2⟩ := (XXREAL_1.th1 htE).mp ht
  have hnePos : t ≠ XXREAL_0.posInfty := by
    intro heq; rw [heq] at h2
    have hr2p : r2 = XXREAL_0.posInfty := XXREAL_0.th4 h2
    rw [hr2p] at hr2; exact XXREAL_0.th8 hr2
  have hneNeg : t ≠ XXREAL_0.negInfty := by
    intro heq; rw [heq] at h1
    have hr1n : r1 = XXREAL_0.negInfty := XXREAL_0.th6 h1
    rw [hr1n] at hr1; exact XXREAL_0.th11 hr1
  rcases XXREAL_0.th14 htE with hR | hP | hN
  · exact hR
  · exact absurd hP hnePos
  · exact absurd hN hneNeg

theorem closedInt_preserv_maxreal {r1 r2 : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL) :
    REALSET1.isPreserv (XXREAL_1.closedInt r1 r2) REAL_LAT.maxreal NUMBERS.REAL := by
  refine ⟨closedInt_subset_REAL hr1 hr2, fun p hp => ?_⟩
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
  have hxR : x ∈ NUMBERS.REAL := closedInt_subset_REAL hr1 hr2 x hx
  have hyR : y ∈ NUMBERS.REAL := closedInt_subset_REAL hr1 hr2 y hy
  change BINOP_1.apply2 REAL_LAT.maxreal x y ∈ XXREAL_1.closedInt r1 r2
  rw [REAL_LAT.def2 hxR hyR]
  rcases XXREAL_0.th16 x y with h | h <;> rw [h]
  · exact hx
  · exact hy

theorem closedInt_preserv_minreal {r1 r2 : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL) :
    REALSET1.isPreserv (XXREAL_1.closedInt r1 r2) REAL_LAT.minreal NUMBERS.REAL := by
  refine ⟨closedInt_subset_REAL hr1 hr2, fun p hp => ?_⟩
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
  have hxR : x ∈ NUMBERS.REAL := closedInt_subset_REAL hr1 hr2 x hx
  have hyR : y ∈ NUMBERS.REAL := closedInt_subset_REAL hr1 hr2 y hy
  change BINOP_1.apply2 REAL_LAT.minreal x y ∈ XXREAL_1.closedInt r1 r2
  rw [REAL_LAT.def1 hxR hyR]
  rcases XXREAL_0.th15 x y with h | h <;> rw [h]
  · exact hx
  · exact hy

/-- `MSUALG_7:def 4` — `RealSubLatt(r1, r2)`: the sublattice of `Real_Lattice` on `[.r1, r2.]`. -/
noncomputable def RealSubLatt {r1 r2 : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL) : LATTICES.LattStr.{u} where
  carrier := XXREAL_1.closedInt r1 r2
  L_join := REALSET1.restrictBinOp REAL_LAT.maxreal (XXREAL_1.closedInt r1 r2)
  hJoin := REALSET1.restrictBinOp_isBinOp REAL_LAT.maxreal_isBinOp (closedInt_preserv_maxreal hr1 hr2)
  L_meet := REALSET1.restrictBinOp REAL_LAT.minreal (XXREAL_1.closedInt r1 r2)
  hMeet := REALSET1.restrictBinOp_isBinOp REAL_LAT.minreal_isBinOp (closedInt_preserv_minreal hr1 hr2)

private theorem restrictBinOp_apply2 {F A x y : TarskiSet.{u}}
    (hF : BINOP_1.isBinOp F NUMBERS.REAL) (hA : A ⊆ NUMBERS.REAL)
    (hx : x ∈ A) (hy : y ∈ A) :
    BINOP_1.apply2 (REALSET1.restrictBinOp F A) x y = BINOP_1.apply2 F x y := by
  have hfn := FUNCT_2.functionOf_isFunction hF
  have hdomF : RELAT_1.dom F = ZFMISC_1.product NUMBERS.REAL NUMBERS.REAL :=
    hF.2.1 (fun h => by have := h ▸ hA x hx; exact (XBOOLE_0.empty_iff _).mp this)
  have hdom : RELAT_1.dom (REALSET1.restrictBinOp F A) = ZFMISC_1.product A A :=
    RELAT_1.th62 (hdomF.symm ▸ ZFMISC_1.th96 hA hA)
  exact FUNCT_1.th47 hfn.2 (hdom.symm ▸ ZFMISC_1.th87.mpr ⟨hx, hy⟩)

private theorem RealSubLatt_join {r1 r2 x y : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL)
    (hx : x ∈ XXREAL_1.closedInt r1 r2) (hy : y ∈ XXREAL_1.closedInt r1 r2) :
    LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr x y = XXREAL_0.max x y := by
  change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.maxreal (XXREAL_1.closedInt r1 r2)) x y = _
  rw [restrictBinOp_apply2 REAL_LAT.maxreal_isBinOp (closedInt_subset_REAL hr1 hr2) hx hy,
      REAL_LAT.def2 (closedInt_subset_REAL hr1 hr2 x hx) (closedInt_subset_REAL hr1 hr2 y hy)]

private theorem RealSubLatt_meet {r1 r2 x y : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL)
    (hx : x ∈ XXREAL_1.closedInt r1 r2) (hy : y ∈ XXREAL_1.closedInt r1 r2) :
    LATTICES.meet (RealSubLatt hr1 hr2).toMeetSemiLattStr x y = XXREAL_0.min x y := by
  change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.minreal (XXREAL_1.closedInt r1 r2)) x y = _
  rw [restrictBinOp_apply2 REAL_LAT.minreal_isBinOp (closedInt_subset_REAL hr1 hr2) hx hy,
      REAL_LAT.def1 (closedInt_subset_REAL hr1 hr2 x hx) (closedInt_subset_REAL hr1 hr2 y hy)]

private theorem RealSubLatt_le_iff {r1 r2 x y : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL)
    (hx : x ∈ XXREAL_1.closedInt r1 r2) (hy : y ∈ XXREAL_1.closedInt r1 r2) :
    LATTICES.le (RealSubLatt hr1 hr2).toJoinSemiLattStr x y ↔ XXREAL_0.le x y := by
  change LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr x y = y ↔ XXREAL_0.le x y
  rw [RealSubLatt_join hr1 hr2 hx hy]
  have hxE := XXREAL_1.closedInt_isExtRealMembered r1 r2 x hx
  have hyE := XXREAL_1.closedInt_isExtRealMembered r1 r2 y hy
  constructor
  · intro h; rw [← h]; exact XXREAL_0.th25 hxE hyE
  · intro hle
    rcases XXREAL_0.th16 x y with h | h
    · have h2 : XXREAL_0.le y x := by
        rw [← h, XXREAL_0.max_comm hxE hyE]; exact XXREAL_0.th25 hyE hxE
      rw [h, XXREAL_0.th1 hxE hyE hle h2]
    · exact h

/-- Cluster registration: `RealSubLatt hr1 hr2` is a `Lattice` when `r1 ≤ r2`. -/
theorem RealSubLatt_isLattice {r1 r2 : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL) (hle : XXREAL_0.le r1 r2) :
    LATTICES.isLattice (RealSubLatt hr1 hr2) := by
  have hne : XXREAL_1.closedInt r1 r2 ≠ ∅ := by
    intro h
    have hr1m : r1 ∈ XXREAL_1.closedInt r1 r2 :=
      (XXREAL_1.th1 (XXREAL_0.real_isExtReal hr1)).mpr
        ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal hr1), hle⟩
    rw [h] at hr1m; exact (XBOOLE_0.empty_iff _).mp hr1m
  have hSub := closedInt_subset_REAL hr1 hr2
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [RealSubLatt_join hr1 hr2 ha hb, RealSubLatt_join hr1 hr2 hb ha]
    exact XXREAL_0.max_comm (XXREAL_0.real_isExtReal (hSub a ha)) (XXREAL_0.real_isExtReal (hSub b hb))
  · intro a b c ha hb hc
    have hab := (closedInt_preserv_maxreal hr1 hr2).2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
    have hbc := (closedInt_preserv_maxreal hr1 hr2).2 _ (ZFMISC_1.th87.mpr ⟨hb, hc⟩)
    change LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr a
        (LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr b c) =
      LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr
        (LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr a b) c
    have hjab : LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr a b ∈ XXREAL_1.closedInt r1 r2 := by
      rw [RealSubLatt_join hr1 hr2 ha hb, ← REAL_LAT.def2 (hSub a ha) (hSub b hb)]; exact hab
    have hjbc : LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr b c ∈ XXREAL_1.closedInt r1 r2 := by
      rw [RealSubLatt_join hr1 hr2 hb hc, ← REAL_LAT.def2 (hSub b hb) (hSub c hc)]; exact hbc
    rw [RealSubLatt_join hr1 hr2 ha hjbc, RealSubLatt_join hr1 hr2 hjab hc,
        RealSubLatt_join hr1 hr2 hb hc, RealSubLatt_join hr1 hr2 ha hb]
    exact (XXREAL_0.th34 (XXREAL_0.real_isExtReal (hSub a ha))
      (XXREAL_0.real_isExtReal (hSub b hb)) (XXREAL_0.real_isExtReal (hSub c hc))).symm
  · intro a b ha hb
    have hab := (closedInt_preserv_minreal hr1 hr2).2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
    have hmab : LATTICES.meet (RealSubLatt hr1 hr2).toMeetSemiLattStr a b ∈ XXREAL_1.closedInt r1 r2 := by
      rw [RealSubLatt_meet hr1 hr2 ha hb, ← REAL_LAT.def1 (hSub a ha) (hSub b hb)]; exact hab
    rw [RealSubLatt_join hr1 hr2 hmab hb, RealSubLatt_meet hr1 hr2 ha hb]
    have h5 := (REAL_LAT.th5 (hSub a ha) (hSub b hb)).1
    rw [REAL_LAT.def1 (hSub a ha) (hSub b hb),
        REAL_LAT.def2 (hSub _ (by rw [← REAL_LAT.def1 (hSub a ha) (hSub b hb)]; exact hab)) (hSub b hb)] at h5
    exact h5
  · intro a b ha hb
    rw [RealSubLatt_meet hr1 hr2 ha hb, RealSubLatt_meet hr1 hr2 hb ha]
    exact XXREAL_0.min_comm (XXREAL_0.real_isExtReal (hSub a ha)) (XXREAL_0.real_isExtReal (hSub b hb))
  · intro a b c ha hb hc
    have hab := (closedInt_preserv_minreal hr1 hr2).2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
    have hbc := (closedInt_preserv_minreal hr1 hr2).2 _ (ZFMISC_1.th87.mpr ⟨hb, hc⟩)
    have hmab : LATTICES.meet (RealSubLatt hr1 hr2).toMeetSemiLattStr a b ∈ XXREAL_1.closedInt r1 r2 := by
      rw [RealSubLatt_meet hr1 hr2 ha hb, ← REAL_LAT.def1 (hSub a ha) (hSub b hb)]; exact hab
    have hmbc : LATTICES.meet (RealSubLatt hr1 hr2).toMeetSemiLattStr b c ∈ XXREAL_1.closedInt r1 r2 := by
      rw [RealSubLatt_meet hr1 hr2 hb hc, ← REAL_LAT.def1 (hSub b hb) (hSub c hc)]; exact hbc
    rw [RealSubLatt_meet hr1 hr2 ha hmbc, RealSubLatt_meet hr1 hr2 hmab hc,
        RealSubLatt_meet hr1 hr2 hb hc, RealSubLatt_meet hr1 hr2 ha hb]
    exact (XXREAL_0.th33 (XXREAL_0.real_isExtReal (hSub a ha))
      (XXREAL_0.real_isExtReal (hSub b hb)) (XXREAL_0.real_isExtReal (hSub c hc))).symm
  · intro a b ha hb
    have hab := (closedInt_preserv_maxreal hr1 hr2).2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
    have hjab : LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr a b ∈ XXREAL_1.closedInt r1 r2 := by
      rw [RealSubLatt_join hr1 hr2 ha hb, ← REAL_LAT.def2 (hSub a ha) (hSub b hb)]; exact hab
    rw [RealSubLatt_meet hr1 hr2 ha hjab, RealSubLatt_join hr1 hr2 ha hb]
    have h6 := (REAL_LAT.th6 (hSub b hb) (hSub a ha)).1
    rw [REAL_LAT.def2 (hSub a ha) (hSub b hb),
        REAL_LAT.def1 (hSub a ha) (hSub _ (by rw [← REAL_LAT.def2 (hSub a ha) (hSub b hb)]; exact hab))] at h6
    exact h6

/-- `MSUALG_7:20` — For real `r1 ≤ r2`, `RealSubLatt(r1, r2)` is a complete lattice. -/
theorem th20 {r1 r2 : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL) (hle : XXREAL_0.le r1 r2) :
    LATTICE3.isCompleteLattice (RealSubLatt hr1 hr2) := by
  intro X
  let Y := X ∩ XXREAL_1.closedInt r1 r2
  have hYE : MEMBERED.isExtRealMembered Y :=
    fun y hy => XXREAL_1.closedInt_isExtRealMembered r1 r2 y ((XBOOLE_0.def4 X _ y).mp hy).2
  by_cases hY : Y = ∅
  · refine ⟨r1, (XXREAL_1.th1 (XXREAL_0.real_isExtReal hr1)).mpr
      ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal hr1), hle⟩, ?_, ?_⟩
    · intro q hq hqX
      have hqY : q ∈ Y := (XBOOLE_0.def4 X _ q).mpr ⟨hqX, hq⟩
      rw [hY] at hqY; exact absurd hqY ((XBOOLE_0.empty_iff _).mp)
    · intro r hr _
      exact (RealSubLatt_le_iff hr1 hr2
        ((XXREAL_1.th1 (XXREAL_0.real_isExtReal hr1)).mpr
          ⟨XXREAL_0.le_refl (XXREAL_0.real_isExtReal hr1), hle⟩) hr).mpr
        ((XXREAL_1.th1 (XXREAL_1.closedInt_isExtRealMembered r1 r2 r hr)).mp hr).1
  · obtain ⟨y0, hy0⟩ := XBOOLE_0.th7 hY
    have hy0C : y0 ∈ XXREAL_1.closedInt r1 r2 := ((XBOOLE_0.def4 X _ y0).mp hy0).2
    have hSpec := XXREAL_2.def3_spec hYE
    have hsupE : XXREAL_0.isExtReal (XXREAL_2.sup Y) := XXREAL_2.sup_isExtReal Y
    have h1 : XXREAL_0.le r1 (XXREAL_2.sup Y) :=
      XXREAL_0.th2 (XXREAL_0.real_isExtReal hr1)
        (XXREAL_1.closedInt_isExtRealMembered r1 r2 y0 hy0C) hsupE
        ((XXREAL_1.th1 (XXREAL_1.closedInt_isExtRealMembered r1 r2 y0 hy0C)).mp hy0C).1
        (hSpec.1.2 y0 hy0)
    have h2 : XXREAL_0.le (XXREAL_2.sup Y) r2 :=
      hSpec.2 r2 ⟨XXREAL_0.real_isExtReal hr2, fun y hy =>
        ((XXREAL_1.th1 (hYE y hy)).mp ((XBOOLE_0.def4 X _ y).mp hy).2).2⟩
    have hsupC : XXREAL_2.sup Y ∈ XXREAL_1.closedInt r1 r2 :=
      (XXREAL_1.th1 hsupE).mpr ⟨h1, h2⟩
    refine ⟨XXREAL_2.sup Y, hsupC, ?_, ?_⟩
    · intro q hq hqX
      exact (RealSubLatt_le_iff hr1 hr2 hq hsupC).mpr
        (hSpec.1.2 q ((XBOOLE_0.def4 X _ q).mpr ⟨hqX, hq⟩))
    · intro r hr hlt
      exact (RealSubLatt_le_iff hr1 hr2 hsupC hr).mpr
        (hSpec.2 r ⟨XXREAL_1.closedInt_isExtRealMembered r1 r2 r hr, fun y hy => by
          have ⟨hyX, hyC⟩ := (XBOOLE_0.def4 X _ y).mp hy
          exact (RealSubLatt_le_iff hr1 hr2 hyC hr).mp (hlt y hyC hyX)⟩)

theorem zero_mem_REAL : (∅ : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  NUMBERS.th19 _ ORDINAL1.empty_isNatural

theorem one_mem_REAL : (FUNCT_3.one : TarskiSet.{u}) ∈ NUMBERS.REAL :=
  NUMBERS.th19 _ (NUMBERS.lm2.symm ▸ ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural)

private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one := by
  refine ⟨XREAL_0.lm8, fun h => ?_⟩
  have h0 : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 _ _).mpr rfl
  rw [← h] at h0; exact (XBOOLE_0.empty_iff _).mp h0

private theorem subset_preserv_maxreal {A : TarskiSet.{u}} (hAR : A ⊆ NUMBERS.REAL) :
    REALSET1.isPreserv A REAL_LAT.maxreal NUMBERS.REAL := by
  refine ⟨hAR, fun p hp => ?_⟩
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
  change BINOP_1.apply2 REAL_LAT.maxreal x y ∈ A
  rw [REAL_LAT.def2 (hAR x hx) (hAR y hy)]
  rcases XXREAL_0.th16 x y with h | h <;> rw [h]
  · exact hx
  · exact hy

private theorem subset_preserv_minreal {A : TarskiSet.{u}} (hAR : A ⊆ NUMBERS.REAL) :
    REALSET1.isPreserv A REAL_LAT.minreal NUMBERS.REAL := by
  refine ⟨hAR, fun p hp => ?_⟩
  rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
  change BINOP_1.apply2 REAL_LAT.minreal x y ∈ A
  rw [REAL_LAT.def1 (hAR x hx) (hAR y hy)]
  rcases XXREAL_0.th15 x y with h | h <;> rw [h]
  · exact hx
  · exact hy

private noncomputable def mkRealSubLatt {A : TarskiSet.{u}} (hAR : A ⊆ NUMBERS.REAL) :
    LATTICES.LattStr.{u} where
  carrier := A
  L_join := REALSET1.restrictBinOp REAL_LAT.maxreal A
  hJoin := REALSET1.restrictBinOp_isBinOp REAL_LAT.maxreal_isBinOp (subset_preserv_maxreal hAR)
  L_meet := REALSET1.restrictBinOp REAL_LAT.minreal A
  hMeet := REALSET1.restrictBinOp_isBinOp REAL_LAT.minreal_isBinOp (subset_preserv_minreal hAR)

private theorem RealSubLatt_sublattice_of_subset {r1 r2 A : TarskiSet.{u}}
    (hr1 : r1 ∈ NUMBERS.REAL) (hr2 : r2 ∈ NUMBERS.REAL)
    (hAne : A ≠ ∅) (hAsub : A ⊆ XXREAL_1.closedInt r1 r2) :
    NAT_LAT.isSubLattice (RealSubLatt hr1 hr2)
      (mkRealSubLatt (fun x hx => closedInt_subset_REAL hr1 hr2 x (hAsub x hx))) := by
  have hAR : A ⊆ NUMBERS.REAL := fun x hx => closedInt_subset_REAL hr1 hr2 x (hAsub x hx)
  have hPresMax : REALSET1.isPreserv A REAL_LAT.maxreal NUMBERS.REAL := by
    refine ⟨hAR, fun p hp => ?_⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    change BINOP_1.apply2 REAL_LAT.maxreal x y ∈ A
    rw [REAL_LAT.def2 (hAR x hx) (hAR y hy)]
    rcases XXREAL_0.th16 x y with h | h <;> rw [h]
    · exact hx
    · exact hy
  have hPresMin : REALSET1.isPreserv A REAL_LAT.minreal NUMBERS.REAL := by
    refine ⟨hAR, fun p hp => ?_⟩
    rcases (ZFMISC_1.def2 _ _ p).mp hp with ⟨x, y, hx, hy, rfl⟩
    change BINOP_1.apply2 REAL_LAT.minreal x y ∈ A
    rw [REAL_LAT.def1 (hAR x hx) (hAR y hy)]
    rcases XXREAL_0.th15 x y with h | h <;> rw [h]
    · exact hx
    · exact hy
  have hLat : LATTICES.isLattice (mkRealSubLatt hAR) := by
    have hL := RealSubLatt_isLattice hr1 hr2 (by
      obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAne
      have haC := hAsub a ha
      have ⟨h1, h2⟩ := (XXREAL_1.th1 (XXREAL_1.closedInt_isExtRealMembered r1 r2 a haC)).mp haC
      exact XXREAL_0.th2 (XXREAL_0.real_isExtReal hr1) (XXREAL_1.closedInt_isExtRealMembered r1 r2 a haC)
        (XXREAL_0.real_isExtReal hr2) h1 h2)
    have hEqJ : ∀ x y, x ∈ A → y ∈ A →
        LATTICES.join (mkRealSubLatt hAR).toJoinSemiLattStr x y =
        LATTICES.join (RealSubLatt hr1 hr2).toJoinSemiLattStr x y := by
      intro x y hx hy
      change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.maxreal A) x y = _
      rw [restrictBinOp_apply2 REAL_LAT.maxreal_isBinOp hAR hx hy,
          REAL_LAT.def2 (hAR x hx) (hAR y hy),
          RealSubLatt_join hr1 hr2 (hAsub x hx) (hAsub y hy)]
    have hEqM : ∀ x y, x ∈ A → y ∈ A →
        LATTICES.meet (mkRealSubLatt hAR).toMeetSemiLattStr x y =
        LATTICES.meet (RealSubLatt hr1 hr2).toMeetSemiLattStr x y := by
      intro x y hx hy
      change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.minreal A) x y = _
      rw [restrictBinOp_apply2 REAL_LAT.minreal_isBinOp hAR hx hy,
          REAL_LAT.def1 (hAR x hx) (hAR y hy),
          RealSubLatt_meet hr1 hr2 (hAsub x hx) (hAsub y hy)]
    refine ⟨hAne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      rw [hEqJ a b ha hb, hEqJ b a hb ha]; exact hL.2.1 a b (hAsub a ha) (hAsub b hb)
    · intro a b c ha hb hc
      have hab : LATTICES.join (mkRealSubLatt hAR).toJoinSemiLattStr a b ∈ A := by
        change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.maxreal A) a b ∈ A
        rw [restrictBinOp_apply2 REAL_LAT.maxreal_isBinOp hAR ha hb]
        exact hPresMax.2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      have hbc : LATTICES.join (mkRealSubLatt hAR).toJoinSemiLattStr b c ∈ A := by
        change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.maxreal A) b c ∈ A
        rw [restrictBinOp_apply2 REAL_LAT.maxreal_isBinOp hAR hb hc]
        exact hPresMax.2 _ (ZFMISC_1.th87.mpr ⟨hb, hc⟩)
      rw [hEqJ a _ ha hbc, hEqJ _ c hab hc, hEqJ b c hb hc, hEqJ a b ha hb]
      exact hL.2.2.1 a b c (hAsub a ha) (hAsub b hb) (hAsub c hc)
    · intro a b ha hb
      have hab : LATTICES.meet (mkRealSubLatt hAR).toMeetSemiLattStr a b ∈ A := by
        change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.minreal A) a b ∈ A
        rw [restrictBinOp_apply2 REAL_LAT.minreal_isBinOp hAR ha hb]
        exact hPresMin.2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      rw [hEqJ _ b hab hb, hEqM a b ha hb]
      exact hL.2.2.2.1 a b (hAsub a ha) (hAsub b hb)
    · intro a b ha hb
      rw [hEqM a b ha hb, hEqM b a hb ha]; exact hL.2.2.2.2.1 a b (hAsub a ha) (hAsub b hb)
    · intro a b c ha hb hc
      have hab : LATTICES.meet (mkRealSubLatt hAR).toMeetSemiLattStr a b ∈ A := by
        change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.minreal A) a b ∈ A
        rw [restrictBinOp_apply2 REAL_LAT.minreal_isBinOp hAR ha hb]
        exact hPresMin.2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      have hbc : LATTICES.meet (mkRealSubLatt hAR).toMeetSemiLattStr b c ∈ A := by
        change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.minreal A) b c ∈ A
        rw [restrictBinOp_apply2 REAL_LAT.minreal_isBinOp hAR hb hc]
        exact hPresMin.2 _ (ZFMISC_1.th87.mpr ⟨hb, hc⟩)
      rw [hEqM a _ ha hbc, hEqM _ c hab hc, hEqM b c hb hc, hEqM a b ha hb]
      exact hL.2.2.2.2.2.1 a b c (hAsub a ha) (hAsub b hb) (hAsub c hc)
    · intro a b ha hb
      have hab : LATTICES.join (mkRealSubLatt hAR).toJoinSemiLattStr a b ∈ A := by
        change BINOP_1.apply2 (REALSET1.restrictBinOp REAL_LAT.maxreal A) a b ∈ A
        rw [restrictBinOp_apply2 REAL_LAT.maxreal_isBinOp hAR ha hb]
        exact hPresMax.2 _ (ZFMISC_1.th87.mpr ⟨ha, hb⟩)
      rw [hEqM a _ ha hab, hEqJ a b ha hb]
      exact hL.2.2.2.2.2.2 a b (hAsub a ha) (hAsub b hb)
  have hSubProd : ZFMISC_1.product A A ⊆ ZFMISC_1.product (XXREAL_1.closedInt r1 r2) (XXREAL_1.closedInt r1 r2) :=
    ZFMISC_1.th96 hAsub hAsub
  refine ⟨hLat, hAsub, ?_, ?_⟩
  · change REALSET1.restrictBinOp REAL_LAT.maxreal A =
      RELAT_1.restrict (REALSET1.restrictBinOp REAL_LAT.maxreal (XXREAL_1.closedInt r1 r2)) (ZFMISC_1.product A A)
    exact (RELAT_1.th74 hSubProd).symm
  · change REALSET1.restrictBinOp REAL_LAT.minreal A =
      RELAT_1.restrict (REALSET1.restrictBinOp REAL_LAT.minreal (XXREAL_1.closedInt r1 r2)) (ZFMISC_1.product A A)
    exact (RELAT_1.th74 hSubProd).symm

/-- `MSUALG_7:21` — There exists a join-inheriting sublattice of `RealSubLatt(0, 1)`
    that is not meet-inheriting. -/
theorem th21 :
    ∃ L9 : LATTICES.LattStr.{u},
      NAT_LAT.isSubLattice (RealSubLatt zero_mem_REAL one_mem_REAL) L9 ∧
      isJoinInheriting (RealSubLatt zero_mem_REAL one_mem_REAL) L9 ∧
      ¬ isMeetInheriting (RealSubLatt zero_mem_REAL one_mem_REAL) L9 := by
  have h0R := zero_mem_REAL.{u}
  have h1R := one_mem_REAL.{u}
  have h01 := zero_lt_one.{u}
  have h0E := XXREAL_0.real_isExtReal h0R
  have h1E := XXREAL_0.real_isExtReal h1R
  have hL := RealSubLatt_isLattice h0R h1R h01.1
  have hC := th20 h0R h1R h01.1
  obtain ⟨c, hcR', h0c, hc1⟩ := XREAL_1.th5 ((XREAL_0.def1 _).mpr h0R) ((XREAL_0.def1 _).mpr h1R) h01
  have hcR : c ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp hcR'
  have hcE : XXREAL_0.isExtReal c := XXREAL_0.real_isExtReal hcR
  let A := TARSKI.singleton (∅ : TarskiSet.{u}) ∪ XXREAL_1.halfOpenL c FUNCT_3.one
  have h0A : (∅ : TarskiSet.{u}) ∈ A :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((TARSKI.def1 _ _).mpr rfl))
  have hAne : A ≠ ∅ := fun h => by rw [h] at h0A; exact (XBOOLE_0.empty_iff _).mp h0A
  have hAsub : A ⊆ XXREAL_1.closedInt ∅ FUNCT_3.one := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hx0 | hxI
    · rw [(TARSKI.def1 _ _).mp hx0]
      exact (XXREAL_1.th1 h0E).mpr ⟨XXREAL_0.le_refl h0E, h01.1⟩
    · have hxE := XXREAL_1.closedInt_isExtRealMembered c FUNCT_3.one x (XXREAL_1.th23 c FUNCT_3.one x hxI)
      have ⟨hcx, hx1⟩ := (XXREAL_1.th2 hxE).mp hxI
      exact (XXREAL_1.th1 hxE).mpr ⟨XXREAL_0.th2 h0E hcE hxE h0c.1 hcx.1, hx1⟩
  let L9 : LATTICES.LattStr.{u} :=
    mkRealSubLatt (fun x hx => closedInt_subset_REAL h0R h1R x (hAsub x hx))
  have hSub := RealSubLatt_sublattice_of_subset h0R h1R hAne hAsub
  refine ⟨L9, hSub, ?_, ?_⟩
  · -- isJoinInheriting
    intro X hXA
    have hSpec := LATTICE3.Sup_spec hC X
    let s := LATTICE3.Sup X (RealSubLatt zero_mem_REAL one_mem_REAL)
    have hsC : s ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hSpec.1
    have hsE : XXREAL_0.isExtReal s := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one s hsC
    by_cases hex : ∃ x, x ∈ X ∧ XXREAL_0.lt c x
    · obtain ⟨x, hxX, hcx⟩ := hex
      have hxC : x ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hAsub x (hXA x hxX)
      have hxE : XXREAL_0.isExtReal x := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one x hxC
      have hxs : XXREAL_0.le x s :=
        (RealSubLatt_le_iff h0R h1R hxC hsC).mp (hSpec.2.1 x hxC hxX)
      have hcs : XXREAL_0.lt c s :=
        ⟨XXREAL_0.th2 hcE hxE hsE hcx.1 hxs, fun heq =>
          hcx.2 (XXREAL_0.th1 hcE hxE hcx.1 (heq ▸ hxs))⟩
      have hs1 : XXREAL_0.le s FUNCT_3.one := ((XXREAL_1.th1 hsE).mp hsC).2
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((XXREAL_1.th2 hsE).mpr ⟨hcs, hs1⟩))
    · have h0C : (∅ : TarskiSet.{u}) ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hAsub ∅ h0A
      have hs0 : XXREAL_0.le s ∅ := by
        refine (RealSubLatt_le_iff h0R h1R hsC h0C).mp (hSpec.2.2 ∅ h0C (fun q hqC hqX => ?_))
        rcases (XBOOLE_0.def3 _ _ _).mp (hXA q hqX) with hq0 | hqI
        · rw [(TARSKI.def1 _ _).mp hq0]
          exact (RealSubLatt_le_iff h0R h1R h0C h0C).mpr (XXREAL_0.le_refl h0E)
        · have hqE := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one q hqC
          exact absurd ⟨q, hqX, ((XXREAL_1.th2 hqE).mp hqI).1⟩ hex
      have h0s : XXREAL_0.le ∅ s := ((XXREAL_1.th1 hsE).mp hsC).1
      have hseq : s = ∅ := XXREAL_0.th1 hsE h0E hs0 h0s
      change s ∈ A; rw [hseq]; exact h0A
  · -- ¬ isMeetInheriting
    intro hMeet
    let X := XXREAL_1.halfOpenL c FUNCT_3.one
    have hXA : X ⊆ A := fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inr hx)
    have hInfA : LATTICE3.Inf X (RealSubLatt zero_mem_REAL one_mem_REAL) ∈ A := hMeet X hXA
    have hSpec := LATTICE3.Inf_spec hL hC X
    let p := LATTICE3.Inf X (RealSubLatt zero_mem_REAL one_mem_REAL)
    have hpC : p ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hSpec.1
    have hpE : XXREAL_0.isExtReal p := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one p hpC
    have hcC : c ∈ XXREAL_1.closedInt ∅ FUNCT_3.one :=
      (XXREAL_1.th1 hcE).mpr ⟨h0c.1, hc1.1⟩
    have hcp : XXREAL_0.le c p := by
      refine (RealSubLatt_le_iff h0R h1R hcC hpC).mp (hSpec.2.2 c hcC (fun q hqC hqX => ?_))
      have hqE := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one q hqC
      exact (RealSubLatt_le_iff h0R h1R hcC hqC).mpr ((XXREAL_1.th2 hqE).mp hqX).1.1
    have hpc : XXREAL_0.le p c := by
      rcases XXREAL_0.le_connected hpE hcE with h | h
      · exact h
      · by_cases heq : c = p
        · rw [heq]; exact XXREAL_0.le_refl hpE
        · have hcp_lt : XXREAL_0.lt c p := ⟨h, heq⟩
          have hpR : XREAL_0.isReal p := (XREAL_0.def1 _).mpr (closedInt_subset_REAL h0R h1R p hpC)
          obtain ⟨d, hdR', hcd, hdp⟩ := XREAL_1.th5 hcR' hpR hcp_lt
          have hdR : d ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp hdR'
          have hdE : XXREAL_0.isExtReal d := XXREAL_0.real_isExtReal hdR
          have hp1 : XXREAL_0.le p FUNCT_3.one := ((XXREAL_1.th1 hpE).mp hpC).2
          have hd1 : XXREAL_0.le d FUNCT_3.one := XXREAL_0.th2 hdE hpE h1E hdp.1 hp1
          have hdX : d ∈ X := (XXREAL_1.th2 hdE).mpr ⟨hcd, hd1⟩
          have hdC : d ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hAsub d (hXA d hdX)
          have hpd : XXREAL_0.le p d := (RealSubLatt_le_iff h0R h1R hpC hdC).mp (hSpec.2.1 d hdC hdX)
          exact absurd (XXREAL_0.th1 hdE hpE hdp.1 hpd) hdp.2
    have hpeq : p = c := XXREAL_0.th1 hpE hcE hpc hcp
    change p ∈ A at hInfA; rw [hpeq] at hInfA
    rcases (XBOOLE_0.def3 _ _ _).mp hInfA with hc0 | hcX
    · exact h0c.2 ((TARSKI.def1 _ _).mp hc0).symm
    · exact ((XXREAL_1.th2 hcE).mp hcX).1.2 rfl

/-- `MSUALG_7:22` — There exist a complete lattice `L` and a join-inheriting sublattice `L9` of `L`
    which is not meet-inheriting. -/
theorem th22 :
    ∃ L L9 : LATTICES.LattStr.{u},
      LATTICES.isLattice L ∧
      LATTICE3.isCompleteLattice L ∧
      NAT_LAT.isSubLattice L L9 ∧
      isJoinInheriting L L9 ∧
      ¬ isMeetInheriting L L9 := by
  obtain ⟨L9, hSub, hJ, hNM⟩ := th21.{u}
  exact ⟨RealSubLatt zero_mem_REAL one_mem_REAL, L9,
    RealSubLatt_isLattice zero_mem_REAL one_mem_REAL zero_lt_one.1,
    th20 zero_mem_REAL one_mem_REAL zero_lt_one.1, hSub, hJ, hNM⟩

/-- `MSUALG_7:23` — There exists a meet-inheriting sublattice of `RealSubLatt(0, 1)`
    that is not join-inheriting. -/
theorem th23 :
    ∃ L9 : LATTICES.LattStr.{u},
      NAT_LAT.isSubLattice (RealSubLatt zero_mem_REAL one_mem_REAL) L9 ∧
      isMeetInheriting (RealSubLatt zero_mem_REAL one_mem_REAL) L9 ∧
      ¬ isJoinInheriting (RealSubLatt zero_mem_REAL one_mem_REAL) L9 := by
  have h0R := zero_mem_REAL.{u}
  have h1R := one_mem_REAL.{u}
  have h01 := zero_lt_one.{u}
  have h0E := XXREAL_0.real_isExtReal h0R
  have h1E := XXREAL_0.real_isExtReal h1R
  have hL := RealSubLatt_isLattice h0R h1R h01.1
  have hC := th20 h0R h1R h01.1
  obtain ⟨c, hcR', h0c, hc1⟩ := XREAL_1.th5 ((XREAL_0.def1 _).mpr h0R) ((XREAL_0.def1 _).mpr h1R) h01
  have hcR : c ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp hcR'
  have hcE : XXREAL_0.isExtReal c := XXREAL_0.real_isExtReal hcR
  let A := XXREAL_1.halfOpenR (∅ : TarskiSet.{u}) c ∪ TARSKI.singleton FUNCT_3.one
  have h1A : (FUNCT_3.one : TarskiSet.{u}) ∈ A :=
    (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl))
  have hAne : A ≠ ∅ := fun h => by rw [h] at h1A; exact (XBOOLE_0.empty_iff _).mp h1A
  have hAsub : A ⊆ XXREAL_1.closedInt ∅ FUNCT_3.one := by
    intro x hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hxI | hx1
    · have hxE := XXREAL_1.closedInt_isExtRealMembered ∅ c x (XXREAL_1.th24 ∅ c x hxI)
      have ⟨h0x, hxc⟩ := (XXREAL_1.th3 hxE).mp hxI
      exact (XXREAL_1.th1 hxE).mpr ⟨h0x, XXREAL_0.th2 hxE hcE h1E hxc.1 hc1.1⟩
    · rw [(TARSKI.def1 _ _).mp hx1]
      exact (XXREAL_1.th1 h1E).mpr ⟨h01.1, XXREAL_0.le_refl h1E⟩
  let L9 : LATTICES.LattStr.{u} :=
    mkRealSubLatt (fun x hx => closedInt_subset_REAL h0R h1R x (hAsub x hx))
  have hSub := RealSubLatt_sublattice_of_subset h0R h1R hAne hAsub
  refine ⟨L9, hSub, ?_, ?_⟩
  · -- isMeetInheriting
    intro X hXA
    have hSpec := LATTICE3.Inf_spec hL hC X
    let p := LATTICE3.Inf X (RealSubLatt zero_mem_REAL one_mem_REAL)
    have hpC : p ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hSpec.1
    have hpE : XXREAL_0.isExtReal p := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one p hpC
    by_cases hex : ∃ x, x ∈ X ∧ XXREAL_0.lt x c
    · obtain ⟨x, hxX, hxc⟩ := hex
      have hxC : x ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hAsub x (hXA x hxX)
      have hxE : XXREAL_0.isExtReal x := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one x hxC
      have hpx : XXREAL_0.le p x :=
        (RealSubLatt_le_iff h0R h1R hpC hxC).mp (hSpec.2.1 x hxC hxX)
      have hpc : XXREAL_0.lt p c :=
        ⟨XXREAL_0.th2 hpE hxE hcE hpx hxc.1, fun heq =>
          hxc.2 (XXREAL_0.th1 hxE hcE hxc.1 (heq ▸ hpx))⟩
      have h0p : XXREAL_0.le ∅ p := ((XXREAL_1.th1 hpE).mp hpC).1
      exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl ((XXREAL_1.th3 hpE).mpr ⟨h0p, hpc⟩))
    · have h1C : (FUNCT_3.one : TarskiSet.{u}) ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hAsub FUNCT_3.one h1A
      have h1p : XXREAL_0.le FUNCT_3.one p := by
        refine (RealSubLatt_le_iff h0R h1R h1C hpC).mp (hSpec.2.2 FUNCT_3.one h1C (fun q hqC hqX => ?_))
        rcases (XBOOLE_0.def3 _ _ _).mp (hXA q hqX) with hqI | hq1
        · have hqE := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one q hqC
          exact absurd ⟨q, hqX, ((XXREAL_1.th3 hqE).mp hqI).2⟩ hex
        · rw [(TARSKI.def1 _ _).mp hq1]
          exact (RealSubLatt_le_iff h0R h1R h1C h1C).mpr (XXREAL_0.le_refl h1E)
      have hp1 : XXREAL_0.le p FUNCT_3.one := ((XXREAL_1.th1 hpE).mp hpC).2
      have hpeq : p = FUNCT_3.one := XXREAL_0.th1 hpE h1E hp1 h1p
      change p ∈ A; rw [hpeq]; exact h1A
  · -- ¬ isJoinInheriting
    intro hJoin
    let X := XXREAL_1.halfOpenR (∅ : TarskiSet.{u}) c
    have hXA : X ⊆ A := fun x hx => (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)
    have hSupA : LATTICE3.Sup X (RealSubLatt zero_mem_REAL one_mem_REAL) ∈ A := hJoin X hXA
    have hSpec := LATTICE3.Sup_spec hC X
    let s := LATTICE3.Sup X (RealSubLatt zero_mem_REAL one_mem_REAL)
    have hsC : s ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hSpec.1
    have hsE : XXREAL_0.isExtReal s := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one s hsC
    have hcC : c ∈ XXREAL_1.closedInt ∅ FUNCT_3.one :=
      (XXREAL_1.th1 hcE).mpr ⟨h0c.1, hc1.1⟩
    have hsc : XXREAL_0.le s c := by
      refine (RealSubLatt_le_iff h0R h1R hsC hcC).mp (hSpec.2.2 c hcC (fun q hqC hqX => ?_))
      have hqE := XXREAL_1.closedInt_isExtRealMembered ∅ FUNCT_3.one q hqC
      exact (RealSubLatt_le_iff h0R h1R hqC hcC).mpr ((XXREAL_1.th3 hqE).mp hqX).2.1
    have hcs : XXREAL_0.le c s := by
      rcases XXREAL_0.le_connected hcE hsE with h | h
      · exact h
      · by_cases heq : s = c
        · rw [heq]; exact XXREAL_0.le_refl hcE
        · have hsc_lt : XXREAL_0.lt s c := ⟨h, heq⟩
          have hsR : XREAL_0.isReal s := (XREAL_0.def1 _).mpr (closedInt_subset_REAL h0R h1R s hsC)
          obtain ⟨d, hdR', hsd, hdc⟩ := XREAL_1.th5 hsR hcR' hsc_lt
          have hdR : d ∈ NUMBERS.REAL := (XREAL_0.def1 _).mp hdR'
          have hdE : XXREAL_0.isExtReal d := XXREAL_0.real_isExtReal hdR
          have h0s : XXREAL_0.le ∅ s := ((XXREAL_1.th1 hsE).mp hsC).1
          have h0d : XXREAL_0.le ∅ d := XXREAL_0.th2 h0E hsE hdE h0s hsd.1
          have hdX : d ∈ X := (XXREAL_1.th3 hdE).mpr ⟨h0d, hdc⟩
          have hdC : d ∈ XXREAL_1.closedInt ∅ FUNCT_3.one := hAsub d (hXA d hdX)
          have hds : XXREAL_0.le d s := (RealSubLatt_le_iff h0R h1R hdC hsC).mp (hSpec.2.1 d hdC hdX)
          exact absurd (XXREAL_0.th1 hsE hdE hsd.1 hds) hsd.2
    have hseq : s = c := XXREAL_0.th1 hsE hcE hsc hcs
    change s ∈ A at hSupA; rw [hseq] at hSupA
    rcases (XBOOLE_0.def3 _ _ _).mp hSupA with hcX | hc1eq
    · exact ((XXREAL_1.th3 hcE).mp hcX).2.2 rfl
    · exact hc1.2 ((TARSKI.def1 _ _).mp hc1eq)

/-- `MSUALG_7:24` — There exist a complete lattice `L` and a meet-inheriting sublattice `L9` of `L`
    which is not join-inheriting. -/
theorem th24 :
    ∃ L L9 : LATTICES.LattStr.{u},
      LATTICES.isLattice L ∧
      LATTICE3.isCompleteLattice L ∧
      NAT_LAT.isSubLattice L L9 ∧
      isMeetInheriting L L9 ∧
      ¬ isJoinInheriting L L9 := by
  obtain ⟨L9, hSub, hM, hNJ⟩ := th23.{u}
  exact ⟨RealSubLatt zero_mem_REAL one_mem_REAL, L9,
    RealSubLatt_isLattice zero_mem_REAL one_mem_REAL zero_lt_one.1,
    th20 zero_mem_REAL one_mem_REAL zero_lt_one.1, hSub, hM, hNJ⟩

end MSUALG_7


end
