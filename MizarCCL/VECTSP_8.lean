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
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.RLVECT_1
public import MizarCCL.LATTICES
public import MizarCCL.LATTICE3
public import MizarCCL.LATTICE4
public import MizarCCL.VECTSP_1
public import MizarCCL.VECTSP_4
public import MizarCCL.VECTSP_5
public import MizarCCL.VECTSP_7
public import MizarCCL.MOD_2

/-!
# VECTSP_8 — On the Lattice of Subspaces of a Vector Space

1–1 translation of Mizar `VECTSP_8` (`vendor/mml/vectsp_8.miz`).
Covers `lattice VS`, `SubVS-Family`, `carr(x)`, `carr VS`, `meet G`, completeness of
`lattice VS` (`Th1`–`Th9`), `Lin S ⊆ S` for nonempty linearly closed `S` (`Th10`),
`FuncLatt f`, `Semilattice-Homomorphism`, `sup-Semilattice-Homomorphism`, and lattice
homomorphism/injectivity/identity properties of `FuncLatt` (`Th11`–`Th15`).
-/

@[expose] public section

namespace VECTSP_8

open AXIOMS TARSKI XBOOLE_0

universe u

/-! ## Private helpers -/

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem ne_empty_of_mem {x X : TarskiSet.{u}} (hx : x ∈ X) : X ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty x (h ▸ hx)

private theorem elem_mem {S : STRUCT_0.OneSorted.{u}} (hne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {x : TarskiSet.{u}} (hx : STRUCT_0.isElement x S) : x ∈ S.carrier :=
  SUBSET_1.isElement_mem (fun he => hne (XBOOLE_0.empty_eq he)) hx

private theorem mem_elem {S : STRUCT_0.OneSorted.{u}} {x : TarskiSet.{u}} (hx : x ∈ S.carrier) :
    STRUCT_0.isElement x S :=
  SUBSET_1.isElement_of hx

theorem field_isRing {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F) :
    VECTSP_4.isRing F :=
  VECTSP_4.isField_isRing hF

/-! ## Section 1: `lattice VS`, `SubVS-Family`, `carr`, and `meet G` (`Def1`–`Def5`, `Th1`–`Th8`) -/

/-- `VECTSP_8:def 1`: `lattice VS = LattStr (# Subspaces(VS), SubJoin(VS), SubMeet(VS) #)`. -/
noncomputable def lattice {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    LATTICES.LattStr.{u} :=
  VECTSP_5.SubspaceLattice (field_isRing hF) hVS

theorem lattice_isBoundedLattice {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    LATTICES.isLattice (lattice hF hVS) ∧ LATTICES.isBounded (lattice hF hVS) :=
  ⟨VECTSP_5.th57 (field_isRing hF) hVS, VECTSP_5.th60 (field_isRing hF) hVS⟩

/-- `VECTSP_8:def 2` (mode `SubVS-Family of VS`): a set whose elements are subspaces of `VS`
    (encoded by their carriers in `Subspaces(VS)`). -/
def isSubVSFamily {F : ALGSTR_0.DoubleLoopStr.{u}}
    (VS : VECTSP_1.VectSpStr.{u} F.toOneSorted) (X : TarskiSet.{u}) : Prop :=
  ∀ x, x ∈ X → ∃ W, VECTSP_4.isSubspace W VS ∧ W.carrier = x

/-- Cluster registration: `Subspaces(VS)` is a non-empty `SubVS-Family of VS`. -/
theorem Subspaces_isSubVSFamily {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    VECTSP_5.Subspaces VS ≠ (∅ : TarskiSet.{u}) ∧ isSubVSFamily VS (VECTSP_5.Subspaces VS) :=
  ⟨VECTSP_5.Subspaces_nonempty hVS, fun _ hx => VECTSP_5.Subspaces_mem.mp hx⟩

/-- Cluster registration: existence of a non-empty `SubVS-Family of VS`. -/
theorem exists_nonempty_SubVSFamily {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    ∃ X : TarskiSet.{u}, X ≠ (∅ : TarskiSet.{u}) ∧ isSubVSFamily VS X :=
  ⟨VECTSP_5.Subspaces VS, Subspaces_isSubVSFamily hVS⟩

/-- `VECTSP_8:def 3`: `carr(x)` — the carrier of the subspace `x ∈ Subspaces(VS)`. -/
def carrElem (x : TarskiSet.{u}) : TarskiSet.{u} := x

theorem carrElem_spec {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} {x : TarskiSet.{u}}
    (hx : x ∈ VECTSP_5.Subspaces VS) :
    ∃ W, VECTSP_4.isSubspace W VS ∧ W.carrier = x ∧ carrElem x = W.carrier := by
  rcases VECTSP_5.Subspaces_mem.mp hx with ⟨W, hW, hWc⟩
  exact ⟨W, hW, hWc, hWc.symm⟩

/-- `VECTSP_8:def 4`: `carr VS : Function of Subspaces(VS), bool the carrier of VS`. -/
noncomputable def carr {F : ALGSTR_0.DoubleLoopStr.{u}}
    (VS : VECTSP_1.VectSpStr.{u} F.toOneSorted) : TarskiSet.{u} :=
  RELAT_1.id (VECTSP_5.Subspaces VS)

theorem carr_isFunctionOf {F : ALGSTR_0.DoubleLoopStr.{u}}
    (VS : VECTSP_1.VectSpStr.{u} F.toOneSorted) :
    FUNCT_2.isFunctionOf (carr VS) (VECTSP_5.Subspaces VS) (ZFMISC_1.bool VS.carrier) := by
  refine FUNCT_2.functionOf_of (FUNCT_1.id_isFunction _) (RELAT_1.th45 (X := VECTSP_5.Subspaces VS)).1 ?_
  unfold carr
  rw [(RELAT_1.th45 (X := VECTSP_5.Subspaces VS)).2]
  intro A hA
  rcases VECTSP_5.Subspaces_mem.mp hA with ⟨W, hW, rfl⟩
  exact (ZFMISC_1.def1 _ _).mpr hW.2.1

theorem carr_apply {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS H : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hH : VECTSP_4.isSubspace H VS) :
    FUNCT_1.apply (carr VS) H.carrier = H.carrier :=
  FUNCT_1.th18 (VECTSP_5.Subspaces_mem.mpr ⟨H, hH, rfl⟩)

private theorem carr_image_eq {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} {H : TarskiSet.{u}}
    (hHsub : H ⊆ VECTSP_5.Subspaces VS) :
    RELAT_1.image (carr VS) H = H := by
  apply TARSKI.extensionality; intro y
  constructor
  · intro hy
    rcases (RELAT_1.def13 _ _ _).mp hy with ⟨x, hxy, hxH⟩
    have hEq := ((RELAT_1.def10 (VECTSP_5.Subspaces VS) x y).mp hxy).2
    rwa [← hEq]
  · intro hy
    exact (RELAT_1.def13 _ _ _).mpr ⟨y, (RELAT_1.def10 _ y y).mpr ⟨hHsub y hy, rfl⟩, hy⟩

/-- `VECTSP_8:1` (`Th1`): for non-empty `H ⊆ Subspaces VS`, `(carr VS).:H` is non-empty. -/
theorem th1 {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} {H : TarskiSet.{u}}
    (hHne : H ≠ (∅ : TarskiSet.{u})) (hHsub : H ⊆ VECTSP_5.Subspaces VS) :
    RELAT_1.image (carr VS) H ≠ (∅ : TarskiSet.{u}) := by
  rw [carr_image_eq hHsub]; exact hHne

/-- `VECTSP_8:2` (`Th2`): for any subspace `H` of `VS`, `0.VS ∈ (carr VS).H`. -/
theorem th2 {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS H : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hH : VECTSP_4.isSubspace H VS) :
    STRUCT_0.zero VS.toZeroStr ∈ FUNCT_1.apply (carr VS) H.carrier := by
  rw [carr_apply hH]; exact VECTSP_4.th17 hH

theorem meet_carr_sub {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} {G : TarskiSet.{u}}
    (hGne : G ≠ (∅ : TarskiSet.{u})) (hGsub : G ⊆ VECTSP_5.Subspaces VS) :
    SETFAM_1.meet (RELAT_1.image (carr VS) G) ⊆ VS.carrier := by
  rw [carr_image_eq hGsub]
  have hex : ∃ A, A ∈ G := Classical.byContradiction (fun h => hGne (XBOOLE_0.empty_eq h))
  rcases hex with ⟨A, hAG⟩
  rcases VECTSP_5.Subspaces_mem.mp (hGsub A hAG) with ⟨W, hW, rfl⟩
  intro x hx
  exact hW.2.1 x ((SETFAM_1.def1 hGne).mp hx W.carrier hAG)

theorem meet_carr_ne {F : ALGSTR_0.DoubleLoopStr.{u}}
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} {G : TarskiSet.{u}}
    (hGne : G ≠ (∅ : TarskiSet.{u})) (hGsub : G ⊆ VECTSP_5.Subspaces VS) :
    SETFAM_1.meet (RELAT_1.image (carr VS) G) ≠ (∅ : TarskiSet.{u}) := by
  rw [carr_image_eq hGsub]
  refine ne_empty_of_mem ((SETFAM_1.def1 (x := STRUCT_0.zero VS.toZeroStr) hGne).mpr (fun A hAG => ?_))
  rcases VECTSP_5.Subspaces_mem.mp (hGsub A hAG) with ⟨W, hW, rfl⟩
  exact VECTSP_4.th17 hW

theorem meet_carr_lc {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) {G : TarskiSet.{u}}
    (hGne : G ≠ (∅ : TarskiSet.{u})) (hGsub : G ⊆ VECTSP_5.Subspaces VS) :
    VECTSP_4.isLinearlyClosed VS (SETFAM_1.meet (RELAT_1.image (carr VS) G)) := by
  rw [carr_image_eq hGsub]
  constructor
  · intro v u _ _ hv hu
    refine (SETFAM_1.def1 hGne).mpr (fun A hAG => ?_)
    rcases VECTSP_5.Subspaces_mem.mp (hGsub A hAG) with ⟨W, hW, rfl⟩
    have hvW := (SETFAM_1.def1 hGne).mp hv W.carrier hAG
    have huW := (SETFAM_1.def1 hGne).mp hu W.carrier hAG
    have haddW : ALGSTR_0.add W.toAddMagma v u ∈ W.carrier :=
      elem_mem hW.1.1 (ALGSTR_0.add_isElement W.toAddMagma (mem_elem hvW) (mem_elem huW))
    have heq := VECTSP_4.th13 hVS.1 hW hvW huW
    rwa [← heq]
  · intro a v ha _ hv
    refine (SETFAM_1.def1 hGne).mpr (fun A hAG => ?_)
    rcases VECTSP_5.Subspaces_mem.mp (hGsub A hAG) with ⟨W, hW, rfl⟩
    have hvW := (SETFAM_1.def1 hGne).mp hv W.carrier hAG
    have hsmulW : VECTSP_1.smul W a v ∈ W.carrier :=
      elem_mem hW.1.1 (VECTSP_1.smul_isElement W hF.1 hW.1.1 (mem_elem ha) (mem_elem hvW))
    have heq := VECTSP_4.th14 hVS.1 hW ha hvW
    rwa [← heq]

/-- `VECTSP_8:def 5`: `meet G` — the intersection subspace of a non-empty family `G ⊆ Subspaces VS`. -/
noncomputable def meetSub {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS)
    {G : TarskiSet.{u}} (hGne : G ≠ (∅ : TarskiSet.{u})) (hGsub : G ⊆ VECTSP_5.Subspaces VS) :
    VECTSP_1.VectSpStr.{u} F.toOneSorted :=
  VECTSP_4.mkSubspace (field_isRing hF) hVS
    (meet_carr_sub hGne hGsub) (meet_carr_ne hGne hGsub) (meet_carr_lc hF hVS hGne hGsub)

theorem meetSub_isSubspace {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS)
    {G : TarskiSet.{u}} (hGne : G ≠ (∅ : TarskiSet.{u})) (hGsub : G ⊆ VECTSP_5.Subspaces VS) :
    VECTSP_4.isSubspace (meetSub hF hVS hGne hGsub) VS :=
  VECTSP_4.mkSubspace_isSubspace (field_isRing hF) hVS _ _ _

theorem meetSub_carrier {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS)
    {G : TarskiSet.{u}} (hGne : G ≠ (∅ : TarskiSet.{u})) (hGsub : G ⊆ VECTSP_5.Subspaces VS) :
    (meetSub hF hVS hGne hGsub).carrier = SETFAM_1.meet (RELAT_1.image (carr VS) G) := rfl

/-- `VECTSP_8:3` (`Th3`): `Subspaces(VS) = the carrier of lattice VS`. -/
theorem th3 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    VECTSP_5.Subspaces VS = (lattice hF hVS).carrier := rfl

/-- `VECTSP_8:4` (`Th4`): `the L_meet of lattice VS = SubMeet(VS)`. -/
theorem th4 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    (lattice hF hVS).L_meet = VECTSP_5.SubMeet (field_isRing hF) hVS := rfl

/-- `VECTSP_8:5` (`Th5`): `the L_join of lattice VS = SubJoin(VS)`. -/
theorem th5 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    (lattice hF hVS).L_join = VECTSP_5.SubJoin (field_isRing hF) hVS := rfl

/-- `VECTSP_8:7` (`Th7`): in `lattice VS`, `p ⊔ q = H1 + H2`. -/
theorem th7 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS H1 H2 : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS)
    (h1 : VECTSP_4.isSubspace H1 VS) (h2 : VECTSP_4.isSubspace H2 VS)
    {p q : TarskiSet.{u}} (hp : p = H1.carrier) (hq : q = H2.carrier) :
    LATTICES.join (lattice hF hVS).toJoinSemiLattStr p q =
      (VECTSP_5.subAdd (field_isRing hF) hVS h1 h2).carrier := by
  subst hp; subst hq
  exact VECTSP_5.SubJoin_apply (field_isRing hF) hVS h1 h2

/-- `VECTSP_8:8` (`Th8`): in `lattice VS`, `p ⊓ q = H1 ∩ H2`. -/
theorem th8 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS H1 H2 : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS)
    (h1 : VECTSP_4.isSubspace H1 VS) (h2 : VECTSP_4.isSubspace H2 VS)
    {p q : TarskiSet.{u}} (hp : p = H1.carrier) (hq : q = H2.carrier) :
    LATTICES.meet (lattice hF hVS).toMeetSemiLattStr p q =
      (VECTSP_5.subMeet (field_isRing hF) hVS h1 h2).carrier := by
  subst hp; subst hq
  exact VECTSP_5.SubMeet_apply (field_isRing hF) hVS h1 h2

/-- `VECTSP_8:6` (`Th6`): in `lattice VS`, `p ⊑ q ↔ H1.carrier ⊆ H2.carrier`. -/
theorem th6 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS H1 H2 : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS)
    (h1 : VECTSP_4.isSubspace H1 VS) (h2 : VECTSP_4.isSubspace H2 VS)
    {p q : TarskiSet.{u}} (hp : p = H1.carrier) (hq : q = H2.carrier) :
    LATTICES.le (lattice hF hVS).toJoinSemiLattStr p q ↔ H1.carrier ⊆ H2.carrier := by
  subst hp; subst hq
  change LATTICES.join (lattice hF hVS).toJoinSemiLattStr H1.carrier H2.carrier = H2.carrier ↔ H1.carrier ⊆ H2.carrier
  rw [th7 hF hVS h1 h2 rfl rfl]
  constructor
  · intro heq x hx
    rw [← heq]
    refine (VECTSP_5.th1 (field_isRing hF) hVS h1 h2).mpr ⟨x, STRUCT_0.zero VS.toZeroStr, hx, VECTSP_4.th17 h2, ?_⟩
    exact (hVS.2.2.2.1 x (mem_elem (h1.2.1 x hx))).symm
  · intro hsub
    apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      rcases (VECTSP_5.th1 (field_isRing hF) hVS h1 h2).mp hx with ⟨v1, v2, hv1, hv2, rfl⟩
      have hv1_2 : v1 ∈ H2.carrier := hsub v1 hv1
      have hadd := elem_mem h2.1.1 (ALGSTR_0.add_isElement H2.toAddMagma (mem_elem hv1_2) (mem_elem hv2))
      rwa [← VECTSP_4.th13 hVS.1 h2 hv1_2 hv2]
    · intro hx
      refine (VECTSP_5.th1 (field_isRing hF) hVS h1 h2).mpr ⟨STRUCT_0.zero VS.toZeroStr, x, VECTSP_4.th17 h1, hx, ?_⟩
      have hcomm : ALGSTR_0.add VS.toAddMagma (STRUCT_0.zero VS.toZeroStr) x = ALGSTR_0.add VS.toAddMagma x (STRUCT_0.zero VS.toZeroStr) :=
        hVS.2.1 _ _ VS.zeroF_elem (mem_elem (h2.2.1 x hx))
      rw [hcomm]
      exact (hVS.2.2.2.1 x (mem_elem (h2.2.1 x hx))).symm

/-! ## Section 2: Completeness of `lattice VS` (`Def6`, `Th9`) -/

/-- `VECTSP_8:def 6` (compatibility of infimum characterization of `isCompleteLattice`):
    a lattice is complete iff every subset `X ⊆ L.carrier` has a greatest lower bound in `L`. -/
theorem isCompleteLattice_iff_inf {L : LATTICES.LattStr.{u}} (hL : LATTICES.isLattice L) :
    LATTICE3.isCompleteLattice L ↔
      ∀ X, X ⊆ L.carrier → ∃ a, a ∈ L.carrier ∧ LATTICE3.isLessThan L a X ∧
        ∀ b, b ∈ L.carrier → LATTICE3.isLessThan L b X → LATTICES.le L.toJoinSemiLattStr b a := by
  constructor
  · intro hC X _
    refine ⟨LATTICE3.Inf X L, (LATTICE3.Inf_spec hL hC X).1, ?_, ?_⟩
    · intro q hq hqX; exact (LATTICE3.th38 hL hC hq hqX).2
    · intro b hb hlb; exact LATTICE3.th39 hL hC hb hlb
  · intro hInf X
    let U := AXIOMS.sep L.carrier (fun u => LATTICE3.isSetLessThan L X u)
    have hUsub : U ⊆ L.carrier := fun u hu => ((AXIOMS.sep_iff _ _ _).mp hu).1
    obtain ⟨p, hp, hpless, hpgreat⟩ := hInf U hUsub
    refine ⟨p, hp, ?_, ?_⟩
    · intro q hq hqX
      exact hpgreat q hq (fun u hu huU => ((AXIOMS.sep_iff _ _ _).mp huU).2 q hq hqX)
    · intro r hr hXr
      exact hpless r hr ((AXIOMS.sep_iff _ _ _).mpr ⟨hr, hXr⟩)

/-- `VECTSP_8:9` (`Th9`): `lattice VS` is a complete lattice. -/
theorem th9 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS) :
    LATTICE3.isCompleteLattice (lattice hF hVS) := by
  rw [isCompleteLattice_iff_inf (lattice_isBoundedLattice hF hVS).1]
  intro Y hYsub
  by_cases hY : Y = (∅ : TarskiSet.{u})
  · refine ⟨VS.carrier, VECTSP_5.th36 hVS, ?_, ?_⟩
    · intro q _ hqY; rw [hY] at hqY; exact (not_mem_empty q hqY).elim
    · intro b hb _
      rcases VECTSP_5.Subspaces_mem.mp hb with ⟨H, hH, rfl⟩
      exact (th6 hF hVS hH (VECTSP_4.th24 hVS) rfl rfl).mpr hH.2.1
  · have hYsub' : Y ⊆ VECTSP_5.Subspaces VS := hYsub
    let M := meetSub hF hVS hY hYsub'
    have hM : VECTSP_4.isSubspace M VS := meetSub_isSubspace hF hVS hY hYsub'
    have hMmem : M.carrier ∈ (lattice hF hVS).carrier := VECTSP_5.Subspaces_mem.mpr ⟨M, hM, rfl⟩
    refine ⟨M.carrier, hMmem, ?_, ?_⟩
    · intro q hq hqY
      rcases VECTSP_5.Subspaces_mem.mp hq with ⟨H, hH, rfl⟩
      refine (th6 hF hVS hM hH rfl rfl).mpr (fun x hx => ?_)
      dsimp only [M] at hx; rw [meetSub_carrier, carr_image_eq hYsub] at hx
      exact (SETFAM_1.def1 hY).mp hx H.carrier hqY
    · intro b hb hbless
      rcases VECTSP_5.Subspaces_mem.mp hb with ⟨H, hH, rfl⟩
      refine (th6 hF hVS hH hM rfl rfl).mpr (fun x hx => ?_)
      dsimp only [M]; rw [meetSub_carrier, carr_image_eq hYsub]
      refine (SETFAM_1.def1 hY).mpr (fun A hAY => ?_)
      rcases VECTSP_5.Subspaces_mem.mp (hYsub A hAY) with ⟨W, hW, rfl⟩
      have hle := hbless W.carrier (hYsub W.carrier hAY) hAY
      exact ((th6 hF hVS hH hW rfl rfl).mp hle) x hx

/-! ## Section 3: `Lin S ⊆ S` and `FuncLatt f` (`Th10`, `Def7`–`Def9`, `Th11`–`Th15`) -/

/-- `VECTSP_8:10` (`Th10`): if `S ⊆ VS.carrier` is non-empty and linearly closed,
    then `x ∈ Lin S → x ∈ S`. -/
theorem th10 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {VS : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hVS : VECTSP_1.isVectSp VS)
    {S x : TarskiSet.{u}} (hSsub : S ⊆ VS.carrier) (hSne : S ≠ (∅ : TarskiSet.{u}))
    (hSlc : VECTSP_4.isLinearlyClosed VS S) (hx : x ∈ (VECTSP_7.Lin hF hVS S).carrier) :
    x ∈ S := by
  let W := VECTSP_4.mkSubspace (field_isRing hF) hVS hSsub hSne hSlc
  have hW : VECTSP_4.isSubspace W VS := VECTSP_4.mkSubspace_isSubspace (field_isRing hF) hVS hSsub hSne hSlc
  have hLinW : VECTSP_7.Lin hF hVS S = W := VECTSP_7.th11 hF hVS hW rfl
  rw [hLinW] at hx
  exact hx

theorem FuncLatt_ex {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    (f : TarskiSet.{u}) :
    ∃ g : TarskiSet.{u},
      FUNCT_2.isFunctionOf g (lattice hF hA).carrier (lattice hF hB).carrier ∧
      ∀ S, VECTSP_4.isSubspace S A →
        FUNCT_1.apply g S.carrier = (VECTSP_7.Lin hF hB (RELAT_1.image f S.carrier)).carrier := by
  rcases FUNCT_2.sch_LambdaD (lattice hF hA).carrier (lattice hF hB).carrier
      (VECTSP_5.Subspaces_nonempty hA) (VECTSP_5.Subspaces_nonempty hB)
      (fun X => (VECTSP_7.Lin hF hB (RELAT_1.image f X)).carrier)
      (fun X _ => VECTSP_5.Subspaces_mem.mpr ⟨_, VECTSP_7.Lin_isSubspace hF hB _, rfl⟩) with
    ⟨g, hg, hgapp⟩
  exact ⟨g, hg, fun S hS => hgapp S.carrier (VECTSP_5.Subspaces_mem.mpr ⟨S, hS, rfl⟩)⟩

/-- `VECTSP_8:def 7`: `FuncLatt f : (lattice A).carrier → (lattice B).carrier`,
    sending a subspace `S` of `A` to `Lin(f.:S)` in `B`. -/
noncomputable def FuncLatt {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    (f : TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (FuncLatt_ex hF hA hB f)

theorem FuncLatt_isFunctionOf {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    (f : TarskiSet.{u}) :
    FUNCT_2.isFunctionOf (FuncLatt hF hA hB f) (lattice hF hA).carrier (lattice hF hB).carrier :=
  (Classical.choose_spec (FuncLatt_ex hF hA hB f)).1

theorem FuncLatt_apply {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B S : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    (f : TarskiSet.{u}) (hS : VECTSP_4.isSubspace S A) :
    FUNCT_1.apply (FuncLatt hF hA hB f) S.carrier =
      (VECTSP_7.Lin hF hB (RELAT_1.image f S.carrier)).carrier :=
  (Classical.choose_spec (FuncLatt_ex hF hA hB f)).2 S hS

/-- `VECTSP_8:def 8` (mode `Semilattice-Homomorphism of L1, L2`): meet-preserving map. -/
def isSemilatticeHomomorphism (L1 L2 : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f L1.carrier L2.carrier ∧
  ∀ a b, a ∈ L1.carrier → b ∈ L1.carrier →
    FUNCT_1.apply f (LATTICES.meet L1.toMeetSemiLattStr a b) =
      LATTICES.meet L2.toMeetSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b)

/-- `VECTSP_8:def 9` (mode `sup-Semilattice-Homomorphism of L1, L2`): join-preserving map. -/
def isSupSemilatticeHomomorphism (L1 L2 : LATTICES.LattStr.{u}) (f : TarskiSet.{u}) : Prop :=
  FUNCT_2.isFunctionOf f L1.carrier L2.carrier ∧
  ∀ a b, a ∈ L1.carrier → b ∈ L1.carrier →
    FUNCT_1.apply f (LATTICES.join L1.toJoinSemiLattStr a b) =
      LATTICES.join L2.toJoinSemiLattStr (FUNCT_1.apply f a) (FUNCT_1.apply f b)

/-- `VECTSP_8:11` (`Th11`): a function `f : L1 → L2` is a lattice `Homomorphism` iff it is
    both a `sup-Semilattice-Homomorphism` and a `Semilattice-Homomorphism`. -/
theorem th11 {L1 L2 : LATTICES.LattStr.{u}} {f : TarskiSet.{u}} :
    LATTICE4.isHomomorphism L1 L2 f ↔
      isSupSemilatticeHomomorphism L1 L2 f ∧ isSemilatticeHomomorphism L1 L2 f := by
  constructor
  · intro ⟨hf, hjm⟩
    exact ⟨⟨hf, fun a b ha hb => (hjm a b ha hb).1⟩, ⟨hf, fun a b ha hb => (hjm a b ha hb).2⟩⟩
  · intro ⟨⟨hf, hj⟩, ⟨_, hm⟩⟩
    exact ⟨hf, fun a b ha hb => ⟨hj a b ha hb, hm a b ha hb⟩⟩

/-! ### Key helper: for additive homogeneous `f : A → B`, `(FuncLatt f).S = f.:S` -/

private theorem image_sub_cod {X Y f S : TarskiSet.{u}} (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hS : S ⊆ X) :
    RELAT_1.image f S ⊆ Y := by
  intro y hy
  rcases (RELAT_1.def13 _ _ _).mp hy with ⟨x, hxy, hxS⟩
  have hfx : y = FUNCT_1.apply f x := ((FUNCT_1.th1 hf.1.1.2).mp hxy).2
  rw [hfx]; exact FUNCT_2.th5 hf hYne (hS x hxS)

private theorem mem_image_iff {X Y f S y : TarskiSet.{u}} (hYne : Y ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X Y) (hS : S ⊆ X) :
    y ∈ RELAT_1.image f S ↔ ∃ x, x ∈ S ∧ y = FUNCT_1.apply f x := by
  have hdom : RELAT_1.dom f = X := ((FUNCT_2.def1 _ _ _).mp hf.2).1 hYne
  constructor
  · intro hy
    rcases (RELAT_1.def13 _ _ _).mp hy with ⟨x, hxy, hxS⟩
    exact ⟨x, hxS, ((FUNCT_1.th1 hf.1.1.2).mp hxy).2⟩
  · rintro ⟨x, hxS, rfl⟩
    have hxy : TARSKI.pair x (FUNCT_1.apply f x) ∈ f :=
      (FUNCT_1.th1 hf.1.1.2).mpr ⟨hdom ▸ hS x hxS, rfl⟩
    exact (RELAT_1.def13 _ _ _).mpr ⟨x, hxy, hxS⟩

private theorem image_subspace_lc {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B S : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    (hS : VECTSP_4.isSubspace S A) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hadd : VECTSP_1.isAdditive A.toAddMagma B.toAddMagma f)
    (hhom : MOD_2.isHomogeneous A B f) :
    RELAT_1.image f S.carrier ⊆ B.carrier ∧
    RELAT_1.image f S.carrier ≠ (∅ : TarskiSet.{u}) ∧
    VECTSP_4.isLinearlyClosed B (RELAT_1.image f S.carrier) := by
  have hsub := image_sub_cod hB.1 hf hS.2.1
  have hne : RELAT_1.image f S.carrier ≠ (∅ : TarskiSet.{u}) :=
    ne_empty_of_mem ((mem_image_iff hB.1 hf hS.2.1).mpr ⟨STRUCT_0.zero A.toZeroStr, VECTSP_4.th17 hS, rfl⟩)
  refine ⟨hsub, hne, ?_, ?_⟩
  · intro v u _ _ hv hu
    rcases (mem_image_iff hB.1 hf hS.2.1).mp hv with ⟨x, hxS, rfl⟩
    rcases (mem_image_iff hB.1 hf hS.2.1).mp hu with ⟨y, hyS, rfl⟩
    refine (mem_image_iff hB.1 hf hS.2.1).mpr ⟨ALGSTR_0.add A.toAddMagma x y, ?_, ?_⟩
    · have haddS : ALGSTR_0.add S.toAddMagma x y ∈ S.carrier :=
        elem_mem hS.1.1 (ALGSTR_0.add_isElement S.toAddMagma (mem_elem hxS) (mem_elem hyS))
      rwa [← VECTSP_4.th13 hA.1 hS hxS hyS]
    · exact (hadd x y (mem_elem (hS.2.1 x hxS)) (mem_elem (hS.2.1 y hyS))).symm
  · intro a v ha _ hv
    rcases (mem_image_iff hB.1 hf hS.2.1).mp hv with ⟨x, hxS, rfl⟩
    refine (mem_image_iff hB.1 hf hS.2.1).mpr ⟨VECTSP_1.smul A a x, ?_, ?_⟩
    · have hsmulS : VECTSP_1.smul S a x ∈ S.carrier :=
        elem_mem hS.1.1 (VECTSP_1.smul_isElement S hF.1 hS.1.1 (mem_elem ha) (mem_elem hxS))
      rwa [← VECTSP_4.th14 hA.1 hS ha hxS]
    · exact (hhom a x (mem_elem ha) (mem_elem (hS.2.1 x hxS))).symm

private theorem FuncLatt_apply_eq_image {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B S : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    (hS : VECTSP_4.isSubspace S A) {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hadd : VECTSP_1.isAdditive A.toAddMagma B.toAddMagma f)
    (hhom : MOD_2.isHomogeneous A B f) :
    FUNCT_1.apply (FuncLatt hF hA hB f) S.carrier = RELAT_1.image f S.carrier := by
  rw [FuncLatt_apply hF hA hB f hS]
  have ⟨hsub, hne, hlc⟩ := image_subspace_lc hF hA hB hS hf hadd hhom
  apply TARSKI.extensionality; intro y
  exact ⟨fun hy => th10 hF hB hsub hne hlc hy, fun hy => VECTSP_7.th8 hF hB hsub hy⟩

/-- `VECTSP_8:12` (`Th12`): if `f : A → B` is additive and homogeneous, then `FuncLatt f` is a
    `sup-Semilattice-Homomorphism of lattice A, lattice B`. -/
theorem th12 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hadd : VECTSP_1.isAdditive A.toAddMagma B.toAddMagma f)
    (hhom : MOD_2.isHomogeneous A B f) :
    isSupSemilatticeHomomorphism (lattice hF hA) (lattice hF hB) (FuncLatt hF hA hB f) := by
  refine ⟨FuncLatt_isFunctionOf hF hA hB f, fun a b ha hb => ?_⟩
  rcases VECTSP_5.Subspaces_mem.mp ha with ⟨S1, h1, rfl⟩
  rcases VECTSP_5.Subspaces_mem.mp hb with ⟨S2, h2, rfl⟩
  have h12 := VECTSP_5.subAdd_isSubspace (field_isRing hF) hA h1 h2
  have hL1 := VECTSP_7.Lin_isSubspace hF hB (RELAT_1.image f S1.carrier)
  have hL2 := VECTSP_7.Lin_isSubspace hF hB (RELAT_1.image f S2.carrier)
  rw [th7 hF hA h1 h2 rfl rfl, FuncLatt_apply_eq_image hF hA hB h12 hf hadd hhom,
      FuncLatt_apply hF hA hB f h1, FuncLatt_apply hF hA hB f h2,
      th7 hF hB hL1 hL2 rfl rfl]
  have hEq1 : (VECTSP_7.Lin hF hB (RELAT_1.image f S1.carrier)).carrier = RELAT_1.image f S1.carrier := by
    rw [← FuncLatt_apply hF hA hB f h1, FuncLatt_apply_eq_image hF hA hB h1 hf hadd hhom]
  have hEq2 : (VECTSP_7.Lin hF hB (RELAT_1.image f S2.carrier)).carrier = RELAT_1.image f S2.carrier := by
    rw [← FuncLatt_apply hF hA hB f h2, FuncLatt_apply_eq_image hF hA hB h2 hf hadd hhom]
  apply TARSKI.extensionality; intro y
  rw [mem_image_iff hB.1 hf h12.2.1, VECTSP_5.th1 (field_isRing hF) hB hL1 hL2, hEq1, hEq2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (VECTSP_5.th1 (field_isRing hF) hA h1 h2).mp hx with ⟨v1, v2, hv1, hv2, rfl⟩
    exact ⟨FUNCT_1.apply f v1, FUNCT_1.apply f v2,
           (mem_image_iff hB.1 hf h1.2.1).mpr ⟨v1, hv1, rfl⟩,
           (mem_image_iff hB.1 hf h2.2.1).mpr ⟨v2, hv2, rfl⟩,
           hadd v1 v2 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2))⟩
  · rintro ⟨w1, w2, hw1, hw2, rfl⟩
    rcases (mem_image_iff hB.1 hf h1.2.1).mp hw1 with ⟨v1, hv1, rfl⟩
    rcases (mem_image_iff hB.1 hf h2.2.1).mp hw2 with ⟨v2, hv2, rfl⟩
    exact ⟨ALGSTR_0.add A.toAddMagma v1 v2,
           (VECTSP_5.th1 (field_isRing hF) hA h1 h2).mpr ⟨v1, v2, hv1, hv2, rfl⟩,
           (hadd v1 v2 (mem_elem (h1.2.1 v1 hv1)) (mem_elem (h2.2.1 v2 hv2))).symm⟩

/-- `VECTSP_8:13` (`Th13`): if `f : A → B` is one-to-one, additive, and homogeneous, then
    `FuncLatt f` is a lattice `Homomorphism of lattice A, lattice B`. -/
theorem th13 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hinj : FUNCT_1.isOneToOne f)
    (hadd : VECTSP_1.isAdditive A.toAddMagma B.toAddMagma f)
    (hhom : MOD_2.isHomogeneous A B f) :
    LATTICE4.isHomomorphism (lattice hF hA) (lattice hF hB) (FuncLatt hF hA hB f) := by
  rw [th11]
  refine ⟨th12 hF hA hB hf hadd hhom, FuncLatt_isFunctionOf hF hA hB f, fun a b ha hb => ?_⟩
  rcases VECTSP_5.Subspaces_mem.mp ha with ⟨S1, h1, rfl⟩
  rcases VECTSP_5.Subspaces_mem.mp hb with ⟨S2, h2, rfl⟩
  have h12 := VECTSP_5.subMeet_isSubspace (field_isRing hF) hA h1 h2
  have hL1 := VECTSP_7.Lin_isSubspace hF hB (RELAT_1.image f S1.carrier)
  have hL2 := VECTSP_7.Lin_isSubspace hF hB (RELAT_1.image f S2.carrier)
  rw [th8 hF hA h1 h2 rfl rfl, FuncLatt_apply_eq_image hF hA hB h12 hf hadd hhom,
      FuncLatt_apply hF hA hB f h1, FuncLatt_apply hF hA hB f h2,
      th8 hF hB hL1 hL2 rfl rfl, VECTSP_5.subMeet_carrier (field_isRing hF) hB hL1 hL2]
  have hEq1 : (VECTSP_7.Lin hF hB (RELAT_1.image f S1.carrier)).carrier = RELAT_1.image f S1.carrier := by
    rw [← FuncLatt_apply hF hA hB f h1, FuncLatt_apply_eq_image hF hA hB h1 hf hadd hhom]
  have hEq2 : (VECTSP_7.Lin hF hB (RELAT_1.image f S2.carrier)).carrier = RELAT_1.image f S2.carrier := by
    rw [← FuncLatt_apply hF hA hB f h2, FuncLatt_apply_eq_image hF hA hB h2 hf hadd hhom]
  rw [hEq1, hEq2]
  have hdom : RELAT_1.dom f = A.carrier := ((FUNCT_2.def1 _ _ _).mp hf.2).1 hB.1
  apply TARSKI.extensionality; intro y
  rw [mem_image_iff hB.1 hf h12.2.1, XBOOLE_0.def4,
      mem_image_iff hB.1 hf h1.2.1, mem_image_iff hB.1 hf h2.2.1]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [VECTSP_5.subMeet_carrier] at hx
    have ⟨hx1, hx2⟩ := (XBOOLE_0.def4 _ _ _).mp hx
    exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
  · rintro ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, heq⟩⟩
    have hx12 : x1 = x2 :=
      (FUNCT_1.def4 _).mp hinj x1 x2 (hdom ▸ h1.2.1 x1 hx1) (hdom ▸ h2.2.1 x2 hx2) heq
    subst hx12
    exact ⟨x1, by rw [VECTSP_5.subMeet_carrier]; exact (XBOOLE_0.def4 _ _ _).mpr ⟨hx1, hx2⟩, rfl⟩

/-- `VECTSP_8:14` (`Th14`): if `f : A → B` is additive, homogeneous, and one-to-one, then
    `FuncLatt f` is one-to-one. -/
theorem th14 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A B : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) (hB : VECTSP_1.isVectSp B)
    {f : TarskiSet.{u}} (hf : FUNCT_2.isFunctionOf f A.carrier B.carrier)
    (hadd : VECTSP_1.isAdditive A.toAddMagma B.toAddMagma f)
    (hhom : MOD_2.isHomogeneous A B f) (hinj : FUNCT_1.isOneToOne f) :
    FUNCT_1.isOneToOne (FuncLatt hF hA hB f) := by
  have hg := FuncLatt_isFunctionOf hF hA hB f
  have hdomg : RELAT_1.dom (FuncLatt hF hA hB f) = (lattice hF hA).carrier :=
    ((FUNCT_2.def1 _ _ _).mp hg.2).1 (VECTSP_5.Subspaces_nonempty hB)
  have hdomf : RELAT_1.dom f = A.carrier := ((FUNCT_2.def1 _ _ _).mp hf.2).1 hB.1
  refine (FUNCT_1.def4 _).mpr (fun a b ha hb hab => ?_)
  rw [hdomg] at ha hb
  rcases VECTSP_5.Subspaces_mem.mp ha with ⟨S1, h1, rfl⟩
  rcases VECTSP_5.Subspaces_mem.mp hb with ⟨S2, h2, rfl⟩
  rw [FuncLatt_apply_eq_image hF hA hB h1 hf hadd hhom,
      FuncLatt_apply_eq_image hF hA hB h2 hf hadd hhom] at hab
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have hfx : FUNCT_1.apply f x ∈ RELAT_1.image f S2.carrier := by
      rw [← hab]; exact (mem_image_iff hB.1 hf h1.2.1).mpr ⟨x, hx, rfl⟩
    rcases (mem_image_iff hB.1 hf h2.2.1).mp hfx with ⟨y, hy, heq⟩
    have hxy : x = y :=
      (FUNCT_1.def4 _).mp hinj x y (hdomf ▸ h1.2.1 x hx) (hdomf ▸ h2.2.1 y hy) heq
    rwa [hxy]
  · intro hx
    have hfx : FUNCT_1.apply f x ∈ RELAT_1.image f S1.carrier := by
      rw [hab]; exact (mem_image_iff hB.1 hf h2.2.1).mpr ⟨x, hx, rfl⟩
    rcases (mem_image_iff hB.1 hf h1.2.1).mp hfx with ⟨y, hy, heq⟩
    have hxy : x = y :=
      (FUNCT_1.def4 _).mp hinj x y (hdomf ▸ h2.2.1 x hx) (hdomf ▸ h1.2.1 y hy) heq
    rwa [hxy]

/-- `VECTSP_8:15` (`Th15`): `FuncLatt (id A) = id (lattice A)`. -/
theorem th15 {F : ALGSTR_0.DoubleLoopStr.{u}} (hF : VECTSP_1.isField F)
    {A : VECTSP_1.VectSpStr.{u} F.toOneSorted} (hA : VECTSP_1.isVectSp A) :
    FuncLatt hF hA hA (RELAT_1.id A.carrier) = RELAT_1.id (lattice hF hA).carrier := by
  have hg := FuncLatt_isFunctionOf hF hA hA (RELAT_1.id A.carrier)
  have hdomg : RELAT_1.dom (FuncLatt hF hA hA (RELAT_1.id A.carrier)) = (lattice hF hA).carrier :=
    ((FUNCT_2.def1 _ _ _).mp hg.2).1 (VECTSP_5.Subspaces_nonempty hA)
  have hdomi : RELAT_1.dom (RELAT_1.id (lattice hF hA).carrier) = (lattice hF hA).carrier :=
    (RELAT_1.th45 (X := (lattice hF hA).carrier)).1
  have hidf : FUNCT_2.isFunctionOf (RELAT_1.id A.carrier) A.carrier A.carrier :=
    MOD_2.id_isFunctionOf A.carrier
  have hida : VECTSP_1.isAdditive A.toAddMagma A.toAddMagma (RELAT_1.id A.carrier) := by
    intro x y hx hy
    have hxm := elem_mem hA.1 hx; have hym := elem_mem hA.1 hy
    have hxym := elem_mem hA.1 (ALGSTR_0.add_isElement A.toAddMagma hx hy)
    rw [FUNCT_1.th18 hxym, FUNCT_1.th18 hxm, FUNCT_1.th18 hym]
  have hidh : MOD_2.isHomogeneous A A (RELAT_1.id A.carrier) := by
    intro a x ha hx
    have hxm := elem_mem hA.1 hx
    have haxm := elem_mem hA.1 (VECTSP_1.smul_isElement A hF.1 hA.1 ha hx)
    rw [FUNCT_1.th18 haxm, FUNCT_1.th18 hxm]
  refine FUNCT_1.th2 hg.1.1 (FUNCT_1.id_isFunction _) (hdomg.trans hdomi.symm) (fun x hx => ?_)
  rw [hdomg] at hx
  rcases VECTSP_5.Subspaces_mem.mp hx with ⟨S, hS, rfl⟩
  rw [FuncLatt_apply_eq_image hF hA hA hS hidf hida hidh, FUNCT_1.th18 hx]
  apply TARSKI.extensionality; intro y
  rw [mem_image_iff hA.1 hidf hS.2.1]
  constructor
  · rintro ⟨z, hz, rfl⟩; rw [FUNCT_1.th18 (hS.2.1 z hz)]; exact hz
  · intro hy; exact ⟨y, hy, (FUNCT_1.th18 (hS.2.1 y hy)).symm⟩

end VECTSP_8

end
