module

public import MizarCCL.AXIOMS
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.MCART_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCOP_1
public import MizarCCL.ORDINAL1
public import MizarCCL.FINSET_1
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.CARD_3
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.LANG1
public import MizarCCL.DTCONSTR
public import MizarCCL.PBOOLE
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE
public import MizarCCL.MSAFREE1

/-
Copyright (c) 1995-2012 Association of Mizar Users
  (Stowarzyszenie Uzytkownikow Mizara, Bialystok, Poland).
Copyright (c) 2026 Lars Warren Ericson.
Released under Apache-2.0.
See `doc/COPYING.*`.
-/

/-!
# MSAFREE2: Preliminaries to Circuits, I

Lean 4 translation of Mizar article `MSAFREE2` (by Yatsuka Nakamura, Piotr Rudnicki,
Andrzej Trybulec, and Pauline N. Kawamoto, 1995).
Covers:
- `SortsWithConstants` (Def1), `InputVertices` (Def2), `InnerVertices` (Def3),
  `isWithInputV` (Def4), `isInputValues` (Def5), `isCircuitLike` (Def6), `actionAt` (Def7),
  `FreeEnv` (Def8), `Eval` (Def9), `isFinitelyGenerated` (Def10), `isFiniteYieldingAlg` (Def11),
  `TrivialAlgebra` (Def12), `isMonotonic` (Def13), `depth` (Def14)
- All 12 theorems (`th1`–`th12`, including unlabeled theorems `th1`, `th4`, `th5`, `th8`, `th9`, `th12`)
- Key cluster registrations (existence of `non void with_input_V`, `non void Circuit-like`,
  `non void finite monotonic Circuit-like` signatures; `finite-yielding → finitely-generated`;
  `FreeMSA` elements are finite decorated trees)
-/

@[expose] public section

namespace MSAFREE2

universe u

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  (XBOOLE_0.empty_iff x).mp

private theorem mem_bunion_iff {x A B : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

private theorem mem_binter_iff {x A B : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_sdiff_iff {x A B : TarskiSet.{u}} : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B :=
  XBOOLE_0.def5 A B x

private theorem mem_singleton_iff {x a : TarskiSet.{u}} : x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem pair_inj {a b c d : TarskiSet.{u}}
    (h : TARSKI.pair a b = TARSKI.pair c d) : a = c ∧ b = d :=
  ⟨by rw [← (MCART_1.th7 a b).1, h, (MCART_1.th7 c d).1],
   by rw [← (MCART_1.th7 a b).2, h, (MCART_1.th7 c d).2]⟩

private theorem nonempty_exists {A : TarskiSet.{u}} (h : A ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ A :=
  Classical.byContradiction fun hno =>
    h (TARSKI.extensionality fun x =>
      ⟨fun hx => absurd ⟨x, hx⟩ hno, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem mkFunc_spec (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (MSAFREE.mkFunc I F) ∧ RELAT_1.dom (MSAFREE.mkFunc I F) = I ∧
    ∀ i, i ∈ I → FUNCT_1.apply (MSAFREE.mkFunc I F) i = F i :=
  Classical.choose_spec (MSAFREE.mkFunc_exists I F)

private theorem sort_nonEmpty_of_nonEmptyAlg {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  hAne (h0 ▸ (FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨s, A.sorts_ms.2.symm ▸ hs, rfl⟩)

/-! ## Section 1: Vertices, Constants, Input/Inner Vertices, Circuit-like Signs (Def1–Def7, Th1–Th5) -/

/-- MSAFREE2:def 1 (Def1): `SortsWithConstants S`, the subset of sorts with a constant operation
(empty if `S` is void). -/
noncomputable def SortsWithConstants (S : MSUALG_1.ManySortedSign.{u}) : TarskiSet.{u} :=
  open Classical in
  if S.carrier' ≠ (∅ : TarskiSet.{u}) then
    AXIOMS.sep S.carrier (fun v => MSUALG_2.isWithConstOp S v)
  else (∅ : TarskiSet.{u})

theorem SortsWithConstants_subset (S : MSUALG_1.ManySortedSign.{u}) :
    SortsWithConstants S ⊆ S.carrier := by
  unfold SortsWithConstants
  split
  · exact fun _ hv => ((AXIOMS.sep_iff _ _ _).mp hv).1
  · exact fun _ hv => absurd hv (not_mem_empty _)

/-- MSAFREE2:def 2 (Def2): `InputVertices G = G.carrier  rng G.ResultSort`. -/
noncomputable def InputVertices (G : MSUALG_1.ManySortedSign.{u}) : TarskiSet.{u} :=
  G.carrier \ RELAT_1.rng G.ResultSort

/-- MSAFREE2:def 3 (Def3): `InnerVertices G = rng G.ResultSort`. -/
noncomputable def InnerVertices (G : MSUALG_1.ManySortedSign.{u}) : TarskiSet.{u} :=
  RELAT_1.rng G.ResultSort

theorem InputVertices_subset (G : MSUALG_1.ManySortedSign.{u}) :
    InputVertices G ⊆ G.carrier :=
  fun _ hv => (mem_sdiff_iff.mp hv).1

theorem InnerVertices_subset (G : MSUALG_1.ManySortedSign.{u}) :
    InnerVertices G ⊆ G.carrier := by
  intro y hy
  obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction G.resultSort_fn).2).mp hy
  have hmem := G.resultSort_fn.1.2 _ ((FUNCT_1.def2 (x := x)).1 hxd)
  obtain ⟨_, b, _, hb, heq⟩ := (ZFMISC_1.def2 _ _ _).mp hmem
  exact (pair_inj heq).2 ▸ hb

/-- MSAFREE2:1 (unlabeled theorem): For a void ManySortedSign `G`, `InputVertices G = G.carrier`. -/
theorem th1 {G : MSUALG_1.ManySortedSign.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    (hvoid : G.carrier' = (∅ : TarskiSet.{u})) :
    InputVertices G = G.carrier := by
  have hdom : RELAT_1.dom G.ResultSort = (∅ : TarskiSet.{u}) :=
    (FUNCT_2.functionOf_dom_eq G.resultSort_fn hGne).trans hvoid
  have hrng : RELAT_1.rng G.ResultSort = (∅ : TarskiSet.{u}) := by
    apply TARSKI.extensionality; intro y
    constructor
    · intro hy
      obtain ⟨x, hx, _⟩ := (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction G.resultSort_fn).2).mp hy
      rw [hdom] at hx; exact absurd hx (not_mem_empty x)
    · intro hy; exact absurd hy (not_mem_empty y)
  unfold InputVertices; rw [hrng]
  apply TARSKI.extensionality; intro x
  rw [mem_sdiff_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, not_mem_empty x⟩⟩

/-- MSAFREE2:2 (Th2): If `v ∈ InputVertices G`, there is no operation symbol with result sort `v`. -/
theorem th2 {G : MSUALG_1.ManySortedSign.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u}))
    {v : TarskiSet.{u}} (hv : v ∈ InputVertices G) :
    ¬∃ o, o ∈ G.carrier' ∧ MSUALG_1.theResultSortOf G o = v := by
  rintro ⟨o, ho, heq⟩
  have hdom : RELAT_1.dom G.ResultSort = G.carrier' :=
    FUNCT_2.functionOf_dom_eq G.resultSort_fn hGne
  have hvRng : v ∈ RELAT_1.rng G.ResultSort :=
    (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction G.resultSort_fn).2).mpr ⟨o, hdom.symm ▸ ho, heq.symm⟩
  exact (mem_sdiff_iff.mp hv).2 hvRng

/-- MSAFREE2:3 (Th3): `SortsWithConstants G ⊆ InnerVertices G`. -/
theorem th3 {G : MSUALG_1.ManySortedSign.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    SortsWithConstants G ⊆ InnerVertices G := by
  intro v hv
  unfold SortsWithConstants at hv
  split at hv
  · have hwc : MSUALG_2.isWithConstOp G v := ((AXIOMS.sep_iff _ _ _).mp hv).2
    obtain ⟨o, ho, _, hres⟩ := hwc
    have hdom : RELAT_1.dom G.ResultSort = G.carrier' :=
      FUNCT_2.functionOf_dom_eq G.resultSort_fn hGne
    exact (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction G.resultSort_fn).2).mpr ⟨o, hdom.symm ▸ ho, hres.symm⟩
  · exact absurd hv (not_mem_empty v)

/-- MSAFREE2:4 (unlabeled theorem): `InputVertices G misses SortsWithConstants G`. -/
theorem th4 {G : MSUALG_1.ManySortedSign.{u}} (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) :
    XBOOLE_0.misses (InputVertices G) (SortsWithConstants G) := by
  apply TARSKI.extensionality; intro x
  constructor
  · intro hx
    have ⟨hIn, hSC⟩ := mem_binter_iff.mp hx
    exact absurd (th3 hGne x hSC) (mem_sdiff_iff.mp hIn).2
  · intro hx; exact absurd hx (not_mem_empty x)

/-- MSAFREE2:def 4 (Def4): `G is with_input_V` iff `InputVertices G ≠ ∅`. -/
def isWithInputV (G : MSUALG_1.ManySortedSign.{u}) : Prop :=
  InputVertices G ≠ (∅ : TarskiSet.{u})

/-- Registration: existence of a non-void `with_input_V` non-empty ManySortedSign. -/
theorem exists_nonVoid_withInputV_ManySortedSign :
    ∃ G : MSUALG_1.ManySortedSign.{u},
      G.carrier ≠ (∅ : TarskiSet.{u}) ∧ G.carrier' ≠ (∅ : TarskiSet.{u}) ∧ isWithInputV G := by
  let zero : TarskiSet.{u} := ∅
  let one : TarskiSet.{u} := TARSKI.singleton ∅
  let C : TarskiSet.{u} := TARSKI.upair zero one
  let O : TarskiSet.{u} := TARSKI.singleton zero
  let ar : TarskiSet.{u} := FUNCOP_1.mapsTo O zero
  let rs : TarskiSet.{u} := FUNCOP_1.mapsTo O zero
  have hzeroC : zero ∈ C := (TARSKI.def2 zero one zero).mpr (Or.inl rfl)
  have honeC : one ∈ C := (TARSKI.def2 zero one one).mpr (Or.inr rfl)
  have har : FUNCT_2.isFunctionOf ar O (FINSEQ_1.finSeqs C) := by
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction O zero) (FUNCOP_1.th13 O zero).1 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction O zero).2).mp hy
    rw [(FUNCOP_1.th13 O zero).1] at hx
    rw [FUNCOP_1.th7 hx]
    exact (FINSEQ_1.def11 C zero).mpr ⟨FINSEQ_1.empty_isFinSequence, fun z hz =>
      absurd hz (by rw [RELAT_1.th38.2]; exact not_mem_empty z)⟩
  have hrs : FUNCT_2.isFunctionOf rs O C := by
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction O zero) (FUNCOP_1.th13 O zero).1 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction O zero).2).mp hy
    rw [(FUNCOP_1.th13 O zero).1] at hx
    rw [FUNCOP_1.th7 hx]; exact hzeroC
  let G : MSUALG_1.ManySortedSign.{u} := ⟨⟨⟨C⟩, O⟩, ar, rs, har, hrs⟩
  refine ⟨G, fun h => not_mem_empty zero (h ▸ hzeroC),
    fun h => not_mem_empty zero (h ▸ mem_singleton_iff.mpr rfl), ?_⟩
  intro hIn
  have honeIn : one ∈ InputVertices G := by
    refine mem_sdiff_iff.mpr ⟨honeC, fun hmem => ?_⟩
    obtain ⟨x, hx, heq⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction O zero).2).mp hmem
    rw [(FUNCOP_1.th13 O zero).1] at hx
    rw [FUNCOP_1.th7 hx] at heq
    have h0 : zero ∈ one := mem_singleton_iff.mpr rfl
    rw [heq] at h0; exact not_mem_empty zero h0
  exact not_mem_empty one (hIn ▸ honeIn)

/-- Registration: for non-void non-empty `G`, `InnerVertices G` is non-empty. -/
theorem InnerVertices_nonEmpty {G : MSUALG_1.ManySortedSign.{u}}
    (hGne : G.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : G.carrier' ≠ (∅ : TarskiSet.{u})) :
    InnerVertices G ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨o, ho⟩ := nonempty_exists hvoid
  have hdom : RELAT_1.dom G.ResultSort = G.carrier' :=
    FUNCT_2.functionOf_dom_eq G.resultSort_fn hGne
  intro h
  exact not_mem_empty (MSUALG_1.theResultSortOf G o)
    (h ▸ (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction G.resultSort_fn).2).mpr ⟨o, hdom.symm ▸ ho, rfl⟩)

/-- MSAFREE2:def 5 (Def5): `isInputValues MSA f` means `f` is a many-sorted set of
`InputVertices S` with `f.v ∈ MSA.Sorts.v` for every `v ∈ InputVertices S`. -/
def isInputValues {S : MSUALG_1.ManySortedSign.{u}} (MSA : MSUALG_1.MSAlgebra S)
    (f : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet (InputVertices S) f ∧
    ∀ v, v ∈ InputVertices S → FUNCT_1.apply f v ∈ FUNCT_1.apply MSA.Sorts v

/-- Existence of `InputValues` for any non-empty MSAlgebra. -/
theorem exists_InputValues {S : MSUALG_1.ManySortedSign.{u}} (MSA : MSUALG_1.MSAlgebra S)
    (hMSAne : MSUALG_1.isNonEmpty MSA.toManySorted) :
    ∃ f : TarskiSet.{u}, isInputValues MSA f := by
  let f := MSAFREE.mkFunc (InputVertices S) (fun v =>
    open Classical in
    if h : ∃ x, x ∈ FUNCT_1.apply MSA.Sorts v then Classical.choose h else (∅ : TarskiSet.{u}))
  have hspec := mkFunc_spec (InputVertices S) (fun v =>
    open Classical in
    if h : ∃ x, x ∈ FUNCT_1.apply MSA.Sorts v then Classical.choose h else (∅ : TarskiSet.{u}))
  refine ⟨f, ⟨hspec.1, hspec.2.1⟩, fun v hv => ?_⟩
  rw [hspec.2.2 v hv]
  have hne := sort_nonEmpty_of_nonEmptyAlg hMSAne (InputVertices_subset S v hv)
  have hex : ∃ x, x ∈ FUNCT_1.apply MSA.Sorts v := nonempty_exists hne
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- MSAFREE2:def 6 (Def6): `S is Circuit-like` means `ResultSort` is injective on `S.carrier'`. -/
def isCircuitLike (S : MSUALG_1.ManySortedSign.{u}) : Prop :=
  ∀ o1 o2, o1 ∈ S.carrier' → o2 ∈ S.carrier' →
    MSUALG_1.theResultSortOf S o1 = MSUALG_1.theResultSortOf S o2 → o1 = o2

/-- Registration: every void signature is `Circuit-like`. -/
theorem void_isCircuitLike {S : MSUALG_1.ManySortedSign.{u}}
    (hvoid : S.carrier' = (∅ : TarskiSet.{u})) : isCircuitLike S :=
  fun o1 _ ho1 _ _ => absurd (hvoid ▸ ho1) (not_mem_empty o1)

/-- MSAFREE2:def 7 (Def7): `action_at v` for `v ∈ InnerVertices IIG` in a Circuit-like signature. -/
theorem actionAt_exists {IIG : MSUALG_1.ManySortedSign.{u}}
    (hGne : IIG.carrier ≠ (∅ : TarskiSet.{u}))
    {v : TarskiSet.{u}} (hv : v ∈ InnerVertices IIG) :
    ∃ o, o ∈ IIG.carrier' ∧ MSUALG_1.theResultSortOf IIG o = v := by
  obtain ⟨o, hod, heq⟩ := (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction IIG.resultSort_fn).2).mp hv
  have ho : o ∈ IIG.carrier' := FUNCT_2.functionOf_dom_eq IIG.resultSort_fn hGne ▸ hod
  exact ⟨o, ho, heq.symm⟩

noncomputable def actionAt {IIG : MSUALG_1.ManySortedSign.{u}}
    (hGne : IIG.carrier ≠ (∅ : TarskiSet.{u}))
    {v : TarskiSet.{u}} (hv : v ∈ InnerVertices IIG) : TarskiSet.{u} :=
  Classical.choose (actionAt_exists hGne hv)

theorem actionAt_spec {IIG : MSUALG_1.ManySortedSign.{u}}
    (hGne : IIG.carrier ≠ (∅ : TarskiSet.{u}))
    {v : TarskiSet.{u}} (hv : v ∈ InnerVertices IIG) :
    actionAt hGne hv ∈ IIG.carrier' ∧ MSUALG_1.theResultSortOf IIG (actionAt hGne hv) = v :=
  Classical.choose_spec (actionAt_exists hGne hv)

theorem actionAt_uniq {IIG : MSUALG_1.ManySortedSign.{u}}
    (hGne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hCL : isCircuitLike IIG)
    {v o : TarskiSet.{u}} (hv : v ∈ InnerVertices IIG)
    (ho : o ∈ IIG.carrier') (hres : MSUALG_1.theResultSortOf IIG o = v) :
    o = actionAt hGne hv :=
  hCL o _ ho (actionAt_spec hGne hv).1 (hres.trans (actionAt_spec hGne hv).2.symm)

/-- MSAFREE2:5 (unlabeled theorem): Membership criterion for `Args(o, A)`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {o p : TarskiSet.{u}} (ho : o ∈ S.carrier') (hp : FINSEQ_1.isFinSequence p)
    (hlen : FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf S o))
    (hmem : ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom p →
      FUNCT_1.apply p k ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) k)) :
    p ∈ MSUALG_1.Args o A := by
  rw [MSUALG_1.Args_eq ho]
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hcompFun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction hArOf.1.1 A.sorts_ms.1
  have hdomComp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2, A.sorts_ms.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have hdomEq : RELAT_1.dom p = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    rw [(FINSEQ_1.def3 hp).symm, hlen, FINSEQ_1.def3 hArOf.1]
  refine (CARD_3.def5 hcompFun p).mpr ⟨p, hp.1, rfl, hdomEq.trans hdomComp.symm, fun k hk => ?_⟩
  have hkAr : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdomComp ▸ hk
  have hkp : k ∈ RELAT_1.dom p := hdomEq.symm ▸ hkAr
  have hknat : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hp k hkp)
  rw [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hk]
  exact hmem k hknat hkp

/-! ## Section 2: FreeEnv, Eval, Generators, Finitely-Generated, TrivialAlgebra, Monotonic (Def8–Def13, Th6) -/

/-- MSAFREE2:def 8 (Def8): `FreeEnv MSA = FreeMSA (the Sorts of MSA)`. -/
noncomputable def FreeEnv {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (MSA : MSUALG_1.MSAlgebra S) (hMSAne : MSUALG_1.isNonEmpty MSA.toManySorted) :
    MSUALG_1.MSAlgebra S :=
  MSAFREE.FreeMSA hSne hvoid MSA.sorts_ms hMSAne

/-- MSAFREE2:def 9 (Def9): `Eval MSA : FreeEnv MSA → MSA`, the canonical evaluation homomorphism. -/
theorem Eval_exists {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (MSA : MSUALG_1.MSAlgebra S) (hMSAne : MSUALG_1.isNonEmpty MSA.toManySorted) :
    ∃ h : TarskiSet.{u},
      MSUALG_3.isMSFunOf (FreeEnv hSne hvoid MSA hMSAne) MSA h ∧
      MSUALG_3.isHomomorphism (FreeEnv hSne hvoid MSA hMSAne) MSA h ∧
      ∀ s, s ∈ S.carrier → ∀ x y,
        y ∈ MSAFREE.FreeSortAt S MSA.Sorts s →
        y = TREES_4.rootTree (TARSKI.pair x s) →
        x ∈ FUNCT_1.apply MSA.Sorts s →
        FUNCT_1.apply (FUNCT_1.apply h s) y = x := by
  have hRevMSF := MSAFREE.Reverse_isManySortedFunctionOf hvoid MSA.sorts_ms
  obtain ⟨h, hMSF, hHom, hRestr⟩ :=
    MSAFREE.th16 hSne hvoid MSA.sorts_ms hMSAne MSA hMSAne (MSAFREE.Reverse S MSA.Sorts) hRevMSF
  refine ⟨h, hMSF, hHom, fun s hs x y _ hyEq hx => ?_⟩
  subst hyEq
  have hEqs : FUNCT_1.apply (MSAFREE.msRestrict S.carrier h (MSAFREE.FreeGen S MSA.Sorts)) s =
      FUNCT_1.apply (MSAFREE.Reverse S MSA.Sorts) s := congrArg (fun g => FUNCT_1.apply g s) hRestr
  rw [MSAFREE.msRestrict_apply hs, MSAFREE.Reverse_apply hs, MSAFREE.FreeGen_apply hs] at hEqs
  have hFG : TREES_4.rootTree (TARSKI.pair x s) ∈ MSAFREE.FreeGenAt S MSA.Sorts s :=
    (MSAFREE.FreeGenAt_mem hvoid MSA.sorts_ms hs).mpr ⟨x, hx, rfl⟩
  have hFS : TREES_4.rootTree (TARSKI.pair x s) ∈ FUNCT_1.apply (MSAFREE.FreeSort S MSA.Sorts) s := by
    rw [MSAFREE.FreeSort_apply hs]
    exact MSAFREE.FreeGenAt_subset S MSA.Sorts s _ hFG
  have hhs := hMSF.2 s hs
  have hfun := FUNCT_2.functionOf_isFunction hhs
  have hSneS := sort_nonEmpty_of_nonEmptyAlg hMSAne hs
  have hDomRes : TREES_4.rootTree (TARSKI.pair x s) ∈
      RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply h s) (MSAFREE.FreeGenAt S MSA.Sorts s)) := by
    rw [RELAT_1.th61, hhs.2.1 hSneS]; exact mem_binter_iff.mpr ⟨hFS, hFG⟩
  rw [← FUNCT_1.th47 hfun.2 hDomRes, hEqs]
  exact MSAFREE.ReverseAt_apply hvoid MSA.sorts_ms hs hx

noncomputable def Eval {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (MSA : MSUALG_1.MSAlgebra S) (hMSAne : MSUALG_1.isNonEmpty MSA.toManySorted) : TarskiSet.{u} :=
  Classical.choose (Eval_exists hSne hvoid MSA hMSAne)

theorem Eval_spec {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (MSA : MSUALG_1.MSAlgebra S) (hMSAne : MSUALG_1.isNonEmpty MSA.toManySorted) :
    MSUALG_3.isMSFunOf (FreeEnv hSne hvoid MSA hMSAne) MSA (Eval hSne hvoid MSA hMSAne) ∧
    MSUALG_3.isHomomorphism (FreeEnv hSne hvoid MSA hMSAne) MSA (Eval hSne hvoid MSA hMSAne) ∧
    ∀ s, s ∈ S.carrier → ∀ x y,
      y ∈ MSAFREE.FreeSortAt S MSA.Sorts s →
      y = TREES_4.rootTree (TARSKI.pair x s) →
      x ∈ FUNCT_1.apply MSA.Sorts s →
      FUNCT_1.apply (FUNCT_1.apply (Eval hSne hvoid MSA hMSAne) s) y = x :=
  Classical.choose_spec (Eval_exists hSne hvoid MSA hMSAne)

theorem Eval_uniq {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (MSA : MSUALG_1.MSAlgebra S) (hMSAne : MSUALG_1.isNonEmpty MSA.toManySorted)
    {h : TarskiSet.{u}}
    (hMSF : MSUALG_3.isMSFunOf (FreeEnv hSne hvoid MSA hMSAne) MSA h)
    (hHom : MSUALG_3.isHomomorphism (FreeEnv hSne hvoid MSA hMSAne) MSA h)
    (hGen : ∀ s, s ∈ S.carrier → ∀ x y,
      y ∈ MSAFREE.FreeSortAt S MSA.Sorts s →
      y = TREES_4.rootTree (TARSKI.pair x s) →
      x ∈ FUNCT_1.apply MSA.Sorts s →
      FUNCT_1.apply (FUNCT_1.apply h s) y = x) :
    h = Eval hSne hvoid MSA hMSAne := by
  have hE := Eval_spec hSne hvoid MSA hMSAne
  let P : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → Prop :=
    fun s x y => y = TREES_4.rootTree (TARSKI.pair x s)
  have hProp : ∀ f,
      (∀ s, s ∈ S.carrier → ∀ x y,
        y ∈ MSAFREE.FreeSortAt S MSA.Sorts s →
        y = TREES_4.rootTree (TARSKI.pair x s) →
        x ∈ FUNCT_1.apply MSA.Sorts s →
        FUNCT_1.apply (FUNCT_1.apply f s) y = x) →
      ∀ s, s ∈ S.carrier → ∀ x y, y ∈ MSAFREE.FreeGenAt S MSA.Sorts s →
        (FUNCT_1.apply (FUNCT_1.apply f s) y = x ↔ P s x y) := by
    intro f hf s hs x y hy
    obtain ⟨x0, hx0, rfl⟩ := (MSAFREE.FreeGenAt_mem hvoid MSA.sorts_ms hs).mp hy
    have hval : FUNCT_1.apply (FUNCT_1.apply f s) (TREES_4.rootTree (TARSKI.pair x0 s)) = x0 :=
      hf s hs x0 _ (MSAFREE.FreeGenAt_subset S MSA.Sorts s _ hy) rfl hx0
    rw [hval]
    constructor
    · intro hEq; subst hEq; rfl
    · intro hEq
      have hrt : FUNCT_1.apply (TREES_4.rootTree (TARSKI.pair x0 s)) (∅ : TarskiSet.{u}) =
          FUNCT_1.apply (TREES_4.rootTree (TARSKI.pair x s)) (∅ : TarskiSet.{u}) :=
        congrArg (fun t => FUNCT_1.apply t (∅ : TarskiSet.{u})) hEq
      rw [(TREES_4.th3 _).2, (TREES_4.th3 _).2] at hrt
      exact (pair_inj hrt).1
  exact MSAFREE1.sch_ExtFreeGen hSne hvoid MSA.sorts_ms hMSAne hMSAne P
    hMSF hE.1 hHom (hProp h hGen) hE.2.1 (hProp _ hE.2.2)

/-- MSAFREE2:6 (Th6): `the Sorts of A` is a `GeneratorSet` of `A`. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (A : MSUALG_1.MSAlgebra S) :
    MSAFREE.isGeneratorSet hSne A A.Sorts := by
  have hsub : MSUALG_2.isMSSubset A A.Sorts := ⟨A.sorts_ms, fun _ _ _ hx => hx⟩
  exact ⟨hsub, MSUALG_2.th21 hSne hsub rfl⟩

/-- MSAFREE2:def 10 (Def10): `A is finitely-generated`. -/
def isFinitelyGenerated {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (A : MSUALG_1.MSAlgebra S) : Prop :=
  open Classical in
  if S.carrier' ≠ (∅ : TarskiSet.{u}) then
    ∃ G, MSAFREE.isGeneratorSet hSne A G ∧ FINSET_1.isFiniteYielding G
  else
    FINSET_1.isFiniteYielding A.Sorts

/-- MSAFREE2:def 11 (Def11): `A is finite-yielding` means `the Sorts of A is finite-yielding`. -/
def isFiniteYieldingAlg {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) : Prop :=
  FINSET_1.isFiniteYielding A.Sorts

/-- Registration: every `finite-yielding` MSAlgebra is `finitely-generated`. -/
theorem finiteYielding_isFinitelyGenerated {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {A : MSUALG_1.MSAlgebra S}
    (hfin : isFiniteYieldingAlg A) : isFinitelyGenerated hSne A := by
  unfold isFinitelyGenerated
  split
  · exact ⟨A.Sorts, th6 hSne A, hfin⟩
  · exact hfin

/-- MSAFREE2:def 12 (Def12): `Trivial_Algebra S`, the strict MSAlgebra with `Sorts = S.carrier --> {0}`. -/
noncomputable def TrivialAlgebra (S : MSUALG_1.ManySortedSign.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : MSUALG_1.MSAlgebra S := by
  let one := TARSKI.singleton (∅ : TarskiSet.{u})
  let Sorts := FUNCOP_1.mapsTo S.carrier one
  have hSorts_ms : PBOOLE.isManySortedSet S.carrier Sorts :=
    ⟨FUNCOP_1.mapsTo_isFunction S.carrier one, (FUNCOP_1.th13 S.carrier one).1⟩
  let D := RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier Sorts)
  let R := RELAT_1.comp S.ResultSort Sorts
  let Charact := PBOOLE.msLambda S.carrier' (fun o => FUNCOP_1.mapsTo (FUNCT_1.apply D o) (∅ : TarskiSet.{u}))
  have hCharact_msf : PBOOLE.isManySortedFunctionOf S.carrier' D R Charact := by
    have hms := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o => FUNCOP_1.mapsTo (FUNCT_1.apply D o) (∅ : TarskiSet.{u}))
    refine ⟨hms, fun o ho => ?_⟩
    rw [PBOOLE.msLambda_apply _ ho]
    have hRo : FUNCT_1.apply R o = one := by
      have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
      have hdomR := (MSUALG_1.comp_isManySortedSet hSne S.resultSort_fn hSorts_ms).2
      rw [FUNCT_1.th12 hrfun.2 hSorts_ms.1.2 (hdomR.symm ▸ ho)]
      exact FUNCOP_1.th7 (MSUALG_1.theResultSortOf_mem hSne ho)
    rw [hRo]
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ ∅) (FUNCOP_1.th13 _ ∅).1 fun y hy => ?_
    obtain ⟨x, hxdom, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ ∅).2).mp hy
    rw [(FUNCOP_1.th13 _ ∅).1] at hxdom
    rw [FUNCOP_1.th7 hxdom]
    exact (TARSKI.def1 _ _).mpr rfl
  exact ⟨⟨Sorts, hSorts_ms⟩, Charact, hCharact_msf⟩

theorem TrivialAlgebra_sorts (S : MSUALG_1.ManySortedSign.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    (TrivialAlgebra S hSne).Sorts = FUNCOP_1.mapsTo S.carrier (TARSKI.singleton (∅ : TarskiSet.{u})) := rfl

theorem TrivialAlgebra_isFiniteYielding_nonEmpty (S : MSUALG_1.ManySortedSign.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    isFiniteYieldingAlg (TrivialAlgebra S hSne) ∧ MSUALG_1.isNonEmpty (TrivialAlgebra S hSne).toManySorted := by
  constructor
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 (TrivialAlgebra S hSne).sorts_ms.1.2).mp hy
    have hiS : i ∈ S.carrier := (TrivialAlgebra S hSne).sorts_ms.2 ▸ hi
    change FINSET_1.isFinite (FUNCT_1.apply (FUNCOP_1.mapsTo S.carrier (TARSKI.singleton ∅)) i)
    rw [FUNCOP_1.th7 hiS]
    exact FINSET_1.singleton_isFinite ∅
  · intro he
    obtain ⟨i, hi, hiEq⟩ := (FUNCT_1.def3 (TrivialAlgebra S hSne).sorts_ms.1.2).mp he
    have hiS : i ∈ S.carrier := (TrivialAlgebra S hSne).sorts_ms.2 ▸ hi
    have hiEq' : FUNCT_1.apply (FUNCOP_1.mapsTo S.carrier (TARSKI.singleton ∅)) i = ∅ := hiEq.symm
    rw [FUNCOP_1.th7 hiS] at hiEq'
    have h0 : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) := mem_singleton_iff.mpr rfl
    rw [hiEq'] at h0; exact not_mem_empty _ h0

/-- MSAFREE2:def 13 (Def13): `S is monotonic` iff every finitely-generated non-empty MSAlgebra
over `S` is `finite-yielding`. -/
def isMonotonic (S : MSUALG_1.ManySortedSign.{u}) (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : Prop :=
  ∀ A : MSUALG_1.MSAlgebra S, MSUALG_1.isNonEmpty A.toManySorted →
    isFinitelyGenerated hSne A → isFiniteYieldingAlg A

/-- Registration: existence of a non-void, finite, monotonic, Circuit-like non-empty ManySortedSign. -/
theorem exists_nonVoid_finite_monotonic_CircuitLike_Sign :
    ∃ (S : MSUALG_1.ManySortedSign.{u}) (hSne : S.carrier ≠ (∅ : TarskiSet.{u})),
      S.carrier' ≠ (∅ : TarskiSet.{u}) ∧
      FINSET_1.isFinite S.carrier ∧ FINSET_1.isFinite S.carrier' ∧
      isMonotonic S hSne ∧ isCircuitLike S := by
  let zero : TarskiSet.{u} := ∅
  let C : TarskiSet.{u} := TARSKI.singleton zero
  let op : TarskiSet.{u} := TARSKI.pair zero C
  let O : TarskiSet.{u} := TARSKI.singleton op
  let ar : TarskiSet.{u} := FUNCOP_1.mapsTo O zero
  let rs : TarskiSet.{u} := FUNCOP_1.mapsTo O zero
  have hzeroC : zero ∈ C := mem_singleton_iff.mpr rfl
  have hopO : op ∈ O := mem_singleton_iff.mpr rfl
  have har : FUNCT_2.isFunctionOf ar O (FINSEQ_1.finSeqs C) := by
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction O zero) (FUNCOP_1.th13 O zero).1 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction O zero).2).mp hy
    rw [(FUNCOP_1.th13 O zero).1] at hx
    rw [FUNCOP_1.th7 hx]
    exact (FINSEQ_1.def11 C zero).mpr ⟨FINSEQ_1.empty_isFinSequence, fun z hz =>
      absurd hz (by rw [RELAT_1.th38.2]; exact not_mem_empty z)⟩
  have hrs : FUNCT_2.isFunctionOf rs O C := by
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction O zero) (FUNCOP_1.th13 O zero).1 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction O zero).2).mp hy
    rw [(FUNCOP_1.th13 O zero).1] at hx
    rw [FUNCOP_1.th7 hx]; exact hzeroC
  let S : MSUALG_1.ManySortedSign.{u} := ⟨⟨⟨C⟩, O⟩, ar, rs, har, hrs⟩
  have hSne : S.carrier ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty zero (h ▸ hzeroC)
  have hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}) := fun h => not_mem_empty op (h ▸ hopO)
  refine ⟨S, hSne, hvoid, FINSET_1.singleton_isFinite zero, FINSET_1.singleton_isFinite op, ?_, ?_⟩
  · -- Monotonicity: any finitely-generated algebra over S has Sorts.0 = G.0 ∪ {Den(op, A).0}
    intro A hAne hFG
    unfold isFinitelyGenerated at hFG
    rw [ite_eq_left hvoid] at hFG
    obtain ⟨G, ⟨hGsub, hGenEq⟩, hGfin⟩ := hFG
    have hArgsOp : MSUALG_1.Args op A = TARSKI.singleton zero := by
      rw [MSUALG_1.Args_eq hopO]
      have harOp : MSUALG_1.theArityOf S op = zero := FUNCOP_1.th7 hopO
      rw [harOp]
      have hcomp0 : RELAT_1.comp zero A.Sorts = zero := by
        apply TARSKI.extensionality; intro p
        constructor
        · intro hp
          obtain ⟨x, y, rfl⟩ := (RELAT_1.comp_isRelation zero A.Sorts) p hp
          obtain ⟨z, hx, _⟩ := (RELAT_1.def8 zero A.Sorts x y).mp hp
          exact absurd hx (not_mem_empty _)
        · intro hp; exact absurd hp (not_mem_empty p)
      rw [hcomp0]
      apply TARSKI.extensionality; intro g
      rw [CARD_3.def5 FINSEQ_1.empty_isFinSequence.1, mem_singleton_iff]
      constructor
      · rintro ⟨g', hg', rfl, hdom, _⟩
        rw [RELAT_1.th38.1] at hdom
        exact FUNCT_1.th2 hg' FINSEQ_1.empty_isFinSequence.1 (hdom.trans RELAT_1.th38.1.symm)
          fun x hx => absurd (hdom ▸ hx) (not_mem_empty x)
      · rintro rfl
        refine ⟨zero, FINSEQ_1.empty_isFinSequence.1, rfl, rfl, fun x hx => ?_⟩
        rw [RELAT_1.th38.1] at hx; exact absurd hx (not_mem_empty x)
    have hResOp : MSUALG_1.Result op A = FUNCT_1.apply A.Sorts zero := by
      rw [MSUALG_1.Result_eq hSne hopO]
      have hrsOp : MSUALG_1.theResultSortOf S op = zero := FUNCOP_1.th7 hopO
      rw [hrsOp]
    have hDen0Mem : FUNCT_1.apply (MSUALG_1.Den op A) zero ∈ FUNCT_1.apply A.Sorts zero := by
      have hRne : MSUALG_1.Result op A ≠ (∅ : TarskiSet.{u}) :=
        MSUALG_1.Result_nonEmpty hSne hAne hopO
      have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf hopO) hRne (hArgsOp.symm ▸ mem_singleton_iff.mpr rfl)
      rwa [hResOp] at hv
    let c0 := FUNCT_1.apply (MSUALG_1.Den op A) zero
    let T0 := FUNCT_1.apply G zero ∪ TARSKI.singleton c0
    let T := FUNCOP_1.mapsTo C T0
    have hTms : PBOOLE.isManySortedSet S.carrier T :=
      ⟨FUNCOP_1.mapsTo_isFunction C T0, (FUNCOP_1.th13 C T0).1⟩
    have hTsub : MSUALG_2.isMSSubset A T := by
      refine ⟨hTms, fun s hs x hx => ?_⟩
      have hs0 : s = zero := mem_singleton_iff.mp hs
      subst hs0
      rw [FUNCOP_1.th7 hzeroC] at hx
      rcases mem_bunion_iff.mp hx with hxG | hxc
      · exact hGsub.2 zero hzeroC x hxG
      · rw [mem_singleton_iff.mp hxc]; exact hDen0Mem
    have hTopers : MSUALG_2.isOpersClosed A T := by
      intro o ho y hy
      have hoEq : o = op := mem_singleton_iff.mp ho
      subst hoEq
      have hDenFun := FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := A) hopO)
      have hResFun : FUNCT_1.isFunction (RELAT_1.restrict (MSUALG_1.Den op A)
        (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier T)) op)) :=
        FUNCT_1.restrict_isFunction hDenFun
      obtain ⟨x, hxDom, rfl⟩ := (FUNCT_1.def3 hResFun.2).mp hy
      rw [RELAT_1.th61] at hxDom
      have hxDomDen := (mem_binter_iff.mp hxDom).1
      have hDenDom : RELAT_1.dom (MSUALG_1.Den op A) = TARSKI.singleton zero :=
        (FUNCT_2.functionOf_dom_eq (MSUALG_1.Den_isFunctionOf (A := A) hopO)
          (MSUALG_1.Result_nonEmpty hSne hAne hopO)).trans hArgsOp
      have hx0 : x = zero := mem_singleton_iff.mp (hDenDom ▸ hxDomDen)
      subst hx0
      rw [FUNCT_1.th47 hDenFun.2 (RELAT_1.th61.symm ▸ hxDom)]
      have hcompR : FUNCT_1.apply (RELAT_1.comp S.ResultSort T) op = T0 := by
        have hdomR := (MSUALG_1.comp_isManySortedSet hSne S.resultSort_fn hTms).2
        rw [FUNCT_1.th12 (FUNCT_2.functionOf_isFunction S.resultSort_fn).2 hTms.1.2 (hdomR.symm ▸ hopO)]
        have hrsOp : MSUALG_1.theResultSortOf S op = zero := FUNCOP_1.th7 hopO
        change FUNCT_1.apply T (MSUALG_1.theResultSortOf S op) = T0
        rw [hrsOp]; exact FUNCOP_1.th7 hzeroC
      rw [hcompR]
      exact mem_bunion_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
    let B : MSUALG_1.MSAlgebra S :=
      ⟨⟨T, hTms⟩, MSUALG_2.Opers A T, MSUALG_2.Opers_isManySortedFunctionOf hTsub hTopers⟩
    have hBsub : MSUALG_2.isMSSubAlgebra A B := ⟨hTsub, hTopers, rfl⟩
    have hGsubB : PBOOLE.msSub S.carrier G B.Sorts := by
      intro s hs x hx
      have hs0 : s = zero := mem_singleton_iff.mp hs
      subst hs0
      change x ∈ FUNCT_1.apply T zero
      rw [FUNCOP_1.th7 hzeroC]
      exact mem_bunion_iff.mpr (Or.inl hx)
    have hGenSubB : MSUALG_2.isMSSubAlgebra B (MSUALG_2.GenMSAlg A G hSne hGsub) :=
      MSUALG_2.GenMSAlg_least hSne hGsub hBsub hGsubB
    rw [hGenEq] at hGenSubB
    have hAsubT : FUNCT_1.apply A.Sorts zero ⊆ T0 := by
      have h0 := hGenSubB.1.2 zero hzeroC
      change FUNCT_1.apply A.Sorts zero ⊆ FUNCT_1.apply T zero at h0
      rwa [FUNCOP_1.th7 hzeroC] at h0
    have hG0fin : FINSET_1.isFinite (FUNCT_1.apply G zero) :=
      hGfin _ ((FUNCT_1.def3 hGsub.1.1.2).mpr ⟨zero, hGsub.1.2.symm ▸ hzeroC, rfl⟩)
    have hT0fin : FINSET_1.isFinite T0 :=
      FINSET_1.lm2 hG0fin (FINSET_1.singleton_isFinite c0)
    have hA0fin : FINSET_1.isFinite (FUNCT_1.apply A.Sorts zero) :=
      FINSET_1.subset_isFinite hAsubT hT0fin
    intro y hy
    obtain ⟨s, hsDom, rfl⟩ := (FUNCT_1.def3 A.sorts_ms.1.2).mp hy
    have hsS : s ∈ S.carrier := A.sorts_ms.2 ▸ hsDom
    have hs0 : s = zero := mem_singleton_iff.mp hsS
    subst hs0; exact hA0fin
  · -- Circuit-like: carrier' is a singleton
    intro o1 o2 ho1 ho2 _
    exact (mem_singleton_iff.mp ho1).trans (mem_singleton_iff.mp ho2).symm

/-! ## Section 3: FreeMSA Tree Properties and Depth (Th7–Th12, Def14) -/

/-- MSAFREE2:7 (Th7): Every element of `(the Sorts of FreeMSA X).v` is a finite decorated tree. -/
theorem th7 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X v e : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hv : v ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts v) :
    FINSET_1.isFinite e ∧ TREES_2.isDecoratedTree e := by
  change e ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) v at he
  rw [MSAFREE.FreeSort_apply hv] at he
  have heTS : e ∈ DTCONSTR.TS (MSAFREE.DTConMSA S X) := MSAFREE.FreeSortAt_subset S X v e he
  have hft := TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) e heTS)
  have hfun : FUNCT_1.isFunction e := hft.1.1.1
  let g := MSAFREE.mkFunc (RELAT_1.dom e) (fun x => TARSKI.pair x (FUNCT_1.apply e x))
  have hspec := mkFunc_spec (RELAT_1.dom e) (fun x => TARSKI.pair x (FUNCT_1.apply e x))
  have hEq : e = RELAT_1.image g (RELAT_1.dom e) := by
    have hIm : RELAT_1.image g (RELAT_1.dom e) = RELAT_1.rng g := by
      rw [← hspec.2.1]; exact RELAT_1.th113
    rw [hIm]
    apply TARSKI.extensionality; intro p
    constructor
    · intro hp
      obtain ⟨x, y, rfl⟩ := hfun.1 p hp
      have ⟨hxd, hy⟩ := (FUNCT_1.th1 hfun.2).mp hp
      subst hy
      exact (FUNCT_1.def3 hspec.1.2).mpr ⟨x, hspec.2.1.symm ▸ hxd, (hspec.2.2 x hxd).symm⟩
    · intro hp
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp hp
      have hxd' : x ∈ RELAT_1.dom e := hspec.2.1 ▸ hxd
      rw [hspec.2.2 x hxd']
      exact (FUNCT_1.th1 hfun.2).mpr ⟨hxd', rfl⟩
  exact ⟨hEq ▸ FINSET_1.image_isFinite hspec.1 hft.2, hft.1.1⟩

/-- Registration: every element of `(the Sorts of FreeMSA X).v` is finite, non-empty,
a function, a relation, and a decorated tree. -/
theorem FreeMSA_elem_attrs {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X v e : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hv : v ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts v) :
    FINSET_1.isFinite e ∧ e ≠ (∅ : TarskiSet.{u}) ∧ FUNCT_1.isFunction e ∧ TREES_2.isDecoratedTree e := by
  have ⟨hfin, hdt⟩ := th7 hSne hvoid hXms hXne hv he
  have hne : e ≠ (∅ : TarskiSet.{u}) := fun h0 => by
    have hdom0 : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom e := TREES_1.th22 hdt.2
    rw [h0, RELAT_1.th38.1] at hdom0
    exact not_mem_empty _ hdom0
  exact ⟨hfin, hne, hdt.1, hdt⟩

/-- MSAFREE2:8 (unlabeled theorem): If `X` is non-empty and `finite-yielding`, then
`FreeMSA X` is `finitely-generated`. -/
theorem th8 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X)
    (hXne : MSAFREE.isNonEmptyMS X) (hXfin : FINSET_1.isFiniteYielding X) :
    isFinitelyGenerated hSne (MSAFREE.FreeMSA hSne hvoid hXms hXne) := by
  unfold isFinitelyGenerated
  rw [ite_eq_left hvoid]
  refine ⟨MSAFREE.FreeGen S X, MSAFREE.FreeGen_isGeneratorSet hSne hvoid hXms hXne, ?_⟩
  intro y hy
  have hFGms := MSAFREE.FreeGen_isManySortedSet S X
  obtain ⟨s, hsDom, rfl⟩ := (FUNCT_1.def3 hFGms.1.2).mp hy
  have hs : s ∈ S.carrier := hFGms.2 ▸ hsDom
  rw [MSAFREE.FreeGen_apply hs]
  -- FreeGenAt S X s is the image of X.s under x ↦ rootTree (pair x s)
  have hXsFin : FINSET_1.isFinite (FUNCT_1.apply X s) :=
    hXfin _ ((FUNCT_1.def3 hXms.1.2).mpr ⟨s, hXms.2.symm ▸ hs, rfl⟩)
  let f := MSAFREE.mkFunc (FUNCT_1.apply X s) (fun x => TREES_4.rootTree (TARSKI.pair x s))
  have hspec := mkFunc_spec (FUNCT_1.apply X s) (fun x => TREES_4.rootTree (TARSKI.pair x s))
  have hrng : RELAT_1.rng f = MSAFREE.FreeGenAt S X s := by
    apply TARSKI.extensionality; intro t
    rw [MSAFREE.FreeGenAt_mem hvoid hXms hs]
    constructor
    · intro ht
      obtain ⟨x, hxDom, rfl⟩ := (FUNCT_1.def3 hspec.1.2).mp ht
      have hx : x ∈ FUNCT_1.apply X s := hspec.2.1 ▸ hxDom
      exact ⟨x, hx, hspec.2.2 x hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact (FUNCT_1.def3 hspec.1.2).mpr ⟨x, hspec.2.1.symm ▸ hx, (hspec.2.2 x hx).symm⟩
  rw [← hrng]
  have hIm : RELAT_1.image f (FUNCT_1.apply X s) = RELAT_1.rng f := by
    rw [← hspec.2.1]; exact RELAT_1.th113
  rw [← hIm]
  exact FINSET_1.image_isFinite hspec.1 hXsFin

/-- MSAFREE2:9 (unlabeled theorem): For `v ∈ InputVertices S`, every element of
`(FreeEnv A).Sorts.v` has the form `rootTree [x, v]` for some `x ∈ A.Sorts.v`. -/
theorem th9 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {v e : TarskiSet.{u}} (hv : v ∈ InputVertices S)
    (he : e ∈ FUNCT_1.apply (FreeEnv hSne hvoid A hAne).Sorts v) :
    ∃ x, x ∈ FUNCT_1.apply A.Sorts v ∧ e = TREES_4.rootTree (TARSKI.pair x v) := by
  have hvS : v ∈ S.carrier := InputVertices_subset S v hv
  change e ∈ FUNCT_1.apply (MSAFREE.FreeSort S A.Sorts) v at he
  rw [MSAFREE.FreeSort_apply hvS] at he
  have ⟨heTS, hcases⟩ := MSAFREE.FreeSortAt_mem.mp he
  rcases hcases with ⟨x, hx, hrt⟩ | ⟨o, ho, _, hres⟩
  · -- e is in TS(DTConMSA S A.Sorts) with root [x, v] ∈ Terminals, so e = rootTree [x, v]
    have hterm : TARSKI.pair x v ∈ LANG1.Terminals (MSAFREE.DTConMSA S A.Sorts) :=
      (MSAFREE.th7 (t := ∅) A.sorts_ms).2 v x hvS hx
    exact ⟨x, hx, DTCONSTR.th9 (MSAFREE.DTConMSA_nonempty hvoid A.Sorts) heTS hterm hrt⟩
  · exact absurd ⟨o, ho, hres⟩ (th2 hSne hv)

/-- Helper: if `[o, S.carrier]-tree p ∈ (FreeMSA X).Sorts.(theResultSortOf S o)` for a
DTree-yielding FinSequence `p`, then `p ∈ Args(o, FreeMSA X)`. -/
private theorem joinDTree_args_of_mem_FreeSort {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X o p : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (ho : o ∈ S.carrier') (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (hmem : TREES_4.joinDTree (MSAFREE.Sym S o) p ∈
      FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts (MSUALG_1.theResultSortOf S o)) :
    p ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) := by
  have hres : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  change _ ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) (MSUALG_1.theResultSortOf S o) at hmem
  rw [MSAFREE.FreeSort_apply hres] at hmem
  have hTS := MSAFREE.FreeSortAt_subset S X _ _ hmem
  have hNT : MSAFREE.Sym S o ∈ LANG1.NonTerminals (MSAFREE.DTConMSA S X) := by
    rw [((MSAFREE.th6 hXms).2.2 hXne).1]
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨o, S.carrier, ho, mem_singleton_iff.mpr rfl, rfl⟩
  have hroot : FUNCT_1.apply (TREES_4.joinDTree (MSAFREE.Sym S o) p) (∅ : TarskiSet.{u}) = MSAFREE.Sym S o :=
    (TREES_4.def4 hp hdt).2.2.1
  obtain ⟨q, hqFS, heq, hder⟩ := DTCONSTR.th10 (MSAFREE.DTConMSA_nonempty hvoid X) hTS hNT hroot
  have hqdt : TREES_3.isDTreeYielding q := fun z hz =>
    (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) z (hqFS.2 z hz))).1.1
  have ⟨_, hpq⟩ := TREES_4.th15 hp hqFS.1 hdt hqdt heq
  subst hpq
  exact (MSAFREE.th10 hXms hXne ho hqFS).mp hder

/-- MSAFREE2:10 (Th10): If `[o, S.carrier]-tree p ∈ (FreeMSA X).Sorts.(the_result_sort_of o)`,
then `len p = len (the_arity_of o)`. -/
theorem th10 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X o p : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (ho : o ∈ S.carrier') (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (hmem : TREES_4.joinDTree (MSAFREE.Sym S o) p ∈
      FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts (MSUALG_1.theResultSortOf S o)) :
    FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf S o) := by
  have hargs := joinDTree_args_of_mem_FreeSort hSne hvoid hXms hXne ho hp hdt hmem
  have h6 := MSUALG_3.th6 hSne ho hargs
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  exact FINSEQ_1.len_eq_of_dom hp (FINSEQ_1.len_isNatural hArOf.1)
    (h6.2.1.trans (FINSEQ_1.def3 hArOf.1).symm)

/-- MSAFREE2:11 (Th11): If `[o, S.carrier]-tree p ∈ (FreeMSA X).Sorts.(the_result_sort_of o)`,
then for every `i ∈ dom (the_arity_of o)`, `p.i ∈ (FreeMSA X).Sorts.((the_arity_of o).i)`. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X o p : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (ho : o ∈ S.carrier') (hp : FINSEQ_1.isFinSequence p) (hdt : TREES_3.isDTreeYielding p)
    (hmem : TREES_4.joinDTree (MSAFREE.Sym S o) p ∈
      FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts (MSUALG_1.theResultSortOf S o)) :
    ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      FUNCT_1.apply p i ∈ FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts
        (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := by
  have hargs := joinDTree_args_of_mem_FreeSort hSne hvoid hXms hXne ho hp hdt hmem
  have h6 := MSUALG_3.th6 hSne ho hargs
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  intro i _ hi
  have hsi : FUNCT_1.apply (MSUALG_1.theArityOf S o) i ∈ S.carrier :=
    hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨i, hi, rfl⟩)
  have hdomCA : i ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (MSAFREE.FreeSort S X)) := by
    rw [FUNCT_1.th11 hArOf.1.1.2, (MSAFREE.FreeSort_isManySortedSet S X).2]; exact ⟨hi, hsi⟩
  have hpi : FUNCT_1.apply p i ∈ FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf S o) (MSAFREE.FreeSort S X)) i :=
    h6.2.2 i hdomCA
  rwa [FUNCT_1.th12 hArOf.1.1.2 (MSAFREE.FreeSort_isManySortedSet S X).1.2 hdomCA] at hpi

/-- MSAFREE2:12 (unlabeled theorem): If `e ∈ (FreeMSA X).Sorts.v` has root `[o, S.carrier]`,
then there exists a DTree-yielding FinSequence `p` of length `len (the_arity_of o)` whose
components lie in the corresponding sorts of `FreeMSA X`. -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X v o e : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hv : v ∈ S.carrier) (ho : o ∈ S.carrier')
    (he : e ∈ FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts v)
    (hroot : FUNCT_1.apply e (∅ : TarskiSet.{u}) = TARSKI.pair o S.carrier) :
    ∃ p, FINSEQ_1.isFinSequence p ∧ TREES_3.isDTreeYielding p ∧
      FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∧
      ∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p →
        FUNCT_1.apply p i ∈ FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts
          (FUNCT_1.apply (MSUALG_1.theArityOf S o) i) := by
  change e ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) v at he
  rw [MSAFREE.FreeSort_apply hv] at he
  have heTS := MSAFREE.FreeSortAt_subset S X v e he
  have hNT : MSAFREE.Sym S o ∈ LANG1.NonTerminals (MSAFREE.DTConMSA S X) := by
    rw [((MSAFREE.th6 hXms).2.2 hXne).1]
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨o, S.carrier, ho, mem_singleton_iff.mpr rfl, rfl⟩
  obtain ⟨p, hpFS, _, hder⟩ := DTCONSTR.th10 (MSAFREE.DTConMSA_nonempty hvoid X) heTS hNT hroot
  have hdt : TREES_3.isDTreeYielding p := fun z hz =>
    (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) z (hpFS.2 z hz))).1.1
  have hargs : p ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid hXms hXne) :=
    (MSAFREE.th10 hXms hXne ho hpFS).mp hder
  have h6 := MSUALG_3.th6 hSne ho hargs
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hlen : FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf S o) :=
    FINSEQ_1.len_eq_of_dom hpFS.1 (FINSEQ_1.len_isNatural hArOf.1)
      (h6.2.1.trans (FINSEQ_1.def3 hArOf.1).symm)
  refine ⟨p, hpFS.1, hdt, hlen, fun i _ hi => ?_⟩
  have hiAr : i ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := h6.2.1 ▸ hi
  have hsi : FUNCT_1.apply (MSUALG_1.theArityOf S o) i ∈ S.carrier :=
    hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨i, hiAr, rfl⟩)
  have hdomCA : i ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (MSAFREE.FreeSort S X)) := by
    rw [FUNCT_1.th11 hArOf.1.1.2, (MSAFREE.FreeSort_isManySortedSet S X).2]; exact ⟨hiAr, hsi⟩
  have hpi : FUNCT_1.apply p i ∈ FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf S o) (MSAFREE.FreeSort S X)) i :=
    h6.2.2 i hdomCA
  rwa [FUNCT_1.th12 hArOf.1.1.2 (MSAFREE.FreeSort_isManySortedSet S X).1.2 hdomCA] at hpi

/-- MSAFREE2:def 14 (Def14): `depth e = height (dom e)` for `e ∈ (FreeMSA X).Sorts.v`. -/
noncomputable def depth (e : TarskiSet.{u}) : TarskiSet.{u} :=
  TREES_1.height (RELAT_1.dom e)

theorem depth_isNatural {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X v e : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : MSAFREE.isNonEmptyMS X)
    (hv : v ∈ S.carrier)
    (he : e ∈ FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid hXms hXne).Sorts v) :
    ORDINAL1.isNatural (depth e) := by
  change e ∈ FUNCT_1.apply (MSAFREE.FreeSort S X) v at he
  rw [MSAFREE.FreeSort_apply hv] at he
  have heTS : e ∈ DTCONSTR.TS (MSAFREE.DTConMSA S X) := MSAFREE.FreeSortAt_subset S X v e he
  have hft := TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA S X) e heTS)
  exact (TREES_1.def12_spec hft.1.1.2 hft.2).1

end MSAFREE2
