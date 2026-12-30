module

public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_1
public import MizarCCL.DTCONSTR
public import MizarCCL.LANG1
public import MizarCCL.TREES_4
public import MizarCCL.TREES_3
public import MizarCCL.TREES_2
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.MCART_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.FUNCOP_1

@[expose] public section

/-!
# MSAFREE — Free Many Sorted Algebras

1-to-1 Lean 4 formalization of Mizar `MSAFREE` (Piotr Rudnicki & Andrzej Trybulec, 1994).
- Section 1: Preliminaries (`th1`), restriction `F || C` (`Def1`), disjoint union `coprod(i, X)` / `coprod X`
  (`Def2`–`Def3`, `th2`), generator sets and freeness (`Def4`–`Def6`, `th3`).
- Section 2: Grammar `DTConMSA(X)` (`th4`, `Def7`–`Def8`, `th5`–`th7`), symbols `Sym(o, X)` (`Def9`),
  and `FreeSort(X, s)` / `FreeSort(X)` (`Def10`–`Def11`, `th8`–`th12`).
- Section 3: Free algebra `DenOp` / `FreeOper` / `FreeMSA(X)` (`Def12`–`Def14`),
  free generators `FreeGen(s, X)` / `FreeGen(X)` (`Def15`–`Def16`, `th13`–`th15`),
  `Reverse` (`Def17`–`Def18`), evaluation helpers (`Def19`–`Def21`),
  and freeness / universal property (`th16`–`th19`).
-/

namespace MSAFREE

universe u

attribute [local instance] Classical.propDecidable

/-- A many-sorted set is non-empty (Mizar `non-empty`) iff `∅ ∉ rng X`. -/
def isNonEmptyMS (X : TarskiSet.{u}) : Prop := ¬((∅ : TarskiSet.{u}) ∈ RELAT_1.rng X)

private theorem not_mem_empty (x : TarskiSet.{u}) : ¬(x ∈ (∅ : TarskiSet.{u})) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nonempty_exists {A : TarskiSet.{u}} (hne : A ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ A :=
  Classical.byContradiction fun h => hne (TARSKI.extensionality fun x =>
    ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem mem_singleton_iff {a x : TarskiSet.{u}} : x ∈ TARSKI.singleton a ↔ x = a :=
  TARSKI.def1 a x

private theorem mem_bunion_iff {A B x : TarskiSet.{u}} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  XBOOLE_0.def3 A B x

private theorem mem_binter_iff {A B x : TarskiSet.{u}} : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B :=
  XBOOLE_0.def4 A B x

private theorem mem_prod_iff {A B x y : TarskiSet.{u}} :
    TARSKI.pair x y ∈ ZFMISC_1.product A B ↔ x ∈ A ∧ y ∈ B :=
  ZFMISC_1.th87

private theorem pair_inj {a b c d : TarskiSet.{u}} (h : TARSKI.pair a b = TARSKI.pair c d) :
    a = c ∧ b = d :=
  XTUPLE_0.th1 h

private theorem finSeqs_nonempty (D : TarskiSet.{u}) : FINSEQ_1.finSeqs D ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty (∅ : TarskiSet.{u}) (h ▸ FINSEQ_1.th49 D)

private theorem isManySortedSet_of_func {I f : TarskiSet.{u}}
    (hf : FUNCT_1.isFunction f) (hdom : RELAT_1.dom f = I) :
    PBOOLE.isManySortedSet I f :=
  ⟨hf, hdom⟩

theorem mkFunc_exists (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    ∃ g, FUNCT_1.isFunction g ∧ RELAT_1.dom g = I ∧ ∀ i, i ∈ I → FUNCT_1.apply g i = F i := by
  have ⟨g, hg, hdom, happ⟩ := FUNCT_1.sch_Lambda I F
  exact ⟨g, hg, hdom, happ⟩

noncomputable def mkFunc (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  Classical.choose (mkFunc_exists I F)

private theorem mkFunc_spec (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (mkFunc I F) ∧ RELAT_1.dom (mkFunc I F) = I ∧
    ∀ i, i ∈ I → FUNCT_1.apply (mkFunc I F) i = F i :=
  Classical.choose_spec (mkFunc_exists I F)

private theorem mkFunc_isManySortedSet (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (mkFunc I F) :=
  ⟨(mkFunc_spec I F).1, (mkFunc_spec I F).2.1⟩

private theorem mkFunc_apply {I : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    {i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (mkFunc I F) i = F i :=
  (mkFunc_spec I F).2.2 i hi

private theorem mkFunc_isFunctionOf {A B : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hB : ∀ x, x ∈ A → F x ∈ B) :
    FUNCT_2.isFunctionOf (mkFunc A F) A B := by
  have hs := mkFunc_spec A F
  refine FUNCT_2.functionOf_of hs.1 hs.2.1 fun y hy => ?_
  obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hs.1.2).mp hy
  rw [hs.2.1] at hxd
  rw [hs.2.2 x hxd]
  exact hB x hxd

private theorem msalg_eq {S : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S}
    (hS : A.Sorts = B.Sorts) (hC : A.Charact = B.Charact) : A = B := by
  rcases A with ⟨⟨s1, _⟩, c1, _⟩; rcases B with ⟨⟨s2, _⟩, c2, _⟩
  simp only at hS hC; subst hS; subst hC; rfl

private theorem ms_eq {I A B : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hB : PBOOLE.isManySortedSet I B)
    (heq : ∀ i, i ∈ I → FUNCT_1.apply A i = FUNCT_1.apply B i) : A = B :=
  FUNCT_1.th2 hA.1 hB.1 (hA.2.trans hB.2.symm) fun i hi => heq i (hA.2 ▸ hi)

/-! ## Section 1: Preliminaries, Restrictions, Coproducts, Generator Sets, Freeness -/

/-- MSAFREE:1: For f : I → J*, X a ManySortedSet of J, x ∈ I, p = f.x,
    ((X# * f).x) = product (X * p). -/
theorem th1 {I J f X p x : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f I (FINSEQ_1.finSeqs J))
    (hx : x ∈ I) (hp : p = FUNCT_1.apply f x) :
    FUNCT_1.apply (RELAT_1.comp f (FINSEQ_2.manySortedProd J X)) x =
      CARD_3.product (RELAT_1.comp p X) := by
  have hM := FINSEQ_2.manySortedProd_isManySortedSet J X
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hdomf : RELAT_1.dom f = I := hf.2.1 (finSeqs_nonempty J)
  have hfx_mem : FUNCT_1.apply f x ∈ FINSEQ_1.finSeqs J := FUNCT_2.th5 hf (finSeqs_nonempty J) hx
  have hxdom : x ∈ RELAT_1.dom (RELAT_1.comp f (FINSEQ_2.manySortedProd J X)) :=
    (FUNCT_1.th11 hffun.2).mpr ⟨hdomf.symm ▸ hx, hM.2.symm ▸ hfx_mem⟩
  rw [FUNCT_1.th12 hffun.2 hM.1.2 hxdom, ← hp]
  exact FINSEQ_2.def5 (hp ▸ hfx_mem)

/-- MSAFREE:def 1: Restriction `F || C` of a ManySortedFunction F : A → B to C ⊆ A. -/
noncomputable def msRestrict (I F C : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc I (fun i => RELAT_1.restrict (FUNCT_1.apply F i) (FUNCT_1.apply C i))

theorem msRestrict_apply {I F C i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (msRestrict I F C) i = RELAT_1.restrict (FUNCT_1.apply F i) (FUNCT_1.apply C i) :=
  mkFunc_apply hi

theorem msRestrict_isManySortedFunction {I A B C F : TarskiSet.{u}}
    (hCA : PBOOLE.isManySortedSubset I A C)
    (hF : PBOOLE.isManySortedFunctionOf I A B F) :
    PBOOLE.isManySortedFunctionOf I C B (msRestrict I F C) := by
  refine ⟨mkFunc_isManySortedSet I _, fun i hi => ?_⟩
  rw [msRestrict_apply hi]
  have hFi := hF.2 i hi
  have hffun := FUNCT_2.functionOf_isFunction hFi
  have hCiAi : FUNCT_1.apply C i ⊆ FUNCT_1.apply A i := hCA.2 i hi
  have hresFn := FUNCT_1.restrict_isFunction hffun (X := FUNCT_1.apply C i)
  by_cases hBi : FUNCT_1.apply B i = (∅ : TarskiSet.{u})
  · have hresEmpty : RELAT_1.restrict (FUNCT_1.apply F i) (FUNCT_1.apply C i) = (∅ : TarskiSet.{u}) := by
      apply RELAT_1.th41 hresFn.1; right
      apply TARSKI.extensionality; intro y
      constructor
      · intro hy
        obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hresFn.2).mp hy
        have ⟨hxf, _⟩ := mem_binter_iff.mp (RELAT_1.th61 ▸ hxd)
        rw [FUNCT_1.th47 hffun.2 hxd]
        have hpair : TARSKI.pair x (FUNCT_1.apply (FUNCT_1.apply F i) x) ∈ FUNCT_1.apply F i :=
          (FUNCT_1.def2 (f := FUNCT_1.apply F i) (x := x)).1 hxf
        exact hBi ▸ (mem_prod_iff.mp (hFi.1.2 _ hpair)).2
      · intro hy; exact absurd hy (not_mem_empty y)
    rw [hresEmpty, hBi]
    refine ⟨⟨FUNCT_1.empty_isFunction, fun _ h => absurd h (not_mem_empty _)⟩,
      fun h => absurd rfl h, fun _ => rfl⟩
  · have hdomf : RELAT_1.dom (FUNCT_1.apply F i) = FUNCT_1.apply A i := hFi.2.1 hBi
    have hdomRes : RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply F i) (FUNCT_1.apply C i)) = FUNCT_1.apply C i := by
      rw [RELAT_1.th61, hdomf, XBOOLE_0.inter_comm]
      exact XBOOLE_1.th28 hCiAi
    have hresRng : RELAT_1.rng (RELAT_1.restrict (FUNCT_1.apply F i) (FUNCT_1.apply C i)) ⊆ FUNCT_1.apply B i := by
      intro y hy
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hresFn.2).mp hy
      have hxc : x ∈ FUNCT_1.apply C i := hdomRes ▸ hxd
      rw [FUNCT_1.th47 hffun.2 hxd]
      exact FUNCT_2.th5 hFi hBi (hCiAi x hxc)
    exact FUNCT_2.functionOf_of hresFn hdomRes hresRng

/-- MSAFREE:def 2: `coprod(i, X) = X.i × {i}` (tagged elements of X.i). -/
noncomputable def coprodAt (i X : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product (FUNCT_1.apply X i) (TARSKI.singleton i)

theorem coprodAt_mem {i X z : TarskiSet.{u}} :
    z ∈ coprodAt i X ↔ ∃ x, x ∈ FUNCT_1.apply X i ∧ z = TARSKI.pair x i := by
  unfold coprodAt
  constructor
  · intro hz
    obtain ⟨a, b, ha, hb, rfl⟩ := (ZFMISC_1.def2 _ _ z).mp hz
    rw [mem_singleton_iff.mp hb]
    exact ⟨a, ha, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_prod_iff.mpr ⟨hx, mem_singleton_iff.mpr rfl⟩

/-- MSAFREE:def 3: `coprod X` is the I-indexed family with `(coprod X).i = coprod(i, X)`. -/
noncomputable def coprod (I X : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc I (fun i => coprodAt i X)

theorem coprod_isManySortedSet (I X : TarskiSet.{u}) : PBOOLE.isManySortedSet I (coprod I X) :=
  mkFunc_isManySortedSet I _

theorem coprod_apply {I X i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (coprod I X) i = coprodAt i X :=
  mkFunc_apply hi

theorem Union_coprod_mem {I X z : TarskiSet.{u}} :
    z ∈ CARD_3.Union (coprod I X) ↔ ∃ i, i ∈ I ∧ ∃ x, x ∈ FUNCT_1.apply X i ∧ z = TARSKI.pair x i := by
  rw [CARD_3.def4, TARSKI.def4]
  have hfn := (coprod_isManySortedSet I X).1
  have hdom := (coprod_isManySortedSet I X).2
  constructor
  · rintro ⟨Y, hzY, hYrng⟩
    obtain ⟨i, hi, rfl⟩ := (FUNCT_1.def3 hfn.2).mp hYrng
    rw [hdom] at hi
    rw [coprod_apply hi] at hzY
    obtain ⟨x, hx, rfl⟩ := coprodAt_mem.mp hzY
    exact ⟨i, hi, x, hx, rfl⟩
  · rintro ⟨i, hi, x, hx, rfl⟩
    refine ⟨coprodAt i X, coprodAt_mem.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [← coprod_apply hi]
    exact (FUNCT_1.def3 hfn.2).mpr ⟨i, hdom.symm ▸ hi, rfl⟩

/-- MSAFREE:2: For i ∈ I, X.i ≠ ∅ ↔ (coprod X).i ≠ ∅. -/
theorem th2 {I X i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply X i ≠ (∅ : TarskiSet.{u}) ↔ FUNCT_1.apply (coprod I X) i ≠ (∅ : TarskiSet.{u}) := by
  rw [coprod_apply hi]
  constructor
  · intro hne he
    obtain ⟨x, hx⟩ := nonempty_exists hne
    exact not_mem_empty _ (he ▸ coprodAt_mem.mpr ⟨x, hx, rfl⟩)
  · intro hne he
    obtain ⟨z, hz⟩ := nonempty_exists hne
    obtain ⟨x, hx, _⟩ := coprodAt_mem.mp hz
    exact not_mem_empty x (he ▸ hx)

/-- MSAFREE:def 4: A `GeneratorSet of U0` is an MSSubset A of U0 with GenMSAlg(A) = U0. -/
def isGeneratorSet {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u}) : Prop :=
  ∃ hA : MSUALG_2.isMSSubset U0 A, MSUALG_2.GenMSAlg U0 A hSne hA = U0

/-- MSAFREE:3: A is a GeneratorSet of U0 ↔ A is an MSSubset of U0 ∧ GenMSAlg(A) = U0. -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u}) :
    isGeneratorSet hSne U0 A ↔ ∃ hA : MSUALG_2.isMSSubset U0 A, MSUALG_2.GenMSAlg U0 A hSne hA = U0 :=
  Iff.rfl

/-- MSAFREE:def 5: A GeneratorSet G of U0 is `free` if for every non-empty MSAlgebra U1 over S
    and every ManySortedFunction f : G → U1.Sorts, there is a homomorphism h : U0 → U1 with h || G = f. -/
def isFreeGeneratorSet {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (G : TarskiSet.{u}) : Prop :=
  ∀ U1 : MSUALG_1.MSAlgebra S, MSUALG_1.isNonEmpty U1.toManySorted →
    ∀ f, PBOOLE.isManySortedFunctionOf S.carrier G U1.Sorts f →
      ∃ h, PBOOLE.isManySortedFunctionOf S.carrier U0.Sorts U1.Sorts h ∧
        MSUALG_3.isHomomorphism U0 U1 h ∧ msRestrict S.carrier h G = f

/-- MSAFREE:def 6: An MSAlgebra U0 is `free` if it has a free GeneratorSet. -/
def isFreeMSAlgebra {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U0 : MSUALG_1.MSAlgebra S) : Prop :=
  ∃ G, isGeneratorSet hSne U0 G ∧ isFreeGeneratorSet U0 G

/-! ## Section 2: The Grammar `DTConMSA(X)` and `FreeSort(X)` (Th4–Th12, Def7–Def11) -/

/-- MSAFREE:4: `Union (coprod X)` misses `S.carrier' × {S.carrier}`. -/
theorem th4 (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) :
    XBOOLE_0.misses (CARD_3.Union (coprod S.carrier X))
      (ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier)) := by
  apply TARSKI.extensionality; intro z
  constructor
  · intro hz
    have ⟨h1, h2⟩ := mem_binter_iff.mp hz
    obtain ⟨s, hs, x, _, rfl⟩ := Union_coprod_mem.mp h1
    obtain ⟨o, cs, _, hcs, heq⟩ := (ZFMISC_1.def2 _ _ _).mp h2
    have ⟨_, hsEq⟩ := pair_inj heq
    rw [mem_singleton_iff.mp hcs] at hsEq
    rw [hsEq] at hs
    exact absurd hs (ORDINAL1.not_mem_self S.carrier)
  · intro hz; exact absurd hz (not_mem_empty z)

/-- Symbol alphabet of `DTConMSA(X)`: `(S.carrier' × {S.carrier}) ∪ Union (coprod X)`. -/
noncomputable def dtConCarrier (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) ∪ CARD_3.Union (coprod S.carrier X)

/-- MSAFREE:def 7: The production relation `REL(X)` on `dtConCarrier S X`. -/
noncomputable def REL (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep
    (ZFMISC_1.product (dtConCarrier S X) (FINSEQ_1.finSeqs (dtConCarrier S X)))
    (fun z => ∃ a b, z = TARSKI.pair a b ∧
      a ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) ∧
      ∀ o, o ∈ S.carrier' → TARSKI.pair o S.carrier = a →
        FINSEQ_1.len b = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∧
        ∀ x, x ∈ RELAT_1.dom b →
          (FUNCT_1.apply b x ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) →
            ∀ o1, o1 ∈ S.carrier' → TARSKI.pair o1 S.carrier = FUNCT_1.apply b x →
              MSUALG_1.theResultSortOf S o1 = FUNCT_1.apply (MSUALG_1.theArityOf S o) x) ∧
          (FUNCT_1.apply b x ∈ CARD_3.Union (coprod S.carrier X) →
            FUNCT_1.apply b x ∈ coprodAt (FUNCT_1.apply (MSUALG_1.theArityOf S o) x) X))

theorem REL_isRelationOf (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) :
    RELSET_1.isRelationOf (REL S X) (dtConCarrier S X) (FINSEQ_1.finSeqs (dtConCarrier S X)) :=
  fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1

theorem REL_mem {S : MSUALG_1.ManySortedSign.{u}} {X a b : TarskiSet.{u}}
    (ha : a ∈ dtConCarrier S X) (hb : b ∈ FINSEQ_1.finSeqs (dtConCarrier S X)) :
    TARSKI.pair a b ∈ REL S X ↔
      a ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) ∧
      ∀ o, o ∈ S.carrier' → TARSKI.pair o S.carrier = a →
        FINSEQ_1.len b = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∧
        ∀ x, x ∈ RELAT_1.dom b →
          (FUNCT_1.apply b x ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) →
            ∀ o1, o1 ∈ S.carrier' → TARSKI.pair o1 S.carrier = FUNCT_1.apply b x →
              MSUALG_1.theResultSortOf S o1 = FUNCT_1.apply (MSUALG_1.theArityOf S o) x) ∧
          (FUNCT_1.apply b x ∈ CARD_3.Union (coprod S.carrier X) →
            FUNCT_1.apply b x ∈ coprodAt (FUNCT_1.apply (MSUALG_1.theArityOf S o) x) X) := by
  unfold REL; rw [AXIOMS.sep_iff]
  constructor
  · rintro ⟨_, a', b', heq, ha', hcond⟩
    have ⟨rfl, rfl⟩ := pair_inj heq
    exact ⟨ha', hcond⟩
  · rintro ⟨ha', hcond⟩
    exact ⟨mem_prod_iff.mpr ⟨ha, hb⟩, a, b, rfl, ha', hcond⟩

/-- MSAFREE:5: Characterization of `[[o, S.carrier], b] ∈ REL(X)`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} {X o b : TarskiSet.{u}}
    (ho : o ∈ S.carrier') (hb : b ∈ FINSEQ_1.finSeqs (dtConCarrier S X)) :
    TARSKI.pair (TARSKI.pair o S.carrier) b ∈ REL S X ↔
      FINSEQ_1.len b = FINSEQ_1.len (MSUALG_1.theArityOf S o) ∧
      ∀ x, x ∈ RELAT_1.dom b →
        (FUNCT_1.apply b x ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) →
          ∀ o1, o1 ∈ S.carrier' → TARSKI.pair o1 S.carrier = FUNCT_1.apply b x →
            MSUALG_1.theResultSortOf S o1 = FUNCT_1.apply (MSUALG_1.theArityOf S o) x) ∧
        (FUNCT_1.apply b x ∈ CARD_3.Union (coprod S.carrier X) →
          FUNCT_1.apply b x ∈ coprodAt (FUNCT_1.apply (MSUALG_1.theArityOf S o) x) X) := by
  have hpair : TARSKI.pair o S.carrier ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
    mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩
  have ha : TARSKI.pair o S.carrier ∈ dtConCarrier S X := mem_bunion_iff.mpr (Or.inl hpair)
  rw [REL_mem ha hb]
  constructor
  · intro ⟨_, hc⟩; exact hc o ho rfl
  · intro hc
    refine ⟨hpair, fun o' _ heq => ?_⟩
    have ⟨rfl, _⟩ := pair_inj heq
    exact hc

/-- MSAFREE:def 8: The decision-tree construction grammar `DTConMSA(X)`. -/
noncomputable def DTConMSA (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) : LANG1.DTConstrStr.{u} where
  carrier := dtConCarrier S X
  Rules := REL S X
  Rules_isRel := REL_isRelationOf S X

theorem DTConMSA_nonempty {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (X : TarskiSet.{u}) : (DTConMSA S X).carrier ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨o, ho⟩ := nonempty_exists hvoid
  intro h
  have hm : TARSKI.pair o S.carrier ∈ (DTConMSA S X).carrier :=
    mem_bunion_iff.mpr (Or.inl (mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩))
  rw [h] at hm
  exact not_mem_empty _ hm

/-- MSAFREE:6: Characterization of Terminals and NonTerminals of `DTConMSA(X)`. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} {X : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) :
    LANG1.NonTerminals (DTConMSA S X) ⊆ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) ∧
    CARD_3.Union (coprod S.carrier X) ⊆ LANG1.Terminals (DTConMSA S X) ∧
    (isNonEmptyMS X →
      LANG1.NonTerminals (DTConMSA S X) = ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) ∧
      LANG1.Terminals (DTConMSA S X) = CARD_3.Union (coprod S.carrier X)) := by
  have hdisj := th4 S X
  have hNTsub : LANG1.NonTerminals (DTConMSA S X) ⊆ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) := by
    intro a ha
    obtain ⟨haC, b, hbFS, hder⟩ := (LANG1.def3 (DTConMSA S X) a).mp ha
    have hrel : TARSKI.pair a b ∈ REL S X := (LANG1.def1 (DTConMSA S X) a b).mp hder
    have hpair := ((AXIOMS.sep_iff _ _ _).mp hrel).2
    obtain ⟨a', b', heq, ha', _⟩ := hpair
    have ⟨rfl, _⟩ := pair_inj heq
    exact ha'
  have hTsup : CARD_3.Union (coprod S.carrier X) ⊆ LANG1.Terminals (DTConMSA S X) := by
    intro a ha
    refine (LANG1.def2 (DTConMSA S X) a).mpr ⟨mem_bunion_iff.mpr (Or.inr ha), ?_⟩
    rintro ⟨b, hbFS, hder⟩
    have haNT : a ∈ LANG1.NonTerminals (DTConMSA S X) :=
      (LANG1.def3 (DTConMSA S X) a).mpr ⟨mem_bunion_iff.mpr (Or.inr ha), b, hbFS, hder⟩
    have haProd := hNTsub a haNT
    exact not_mem_empty a (hdisj ▸ mem_binter_iff.mpr ⟨ha, haProd⟩)
  refine ⟨hNTsub, hTsup, fun hXne => ?_⟩
  have hNTsup : ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) ⊆ LANG1.NonTerminals (DTConMSA S X) := by
    intro a ha
    obtain ⟨o, cs, ho, hcs, rfl⟩ := (ZFMISC_1.def2 _ _ a).mp ha
    rw [mem_singleton_iff.mp hcs]
    have hArMem := MSUALG_1.theArityOf_mem ho
    have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) := (FINSEQ_1.def11 _ _).mp hArMem
    have hdomAr := (FINSEQ_1.def3 hArOf.1).symm
    let ar := MSUALG_1.theArityOf S o
    -- Choose a representative element in X.s for each s ∈ S.carrier
    have hpick : ∀ k, k ∈ RELAT_1.dom ar → ∃ x, x ∈ FUNCT_1.apply X (FUNCT_1.apply ar k) := by
      intro k hk
      have hs : FUNCT_1.apply ar k ∈ S.carrier := hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)
      have hXsNe : FUNCT_1.apply X (FUNCT_1.apply ar k) ≠ (∅ : TarskiSet.{u}) := fun he =>
        hXne (he ▸ (FUNCT_1.def3 hXms.1.2).mpr ⟨FUNCT_1.apply ar k, hXms.2.symm ▸ hs, rfl⟩)
      exact nonempty_exists hXsNe
    let bF : TarskiSet.{u} → TarskiSet.{u} := fun k =>
      if hk : k ∈ RELAT_1.dom ar then TARSKI.pair (Classical.choose (hpick k hk)) (FUNCT_1.apply ar k) else ∅
    let b := mkFunc (RELAT_1.dom ar) bF
    have hbFn : FUNCT_1.isFunction b := (mkFunc_spec (RELAT_1.dom ar) bF).1
    have hbDom : RELAT_1.dom b = RELAT_1.dom ar := (mkFunc_spec (RELAT_1.dom ar) bF).2.1
    have hbFS : FINSEQ_1.isFinSequence b := ⟨hbFn, FINSEQ_1.len ar, FINSEQ_1.len_isNatural hArOf.1, hbDom.trans hdomAr⟩
    have hbLen : FINSEQ_1.len b = FINSEQ_1.len ar :=
      FINSEQ_1.len_eq_of_dom hbFS (FINSEQ_1.len_isNatural hArOf.1) (hbDom.trans hdomAr)
    have hbVal : ∀ k, (hk : k ∈ RELAT_1.dom ar) →
        FUNCT_1.apply b k ∈ coprodAt (FUNCT_1.apply ar k) X := fun k hk => by
      have happ := mkFunc_apply (I := RELAT_1.dom ar) (F := bF) hk
      change FUNCT_1.apply b k = bF k at happ
      rw [happ]; dsimp only [bF]; rw [dite_eq_left hk]
      exact coprodAt_mem.mpr ⟨_, Classical.choose_spec (hpick k hk), rfl⟩
    have hbInU : ∀ k, (hk : k ∈ RELAT_1.dom ar) → FUNCT_1.apply b k ∈ CARD_3.Union (coprod S.carrier X) := fun k hk => by
      have hs : FUNCT_1.apply ar k ∈ S.carrier := hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)
      obtain ⟨x, hx, heq⟩ := coprodAt_mem.mp (hbVal k hk)
      exact Union_coprod_mem.mpr ⟨FUNCT_1.apply ar k, hs, x, hx, heq⟩
    have hbOf : b ∈ FINSEQ_1.finSeqs (dtConCarrier S X) := by
      refine (FINSEQ_1.def11 _ _).mpr ⟨hbFS, fun y hy => ?_⟩
      obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hbFn.2).mp hy
      rw [hbDom] at hkd
      exact mem_bunion_iff.mpr (Or.inr (hbInU k hkd))
    have hrel : TARSKI.pair (TARSKI.pair o S.carrier) b ∈ REL S X := by
      refine (th5 ho hbOf).mpr ⟨hbLen, fun k hk => ?_⟩
      have hkd : k ∈ RELAT_1.dom ar := hbDom ▸ hk
      refine ⟨fun hProd => absurd (mem_binter_iff.mpr ⟨hbInU k hkd, hProd⟩) (hdisj ▸ not_mem_empty _),
              fun _ => hbVal k hkd⟩
    exact (LANG1.def3 (DTConMSA S X) _).mpr
      ⟨mem_bunion_iff.mpr (Or.inl (mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩)),
       b, hbFS, (LANG1.def1 (DTConMSA S X) _ b).mpr hrel⟩
  have hNT : LANG1.NonTerminals (DTConMSA S X) = ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
    TARSKI.extensionality fun z => ⟨hNTsub z, hNTsup z⟩
  have hT : LANG1.Terminals (DTConMSA S X) = CARD_3.Union (coprod S.carrier X) := by
    apply TARSKI.extensionality; intro z
    constructor
    · intro hz
      have hzC := ((LANG1.def2 (DTConMSA S X) z).mp hz).1
      rcases mem_bunion_iff.mp hzC with hProd | hU
      · exfalso
        have hzNT : z ∈ LANG1.NonTerminals (DTConMSA S X) := hNT.symm ▸ hProd
        exact not_mem_empty z (DTCONSTR.th8 (DTConMSA S X) ▸ mem_binter_iff.mpr ⟨hz, hzNT⟩)
      · exact hU
    · exact hTsup z
  exact ⟨hNT, hT⟩

/-- MSAFREE:7: Elements of `Terminals (DTConMSA X)` are pairs `[x, s]` with `x ∈ X.s`. -/
theorem th7 {S : MSUALG_1.ManySortedSign.{u}} {X t : TarskiSet.{u}}
    (hXms : PBOOLE.isManySortedSet S.carrier X) :
    (t ∈ LANG1.Terminals (DTConMSA S X) → isNonEmptyMS X →
      ∃ s, s ∈ S.carrier ∧ ∃ x, x ∈ FUNCT_1.apply X s ∧ t = TARSKI.pair x s) ∧
    (∀ s x, s ∈ S.carrier → x ∈ FUNCT_1.apply X s →
      TARSKI.pair x s ∈ LANG1.Terminals (DTConMSA S X)) := by
  constructor
  · intro ht hXne
    rw [(th6 hXms).2.2 hXne |>.2] at ht
    exact Union_coprod_mem.mp ht
  · intro s x hs hx
    exact (th6 hXms).2.1 _ (Union_coprod_mem.mpr ⟨s, hs, x, hx, rfl⟩)

/-- MSAFREE:def 9: `Sym(o, X) = [o, S.carrier]`. -/
noncomputable def Sym (S : MSUALG_1.ManySortedSign.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  TARSKI.pair o S.carrier

theorem Sym_mem_carrier {S : MSUALG_1.ManySortedSign.{u}} {X o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    Sym S o ∈ (DTConMSA S X).carrier :=
  mem_bunion_iff.mpr (Or.inl (mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩))

/-- MSAFREE:def 10: `FreeSort(X, s)` is the set of trees in `TS(DTConMSA X)` whose root
    is either `[x, s] ∈ Terminals` or `[o, S.carrier]` with `the_result_sort_of o = s`. -/
noncomputable def FreeSortAt (S : MSUALG_1.ManySortedSign.{u}) (X s : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (DTCONSTR.TS (DTConMSA S X)) (fun t =>
    (∃ x, x ∈ FUNCT_1.apply X s ∧ FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair x s) ∨
    (∃ o, o ∈ S.carrier' ∧ FUNCT_1.apply t (∅ : TarskiSet.{u}) = Sym S o ∧ MSUALG_1.theResultSortOf S o = s))

theorem FreeSortAt_subset (S : MSUALG_1.ManySortedSign.{u}) (X s : TarskiSet.{u}) :
    FreeSortAt S X s ⊆ DTCONSTR.TS (DTConMSA S X) :=
  fun _ ht => ((AXIOMS.sep_iff _ _ _).mp ht).1

theorem FreeSortAt_mem {S : MSUALG_1.ManySortedSign.{u}} {X s t : TarskiSet.{u}} :
    t ∈ FreeSortAt S X s ↔ t ∈ DTCONSTR.TS (DTConMSA S X) ∧
      ((∃ x, x ∈ FUNCT_1.apply X s ∧ FUNCT_1.apply t (∅ : TarskiSet.{u}) = TARSKI.pair x s) ∨
       (∃ o, o ∈ S.carrier' ∧ FUNCT_1.apply t (∅ : TarskiSet.{u}) = Sym S o ∧ MSUALG_1.theResultSortOf S o = s)) :=
  AXIOMS.sep_iff _ _ t

/-- MSAFREE:def 11: `FreeSort(X)` is the S.carrier-indexed family `s ↦ FreeSort(X, s)`. -/
noncomputable def FreeSort (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc S.carrier (fun s => FreeSortAt S X s)

theorem FreeSort_isManySortedSet (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) :
    PBOOLE.isManySortedSet S.carrier (FreeSort S X) :=
  mkFunc_isManySortedSet S.carrier _

theorem FreeSort_apply {S : MSUALG_1.ManySortedSign.{u}} {X s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply (FreeSort S X) s = FreeSortAt S X s :=
  mkFunc_apply hs

theorem FreeSort_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    isNonEmptyMS (FreeSort S X) := by
  intro he
  obtain ⟨s, hs, hFs⟩ := (FUNCT_1.def3 (FreeSort_isManySortedSet S X).1.2).mp he
  rw [(FreeSort_isManySortedSet S X).2] at hs
  rw [FreeSort_apply hs] at hFs
  have hXsNe : FUNCT_1.apply X s ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hXne (h0 ▸ (FUNCT_1.def3 hXms.1.2).mpr ⟨s, hXms.2.symm ▸ hs, rfl⟩)
  obtain ⟨x, hx⟩ := nonempty_exists hXsNe
  have hterm : TARSKI.pair x s ∈ LANG1.Terminals (DTConMSA S X) := (th7 (t := ∅) hXms).2 s x hs hx
  have hrtTS : TREES_4.rootTree (TARSKI.pair x s) ∈ DTCONSTR.TS (DTConMSA S X) :=
    (DTCONSTR.def1 (DTConMSA_nonempty hvoid X)).2.1 _ hterm
  have hmem : TREES_4.rootTree (TARSKI.pair x s) ∈ FreeSortAt S X s :=
    FreeSortAt_mem.mpr ⟨hrtTS, Or.inl ⟨x, hx, (TREES_4.th3 _).2⟩⟩
  exact not_mem_empty _ (hFs ▸ hmem)

/-- Helper: `((FreeSort X)# * S.Arity).o = product ((FreeSort X) * (the_arity_of o))`. -/
theorem FreeSort_args_eq {S : MSUALG_1.ManySortedSign.{u}} {X o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X))) o =
      CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) (FreeSort S X)) :=
  th1 S.arity_fn ho rfl

/-- MSAFREE:8: Every element of `((FreeSort X)# * S.Arity).o` is a FinSequence of `TS(DTConMSA X)`. -/
theorem th8 {S : MSUALG_1.ManySortedSign.{u}} {X o x : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hx : x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X))) o) :
    FINSEQ_1.isFinSequenceOf (DTCONSTR.TS (DTConMSA S X)) x := by
  rw [FreeSort_args_eq ho] at hx
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hFSms := FreeSort_isManySortedSet S X
  have hcompFn := FUNCT_1.comp_isFunction hArOf.1.1 hFSms.1
  have hcompDom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (FreeSort S X)) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hFSms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  obtain ⟨_, hxfn, rfl, hxdom, hxval⟩ := (CARD_3.def5 hcompFn x).mp hx
  have hxfs : FINSEQ_1.isFinSequence x :=
    ⟨hxfn, FINSEQ_1.len (MSUALG_1.theArityOf S o), FINSEQ_1.len_isNatural hArOf.1,
     hxdom.trans (hcompDom.trans (FINSEQ_1.def3 hArOf.1).symm)⟩
  refine ⟨hxfs, fun y hy => ?_⟩
  obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hxfn.2).mp hy
  have hkc : k ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (FreeSort S X)) := hxdom ▸ hkd
  have hka : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompDom ▸ hkc
  have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
    hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hka, rfl⟩)
  have hmem := hxval k hkc
  rw [FUNCT_1.th12 hArOf.1.1.2 hFSms.1.2 hkc, FreeSort_apply hs] at hmem
  exact FreeSortAt_subset S X _ _ hmem

/-- MSAFREE:9: Characterization of membership of a FinSequence `p` of `TS(DTConMSA X)`
    in `((FreeSort X)# * S.Arity).o`. -/
theorem th9 {S : MSUALG_1.ManySortedSign.{u}} {X o p : TarskiSet.{u}} (ho : o ∈ S.carrier')
    (hp : FINSEQ_1.isFinSequenceOf (DTCONSTR.TS (DTConMSA S X)) p) :
    p ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X))) o ↔
      RELAT_1.dom p = RELAT_1.dom (MSUALG_1.theArityOf S o) ∧
      ∀ n, ORDINAL1.isNatural n → n ∈ RELAT_1.dom p →
        FUNCT_1.apply p n ∈ FreeSortAt S X (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
  rw [FreeSort_args_eq ho]
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hFSms := FreeSort_isManySortedSet S X
  have hcompFn := FUNCT_1.comp_isFunction hArOf.1.1 hFSms.1
  have hcompDom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (FreeSort S X)) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hFSms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  rw [CARD_3.def5 hcompFn p]
  constructor
  · rintro ⟨_, _, rfl, hpdom, hpval⟩
    refine ⟨hpdom.trans hcompDom, fun n _ hn => ?_⟩
    have hnc : n ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (FreeSort S X)) := hpdom ▸ hn
    have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompDom ▸ hnc
    have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
    have hm := hpval n hnc
    rwa [FUNCT_1.th12 hArOf.1.1.2 hFSms.1.2 hnc, FreeSort_apply hs] at hm
  · rintro ⟨hpdom, hpval⟩
    refine ⟨p, hp.1.1, rfl, hpdom.trans hcompDom.symm, fun n hnc => ?_⟩
    have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompDom ▸ hnc
    have hnp : n ∈ RELAT_1.dom p := hpdom.symm ▸ hna
    have hnnat : ORDINAL1.isNatural n :=
      (ORDINAL1.def12 n).mpr (FINSEQ_1.dom_subset_NAT hp.1 n hnp)
    have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
    rw [FUNCT_1.th12 hArOf.1.1.2 hFSms.1.2 hnc, FreeSort_apply hs]
    exact hpval n hnnat hnp

/-- MSAFREE:10: `Sym(o, X) ==> roots p ↔ p ∈ ((FreeSort X)# * S.Arity).o`. -/
theorem th10 {S : MSUALG_1.ManySortedSign.{u}} {X o p : TarskiSet.{u}}
    (_hXms : PBOOLE.isManySortedSet S.carrier X) (_hXne : isNonEmptyMS X)
    (ho : o ∈ S.carrier') (hp : FINSEQ_1.isFinSequenceOf (DTCONSTR.TS (DTConMSA S X)) p) :
    LANG1.symDerives (DTConMSA S X) (Sym S o) (TREES_3.roots p) ↔
      p ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X))) o := by
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hdt : TREES_3.isDTreeYielding p := fun x hx =>
    (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) x (hp.2 x hx))).1.1
  have ⟨hrFS, hrDom, hrApp⟩ := TREES_3.def18 hp.1 hdt
  have hrApp_eq : ∀ k, k ∈ RELAT_1.dom p →
      FUNCT_1.apply (TREES_3.roots p) k = FUNCT_1.apply (FUNCT_1.apply p k) (∅ : TarskiSet.{u}) := fun k hk => by
    obtain ⟨T, _, rfl, heq⟩ := hrApp k hk; exact heq
  have hrLen : FINSEQ_1.len (TREES_3.roots p) = FINSEQ_1.len p :=
    FINSEQ_1.len_eq_of_dom hrFS (FINSEQ_1.len_isNatural hp.1) (hrDom.trans (FINSEQ_1.def3 hp.1).symm)
  have hrOf : TREES_3.roots p ∈ FINSEQ_1.finSeqs (dtConCarrier S X) := by
    refine (FINSEQ_1.def11 _ _).mpr ⟨hrFS, fun y hy => ?_⟩
    obtain ⟨k, hkd, rfl⟩ := (FUNCT_1.def3 hrFS.1.2).mp hy
    have hkp : k ∈ RELAT_1.dom p := hrDom ▸ hkd
    rw [hrApp_eq k hkp]
    have hpk := hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨k, hkp, rfl⟩)
    have hft := (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) _ hpk)).1
    exact hft.2 _ ((FUNCT_1.def3 hft.1.1.2).mpr ⟨∅, TREES_1.th22 hft.1.2, rfl⟩)
  rw [LANG1.def1]; unfold Sym
  change TARSKI.pair (TARSKI.pair o S.carrier) (TREES_3.roots p) ∈ REL S X ↔ _
  rw [th5 ho hrOf, th9 ho hp]
  have hdisj := th4 S X
  constructor
  · rintro ⟨hlen, hcond⟩
    have hlenEq : FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf S o) := hrLen.symm.trans hlen
    have hdomEq : RELAT_1.dom p = RELAT_1.dom (MSUALG_1.theArityOf S o) := by
      rw [(FINSEQ_1.def3 hp.1).symm, hlenEq, FINSEQ_1.def3 hArOf.1]
    refine ⟨hdomEq, fun n _ hnp => ?_⟩
    have hpkTS : FUNCT_1.apply p n ∈ DTCONSTR.TS (DTConMSA S X) :=
      hp.2 _ ((FUNCT_1.def3 hp.1.1.2).mpr ⟨n, hnp, rfl⟩)
    have hnr : n ∈ RELAT_1.dom (TREES_3.roots p) := hrDom.symm ▸ hnp
    have ⟨hc1, hc2⟩ := hcond n hnr
    rw [hrApp_eq n hnp] at hc1 hc2
    have hrtC : FUNCT_1.apply (FUNCT_1.apply p n) (∅ : TarskiSet.{u}) ∈ dtConCarrier S X := by
      have hft := (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) _ hpkTS)).1
      exact hft.2 _ ((FUNCT_1.def3 hft.1.1.2).mpr ⟨∅, TREES_1.th22 hft.1.2, rfl⟩)
    refine FreeSortAt_mem.mpr ⟨hpkTS, ?_⟩
    rcases mem_bunion_iff.mp hrtC with hProd | hU
    · obtain ⟨o1, cs, ho1, hcs, heq⟩ := (ZFMISC_1.def2 _ _ _).mp hProd
      rw [mem_singleton_iff.mp hcs] at heq
      exact Or.inr ⟨o1, ho1, heq, hc1 hProd o1 ho1 heq.symm⟩
    · obtain ⟨x, hx, heq⟩ := coprodAt_mem.mp (hc2 hU)
      exact Or.inl ⟨x, hx, heq⟩
  · rintro ⟨hdomEq, hmem⟩
    have hlenEq : FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf S o) :=
      FINSEQ_1.len_eq_of_dom hp.1 (FINSEQ_1.len_isNatural hArOf.1) (hdomEq.trans (FINSEQ_1.def3 hArOf.1).symm)
    refine ⟨hrLen.trans hlenEq, fun n hnr => ?_⟩
    have hnp : n ∈ RELAT_1.dom p := hrDom ▸ hnr
    have hnnat : ORDINAL1.isNatural n := (ORDINAL1.def12 n).mpr (FINSEQ_1.dom_subset_NAT hp.1 n hnp)
    have ⟨_, hcases⟩ := FreeSortAt_mem.mp (hmem n hnnat hnp)
    rw [hrApp_eq n hnp]
    constructor
    · intro hProd o1 _ ho1eq
      rcases hcases with ⟨x, hx, hrt⟩ | ⟨o2, ho2, hrt, hres⟩
      · exfalso
        have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
          hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hdomEq ▸ hnp, rfl⟩)
        have hU : FUNCT_1.apply (FUNCT_1.apply p n) (∅ : TarskiSet.{u}) ∈ CARD_3.Union (coprod S.carrier X) :=
          Union_coprod_mem.mpr ⟨_, hs, x, hx, hrt⟩
        exact not_mem_empty _ (hdisj ▸ mem_binter_iff.mpr ⟨hU, hProd⟩)
      · have ⟨rfl, _⟩ := pair_inj (ho1eq.trans hrt)
        exact hres
    · intro hU
      rcases hcases with ⟨x, hx, hrt⟩ | ⟨o2, ho2, hrt, _⟩
      · exact coprodAt_mem.mpr ⟨x, hx, hrt⟩
      · exfalso
        have hProd : FUNCT_1.apply (FUNCT_1.apply p n) (∅ : TarskiSet.{u}) ∈
            ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
          hrt ▸ mem_prod_iff.mpr ⟨ho2, mem_singleton_iff.mpr rfl⟩
        exact not_mem_empty _ (hdisj ▸ mem_binter_iff.mpr ⟨hU, hProd⟩)

/-- MSAFREE:11: `union rng (FreeSort X) = TS (DTConMSA X)`. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} :
    TARSKI.union (RELAT_1.rng (FreeSort S X)) = DTCONSTR.TS (DTConMSA S X) := by
  have hFSms := FreeSort_isManySortedSet S X
  apply TARSKI.extensionality; intro t
  rw [TARSKI.def4]
  constructor
  · rintro ⟨Y, htY, hYrng⟩
    obtain ⟨s, hs, rfl⟩ := (FUNCT_1.def3 hFSms.1.2).mp hYrng
    rw [hFSms.2] at hs
    rw [FreeSort_apply hs] at htY
    exact FreeSortAt_subset S X s t htY
  · intro ht
    have hft := (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) t ht)).1
    have hrtC : FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ dtConCarrier S X :=
      hft.2 _ ((FUNCT_1.def3 hft.1.1.2).mpr ⟨∅, TREES_1.th22 hft.1.2, rfl⟩)
    rcases mem_bunion_iff.mp hrtC with hProd | hU
    · obtain ⟨o, cs, ho, hcs, heq⟩ := (ZFMISC_1.def2 _ _ _).mp hProd
      rw [mem_singleton_iff.mp hcs] at heq
      have hs := MSUALG_1.theResultSortOf_mem hSne ho
      refine ⟨FreeSortAt S X (MSUALG_1.theResultSortOf S o),
        FreeSortAt_mem.mpr ⟨ht, Or.inr ⟨o, ho, heq, rfl⟩⟩, ?_⟩
      rw [← FreeSort_apply hs]
      exact (FUNCT_1.def3 hFSms.1.2).mpr ⟨_, hFSms.2.symm ▸ hs, rfl⟩
    · obtain ⟨s, hs, x, hx, heq⟩ := Union_coprod_mem.mp hU
      refine ⟨FreeSortAt S X s, FreeSortAt_mem.mpr ⟨ht, Or.inl ⟨x, hx, heq⟩⟩, ?_⟩
      rw [← FreeSort_apply hs]
      exact (FUNCT_1.def3 hFSms.1.2).mpr ⟨s, hFSms.2.symm ▸ hs, rfl⟩

/-- MSAFREE:12: For distinct sorts `s1 ≠ s2`, `(FreeSort X).s1` misses `(FreeSort X).s2`. -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}} {X s1 s2 : TarskiSet.{u}}
    (hs1 : s1 ∈ S.carrier) (hs2 : s2 ∈ S.carrier) (hne : s1 ≠ s2) :
    XBOOLE_0.misses (FUNCT_1.apply (FreeSort S X) s1) (FUNCT_1.apply (FreeSort S X) s2) := by
  rw [FreeSort_apply hs1, FreeSort_apply hs2]
  have hdisj := th4 S X
  apply TARSKI.extensionality; intro t
  constructor
  · intro ht
    have ⟨h1, h2⟩ := mem_binter_iff.mp ht
    have hc1 := (FreeSortAt_mem.mp h1).2
    have hc2 := (FreeSortAt_mem.mp h2).2
    rcases hc1 with ⟨x1, hx1, hr1⟩ | ⟨o1, ho1, hr1, hres1⟩ <;>
    rcases hc2 with ⟨x2, hx2, hr2⟩ | ⟨o2, ho2, hr2, hres2⟩
    · exact absurd (pair_inj (hr1.symm.trans hr2)).2 hne
    · have hU := Union_coprod_mem.mpr ⟨s1, hs1, x1, hx1, hr1⟩
      have hP : FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
        hr2 ▸ mem_prod_iff.mpr ⟨ho2, mem_singleton_iff.mpr rfl⟩
      have hI : FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ CARD_3.Union (coprod S.carrier X) ∩ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
        mem_binter_iff.mpr ⟨hU, hP⟩
      rw [hdisj] at hI; exact absurd hI (not_mem_empty _)
    · have hU := Union_coprod_mem.mpr ⟨s2, hs2, x2, hx2, hr2⟩
      have hP : FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
        hr1 ▸ mem_prod_iff.mpr ⟨ho1, mem_singleton_iff.mpr rfl⟩
      have hI : FUNCT_1.apply t (∅ : TarskiSet.{u}) ∈ CARD_3.Union (coprod S.carrier X) ∩ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
        mem_binter_iff.mpr ⟨hU, hP⟩
      rw [hdisj] at hI; exact absurd hI (not_mem_empty _)
    · have ⟨rfl, _⟩ := pair_inj (hr1.symm.trans hr2)
      exact absurd (hres1.symm.trans hres2) hne
  · intro h; exact absurd h (not_mem_empty t)

/-! ## Section 3: FreeMSA, FreeGen, Reverse, and Universal Property (Def12–Def21, Th13–Th19) -/

/-- MSAFREE:def 12: Operation `DenOp(o, X)` mapping `p ∈ ((FreeSort X)# * S.Arity).o` to `Sym(o, X)-tree p`. -/
noncomputable def DenOp (S : MSUALG_1.ManySortedSign.{u}) (X o : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc
    (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X))) o)
    (fun p => TREES_4.joinDTree (Sym S o) p)

theorem DenOp_apply {S : MSUALG_1.ManySortedSign.{u}} {X o p : TarskiSet.{u}}
    (hp : p ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X))) o) :
    FUNCT_1.apply (DenOp S X o) p = TREES_4.joinDTree (Sym S o) p :=
  mkFunc_apply hp

theorem DenOp_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X o : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X)
    (ho : o ∈ S.carrier') :
    FUNCT_2.isFunctionOf (DenOp S X o)
      (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X))) o)
      (FUNCT_1.apply (RELAT_1.comp S.ResultSort (FreeSort S X)) o) := by
  have hFSms := FreeSort_isManySortedSet S X
  have hResDom : RELAT_1.dom (RELAT_1.comp S.ResultSort (FreeSort S X)) = S.carrier' := by
    have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hrfun.2, S.resultSort_fn.2.1 hSne]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hFSms.2.symm ▸ MSUALG_1.theResultSortOf_mem hSne hx⟩⟩
  have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  have hResEq : FUNCT_1.apply (RELAT_1.comp S.ResultSort (FreeSort S X)) o =
      FreeSortAt S X (MSUALG_1.theResultSortOf S o) := by
    rw [FUNCT_1.th12 hrfun.2 hFSms.1.2 (hResDom.symm ▸ ho)]
    exact FreeSort_apply (MSUALG_1.theResultSortOf_mem hSne ho)
  rw [hResEq]
  refine mkFunc_isFunctionOf fun p hp => ?_
  have hpOf := th8 ho hp
  have hder := (th10 hXms hXne ho hpOf).mpr hp
  have hdt : TREES_3.isDTreeYielding p := fun x hx =>
    (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) x (hpOf.2 x hx))).1.1
  have hTS : TREES_4.joinDTree (Sym S o) p ∈ DTCONSTR.TS (DTConMSA S X) :=
    (DTCONSTR.def1 (DTConMSA_nonempty hvoid X)).2.2.1 (Sym S o) p (Sym_mem_carrier ho) hpOf hder
  exact FreeSortAt_mem.mpr ⟨hTS, Or.inr ⟨o, ho, (TREES_4.def4 hpOf.1 hdt).2.2.1, rfl⟩⟩

/-- MSAFREE:def 13: `FreeOper(X)` is the S.carrier'-indexed family `o ↦ DenOp(o, X)`. -/
noncomputable def FreeOper (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc S.carrier' (fun o => DenOp S X o)

theorem FreeOper_apply {S : MSUALG_1.ManySortedSign.{u}} {X o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    FUNCT_1.apply (FreeOper S X) o = DenOp S X o :=
  mkFunc_apply ho

theorem FreeOper_isManySortedFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    PBOOLE.isManySortedFunctionOf S.carrier'
      (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (FreeSort S X)))
      (RELAT_1.comp S.ResultSort (FreeSort S X))
      (FreeOper S X) := by
  refine ⟨mkFunc_isManySortedSet S.carrier' _, fun o ho => ?_⟩
  rw [FreeOper_apply ho]
  exact DenOp_isFunctionOf hSne hvoid hXms hXne ho

/-- MSAFREE:def 14: The free many-sorted algebra `FreeMSA(X)` over `S`. -/
noncomputable def FreeMSA {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    MSUALG_1.MSAlgebra S where
  Sorts := FreeSort S X
  sorts_ms := FreeSort_isManySortedSet S X
  Charact := FreeOper S X
  charact_msf := FreeOper_isManySortedFunctionOf hSne hvoid hXms hXne

theorem FreeMSA_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    MSUALG_1.isNonEmpty (FreeMSA hSne hvoid hXms hXne).toManySorted :=
  FreeSort_nonEmpty hvoid hXms hXne

/-- MSAFREE:def 15: `FreeGen(s, X) = { rootTree (pair x s) | x ∈ X.s }`. -/
noncomputable def FreeGenAt (S : MSUALG_1.ManySortedSign.{u}) (X s : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FreeSortAt S X s) (fun t => ∃ x, x ∈ FUNCT_1.apply X s ∧ t = TREES_4.rootTree (TARSKI.pair x s))

theorem FreeGenAt_subset (S : MSUALG_1.ManySortedSign.{u}) (X s : TarskiSet.{u}) :
    FreeGenAt S X s ⊆ FreeSortAt S X s :=
  fun _ ht => ((AXIOMS.sep_iff _ _ _).mp ht).1

theorem FreeGenAt_mem {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X s t : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hs : s ∈ S.carrier) :
    t ∈ FreeGenAt S X s ↔ ∃ x, x ∈ FUNCT_1.apply X s ∧ t = TREES_4.rootTree (TARSKI.pair x s) := by
  unfold FreeGenAt; rw [AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨x, hx, rfl⟩
    have hterm : TARSKI.pair x s ∈ LANG1.Terminals (DTConMSA S X) := (th7 (t := ∅) hXms).2 s x hs hx
    have hTS : TREES_4.rootTree (TARSKI.pair x s) ∈ DTCONSTR.TS (DTConMSA S X) :=
      (DTCONSTR.def1 (DTConMSA_nonempty hvoid X)).2.1 _ hterm
    exact ⟨FreeSortAt_mem.mpr ⟨hTS, Or.inl ⟨x, hx, (TREES_4.th3 _).2⟩⟩, x, hx, rfl⟩

/-- MSAFREE:13: `FreeGen(s, X) = { root-tree t | t ∈ Terminals (DTConMSA X) ∧ t`2 = s }`. -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X s : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X)
    (hs : s ∈ S.carrier) :
    FreeGenAt S X s = AXIOMS.sep (DTCONSTR.TS (DTConMSA S X)) (fun u =>
      ∃ t, t ∈ LANG1.Terminals (DTConMSA S X) ∧ XTUPLE_0.snd t = s ∧ u = TREES_4.rootTree t) := by
  apply TARSKI.extensionality; intro u
  rw [FreeGenAt_mem hvoid hXms hs, AXIOMS.sep_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hterm : TARSKI.pair x s ∈ LANG1.Terminals (DTConMSA S X) := (th7 (t := ∅) hXms).2 s x hs hx
    have hTS : TREES_4.rootTree (TARSKI.pair x s) ∈ DTCONSTR.TS (DTConMSA S X) :=
      (DTCONSTR.def1 (DTConMSA_nonempty hvoid X)).2.1 _ hterm
    exact ⟨hTS, TARSKI.pair x s, hterm, (MCART_1.th7 x s).2, rfl⟩
  · rintro ⟨_, t, hterm, hp2, rfl⟩
    obtain ⟨s', _, x, hx, rfl⟩ := (th7 hXms).1 hterm hXne
    rw [(MCART_1.th7 x s').2] at hp2
    rw [hp2] at hx ⊢
    exact ⟨x, hx, rfl⟩

/-- MSAFREE:def 16: `FreeGen(X)` is the S.carrier-indexed family `s ↦ FreeGen(s, X)`. -/
noncomputable def FreeGen (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc S.carrier (fun s => FreeGenAt S X s)

theorem FreeGen_isManySortedSet (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) :
    PBOOLE.isManySortedSet S.carrier (FreeGen S X) :=
  mkFunc_isManySortedSet S.carrier _

theorem FreeGen_apply {S : MSUALG_1.ManySortedSign.{u}} {X s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply (FreeGen S X) s = FreeGenAt S X s :=
  mkFunc_apply hs

theorem FreeGen_isMSSubset {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    MSUALG_2.isMSSubset (FreeMSA hSne hvoid hXms hXne) (FreeGen S X) := by
  refine ⟨FreeGen_isManySortedSet S X, fun s hs => ?_⟩
  rw [FreeGen_apply hs]; change FreeGenAt S X s ⊆ FUNCT_1.apply (FreeSort S X) s
  rw [FreeSort_apply hs]
  exact FreeGenAt_subset S X s

/-- `FreeGen(X)` is a GeneratorSet of `FreeMSA(X)` (coherence of MSAFREE:def 16). -/
theorem FreeGen_isGeneratorSet {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    isGeneratorSet hSne (FreeMSA hSne hvoid hXms hXne) (FreeGen S X) := by
  let U0 := FreeMSA hSne hvoid hXms hXne
  have hSub : MSUALG_2.isMSSubset U0 (FreeGen S X) := FreeGen_isMSSubset hSne hvoid hXms hXne
  refine ⟨hSub, ?_⟩
  let G := MSUALG_2.GenMSAlg U0 (FreeGen S X) hSne hSub
  have hGsub : MSUALG_2.isMSSubAlgebra U0 G := MSUALG_2.GenMSAlg_isMSSubAlgebra U0 (FreeGen S X) hSne hSub
  have hFGsubG : PBOOLE.isManySortedSubset S.carrier G.Sorts (FreeGen S X) :=
    ⟨FreeGen_isManySortedSet S X, MSUALG_2.subset_GenMSAlg U0 (FreeGen S X) hSne hSub⟩
  -- By structural induction on TS(DTConMSA S X), every tree t ∈ FreeSort(X, s) lies in G.Sorts.s.
  have hInd : ∀ t, t ∈ DTCONSTR.TS (DTConMSA S X) →
      ∀ s, s ∈ S.carrier → t ∈ FreeSortAt S X s → t ∈ FUNCT_1.apply G.Sorts s := by
    refine DTCONSTR.sch_DTConstrInd (DTConMSA_nonempty hvoid X)
      (fun t => ∀ s, s ∈ S.carrier → t ∈ FreeSortAt S X s → t ∈ FUNCT_1.apply G.Sorts s) ?_ ?_
    · intro d hd s hs hFS
      obtain ⟨s', _, x, hx, rfl⟩ := (th7 hXms).1 hd hXne
      have hrt : FUNCT_1.apply (TREES_4.rootTree (TARSKI.pair x s')) (∅ : TarskiSet.{u}) = TARSKI.pair x s' :=
        (TREES_4.th3 _).2
      have hsEq : s' = s := by
        rcases (FreeSortAt_mem.mp hFS).2 with ⟨_, _, h1⟩ | ⟨o, ho, h1, _⟩
        · exact (pair_inj (hrt.symm.trans h1)).2
        · exfalso
          have hP : TARSKI.pair x s' ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
            (hrt.symm.trans h1) ▸ mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩
          have hU : TARSKI.pair x s' ∈ CARD_3.Union (coprod S.carrier X) :=
            (th6 hXms).2.2 hXne |>.2 ▸ hd
          have hI : TARSKI.pair x s' ∈ CARD_3.Union (coprod S.carrier X) ∩ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
            mem_binter_iff.mpr ⟨hU, hP⟩
          rw [th4 S X] at hI; exact not_mem_empty _ hI
      rw [hsEq] at hx ⊢
      have hFG : TREES_4.rootTree (TARSKI.pair x s) ∈ FUNCT_1.apply (FreeGen S X) s := by
        rw [FreeGen_apply hs]; exact (FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩
      exact hFGsubG.2 s hs _ hFG
    · intro nt ts _ hts hder ih s hs hFS
      have hntNT : nt ∈ LANG1.NonTerminals (DTConMSA S X) :=
        (LANG1.def3 (DTConMSA S X) nt).mpr ⟨(by
          have hrel := (LANG1.def1 (DTConMSA S X) nt (TREES_3.roots ts)).mp hder
          exact (mem_prod_iff.mp (REL_isRelationOf S X _ hrel)).1),
          TREES_3.roots ts,
          (TREES_3.def18 hts.1 (fun x hx => (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) x (hts.2 x hx))).1.1)).1,
          hder⟩
      have hntProd : nt ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) := (th6 hXms).1 _ hntNT
      obtain ⟨o, cs, ho, hcs, rfl⟩ := (ZFMISC_1.def2 _ _ nt).mp hntProd
      rw [mem_singleton_iff.mp hcs] at hder hFS ⊢
      have hdt : TREES_3.isDTreeYielding ts := fun x hx =>
        (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) x (hts.2 x hx))).1.1
      have hrt : FUNCT_1.apply (TREES_4.joinDTree (Sym S o) ts) (∅ : TarskiSet.{u}) = Sym S o :=
        (TREES_4.def4 hts.1 hdt).2.2.1
      have hResEq : MSUALG_1.theResultSortOf S o = s := by
        rcases (FreeSortAt_mem.mp hFS).2 with ⟨x, hx, h1⟩ | ⟨o', _, h1, hres⟩
        · exfalso
          have hU := Union_coprod_mem.mpr ⟨s, hs, x, hx, hrt.symm.trans h1⟩
          have hP : Sym S o ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
            mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩
          have hI := mem_binter_iff.mpr ⟨hU, hP⟩
          rw [th4 S X] at hI; exact not_mem_empty _ hI
        · have ⟨rfl, _⟩ := pair_inj (hrt.symm.trans h1)
          exact hres
      have htsArgsU0 : ts ∈ MSUALG_1.Args o U0 := (th10 hXms hXne ho hts).mp hder
      have ⟨htsDom, htsMem⟩ := (th9 ho hts).mp htsArgsU0
      -- Show ts ∈ Args o G
      have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
        (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
      have hcompFn := FUNCT_1.comp_isFunction hArOf.1.1 G.sorts_ms.1
      have hcompDom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) G.Sorts) =
          RELAT_1.dom (MSUALG_1.theArityOf S o) := by
        apply TARSKI.extensionality; intro k
        rw [FUNCT_1.th11 hArOf.1.1.2]
        exact ⟨fun h => h.1, fun hk => ⟨hk, G.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
      have htsArgsG : ts ∈ MSUALG_1.Args o G := by
        rw [MSUALG_1.Args_eq ho, CARD_3.def5 hcompFn ts]
        refine ⟨ts, hts.1.1, rfl, htsDom.trans hcompDom.symm, fun k hkc => ?_⟩
        have hka : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompDom ▸ hkc
        have hkt : k ∈ RELAT_1.dom ts := htsDom.symm ▸ hka
        have hknat : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hts.1 k hkt)
        have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
          hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hka, rfl⟩)
        rw [FUNCT_1.th12 hArOf.1.1.2 G.sorts_ms.1.2 hkc]
        exact ih _ ((FUNCT_1.def3 hts.1.1.2).mpr ⟨k, hkt, rfl⟩) _ hsk (htsMem k hknat hkt)
      -- Since G is a subalgebra of U0, Den(o, U0).ts = Den(o, G).ts ∈ Result(o, G) = G.Sorts.s
      have hDenEq : FUNCT_1.apply (MSUALG_1.Den o U0) ts = FUNCT_1.apply (MSUALG_1.Den o G) ts := by
        have hres : MSUALG_1.Den o G = RELAT_1.restrict (MSUALG_1.Den o U0) (MSUALG_1.Args o G) := by
          unfold MSUALG_1.Den
          rw [hGsub.2.2]
          exact MSUALG_2.def8 ho
        have hfnU0 := FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf (A := U0) ho)
        have hdomU0 : RELAT_1.dom (MSUALG_1.Den o U0) = MSUALG_1.Args o U0 :=
          (MSUALG_1.Den_isFunctionOf (A := U0) ho).2.1 (MSUALG_1.Result_nonEmpty hSne (FreeMSA_isNonEmpty hSne hvoid hXms hXne) ho)
        have htsDomRes : ts ∈ RELAT_1.dom (RELAT_1.restrict (MSUALG_1.Den o U0) (MSUALG_1.Args o G)) := by
          rw [RELAT_1.th61, hdomU0]; exact mem_binter_iff.mpr ⟨htsArgsU0, htsArgsG⟩
        rw [hres, FUNCT_1.th47 hfnU0.2 htsDomRes]
      have hGne : MSUALG_1.isNonEmpty G.toManySorted := by
        intro he
        obtain ⟨s0, hs0, hGs0⟩ := (FUNCT_1.def3 G.sorts_ms.1.2).mp he
        rw [G.sorts_ms.2] at hs0
        have hXs0Ne : FUNCT_1.apply X s0 ≠ (∅ : TarskiSet.{u}) := fun h0 =>
          hXne (h0 ▸ (FUNCT_1.def3 hXms.1.2).mpr ⟨s0, hXms.2.symm ▸ hs0, rfl⟩)
        obtain ⟨x0, hx0⟩ := nonempty_exists hXs0Ne
        have hFG0 : TREES_4.rootTree (TARSKI.pair x0 s0) ∈ FUNCT_1.apply (FreeGen S X) s0 := by
          rw [FreeGen_apply hs0]; exact (FreeGenAt_mem hvoid hXms hs0).mpr ⟨x0, hx0, rfl⟩
        exact not_mem_empty _ (hGs0 ▸ hFGsubG.2 s0 hs0 _ hFG0)
      have hValMem : FUNCT_1.apply (MSUALG_1.Den o G) ts ∈ MSUALG_1.Result o G :=
        FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hGne ho) htsArgsG
      rw [MSUALG_1.Result_eq hSne ho, hResEq] at hValMem
      rw [← hDenEq] at hValMem
      have hDenU0 : FUNCT_1.apply (MSUALG_1.Den o U0) ts = TREES_4.joinDTree (Sym S o) ts := by
        unfold MSUALG_1.Den; change FUNCT_1.apply (FUNCT_1.apply (FreeOper S X) o) ts = _
        rw [FreeOper_apply ho, DenOp_apply htsArgsU0]
      rwa [hDenU0] at hValMem
  have hSortsEq : G.Sorts = U0.Sorts := by
    apply ms_eq G.sorts_ms U0.sorts_ms
    intro s hs
    apply TARSKI.extensionality; intro t
    constructor
    · exact fun ht => hGsub.1.2 s hs t ht
    · intro ht
      change t ∈ FUNCT_1.apply (FreeSort S X) s at ht
      rw [FreeSort_apply hs] at ht
      exact hInd t (FreeSortAt_subset S X s t ht) s hs ht
  have hC : G.Charact = U0.Charact := by rw [hGsub.2.2, hSortsEq, MSUALG_2.th4 U0]
  exact msalg_eq hSortsEq hC

/-- MSAFREE:14: If X is non-empty, then `FreeGen(X)` is non-empty. -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    isNonEmptyMS (FreeGen S X) := by
  intro he
  obtain ⟨s, hs, hFGs⟩ := (FUNCT_1.def3 (FreeGen_isManySortedSet S X).1.2).mp he
  rw [(FreeGen_isManySortedSet S X).2] at hs
  rw [FreeGen_apply hs] at hFGs
  have hXsNe : FUNCT_1.apply X s ≠ (∅ : TarskiSet.{u}) := fun h0 =>
    hXne (h0 ▸ (FUNCT_1.def3 hXms.1.2).mpr ⟨s, hXms.2.symm ▸ hs, rfl⟩)
  obtain ⟨x, hx⟩ := nonempty_exists hXsNe
  exact not_mem_empty _ (hFGs ▸ (FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩)

/-- MSAFREE:15: `union rng FreeGen(X) = { root-tree t | t ∈ Terminals (DTConMSA X) }`. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    TARSKI.union (RELAT_1.rng (FreeGen S X)) =
      AXIOMS.sep (DTCONSTR.TS (DTConMSA S X)) (fun u =>
        ∃ t, t ∈ LANG1.Terminals (DTConMSA S X) ∧ u = TREES_4.rootTree t) := by
  have hFGms := FreeGen_isManySortedSet S X
  apply TARSKI.extensionality; intro u
  rw [TARSKI.def4, AXIOMS.sep_iff]
  constructor
  · rintro ⟨Y, huY, hYrng⟩
    obtain ⟨s, hs, rfl⟩ := (FUNCT_1.def3 hFGms.1.2).mp hYrng
    rw [hFGms.2] at hs
    rw [FreeGen_apply hs] at huY
    obtain ⟨x, hx, rfl⟩ := (FreeGenAt_mem hvoid hXms hs).mp huY
    have hterm := (th7 (t := ∅) hXms).2 s x hs hx
    exact ⟨(DTCONSTR.def1 (DTConMSA_nonempty hvoid X)).2.1 _ hterm, TARSKI.pair x s, hterm, rfl⟩
  · rintro ⟨_, t, hterm, rfl⟩
    obtain ⟨s, hs, x, hx, rfl⟩ := (th7 hXms).1 hterm hXne
    refine ⟨FreeGenAt S X s, (FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [← FreeGen_apply hs]
    exact (FUNCT_1.def3 hFGms.1.2).mpr ⟨s, hFGms.2.symm ▸ hs, rfl⟩

/-- MSAFREE:def 17: `Reverse(s, X) : FreeGen(s, X) → X.s` mapping `rootTree (pair x s)` to `x`. -/
noncomputable def ReverseAt (S : MSUALG_1.ManySortedSign.{u}) (X s : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc (FreeGenAt S X s) (fun t => XTUPLE_0.fst (FUNCT_1.apply t (∅ : TarskiSet.{u})))

theorem ReverseAt_apply {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X s x : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X)
    (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply X s) :
    FUNCT_1.apply (ReverseAt S X s) (TREES_4.rootTree (TARSKI.pair x s)) = x := by
  have ht : TREES_4.rootTree (TARSKI.pair x s) ∈ FreeGenAt S X s :=
    (FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩
  unfold ReverseAt
  rw [mkFunc_apply ht, (TREES_4.th3 _).2, (MCART_1.th7 _ _).1]

theorem ReverseAt_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X s : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hs : s ∈ S.carrier) :
    FUNCT_2.isFunctionOf (ReverseAt S X s) (FreeGenAt S X s) (FUNCT_1.apply X s) := by
  refine mkFunc_isFunctionOf fun t ht => ?_
  obtain ⟨x, hx, rfl⟩ := (FreeGenAt_mem hvoid hXms hs).mp ht
  rwa [(TREES_4.th3 _).2, (MCART_1.th7 _ _).1]

/-- MSAFREE:def 18: `Reverse(X)` is the S.carrier-indexed family `s ↦ Reverse(s, X)`. -/
noncomputable def Reverse (S : MSUALG_1.ManySortedSign.{u}) (X : TarskiSet.{u}) : TarskiSet.{u} :=
  mkFunc S.carrier (fun s => ReverseAt S X s)

theorem Reverse_apply {S : MSUALG_1.ManySortedSign.{u}} {X s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply (Reverse S X) s = ReverseAt S X s :=
  mkFunc_apply hs

theorem Reverse_isManySortedFunctionOf {S : MSUALG_1.ManySortedSign.{u}} (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) :
    PBOOLE.isManySortedFunctionOf S.carrier (FreeGen S X) X (Reverse S X) := by
  refine ⟨mkFunc_isManySortedSet S.carrier _, fun s hs => ?_⟩
  rw [Reverse_apply hs, FreeGen_apply hs]
  exact ReverseAt_isFunctionOf hvoid hXms hs

/-- MSAFREE:def 19: `pi(F, A, t) = (F.(t`2)).(root-tree t)` for terminal `t`. -/
noncomputable def piTerm (F t : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_1.apply F (XTUPLE_0.snd t)) (TREES_4.rootTree t)

/-- MSAFREE:def 20: `@(X, t) = t`1`, the OperSymbol of a non-terminal `t = [o, S.carrier]`. -/
noncomputable def operOfSym (t : TarskiSet.{u}) : TarskiSet.{u} :=
  XTUPLE_0.fst t

/-- MSAFREE:def 21: `pi(o, U0, p) = Den(o, U0).p`. -/
noncomputable def piOp {S : MSUALG_1.ManySortedSign.{u}} (o : TarskiSet.{u})
    (U0 : MSUALG_1.MSAlgebra S) (p : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (MSUALG_1.Den o U0) p

/-- MSAFREE:16: `FreeGen(X)` is a free GeneratorSet of `FreeMSA(X)`. -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    isFreeGeneratorSet (FreeMSA hSne hvoid hXms hXne) (FreeGen S X) := by
  let U0 := FreeMSA hSne hvoid hXms hXne
  intro U1 hU1ne F hF
  -- Union of U1.Sorts is non-empty
  let D := CARD_3.Union U1.Sorts
  have hDne : D ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨s0, hs0⟩ := nonempty_exists hSne
    have hU1s0 : FUNCT_1.apply U1.Sorts s0 ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hU1ne (h0 ▸ (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s0, U1.sorts_ms.2.symm ▸ hs0, rfl⟩)
    obtain ⟨y0, hy0⟩ := nonempty_exists hU1s0
    intro hDe
    have hm : y0 ∈ D := (TARSKI.def4 _ y0).mpr
      ⟨FUNCT_1.apply U1.Sorts s0, hy0, (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s0, U1.sorts_ms.2.symm ▸ hs0, rfl⟩⟩
    rw [hDe] at hm; exact not_mem_empty _ hm
  obtain ⟨d0, hd0⟩ := nonempty_exists hDne
  have hTermInD : ∀ t, t ∈ LANG1.Terminals (DTConMSA S X) → piTerm F t ∈ D := by
    intro t ht
    obtain ⟨s, hs, x, hx, rfl⟩ := (th7 hXms).1 ht hXne
    unfold piTerm; rw [(MCART_1.th7 _ _).2]
    have hFs := hF.2 s hs
    have hU1s : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hU1ne (h0 ▸ (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s, U1.sorts_ms.2.symm ▸ hs, rfl⟩)
    have hmemFG : TREES_4.rootTree (TARSKI.pair x s) ∈ FUNCT_1.apply (FreeGen S X) s := by
      rw [FreeGen_apply hs]; exact (FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩
    have hval := FUNCT_2.th5 hFs hU1s hmemFG
    exact (TARSKI.def4 _ _).mpr ⟨FUNCT_1.apply U1.Sorts s, hval,
      (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s, U1.sorts_ms.2.symm ▸ hs, rfl⟩⟩
  let NTermVal : TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} → TarskiSet.{u} :=
    fun nt _ vals =>
      if h : operOfSym nt ∈ S.carrier' ∧ vals ∈ MSUALG_1.Args (operOfSym nt) U1
      then piOp (operOfSym nt) U1 vals else d0
  have hNTermInD : ∀ nt rts vals, nt ∈ (DTConMSA S X).carrier →
      LANG1.symDerives (DTConMSA S X) nt rts → FINSEQ_1.isFinSequenceOf D vals →
      NTermVal nt rts vals ∈ D := by
    intro nt _ vals _ _ _
    dsimp only [NTermVal]
    by_cases h : operOfSym nt ∈ S.carrier' ∧ vals ∈ MSUALG_1.Args (operOfSym nt) U1
    · rw [dite_eq_left h]
      have hval : piOp (operOfSym nt) U1 vals ∈ MSUALG_1.Result (operOfSym nt) U1 :=
        FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf h.1) (MSUALG_1.Result_nonEmpty hSne hU1ne h.1) h.2
      rw [MSUALG_1.Result_eq hSne h.1] at hval
      exact (TARSKI.def4 _ _).mpr ⟨FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S (operOfSym nt)), hval,
        (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨_, U1.sorts_ms.2.symm ▸ MSUALG_1.theResultSortOf_mem hSne h.1, rfl⟩⟩
    · rw [dite_eq_right h]; exact hd0
  obtain ⟨h0, hh0Fn, hh0Term, hh0NTerm⟩ := DTCONSTR.sch_DTConstrIndDef (DTConMSA_nonempty hvoid X) hDne
    (piTerm F) hTermInD NTermVal hNTermInD
  have hh0fun := FUNCT_2.functionOf_isFunction hh0Fn
  have hh0dom : RELAT_1.dom h0 = DTCONSTR.TS (DTConMSA S X) := hh0Fn.2.1 hDne
  -- Key induction: for every t ∈ TS, if t ∈ FreeSort(X, s) then h0.t ∈ U1.Sorts.s
  have hSortPres : ∀ t, t ∈ DTCONSTR.TS (DTConMSA S X) →
      ∀ s, s ∈ S.carrier → t ∈ FreeSortAt S X s → FUNCT_1.apply h0 t ∈ FUNCT_1.apply U1.Sorts s := by
    refine DTCONSTR.sch_DTConstrInd (DTConMSA_nonempty hvoid X)
      (fun t => ∀ s, s ∈ S.carrier → t ∈ FreeSortAt S X s → FUNCT_1.apply h0 t ∈ FUNCT_1.apply U1.Sorts s) ?_ ?_
    · intro d hd s hs hFS
      obtain ⟨s', _, x, hx, rfl⟩ := (th7 hXms).1 hd hXne
      have hrt : FUNCT_1.apply (TREES_4.rootTree (TARSKI.pair x s')) (∅ : TarskiSet.{u}) = TARSKI.pair x s' :=
        (TREES_4.th3 _).2
      have hsEq : s' = s := by
        rcases (FreeSortAt_mem.mp hFS).2 with ⟨_, _, h1⟩ | ⟨o, ho, h1, _⟩
        · exact (pair_inj (hrt.symm.trans h1)).2
        · exfalso
          have hP : TARSKI.pair x s' ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
            (hrt.symm.trans h1) ▸ mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩
          have hU : TARSKI.pair x s' ∈ CARD_3.Union (coprod S.carrier X) := (th6 hXms).2.2 hXne |>.2 ▸ hd
          have hI := mem_binter_iff.mpr ⟨hU, hP⟩
          rw [th4 S X] at hI; exact not_mem_empty _ hI
      rw [hsEq] at hd hx ⊢
      rw [hh0Term _ hd]; unfold piTerm; rw [(MCART_1.th7 _ _).2]
      have hU1s : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) := fun h0e =>
        hU1ne (h0e ▸ (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s, U1.sorts_ms.2.symm ▸ hs, rfl⟩)
      exact FUNCT_2.th5 (hF.2 s hs) hU1s (by rw [FreeGen_apply hs]; exact (FreeGenAt_mem hvoid hXms hs).mpr ⟨x, hx, rfl⟩)
    · intro nt ts hntC hts hder ih s hs hFS
      have hdt : TREES_3.isDTreeYielding ts := fun x hx =>
        (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) x (hts.2 x hx))).1.1
      have hntNT : nt ∈ LANG1.NonTerminals (DTConMSA S X) :=
        (LANG1.def3 (DTConMSA S X) nt).mpr ⟨hntC, TREES_3.roots ts, (TREES_3.def18 hts.1 hdt).1, hder⟩
      obtain ⟨o, cs, ho, hcs, rfl⟩ := (ZFMISC_1.def2 _ _ nt).mp ((th6 hXms).1 _ hntNT)
      rw [mem_singleton_iff.mp hcs] at hntC hder hFS ⊢
      have hrt : FUNCT_1.apply (TREES_4.joinDTree (Sym S o) ts) (∅ : TarskiSet.{u}) = Sym S o :=
        (TREES_4.def4 hts.1 hdt).2.2.1
      have hResEq : MSUALG_1.theResultSortOf S o = s := by
        rcases (FreeSortAt_mem.mp hFS).2 with ⟨x, hx, h1⟩ | ⟨o', _, h1, hres⟩
        · exfalso
          have hU := Union_coprod_mem.mpr ⟨s, hs, x, hx, hrt.symm.trans h1⟩
          have hP : Sym S o ∈ ZFMISC_1.product S.carrier' (TARSKI.singleton S.carrier) :=
            mem_prod_iff.mpr ⟨ho, mem_singleton_iff.mpr rfl⟩
          have hI := mem_binter_iff.mpr ⟨hU, hP⟩
          rw [th4 S X] at hI; exact not_mem_empty _ hI
        · have ⟨rfl, _⟩ := pair_inj (hrt.symm.trans h1); exact hres
      have htsArgsU0 : ts ∈ MSUALG_1.Args o U0 := (th10 hXms hXne ho hts).mp hder
      have ⟨htsDom, htsMem⟩ := (th9 ho hts).mp htsArgsU0
      have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
        (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
      have hcompFn := FUNCT_1.comp_isFunction hArOf.1.1 U1.sorts_ms.1
      have hcompDom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) =
          RELAT_1.dom (MSUALG_1.theArityOf S o) := by
        apply TARSKI.extensionality; intro k
        rw [FUNCT_1.th11 hArOf.1.1.2]
        exact ⟨fun h => h.1, fun hk => ⟨hk, U1.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
      have htsCompDom : RELAT_1.dom (RELAT_1.comp ts h0) = RELAT_1.dom ts := by
        apply TARSKI.extensionality; intro k
        rw [FUNCT_1.th11 hts.1.1.2]
        exact ⟨fun h => h.1, fun hk => ⟨hk, hh0dom.symm ▸ hts.2 _ ((FUNCT_1.def3 hts.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
      have hvalsArgsU1 : RELAT_1.comp ts h0 ∈ MSUALG_1.Args o U1 := by
        rw [MSUALG_1.Args_eq ho, CARD_3.def5 hcompFn _]
        refine ⟨RELAT_1.comp ts h0, FUNCT_1.comp_isFunction hts.1.1 hh0fun, rfl,
          htsCompDom.trans (htsDom.trans hcompDom.symm), fun k hkc => ?_⟩
        have hka : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompDom ▸ hkc
        have hkt : k ∈ RELAT_1.dom ts := htsDom.symm ▸ hka
        have hknat : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hts.1 k hkt)
        have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
          hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hka, rfl⟩)
        rw [FUNCT_1.th12 hArOf.1.1.2 U1.sorts_ms.1.2 hkc,
            FUNCT_1.th12 hts.1.1.2 hh0fun.2 (htsCompDom.symm ▸ hkt)]
        exact ih _ ((FUNCT_1.def3 hts.1.1.2).mpr ⟨k, hkt, rfl⟩) _ hsk (htsMem k hknat hkt)
      change FUNCT_1.apply h0 (TREES_4.joinDTree (Sym S o) ts) ∈ FUNCT_1.apply U1.Sorts s
      rw [hh0NTerm (Sym S o) ts hntC hts hder]
      dsimp only [NTermVal]
      have hop : operOfSym (Sym S o) = o := (MCART_1.th7 o S.carrier).1
      rw [hop, dite_eq_left ⟨ho, hvalsArgsU1⟩]
      have hVal := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hU1ne ho) hvalsArgsU1
      rwa [MSUALG_1.Result_eq hSne ho, hResEq] at hVal
  -- Define h : U0.Sorts → U1.Sorts by h.s = h0 | FreeSort(X, s)
  let h := mkFunc S.carrier (fun s => RELAT_1.restrict h0 (FreeSortAt S X s))
  have hhMSF : PBOOLE.isManySortedFunctionOf S.carrier U0.Sorts U1.Sorts h := by
    refine ⟨mkFunc_isManySortedSet S.carrier _, fun s hs => ?_⟩
    change FUNCT_2.isFunctionOf (FUNCT_1.apply h s) (FUNCT_1.apply (FreeSort S X) s) (FUNCT_1.apply U1.Sorts s)
    rw [mkFunc_apply hs, FreeSort_apply hs]
    have hresFn := FUNCT_1.restrict_isFunction hh0fun (X := FreeSortAt S X s)
    have hresDom : RELAT_1.dom (RELAT_1.restrict h0 (FreeSortAt S X s)) = FreeSortAt S X s := by
      rw [RELAT_1.th61, hh0dom, XBOOLE_0.inter_comm]
      exact XBOOLE_1.th28 (FreeSortAt_subset S X s)
    refine FUNCT_2.functionOf_of hresFn hresDom fun y hy => ?_
    obtain ⟨t, htd, rfl⟩ := (FUNCT_1.def3 hresFn.2).mp hy
    have htFS : t ∈ FreeSortAt S X s := hresDom ▸ htd
    rw [FUNCT_1.th47 hh0fun.2 htd]
    exact hSortPres t (FreeSortAt_subset S X s t htFS) s hs htFS
  -- Check h is a homomorphism U0 → U1
  have hhHom : MSUALG_3.isHomomorphism U0 U1 h := by
    intro o ho hA1 x hx
    have hxOf := th8 ho hx
    have hder := (th10 hXms hXne ho hxOf).mpr hx
    have hresS := MSUALG_1.theResultSortOf_mem hSne ho
    have hdt : TREES_3.isDTreeYielding x := fun t ht =>
      (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (DTConMSA S X) t (hxOf.2 t ht))).1.1
    have hDenU0 : FUNCT_1.apply (MSUALG_1.Den o U0) x = TREES_4.joinDTree (Sym S o) x := by
      unfold MSUALG_1.Den; change FUNCT_1.apply (FUNCT_1.apply (FreeOper S X) o) x = _
      rw [FreeOper_apply ho, DenOp_apply hx]
    have hTreeFS : TREES_4.joinDTree (Sym S o) x ∈ FreeSortAt S X (MSUALG_1.theResultSortOf S o) :=
      FreeSortAt_mem.mpr ⟨(DTCONSTR.def1 (DTConMSA_nonempty hvoid X)).2.2.1 _ x (Sym_mem_carrier ho) hxOf hder,
        Or.inr ⟨o, ho, (TREES_4.def4 hxOf.1 hdt).2.2.1, rfl⟩⟩
    have hResDomH : TREES_4.joinDTree (Sym S o) x ∈ RELAT_1.dom (RELAT_1.restrict h0 (FreeSortAt S X (MSUALG_1.theResultSortOf S o))) := by
      rw [RELAT_1.th61, hh0dom]; exact mem_binter_iff.mpr ⟨FreeSortAt_subset S X _ _ hTreeFS, hTreeFS⟩
    have hA2 : MSUALG_1.Args o U1 ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hU1ne ho
    have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
    have ⟨hxDom, hxMem⟩ := (th9 ho hxOf).mp hx
    have hCfn := FUNCT_1.comp_isFunction hxOf.1.1 hh0fun
    have hCdom : RELAT_1.dom (RELAT_1.comp x h0) = RELAT_1.dom x := by
      apply TARSKI.extensionality; intro k
      rw [FUNCT_1.th11 hxOf.1.1.2]
      exact ⟨fun h => h.1, fun hk => ⟨hk, hh0dom.symm ▸ hxOf.2 _ ((FUNCT_1.def3 hxOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
    have hcompU1 := FUNCT_1.comp_isFunction hArOf.1.1 U1.sorts_ms.1
    have hcompU1dom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) =
        RELAT_1.dom (MSUALG_1.theArityOf S o) := by
      apply TARSKI.extensionality; intro k
      rw [FUNCT_1.th11 hArOf.1.1.2]
      exact ⟨fun h => h.1, fun hk => ⟨hk, U1.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
    have hSharpArgs : RELAT_1.comp x h0 ∈ MSUALG_1.Args o U1 := by
      rw [MSUALG_1.Args_eq ho, CARD_3.def5 hcompU1 _]
      refine ⟨RELAT_1.comp x h0, hCfn, rfl, hCdom.trans (hxDom.trans hcompU1dom.symm), fun k hkc => ?_⟩
      have hka : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompU1dom ▸ hkc
      have hkx : k ∈ RELAT_1.dom x := hxDom.symm ▸ hka
      have hknat : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hxOf.1 k hkx)
      have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hka, rfl⟩)
      rw [FUNCT_1.th12 hArOf.1.1.2 U1.sorts_ms.1.2 hkc,
          FUNCT_1.th12 hxOf.1.1.2 hh0fun.2 (hCdom.symm ▸ hkx)]
      have hxkm := hxMem k hknat hkx
      exact hSortPres _ (FreeSortAt_subset S X _ _ hxkm) _ hsk hxkm
    -- Show hashApp o h x = x * h0
    have hSharpEq : MSUALG_3.hashApp (S := S) o h x = RELAT_1.comp x h0 := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hhMSF hx hA1 hA2]
      have hSfn : FUNCT_1.isFunction (MSUALG_3.msApp (S := S) o h x) := (PBOOLE.msLambda_isManySortedSet _ _).1
      have hSdom : RELAT_1.dom (MSUALG_3.msApp (S := S) o h x) = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
        (PBOOLE.msLambda_isManySortedSet _ _).2
      apply FUNCT_1.th2 hSfn hCfn (hSdom.trans (hxDom.symm.trans hCdom.symm))
      intro k hk
      have hka : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hSdom ▸ hk
      have hkx : k ∈ RELAT_1.dom x := hxDom.symm ▸ hka
      have hknat : ORDINAL1.isNatural k := (ORDINAL1.def12 k).mpr (FINSEQ_1.dom_subset_NAT hxOf.1 k hkx)
      have hsk : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hka, rfl⟩)
      rw [MSUALG_3.def6 hka, FUNCT_1.th12 hxOf.1.1.2 hh0fun.2 (hCdom.symm ▸ hkx), mkFunc_apply hsk]
      have hxkm : FUNCT_1.apply x k ∈ FreeSortAt S X (FUNCT_1.apply (MSUALG_1.theArityOf S o) k) := hxMem k hknat hkx
      have hkdR : FUNCT_1.apply x k ∈ RELAT_1.dom (RELAT_1.restrict h0 (FreeSortAt S X (FUNCT_1.apply (MSUALG_1.theArityOf S o) k))) := by
        rw [RELAT_1.th61, hh0dom]; exact mem_binter_iff.mpr ⟨FreeSortAt_subset S X _ _ hxkm, hxkm⟩
      exact FUNCT_1.th47 hh0fun.2 hkdR
    rw [hDenU0, mkFunc_apply hresS, FUNCT_1.th47 hh0fun.2 hResDomH,
        hh0NTerm (Sym S o) x (Sym_mem_carrier ho) hxOf hder, hSharpEq]
    dsimp only [NTermVal]
    have hop : operOfSym (Sym S o) = o := (MCART_1.th7 o S.carrier).1
    rw [hop, dite_eq_left ⟨ho, hSharpArgs⟩]
    rfl
  -- Check h || FreeGen(X) = F
  have hhRestr : msRestrict S.carrier h (FreeGen S X) = F := by
    have hResMSF := msRestrict_isManySortedFunction (FreeGen_isMSSubset hSne hvoid hXms hXne) hhMSF
    apply ms_eq hResMSF.1 hF.1
    intro s hs
    rw [msRestrict_apply hs, mkFunc_apply hs, FreeGen_apply hs]
    have hFs := hF.2 s hs
    have hFfun := FUNCT_2.functionOf_isFunction hFs
    have hU1s : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) := fun h0e =>
      hU1ne (h0e ▸ (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s, U1.sorts_ms.2.symm ▸ hs, rfl⟩)
    have hFdom : RELAT_1.dom (FUNCT_1.apply F s) = FreeGenAt S X s := by
      have hd := hFs.2.1 hU1s; rwa [FreeGen_apply hs] at hd
    have hLfn := FUNCT_1.restrict_isFunction (FUNCT_1.restrict_isFunction hh0fun (X := FreeSortAt S X s)) (X := FreeGenAt S X s)
    have hLdom : RELAT_1.dom (RELAT_1.restrict (RELAT_1.restrict h0 (FreeSortAt S X s)) (FreeGenAt S X s)) =
        FreeGenAt S X s := by
      rw [RELAT_1.th61, RELAT_1.th61, hh0dom]
      have h1 : DTCONSTR.TS (DTConMSA S X) ∩ FreeSortAt S X s = FreeSortAt S X s := by
        rw [XBOOLE_0.inter_comm]; exact XBOOLE_1.th28 (FreeSortAt_subset S X s)
      rw [h1, XBOOLE_0.inter_comm]
      exact XBOOLE_1.th28 (FreeGenAt_subset S X s)
    apply FUNCT_1.th2 hLfn hFfun (hLdom.trans hFdom.symm)
    intro t ht
    have htFG : t ∈ FreeGenAt S X s := hLdom ▸ ht
    obtain ⟨x, hx, rfl⟩ := (FreeGenAt_mem hvoid hXms hs).mp htFG
    have hterm : TARSKI.pair x s ∈ LANG1.Terminals (DTConMSA S X) := (th7 (t := ∅) hXms).2 s x hs hx
    have htFS : TREES_4.rootTree (TARSKI.pair x s) ∈ FreeSortAt S X s := FreeGenAt_subset S X s _ htFG
    have htR1 : TREES_4.rootTree (TARSKI.pair x s) ∈ RELAT_1.dom (RELAT_1.restrict h0 (FreeSortAt S X s)) := by
      rw [RELAT_1.th61, hh0dom]; exact mem_binter_iff.mpr ⟨FreeSortAt_subset S X s _ htFS, htFS⟩
    rw [FUNCT_1.th47 (FUNCT_1.restrict_isFunction hh0fun (X := FreeSortAt S X s)).2 ht,
        FUNCT_1.th47 hh0fun.2 htR1, hh0Term _ hterm]
    unfold piTerm; rw [(MCART_1.th7 _ _).2]
  exact ⟨h, hhMSF, hhHom, hhRestr⟩

/-- MSAFREE:17: `FreeMSA(X)` is a free MSAlgebra over `S`. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : isNonEmptyMS X) :
    isFreeMSAlgebra hSne (FreeMSA hSne hvoid hXms hXne) :=
  ⟨FreeGen S X, FreeGen_isGeneratorSet hSne hvoid hXms hXne, th16 hSne hvoid hXms hXne⟩

/-- MSAFREE:18: For every non-empty MSAlgebra `U1` over `S`, there exist a free non-empty
    MSAlgebra `U0` and an epimorphism `F : U0 → U1`. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) :
    ∃ (U0 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}),
      isFreeMSAlgebra hSne U0 ∧ MSUALG_1.isNonEmpty U0.toManySorted ∧
      PBOOLE.isManySortedFunctionOf S.carrier U0.Sorts U1.Sorts F ∧
      MSUALG_3.isEpimorphism U0 U1 F := by
  let U0 := FreeMSA hSne hvoid U1.sorts_ms hU1ne
  have hFree : isFreeMSAlgebra hSne U0 := th17 hSne hvoid U1.sorts_ms hU1ne
  have hU0ne : MSUALG_1.isNonEmpty U0.toManySorted := FreeMSA_isNonEmpty hSne hvoid U1.sorts_ms hU1ne
  have hRevMSF := Reverse_isManySortedFunctionOf hvoid U1.sorts_ms
  obtain ⟨F, hFmsf, hFhom, hFrestr⟩ := th16 hSne hvoid U1.sorts_ms hU1ne U1 hU1ne (Reverse S U1.Sorts) hRevMSF
  have hFonto : MSUALG_3.isMSOnto S.carrier U1.Sorts F := by
    intro s hs
    apply TARSKI.extensionality; intro y
    have hFs := hFmsf.2 s hs
    have hFfun := FUNCT_2.functionOf_isFunction hFs
    have hU1s : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hU1ne (h0 ▸ (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s, U1.sorts_ms.2.symm ▸ hs, rfl⟩)
    constructor
    · intro hy
      obtain ⟨t, htd, rfl⟩ := (FUNCT_1.def3 hFfun.2).mp hy
      exact FUNCT_2.th5 hFs hU1s (hFs.2.1 hU1s ▸ htd)
    · intro hy
      have htFG : TREES_4.rootTree (TARSKI.pair y s) ∈ FreeGenAt S U1.Sorts s :=
        (FreeGenAt_mem hvoid U1.sorts_ms hs).mpr ⟨y, hy, rfl⟩
      have htFS : TREES_4.rootTree (TARSKI.pair y s) ∈ FUNCT_1.apply U0.Sorts s := by
        change _ ∈ FUNCT_1.apply (FreeSort S U1.Sorts) s
        rw [FreeSort_apply hs]; exact FreeGenAt_subset S U1.Sorts s _ htFG
      have hApp : FUNCT_1.apply (FUNCT_1.apply F s) (TREES_4.rootTree (TARSKI.pair y s)) = y := by
        have hEqs : FUNCT_1.apply (msRestrict S.carrier F (FreeGen S U1.Sorts)) s =
            FUNCT_1.apply (Reverse S U1.Sorts) s := congrArg (fun g => FUNCT_1.apply g s) hFrestr
        rw [msRestrict_apply hs, Reverse_apply hs, FreeGen_apply hs] at hEqs
        have htDomRes : TREES_4.rootTree (TARSKI.pair y s) ∈
            RELAT_1.dom (RELAT_1.restrict (FUNCT_1.apply F s) (FreeGenAt S U1.Sorts s)) := by
          rw [RELAT_1.th61, hFs.2.1 hU1s]; exact mem_binter_iff.mpr ⟨htFS, htFG⟩
        rw [← FUNCT_1.th47 hFfun.2 htDomRes, hEqs]
        exact ReverseAt_apply hvoid U1.sorts_ms hs hy
      exact (FUNCT_1.def3 hFfun.2).mpr ⟨TREES_4.rootTree (TARSKI.pair y s), (hFs.2.1 hU1s).symm ▸ htFS, hApp.symm⟩
  exact ⟨U0, F, hFree, hU0ne, hFmsf, ⟨hFhom, hFonto⟩⟩

/-- MSAFREE:19: For every non-empty MSAlgebra `U1` over `S`, there exist a free non-empty
    MSAlgebra `U0` and an epimorphism `F : U0 → U1` with `Image F = U1`. -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) :
    ∃ (U0 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u})
      (hFmsf : PBOOLE.isManySortedFunctionOf S.carrier U0.Sorts U1.Sorts F)
      (hFepi : MSUALG_3.isEpimorphism U0 U1 F)
      (hU0ne : MSUALG_1.isNonEmpty U0.toManySorted),
      isFreeMSAlgebra hSne U0 ∧
      MSUALG_3.Image U0 U1 F hSne hFmsf hFepi.1 hU0ne hU1ne = U1 := by
  obtain ⟨U0, F, hFree, hU0ne, hFmsf, hFepi⟩ := th18 hSne hvoid U1 hU1ne
  refine ⟨U0, F, hFmsf, hFepi, hU0ne, hFree, ?_⟩
  let Im := MSUALG_3.Image U0 U1 F hSne hFmsf hFepi.1 hU0ne hU1ne
  have hSub := MSUALG_3.Image_isMSSubAlgebra U0 U1 F hSne hFmsf hFepi.1 hU0ne hU1ne
  have hSorts : Im.Sorts = U1.Sorts := by
    apply ms_eq Im.sorts_ms U1.sorts_ms
    intro s hs
    change FUNCT_1.apply (MSUALG_3.imageSorts U0 F) s = FUNCT_1.apply U1.Sorts s
    rw [MSUALG_3.imageSorts_apply hs]
    have hFs := hFmsf.2 s hs
    have hFfun := FUNCT_2.functionOf_isFunction hFs
    have hU1s : FUNCT_1.apply U1.Sorts s ≠ (∅ : TarskiSet.{u}) := fun h0 =>
      hU1ne (h0 ▸ (FUNCT_1.def3 U1.sorts_ms.1.2).mpr ⟨s, U1.sorts_ms.2.symm ▸ hs, rfl⟩)
    have hImEq : RELAT_1.image (FUNCT_1.apply F s) (FUNCT_1.apply U0.Sorts s) = RELAT_1.rng (FUNCT_1.apply F s) := by
      rw [← hFs.2.1 hU1s]; exact RELAT_1.th113
    rw [hImEq]; exact hFepi.2 s hs
  have hC : Im.Charact = U1.Charact := by rw [hSub.2.2, hSorts, MSUALG_2.th4 U1]
  exact msalg_eq hSorts hC

end MSAFREE
