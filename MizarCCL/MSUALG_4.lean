module

public import MizarCCL.MSUALG_3
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_1
public import MizarCCL.MSAFREE
public import MizarCCL.EQREL_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.CARD_3
public import MizarCCL.PBOOLE
public import MizarCCL.RELSET_1

@[expose] public section

/-!
# MSUALG_4 — Congruences and Quotient Many-Sorted Algebras

1-to-1 Lean 4 formalization of Mizar `MSUALG_4` (Małgorzata Korolkiewicz, 1994).
- Section 1: Many-sorted relations, equivalences, congruences (`Def1`–`Def4`, `th1`).
- Section 2: Equivalence classes `Class(R, x)`, `Class R`, `R # x`, `QuotRes`, `QuotArgs`,
  `QuotCharact`, and `QuotMSAlg(U1, R)` (`Def5`–`Def14`, `th2`).
- Section 3: Natural homomorphism `MSNat_Hom(U1, R)` (`Def15`–`Def16`, `th3`),
  kernel congruence `MSCng(F)` (`Def17`–`Def18`), induced quotient homomorphism
  `MSHomQuot(F)` (`Def19`–`Def20`), and the First Isomorphism Theorem (`th4`–`th6`).
-/

namespace MSUALG_4

universe u

attribute [local instance] Classical.propDecidable

private theorem not_mem_empty (x : TarskiSet.{u}) : ¬(x ∈ (∅ : TarskiSet.{u})) :=
  (XBOOLE_0.empty_iff x).mp

private theorem nonempty_exists {A : TarskiSet.{u}} (hne : A ≠ (∅ : TarskiSet.{u})) : ∃ x, x ∈ A :=
  Classical.byContradiction fun h => hne (TARSKI.extensionality fun x =>
    ⟨fun hx => absurd ⟨x, hx⟩ h, fun hx => absurd hx (not_mem_empty x)⟩)

private theorem mem_prod_iff {A B x y : TarskiSet.{u}} :
    TARSKI.pair x y ∈ ZFMISC_1.product A B ↔ x ∈ A ∧ y ∈ B :=
  ZFMISC_1.th87

private theorem mkFunc_spec (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    FUNCT_1.isFunction (MSAFREE.mkFunc I F) ∧ RELAT_1.dom (MSAFREE.mkFunc I F) = I ∧
    ∀ i, i ∈ I → FUNCT_1.apply (MSAFREE.mkFunc I F) i = F i :=
  Classical.choose_spec (MSAFREE.mkFunc_exists I F)

private theorem mkFunc_isManySortedSet (I : TarskiSet.{u}) (F : TarskiSet.{u} → TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (MSAFREE.mkFunc I F) :=
  ⟨(mkFunc_spec I F).1, (mkFunc_spec I F).2.1⟩

private theorem mkFunc_apply {I : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    {i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (MSAFREE.mkFunc I F) i = F i :=
  (mkFunc_spec I F).2.2 i hi

private theorem mkFunc_isFunctionOf {A B : TarskiSet.{u}} {F : TarskiSet.{u} → TarskiSet.{u}}
    (hB : ∀ x, x ∈ A → F x ∈ B) :
    FUNCT_2.isFunctionOf (MSAFREE.mkFunc A F) A B := by
  have hs := mkFunc_spec A F
  refine FUNCT_2.functionOf_of hs.1 hs.2.1 fun y hy => ?_
  obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hs.1.2).mp hy
  rw [hs.2.1] at hxd; rw [hs.2.2 x hxd]
  exact hB x hxd

private theorem sorts_nonempty_at {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) {s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply A.Sorts s ≠ (∅ : TarskiSet.{u}) := fun h0 =>
  hAne (h0 ▸ (FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨s, A.sorts_ms.2.symm ▸ hs, rfl⟩)

/-! ## Section 1: Many-Sorted Relations, Equivalences, Congruences (Def1–Def4, Th1) -/

/-- MSUALG_4:def 1: `ManySortedRelation of A, B` over index set `I`. -/
def isManySortedRelationOf (I A B R : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSet I R ∧
  ∀ i, i ∈ I → RELSET_1.isRelationOf (FUNCT_1.apply R i) (FUNCT_1.apply A i) (FUNCT_1.apply B i)

/-- MSUALG_4:def 2: `MSEquivalence_Relation-like` on a ManySortedSet `A` over `I`. -/
def isMSEquivalenceRelationLike (I A R : TarskiSet.{u}) : Prop :=
  ∀ i, i ∈ I → EQREL_1.isEquivalenceRelation (FUNCT_1.apply A i) (FUNCT_1.apply R i)

/-- MSUALG_4:def 3: `MSEquivalence-like` on an MSAlgebra `U1` over `S`. -/
def isMSEquivalenceLike {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) : Prop :=
  isManySortedRelationOf S.carrier U1.Sorts U1.Sorts R ∧
  isMSEquivalenceRelationLike S.carrier U1.Sorts R

/-- MSUALG_4:1: For an MSEquivalence-like ManySortedRelation `R` of `U1` and `s ∈ S.carrier`,
    `R.s` is an Equivalence_Relation of `U1.Sorts.s`. -/
theorem th1 {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {R s : TarskiSet.{u}}
    (hR : isMSEquivalenceLike U1 R) (hs : s ∈ S.carrier) :
    EQREL_1.isEquivalenceRelation (FUNCT_1.apply U1.Sorts s) (FUNCT_1.apply R s) :=
  hR.2 s hs

/-- MSUALG_4:def 4: `MSCongruence-like` on an MSAlgebra `U1` over `S`. -/
def isMSCongruenceLike {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) : Prop :=
  ∀ o x y, o ∈ S.carrier' → x ∈ MSUALG_1.Args o U1 → y ∈ MSUALG_1.Args o U1 →
    (∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      TARSKI.pair (FUNCT_1.apply x n) (FUNCT_1.apply y n) ∈
        FUNCT_1.apply R (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) →
    TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o U1) x) (FUNCT_1.apply (MSUALG_1.Den o U1) y) ∈
      FUNCT_1.apply R (MSUALG_1.theResultSortOf S o)

/-- Mode `MSCongruence of U1`. -/
def isMSCongruence {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) : Prop :=
  isMSEquivalenceLike U1 R ∧ isMSCongruenceLike U1 R

/-! ## Section 2: Equivalence Classes and Quotient Algebra (Def5–Def14, Th2) -/

/-- MSUALG_4:def 5: `Class(R, x)` at sort `i`. -/
noncomputable def ClassAt (R i x : TarskiSet.{u}) : TarskiSet.{u} :=
  EQREL_1.Class (FUNCT_1.apply R i) x

/-- MSUALG_4:def 6: `Class R` is the S.carrier-indexed family `s ↦ Classes(U1.Sorts.s, R.s)`. -/
noncomputable def ClassMS {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc S.carrier (fun s => EQREL_1.Classes (FUNCT_1.apply U1.Sorts s) (FUNCT_1.apply R s))

theorem ClassMS_isManySortedSet {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    PBOOLE.isManySortedSet S.carrier (ClassMS U1 R) :=
  mkFunc_isManySortedSet S.carrier _

theorem ClassMS_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {R s : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    FUNCT_1.apply (ClassMS U1 R) s = EQREL_1.Classes (FUNCT_1.apply U1.Sorts s) (FUNCT_1.apply R s) :=
  mkFunc_apply hs

theorem ClassMS_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {R : TarskiSet.{u}}
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) (hR : isMSEquivalenceLike U1 R) :
    MSAFREE.isNonEmptyMS (ClassMS U1 R) := by
  intro he
  obtain ⟨s, hs, hCs⟩ := (FUNCT_1.def3 (ClassMS_isManySortedSet U1 R).1.2).mp he
  rw [(ClassMS_isManySortedSet U1 R).2] at hs
  rw [ClassMS_apply hs] at hCs
  obtain ⟨x, hx⟩ := nonempty_exists (sorts_nonempty_at hU1ne hs)
  have hmem : ClassAt R s x ∈ EQREL_1.Classes (FUNCT_1.apply U1.Sorts s) (FUNCT_1.apply R s) :=
    (EQREL_1.def3 (hR.2 s hs)).mpr ⟨x, hx, rfl⟩
  exact not_mem_empty _ (hCs ▸ hmem)

/-- MSUALG_4:def 7: `R # x` maps each `n ∈ dom(the_arity_of o)` to `Class(R, x.n)`. -/
noncomputable def RHash (S : MSUALG_1.ManySortedSign.{u}) (R o x : TarskiSet.{u}) : TarskiSet.{u} :=
  MSAFREE.mkFunc (RELAT_1.dom (MSUALG_1.theArityOf S o))
    (fun n => ClassAt R (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) (FUNCT_1.apply x n))

theorem RHash_apply {S : MSUALG_1.ManySortedSign.{u}} {R o x n : TarskiSet.{u}}
    (hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o)) :
    FUNCT_1.apply (RHash S R o x) n = ClassAt R (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) (FUNCT_1.apply x n) :=
  mkFunc_apply hn

theorem RHash_mem {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {R o x : TarskiSet.{u}}
    (hR : isMSEquivalenceLike U1 R) (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o U1) :
    RHash S R o x ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) (ClassMS U1 R)) := by
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hCcms := ClassMS_isManySortedSet U1 R
  have hcompFn := FUNCT_1.comp_isFunction hArOf.1.1 hCcms.1
  have hcompDom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (ClassMS U1 R)) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hCcms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have hcompU1 := FUNCT_1.comp_isFunction hArOf.1.1 U1.sorts_ms.1
  have hcompU1dom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, U1.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  obtain ⟨_, _, rfl, _, hxval⟩ := (CARD_3.def5 hcompU1 x).mp (MSUALG_1.Args_eq ho ▸ hx)
  rw [CARD_3.def5 hcompFn]
  refine ⟨RHash S R o x, (mkFunc_spec _ _).1, rfl, (mkFunc_spec _ _).2.1.trans hcompDom.symm, fun n hnc => ?_⟩
  have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompDom ▸ hnc
  have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
    hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
  have hxn : FUNCT_1.apply x n ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
    have hv := hxval n (hcompU1dom.symm ▸ hna)
    rwa [FUNCT_1.th12 hArOf.1.1.2 U1.sorts_ms.1.2 (hcompU1dom.symm ▸ hna)] at hv
  rw [RHash_apply hna, FUNCT_1.th12 hArOf.1.1.2 hCcms.1.2 hnc, ClassMS_apply hsn]
  exact (EQREL_1.def3 (hR.2 _ hsn)).mpr ⟨FUNCT_1.apply x n, hxn, rfl⟩

/-- MSUALG_4:def 8: `QuotRes(R, o)` mapping `x ∈ Result(o, A)` to `Class(R, x)`. -/
noncomputable def QuotResAt {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R o : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc (MSUALG_1.Result o A) (fun x => ClassAt R (MSUALG_1.theResultSortOf S o) x)

theorem QuotResAt_apply {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R o x : TarskiSet.{u}}
    (hx : x ∈ MSUALG_1.Result o A) :
    FUNCT_1.apply (QuotResAt A R o) x = ClassAt R (MSUALG_1.theResultSortOf S o) x :=
  mkFunc_apply hx

theorem QuotResAt_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {R o : TarskiSet.{u}}
    (hR : isMSEquivalenceLike A R) (ho : o ∈ S.carrier') :
    FUNCT_2.isFunctionOf (QuotResAt A R o)
      (MSUALG_1.Result o A)
      (FUNCT_1.apply (RELAT_1.comp S.ResultSort (ClassMS A R)) o) := by
  have hCcms := ClassMS_isManySortedSet A R
  have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  have hResDom : RELAT_1.dom (RELAT_1.comp S.ResultSort (ClassMS A R)) = S.carrier' := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hrfun.2, S.resultSort_fn.2.1 hSne]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hCcms.2.symm ▸ MSUALG_1.theResultSortOf_mem hSne hk⟩⟩
  have hrs := MSUALG_1.theResultSortOf_mem hSne ho
  rw [FUNCT_1.th12 hrfun.2 hCcms.1.2 (hResDom.symm ▸ ho)]
  change FUNCT_2.isFunctionOf (QuotResAt A R o) (MSUALG_1.Result o A)
    (FUNCT_1.apply (ClassMS A R) (MSUALG_1.theResultSortOf S o))
  rw [ClassMS_apply hrs]
  refine mkFunc_isFunctionOf fun x hx => ?_
  rw [MSUALG_1.Result_eq hSne ho] at hx
  exact (EQREL_1.def3 (hR.2 _ hrs)).mpr ⟨x, hx, rfl⟩

/-- MSUALG_4:def 9: `QuotArgs(R, o)` mapping `x ∈ Args(o, A)` to `R # x`. -/
noncomputable def QuotArgsAt {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R o : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc (MSUALG_1.Args o A) (fun x => RHash S R o x)

theorem QuotArgsAt_apply {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R o x : TarskiSet.{u}}
    (hx : x ∈ MSUALG_1.Args o A) :
    FUNCT_1.apply (QuotArgsAt A R o) x = RHash S R o x :=
  mkFunc_apply hx

theorem QuotArgsAt_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    {A : MSUALG_1.MSAlgebra S} {R o : TarskiSet.{u}}
    (hR : isMSEquivalenceLike A R) (ho : o ∈ S.carrier') :
    FUNCT_2.isFunctionOf (QuotArgsAt A R o)
      (MSUALG_1.Args o A)
      (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (ClassMS A R))) o) := by
  rw [MSAFREE.th1 S.arity_fn ho rfl]
  exact mkFunc_isFunctionOf fun x hx => RHash_mem hR ho hx

/-- MSUALG_4:def 10: `QuotRes R` is the S.carrier'-indexed family `o ↦ QuotRes(R, o)`. -/
noncomputable def QuotRes {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc S.carrier' (fun o => QuotResAt A R o)

/-- MSUALG_4:def 11: `QuotArgs R` is the S.carrier'-indexed family `o ↦ QuotArgs(R, o)`. -/
noncomputable def QuotArgs {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc S.carrier' (fun o => QuotArgsAt A R o)

/-- MSUALG_4:2: Every `x ∈ ((Class R)# * S.Arity).o` is of the form `R # a` for some `a ∈ Args(o, A)`. -/
theorem th2 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R o x : TarskiSet.{u}}
    (hR : isMSEquivalenceLike A R) (ho : o ∈ S.carrier')
    (hx : x ∈ FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (ClassMS A R))) o) :
    ∃ a, a ∈ MSUALG_1.Args o A ∧ x = RHash S R o a := by
  rw [MSAFREE.th1 S.arity_fn ho rfl] at hx
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hCcms := ClassMS_isManySortedSet A R
  have hcompFn := FUNCT_1.comp_isFunction hArOf.1.1 hCcms.1
  have hcompDom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) (ClassMS A R)) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hCcms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  obtain ⟨_, hxfn, rfl, hxdom, hxval⟩ := (CARD_3.def5 hcompFn x).mp hx
  have hpick : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      ∃ y, y ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ∧
        FUNCT_1.apply x n = ClassAt R (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) y := by
    intro n hna
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
    have hmem := hxval n (hcompDom.symm ▸ hna)
    rw [FUNCT_1.th12 hArOf.1.1.2 hCcms.1.2 (hcompDom.symm ▸ hna), ClassMS_apply hsn] at hmem
    exact (EQREL_1.def3 (hR.2 _ hsn)).mp hmem
  let aF : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) then Classical.choose (hpick n hn) else ∅
  let a := MSAFREE.mkFunc (RELAT_1.dom (MSUALG_1.theArityOf S o)) aF
  have haSpec := mkFunc_spec (RELAT_1.dom (MSUALG_1.theArityOf S o)) aF
  have hcompA := FUNCT_1.comp_isFunction hArOf.1.1 A.sorts_ms.1
  have hcompAdom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, A.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have haMem : a ∈ MSUALG_1.Args o A := by
    rw [MSUALG_1.Args_eq ho, CARD_3.def5 hcompA]
    refine ⟨a, haSpec.1, rfl, haSpec.2.1.trans hcompAdom.symm, fun n hnc => ?_⟩
    have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompAdom ▸ hnc
    rw [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 hnc, haSpec.2.2 n hna]
    dsimp only [aF]; rw [dite_eq_left hna]
    exact (Classical.choose_spec (hpick n hna)).1
  have hxEq : x = RHash S R o a := by
    apply FUNCT_1.th2 hxfn (mkFunc_spec _ _).1 (hxdom.trans (hcompDom.trans (mkFunc_spec _ _).2.1.symm))
    intro n hn
    have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hcompDom ▸ (hxdom ▸ hn)
    rw [mkFunc_apply hna, haSpec.2.2 n hna]
    dsimp only [aF]; rw [dite_eq_left hna]
    exact (Classical.choose_spec (hpick n hna)).2
  exact ⟨a, haMem, hxEq⟩

/-- MSUALG_4:def 12: Quotient operation `QuotCharact(R, o)` on `((Class R)# * S.Arity).o`. -/
noncomputable def QuotCharactAt {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R o : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc
    (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (ClassMS A R))) o)
    (fun x =>
      if h : ∃ a, a ∈ MSUALG_1.Args o A ∧ x = RHash S R o a
      then ClassAt R (MSUALG_1.theResultSortOf S o) (FUNCT_1.apply (MSUALG_1.Den o A) (Classical.choose h))
      else ∅)

theorem QuotCharactAt_apply {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {R o a : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hR : isMSCongruence A R)
    (ho : o ∈ S.carrier') (ha : a ∈ MSUALG_1.Args o A) :
    FUNCT_1.apply (QuotCharactAt A R o) (RHash S R o a) =
      ClassAt R (MSUALG_1.theResultSortOf S o) (FUNCT_1.apply (MSUALG_1.Den o A) a) := by
  have hxMem : RHash S R o a ∈
      FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (ClassMS A R))) o := by
    rw [MSAFREE.th1 S.arity_fn ho rfl]; exact RHash_mem hR.1 ho ha
  have hex : ∃ a', a' ∈ MSUALG_1.Args o A ∧ RHash S R o a = RHash S R o a' := ⟨a, ha, rfl⟩
  unfold QuotCharactAt
  rw [mkFunc_apply hxMem, dite_eq_left hex]
  obtain ⟨ha', hEq⟩ := Classical.choose_spec hex
  have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hcompA := FUNCT_1.comp_isFunction hArOf.1.1 A.sorts_ms.1
  have hcompAdom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hArOf.1.1.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, A.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have ha'prod : Classical.choose hex ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) := by
    rw [← MSUALG_1.Args_eq ho]; exact ha'
  obtain ⟨g', _, hgeq, _, ha'val⟩ := (CARD_3.def5 hcompA (Classical.choose hex)).mp ha'prod
  have hrel : TARSKI.pair (FUNCT_1.apply (MSUALG_1.Den o A) (Classical.choose hex))
      (FUNCT_1.apply (MSUALG_1.Den o A) a) ∈ FUNCT_1.apply R (MSUALG_1.theResultSortOf S o) := by
    refine hR.2 o _ a ho ha' ha fun n hna => ?_
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
    have ha'n : FUNCT_1.apply (Classical.choose hex) n ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
      have hv := ha'val n (hcompAdom.symm ▸ hna)
      rw [← hgeq] at hv
      rwa [FUNCT_1.th12 hArOf.1.1.2 A.sorts_ms.1.2 (hcompAdom.symm ▸ hna)] at hv
    have hCn : ClassAt R (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) (FUNCT_1.apply a n) =
        ClassAt R (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) (FUNCT_1.apply (Classical.choose hex) n) := by
      have h := congrArg (fun g => FUNCT_1.apply g n) hEq
      rwa [RHash_apply hna, RHash_apply hna] at h
    exact (EQREL_1.th35 (hR.1.2 _ hsn) ha'n).mpr hCn.symm
  have hrs := MSUALG_1.theResultSortOf_mem hSne ho
  have hDenA' : FUNCT_1.apply (MSUALG_1.Den o A) (Classical.choose hex) ∈
      FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
    have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hAne ho) ha'
    rwa [MSUALG_1.Result_eq hSne ho] at hv
  exact (EQREL_1.th35 (hR.1.2 _ hrs) hDenA').mp hrel

theorem QuotCharactAt_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {R o : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hR : isMSCongruence A R) (ho : o ∈ S.carrier') :
    FUNCT_2.isFunctionOf (QuotCharactAt A R o)
      (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (ClassMS A R))) o)
      (FUNCT_1.apply (RELAT_1.comp S.ResultSort (ClassMS A R)) o) := by
  have hCcms := ClassMS_isManySortedSet A R
  have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  have hResDom : RELAT_1.dom (RELAT_1.comp S.ResultSort (ClassMS A R)) = S.carrier' := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 hrfun.2, S.resultSort_fn.2.1 hSne]
    exact ⟨fun h => h.1, fun hk => ⟨hk, hCcms.2.symm ▸ MSUALG_1.theResultSortOf_mem hSne hk⟩⟩
  have hrs := MSUALG_1.theResultSortOf_mem hSne ho
  rw [FUNCT_1.th12 hrfun.2 hCcms.1.2 (hResDom.symm ▸ ho)]
  change FUNCT_2.isFunctionOf (QuotCharactAt A R o) _ (FUNCT_1.apply (ClassMS A R) (MSUALG_1.theResultSortOf S o))
  rw [ClassMS_apply hrs]
  refine mkFunc_isFunctionOf fun x hx => ?_
  have hex := th2 hR.1 ho hx
  rw [dite_eq_left hex]
  have ha' := (Classical.choose_spec hex).1
  have hDen : FUNCT_1.apply (MSUALG_1.Den o A) (Classical.choose hex) ∈
      FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
    have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hAne ho) ha'
    rwa [MSUALG_1.Result_eq hSne ho] at hv
  exact (EQREL_1.def3 (hR.1.2 _ hrs)).mpr ⟨_, hDen, rfl⟩

/-- MSUALG_4:def 13: `QuotCharact R` is the S.carrier'-indexed family `o ↦ QuotCharact(R, o)`. -/
noncomputable def QuotCharact {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc S.carrier' (fun o => QuotCharactAt A R o)

theorem QuotCharact_apply {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R o : TarskiSet.{u}}
    (ho : o ∈ S.carrier') :
    FUNCT_1.apply (QuotCharact A R) o = QuotCharactAt A R o :=
  mkFunc_apply ho

theorem QuotCharact_isManySortedFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} {R : TarskiSet.{u}}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hR : isMSCongruence A R) :
    PBOOLE.isManySortedFunctionOf S.carrier'
      (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (ClassMS A R)))
      (RELAT_1.comp S.ResultSort (ClassMS A R))
      (QuotCharact A R) := by
  refine ⟨mkFunc_isManySortedSet S.carrier' _, fun o ho => ?_⟩
  rw [QuotCharact_apply ho]
  exact QuotCharactAt_isFunctionOf hSne hAne hR ho

/-- MSUALG_4:def 14: The quotient many-sorted algebra `QuotMSAlg(U1, R)`. -/
noncomputable def QuotMSAlg {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (R : TarskiSet.{u}) (hR : isMSCongruence U1 R) : MSUALG_1.MSAlgebra S where
  Sorts := ClassMS U1 R
  sorts_ms := ClassMS_isManySortedSet U1 R
  Charact := QuotCharact U1 R
  charact_msf := QuotCharact_isManySortedFunctionOf hSne hU1ne hR

theorem QuotMSAlg_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (U1 : MSUALG_1.MSAlgebra S) (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    (R : TarskiSet.{u}) (hR : isMSCongruence U1 R) :
    MSUALG_1.isNonEmpty (QuotMSAlg hSne U1 hU1ne R hR).toManySorted :=
  ClassMS_nonEmpty hU1ne hR.1

/-! ## Section 3: Natural Homomorphism, Kernel Congruence, First Isomorphism Theorem (Def15–Def20, Th3–Th6) -/

/-- MSUALG_4:def 15: `MSNat_Hom(U1, R, s) : U1.Sorts.s → (Class R).s` sending `x ↦ Class(R, x)`. -/
noncomputable def MSNatHomAt {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (R s : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc (FUNCT_1.apply U1.Sorts s) (fun x => ClassAt R s x)

theorem MSNatHomAt_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {R s x : TarskiSet.{u}}
    (hx : x ∈ FUNCT_1.apply U1.Sorts s) :
    FUNCT_1.apply (MSNatHomAt U1 R s) x = ClassAt R s x :=
  mkFunc_apply hx

theorem MSNatHomAt_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {R s : TarskiSet.{u}}
    (hR : isMSEquivalenceLike U1 R) (hs : s ∈ S.carrier) :
    FUNCT_2.isFunctionOf (MSNatHomAt U1 R s) (FUNCT_1.apply U1.Sorts s) (FUNCT_1.apply (ClassMS U1 R) s) := by
  rw [ClassMS_apply hs]
  exact mkFunc_isFunctionOf fun x hx => (EQREL_1.def3 (hR.2 s hs)).mpr ⟨x, hx, rfl⟩

/-- MSUALG_4:def 16: `MSNat_Hom(U1, R)` is the S.carrier-indexed family `s ↦ MSNat_Hom(U1, R, s)`. -/
noncomputable def MSNatHom {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (R : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc S.carrier (fun s => MSNatHomAt U1 R s)

theorem MSNatHom_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {R s : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    FUNCT_1.apply (MSNatHom U1 R) s = MSNatHomAt U1 R s :=
  mkFunc_apply hs

theorem MSNatHom_isManySortedFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    {R : TarskiSet.{u}} (hR : isMSCongruence U1 R) :
    PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts (QuotMSAlg hSne U1 hU1ne R hR).Sorts (MSNatHom U1 R) := by
  refine ⟨mkFunc_isManySortedSet S.carrier _, fun s hs => ?_⟩
  rw [MSNatHom_apply hs]
  exact MSNatHomAt_isFunctionOf hR.1 hs

/-- MSUALG_4:3: `MSNat_Hom(U1, R)` is an epimorphism `U1 → QuotMSAlg(U1, R)`. -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 : MSUALG_1.MSAlgebra S} (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted)
    {R : TarskiSet.{u}} (hR : isMSCongruence U1 R) :
    MSUALG_3.isEpimorphism U1 (QuotMSAlg hSne U1 hU1ne R hR) (MSNatHom U1 R) := by
  let Q := QuotMSAlg hSne U1 hU1ne R hR
  have hQne := QuotMSAlg_isNonEmpty hSne U1 hU1ne R hR
  have hNatMSF := MSNatHom_isManySortedFunctionOf hSne hU1ne hR
  constructor
  · intro o ho hA1 x hx
    have hrs := MSUALG_1.theResultSortOf_mem hSne ho
    have hA2 := MSUALG_1.Args_nonEmpty hQne ho
    have hDenU1 : FUNCT_1.apply (MSUALG_1.Den o U1) x ∈ FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hU1ne ho) hx
      rwa [MSUALG_1.Result_eq hSne ho] at hv
    -- Show hashApp o (MSNatHom U1 R) x = RHash S R o x
    have hHashEq : MSUALG_3.hashApp (S := S) o (MSNatHom U1 R) x = RHash S R o x := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hNatMSF hx hA1 hA2]
      have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
        (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
      have hcompU1 := FUNCT_1.comp_isFunction hArOf.1.1 U1.sorts_ms.1
      have hcompU1dom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) =
          RELAT_1.dom (MSUALG_1.theArityOf S o) := by
        apply TARSKI.extensionality; intro k
        rw [FUNCT_1.th11 hArOf.1.1.2]
        exact ⟨fun h => h.1, fun hk => ⟨hk, U1.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
      obtain ⟨_, _, rfl, _, hxval⟩ := (CARD_3.def5 hcompU1 x).mp (MSUALG_1.Args_eq ho ▸ hx)
      have hSfn : FUNCT_1.isFunction (MSUALG_3.msApp (S := S) o (MSNatHom U1 R) x) := (PBOOLE.msLambda_isManySortedSet _ _).1
      have hSdom : RELAT_1.dom (MSUALG_3.msApp (S := S) o (MSNatHom U1 R) x) =
          RELAT_1.dom (MSUALG_1.theArityOf S o) :=
        (PBOOLE.msLambda_isManySortedSet _ _).2
      apply FUNCT_1.th2 hSfn (mkFunc_spec _ _).1 (hSdom.trans (mkFunc_spec _ _).2.1.symm)
      intro n hn
      have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hSdom ▸ hn
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
      have hxn : FUNCT_1.apply x n ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
        have hv := hxval n (hcompU1dom.symm ▸ hna)
        rwa [FUNCT_1.th12 hArOf.1.1.2 U1.sorts_ms.1.2 (hcompU1dom.symm ▸ hna)] at hv
      rw [MSUALG_3.def6 hna, MSNatHom_apply hsn, MSNatHomAt_apply hxn, mkFunc_apply hna]
    rw [MSNatHom_apply hrs, MSNatHomAt_apply hDenU1, hHashEq]
    change ClassAt R (MSUALG_1.theResultSortOf S o) (FUNCT_1.apply (MSUALG_1.Den o U1) x) =
      FUNCT_1.apply (FUNCT_1.apply (QuotCharact U1 R) o) (RHash S R o x)
    rw [QuotCharact_apply ho, QuotCharactAt_apply hSne hU1ne hR ho hx]
  · intro s hs
    have hFn := hNatMSF.2 s hs
    have hfun := FUNCT_2.functionOf_isFunction hFn
    have hQs := sorts_nonempty_at hQne hs
    apply TARSKI.extensionality; intro y
    constructor
    · intro hy
      obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hfun.2).mp hy
      exact FUNCT_2.th5 hFn hQs (hFn.2.1 hQs ▸ hxd)
    · intro hy
      change y ∈ FUNCT_1.apply (ClassMS U1 R) s at hy
      rw [ClassMS_apply hs] at hy
      obtain ⟨x, hx, rfl⟩ := (EQREL_1.def3 (hR.1.2 s hs)).mp hy
      refine (FUNCT_1.def3 hfun.2).mpr ⟨x, (hFn.2.1 hQs).symm ▸ hx, ?_⟩
      rw [MSNatHom_apply hs, MSNatHomAt_apply hx]; rfl

/-- MSUALG_4:def 17: Kernel equivalence relation `MSCng(F, s)` on `U1.Sorts.s`. -/
noncomputable def MSCngAt {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (F s : TarskiSet.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.product (FUNCT_1.apply U1.Sorts s) (FUNCT_1.apply U1.Sorts s))
    (fun z => ∃ x y, z = TARSKI.pair x y ∧
      FUNCT_1.apply (FUNCT_1.apply F s) x = FUNCT_1.apply (FUNCT_1.apply F s) y)

theorem MSCngAt_mem {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {F s x y : TarskiSet.{u}} :
    TARSKI.pair x y ∈ MSCngAt U1 F s ↔
      x ∈ FUNCT_1.apply U1.Sorts s ∧ y ∈ FUNCT_1.apply U1.Sorts s ∧
      FUNCT_1.apply (FUNCT_1.apply F s) x = FUNCT_1.apply (FUNCT_1.apply F s) y := by
  unfold MSCngAt; rw [AXIOMS.sep_iff, mem_prod_iff]
  constructor
  · rintro ⟨⟨hx, hy⟩, x', y', heq, hfeq⟩
    have ⟨rfl, rfl⟩ := XTUPLE_0.th1 heq
    exact ⟨hx, hy, hfeq⟩
  · rintro ⟨hx, hy, hfeq⟩
    exact ⟨⟨hx, hy⟩, x, y, rfl, hfeq⟩

theorem MSCngAt_isEquivalenceRelation {S : MSUALG_1.ManySortedSign.{u}}
    (U1 : MSUALG_1.MSAlgebra S) (F s : TarskiSet.{u}) :
    EQREL_1.isEquivalenceRelation (FUNCT_1.apply U1.Sorts s) (MSCngAt U1 F s) := by
  have hrel : RELSET_1.isRelationOf (MSCngAt U1 F s) (FUNCT_1.apply U1.Sorts s) (FUNCT_1.apply U1.Sorts s) :=
    fun _ hz => ((AXIOMS.sep_iff _ _ _).mp hz).1
  refine ⟨hrel, ?_, ?_, ?_⟩
  · apply TARSKI.extensionality; intro x
    constructor
    · intro hx
      obtain ⟨y, hxy⟩ := (RELAT_1.dom_iff _ _).mp hx
      exact (MSCngAt_mem.mp hxy).1
    · intro hx
      exact (RELAT_1.dom_iff _ _).mpr ⟨x, MSCngAt_mem.mpr ⟨hx, hx, rfl⟩⟩
  · intro x y _ _ hxy
    have ⟨hx, hy, hfeq⟩ := MSCngAt_mem.mp hxy
    exact MSCngAt_mem.mpr ⟨hy, hx, hfeq.symm⟩
  · intro x y z _ _ _ hxy hyz
    have ⟨hx, _, h1⟩ := MSCngAt_mem.mp hxy
    have ⟨_, hz, h2⟩ := MSCngAt_mem.mp hyz
    exact MSCngAt_mem.mpr ⟨hx, hz, h1.trans h2⟩

/-- MSUALG_4:def 18: Kernel congruence `MSCng(F)` of a homomorphism `F : U1 → U2`. -/
noncomputable def MSCng {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc S.carrier (fun s => MSCngAt U1 F s)

theorem MSCng_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {F s : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    FUNCT_1.apply (MSCng U1 F) s = MSCngAt U1 F s :=
  mkFunc_apply hs

theorem MSCng_isMSCongruence {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S}
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    {F : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hFhom : MSUALG_3.isHomomorphism U1 U2 F) :
    isMSCongruence U1 (MSCng U1 F) := by
  refine ⟨⟨⟨mkFunc_isManySortedSet S.carrier _, fun s hs => ?_⟩, fun s hs => ?_⟩, ?_⟩
  · rw [MSCng_apply hs]; exact (MSCngAt_isEquivalenceRelation U1 F s).1
  · rw [MSCng_apply hs]; exact MSCngAt_isEquivalenceRelation U1 F s
  · intro o x y ho hx hy hxy
    have hrs := MSUALG_1.theResultSortOf_mem hSne ho
    have hA1 := MSUALG_1.Args_nonEmpty hU1ne ho
    have hA2 := MSUALG_1.Args_nonEmpty hU2ne ho
    rw [MSCng_apply hrs]
    have hDx : FUNCT_1.apply (MSUALG_1.Den o U1) x ∈ FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hU1ne ho) hx
      rwa [MSUALG_1.Result_eq hSne ho] at hv
    have hDy : FUNCT_1.apply (MSUALG_1.Den o U1) y ∈ FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hU1ne ho) hy
      rwa [MSUALG_1.Result_eq hSne ho] at hv
    have hHashEq : MSUALG_3.hashApp (S := S) o F x = MSUALG_3.hashApp (S := S) o F y := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hF hx hA1 hA2,
          MSUALG_3.hashApp_eq_msApp hSne ho hF hy hA1 hA2]
      have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
        (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
      have hSfn1 : FUNCT_1.isFunction (MSUALG_3.msApp (S := S) o F x) := (PBOOLE.msLambda_isManySortedSet _ _).1
      have hSdom1 : RELAT_1.dom (MSUALG_3.msApp (S := S) o F x) = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
        (PBOOLE.msLambda_isManySortedSet _ _).2
      have hSdom2 : RELAT_1.dom (MSUALG_3.msApp (S := S) o F y) = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
        (PBOOLE.msLambda_isManySortedSet _ _).2
      apply FUNCT_1.th2 hSfn1 (PBOOLE.msLambda_isManySortedSet _ _).1 (hSdom1.trans hSdom2.symm)
      intro n hn
      have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hSdom1 ▸ hn
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
      have hpair := hxy n hna
      rw [MSCng_apply hsn] at hpair
      rw [MSUALG_3.def6 hna, PBOOLE.msLambda_apply _ hna]
      exact (MSCngAt_mem.mp hpair).2.2
    refine MSCngAt_mem.mpr ⟨hDx, hDy, ?_⟩
    rw [hFhom o ho hA1 x hx, hFhom o ho hA1 y hy, hHashEq]

/-- MSUALG_4:def 19: `MSHomQuot(F, s) : (Class (MSCng F)).s → U2.Sorts.s` sending `Class(MSCng F, x) ↦ (F.s).x`. -/
noncomputable def MSHomQuotAt {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (F s : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc (FUNCT_1.apply (ClassMS U1 (MSCng U1 F)) s)
    (fun c =>
      if h : ∃ x, x ∈ FUNCT_1.apply U1.Sorts s ∧ c = ClassAt (MSCng U1 F) s x
      then FUNCT_1.apply (FUNCT_1.apply F s) (Classical.choose h) else ∅)

theorem MSHomQuotAt_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {F s x : TarskiSet.{u}}
    (hs : s ∈ S.carrier) (hx : x ∈ FUNCT_1.apply U1.Sorts s) :
    FUNCT_1.apply (MSHomQuotAt U1 F s) (ClassAt (MSCng U1 F) s x) = FUNCT_1.apply (FUNCT_1.apply F s) x := by
  have hEqRel := MSCngAt_isEquivalenceRelation U1 F s
  have hcMem : ClassAt (MSCng U1 F) s x ∈ FUNCT_1.apply (ClassMS U1 (MSCng U1 F)) s := by
    rw [ClassMS_apply hs, MSCng_apply hs]
    exact (EQREL_1.def3 hEqRel).mpr ⟨x, hx, by unfold ClassAt; rw [MSCng_apply hs]⟩
  have hex : ∃ y, y ∈ FUNCT_1.apply U1.Sorts s ∧ ClassAt (MSCng U1 F) s x = ClassAt (MSCng U1 F) s y := ⟨x, hx, rfl⟩
  unfold MSHomQuotAt
  rw [mkFunc_apply hcMem, dite_eq_left hex]
  obtain ⟨hy, hCeq⟩ := Classical.choose_spec hex
  have hpair : TARSKI.pair (Classical.choose hex) x ∈ MSCngAt U1 F s := by
    have h1 : ClassAt (MSCng U1 F) s x = EQREL_1.Class (MSCngAt U1 F s) x :=
      congrArg (fun r => EQREL_1.Class r x) (MSCng_apply hs)
    have h2 : ClassAt (MSCng U1 F) s (Classical.choose hex) = EQREL_1.Class (MSCngAt U1 F s) (Classical.choose hex) :=
      congrArg (fun r => EQREL_1.Class r (Classical.choose hex)) (MSCng_apply hs)
    exact (EQREL_1.th35 hEqRel hy).mpr (h1.symm.trans (hCeq.trans h2)).symm
  exact (MSCngAt_mem.mp hpair).2.2

theorem MSHomQuotAt_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    {U1 U2 : MSUALG_1.MSAlgebra S} (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    {F s : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hs : s ∈ S.carrier) :
    FUNCT_2.isFunctionOf (MSHomQuotAt U1 F s) (FUNCT_1.apply (ClassMS U1 (MSCng U1 F)) s) (FUNCT_1.apply U2.Sorts s) := by
  refine mkFunc_isFunctionOf fun c hc => ?_
  rw [ClassMS_apply hs, MSCng_apply hs] at hc
  obtain ⟨x, hx, rfl⟩ := (EQREL_1.def3 (MSCngAt_isEquivalenceRelation U1 F s)).mp hc
  have hex : ∃ y, y ∈ FUNCT_1.apply U1.Sorts s ∧ EQREL_1.Class (MSCngAt U1 F s) x = ClassAt (MSCng U1 F) s y :=
    ⟨x, hx, by unfold ClassAt; rw [MSCng_apply hs]⟩
  rw [dite_eq_left hex]
  exact FUNCT_2.th5 (hF.2 s hs) (sorts_nonempty_at hU2ne hs) (Classical.choose_spec hex).1

/-- MSUALG_4:def 20: `MSHomQuot(F)` is the S.carrier-indexed family `s ↦ MSHomQuot(F, s)`. -/
noncomputable def MSHomQuot {S : MSUALG_1.ManySortedSign.{u}} (U1 : MSUALG_1.MSAlgebra S) (F : TarskiSet.{u}) :
    TarskiSet.{u} :=
  MSAFREE.mkFunc S.carrier (fun s => MSHomQuotAt U1 F s)

theorem MSHomQuot_apply {S : MSUALG_1.ManySortedSign.{u}} {U1 : MSUALG_1.MSAlgebra S} {F s : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    FUNCT_1.apply (MSHomQuot U1 F) s = MSHomQuotAt U1 F s :=
  mkFunc_apply hs

theorem MSHomQuot_isManySortedFunctionOf {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S}
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    {F : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hFhom : MSUALG_3.isHomomorphism U1 U2 F) :
    PBOOLE.isManySortedFunctionOf S.carrier
      (QuotMSAlg hSne U1 hU1ne (MSCng U1 F) (MSCng_isMSCongruence hSne hU1ne hU2ne hF hFhom)).Sorts
      U2.Sorts (MSHomQuot U1 F) := by
  refine ⟨mkFunc_isManySortedSet S.carrier _, fun s hs => ?_⟩
  rw [MSHomQuot_apply hs]
  exact MSHomQuotAt_isFunctionOf hU2ne hF hs

/-- MSUALG_4:4: If `F : U1 → U2` is a homomorphism, then `MSHomQuot(F)` is a monomorphism
    `QuotMSAlg(U1, MSCng F) → U2`. -/
theorem th4 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S}
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    {F : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hFhom : MSUALG_3.isHomomorphism U1 U2 F) :
    MSUALG_3.isMonomorphism
      (QuotMSAlg hSne U1 hU1ne (MSCng U1 F) (MSCng_isMSCongruence hSne hU1ne hU2ne hF hFhom))
      U2 (MSHomQuot U1 F) := by
  have hCng := MSCng_isMSCongruence hSne hU1ne hU2ne hF hFhom
  let Q := QuotMSAlg hSne U1 hU1ne (MSCng U1 F) hCng
  have hQne := QuotMSAlg_isNonEmpty hSne U1 hU1ne (MSCng U1 F) hCng
  have hQMSF := MSHomQuot_isManySortedFunctionOf hSne hU1ne hU2ne hF hFhom
  constructor
  · -- Homomorphism
    intro o ho hAQ x hx
    have hrs := MSUALG_1.theResultSortOf_mem hSne ho
    have hA1 := MSUALG_1.Args_nonEmpty hU1ne ho
    have hA2 := MSUALG_1.Args_nonEmpty hU2ne ho
    obtain ⟨a, ha, rfl⟩ := th2 hCng.1 ho hx
    have hDenU1 : FUNCT_1.apply (MSUALG_1.Den o U1) a ∈ FUNCT_1.apply U1.Sorts (MSUALG_1.theResultSortOf S o) := by
      have hv := FUNCT_2.th5 (MSUALG_1.Den_isFunctionOf ho) (MSUALG_1.Result_nonEmpty hSne hU1ne ho) ha
      rwa [MSUALG_1.Result_eq hSne ho] at hv
    -- Show hashApp o (MSHomQuot U1 F) (RHash S (MSCng U1 F) o a) = hashApp o F a
    have hHashEq : MSUALG_3.hashApp (S := S) o (MSHomQuot U1 F) (RHash S (MSCng U1 F) o a) =
        MSUALG_3.hashApp (S := S) o F a := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hQMSF hx hAQ hA2,
          MSUALG_3.hashApp_eq_msApp hSne ho hF ha hA1 hA2]
      have hArOf : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
        (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
      have hcompU1 := FUNCT_1.comp_isFunction hArOf.1.1 U1.sorts_ms.1
      have hcompU1dom : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) U1.Sorts) =
          RELAT_1.dom (MSUALG_1.theArityOf S o) := by
        apply TARSKI.extensionality; intro k
        rw [FUNCT_1.th11 hArOf.1.1.2]
        exact ⟨fun h => h.1, fun hk => ⟨hk, U1.sorts_ms.2.symm ▸ hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
      obtain ⟨_, _, rfl, _, haval⟩ := (CARD_3.def5 hcompU1 a).mp (MSUALG_1.Args_eq ho ▸ ha)
      have hSfn1 : FUNCT_1.isFunction (MSUALG_3.msApp (S := S) o (MSHomQuot U1 F) (RHash S (MSCng U1 F) o a)) := (PBOOLE.msLambda_isManySortedSet _ _).1
      have hSdom1 : RELAT_1.dom (MSUALG_3.msApp (S := S) o (MSHomQuot U1 F) (RHash S (MSCng U1 F) o a)) =
          RELAT_1.dom (MSUALG_1.theArityOf S o) := (PBOOLE.msLambda_isManySortedSet _ _).2
      have hSdom2 : RELAT_1.dom (MSUALG_3.msApp (S := S) o F a) = RELAT_1.dom (MSUALG_1.theArityOf S o) :=
        (PBOOLE.msLambda_isManySortedSet _ _).2
      apply FUNCT_1.th2 hSfn1 (PBOOLE.msLambda_isManySortedSet _ _).1 (hSdom1.trans hSdom2.symm)
      intro n hn
      have hna : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hSdom1 ▸ hn
      have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
        hArOf.2 _ ((FUNCT_1.def3 hArOf.1.1.2).mpr ⟨n, hna, rfl⟩)
      have han : FUNCT_1.apply a n ∈ FUNCT_1.apply U1.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
        have hv := haval n (hcompU1dom.symm ▸ hna)
        rwa [FUNCT_1.th12 hArOf.1.1.2 U1.sorts_ms.1.2 (hcompU1dom.symm ▸ hna)] at hv
      rw [MSUALG_3.def6 hna, PBOOLE.msLambda_apply _ hna, MSHomQuot_apply hsn, RHash_apply hna,
          MSHomQuotAt_apply hsn han]
    have hDenQ : FUNCT_1.apply (MSUALG_1.Den o Q) (RHash S (MSCng U1 F) o a) =
        ClassAt (MSCng U1 F) (MSUALG_1.theResultSortOf S o) (FUNCT_1.apply (MSUALG_1.Den o U1) a) := by
      change FUNCT_1.apply (FUNCT_1.apply (QuotCharact U1 (MSCng U1 F)) o) _ = _
      rw [QuotCharact_apply ho, QuotCharactAt_apply hSne hU1ne hCng ho ha]
    rw [hDenQ, MSHomQuot_apply hrs, MSHomQuotAt_apply hrs hDenU1, hHashEq]
    exact hFhom o ho hA1 a ha
  · -- One-to-one
    intro s hs c1 c2 hc1 hc2 heq
    rw [hQMSF.1.2] at hs
    rw [MSHomQuot_apply hs] at hc1 hc2 heq
    have hFs := hQMSF.2 s hs
    have hU2s := sorts_nonempty_at hU2ne hs
    rw [MSHomQuot_apply hs] at hFs
    have hdom := hFs.2.1 hU2s
    rw [hdom] at hc1 hc2
    change c1 ∈ FUNCT_1.apply (ClassMS U1 (MSCng U1 F)) s at hc1
    change c2 ∈ FUNCT_1.apply (ClassMS U1 (MSCng U1 F)) s at hc2
    rw [ClassMS_apply hs, MSCng_apply hs] at hc1 hc2
    have hEqRel := MSCngAt_isEquivalenceRelation U1 F s
    obtain ⟨x1, hx1, rfl⟩ := (EQREL_1.def3 hEqRel).mp hc1
    obtain ⟨x2, hx2, rfl⟩ := (EQREL_1.def3 hEqRel).mp hc2
    have h1 : EQREL_1.Class (MSCngAt U1 F s) x1 = ClassAt (MSCng U1 F) s x1 := by unfold ClassAt; rw [MSCng_apply hs]
    have h2 : EQREL_1.Class (MSCngAt U1 F s) x2 = ClassAt (MSCng U1 F) s x2 := by unfold ClassAt; rw [MSCng_apply hs]
    rw [h1, h2, MSHomQuotAt_apply hs hx1, MSHomQuotAt_apply hs hx2] at heq
    exact (EQREL_1.th35 hEqRel hx1).mp (MSCngAt_mem.mpr ⟨hx1, hx2, heq⟩)

/-- MSUALG_4:5: If `F : U1 → U2` is an epimorphism, then `MSHomQuot(F)` is an isomorphism
    `QuotMSAlg(U1, MSCng F) → U2`. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S}
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    {F : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hFepi : MSUALG_3.isEpimorphism U1 U2 F) :
    MSUALG_3.isIsomorphism
      (QuotMSAlg hSne U1 hU1ne (MSCng U1 F) (MSCng_isMSCongruence hSne hU1ne hU2ne hF hFepi.1))
      U2 (MSHomQuot U1 F) := by
  have hMono := th4 hSne hU1ne hU2ne hF hFepi.1
  have hQMSF := MSHomQuot_isManySortedFunctionOf hSne hU1ne hU2ne hF hFepi.1
  refine ⟨⟨hMono.1, fun s hs => ?_⟩, hMono⟩
  have hQFs := hQMSF.2 s hs
  have hQfun := FUNCT_2.functionOf_isFunction hQFs
  have hU2s := sorts_nonempty_at hU2ne hs
  apply TARSKI.extensionality; intro y
  constructor
  · intro hy
    obtain ⟨c, hcd, rfl⟩ := (FUNCT_1.def3 hQfun.2).mp hy
    exact FUNCT_2.th5 hQFs hU2s (hQFs.2.1 hU2s ▸ hcd)
  · intro hy
    have hFs := hF.2 s hs
    have hFfun := FUNCT_2.functionOf_isFunction hFs
    have hyRng : y ∈ RELAT_1.rng (FUNCT_1.apply F s) := (hFepi.2 s hs).symm ▸ hy
    obtain ⟨x, hxd, rfl⟩ := (FUNCT_1.def3 hFfun.2).mp hyRng
    have hx : x ∈ FUNCT_1.apply U1.Sorts s := hFs.2.1 hU2s ▸ hxd
    have hcMem : ClassAt (MSCng U1 F) s x ∈
        FUNCT_1.apply (QuotMSAlg hSne U1 hU1ne (MSCng U1 F) (MSCng_isMSCongruence hSne hU1ne hU2ne hF hFepi.1)).Sorts s := by
      change _ ∈ FUNCT_1.apply (ClassMS U1 (MSCng U1 F)) s
      rw [ClassMS_apply hs, MSCng_apply hs]
      exact (EQREL_1.def3 (MSCngAt_isEquivalenceRelation U1 F s)).mpr ⟨x, hx, by unfold ClassAt; rw [MSCng_apply hs]⟩
    refine (FUNCT_1.def3 hQfun.2).mpr ⟨ClassAt (MSCng U1 F) s x, (hQFs.2.1 hU2s).symm ▸ hcMem, ?_⟩
    rw [MSHomQuot_apply hs, MSHomQuotAt_apply hs hx]

/-- MSUALG_4:6 (First Isomorphism Theorem): If `F : U1 → U2` is an epimorphism, then
    `QuotMSAlg(U1, MSCng F)` and `U2` are isomorphic. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {U1 U2 : MSUALG_1.MSAlgebra S}
    (hU1ne : MSUALG_1.isNonEmpty U1.toManySorted) (hU2ne : MSUALG_1.isNonEmpty U2.toManySorted)
    {F : TarskiSet.{u}} (hF : PBOOLE.isManySortedFunctionOf S.carrier U1.Sorts U2.Sorts F)
    (hFepi : MSUALG_3.isEpimorphism U1 U2 F) :
    MSUALG_3.areIsomorphic
      (QuotMSAlg hSne U1 hU1ne (MSCng U1 F) (MSCng_isMSCongruence hSne hU1ne hU2ne hF hFepi.1))
      U2 :=
  ⟨MSHomQuot U1 F, MSHomQuot_isManySortedFunctionOf hSne hU1ne hU2ne hF hFepi.1,
   th5 hSne hU1ne hU2ne hF hFepi⟩

end MSUALG_4
