module

public import MizarCCL.PRALG_2
public import MizarCCL.LATTICES
public import MizarCCL.SETFAM_1

/-!
# Mizar MSUALG_2 — Subalgebras of Many Sorted Algebras

Translation of Mizar MML article MSUALG_2 (Ewa Burakowska).
-/

@[expose] public section

namespace MSUALG_2

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem finSeqs_nonEmpty (X : TarskiSet.{u}) : FINSEQ_1.finSeqs X ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs X :=
    (FINSEQ_1.def11 X ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩
  exact not_mem_empty ∅ (h ▸ h0)

/-! ## Section 1: Preliminaries (Registration & Th1) -/

/-- Registration: if Y is a non-empty ManySortedSet of I, then X \/ Y is non-empty. -/
theorem msUnion_isNonEmpty {I X Y : TarskiSet.{u}}
    (hY : PBOOLE.isManySortedSet I Y) (hYne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng Y) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (PBOOLE.msUnion I X Y) := by
  intro hmem
  have hU := PBOOLE.msUnion_isManySortedSet I X Y
  rcases (FUNCT_1.def3 hU.1.2).mp hmem with ⟨i, hidom, heq⟩
  have hi : i ∈ I := hU.2 ▸ hidom
  have hYi : FUNCT_1.apply Y i ≠ ∅ := fun h => hYne (h ▸ (FUNCT_1.def3 hY.1.2).mpr ⟨i, hY.2.symm ▸ hi, rfl⟩)
  have hex : ∃ z, z ∈ FUNCT_1.apply Y i := Classical.byContradiction fun h => hYi (XBOOLE_0.empty_eq fun ⟨z, hz⟩ => h ⟨z, hz⟩)
  rcases hex with ⟨z, hz⟩
  have hval : FUNCT_1.apply (PBOOLE.msUnion I X Y) i = FUNCT_1.apply X i ∪ FUNCT_1.apply Y i := PBOOLE.msLambda_apply _ hi
  rw [hval] at heq
  exact not_mem_empty z (heq ▸ (XBOOLE_0.def3 _ _ z).mpr (Or.inr hz))

/-- Mizar MSUALG_2:1 (Th1): product ((X /\ Y) * i) = product (X * i) /\ product (Y * i). -/
theorem th1 {I X Y i : TarskiSet.{u}}
    (hX : PBOOLE.isManySortedSet I X) (hY : PBOOLE.isManySortedSet I Y)
    (hi : i ∈ FINSEQ_1.finSeqs I) :
    CARD_3.product (RELAT_1.comp i (PBOOLE.msInter I X Y)) =
      CARD_3.product (RELAT_1.comp i X) ∩ CARD_3.product (RELAT_1.comp i Y) := by
  have hi_fs : FINSEQ_1.isFinSequenceOf I i := (FINSEQ_1.def11 I i).mp hi
  have hXY := PBOOLE.msInter_isManySortedSet I X Y
  have hcXY := FUNCT_1.comp_isFunction hi_fs.1.1 hXY.1
  have hcX := FUNCT_1.comp_isFunction hi_fs.1.1 hX.1
  have hcY := FUNCT_1.comp_isFunction hi_fs.1.1 hY.1
  have hdom_eq : ∀ M, PBOOLE.isManySortedSet I M → RELAT_1.dom (RELAT_1.comp i M) = RELAT_1.dom i := fun M hM => by
    apply TARSKI.extensionality; intro k; rw [FUNCT_1.th11 hi_fs.1.1.2, hM.2]
    exact ⟨fun z => z.1, fun hk => ⟨hk, hi_fs.2 _ ((FUNCT_1.def3 hi_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have hdXY := hdom_eq _ hXY; have hdX := hdom_eq X hX; have hdY := hdom_eq Y hY
  apply TARSKI.extensionality; intro f
  rw [XBOOLE_0.def4, CARD_3.def5 hcXY, CARD_3.def5 hcX, CARD_3.def5 hcY]
  constructor
  · rintro ⟨_, hffun, rfl, hfdom, hfval⟩
    refine ⟨⟨f, hffun, rfl, hfdom.trans (hdXY.trans hdX.symm), fun k hk => ?_⟩,
            ⟨f, hffun, rfl, hfdom.trans (hdXY.trans hdY.symm), fun k hk => ?_⟩⟩
    · have hki : k ∈ RELAT_1.dom i := hdX ▸ hk
      have hkXY : k ∈ RELAT_1.dom (RELAT_1.comp i (PBOOLE.msInter I X Y)) := hdXY.symm ▸ hki
      have h := hfval k hkXY
      have hs : FUNCT_1.apply i k ∈ I := hi_fs.2 _ ((FUNCT_1.def3 hi_fs.1.1.2).mpr ⟨k, hki, rfl⟩)
      rw [FUNCT_1.th12 hi_fs.1.1.2 hXY.1.2 hkXY, PBOOLE.def5 hs] at h
      rw [FUNCT_1.th12 hi_fs.1.1.2 hX.1.2 hk]
      exact ((XBOOLE_0.def4 _ _ _).mp h).1
    · have hki : k ∈ RELAT_1.dom i := hdY ▸ hk
      have hkXY : k ∈ RELAT_1.dom (RELAT_1.comp i (PBOOLE.msInter I X Y)) := hdXY.symm ▸ hki
      have h := hfval k hkXY
      have hs : FUNCT_1.apply i k ∈ I := hi_fs.2 _ ((FUNCT_1.def3 hi_fs.1.1.2).mpr ⟨k, hki, rfl⟩)
      rw [FUNCT_1.th12 hi_fs.1.1.2 hXY.1.2 hkXY, PBOOLE.def5 hs] at h
      rw [FUNCT_1.th12 hi_fs.1.1.2 hY.1.2 hk]
      exact ((XBOOLE_0.def4 _ _ _).mp h).2
  · rintro ⟨⟨_, hffun, rfl, hfdomX, hfvalX⟩, ⟨_, _, rfl, _, hfvalY⟩⟩
    refine ⟨f, hffun, rfl, hfdomX.trans (hdX.trans hdXY.symm), fun k hk => ?_⟩
    have hki : k ∈ RELAT_1.dom i := hdXY ▸ hk
    have hs : FUNCT_1.apply i k ∈ I := hi_fs.2 _ ((FUNCT_1.def3 hi_fs.1.1.2).mpr ⟨k, hki, rfl⟩)
    rw [FUNCT_1.th12 hi_fs.1.1.2 hXY.1.2 hk, PBOOLE.def5 hs]
    have h1 := hfvalX k (hdX.symm ▸ hki)
    have h2 := hfvalY k (hdY.symm ▸ hki)
    rw [FUNCT_1.th12 hi_fs.1.1.2 hX.1.2 (hdX.symm ▸ hki)] at h1
    rw [FUNCT_1.th12 hi_fs.1.1.2 hY.1.2 (hdY.symm ▸ hki)] at h2
    exact (XBOOLE_0.def4 _ _ _).mpr ⟨h1, h2⟩

/-! ## Section 2: Constants of Many Sorted Algebras (MSSubset, Def1–Def4) -/

/-- Mizar MSUALG_2: mode MSSubset of U0 is ManySortedSubset of the Sorts of U0. -/
def isMSSubset {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedSubset S.carrier U0.Sorts A

theorem isMSSubset_iff {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}} :
    isMSSubset U0 A ↔ PBOOLE.isManySortedSet S.carrier A ∧ PBOOLE.msSub S.carrier A U0.Sorts :=
  Iff.rfl

/-- Mizar MSUALG_2:def 1: s is with_const_op iff ∃ o ∈ S.carrier', Arity.o = ∅ ∧ ResultSort.o = s. -/
def isWithConstOp (S : MSUALG_1.ManySortedSign.{u}) (s : TarskiSet.{u}) : Prop :=
  ∃ o, o ∈ S.carrier' ∧ MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}) ∧ MSUALG_1.theResultSortOf S o = s

/-- Mizar MSUALG_2:def 2: S is all-with_const_op iff ∀ s ∈ S.carrier, s is with_const_op. -/
def isAllWithConstOp (S : MSUALG_1.ManySortedSign.{u}) : Prop :=
  ∀ s, s ∈ S.carrier → isWithConstOp S s

/-- Existence registration: non-void all-with_const_op non-empty ManySortedSign. -/
theorem exists_allWithConstOp_ManySortedSign :
    ∃ S : MSUALG_1.ManySortedSign.{u}, S.carrier ≠ (∅ : TarskiSet.{u}) ∧
      STRUCT_0.isNonVoid S.toTwoSorted ∧ isAllWithConstOp S := by
  let one := TARSKI.singleton (∅ : TarskiSet.{u})
  have h0in : (∅ : TarskiSet.{u}) ∈ one := MSUALG_1.zero_mem_singleton
  have h0seq : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs one :=
    (FINSEQ_1.def11 one ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩
  let f := FUNCOP_1.mapsTo one (∅ : TarskiSet.{u})
  have hfn1 : FUNCT_2.isFunctionOf f one (FINSEQ_1.finSeqs one) :=
    FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction one ∅) (FUNCOP_1.th13 one ∅).1 fun y hy => by
      rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction one ∅).2).mp hy with ⟨x, hx, rfl⟩
      rw [(FUNCOP_1.th13 one ∅).1] at hx; rw [FUNCOP_1.th7 hx]; exact h0seq
  have hfn2 : FUNCT_2.isFunctionOf f one one :=
    FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction one ∅) (FUNCOP_1.th13 one ∅).1 fun y hy => by
      rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction one ∅).2).mp hy with ⟨x, hx, rfl⟩
      rw [(FUNCOP_1.th13 one ∅).1] at hx; rw [FUNCOP_1.th7 hx]; exact h0in
  let S : MSUALG_1.ManySortedSign.{u} := ⟨⟨⟨one⟩, one⟩, f, f, hfn1, hfn2⟩
  refine ⟨S, MSUALG_1.singleton_zero_nonEmpty, MSUALG_1.singleton_zero_nonEmpty, fun s hs => ?_⟩
  have hs0 : s = ∅ := (TARSKI.def1 _ _).mp hs
  refine ⟨∅, h0in, FUNCOP_1.th7 h0in, (FUNCOP_1.th7 h0in).trans hs0.symm⟩

/-- Mizar MSUALG_2:def 3: Constants(U0, s). -/
noncomputable def ConstantsAt {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (s : TarskiSet.{u}) : TarskiSet.{u} :=
  AXIOMS.sep (FUNCT_1.apply U0.Sorts s) (fun a =>
    ∃ o, o ∈ S.carrier' ∧ MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}) ∧
      MSUALG_1.theResultSortOf S o = s ∧ a ∈ RELAT_1.rng (MSUALG_1.Den o U0))

theorem def3 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {s a : TarskiSet.{u}} :
    a ∈ ConstantsAt U0 s ↔ a ∈ FUNCT_1.apply U0.Sorts s ∧
      ∃ o, o ∈ S.carrier' ∧ MSUALG_1.theArityOf S o = (∅ : TarskiSet.{u}) ∧
        MSUALG_1.theResultSortOf S o = s ∧ a ∈ RELAT_1.rng (MSUALG_1.Den o U0) :=
  AXIOMS.sep_iff _ _ _

theorem ConstantsAt_sub {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (s : TarskiSet.{u}) :
    ConstantsAt U0 s ⊆ FUNCT_1.apply U0.Sorts s :=
  fun _ ha => (def3.mp ha).1

/-- Mizar MSUALG_2:def 4: Constants(U0) — MSSubset of U0 with Constants(U0).s = Constants(U0, s). -/
noncomputable def Constants {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier (fun s => ConstantsAt U0 s)

theorem def4 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {s : TarskiSet.{u}} (hs : s ∈ S.carrier) :
    FUNCT_1.apply (Constants U0) s = ConstantsAt U0 s :=
  PBOOLE.msLambda_apply _ hs

theorem Constants_isMSSubset {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) :
    isMSSubset U0 (Constants U0) :=
  ⟨PBOOLE.msLambda_isManySortedSet S.carrier _, fun s hs => by rw [def4 hs]; exact ConstantsAt_sub U0 s⟩

/-- Registration: for all-with_const_op S and non-empty U0, Constants(U0, s) and Constants(U0) are non-empty. -/
theorem ConstantsAt_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {s : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hall : isAllWithConstOp S)
    (hne : MSUALG_1.isNonEmpty U0.toManySorted) (hs : s ∈ S.carrier) :
    ConstantsAt U0 s ≠ (∅ : TarskiSet.{u}) := by
  rcases hall s hs with ⟨o, ho, har, hres⟩
  have hfn := MSUALG_1.Den_isFunctionOf (A := U0) ho
  have h0args : (∅ : TarskiSet.{u}) ∈ MSUALG_1.Args o U0 := (PRALG_2.th4 ho har).symm ▸ MSUALG_1.zero_mem_singleton
  have hdom := FUNCT_2.functionOf_dom_eq hfn (MSUALG_1.Result_nonEmpty hSne hne ho)
  have hval_res : FUNCT_1.apply (MSUALG_1.Den o U0) ∅ ∈ FUNCT_1.apply U0.Sorts s := by
    rw [← hres, ← MSUALG_1.Result_eq hSne ho]
    exact FUNCT_2.th5 hfn (MSUALG_1.Result_nonEmpty hSne hne ho) h0args
  have hval_rng : FUNCT_1.apply (MSUALG_1.Den o U0) ∅ ∈ RELAT_1.rng (MSUALG_1.Den o U0) :=
    (FUNCT_1.def3 (FUNCT_2.functionOf_isFunction hfn).2).mpr ⟨∅, hdom.symm ▸ h0args, rfl⟩
  intro hempty
  exact not_mem_empty _ (hempty ▸ def3.mpr ⟨hval_res, o, ho, har, hres, hval_rng⟩)

theorem Constants_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hall : isAllWithConstOp S)
    (hne : MSUALG_1.isNonEmpty U0.toManySorted) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (Constants U0) := by
  intro hmem
  have hms := (Constants_isMSSubset U0).1
  rcases (FUNCT_1.def3 hms.1.2).mp hmem with ⟨s, hsdom, heq⟩
  have hs : s ∈ S.carrier := hms.2 ▸ hsdom
  rw [def4 hs] at heq
  exact ConstantsAt_nonEmpty hSne hall hne hs heq.symm

/-! ## Section 3: Operation Closure, Restricted Operations, and Subalgebras (Def5–Def9, Lm1, Th2–Th12) -/

/-- Helper: (A# * Arity).o = product (A * arity o). -/
theorem msArgs_eq {S : MSUALG_1.ManySortedSign.{u}} {A o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o =
      CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) A) := by
  have hM := FINSEQ_2.manySortedProd_isManySortedSet S.carrier A
  have hdom := (MSUALG_1.comp_isManySortedSet (finSeqs_nonEmpty S.carrier) S.arity_fn hM).2
  have hafun := FUNCT_2.functionOf_isFunction S.arity_fn
  rw [FUNCT_1.th12 hafun.2 hM.1.2 (hdom.symm ▸ ho)]
  exact FINSEQ_2.def5 (MSUALG_1.theArityOf_mem ho)

theorem msResult_eq {S : MSUALG_1.ManySortedSign.{u}} {A o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : PBOOLE.isManySortedSet S.carrier A) (ho : o ∈ S.carrier') :
    FUNCT_1.apply (RELAT_1.comp S.ResultSort A) o = FUNCT_1.apply A (MSUALG_1.theResultSortOf S o) := by
  have hdom := (MSUALG_1.comp_isManySortedSet hSne S.resultSort_fn hA).2
  have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  exact FUNCT_1.th12 hrfun.2 hA.1.2 (hdom.symm ▸ ho)

/-- Mizar MSUALG_2:def 5: A is_closed_on o. -/
def isClosedOn {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A o : TarskiSet.{u}) : Prop :=
  RELAT_1.rng (RELAT_1.restrict (MSUALG_1.Den o U0)
    (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o)) ⊆
    FUNCT_1.apply (RELAT_1.comp S.ResultSort A) o

/-- Mizar MSUALG_2:def 6: A is opers_closed iff ∀ o ∈ S.carrier', A is_closed_on o. -/
def isOpersClosed {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u}) : Prop :=
  ∀ o, o ∈ S.carrier' → isClosedOn U0 A o

/-- Mizar MSUALG_2:2 (Th2): if B0 ⊆ B1 (as ManySortedSets), then (B0# * Arity).o ⊆ (B1# * Arity).o. -/
theorem th2 {S : MSUALG_1.ManySortedSign.{u}} {o B0 B1 : TarskiSet.{u}}
    (hB0 : PBOOLE.isManySortedSet S.carrier B0) (hB1 : PBOOLE.isManySortedSet S.carrier B1)
    (hsub : PBOOLE.msSub S.carrier B0 B1) (ho : o ∈ S.carrier') :
    FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier B0)) o ⊆
    FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier B1)) o := by
  rw [msArgs_eq ho, msArgs_eq ho]
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hc0 := FUNCT_1.comp_isFunction ha_fs.1.1 hB0.1
  have hc1 := FUNCT_1.comp_isFunction ha_fs.1.1 hB1.1
  have hdom_eq : ∀ M, PBOOLE.isManySortedSet S.carrier M → RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) M) = RELAT_1.dom (MSUALG_1.theArityOf S o) := fun M hM => by
    apply TARSKI.extensionality; intro k; rw [FUNCT_1.th11 ha_fs.1.1.2, hM.2]
    exact ⟨fun z => z.1, fun hk => ⟨hk, ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have hd0 := hdom_eq B0 hB0; have hd1 := hdom_eq B1 hB1
  intro f hf
  rcases (CARD_3.def5 hc0 f).mp hf with ⟨_, hffun, rfl, hfdom, hfval⟩
  refine (CARD_3.def5 hc1 f).mpr ⟨f, hffun, rfl, hfdom.trans (hd0.trans hd1.symm), fun k hk => ?_⟩
  have hka : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hd1 ▸ hk
  have hs : FUNCT_1.apply (MSUALG_1.theArityOf S o) k ∈ S.carrier :=
    ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hka, rfl⟩)
  have hv := hfval k (hd0.symm ▸ hka)
  rw [FUNCT_1.th12 ha_fs.1.1.2 hB0.1.2 (hd0.symm ▸ hka)] at hv
  rw [FUNCT_1.th12 ha_fs.1.1.2 hB1.1.2 hk]
  exact hsub _ hs _ hv

/-- Mizar MSUALG_2:def 7: o /. A = Den(o, U0) | ((A# * Arity).o). -/
noncomputable def operRestrict {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A o : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.restrict (MSUALG_1.Den o U0) (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o)

theorem operRestrict_isFunctionOf {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A o : TarskiSet.{u}}
    (hA : isMSSubset U0 A) (ho : o ∈ S.carrier') (hcl : isClosedOn U0 A o) :
    FUNCT_2.isFunctionOf (operRestrict U0 A o)
      (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o)
      (FUNCT_1.apply (RELAT_1.comp S.ResultSort A) o) := by
  have hfn := MSUALG_1.Den_isFunctionOf (A := U0) ho
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hsub : FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o ⊆ MSUALG_1.Args o U0 :=
    th2 hA.1 U0.sorts_ms hA.2 ho
  by_cases hres : FUNCT_1.apply (RELAT_1.comp S.ResultSort A) o = ∅
  · have hrng0 : RELAT_1.rng (operRestrict U0 A o) = ∅ :=
      XBOOLE_0.empty_eq fun ⟨y, hy⟩ => not_mem_empty y (hres ▸ hcl y hy)
    have hop0 : operRestrict U0 A o = ∅ := RELAT_1.th41 (FUNCT_1.restrict_isFunction hfun).1 (Or.inr hrng0)
    rw [hop0, hres]
    exact FUNCT_2.empty_isFunctionOf _
  · have hUres : MSUALG_1.Result o U0 ≠ ∅ := by
      intro he
      have hex : ∃ y, y ∈ FUNCT_1.apply (RELAT_1.comp S.ResultSort A) o :=
        Classical.byContradiction fun h => hres (XBOOLE_0.empty_eq fun ⟨y, hy⟩ => h ⟨y, hy⟩)
      rcases hex with ⟨y, hy⟩
      have hSne : S.carrier ≠ ∅ := by
        intro hS
        have hrf := FUNCT_2.functionOf_isFunction S.resultSort_fn
        have hnd : o ∈ RELAT_1.dom (RELAT_1.comp S.ResultSort A) :=
          Classical.byContradiction fun hnd => not_mem_empty y ((FUNCT_1.def2 (f := RELAT_1.comp S.ResultSort A) (x := o)).2 hnd ▸ hy)
        rcases (RELAT_1.dom_iff (RELAT_1.comp S.ResultSort A) o).mp hnd with ⟨_, hpair⟩
        have ho_dom := (FUNCT_1.th11 hrf.2).mp ((RELAT_1.dom_iff _ o).mpr ⟨_, hpair⟩)
        have hin : FUNCT_1.apply S.ResultSort o ∈ S.carrier := hA.1.2 ▸ ho_dom.2
        exact not_mem_empty _ (hS ▸ hin)
      rw [msResult_eq hSne hA.1 ho] at hy
      have hUy : y ∈ MSUALG_1.Result o U0 := by
        rw [MSUALG_1.Result_eq hSne ho]; exact hA.2 _ (MSUALG_1.theResultSortOf_mem hSne ho) y hy
      exact not_mem_empty y (he ▸ hUy)
    have hdomD := FUNCT_2.functionOf_dom_eq hfn hUres
    have hdomR : RELAT_1.dom (operRestrict U0 A o) = FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A)) o :=
      RELAT_1.th62 (hdomD.symm ▸ hsub)
    exact FUNCT_2.functionOf_of (FUNCT_1.restrict_isFunction hfun) hdomR hcl

/-- Mizar MSUALG_2:def 8: Opers(U0, A) — ManySortedFunction of S.carrier' sending o ↦ o /. A. -/
noncomputable def Opers {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier' (fun o => operRestrict U0 A o)

theorem def8 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    FUNCT_1.apply (Opers U0 A) o = operRestrict U0 A o :=
  PBOOLE.msLambda_apply _ ho

theorem Opers_isManySortedFunctionOf {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hA : isMSSubset U0 A) (hcl : isOpersClosed U0 A) :
    PBOOLE.isManySortedFunctionOf S.carrier'
      (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A))
      (RELAT_1.comp S.ResultSort A) (Opers U0 A) :=
  ⟨PBOOLE.msLambda_isManySortedSet S.carrier' _, fun o ho => by rw [def8 ho]; exact operRestrict_isFunctionOf hA ho (hcl o ho)⟩

/-- Mizar MSUALG_2:3 (Th3): U0.Sorts is opers_closed and ∀ o, o /. U0.Sorts = Den(o, U0). -/
theorem th3 {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) :
    isOpersClosed U0 U0.Sorts ∧ ∀ o, o ∈ S.carrier' → operRestrict U0 U0.Sorts o = MSUALG_1.Den o U0 := by
  have hreq : ∀ o, o ∈ S.carrier' → operRestrict U0 U0.Sorts o = MSUALG_1.Den o U0 := fun o ho => by
    have hfn := MSUALG_1.Den_isFunctionOf (A := U0) ho
    have hfun := FUNCT_2.functionOf_isFunction hfn
    have hdom_sub : RELAT_1.dom (MSUALG_1.Den o U0) ⊆ MSUALG_1.Args o U0 := fun x hx => by
      rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
      exact (ZFMISC_1.th87.mp (hfn.1.2 _ hxy)).1
    exact RELAT_1.th68 hfun.1 hdom_sub
  refine ⟨fun o ho => ?_, hreq⟩
  unfold isClosedOn
  change RELAT_1.rng (operRestrict U0 U0.Sorts o) ⊆ MSUALG_1.Result o U0
  rw [hreq o ho]
  intro y hy
  rcases (RELAT_1.rng_iff _ y).mp hy with ⟨x, hxy⟩
  exact (ZFMISC_1.th87.mp ((MSUALG_1.Den_isFunctionOf ho).1.2 _ hxy)).2

/-- Mizar MSUALG_2:4 (Th4): Opers(U0, U0.Sorts) = U0.Charact. -/
theorem th4 {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) :
    Opers U0 U0.Sorts = U0.Charact := by
  have hms := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o => operRestrict U0 U0.Sorts o)
  refine FUNCT_1.th2 hms.1 U0.charact_msf.1.1 (hms.2.trans U0.charact_msf.1.2.symm) fun o ho => ?_
  have ho' : o ∈ S.carrier' := hms.2 ▸ ho
  rw [def8 ho', (th3 U0).2 o ho']; rfl

/-- Mizar MSUALG_2:def 9: U1 is MSSubAlgebra of U0. -/
def isMSSubAlgebra {S : MSUALG_1.ManySortedSign.{u}} (U0 U1 : MSUALG_1.MSAlgebra S) : Prop :=
  isMSSubset U0 U1.Sorts ∧ isOpersClosed U0 U1.Sorts ∧ U1.Charact = Opers U0 U1.Sorts

/-- Mizar MSUALG_2:Lm1 (and Th37): U0 is an MSSubAlgebra of U0. -/
theorem lm1 {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) : isMSSubAlgebra U0 U0 :=
  ⟨⟨U0.sorts_ms, PBOOLE.msSub_refl S.carrier U0.Sorts⟩, (th3 U0).1, (th4 U0).symm⟩

/-- Mizar MSUALG_2:5 (Th5): U0 = U1 → U0 is MSSubAlgebra of U1. -/
theorem th5 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S} (h : U0 = U1) :
    isMSSubAlgebra U1 U0 := h ▸ lm1 U0

/-- Mizar MSUALG_2:6 (Th6): transitivity of MSSubAlgebra. -/
theorem th6 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (h01 : isMSSubAlgebra U1 U0) (h12 : isMSSubAlgebra U2 U1) :
    isMSSubAlgebra U2 U0 := by
  have hsub02 : isMSSubset U2 U0.Sorts :=
    ⟨U0.sorts_ms, fun s hs => XBOOLE_1.th1 (h01.1.2 s hs) (h12.1.2 s hs)⟩
  have hop_eq : ∀ o, o ∈ S.carrier' → operRestrict U2 U0.Sorts o = operRestrict U1 U0.Sorts o := fun o ho => by
    unfold operRestrict
    have hD1 : MSUALG_1.Den o U1 = operRestrict U2 U1.Sorts o := by
      unfold MSUALG_1.Den; rw [h12.2.2, def8 ho]
    rw [hD1]; unfold operRestrict
    exact (RELAT_1.th74 (th2 U0.sorts_ms U1.sorts_ms h01.1.2 ho)).symm
  refine ⟨hsub02, fun o ho => ?_, ?_⟩
  · unfold isClosedOn
    change RELAT_1.rng (operRestrict U2 U0.Sorts o) ⊆ _
    rw [hop_eq o ho]; exact h01.2.1 o ho
  · rw [h01.2.2]
    have hms1 := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o => operRestrict U1 U0.Sorts o)
    have hms2 := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o => operRestrict U2 U0.Sorts o)
    refine FUNCT_1.th2 hms1.1 hms2.1 (hms1.2.trans hms2.2.symm) fun o ho => ?_
    have ho' : o ∈ S.carrier' := hms1.2 ▸ ho
    rw [def8 ho', def8 ho', hop_eq o ho']

/-- Mizar MSUALG_2:7 (Th7): antisymmetry of MSSubAlgebra. -/
theorem th7 {S : MSUALG_1.ManySortedSign.{u}} {U1 U2 : MSUALG_1.MSAlgebra S}
    (h12 : isMSSubAlgebra U2 U1) (h21 : isMSSubAlgebra U1 U2) : U1 = U2 := by
  have hS : U1.Sorts = U2.Sorts := by
    refine FUNCT_1.th2 U1.sorts_ms.1 U2.sorts_ms.1 (U1.sorts_ms.2.trans U2.sorts_ms.2.symm) fun s hs => ?_
    have hs' : s ∈ S.carrier := U1.sorts_ms.2 ▸ hs
    exact TARSKI.extensionality fun x => ⟨fun hx => h12.1.2 s hs' x hx, fun hx => h21.1.2 s hs' x hx⟩
  have hC : U1.Charact = U2.Charact := by
    rw [h12.2.2, hS, th4 U2]
  rcases U1 with ⟨⟨s1, _⟩, c1, _⟩; rcases U2 with ⟨⟨s2, _⟩, c2, _⟩
  simp only at hS hC; subst hS; subst hC; rfl

/-- Mizar MSUALG_2:8 (Th8): if U1, U2 are MSSubAlgebras of U0 and U1.Sorts ⊆ U2.Sorts, then U1 is MSSubAlgebra of U2. -/
theorem th8 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2)
    (hsub : PBOOLE.msSub S.carrier U1.Sorts U2.Sorts) :
    isMSSubAlgebra U2 U1 := by
  have hop_eq : ∀ o, o ∈ S.carrier' → operRestrict U2 U1.Sorts o = operRestrict U0 U1.Sorts o := fun o ho => by
    unfold operRestrict
    have hD2 : MSUALG_1.Den o U2 = operRestrict U0 U2.Sorts o := by
      unfold MSUALG_1.Den; rw [h2.2.2, def8 ho]
    rw [hD2]; unfold operRestrict
    exact RELAT_1.th74 (th2 U1.sorts_ms U2.sorts_ms hsub ho)
  refine ⟨⟨U1.sorts_ms, hsub⟩, fun o ho => ?_, ?_⟩
  · unfold isClosedOn
    change RELAT_1.rng (operRestrict U2 U1.Sorts o) ⊆ _
    rw [hop_eq o ho]; exact h1.2.1 o ho
  · rw [h1.2.2]
    have hms0 := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o => operRestrict U0 U1.Sorts o)
    have hms2 := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o => operRestrict U2 U1.Sorts o)
    refine FUNCT_1.th2 hms0.1 hms2.1 (hms0.2.trans hms2.2.symm) fun o ho => ?_
    have ho' : o ∈ S.carrier' := hms0.2 ▸ ho
    rw [def8 ho', def8 ho', hop_eq o ho']

/-- Mizar MSUALG_2:9 (Th9): two MSSubAlgebras of U0 with equal Sorts are equal. -/
theorem th9 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) (hS : U1.Sorts = U2.Sorts) : U1 = U2 :=
  th7 (th8 h1 h2 (hS ▸ PBOOLE.msSub_refl S.carrier U2.Sorts)) (th8 h2 h1 (hS ▸ PBOOLE.msSub_refl S.carrier U2.Sorts))

/-- Mizar MSUALG_2:10 (Th10): Constants(U0) is an MSSubset of any MSSubAlgebra U1 of U0. -/
theorem th10 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) :
    isMSSubset U1 (Constants U0) := by
  refine ⟨(Constants_isMSSubset U0).1, fun s hs a ha => ?_⟩
  rw [def4 hs] at ha
  rcases def3.mp ha with ⟨_, o, ho, har, hres, harng⟩
  have hdom0 : FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier U1.Sorts)) o = TARSKI.singleton ∅ := by
    change MSUALG_1.Args o U1 = TARSKI.singleton ∅; exact PRALG_2.th4 ho har
  have hD0_sub : RELAT_1.dom (MSUALG_1.Den o U0) ⊆ TARSKI.singleton ∅ := by
    rw [← PRALG_2.th4 (U0 := U0) ho har]
    intro x hx; rcases (RELAT_1.dom_iff _ x).mp hx with ⟨y, hxy⟩
    exact (ZFMISC_1.th87.mp ((MSUALG_1.Den_isFunctionOf ho).1.2 _ hxy)).1
  have hrestr_eq : operRestrict U0 U1.Sorts o = MSUALG_1.Den o U0 := by
    unfold operRestrict; rw [hdom0]
    exact RELAT_1.th68 (FUNCT_2.functionOf_isFunction (MSUALG_1.Den_isFunctionOf ho)).1 hD0_sub
  have ha_cl : a ∈ FUNCT_1.apply (RELAT_1.comp S.ResultSort U1.Sorts) o :=
    h1.2.1 o ho a (show a ∈ RELAT_1.rng (operRestrict U0 U1.Sorts o) from hrestr_eq.symm ▸ harng)
  rwa [msResult_eq hSne U1.sorts_ms ho, hres] at ha_cl

/-- Mizar MSUALG_2:11 (Th11): for all-with_const_op S, Constants(U0) is a non-empty MSSubset of U1. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hall : isAllWithConstOp S)
    (hne : MSUALG_1.isNonEmpty U0.toManySorted) (h1 : isMSSubAlgebra U0 U1) :
    isMSSubset U1 (Constants U0) ∧ (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (Constants U0) :=
  ⟨th10 hSne h1, Constants_isNonEmpty hSne hall hne⟩

/-- Mizar MSUALG_2:12 (Th12): for all-with_const_op S, U1.Sorts /\ U2.Sorts is non-empty. -/
theorem th12 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hall : isAllWithConstOp S)
    (hne : MSUALG_1.isNonEmpty U0.toManySorted)
    (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) := by
  intro hmem
  have hI := PBOOLE.msInter_isManySortedSet S.carrier U1.Sorts U2.Sorts
  rcases (FUNCT_1.def3 hI.1.2).mp hmem with ⟨s, hsdom, heq⟩
  have hs : s ∈ S.carrier := hI.2 ▸ hsdom
  have hCne := ConstantsAt_nonEmpty hSne hall hne hs
  have hex : ∃ a, a ∈ ConstantsAt U0 s := Classical.byContradiction fun h => hCne (XBOOLE_0.empty_eq fun ⟨a, ha⟩ => h ⟨a, ha⟩)
  rcases hex with ⟨a, ha⟩
  have ha1 : a ∈ FUNCT_1.apply U1.Sorts s := (th10 hSne h1).2 s hs a (def4 hs ▸ ha)
  have ha2 : a ∈ FUNCT_1.apply U2.Sorts s := (th10 hSne h2).2 s hs a (def4 hs ▸ ha)
  have hval : FUNCT_1.apply (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) s = FUNCT_1.apply U1.Sorts s ∩ FUNCT_1.apply U2.Sorts s :=
    PBOOLE.msLambda_apply _ hs
  rw [hval] at heq
  exact not_mem_empty a (heq ▸ (XBOOLE_0.def4 _ _ a).mpr ⟨ha1, ha2⟩)


/-! ## Section 4: Many Sorted Subsets of a Many Sorted Algebra (Def10–Def14, Lm2, Th13–Th20) -/

/-- The ambient set `Funcs(the carrier of S, bool (Union (the Sorts of U0)))`. -/
noncomputable def msAmbient {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  FUNCT_2.Funcs S.carrier (ZFMISC_1.bool (CARD_3.Union U0.Sorts))

theorem msSubset_mem_ambient {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {B : TarskiSet.{u}}
    (hB : isMSSubset U0 B) : B ∈ msAmbient U0 := by
  refine (FUNCT_2.def2 _ _ _).mpr ⟨B, hB.1.1, rfl, hB.1.2, fun Y hY => ?_⟩
  rcases (FUNCT_1.def3 hB.1.1.2).mp hY with ⟨s, hs, rfl⟩
  have hs' : s ∈ S.carrier := hB.1.2 ▸ hs
  have hUs : FUNCT_1.apply U0.Sorts s ∈ RELAT_1.rng U0.Sorts :=
    (FUNCT_1.def3 U0.sorts_ms.1.2).mpr ⟨s, U0.sorts_ms.2.symm ▸ hs', rfl⟩
  refine (ZFMISC_1.def1 _ _).mpr (XBOOLE_1.th1 (hB.2 s hs') ?_)
  rw [CARD_3.def4]
  exact ZFMISC_1.th74 hUs

theorem sorts_isMSSubset {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) :
    isMSSubset U0 U0.Sorts :=
  ⟨U0.sorts_ms, PBOOLE.msSub_refl _ _⟩

/-- Mizar MSUALG_2:def 10: `SubSort(A)`. -/
noncomputable def SubSort {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep (msAmbient U0) fun x => isMSSubset U0 x ∧ isOpersClosed U0 x ∧
    PBOOLE.msSub S.carrier (Constants U0) x ∧ PBOOLE.msSub S.carrier A x

theorem def10 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A x : TarskiSet.{u}} :
    x ∈ SubSort U0 A ↔ x ∈ msAmbient U0 ∧ isMSSubset U0 x ∧ isOpersClosed U0 x ∧
      PBOOLE.msSub S.carrier (Constants U0) x ∧ PBOOLE.msSub S.carrier A x :=
  AXIOMS.sep_iff _ _ _

/-- Mizar MSUALG_2:Lm2: the Sorts of U0 in SubSort(A). -/
theorem lm2 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hA : isMSSubset U0 A) : U0.Sorts ∈ SubSort U0 A :=
  def10.mpr ⟨msSubset_mem_ambient (sorts_isMSSubset U0), sorts_isMSSubset U0, (th3 U0).1,
    (Constants_isMSSubset U0).2, hA.2⟩

theorem SubSort_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hA : isMSSubset U0 A) : SubSort U0 A ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty _ (h ▸ lm2 hA)

/-- Mizar MSUALG_2:def 11: `SubSort(U0)`. -/
noncomputable def SubSortAll {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  AXIOMS.sep (msAmbient U0) fun x => isMSSubset U0 x ∧ isOpersClosed U0 x

theorem def11 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {x : TarskiSet.{u}} :
    x ∈ SubSortAll U0 ↔ x ∈ msAmbient U0 ∧ isMSSubset U0 x ∧ isOpersClosed U0 x :=
  AXIOMS.sep_iff _ _ _

theorem sorts_mem_SubSortAll {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) :
    U0.Sorts ∈ SubSortAll U0 :=
  def11.mpr ⟨msSubset_mem_ambient (sorts_isMSSubset U0), sorts_isMSSubset U0, (th3 U0).1⟩

theorem SubSortAll_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) :
    SubSortAll U0 ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty _ (h ▸ sorts_mem_SubSortAll U0)

/-- Mizar MSUALG_2:13 (Th13). -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A B : TarskiSet.{u}}
    (hB : isMSSubset U0 B) :
    B ∈ SubSort U0 A ↔ isOpersClosed U0 B ∧ PBOOLE.msSub S.carrier (Constants U0) B ∧
      PBOOLE.msSub S.carrier A B :=
  ⟨fun h => (def10.mp h).2.2, fun h => def10.mpr ⟨msSubset_mem_ambient hB, hB, h⟩⟩

/-- Mizar MSUALG_2:14 (Th14). -/
theorem th14 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {B : TarskiSet.{u}}
    (hB : isMSSubset U0 B) : B ∈ SubSortAll U0 ↔ isOpersClosed U0 B :=
  ⟨fun h => (def11.mp h).2.2, fun h => def11.mpr ⟨msSubset_mem_ambient hB, hB, h⟩⟩

/-- Mizar MSUALG_2:def 13: `SubSort(A,s)`. -/
noncomputable def SubSortAt {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A s : TarskiSet.{u}) :
    TarskiSet.{u} :=
  AXIOMS.sep (ZFMISC_1.bool (CARD_3.Union U0.Sorts)) fun x => ∃ B, B ∈ SubSort U0 A ∧ x = FUNCT_1.apply B s

theorem def13 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A s x : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    x ∈ SubSortAt U0 A s ↔ ∃ B, B ∈ SubSort U0 A ∧ x = FUNCT_1.apply B s := by
  rw [SubSortAt, AXIOMS.sep_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨B, hB, rfl⟩
    refine ⟨?_, B, hB, rfl⟩
    have hBms : isMSSubset U0 B := (def10.mp hB).2.1
    have hBs : FUNCT_1.apply B s ∈ RELAT_1.rng B :=
      (FUNCT_1.def3 hBms.1.1.2).mpr ⟨s, hBms.1.2.symm ▸ hs, rfl⟩
    have hUs : FUNCT_1.apply U0.Sorts s ∈ RELAT_1.rng U0.Sorts :=
      (FUNCT_1.def3 U0.sorts_ms.1.2).mpr ⟨s, U0.sorts_ms.2.symm ▸ hs, rfl⟩
    refine (ZFMISC_1.def1 _ _).mpr (XBOOLE_1.th1 (hBms.2 s hs) ?_)
    rw [CARD_3.def4]
    exact ZFMISC_1.th74 hUs

theorem sorts_apply_mem_SubSortAt {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    {A s : TarskiSet.{u}} (hA : isMSSubset U0 A) (hs : s ∈ S.carrier) :
    FUNCT_1.apply U0.Sorts s ∈ SubSortAt U0 A s :=
  (def13 hs).mpr ⟨U0.Sorts, lm2 hA, rfl⟩

theorem SubSortAt_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    {A s : TarskiSet.{u}} (hA : isMSSubset U0 A) (hs : s ∈ S.carrier) :
    SubSortAt U0 A s ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty _ (h ▸ sorts_apply_mem_SubSortAt hA hs)

/-- Mizar MSUALG_2:def 14: `MSSubSort(A)`. -/
noncomputable def MSSubSort {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u}) :
    TarskiSet.{u} :=
  PBOOLE.msLambda S.carrier fun s => SETFAM_1.meet (SubSortAt U0 A s)

theorem def14 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A s : TarskiSet.{u}}
    (hs : s ∈ S.carrier) :
    FUNCT_1.apply (MSSubSort U0 A) s = SETFAM_1.meet (SubSortAt U0 A s) :=
  PBOOLE.msLambda_apply _ hs

theorem MSSubSort_isMSSubset {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    {A : TarskiSet.{u}} (hA : isMSSubset U0 A) : isMSSubset U0 (MSSubSort U0 A) :=
  ⟨PBOOLE.msLambda_isManySortedSet _ _, fun s hs => by
    rw [def14 hs]; exact SETFAM_1.th3 (sorts_apply_mem_SubSortAt hA hs)⟩

/-- Componentwise form of Th15: `(Constants(U0) \/ A).s ⊆ Z` for every `Z ∈ SubSort(A,s)`. -/
theorem unionConst_sub_of_mem_SubSortAt {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    {A s Z : TarskiSet.{u}} (hs : s ∈ S.carrier) (hZ : Z ∈ SubSortAt U0 A s) :
    FUNCT_1.apply (PBOOLE.msUnion S.carrier (Constants U0) A) s ⊆ Z := by
  rcases (def13 hs).mp hZ with ⟨B, hB, rfl⟩
  have h := def10.mp hB
  rw [PBOOLE.def4 hs]
  have h16 := PBOOLE.th16 h.2.2.2.1 h.2.2.2.2 s hs
  rwa [PBOOLE.def4 hs] at h16

/-- Mizar MSUALG_2:15 (Th15): `Constants(U0) \/ A c= MSSubSort(A)`. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hA : isMSSubset U0 A) :
    PBOOLE.msSub S.carrier (PBOOLE.msUnion S.carrier (Constants U0) A) (MSSubSort U0 A) := by
  intro s hs
  rw [def14 hs]
  exact SETFAM_1.th5 (SubSortAt_nonEmpty hA hs) fun Z hZ => unionConst_sub_of_mem_SubSortAt hs hZ

/-- Mizar MSUALG_2:16 (Th16). -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hA : isMSSubset U0 A)
    (hne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (PBOOLE.msUnion S.carrier (Constants U0) A)) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (MSSubSort U0 A) := by
  intro hmem
  have hms := (MSSubSort_isMSSubset hA).1
  rcases (FUNCT_1.def3 hms.1.2).mp hmem with ⟨s, hs, heq⟩
  have hs' : s ∈ S.carrier := hms.2 ▸ hs
  have hU := PBOOLE.msUnion_isManySortedSet S.carrier (Constants U0) A
  have hUs_ne : FUNCT_1.apply (PBOOLE.msUnion S.carrier (Constants U0) A) s ≠ ∅ := fun h =>
    hne (h ▸ (FUNCT_1.def3 hU.1.2).mpr ⟨s, hU.2.symm ▸ hs', rfl⟩)
  have hex : ∃ x, x ∈ FUNCT_1.apply (PBOOLE.msUnion S.carrier (Constants U0) A) s :=
    Classical.byContradiction fun h => hUs_ne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => h ⟨x, hx⟩)
  rcases hex with ⟨x, hx⟩
  have hsub := th15 hA s hs'
  rw [def14 hs'] at hsub
  exact not_mem_empty x ((heq.trans (def14 hs')).symm ▸ hsub x hx)

/-- `MSSubSort(A) c= B` whenever `B ∈ SubSort(A)`. -/
theorem MSSubSort_sub_of_mem {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    {A B : TarskiSet.{u}} (hB : B ∈ SubSort U0 A) : PBOOLE.msSub S.carrier (MSSubSort U0 A) B := by
  intro s hs
  rw [def14 hs]
  exact SETFAM_1.th3 ((def13 hs).mpr ⟨B, hB, rfl⟩)

/-- Mizar MSUALG_2:17 (Th17). -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A B o : TarskiSet.{u}}
    (hA : isMSSubset U0 A) (hB : B ∈ SubSort U0 A) (ho : o ∈ S.carrier') :
    FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (MSSubSort U0 A))) o ⊆
    FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier B)) o :=
  th2 (MSSubSort_isMSSubset hA).1 (def10.mp hB).2.1.1 (MSSubSort_sub_of_mem hB) ho

/-- Mizar MSUALG_2:18 (Th18). -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A B o : TarskiSet.{u}}
    (hA : isMSSubset U0 A)
    (hB : B ∈ SubSort U0 A) (ho : o ∈ S.carrier') :
    RELAT_1.rng (operRestrict U0 (MSSubSort U0 A) o) ⊆
      FUNCT_1.apply (RELAT_1.comp S.ResultSort B) o := by
  have hsub := th17 hA hB ho
  have heq : operRestrict U0 (MSSubSort U0 A) o = RELAT_1.restrict (operRestrict U0 B o)
      (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier (MSSubSort U0 A))) o) :=
    ((RELAT_1.th71 (R := MSUALG_1.Den o U0)).trans (congrArg (RELAT_1.restrict (MSUALG_1.Den o U0))
      ((XBOOLE_0.inter_comm _ _).trans (XBOOLE_1.th28 hsub)))).symm
  have h1 : RELAT_1.rng (operRestrict U0 (MSSubSort U0 A) o) ⊆ RELAT_1.rng (operRestrict U0 B o) := by
    rw [heq]; exact RELAT_1.th70
  have hcl : isClosedOn U0 B o := (def10.mp hB).2.2.1 o ho
  exact XBOOLE_1.th1 h1 hcl

/-- Mizar MSUALG_2:19 (Th19). -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) (ho : o ∈ S.carrier') :
    RELAT_1.rng (operRestrict U0 (MSSubSort U0 A) o) ⊆
      FUNCT_1.apply (RELAT_1.comp S.ResultSort (MSSubSort U0 A)) o := by
  intro x hx
  have hr : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  rw [msResult_eq hSne (MSSubSort_isMSSubset hA).1 ho, def14 hr]
  refine (SETFAM_1.def1 (SubSortAt_nonEmpty hA hr)).mpr fun X hX => ?_
  rcases (def13 hr).mp hX with ⟨B, hB, rfl⟩
  have hxB := th18 hA hB ho x hx
  rwa [msResult_eq hSne (def10.mp hB).2.1.1 ho] at hxB

/-- Mizar MSUALG_2:20 (Th20): `MSSubSort(A)` is opers_closed and `A c= MSSubSort(A)`. -/
theorem th20 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) :
    isOpersClosed U0 (MSSubSort U0 A) ∧ PBOOLE.msSub S.carrier A (MSSubSort U0 A) :=
  ⟨fun o ho => th19 hSne hA ho,
    PBOOLE.th13 (PBOOLE.th14 (I := S.carrier) (X := A) (Y := Constants U0) |> fun h => by
      rw [PBOOLE.msUnion_comm]; exact h) (th15 hA)⟩


/-! ## Section 5: Operations on Subalgebras of a Many Sorted Algebra (Def15–Def18, Th21–Th28) -/

/-- Mizar MSUALG_2:def 15: `U0|A`, the subalgebra of `U0` on an opers-closed MSSubset `A`. -/
noncomputable def restrictAlg {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hA : isMSSubset U0 A) (hcl : isOpersClosed U0 A) : MSUALG_1.MSAlgebra S where
  Sorts := A
  sorts_ms := hA.1
  Charact := Opers U0 A
  charact_msf := Opers_isManySortedFunctionOf hA hcl

theorem restrictAlg_Sorts {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hA : isMSSubset U0 A) (hcl : isOpersClosed U0 A) : (restrictAlg U0 A hA hcl).Sorts = A := rfl

theorem restrictAlg_Charact {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hA : isMSSubset U0 A) (hcl : isOpersClosed U0 A) : (restrictAlg U0 A hA hcl).Charact = Opers U0 A := rfl

theorem restrictAlg_isMSSubAlgebra {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hA : isMSSubset U0 A) (hcl : isOpersClosed U0 A) : isMSSubAlgebra U0 (restrictAlg U0 A hA hcl) :=
  ⟨hA, hcl, rfl⟩

/-- The Denotation of an operation in a subalgebra is the restricted operation of the ambient algebra. -/
theorem Den_of_sub {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S} {o : TarskiSet.{u}}
    (h1 : isMSSubAlgebra U0 U1) (ho : o ∈ S.carrier') :
    MSUALG_1.Den o U1 = operRestrict U0 U1.Sorts o := by
  unfold MSUALG_1.Den; rw [h1.2.2, def8 ho]

/-- Restriction of a restricted operation. -/
theorem operRestrict_restrict {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    {B C o : TarskiSet.{u}}
    (h : FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier C)) o ⊆
      FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier B)) o) :
    RELAT_1.restrict (operRestrict U0 B o)
      (FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier C)) o) =
      operRestrict U0 C o :=
  (RELAT_1.th71 (R := MSUALG_1.Den o U0)).trans (congrArg (RELAT_1.restrict (MSUALG_1.Den o U0))
    ((XBOOLE_0.inter_comm _ _).trans (XBOOLE_1.th28 h)))

/-- The intersection of the argument sets of two MSSubsets. -/
theorem msArgs_inter {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {B1 B2 o : TarskiSet.{u}}
    (h1 : isMSSubset U0 B1) (h2 : isMSSubset U0 B2) (ho : o ∈ S.carrier') :
    FUNCT_1.apply (RELAT_1.comp S.Arity
        (FINSEQ_2.manySortedProd S.carrier (PBOOLE.msInter S.carrier B1 B2))) o =
      FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier B1)) o ∩
      FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier B2)) o := by
  have hI := PBOOLE.msInter_isManySortedSet S.carrier B1 B2
  rw [msArgs_eq ho, msArgs_eq ho, msArgs_eq ho]
  exact th1 h1.1 h2.1 (MSUALG_1.theArityOf_mem ho)

/-- The result set of an intersection of MSSubsets. -/
theorem msResult_inter {S : MSUALG_1.ManySortedSign.{u}} {_U0 : MSUALG_1.MSAlgebra S} {B1 B2 o : TarskiSet.{u}} (hB1 : PBOOLE.isManySortedSet S.carrier B1)
    (hB2 : PBOOLE.isManySortedSet S.carrier B2)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier') :
    FUNCT_1.apply (RELAT_1.comp S.ResultSort (PBOOLE.msInter S.carrier B1 B2)) o =
      FUNCT_1.apply (RELAT_1.comp S.ResultSort B1) o ∩ FUNCT_1.apply (RELAT_1.comp S.ResultSort B2) o := by
  have hr : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  rw [msResult_eq hSne (PBOOLE.msInter_isManySortedSet _ _ _) ho, msResult_eq hSne hB1 ho,
    msResult_eq hSne hB2 ho, PBOOLE.def5 hr]

theorem msInter_isMSSubset {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {B1 B2 : TarskiSet.{u}}
    (h1 : isMSSubset U0 B1) (_h2 : isMSSubset U0 B2) :
    isMSSubset U0 (PBOOLE.msInter S.carrier B1 B2) :=
  ⟨PBOOLE.msInter_isManySortedSet _ _ _, fun s hs => by
    rw [PBOOLE.def5 hs]; exact XBOOLE_1.th1 (fun x hx => ((XBOOLE_0.def4 _ _ x).mp hx).1) (h1.2 s hs)⟩

/-- The intersection of two opers-closed MSSubsets is opers-closed. -/
theorem msInter_isOpersClosed {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    isOpersClosed U0 (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) := by
  intro o ho
  have hs1 := th2 (PBOOLE.msInter_isManySortedSet S.carrier U1.Sorts U2.Sorts) U1.sorts_ms
    (PBOOLE.th15 (I := S.carrier) (X := U1.Sorts) (Y := U2.Sorts)) ho
  have hsub2 : PBOOLE.msSub S.carrier (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) U2.Sorts := by
    rw [PBOOLE.msInter_comm]; exact PBOOLE.th15
  have hs2 := th2 (PBOOLE.msInter_isManySortedSet S.carrier U1.Sorts U2.Sorts) U2.sorts_ms hsub2 ho
  have hr1 : RELAT_1.rng (operRestrict U0 (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) o) ⊆
      FUNCT_1.apply (RELAT_1.comp S.ResultSort U1.Sorts) o := by
    have e := operRestrict_restrict (U0 := U0) (B := U1.Sorts) hs1
    have hle : RELAT_1.rng (operRestrict U0 (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) o) ⊆
        RELAT_1.rng (operRestrict U0 U1.Sorts o) := by
      rw [← e]; exact RELAT_1.th70
    exact XBOOLE_1.th1 hle (h1.2.1 o ho)
  have hr2 : RELAT_1.rng (operRestrict U0 (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) o) ⊆
      FUNCT_1.apply (RELAT_1.comp S.ResultSort U2.Sorts) o := by
    have e := operRestrict_restrict (U0 := U0) (B := U2.Sorts) hs2
    have hle : RELAT_1.rng (operRestrict U0 (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) o) ⊆
        RELAT_1.rng (operRestrict U0 U2.Sorts o) := by
      rw [← e]; exact RELAT_1.th70
    exact XBOOLE_1.th1 hle (h2.2.1 o ho)
  change RELAT_1.rng (operRestrict U0 (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) o) ⊆ _
  rw [msResult_inter (_U0 := U0) (B1 := U1.Sorts) (B2 := U2.Sorts) U1.sorts_ms U2.sorts_ms hSne ho]
  exact fun x hx => (XBOOLE_0.def4 _ _ x).mpr ⟨hr1 x hx, hr2 x hx⟩

/-- Mizar MSUALG_2:def 16: `U1 /\ U2`, the meet of two subalgebras. -/
noncomputable def meetAlg {S : MSUALG_1.ManySortedSign.{u}} (U0 U1 U2 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    MSUALG_1.MSAlgebra S :=
  restrictAlg U0 (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) (msInter_isMSSubset h1.1 h2.1)
    (msInter_isOpersClosed hSne h1 h2)

theorem def16 {S : MSUALG_1.ManySortedSign.{u}} (U0 U1 U2 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    (meetAlg U0 U1 U2 hSne h1 h2).Sorts = PBOOLE.msInter S.carrier U1.Sorts U2.Sorts ∧
    isOpersClosed U0 (meetAlg U0 U1 U2 hSne h1 h2).Sorts ∧
    (meetAlg U0 U1 U2 hSne h1 h2).Charact = Opers U0 (meetAlg U0 U1 U2 hSne h1 h2).Sorts :=
  ⟨rfl, msInter_isOpersClosed hSne h1 h2, rfl⟩

theorem meetAlg_isMSSubAlgebra {S : MSUALG_1.ManySortedSign.{u}} (U0 U1 U2 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    isMSSubAlgebra U0 (meetAlg U0 U1 U2 hSne h1 h2) :=
  restrictAlg_isMSSubAlgebra _ _ _ _

/-- Mizar MSUALG_2:def 17: `GenMSAlg(A)`, the subalgebra generated by an MSSubset `A`. -/
noncomputable def GenMSAlg {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) : MSUALG_1.MSAlgebra S :=
  restrictAlg U0 (MSSubSort U0 A) (MSSubSort_isMSSubset hA) (th20 hSne hA).1

theorem GenMSAlg_Sorts {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) :
    (GenMSAlg U0 A hSne hA).Sorts = MSSubSort U0 A := rfl

theorem GenMSAlg_isMSSubAlgebra {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) :
    isMSSubAlgebra U0 (GenMSAlg U0 A hSne hA) :=
  restrictAlg_isMSSubAlgebra _ _ _ _

/-- `A` is an MSSubset of `GenMSAlg(A)`. -/
theorem subset_GenMSAlg {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (A : TarskiSet.{u})
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) :
    PBOOLE.msSub S.carrier A (GenMSAlg U0 A hSne hA).Sorts :=
  (th20 hSne hA).2

/-- `GenMSAlg(A)` is contained in every subalgebra containing `A`. -/
theorem GenMSAlg_least {S : MSUALG_1.ManySortedSign.{u}} {U0 U2 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) (h2 : isMSSubAlgebra U0 U2)
    (hA2 : PBOOLE.msSub S.carrier A U2.Sorts) :
    isMSSubAlgebra U2 (GenMSAlg U0 A hSne hA) := by
  have hC : PBOOLE.msSub S.carrier (Constants U0) U2.Sorts := (th10 hSne h2).2
  have hB : U2.Sorts ∈ SubSort U0 A := (th13 h2.1).mpr ⟨h2.2.1, hC, hA2⟩
  exact th8 (GenMSAlg_isMSSubAlgebra U0 A hSne hA) h2 (MSSubSort_sub_of_mem hB)

/-- Mizar MSUALG_2:21 (Th21). -/
theorem th21 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hB : isMSSubset U0 B) (hBeq : B = U0.Sorts) :
    GenMSAlg U0 B hSne hB = U0 := by
  have hG := GenMSAlg_isMSSubAlgebra U0 B hSne hB
  have hsub : PBOOLE.msSub S.carrier U0.Sorts (GenMSAlg U0 B hSne hB).Sorts := hBeq ▸ subset_GenMSAlg U0 B hSne hB
  have hS : (GenMSAlg U0 B hSne hB).Sorts = U0.Sorts :=
    PBOOLE.th146 hG.1.1 U0.sorts_ms hG.1.2 hsub
  have hC : (GenMSAlg U0 B hSne hB).Charact = U0.Charact := by
    show Opers U0 (MSSubSort U0 B) = U0.Charact
    rw [show MSSubSort U0 B = U0.Sorts from hS]
    exact th4 U0
  rcases hW : GenMSAlg U0 B hSne hB with ⟨⟨s1, _⟩, c1, _⟩
  rcases U0 with ⟨⟨s2, _⟩, c2, _⟩
  rw [hW] at hS hC
  simp only at hS hC
  subst hS; subst hC; rfl

/-- Mizar MSUALG_2:22 (Th22). -/
theorem th22 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S} {B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hB : isMSSubset U0 B) (h1 : isMSSubAlgebra U0 U1)
    (hBeq : B = U1.Sorts) :
    GenMSAlg U0 B hSne hB = U1 := by
  have hBU1 : PBOOLE.msSub S.carrier B U1.Sorts := hBeq ▸ PBOOLE.msSub_refl _ _
  have hle := GenMSAlg_least hSne hB h1 hBU1
  have hU1G : isMSSubAlgebra (GenMSAlg U0 B hSne hB) U1 :=
    th8 h1 (GenMSAlg_isMSSubAlgebra U0 B hSne hB) (hBeq ▸ subset_GenMSAlg U0 B hSne hB)
  exact th7 hle hU1G

/-- Mizar MSUALG_2:23 (Th23). -/
theorem th23 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) :
    meetAlg U0 (GenMSAlg U0 (Constants U0) hSne (Constants_isMSSubset U0)) U1 hSne
      (GenMSAlg_isMSSubAlgebra _ _ _ _) h1 =
    GenMSAlg U0 (Constants U0) hSne (Constants_isMSSubset U0) := by
  have hG := GenMSAlg_isMSSubAlgebra U0 (Constants U0) hSne (Constants_isMSSubset U0)
  have hGU1 : isMSSubAlgebra U1 (GenMSAlg U0 (Constants U0) hSne (Constants_isMSSubset U0)) :=
    GenMSAlg_least hSne (Constants_isMSSubset U0) h1 (th10 hSne h1).2
  have hS : (meetAlg U0 (GenMSAlg U0 (Constants U0) hSne (Constants_isMSSubset U0)) U1 hSne hG h1).Sorts =
      (GenMSAlg U0 (Constants U0) hSne (Constants_isMSSubset U0)).Sorts :=
    PBOOLE.th23 hG.1.1 hGU1.1.2
  exact th9 (meetAlg_isMSSubAlgebra _ _ _ _ _ _) hG hS

/-- The pointwise union of the sorts of two subalgebras is an MSSubset. -/
theorem msUnion_sorts_isMSSubset {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    isMSSubset U0 (PBOOLE.msUnion S.carrier U1.Sorts U2.Sorts) :=
  ⟨PBOOLE.msUnion_isManySortedSet _ _ _, PBOOLE.th16 h1.1.2 h2.1.2⟩

/-- Mizar MSUALG_2:def 18: `U1 "\/" U2`, the join of two subalgebras. -/
noncomputable def joinAlg {S : MSUALG_1.ManySortedSign.{u}} (U0 U1 U2 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    MSUALG_1.MSAlgebra S :=
  GenMSAlg U0 (PBOOLE.msUnion S.carrier U1.Sorts U2.Sorts) hSne (msUnion_sorts_isMSSubset h1 h2)

theorem def18 {S : MSUALG_1.ManySortedSign.{u}} (U0 U1 U2 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    joinAlg U0 U1 U2 hSne h1 h2 =
      GenMSAlg U0 (PBOOLE.msUnion S.carrier U1.Sorts U2.Sorts) hSne (msUnion_sorts_isMSSubset h1 h2) := rfl

theorem joinAlg_isMSSubAlgebra {S : MSUALG_1.ManySortedSign.{u}} (U0 U1 U2 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    isMSSubAlgebra U0 (joinAlg U0 U1 U2 hSne h1 h2) :=
  GenMSAlg_isMSSubAlgebra _ _ _ _


/-- Generated subalgebras are monotone in the generating MSSubset. -/
theorem GenMSAlg_mono {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) (hB : isMSSubset U0 B)
    (hAB : PBOOLE.msSub S.carrier A B) :
    PBOOLE.msSub S.carrier (GenMSAlg U0 A hSne hA).Sorts (GenMSAlg U0 B hSne hB).Sorts :=
  (GenMSAlg_least hSne hA (GenMSAlg_isMSSubAlgebra U0 B hSne hB)
    (PBOOLE.th13 hAB (subset_GenMSAlg U0 B hSne hB))).1.2

/-- Mizar MSUALG_2:24 (Th24). -/
theorem th24 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S} {A B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1)
    (hA : isMSSubset U0 A) (hB : isMSSubset U0 B)
    (hBeq : B = PBOOLE.msUnion S.carrier A U1.Sorts) :
    joinAlg U0 (GenMSAlg U0 A hSne hA) U1 hSne (GenMSAlg_isMSSubAlgebra _ _ _ _) h1 =
      GenMSAlg U0 B hSne hB := by
  have hGA := GenMSAlg_isMSSubAlgebra U0 A hSne hA
  have hGB := GenMSAlg_isMSSubAlgebra U0 B hSne hB
  have hb : isMSSubset U0 (PBOOLE.msUnion S.carrier (GenMSAlg U0 A hSne hA).Sorts U1.Sorts) :=
    msUnion_sorts_isMSSubset hGA h1
  have hJ : joinAlg U0 (GenMSAlg U0 A hSne hA) U1 hSne hGA h1 = GenMSAlg U0 _ hSne hb := rfl
  -- a ⊆ Sorts (GenMSAlg B)
  have hAB : PBOOLE.msSub S.carrier A B := hBeq ▸ PBOOLE.th14
  have haB : PBOOLE.msSub S.carrier (GenMSAlg U0 A hSne hA).Sorts (GenMSAlg U0 B hSne hB).Sorts :=
    GenMSAlg_mono hSne hA hB hAB
  have hu1B : PBOOLE.msSub S.carrier U1.Sorts B := by
    rw [hBeq, PBOOLE.msUnion_comm]; exact PBOOLE.th14
  have hu1GB : PBOOLE.msSub S.carrier U1.Sorts (GenMSAlg U0 B hSne hB).Sorts :=
    PBOOLE.th13 hu1B (subset_GenMSAlg U0 B hSne hB)
  have hbGB : PBOOLE.msSub S.carrier (PBOOLE.msUnion S.carrier (GenMSAlg U0 A hSne hA).Sorts U1.Sorts)
      (GenMSAlg U0 B hSne hB).Sorts := PBOOLE.th16 haB hu1GB
  have hle1 : isMSSubAlgebra (GenMSAlg U0 B hSne hB) (GenMSAlg U0 _ hSne hb) :=
    GenMSAlg_least hSne hb hGB hbGB
  -- B ⊆ Sorts (join)
  have hbu : PBOOLE.msSub S.carrier (PBOOLE.msUnion S.carrier (GenMSAlg U0 A hSne hA).Sorts U1.Sorts)
      (GenMSAlg U0 _ hSne hb).Sorts := subset_GenMSAlg U0 _ hSne hb
  have hBbu : PBOOLE.msSub S.carrier B
      (PBOOLE.msUnion S.carrier (GenMSAlg U0 A hSne hA).Sorts U1.Sorts) := by
    rw [hBeq]; exact PBOOLE.th20 (subset_GenMSAlg U0 A hSne hA) (PBOOLE.msSub_refl _ _)
  have hle2 : isMSSubAlgebra (GenMSAlg U0 _ hSne hb) (GenMSAlg U0 B hSne hB) :=
    GenMSAlg_least hSne hB (GenMSAlg_isMSSubAlgebra U0 _ hSne hb) (PBOOLE.th13 hBbu hbu)
  rw [hJ]
  exact th7 hle1 hle2

/-- Mizar MSUALG_2:25 (Th25). -/
theorem th25 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 : MSUALG_1.MSAlgebra S} {B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1)
    (hB : isMSSubset U0 B) (hBeq : B = U0.Sorts) :
    joinAlg U0 (GenMSAlg U0 B hSne hB) U1 hSne (GenMSAlg_isMSSubAlgebra _ _ _ _) h1 =
      GenMSAlg U0 B hSne hB := by
  have h : B = PBOOLE.msUnion S.carrier B U1.Sorts :=
    ((PBOOLE.msUnion_comm _ _ _).trans (PBOOLE.th22 hB.1 (hBeq.symm ▸ h1.1.2))).symm
  exact th24 hSne h1 hB hB h

/-- Mizar MSUALG_2:26 (Th26): commutativity of the join. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    joinAlg U0 U1 U2 hSne h1 h2 = joinAlg U0 U2 U1 hSne h2 h1 := by
  have hc : PBOOLE.msUnion S.carrier U1.Sorts U2.Sorts = PBOOLE.msUnion S.carrier U2.Sorts U1.Sorts :=
    PBOOLE.msUnion_comm _ _ _
  show GenMSAlg U0 _ hSne _ = GenMSAlg U0 _ hSne _
  congr 1

/-- Mizar MSUALG_2:27 (Th27): absorption `U1 /\ (U1 "\/" U2) = U1`. -/
theorem th27 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    meetAlg U0 U1 (joinAlg U0 U1 U2 hSne h1 h2) hSne h1 (joinAlg_isMSSubAlgebra _ _ _ _ _ _) = U1 := by
  have hJ := joinAlg_isMSSubAlgebra U0 U1 U2 hSne h1 h2
  have hA := msUnion_sorts_isMSSubset h1 h2
  have hAJ : PBOOLE.msSub S.carrier (PBOOLE.msUnion S.carrier U1.Sorts U2.Sorts)
      (joinAlg U0 U1 U2 hSne h1 h2).Sorts := subset_GenMSAlg U0 _ hSne hA
  have h1J : PBOOLE.msSub S.carrier U1.Sorts (joinAlg U0 U1 U2 hSne h1 h2).Sorts :=
    PBOOLE.th13 PBOOLE.th14 hAJ
  have hS : (meetAlg U0 U1 (joinAlg U0 U1 U2 hSne h1 h2) hSne h1 hJ).Sorts = U1.Sorts :=
    PBOOLE.th146 (msInter_isMSSubset h1.1 hJ.1).1 U1.sorts_ms
      (by show PBOOLE.msSub S.carrier (PBOOLE.msInter S.carrier U1.Sorts _) _; exact PBOOLE.th15)
      (PBOOLE.th17 (PBOOLE.msSub_refl _ _) h1J)
  exact th9 (meetAlg_isMSSubAlgebra _ _ _ _ _ _) h1 hS

/-- Mizar MSUALG_2:28 (Th28): absorption `(U1 /\ U2) "\/" U2 = U2`. -/
theorem th28 {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    joinAlg U0 (meetAlg U0 U1 U2 hSne h1 h2) U2 hSne (meetAlg_isMSSubAlgebra _ _ _ _ _ _) h2 = U2 := by
  have hM := meetAlg_isMSSubAlgebra U0 U1 U2 hSne h1 h2
  have hsub : PBOOLE.msSub S.carrier (meetAlg U0 U1 U2 hSne h1 h2).Sorts U2.Sorts := by
    show PBOOLE.msSub S.carrier (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) _
    rw [PBOOLE.msInter_comm]; exact PBOOLE.th15
  have hU : PBOOLE.msUnion S.carrier (meetAlg U0 U1 U2 hSne h1 h2).Sorts U2.Sorts = U2.Sorts :=
    PBOOLE.th22 h2.1.1 hsub
  have hJ : joinAlg U0 (meetAlg U0 U1 U2 hSne h1 h2) U2 hSne hM h2 =
      GenMSAlg U0 (PBOOLE.msUnion S.carrier (meetAlg U0 U1 U2 hSne h1 h2).Sorts U2.Sorts) hSne
        (msUnion_sorts_isMSSubset hM h2) := rfl
  rw [hJ]
  have := th22 hSne (msUnion_sorts_isMSSubset hM h2) h2 hU
  exact this


/-! ## Section 6: The Lattice of SubAlgebras of a Many Sorted Algebra (Def19–Def21, Th29–Th35) -/

/-- Encoding of an MSAlgebra as the Kuratowski pair `[the Sorts, the Charact]`. -/
noncomputable def code {S : MSUALG_1.ManySortedSign.{u}} (U : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  TARSKI.pair U.Sorts U.Charact

theorem code_injective {S : MSUALG_1.ManySortedSign.{u}} {U V : MSUALG_1.MSAlgebra S} (h : code U = code V) :
    U = V := by
  have h' := TARSKI.pair_inj.mp h
  rcases U with ⟨⟨s1, _⟩, c1, _⟩; rcases V with ⟨⟨s2, _⟩, c2, _⟩
  simp only at h'
  obtain ⟨hs, hc⟩ := h'
  subst hs; subst hc; rfl

/-- Mizar MSUALG_2:def 19: `MSSub(U0)`, the set of (codes of) subalgebras of `U0`. -/
noncomputable def MSSub {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) : TarskiSet.{u} :=
  RELAT_1.rng (PBOOLE.msLambda (SubSortAll U0) fun B => TARSKI.pair B (Opers U0 B))

theorem mem_MSSub_iff {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {x : TarskiSet.{u}} :
    x ∈ MSSub U0 ↔ ∃ U : MSUALG_1.MSAlgebra S, isMSSubAlgebra U0 U ∧ x = code U := by
  have hL := PBOOLE.msLambda_isManySortedSet (SubSortAll U0) fun B => TARSKI.pair B (Opers U0 B)
  constructor
  · intro hx
    rcases (FUNCT_1.def3 hL.1.2).mp hx with ⟨B, hB, rfl⟩
    have hB' : B ∈ SubSortAll U0 := hL.2 ▸ hB
    have h := def11.mp hB'
    refine ⟨restrictAlg U0 B h.2.1 h.2.2, restrictAlg_isMSSubAlgebra _ _ _ _, ?_⟩
    rw [PBOOLE.msLambda_apply _ hB']
    rfl
  · rintro ⟨U, hU, rfl⟩
    have hB : U.Sorts ∈ SubSortAll U0 := (th14 hU.1).mpr hU.2.1
    refine (FUNCT_1.def3 hL.1.2).mpr ⟨U.Sorts, hL.2.symm ▸ hB, ?_⟩
    rw [PBOOLE.msLambda_apply _ hB]
    show code U = TARSKI.pair U.Sorts (Opers U0 U.Sorts)
    show TARSKI.pair U.Sorts U.Charact = TARSKI.pair U.Sorts (Opers U0 U.Sorts)
    rw [hU.2.2]

theorem code_mem_MSSub {S : MSUALG_1.ManySortedSign.{u}} {U0 U : MSUALG_1.MSAlgebra S}
    (hU : isMSSubAlgebra U0 U) : code U ∈ MSSub U0 :=
  mem_MSSub_iff.mpr ⟨U, hU, rfl⟩

theorem MSSub_nonEmpty {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) :
    MSSub U0 ≠ (∅ : TarskiSet.{u}) :=
  fun h => not_mem_empty _ (h ▸ code_mem_MSSub (lm1 U0))

open Classical in
/-- The subalgebra of `U0` encoded by `x` (default `U0` if `x` encodes none). -/
noncomputable def decode {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (x : TarskiSet.{u}) :
    MSUALG_1.MSAlgebra S :=
  if h : ∃ U : MSUALG_1.MSAlgebra S, isMSSubAlgebra U0 U ∧ x = code U then Classical.choose h else U0

theorem decode_code {S : MSUALG_1.ManySortedSign.{u}} {U0 U : MSUALG_1.MSAlgebra S}
    (hU : isMSSubAlgebra U0 U) : decode U0 (code U) = U := by
  have hex : ∃ V : MSUALG_1.MSAlgebra S, isMSSubAlgebra U0 V ∧ code U = code V := ⟨U, hU, rfl⟩
  unfold decode
  rw [dite_eq_left hex]
  exact (code_injective (Classical.choose_spec hex).2).symm

theorem decode_isMSSubAlgebra_all {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S) (x : TarskiSet.{u}) :
    isMSSubAlgebra U0 (decode U0 x) := by
  unfold decode
  by_cases hex : ∃ U : MSUALG_1.MSAlgebra S, isMSSubAlgebra U0 U ∧ x = code U
  · rw [dite_eq_left hex]; exact (Classical.choose_spec hex).1
  · rw [dite_eq_right hex]; exact lm1 U0

theorem decode_isMSSubAlgebra {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {x : TarskiSet.{u}}
    (hx : x ∈ MSSub U0) : isMSSubAlgebra U0 (decode U0 x) := by
  have hex := mem_MSSub_iff.mp hx
  unfold decode
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).1

theorem code_decode {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {x : TarskiSet.{u}}
    (hx : x ∈ MSSub U0) : code (decode U0 x) = x := by
  have hex := mem_MSSub_iff.mp hx
  unfold decode
  rw [dite_eq_left hex]
  exact (Classical.choose_spec hex).2.symm

/-- Value of the join operation on a pair. -/
noncomputable def joinVal {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (p : TarskiSet.{u}) : TarskiSet.{u} :=
  code (joinAlg U0 (decode U0 (XTUPLE_0.fst p)) (decode U0 (XTUPLE_0.snd p)) hSne
    (decode_isMSSubAlgebra_all U0 _) (decode_isMSSubAlgebra_all U0 _))

/-- Value of the meet operation on a pair. -/
noncomputable def meetVal {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (p : TarskiSet.{u}) : TarskiSet.{u} :=
  code (meetAlg U0 (decode U0 (XTUPLE_0.fst p)) (decode U0 (XTUPLE_0.snd p)) hSne
    (decode_isMSSubAlgebra_all U0 _) (decode_isMSSubAlgebra_all U0 _))

/-- Mizar MSUALG_2:def 20: `MSAlg_join(U0)`. -/
noncomputable def MSAlgJoin {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product (MSSub U0) (MSSub U0)) (joinVal U0 hSne)

/-- Mizar MSUALG_2:def 21: `MSAlg_meet(U0)`. -/
noncomputable def MSAlgMeet {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : TarskiSet.{u} :=
  PBOOLE.msLambda (ZFMISC_1.product (MSSub U0) (MSSub U0)) (meetVal U0 hSne)

/-- The join depends only on the two subalgebras. -/
theorem joinAlg_congr {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 U1' U2' : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2)
    (h1' : isMSSubAlgebra U0 U1') (h2' : isMSSubAlgebra U0 U2') (e1 : U1 = U1') (e2 : U2 = U2') :
    joinAlg U0 U1 U2 hSne h1 h2 = joinAlg U0 U1' U2' hSne h1' h2' := by
  subst e1; subst e2; rfl

/-- The meet depends only on the two subalgebras. -/
theorem meetAlg_congr {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 U1' U2' : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2)
    (h1' : isMSSubAlgebra U0 U1') (h2' : isMSSubAlgebra U0 U2') (e1 : U1 = U1') (e2 : U2 = U2') :
    meetAlg U0 U1 U2 hSne h1 h2 = meetAlg U0 U1' U2' hSne h1' h2' := by
  subst e1; subst e2; rfl

theorem joinVal_pair {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    joinVal U0 hSne (TARSKI.pair (code U1) (code U2)) = code (joinAlg U0 U1 U2 hSne h1 h2) := by
  unfold joinVal
  exact congrArg code (joinAlg_congr hSne _ _ h1 h2
    ((congrArg (decode U0) (XTUPLE_0.fst_pair (code U1) (code U2))).trans (decode_code h1))
    ((congrArg (decode U0) (XTUPLE_0.snd_pair (code U1) (code U2))).trans (decode_code h2)))

theorem meetVal_pair {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    meetVal U0 hSne (TARSKI.pair (code U1) (code U2)) = code (meetAlg U0 U1 U2 hSne h1 h2) := by
  unfold meetVal
  exact congrArg code (meetAlg_congr hSne _ _ h1 h2
    ((congrArg (decode U0) (XTUPLE_0.fst_pair (code U1) (code U2))).trans (decode_code h1))
    ((congrArg (decode U0) (XTUPLE_0.snd_pair (code U1) (code U2))).trans (decode_code h2)))

theorem pair_code_mem {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    TARSKI.pair (code U1) (code U2) ∈ ZFMISC_1.product (MSSub U0) (MSSub U0) :=
  ZFMISC_1.th87.mpr ⟨code_mem_MSSub h1, code_mem_MSSub h2⟩

/-- Def20 applied to codes of subalgebras. -/
theorem MSAlgJoin_apply {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair (code U1) (code U2)) = code (joinAlg U0 U1 U2 hSne h1 h2) := by
  rw [MSAlgJoin, PBOOLE.msLambda_apply _ (pair_code_mem h1 h2)]
  exact joinVal_pair hSne h1 h2

/-- Def21 applied to codes of subalgebras. -/
theorem MSAlgMeet_apply {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair (code U1) (code U2)) = code (meetAlg U0 U1 U2 hSne h1 h2) := by
  rw [MSAlgMeet, PBOOLE.msLambda_apply _ (pair_code_mem h1 h2)]
  exact meetVal_pair hSne h1 h2

theorem joinVal_mem {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {p : TarskiSet.{u}}
    (_hp : p ∈ ZFMISC_1.product (MSSub U0) (MSSub U0)) : joinVal U0 hSne p ∈ MSSub U0 := by
  unfold joinVal
  exact code_mem_MSSub (joinAlg_isMSSubAlgebra _ _ _ _ _ _)

theorem meetVal_mem {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {p : TarskiSet.{u}}
    (_hp : p ∈ ZFMISC_1.product (MSSub U0) (MSSub U0)) : meetVal U0 hSne p ∈ MSSub U0 := by
  unfold meetVal
  exact code_mem_MSSub (meetAlg_isMSSubAlgebra _ _ _ _ _ _)

theorem MSAlgJoin_isBinOp {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : BINOP_1.isBinOp (MSAlgJoin U0 hSne) (MSSub U0) := by
  have hL := PBOOLE.msLambda_isManySortedSet (ZFMISC_1.product (MSSub U0) (MSSub U0)) (joinVal U0 hSne)
  refine FUNCT_2.functionOf_of hL.1 hL.2 ?_
  intro y hy
  rcases (FUNCT_1.def3 hL.1.2).mp hy with ⟨p, hp, rfl⟩
  rw [PBOOLE.msLambda_apply _ (hL.2 ▸ hp)]
  exact joinVal_mem hSne (hL.2 ▸ hp)

theorem MSAlgMeet_isBinOp {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : BINOP_1.isBinOp (MSAlgMeet U0 hSne) (MSSub U0) := by
  have hL := PBOOLE.msLambda_isManySortedSet (ZFMISC_1.product (MSSub U0) (MSSub U0)) (meetVal U0 hSne)
  refine FUNCT_2.functionOf_of hL.1 hL.2 ?_
  intro y hy
  rcases (FUNCT_1.def3 hL.1.2).mp hy with ⟨p, hp, rfl⟩
  rw [PBOOLE.msLambda_apply _ (hL.2 ▸ hp)]
  exact meetVal_mem hSne (hL.2 ▸ hp)


/-- Every element of `MSSub(U0)` is the code of its decoding. -/
theorem eq_code_decode {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {x : TarskiSet.{u}}
    (hx : x ∈ MSSub U0) : x = code (decode U0 x) := (code_decode hx).symm

/-- `GenMSAlg` depends only on the generating set. -/
theorem GenMSAlg_congr {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A B : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) (hB : isMSSubset U0 B) (e : A = B) :
    GenMSAlg U0 A hSne hA = GenMSAlg U0 B hSne hB := by
  subst e; rfl

/-- The join of a generated subalgebra with a subalgebra. -/
theorem gen_join {S : MSUALG_1.ManySortedSign.{u}} {U0 U3 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hA : isMSSubset U0 A) (h3 : isMSSubAlgebra U0 U3) :
    joinAlg U0 (GenMSAlg U0 A hSne hA) U3 hSne (GenMSAlg_isMSSubAlgebra _ _ _ _) h3 =
      GenMSAlg U0 (PBOOLE.msUnion S.carrier A U3.Sorts) hSne
        ⟨PBOOLE.msUnion_isManySortedSet _ _ _, PBOOLE.th16 hA.2 h3.1.2⟩ :=
  th24 hSne h3 hA _ rfl

/-- Join associativity on subalgebras. -/
theorem joinAlg_assoc {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 U3 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2)
    (h3 : isMSSubAlgebra U0 U3) :
    joinAlg U0 U1 (joinAlg U0 U2 U3 hSne h2 h3) hSne h1 (joinAlg_isMSSubAlgebra _ _ _ _ _ _) =
      joinAlg U0 (joinAlg U0 U1 U2 hSne h1 h2) U3 hSne (joinAlg_isMSSubAlgebra _ _ _ _ _ _) h3 := by
  have hR : joinAlg U0 (joinAlg U0 U1 U2 hSne h1 h2) U3 hSne (joinAlg_isMSSubAlgebra _ _ _ _ _ _) h3 =
      GenMSAlg U0 (PBOOLE.msUnion S.carrier (PBOOLE.msUnion S.carrier U1.Sorts U2.Sorts) U3.Sorts) hSne
        ⟨PBOOLE.msUnion_isManySortedSet _ _ _, PBOOLE.th16 (PBOOLE.th16 h1.1.2 h2.1.2) h3.1.2⟩ :=
    gen_join hSne (msUnion_sorts_isMSSubset h1 h2) h3
  have hL : joinAlg U0 U1 (joinAlg U0 U2 U3 hSne h2 h3) hSne h1 (joinAlg_isMSSubAlgebra _ _ _ _ _ _) =
      GenMSAlg U0 (PBOOLE.msUnion S.carrier (PBOOLE.msUnion S.carrier U2.Sorts U3.Sorts) U1.Sorts) hSne
        ⟨PBOOLE.msUnion_isManySortedSet _ _ _, PBOOLE.th16 (PBOOLE.th16 h2.1.2 h3.1.2) h1.1.2⟩ := by
    rw [th26 hSne h1 (joinAlg_isMSSubAlgebra U0 U2 U3 hSne h2 h3)]
    exact gen_join hSne (msUnion_sorts_isMSSubset h2 h3) h1
  rw [hL, hR]
  apply GenMSAlg_congr
  rw [PBOOLE.msUnion_comm S.carrier (PBOOLE.msUnion S.carrier U2.Sorts U3.Sorts) U1.Sorts,
    ← PBOOLE.th28]

/-- Meet associativity on subalgebras. -/
theorem meetAlg_assoc {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 U3 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2)
    (h3 : isMSSubAlgebra U0 U3) :
    meetAlg U0 U1 (meetAlg U0 U2 U3 hSne h2 h3) hSne h1 (meetAlg_isMSSubAlgebra _ _ _ _ _ _) =
      meetAlg U0 (meetAlg U0 U1 U2 hSne h1 h2) U3 hSne (meetAlg_isMSSubAlgebra _ _ _ _ _ _) h3 := by
  have hS : (meetAlg U0 U1 (meetAlg U0 U2 U3 hSne h2 h3) hSne h1 (meetAlg_isMSSubAlgebra _ _ _ _ _ _)).Sorts =
      (meetAlg U0 (meetAlg U0 U1 U2 hSne h1 h2) U3 hSne (meetAlg_isMSSubAlgebra _ _ _ _ _ _) h3).Sorts := by
    show PBOOLE.msInter S.carrier U1.Sorts (PBOOLE.msInter S.carrier U2.Sorts U3.Sorts) =
      PBOOLE.msInter S.carrier (PBOOLE.msInter S.carrier U1.Sorts U2.Sorts) U3.Sorts
    exact (PBOOLE.th29 _ _ _ _).symm
  exact th9 (meetAlg_isMSSubAlgebra _ _ _ _ _ _) (meetAlg_isMSSubAlgebra _ _ _ _ _ _) hS

/-- Meet commutativity on subalgebras. -/
theorem meetAlg_comm {S : MSUALG_1.ManySortedSign.{u}} {U0 U1 U2 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (h1 : isMSSubAlgebra U0 U1) (h2 : isMSSubAlgebra U0 U2) :
    meetAlg U0 U1 U2 hSne h1 h2 = meetAlg U0 U2 U1 hSne h2 h1 := by
  have hS : (meetAlg U0 U1 U2 hSne h1 h2).Sorts = (meetAlg U0 U2 U1 hSne h2 h1).Sorts :=
    PBOOLE.msInter_comm _ _ _
  exact th9 (meetAlg_isMSSubAlgebra _ _ _ _ _ _) (meetAlg_isMSSubAlgebra _ _ _ _ _ _) hS

/-- Mizar MSUALG_2:29 (Th29): the join operation is commutative. -/
theorem th29 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {x y : TarskiSet.{u}} (hx : x ∈ MSSub U0) (hy : y ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair x y) =
      FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair y x) := by
  rw [eq_code_decode hx, eq_code_decode hy, MSAlgJoin_apply hSne (decode_isMSSubAlgebra hx) (decode_isMSSubAlgebra hy),
    MSAlgJoin_apply hSne (decode_isMSSubAlgebra hy) (decode_isMSSubAlgebra hx)]
  exact congrArg code (th26 hSne _ _)

/-- Mizar MSUALG_2:30 (Th30): the join operation is associative. -/
theorem th30 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {x y z : TarskiSet.{u}}
    (hx : x ∈ MSSub U0) (hy : y ∈ MSSub U0) (hz : z ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair x (FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair y z))) =
      FUNCT_1.apply (MSAlgJoin U0 hSne)
        (TARSKI.pair (FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair x y)) z) := by
  have dx := decode_isMSSubAlgebra hx
  have dy := decode_isMSSubAlgebra hy
  have dz := decode_isMSSubAlgebra hz
  rw [eq_code_decode hx, eq_code_decode hy, eq_code_decode hz,
    MSAlgJoin_apply hSne dy dz, MSAlgJoin_apply hSne dx dy,
    MSAlgJoin_apply hSne dx (joinAlg_isMSSubAlgebra _ _ _ _ _ _),
    MSAlgJoin_apply hSne (joinAlg_isMSSubAlgebra _ _ _ _ _ _) dz]
  exact congrArg code (joinAlg_assoc hSne dx dy dz)

/-- Mizar MSUALG_2:31 (Th31): the meet operation is commutative. -/
theorem th31 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {x y : TarskiSet.{u}} (hx : x ∈ MSSub U0) (hy : y ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair x y) =
      FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair y x) := by
  rw [eq_code_decode hx, eq_code_decode hy, MSAlgMeet_apply hSne (decode_isMSSubAlgebra hx) (decode_isMSSubAlgebra hy),
    MSAlgMeet_apply hSne (decode_isMSSubAlgebra hy) (decode_isMSSubAlgebra hx)]
  exact congrArg code (meetAlg_comm hSne _ _)

/-- Mizar MSUALG_2:32 (Th32): the meet operation is associative. -/
theorem th32 {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {x y z : TarskiSet.{u}}
    (hx : x ∈ MSSub U0) (hy : y ∈ MSSub U0) (hz : z ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair x (FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair y z))) =
      FUNCT_1.apply (MSAlgMeet U0 hSne)
        (TARSKI.pair (FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair x y)) z) := by
  have dx := decode_isMSSubAlgebra hx
  have dy := decode_isMSSubAlgebra hy
  have dz := decode_isMSSubAlgebra hz
  rw [eq_code_decode hx, eq_code_decode hy, eq_code_decode hz,
    MSAlgMeet_apply hSne dy dz, MSAlgMeet_apply hSne dx dy,
    MSAlgMeet_apply hSne dx (meetAlg_isMSSubAlgebra _ _ _ _ _ _),
    MSAlgMeet_apply hSne (meetAlg_isMSSubAlgebra _ _ _ _ _ _) dz]
  exact congrArg code (meetAlg_assoc hSne dx dy dz)

/-- Mizar MSUALG_2:def 22: `MSSubAlLattice(U0)`. -/
noncomputable def MSSubAlLattice {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : LATTICES.LattStr.{u} where
  carrier := MSSub U0
  L_join := MSAlgJoin U0 hSne
  hJoin := MSAlgJoin_isBinOp U0 hSne
  L_meet := MSAlgMeet U0 hSne
  hMeet := MSAlgMeet_isBinOp U0 hSne


theorem MSSubAlLattice_join {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (x y : TarskiSet.{u}) :
    LATTICES.join (MSSubAlLattice U0 hSne).toJoinSemiLattStr x y =
      FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair x y) := rfl

theorem MSSubAlLattice_meet {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (x y : TarskiSet.{u}) :
    LATTICES.meet (MSSubAlLattice U0 hSne).toMeetSemiLattStr x y =
      FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair x y) := rfl

/-- Absorption `x /\ (x "\/" y) = x` on codes. -/
theorem absorb_join {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {x y : TarskiSet.{u}} (hx : x ∈ MSSub U0) (hy : y ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair x (FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair x y))) = x := by
  have dx := decode_isMSSubAlgebra hx
  have dy := decode_isMSSubAlgebra hy
  rw [eq_code_decode hx, eq_code_decode hy, MSAlgJoin_apply hSne dx dy,
    MSAlgMeet_apply hSne dx (joinAlg_isMSSubAlgebra _ _ _ _ _ _)]
  exact congrArg code (th27 hSne dx dy)

/-- Absorption `(x /\ y) "\/" y = y` on codes. -/
theorem absorb_meet {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {x y : TarskiSet.{u}} (hx : x ∈ MSSub U0) (hy : y ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair (FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair x y)) y) = y := by
  have dx := decode_isMSSubAlgebra hx
  have dy := decode_isMSSubAlgebra hy
  rw [eq_code_decode hx, eq_code_decode hy, MSAlgMeet_apply hSne dx dy,
    MSAlgJoin_apply hSne (meetAlg_isMSSubAlgebra _ _ _ _ _ _) dy]
  exact congrArg code (th28 hSne dx dy)

/-- `MSSubAlLattice(U0)` is a lattice. -/
theorem MSSubAlLattice_isLattice {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : LATTICES.isLattice (MSSubAlLattice U0 hSne) := by
  refine ⟨fun h => MSSub_nonEmpty U0 h, ?_⟩
  refine ⟨fun a b ha hb => th29 hSne ha hb, fun a b c ha hb hc => th30 hSne ha hb hc, ?_,
    fun a b ha hb => th31 hSne ha hb, fun a b c ha hb hc => th32 hSne ha hb hc, ?_⟩
  · exact fun a b ha hb => absorb_meet hSne ha hb
  · exact fun a b ha hb => absorb_join hSne ha hb

/-- The bottom element: the subalgebra generated by the constants. -/
noncomputable def bottomAlg {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) : MSUALG_1.MSAlgebra S :=
  GenMSAlg U0 (Constants U0) hSne (Constants_isMSSubset U0)

/-- `code U0 "\/" a = code U0` for `a ∈ MSSub(U0)`. -/
theorem top_join_left {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair (code U0) a) = code U0 := by
  have da := decode_isMSSubAlgebra ha
  have htop := GenMSAlg_isMSSubAlgebra U0 U0.Sorts hSne (sorts_isMSSubset U0)
  have hG0 : GenMSAlg U0 U0.Sorts hSne (sorts_isMSSubset U0) = U0 := th21 hSne (sorts_isMSSubset U0) rfl
  rw [eq_code_decode ha, MSAlgJoin_apply hSne (lm1 U0) da,
    joinAlg_congr hSne (lm1 U0) da htop da hG0.symm rfl]
  exact (congrArg code ((th25 hSne da (sorts_isMSSubset U0) rfl).trans hG0))

/-- `a "\/" code U0 = code U0` for `a ∈ MSSub(U0)`. -/
theorem top_join_right {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgJoin U0 hSne) (TARSKI.pair a (code U0)) = code U0 := by
  rw [th29 hSne ha (code_mem_MSSub (lm1 U0))]
  exact top_join_left hSne ha

/-- `code (bottomAlg) "/\" a = code (bottomAlg)` for `a ∈ MSSub(U0)`. -/
theorem bottom_meet_left {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair (code (bottomAlg U0 hSne)) a) = code (bottomAlg U0 hSne) := by
  have da := decode_isMSSubAlgebra ha
  have hb := GenMSAlg_isMSSubAlgebra U0 (Constants U0) hSne (Constants_isMSSubset U0)
  rw [eq_code_decode ha]
  exact (MSAlgMeet_apply hSne hb da).trans (congrArg code (th23 hSne da))

/-- `a "/\" code (bottomAlg) = code (bottomAlg)` for `a ∈ MSSub(U0)`. -/
theorem bottom_meet_right {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) {a : TarskiSet.{u}} (ha : a ∈ MSSub U0) :
    FUNCT_1.apply (MSAlgMeet U0 hSne) (TARSKI.pair a (code (bottomAlg U0 hSne))) = code (bottomAlg U0 hSne) := by
  have hb := GenMSAlg_isMSSubAlgebra U0 (Constants U0) hSne (Constants_isMSSubset U0)
  unfold bottomAlg at *
  rw [th31 hSne ha (code_mem_MSSub hb)]
  exact bottom_meet_left hSne ha

/-- Mizar MSUALG_2:33 (Th33): `MSSubAlLattice(U0)` is bounded. -/
theorem th33 {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (_hne : MSUALG_1.isNonEmpty U0.toManySorted) :
    LATTICES.isBounded (MSSubAlLattice U0 hSne) := by
  constructor
  · refine ⟨code (bottomAlg U0 hSne), code_mem_MSSub (GenMSAlg_isMSSubAlgebra _ _ _ _), fun a ha => ?_⟩
    exact ⟨bottom_meet_left hSne ha, bottom_meet_right hSne ha⟩
  · refine ⟨code U0, code_mem_MSSub (lm1 U0), fun a ha => ?_⟩
    exact ⟨top_join_left hSne ha, top_join_right hSne ha⟩

/-- Unlabeled theorem: `Bottom (MSSubAlLattice(U0)) = GenMSAlg(Constants(U0))`. -/
theorem bottom_eq {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hne : MSUALG_1.isNonEmpty U0.toManySorted) :
    LATTICES.Bottom (MSSubAlLattice U0 hSne).toMeetSemiLattStr = code (bottomAlg U0 hSne) := by
  symm
  refine LATTICES.Bottom_unique (th33 U0 hSne hne).1 (code_mem_MSSub (GenMSAlg_isMSSubAlgebra _ _ _ _)) fun a ha => ?_
  exact ⟨bottom_meet_left hSne ha, bottom_meet_right hSne ha⟩

/-- Mizar MSUALG_2:35 (Th35): `Top (MSSubAlLattice(U0)) = GenMSAlg(B)` for `B = the Sorts of U0`. -/
theorem th35 {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hne : MSUALG_1.isNonEmpty U0.toManySorted)
    {B : TarskiSet.{u}} (hB : isMSSubset U0 B) (hBeq : B = U0.Sorts) :
    LATTICES.Top (MSSubAlLattice U0 hSne).toJoinSemiLattStr = code (GenMSAlg U0 B hSne hB) := by
  rw [th21 hSne hB hBeq]
  symm
  refine LATTICES.Top_unique (th33 U0 hSne hne).2 (code_mem_MSSub (lm1 U0)) fun a ha => ?_
  exact ⟨top_join_left hSne ha, top_join_right hSne ha⟩

/-- Unlabeled theorem: `Top (MSSubAlLattice(U0)) = the MSAlgebra of U0`. -/
theorem top_eq {S : MSUALG_1.ManySortedSign.{u}} (U0 : MSUALG_1.MSAlgebra S)
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hne : MSUALG_1.isNonEmpty U0.toManySorted) :
    LATTICES.Top (MSSubAlLattice U0 hSne).toJoinSemiLattStr = code U0 :=
  (th35 U0 hSne hne (sorts_isMSSubset U0) rfl).trans
    (congrArg code (th21 hSne (sorts_isMSSubset U0) rfl))

/-- Unlabeled theorem: `SubSort(A) c= SubSort(U0)`. -/
theorem SubSort_sub_SubSortAll {S : MSUALG_1.ManySortedSign.{u}} {U0 : MSUALG_1.MSAlgebra S} {A : TarskiSet.{u}} :
    SubSort U0 A ⊆ SubSortAll U0 :=
  fun _ hx => def11.mpr ⟨(def10.mp hx).1, (def10.mp hx).2.1, (def10.mp hx).2.2.1⟩

end MSUALG_2
