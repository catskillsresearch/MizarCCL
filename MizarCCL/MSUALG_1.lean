module

public import MizarCCL.UNIALG_1
public import MizarCCL.PBOOLE
public import MizarCCL.CARD_3
public import MizarCCL.FINSEQ_2

/-!
# Mizar MSUALG_1 — Many Sorted Algebras

Translation of Mizar MML article MSUALG_1 (Andrzej Trybulec).
-/

@[expose] public section

namespace MSUALG_1

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem pf_dom_sub {F C A : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F C A) :
    RELAT_1.dom F ⊆ C := fun x hx => by
  rcases (RELAT_1.dom_iff F x).mp hx with ⟨y, hxy⟩
  exact (ZFMISC_1.th87.mp (hF.2 _ hxy)).1

private theorem pf_rng_sub {F C A : TarskiSet.{u}} (hF : PARTFUN1.isPartFunc F C A) :
    RELAT_1.rng F ⊆ A := fun y hy => by
  rcases (RELAT_1.rng_iff F y).mp hy with ⟨x, hxy⟩
  exact (ZFMISC_1.th87.mp (hF.2 _ hxy)).2

private theorem finSeqs_nonEmpty (X : TarskiSet.{u}) : FINSEQ_1.finSeqs X ≠ (∅ : TarskiSet.{u}) := by
  intro h
  have h0 : (∅ : TarskiSet.{u}) ∈ FINSEQ_1.finSeqs X :=
    (FINSEQ_1.def11 X ∅).mpr ⟨FINSEQ_1.empty_isFinSequence, by rw [RELAT_1.th38.2]; exact XBOOLE_1.th2⟩
  exact not_mem_empty ∅ (h ▸ h0)

theorem zero_mem_singleton : (∅ : TarskiSet.{u}) ∈ TARSKI.singleton (∅ : TarskiSet.{u}) :=
  (TARSKI.def1 (∅ : TarskiSet.{u}) ∅).mpr rfl

theorem singleton_zero_nonEmpty : TARSKI.singleton (∅ : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) := fun h => by
  have h0 := zero_mem_singleton
  rw [h] at h0
  exact not_mem_empty ∅ h0

/-! ## Section 1: Many Sorted Signatures (ManySortedSign, Def1–Def2) -/

/-- Mizar MSUALG_1: struct (2-sorted) ManySortedSign. -/
structure ManySortedSign.{u} extends STRUCT_0.TwoSorted.{u} where
  Arity : TarskiSet.{u}
  ResultSort : TarskiSet.{u}
  arity_fn : FUNCT_2.isFunctionOf Arity carrier' (FINSEQ_1.finSeqs carrier)
  resultSort_fn : FUNCT_2.isFunctionOf ResultSort carrier' carrier

/-- Existence registration: void non-empty ManySortedSign. -/
theorem exists_void_nonEmpty_ManySortedSign :
    ∃ S : ManySortedSign.{u}, STRUCT_0.isVoid S.toTwoSorted ∧ S.carrier ≠ (∅ : TarskiSet.{u}) := by
  let D := TARSKI.singleton (∅ : TarskiSet.{u})
  have h0fn : ∀ B : TarskiSet.{u}, FUNCT_2.isFunctionOf (∅ : TarskiSet.{u}) (∅ : TarskiSet.{u}) B :=
    fun B => FUNCT_2.functionOf_of FUNCT_1.empty_isFunction RELAT_1.th38.1
      (fun _ hy => (not_mem_empty _ (RELAT_1.th38.2 ▸ hy)).elim)
  exact ⟨⟨⟨⟨D⟩, ∅⟩, ∅, ∅, h0fn _, h0fn _⟩, rfl, singleton_zero_nonEmpty⟩

/-- Mizar MSUALG_1: mode SortSymbol of S. -/
def isSortSymbol (S : ManySortedSign.{u}) (s : TarskiSet.{u}) : Prop :=
  SUBSET_1.isElement s S.carrier

/-- Mizar MSUALG_1: mode OperSymbol of S. -/
def isOperSymbol (S : ManySortedSign.{u}) (o : TarskiSet.{u}) : Prop :=
  SUBSET_1.isElement o S.carrier'

/-- Mizar MSUALG_1:def 1: the_arity_of o = (the Arity of S).o. -/
noncomputable def theArityOf (S : ManySortedSign.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply S.Arity o

/-- Mizar MSUALG_1:def 2: the_result_sort_of o = (the ResultSort of S).o. -/
noncomputable def theResultSortOf (S : ManySortedSign.{u}) (o : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply S.ResultSort o

theorem theArityOf_mem {S : ManySortedSign.{u}} {o : TarskiSet.{u}} (ho : o ∈ S.carrier') :
    theArityOf S o ∈ FINSEQ_1.finSeqs S.carrier :=
  FUNCT_2.th5 S.arity_fn (finSeqs_nonEmpty S.carrier) ho

theorem theResultSortOf_mem {S : ManySortedSign.{u}} {o : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier') :
    theResultSortOf S o ∈ S.carrier :=
  FUNCT_2.th5 S.resultSort_fn hSne ho

/-! ## Section 2: Many Sorted Algebras (ManySorted, MSAlgebra, Def3–Def6, Th1) -/

/-- Mizar MSUALG_1: struct many-sorted over S. -/
structure ManySorted (S : STRUCT_0.OneSorted.{u}) where
  Sorts : TarskiSet.{u}
  sorts_ms : PBOOLE.isManySortedSet S.carrier Sorts

/-- Mizar MSUALG_1: struct (many-sorted over S) MSAlgebra over S. -/
structure MSAlgebra (S : ManySortedSign.{u}) extends ManySorted S.toOneSorted where
  Charact : TarskiSet.{u}
  charact_msf : PBOOLE.isManySortedFunctionOf S.carrier'
    (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier Sorts))
    (RELAT_1.comp S.ResultSort Sorts) Charact

/-- Mizar MSUALG_1:def 3: A is non-empty iff the Sorts of A is non-empty (0 ∉ rng Sorts). -/
def isNonEmpty {S : STRUCT_0.OneSorted.{u}} (A : ManySorted S) : Prop :=
  (∅ : TarskiSet.{u}) ∉ RELAT_1.rng A.Sorts

/-- Existence registration: non-empty ManySorted over S. -/
theorem exists_nonEmpty_ManySorted (S : STRUCT_0.OneSorted.{u}) :
    ∃ A : ManySorted S, isNonEmpty A := by
  let one := TARSKI.singleton (∅ : TarskiSet.{u})
  let F := FUNCOP_1.mapsTo S.carrier one
  have hms : PBOOLE.isManySortedSet S.carrier F :=
    ⟨FUNCOP_1.mapsTo_isFunction S.carrier one, (FUNCOP_1.th13 S.carrier one).1⟩
  refine ⟨⟨F, hms⟩, fun hmem => ?_⟩
  rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction S.carrier one).2).mp hmem with ⟨x, hxdom, heq⟩
  rw [(FUNCOP_1.th13 S.carrier one).1] at hxdom
  rw [FUNCOP_1.th7 hxdom] at heq
  exact singleton_zero_nonEmpty heq.symm

/-- Helper: composition of a function f : I → J with a ManySortedSet M on J is a ManySortedSet on I. -/
theorem comp_isManySortedSet {I J f M : TarskiSet.{u}}
    (hJne : J ≠ (∅ : TarskiSet.{u})) (hf : FUNCT_2.isFunctionOf f I J) (hM : PBOOLE.isManySortedSet J M) :
    PBOOLE.isManySortedSet I (RELAT_1.comp f M) := by
  have hffun := FUNCT_2.functionOf_isFunction hf
  have hdomf := FUNCT_2.functionOf_dom_eq hf hJne
  refine ⟨FUNCT_1.comp_isFunction hffun hM.1, ?_⟩
  apply TARSKI.extensionality; intro x
  rw [FUNCT_1.th11 hffun.2, hdomf, hM.2]
  exact ⟨fun h => h.1, fun hx => ⟨hx, FUNCT_2.th5 hf hJne hx⟩⟩

/-- Existence registration: non-empty MSAlgebra over non-empty S. -/
theorem exists_nonEmpty_MSAlgebra {S : ManySortedSign.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    ∃ A : MSAlgebra S, isNonEmpty A.toManySorted := by
  let one := TARSKI.singleton (∅ : TarskiSet.{u})
  let Sorts := FUNCOP_1.mapsTo S.carrier one
  have hSorts_ms : PBOOLE.isManySortedSet S.carrier Sorts :=
    ⟨FUNCOP_1.mapsTo_isFunction S.carrier one, (FUNCOP_1.th13 S.carrier one).1⟩
  have hSorts_ne : (∅ : TarskiSet.{u}) ∉ RELAT_1.rng Sorts := fun hmem => by
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction S.carrier one).2).mp hmem with ⟨x, hxdom, heq⟩
    rw [(FUNCOP_1.th13 S.carrier one).1] at hxdom
    rw [FUNCOP_1.th7 hxdom] at heq
    exact singleton_zero_nonEmpty heq.symm
  let D := RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier Sorts)
  let R := RELAT_1.comp S.ResultSort Sorts
  let Charact := PBOOLE.msLambda S.carrier' (fun o => FUNCOP_1.mapsTo (FUNCT_1.apply D o) (∅ : TarskiSet.{u}))
  have hCharact_msf : PBOOLE.isManySortedFunctionOf S.carrier' D R Charact := by
    have hms := PBOOLE.msLambda_isManySortedSet S.carrier' (fun o => FUNCOP_1.mapsTo (FUNCT_1.apply D o) (∅ : TarskiSet.{u}))
    refine ⟨hms, fun o ho => ?_⟩
    rw [PBOOLE.msLambda_apply _ ho]
    have hRo : FUNCT_1.apply R o = one := by
      have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
      have hdomR := (comp_isManySortedSet hSne S.resultSort_fn hSorts_ms).2
      rw [FUNCT_1.th12 hrfun.2 hSorts_ms.1.2 (hdomR.symm ▸ ho)]
      exact FUNCOP_1.th7 (theResultSortOf_mem hSne ho)
    rw [hRo]
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ ∅) (FUNCOP_1.th13 _ ∅).1 fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ ∅).2).mp hy with ⟨x, hxdom, rfl⟩
    rw [(FUNCOP_1.th13 _ ∅).1] at hxdom
    rw [FUNCOP_1.th7 hxdom]; exact zero_mem_singleton
  exact ⟨⟨⟨Sorts, hSorts_ms⟩, Charact, hCharact_msf⟩, hSorts_ne⟩

/-- Registration: every component of a non-empty ManySorted's Sorts (over non-empty S) is non-empty. -/
theorem component_nonEmpty {S : STRUCT_0.OneSorted.{u}} {A : ManySorted S} {c : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hne : isNonEmpty A) (hc : PBOOLE.isComponent A.Sorts c) :
    c ≠ (∅ : TarskiSet.{u}) := by
  rcases PBOOLE.th138 hSne A.sorts_ms hc with ⟨i, hi, rfl⟩
  exact fun he => hne (he ▸ (FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨i, A.sorts_ms.2.symm ▸ hi, rfl⟩)

/-- Mizar MSUALG_1:def 4: Args(o, A) = ((the Sorts of A)# * the Arity of S).o. -/
noncomputable def Args {S : ManySortedSign.{u}} (o : TarskiSet.{u}) (A : MSAlgebra S) : TarskiSet.{u} :=
  FUNCT_1.apply (RELAT_1.comp S.Arity (FINSEQ_2.manySortedProd S.carrier A.Sorts)) o

/-- Mizar MSUALG_1:def 5: Result(o, A) = ((the Sorts of A) * the ResultSort of S).o. -/
noncomputable def Result {S : ManySortedSign.{u}} (o : TarskiSet.{u}) (A : MSAlgebra S) : TarskiSet.{u} :=
  FUNCT_1.apply (RELAT_1.comp S.ResultSort A.Sorts) o

/-- Mizar MSUALG_1:def 6: Den(o, A) = (the Charact of A).o. -/
noncomputable def Den {S : ManySortedSign.{u}} (o : TarskiSet.{u}) (A : MSAlgebra S) : TarskiSet.{u} :=
  FUNCT_1.apply A.Charact o

theorem Den_isFunctionOf {S : ManySortedSign.{u}} {o : TarskiSet.{u}} {A : MSAlgebra S}
    (ho : o ∈ S.carrier') :
    FUNCT_2.isFunctionOf (Den o A) (Args o A) (Result o A) :=
  A.charact_msf.2 o ho

theorem Args_eq {S : ManySortedSign.{u}} {o : TarskiSet.{u}} {A : MSAlgebra S}
    (ho : o ∈ S.carrier') :
    Args o A = CARD_3.product (RELAT_1.comp (theArityOf S o) A.Sorts) := by
  have hM := FINSEQ_2.manySortedProd_isManySortedSet S.carrier A.Sorts
  have hdom := (comp_isManySortedSet (finSeqs_nonEmpty S.carrier) S.arity_fn hM).2
  have hafun := FUNCT_2.functionOf_isFunction S.arity_fn
  unfold Args
  rw [FUNCT_1.th12 hafun.2 hM.1.2 (hdom.symm ▸ ho)]
  exact FINSEQ_2.def5 (theArityOf_mem ho)

theorem Result_eq {S : ManySortedSign.{u}} {o : TarskiSet.{u}} {A : MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (ho : o ∈ S.carrier') :
    Result o A = FUNCT_1.apply A.Sorts (theResultSortOf S o) := by
  have hdom := (comp_isManySortedSet hSne S.resultSort_fn A.sorts_ms).2
  have hrfun := FUNCT_2.functionOf_isFunction S.resultSort_fn
  unfold Result
  exact FUNCT_1.th12 hrfun.2 A.sorts_ms.1.2 (hdom.symm ▸ ho)

theorem Args_nonEmpty {S : ManySortedSign.{u}} {o : TarskiSet.{u}} {A : MSAlgebra S}
    (hne : isNonEmpty A.toManySorted) (ho : o ∈ S.carrier') :
    Args o A ≠ (∅ : TarskiSet.{u}) := by
  rw [Args_eq ho]
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (theArityOf_mem ho)
  have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp (theArityOf S o) A.Sorts) :=
    FUNCT_1.comp_isFunction ha_fs.1.1 A.sorts_ms.1
  have hdom_eq : RELAT_1.dom (RELAT_1.comp (theArityOf S o) A.Sorts) = RELAT_1.dom (theArityOf S o) := by
    apply TARSKI.extensionality; intro k
    rw [FUNCT_1.th11 ha_fs.1.1.2, A.sorts_ms.2]
    exact ⟨fun h => h.1, fun hk => ⟨hk, ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
  have hPex : ∀ k, ∃ y, (k ∈ RELAT_1.dom (theArityOf S o) → y ∈ FUNCT_1.apply (RELAT_1.comp (theArityOf S o) A.Sorts) k) :=
    fun k => Classical.byCases (fun hk : k ∈ RELAT_1.dom (theArityOf S o) => by
      have hval_ne : FUNCT_1.apply (RELAT_1.comp (theArityOf S o) A.Sorts) k ≠ ∅ := by
        rw [FUNCT_1.th12 ha_fs.1.1.2 A.sorts_ms.1.2 (hdom_eq.symm ▸ hk)]
        have hs : FUNCT_1.apply (theArityOf S o) k ∈ S.carrier :=
          ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)
        exact fun he => hne (he ▸ (FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨_, A.sorts_ms.2.symm ▸ hs, rfl⟩)
      have hex : ∃ y, y ∈ FUNCT_1.apply (RELAT_1.comp (theArityOf S o) A.Sorts) k :=
        Classical.byContradiction fun h => hval_ne (XBOOLE_0.empty_eq fun ⟨y, hy⟩ => h ⟨y, hy⟩)
      rcases hex with ⟨y, hy⟩; exact ⟨y, fun _ => hy⟩)
    (fun hnk => ⟨∅, fun hk => absurd hk hnk⟩)
  let g := PBOOLE.msLambda (RELAT_1.dom (theArityOf S o)) (fun k => Classical.choose (hPex k))
  have hgms := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom (theArityOf S o)) (fun k => Classical.choose (hPex k))
  have hg_mem : g ∈ CARD_3.product (RELAT_1.comp (theArityOf S o) A.Sorts) := by
    refine (CARD_3.def5 hcomp_fun g).mpr ⟨g, hgms.1, rfl, hgms.2.trans hdom_eq.symm, fun k hk => ?_⟩
    have hk' : k ∈ RELAT_1.dom (theArityOf S o) := hdom_eq ▸ hk
    rw [PBOOLE.msLambda_apply _ hk']
    exact Classical.choose_spec (hPex k) hk'
  intro hempty; exact not_mem_empty g (hempty ▸ hg_mem)

theorem Result_nonEmpty {S : ManySortedSign.{u}} {o : TarskiSet.{u}} {A : MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hne : isNonEmpty A.toManySorted) (ho : o ∈ S.carrier') :
    Result o A ≠ (∅ : TarskiSet.{u}) := by
  rw [Result_eq hSne ho]
  exact fun he => hne (he ▸ (FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨_, A.sorts_ms.2.symm ▸ theResultSortOf_mem hSne ho, rfl⟩)

/-- Mizar MSUALG_1:1 (Th1): for non-empty A, Den(o, A) is non-empty. -/
theorem th1 {S : ManySortedSign.{u}} {o : TarskiSet.{u}} {A : MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hne : isNonEmpty A.toManySorted) (ho : o ∈ S.carrier') :
    Den o A ≠ (∅ : TarskiSet.{u}) := by
  have hdom : RELAT_1.dom (Den o A) = Args o A :=
    FUNCT_2.functionOf_dom_eq (Den_isFunctionOf ho) (Result_nonEmpty hSne hne ho)
  intro hempty
  rw [hempty, RELAT_1.th38.1] at hdom
  exact Args_nonEmpty hne ho hdom.symm

/-! ## Section 3: On One-Sorted Algebras (Lm1, Th2–Th4) -/

/-- Mizar MSUALG_1:Lm1: for homogeneous quasi_total non-empty PartFunc h of D*, D, dom h = (arity h)-tuples_on D. -/
theorem lm1 {D h : TarskiSet.{u}} (_hD : D ≠ (∅ : TarskiSet.{u}))
    (hh : PARTFUN1.isPartFunc h (FINSEQ_1.finSeqs D) D)
    (hhom : MARGREL1.isHomogeneous h) (hqt : MARGREL1.isQuasiTotal D h) (hne : h ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom h = FINSEQ_2.tuplesOn (MARGREL1.arity h) D := by
  have hdom_ne : RELAT_1.dom h ≠ ∅ := fun hd => hne (RELAT_1.th41 hh.1.1 (Or.inl hd))
  have hex : ∃ x, x ∈ RELAT_1.dom h := Classical.byContradiction fun hall =>
    hdom_ne (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => hall ⟨x, hx⟩)
  rcases hex with ⟨x0, hx0⟩
  have hx0_fs : FINSEQ_1.isFinSequenceOf D x0 := (FINSEQ_1.def11 D x0).mp (pf_dom_sub hh x0 hx0)
  have har : MARGREL1.arity h = FINSEQ_1.len x0 := (MARGREL1.def25 hhom).1 ⟨x0, hx0_fs.1, hx0⟩ x0 hx0_fs.1 hx0
  apply TARSKI.extensionality; intro y
  rw [← FINSEQ_2.th131]
  constructor
  · intro hy
    have hy_fs : FINSEQ_1.isFinSequenceOf D y := (FINSEQ_1.def11 D y).mp (pf_dom_sub hh y hy)
    have hdom_eq : RELAT_1.dom y = RELAT_1.dom x0 := hhom y x0 hy_fs.1.1 hx0_fs.1.1 hy hx0
    have hlen_eq : FINSEQ_1.len y = FINSEQ_1.len x0 :=
      FINSEQ_1.th6 (FINSEQ_1.len_isNatural hy_fs.1) (FINSEQ_1.len_isNatural hx0_fs.1)
        ((FINSEQ_1.def3 hy_fs.1).trans (hdom_eq.trans (FINSEQ_1.def3 hx0_fs.1).symm))
    exact ⟨hy_fs, hlen_eq.trans har.symm⟩
  · rintro ⟨hy_fs, hylen⟩
    exact hqt x0 y hx0_fs hy_fs (har.symm.trans hylen.symm) hx0

/-- Mizar MSUALG_1:2 (Th2): for PartFunc F of C, A and Function G of A, B, G * F is a Function of dom F, B. -/
theorem th2 {C A B F G : TarskiSet.{u}}
    (hAne : A ≠ (∅ : TarskiSet.{u})) (hBne : B ≠ (∅ : TarskiSet.{u}))
    (hF : PARTFUN1.isPartFunc F C A) (hG : FUNCT_2.isFunctionOf G A B) :
    FUNCT_2.isFunctionOf (RELAT_1.comp F G) (RELAT_1.dom F) B := by
  have hGfun := FUNCT_2.functionOf_isFunction hG
  have hdomG := FUNCT_2.functionOf_dom_eq hG hBne
  have hdomc : RELAT_1.dom (RELAT_1.comp F G) = RELAT_1.dom F := by
    apply TARSKI.extensionality; intro x
    rw [FUNCT_1.th11 hF.1.2, hdomG]
    exact ⟨fun h => h.1, fun hx => ⟨hx, pf_rng_sub hF _ ((FUNCT_1.def3 hF.1.2).mpr ⟨x, hx, rfl⟩)⟩⟩
  refine FUNCT_2.functionOf_of (FUNCT_1.comp_isFunction hF.1 hGfun) hdomc fun y hy => ?_
  rcases (FUNCT_1.def3 (FUNCT_1.comp_isFunction hF.1 hGfun).2).mp hy with ⟨x, hxdom, rfl⟩
  rw [FUNCT_1.th12 hF.1.2 hGfun.2 hxdom]
  have _ := hAne
  exact FUNCT_2.th5 hG hBne (pf_rng_sub hF _ ((FUNCT_1.def3 hF.1.2).mpr ⟨x, hdomc ▸ hxdom, rfl⟩))

/-- Helper: n-tuples_on D = Funcs(Seg n, D). -/
theorem tuplesOn_eq_Funcs {n D : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    FINSEQ_2.tuplesOn n D = FUNCT_2.Funcs (FINSEQ_1.Seg n) D := by
  apply TARSKI.extensionality; intro x
  rw [← FINSEQ_2.th131, FUNCT_2.def2]
  constructor
  · rintro ⟨hx_fs, hxlen⟩
    refine ⟨x, hx_fs.1.1, rfl, ?_, hx_fs.2⟩
    rw [← FINSEQ_1.def3 hx_fs.1, hxlen]
  · rintro ⟨_, hfun, rfl, hdom, hrng⟩
    have hfs : FINSEQ_1.isFinSequence x := ⟨hfun, n, hn, hdom⟩
    exact ⟨⟨hfs, hrng⟩, FINSEQ_1.th6 (FINSEQ_1.len_isNatural hfs) hn ((FINSEQ_1.def3 hfs).trans hdom)⟩

/-- Mizar MSUALG_1:3 (Th3): for homogeneous quasi_total non-empty PartFunc h of D*, D, dom h = Funcs(Seg (arity h), D). -/
theorem th3 {D h : TarskiSet.{u}} (hD : D ≠ (∅ : TarskiSet.{u}))
    (hh : PARTFUN1.isPartFunc h (FINSEQ_1.finSeqs D) D)
    (hhom : MARGREL1.isHomogeneous h) (hqt : MARGREL1.isQuasiTotal D h) (hne : h ≠ (∅ : TarskiSet.{u})) :
    RELAT_1.dom h = FUNCT_2.Funcs (FINSEQ_1.Seg (MARGREL1.arity h)) D :=
  (lm1 hD hh hhom hqt hne).trans (tuplesOn_eq_Funcs (MARGREL1.def25_isNatural h))

/-- Mizar MSUALG_1:4 (Th4): for Universal_Algebra A, signature A is non-empty. -/
theorem th4 {A : UNIALG_1.UAStr.{u}} (hA : UNIALG_1.isUniversalAlgebra A) :
    UNIALG_1.signature A ≠ (∅ : TarskiSet.{u}) := by
  intro hempty
  have hlen : FINSEQ_1.len (UNIALG_1.signature A) = FINSEQ_1.len A.charact := (UNIALG_1.def4 A).1
  rw [hempty, FINSEQ_1.len_empty] at hlen
  have hdom : RELAT_1.dom A.charact = ∅ := by
    rw [← FINSEQ_1.def3 A.charact_isPFuncFinSequence.1, ← hlen, FINSEQ_1.seg_zero]
  exact hA.2.2.2.1 (RELAT_1.th41 A.charact_isPFuncFinSequence.1.1.1 (Or.inl hdom))

/-! ## Section 4: Relationship to One-Sorted Algebras (Def7–Def14, Th5–Th10) -/

/-- Mizar MSUALG_1:def 7: IT is segmental iff ∃ n : Nat, carrier' = Seg n. -/
def isSegmental (IT : ManySortedSign.{u}) : Prop :=
  ∃ n, ORDINAL1.isNatural n ∧ IT.carrier' = FINSEQ_1.Seg n

/-- Mizar MSUALG_1:5 (Th5): over a trivial (1-element) signature, any two components of Sorts are equal. -/
theorem th5 {S : ManySortedSign.{u}} {A : MSAlgebra S} {c1 c2 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (htriv : ZFMISC_1.isTrivial S.carrier)
    (hc1 : PBOOLE.isComponent A.Sorts c1) (hc2 : PBOOLE.isComponent A.Sorts c2) :
    c1 = c2 := by
  rcases PBOOLE.th138 hSne A.sorts_ms hc1 with ⟨x1, hx1, rfl⟩
  rcases PBOOLE.th138 hSne A.sorts_ms hc2 with ⟨x2, hx2, rfl⟩
  rw [htriv x1 x2 hx1 hx2]

/-- Mizar MSUALG_1:Lm2: ManySortedSign(#{0}, dom signature A, f, dom signature A --> 0#) is segmental, non-void, 1-element. -/
theorem lm2 {A : UNIALG_1.UAStr.{u}} {f : TarskiSet.{u}}
    (hA : UNIALG_1.isUniversalAlgebra A)
    (hf : FUNCT_2.isFunctionOf f (RELAT_1.dom (UNIALG_1.signature A)) (FINSEQ_1.finSeqs (TARSKI.singleton (∅ : TarskiSet.{u})))) :
    let S : ManySortedSign.{u} := {
      carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      carrier' := RELAT_1.dom (UNIALG_1.signature A)
      Arity := f
      ResultSort := FUNCOP_1.mapsTo (RELAT_1.dom (UNIALG_1.signature A)) (∅ : TarskiSet.{u})
      arity_fn := hf
      resultSort_fn := FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ ∅) (FUNCOP_1.th13 _ ∅).1 (fun y hy => by
        rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ ∅).2).mp hy with ⟨x, hx, rfl⟩
        rw [(FUNCOP_1.th13 _ ∅).1] at hx
        rw [FUNCOP_1.th7 hx]; exact zero_mem_singleton)
    }
    isSegmental S ∧ STRUCT_0.isNonVoid S.toTwoSorted ∧ S.carrier = TARSKI.singleton (∅ : TarskiSet.{u}) := by
  have hsig_fs := (UNIALG_1.signature_isFinSequenceOf_NAT A).1
  refine ⟨⟨FINSEQ_1.len (UNIALG_1.signature A), FINSEQ_1.len_isNatural hsig_fs, (FINSEQ_1.def3 hsig_fs).symm⟩, ?_, rfl⟩
  intro hvoid
  exact th4 hA (RELAT_1.th41 hsig_fs.1.1 (Or.inl hvoid))

/-- Mizar MSUALG_1:def 8: MSSign A. -/
noncomputable def MSSign (A : UNIALG_1.UAStr.{u}) : ManySortedSign.{u} where
  carrier := TARSKI.singleton (∅ : TarskiSet.{u})
  carrier' := RELAT_1.dom (UNIALG_1.signature A)
  Arity := RELAT_1.comp (UNIALG_1.signature A) (FINSEQ_2.starMapsTo (∅ : TarskiSet.{u}))
  ResultSort := FUNCOP_1.mapsTo (RELAT_1.dom (UNIALG_1.signature A)) (∅ : TarskiSet.{u})
  arity_fn := by
    have hsig := UNIALG_1.signature_isFinSequenceOf_NAT A
    have hpf : PARTFUN1.isPartFunc (UNIALG_1.signature A) (RELAT_1.dom (UNIALG_1.signature A)) NUMBERS.NAT :=
      ⟨hsig.1.1, RELSET_1.th4 hsig.1.1.1 (fun _ h => h) hsig.2⟩
    have hNatNe : NUMBERS.NAT ≠ ∅ := fun h => not_mem_empty ∅ (h ▸ (ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)
    exact th2 hNatNe (finSeqs_nonEmpty _) hpf (FINSEQ_2.starMapsTo_isFunctionOf (∅ : TarskiSet.{u}))
  resultSort_fn := FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ ∅) (FUNCOP_1.th13 _ ∅).1 (fun y hy => by
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ ∅).2).mp hy with ⟨x, hx, rfl⟩
    rw [(FUNCOP_1.th13 _ ∅).1] at hx
    rw [FUNCOP_1.th7 hx]; exact zero_mem_singleton)

theorem MSSign_props {A : UNIALG_1.UAStr.{u}} (hA : UNIALG_1.isUniversalAlgebra A) :
    isSegmental (MSSign A) ∧ STRUCT_0.isNonVoid (MSSign A).toTwoSorted ∧ ZFMISC_1.isTrivial (MSSign A).carrier := by
  have h := lm2 hA (MSSign A).arity_fn
  exact ⟨h.1, h.2.1, fun x y hx hy => ((TARSKI.def1 _ _).mp hx).trans ((TARSKI.def1 _ _).mp hy).symm⟩

/-- Mizar MSUALG_1:def 9: MSSorts A = 0 .--> the carrier of A. -/
noncomputable def MSSorts (A : UNIALG_1.UAStr.{u}) : TarskiSet.{u} :=
  FUNCOP_1.dotArrow (∅ : TarskiSet.{u}) A.carrier

theorem MSSorts_isManySortedSet (A : UNIALG_1.UAStr.{u}) :
    PBOOLE.isManySortedSet (MSSign A).carrier (MSSorts A) :=
  ⟨FUNCOP_1.dotArrow_isFunction ∅ A.carrier, (FUNCOP_1.th13 (TARSKI.singleton ∅) A.carrier).1⟩

theorem MSSorts_isNonEmpty {A : UNIALG_1.UAStr.{u}} (hAne : A.carrier ≠ (∅ : TarskiSet.{u})) :
    (∅ : TarskiSet.{u}) ∉ RELAT_1.rng (MSSorts A) := fun hmem => by
  rcases (FUNCT_1.def3 (FUNCOP_1.dotArrow_isFunction ∅ A.carrier).2).mp hmem with ⟨x, hxdom, heq⟩
  unfold FUNCOP_1.dotArrow at hxdom heq
  rw [(FUNCOP_1.th13 (TARSKI.singleton ∅) A.carrier).1] at hxdom
  rw [FUNCOP_1.th7 hxdom] at heq
  exact hAne heq.symm

/-- Mizar MSUALG_1:def 10 & def 11: MSCharact A = A.charact and MSAlg A = MSAlgebra(#MSSorts A, MSCharact A#). -/
theorem MSCharact_isManySortedFunctionOf {A : UNIALG_1.UAStr.{u}} (hA : UNIALG_1.isUniversalAlgebra A) :
    PBOOLE.isManySortedFunctionOf (MSSign A).carrier'
      (RELAT_1.comp (MSSign A).Arity (FINSEQ_2.manySortedProd (MSSign A).carrier (MSSorts A)))
      (RELAT_1.comp (MSSign A).ResultSort (MSSorts A)) A.charact := by
  have hch_fs := A.charact_isPFuncFinSequence.1
  have hsig_fs := (UNIALG_1.signature_isFinSequenceOf_NAT A).1
  have hdom_eq : RELAT_1.dom A.charact = (MSSign A).carrier' := by
    change RELAT_1.dom A.charact = RELAT_1.dom (UNIALG_1.signature A)
    rw [← FINSEQ_1.def3 hch_fs, ← FINSEQ_1.def3 hsig_fs, (UNIALG_1.def4 A).1]
  refine ⟨⟨hch_fs.1, hdom_eq⟩, fun o ho => ?_⟩
  have hM := FINSEQ_2.manySortedProd_isManySortedSet (MSSign A).carrier (MSSorts A)
  have hdomD := (comp_isManySortedSet (finSeqs_nonEmpty _) (MSSign A).arity_fn hM).2
  have hdomR := (comp_isManySortedSet singleton_zero_nonEmpty (MSSign A).resultSort_fn (MSSorts_isManySortedSet A)).2
  have hAo : FUNCT_1.apply A.charact o ∈ PARTFUN1.PFuncs (FINSEQ_1.finSeqs A.carrier) A.carrier :=
    A.charact_isPFuncFinSequence.2 _ ((FUNCT_1.def3 hch_fs.1.2).mpr ⟨o, hdom_eq.symm ▸ ho, rfl⟩)
  have hpf : PARTFUN1.isPartFunc (FUNCT_1.apply A.charact o) (FINSEQ_1.finSeqs A.carrier) A.carrier := by
    rcases (PARTFUN1.def3 _ _ _).mp hAo with ⟨_, hfun, rfl, hdom, hrng⟩
    exact ⟨hfun, RELSET_1.th4 hfun.1 hdom hrng⟩
  have hhom : MARGREL1.isHomogeneous (FUNCT_1.apply A.charact o) := hA.2.1 o _ (hdom_eq.symm ▸ ho) rfl
  have hqt : MARGREL1.isQuasiTotal A.carrier (FUNCT_1.apply A.charact o) := hA.2.2.1 o _ (hdom_eq.symm ▸ ho) rfl
  have hne : FUNCT_1.apply A.charact o ≠ ∅ := hA.2.2.2.2 o (hdom_eq.symm ▸ ho)
  have hsig_o : FUNCT_1.apply (UNIALG_1.signature A) o = MARGREL1.arity (FUNCT_1.apply A.charact o) :=
    (UNIALG_1.def4 A).2 o ho _ rfl
  have har_nat : ORDINAL1.isNatural (MARGREL1.arity (FUNCT_1.apply A.charact o)) :=
    MARGREL1.def25_isNatural _
  have hAr_o : FUNCT_1.apply (MSSign A).Arity o = FINSEQ_2.constSeq (MARGREL1.arity (FUNCT_1.apply A.charact o)) ∅ := by
    have hst_fun := FUNCT_2.functionOf_isFunction (FINSEQ_2.starMapsTo_isFunctionOf (∅ : TarskiSet.{u}))
    have hdomA := FUNCT_2.functionOf_dom_eq (MSSign A).arity_fn (finSeqs_nonEmpty _)
    change FUNCT_1.apply (RELAT_1.comp (UNIALG_1.signature A) (FINSEQ_2.starMapsTo ∅)) o = _
    rw [FUNCT_1.th12 hsig_fs.1.2 hst_fun.2 (hdomA.symm ▸ ho), hsig_o]
    exact FINSEQ_2.def6 har_nat
  have hDo : FUNCT_1.apply (RELAT_1.comp (MSSign A).Arity (FINSEQ_2.manySortedProd (MSSign A).carrier (MSSorts A))) o =
      FUNCT_2.Funcs (FINSEQ_1.Seg (MARGREL1.arity (FUNCT_1.apply A.charact o))) A.carrier := by
    have hafun := FUNCT_2.functionOf_isFunction (MSSign A).arity_fn
    rw [FUNCT_1.th12 hafun.2 hM.1.2 (hdomD.symm ▸ ho)]
    change FUNCT_1.apply (FINSEQ_2.manySortedProd (MSSign A).carrier (MSSorts A)) (theArityOf (MSSign A) o) = _
    rw [FINSEQ_2.def5 (theArityOf_mem ho)]
    change CARD_3.product (RELAT_1.comp (FUNCT_1.apply (MSSign A).Arity o) (FUNCOP_1.dotArrow ∅ A.carrier)) = _
    rw [hAr_o, FINSEQ_2.th144 har_nat ∅ A.carrier]
    exact (CARD_3.th11 (FINSEQ_1.Seg (MARGREL1.arity (FUNCT_1.apply A.charact o))) A.carrier).symm
  have hRo : FUNCT_1.apply (RELAT_1.comp (MSSign A).ResultSort (MSSorts A)) o = A.carrier := by
    have hrfun := FUNCT_2.functionOf_isFunction (MSSign A).resultSort_fn
    rw [FUNCT_1.th12 hrfun.2 (MSSorts_isManySortedSet A).1.2 (hdomR.symm ▸ ho)]
    have ho' : o ∈ RELAT_1.dom (UNIALG_1.signature A) := ho
    change FUNCT_1.apply (FUNCOP_1.dotArrow ∅ A.carrier) (FUNCT_1.apply (FUNCOP_1.mapsTo _ ∅) o) = A.carrier
    rw [FUNCOP_1.th7 ho', FUNCOP_1.dotArrow, FUNCOP_1.th7 zero_mem_singleton]
  rw [hDo, hRo]
  exact FUNCT_2.functionOf_of hpf.1 (th3 hA.1 hpf hhom hqt hne) (pf_rng_sub hpf)

/-- Mizar MSUALG_1:def 10: MSCharact A. -/
def MSCharact (A : UNIALG_1.UAStr.{u}) : TarskiSet.{u} := A.charact

/-- Mizar MSUALG_1:def 11: MSAlg A. -/
noncomputable def MSAlg (A : UNIALG_1.UAStr.{u}) (hA : UNIALG_1.isUniversalAlgebra A) : MSAlgebra (MSSign A) where
  Sorts := MSSorts A
  sorts_ms := MSSorts_isManySortedSet A
  Charact := MSCharact A
  charact_msf := MSCharact_isManySortedFunctionOf hA

theorem MSAlg_isNonEmpty {A : UNIALG_1.UAStr.{u}} (hA : UNIALG_1.isUniversalAlgebra A) :
    isNonEmpty (MSAlg A hA).toManySorted :=
  MSSorts_isNonEmpty hA.1

/-- Mizar MSUALG_1:def 12: the_sort_of A (for 1-element / trivial non-empty signature). -/
theorem theSortOf_ex {MS : ManySortedSign.{u}} (A : MSAlgebra MS) :
    ∃ c, PBOOLE.isComponent A.Sorts c ∨ MS.carrier = (∅ : TarskiSet.{u}) := by
  by_cases h : MS.carrier = ∅
  · exact ⟨∅, Or.inr h⟩
  · have hex : ∃ s, s ∈ MS.carrier := Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq fun ⟨s, hs⟩ => hall ⟨s, hs⟩)
    rcases hex with ⟨s, hs⟩
    exact ⟨FUNCT_1.apply A.Sorts s, Or.inl (SUBSET_1.isElement_of ((FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨s, A.sorts_ms.2.symm ▸ hs, rfl⟩))⟩

noncomputable def theSortOf {MS : ManySortedSign.{u}} (A : MSAlgebra MS) : TarskiSet.{u} :=
  Classical.choose (theSortOf_ex A)

theorem def12 {MS : ManySortedSign.{u}} {A : MSAlgebra MS} (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) :
    PBOOLE.isComponent A.Sorts (theSortOf A) := by
  rcases Classical.choose_spec (theSortOf_ex A) with hc | he
  · exact hc
  · exact absurd he hMSne

theorem theSortOf_eq {MS : ManySortedSign.{u}} {A : MSAlgebra MS} {s : TarskiSet.{u}}
    (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) (htriv : ZFMISC_1.isTrivial MS.carrier) (hs : s ∈ MS.carrier) :
    FUNCT_1.apply A.Sorts s = theSortOf A :=
  th5 hMSne htriv (SUBSET_1.isElement_of ((FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨s, A.sorts_ms.2.symm ▸ hs, rfl⟩)) (def12 hMSne)

theorem theSortOf_nonEmpty {MS : ManySortedSign.{u}} {A : MSAlgebra MS}
    (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) (hne : isNonEmpty A.toManySorted) :
    theSortOf A ≠ (∅ : TarskiSet.{u}) :=
  component_nonEmpty hMSne hne (def12 hMSne)

/-- Mizar MSUALG_1:6 (Th6): over a 1-element signature, Args(i, A) = (len the_arity_of i)-tuples_on (the_sort_of A). -/
theorem th6 {MS : ManySortedSign.{u}} {i : TarskiSet.{u}} {A : MSAlgebra MS}
    (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) (htriv : ZFMISC_1.isTrivial MS.carrier)
    (hi : i ∈ MS.carrier') :
    Args i A = FINSEQ_2.tuplesOn (FINSEQ_1.len (theArityOf MS i)) (theSortOf A) := by
  rw [Args_eq hi]
  have ha_fs : FINSEQ_1.isFinSequenceOf MS.carrier (theArityOf MS i) :=
    (FINSEQ_1.def11 MS.carrier _).mp (theArityOf_mem hi)
  have hlenN := FINSEQ_1.len_isNatural ha_fs.1
  have hcomp_eq : RELAT_1.comp (theArityOf MS i) A.Sorts = FUNCOP_1.mapsTo (FINSEQ_1.Seg (FINSEQ_1.len (theArityOf MS i))) (theSortOf A) := by
    have hcfun := FUNCT_1.comp_isFunction ha_fs.1.1 A.sorts_ms.1
    have hdomc : RELAT_1.dom (RELAT_1.comp (theArityOf MS i) A.Sorts) = FINSEQ_1.Seg (FINSEQ_1.len (theArityOf MS i)) := by
      rw [FINSEQ_1.def3 ha_fs.1]
      apply TARSKI.extensionality; intro k
      rw [FUNCT_1.th11 ha_fs.1.1.2, A.sorts_ms.2]
      exact ⟨fun h => h.1, fun hk => ⟨hk, ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hk, rfl⟩)⟩⟩
    refine FUNCT_1.th2 hcfun (FUNCOP_1.mapsTo_isFunction _ _) (hdomc.trans (FUNCOP_1.th13 _ _).1.symm) fun k hk => ?_
    have hkSeg : k ∈ FINSEQ_1.Seg (FINSEQ_1.len (theArityOf MS i)) := hdomc ▸ hk
    rw [FUNCT_1.th12 ha_fs.1.1.2 A.sorts_ms.1.2 hk, FUNCOP_1.th7 hkSeg]
    have hkdom : k ∈ RELAT_1.dom (theArityOf MS i) := (FINSEQ_1.def3 ha_fs.1) ▸ hkSeg
    exact theSortOf_eq hMSne htriv (ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hkdom, rfl⟩))
  rw [hcomp_eq, ← CARD_3.th11, tuplesOn_eq_Funcs hlenN]

/-- Mizar MSUALG_1:7 (Th7): Args(i, A) ⊆ (the_sort_of A)*. -/
theorem th7 {MS : ManySortedSign.{u}} {i : TarskiSet.{u}} {A : MSAlgebra MS}
    (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) (htriv : ZFMISC_1.isTrivial MS.carrier)
    (hi : i ∈ MS.carrier') :
    Args i A ⊆ FINSEQ_1.finSeqs (theSortOf A) := by
  rw [th6 hMSne htriv hi]
  intro x hx
  exact (FINSEQ_1.def11 (theSortOf A) x).mpr ((FINSEQ_2.th131 _ _ x).mpr hx).1

/-- Mizar MSUALG_1:8 (Th8): for segmental 1-element MS, Charact A is a PFuncFinSequence of the_sort_of A. -/
theorem th8 {MS : ManySortedSign.{u}} {A : MSAlgebra MS}
    (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) (htriv : ZFMISC_1.isTrivial MS.carrier)
    (hseg : isSegmental MS) :
    MARGREL1.isPFuncFinSequence (theSortOf A) A.Charact := by
  rcases hseg with ⟨n, hn, hcar'⟩
  have hfs : FINSEQ_1.isFinSequence A.Charact := ⟨A.charact_msf.1.1, n, hn, A.charact_msf.1.2.trans hcar'⟩
  refine ⟨hfs, fun y hy => ?_⟩
  rcases (FUNCT_1.def3 A.charact_msf.1.1.2).mp hy with ⟨o, hodom, rfl⟩
  have ho : o ∈ MS.carrier' := A.charact_msf.1.2 ▸ hodom
  have hfn : FUNCT_2.isFunctionOf (Den o A) (Args o A) (Result o A) := Den_isFunctionOf ho
  have hres : Result o A = theSortOf A := (Result_eq hMSne ho).trans (theSortOf_eq hMSne htriv (theResultSortOf_mem hMSne ho))
  rw [hres] at hfn
  exact (PARTFUN1.def3 _ _ _).mpr ⟨Den o A, FUNCT_2.functionOf_isFunction hfn, rfl,
    XBOOLE_1.th1 (pf_dom_sub hfn.1) (th7 hMSne htriv ho), pf_rng_sub hfn.1⟩

/-- Mizar MSUALG_1:def 13: the_charact_of A. -/
def theCharactOf {MS : ManySortedSign.{u}} (A : MSAlgebra MS) : TarskiSet.{u} := A.Charact

/-- Mizar MSUALG_1:def 14: 1-Alg A = UAStr(#the_sort_of A, the_charact_of A#). -/
noncomputable def oneAlg {MS : ManySortedSign.{u}} (A : MSAlgebra MS)
    (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) (htriv : ZFMISC_1.isTrivial MS.carrier)
    (hseg : isSegmental MS) : UNIALG_1.UAStr.{u} where
  carrier := theSortOf A
  charact := theCharactOf A
  charact_isPFuncFinSequence := th8 hMSne htriv hseg

/-- Coherence registration: 1-Alg A is a Universal_Algebra when MS is non-void and A is non-empty. -/
theorem oneAlg_isUniversalAlgebra {MS : ManySortedSign.{u}} {A : MSAlgebra MS}
    (hMSne : MS.carrier ≠ (∅ : TarskiSet.{u})) (htriv : ZFMISC_1.isTrivial MS.carrier)
    (hseg : isSegmental MS) (hnv : STRUCT_0.isNonVoid MS.toTwoSorted) (hne : isNonEmpty A.toManySorted) :
    UNIALG_1.isUniversalAlgebra (oneAlg A hMSne htriv hseg) := by
  refine ⟨theSortOf_nonEmpty hMSne hne, ?_, ?_, ?_⟩
  · intro o _ ho rfl
    have ho' : o ∈ MS.carrier' := A.charact_msf.1.2 ▸ ho
    have hdom : RELAT_1.dom (Den o A) = FINSEQ_2.tuplesOn (FINSEQ_1.len (theArityOf MS o)) (theSortOf A) := by
      rw [FUNCT_2.functionOf_dom_eq (Den_isFunctionOf ho') (Result_nonEmpty hMSne hne ho'), th6 hMSne htriv ho']
    intro x y _ _ hx hy
    change x ∈ RELAT_1.dom (Den o A) at hx; change y ∈ RELAT_1.dom (Den o A) at hy
    rw [hdom, ← FINSEQ_2.th131] at hx hy
    rw [← FINSEQ_1.def3 hx.1.1, ← FINSEQ_1.def3 hy.1.1, hx.2, hy.2]
  · intro o _ ho rfl
    have ho' : o ∈ MS.carrier' := A.charact_msf.1.2 ▸ ho
    have hdom : RELAT_1.dom (Den o A) = FINSEQ_2.tuplesOn (FINSEQ_1.len (theArityOf MS o)) (theSortOf A) := by
      rw [FUNCT_2.functionOf_dom_eq (Den_isFunctionOf ho') (Result_nonEmpty hMSne hne ho'), th6 hMSne htriv ho']
    intro x y _ hy_fs hlen hx
    change x ∈ RELAT_1.dom (Den o A) at hx; change y ∈ RELAT_1.dom (Den o A)
    rw [hdom, ← FINSEQ_2.th131] at hx ⊢
    exact ⟨hy_fs, hlen.symm.trans hx.2⟩
  · refine ⟨fun hch => hnv (A.charact_msf.1.2.symm.trans (hch ▸ RELAT_1.th38.1)), fun o ho => ?_⟩
    exact th1 hMSne hne (A.charact_msf.1.2 ▸ ho)

/-- Mizar MSUALG_1:9 (Th9): for Universal_Algebra A, A = 1-Alg (MSAlg A). -/
theorem th9 {A : UNIALG_1.UAStr.{u}} (hA : UNIALG_1.isUniversalAlgebra A) :
    A = oneAlg (MSAlg A hA) singleton_zero_nonEmpty (MSSign_props hA).2.2 (MSSign_props hA).1 := by
  have hsort : theSortOf (MSAlg A hA) = A.carrier := by
    have h := theSortOf_eq (A := MSAlg A hA) singleton_zero_nonEmpty (MSSign_props hA).2.2 zero_mem_singleton
    rw [← h]; exact FUNCOP_1.th7 zero_mem_singleton
  rcases A with ⟨⟨c⟩, ch, hch⟩
  unfold oneAlg theCharactOf MSAlg MSCharact
  dsimp only at hsort ⊢
  congr 1
  exact congrArg STRUCT_0.OneSorted.mk hsort.symm

/-- Mizar MSUALG_1:10 (Th10): MSSign A equals ManySortedSign(#{0}, dom signature A, (*-->0)*signature A, dom signature A --> 0#). -/
theorem th10 {A : UNIALG_1.UAStr.{u}} {f : TarskiSet.{u}}
    (hf : FUNCT_2.isFunctionOf f (RELAT_1.dom (UNIALG_1.signature A)) (FINSEQ_1.finSeqs (TARSKI.singleton (∅ : TarskiSet.{u}))))
    (hfeq : f = RELAT_1.comp (UNIALG_1.signature A) (FINSEQ_2.starMapsTo (∅ : TarskiSet.{u}))) :
    MSSign A = {
      carrier := TARSKI.singleton (∅ : TarskiSet.{u})
      carrier' := RELAT_1.dom (UNIALG_1.signature A)
      Arity := f
      ResultSort := FUNCOP_1.mapsTo (RELAT_1.dom (UNIALG_1.signature A)) (∅ : TarskiSet.{u})
      arity_fn := hf
      resultSort_fn := (MSSign A).resultSort_fn
    } := by
  unfold MSSign
  subst hfeq
  rfl

end MSUALG_1
