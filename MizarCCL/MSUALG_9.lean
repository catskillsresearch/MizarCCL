module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.RELAT_1
public import MizarCCL.RELAT_2
public import MizarCCL.STRUCT_0
public import MizarCCL.SETFAM_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PBOOLE
public import MizarCCL.EQREL_1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FINSEQ_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.MCART_1
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_3
public import MizarCCL.TREES_4
public import MizarCCL.FUNCT_6
public import MizarCCL.FUNCOP_1
public import MizarCCL.PZFMISC1
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_2
public import MizarCCL.PRALG_1
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE
public import MizarCCL.PRALG_2
public import MizarCCL.MSAFREE2
public import MizarCCL.MSUALG_4
public import MizarCCL.MSSUBFAM
public import MizarCCL.CLOSURE2
public import MizarCCL.MSUALG_5
public import MizarCCL.MSUALG_6
public import MizarCCL.MSUALG_7
public import MizarCCL.PRALG_3
public import MizarCCL.AXIOMS

/-!
# MizarCCL.MSUALG_9

Faithful Lean 4 translation of Mizar article `MSUALG_9`
(*On the Trivial Many Sorted Algebras and Many Sorted Congruences*, Artur Korniłowicz, 1996).

Covers:
- Cluster registrations (`Reg1`–`Reg9`): finite-yielding elements of `Bool M`, non-empty
  finite-yielding `ManySortedSubset`s, `Args(o, A)` FinSequence-like, `(SORTS F).s` functional,
  `FreeGen X` free non-empty, `FreeMSA X` free, `[:A, B:]` non-empty, `Trivial_Algebra S`
  finite-yielding non-empty
- Definitions (`Def1`–`Def2`): many-sorted projections `Mpr1` and `Mpr2`
- Lemma `Lm1` and Theorems `Th1`–`Th36`: projections, trivial algebras, `Reverse X` injectivity,
  epimorphisms/homomorphisms, `Mpr1`/`Mpr2` properties, trivial algebra characterization,
  meets of congruences, quotient algebra congruences, and the homomorphism factorization theorem.
-/

@[expose] public section

namespace MSUALG_9

universe u
open Classical

/-! ## Section 1: Preliminaries — Cluster Registrations (Reg1–Reg7) -/

/-- Cluster registration 1: for any `ManySortedSet M` of `I`, there exists a finite-yielding
element of `Bool M` (namely `EmptyMS I`). -/
theorem exists_finiteYielding_mem_Bool {I M : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) :
    ∃ x : TarskiSet.{u}, x ∈ CLOSURE2.Bool I M ∧ FINSET_1.isFiniteYielding x := by
  have hEms : PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (∅ : TarskiSet.{u})) :=
    ⟨FUNCOP_1.mapsTo_isFunction I ∅, (FUNCOP_1.th13 I ∅).1⟩
  refine ⟨FUNCOP_1.mapsTo I ∅, ?_, fun y hy => ?_⟩
  · refine (CLOSURE2.def1 hM).mpr ⟨hEms, fun i hi x hx => ?_⟩
    rw [FUNCOP_1.th7 hi] at hx; exact False.elim ((XBOOLE_0.empty_iff x).mp hx)
  · rcases (FUNCT_1.def3 hEms.1.2).mp hy with ⟨i, hi, rfl⟩
    rw [hEms.2] at hi
    rw [FUNCOP_1.th7 hi]
    exact FINSET_1.empty_isFinite

/-- Cluster registration 2: for a non-empty `ManySortedSet M` of `I`, there exists a non-empty
finite-yielding `ManySortedSubset` of `M`. -/
theorem exists_nonEmpty_finiteYielding_MSSubset {I M : TarskiSet.{u}}
    (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M) :
    ∃ C : TarskiSet.{u}, PBOOLE.isManySortedSubset I M C ∧
      RELAT_1.isEmptyYielding C ∧ FINSET_1.isFiniteYielding C := by
  let f : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then
      TARSKI.singleton (Classical.choose (XBOOLE_0.th7 ((PBOOLE.def13_redef hM).mp hMne i hi)))
    else ∅
  let C := PBOOLE.msLambda I f
  have hCms := PBOOLE.msLambda_isManySortedSet I f
  refine ⟨C, ⟨hCms, fun i hi x hx => ?_⟩, ?_, fun y hy => ?_⟩
  · rw [PBOOLE.msLambda_apply _ hi] at hx
    dsimp only [f] at hx; rw [dite_eq_left hi] at hx
    rw [(TARSKI.singleton_iff _ _).mp hx]
    exact Classical.choose_spec (XBOOLE_0.th7 ((PBOOLE.def13_redef hM).mp hMne i hi))
  · refine (PBOOLE.def13_redef hCms).mpr fun i hi => ?_
    rw [PBOOLE.msLambda_apply _ hi]
    dsimp only [f]; rw [dite_eq_left hi]
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.singleton_iff _ _).mpr rfl)
  · rcases (FUNCT_1.def3 hCms.1.2).mp hy with ⟨i, hi, rfl⟩
    rw [hCms.2] at hi
    rw [PBOOLE.msLambda_apply _ hi]
    dsimp only [f]; rw [dite_eq_left hi]
    exact FINSET_1.singleton_isFinite _

/-- Cluster registration 3: every element of `Args(o, A)` is `FinSequence-like`. -/
theorem Args_mem_isFinSequence {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {o x : TarskiSet.{u}} (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (_hAne : MSUALG_1.isNonEmpty A.toManySorted) (ho : o ∈ S.carrier')
    (hx : x ∈ MSUALG_1.Args o A) : FINSEQ_1.isFinSequence x := by
  have h3 := PRALG_2.th3 (U0 := A) hSne ho
  rw [h3.1] at hx
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have hcfun := FUNCT_1.comp_isFunction ha_fs.1.1 A.sorts_ms.1
  rcases (CARD_3.def5 hcfun x).mp hx with ⟨f, hfun, rfl, hdom, _⟩
  refine ⟨hfun, ?_⟩
  rcases ha_fs.1.2 with ⟨n, hn, hdom_ar⟩
  refine ⟨n, hn, hdom.trans ?_⟩
  refine TARSKI.extensionality fun k => ⟨fun hk => ?_, fun hk => ?_⟩
  · exact hdom_ar ▸ ((FUNCT_1.th11 ha_fs.1.1.2).mp hk).1
  · have hkar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdom_ar.symm ▸ hk
    refine (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hkar, A.sorts_ms.2.symm ▸ ?_⟩
    exact ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨k, hkar, rfl⟩)

/-- Cluster registration 4: every element of `(SORTS F).s` is a function (hence a relation). -/
theorem SORTS_mem_isFunction {I : TarskiSet.{u}} {S : MSUALG_1.ManySortedSign.{u}}
    {F s x : TarskiSet.{u}} (hs : s ∈ S.carrier)
    (hx : x ∈ FUNCT_1.apply (PRALG_2.SORTS I S F) s) :
    FUNCT_1.isFunction x := by
  rw [PRALG_2.def10 hs] at hx
  rcases (CARD_3.def5 (PRALG_2.Carrier_isManySortedSet I s F).1 x).mp hx with ⟨g, hfun, rfl, _, _⟩
  exact hfun

/-- Cluster registration 5: `FreeGen X` is free and non-empty. -/
theorem FreeGen_isFree_nonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : RELAT_1.isEmptyYielding X) :
    MSAFREE.isFreeGeneratorSet (MSAFREE.FreeMSA hSne hvoid hXms hXne) (MSAFREE.FreeGen S X) ∧
      RELAT_1.isEmptyYielding (MSAFREE.FreeGen S X) :=
  ⟨MSAFREE.th16 hSne hvoid hXms hXne, MSAFREE.th14 hvoid hXms hXne⟩

/-- Cluster registration 6: `FreeMSA X` is free. -/
theorem FreeMSA_isFree {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X) (hXne : RELAT_1.isEmptyYielding X) :
    MSAFREE.isFreeMSAlgebra hSne (MSAFREE.FreeMSA hSne hvoid hXms hXne) :=
  MSAFREE.th17 hSne hvoid hXms hXne

/-- Cluster registration 7: `[:A, B:]` is non-empty when `A` and `B` are non-empty. -/
theorem prodMSAlg_isNonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    {A B : MSUALG_1.MSAlgebra S}
    (hA : MSUALG_1.isNonEmpty A.toManySorted) (hB : MSUALG_1.isNonEmpty B.toManySorted) :
    MSUALG_1.isNonEmpty (PRALG_2.prodMSAlg hSne hA hB).toManySorted := by
  refine (PBOOLE.def13_redef (PRALG_2.prodMSAlg hSne hA hB).sorts_ms).mpr fun s hs => ?_
  change FUNCT_1.apply (PBOOLE.msProd S.carrier A.Sorts B.Sorts) s ≠ ∅
  rw [PBOOLE.def16 hs]
  have hAs := (PBOOLE.def13_redef A.sorts_ms).mp hA s hs
  have hBs := (PBOOLE.def13_redef B.sorts_ms).mp hB s hs
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hAs
  obtain ⟨b, hb⟩ := XBOOLE_0.th7 hBs
  exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨ha, hb⟩)

/-! ## Section 2: General Preliminaries (Th1–Th19) -/

/-- `MSUALG_9:1` (`Th1`) — if `a ∈ dom f` and `f.a ∈ [:X, Y:]`, then `f.a = [(pr1 f).a, (pr2 f).a]`. -/
theorem th1 {X Y a f : TarskiSet.{u}} (ha : a ∈ RELAT_1.dom f)
    (hfa : FUNCT_1.apply f a ∈ ZFMISC_1.product X Y) :
    FUNCT_1.apply f a = TARSKI.pair (FUNCT_1.apply (MCART_1.pr1 f) a) (FUNCT_1.apply (MCART_1.pr2 f) a) := by
  rcases (ZFMISC_1.def2 X Y _).mp hfa with ⟨x, y, _, _, hxy⟩
  rw [(MCART_1.pr1_spec f).2.2 a ha, (MCART_1.pr2_spec f).2.2 a ha, hxy,
      (MCART_1.th7 x y).1, (MCART_1.th7 x y).2]

/-- `MSUALG_9:2` (`Th2`) — for non-empty `X` and `f : X → {Y}`, `rng f = {Y}`. -/
theorem th2 {X Y f : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (hf : FUNCT_2.isFunctionOf f X (TARSKI.singleton Y)) :
    RELAT_1.rng f = TARSKI.singleton Y := by
  have hfun := FUNCT_2.functionOf_isFunction hf
  have hdom : RELAT_1.dom f = X :=
    FUNCT_2.functionOf_dom_eq hf (fun h0 => (XBOOLE_0.empty_iff Y).mp (h0 ▸ (TARSKI.singleton_iff Y Y).mpr rfl))
  obtain ⟨x0, hx0⟩ := XBOOLE_0.th7 hX
  refine TARSKI.extensionality fun z => ⟨fun hz => FUNCT_2.functionOf_rng_sub hf z hz, fun hz => ?_⟩
  rw [(TARSKI.singleton_iff Y z).mp hz]
  have hfx0_mem : FUNCT_1.apply f x0 ∈ RELAT_1.rng f :=
    (FUNCT_1.def3 hfun.2).mpr ⟨x0, hdom.symm ▸ hx0, rfl⟩
  have hfx0_eq : FUNCT_1.apply f x0 = Y :=
    (TARSKI.singleton_iff Y _).mp (FUNCT_2.functionOf_rng_sub hf _ hfx0_mem)
  exact hfx0_eq ▸ hfx0_mem

/-- `MSUALG_9:3` (`Th3`) — `Class(nabla I) ⊆ {I}`. -/
theorem th3 (I : TarskiSet.{u}) :
    EQREL_1.Classes I (EQREL_1.nabla I) ⊆ TARSKI.singleton I := by
  intro x hx
  rcases (EQREL_1.def3 (EQREL_1.th4 I)).mp hx with ⟨a, ha, rfl⟩
  have hcl : EQREL_1.Class (EQREL_1.nabla I) a = I := by
    have hrel : RELAT_1.isRelation (EQREL_1.nabla I) := fun z hz => by
      rcases (ZFMISC_1.def2 I I z).mp hz with ⟨u, v, _, _, rfl⟩; exact ⟨u, v, rfl⟩
    refine TARSKI.extensionality fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · exact (ZFMISC_1.th87.mp ((EQREL_1.th18 hrel a y).mp hy)).2
    · exact (EQREL_1.th18 hrel a y).mpr (ZFMISC_1.th87.mpr ⟨ha, hy⟩)
  exact (TARSKI.singleton_iff I _).mpr hcl

/-- `MSUALG_9:4` (`Th4`) — for non-empty `I`, `Class(nabla I) = {I}`. -/
theorem th4 {I : TarskiSet.{u}} (hI : I ≠ (∅ : TarskiSet.{u})) :
    EQREL_1.Classes I (EQREL_1.nabla I) = TARSKI.singleton I := by
  obtain ⟨a, ha⟩ := XBOOLE_0.th7 hI
  refine TARSKI.extensionality fun x => ⟨fun hx => th3 I x hx, fun hx => ?_⟩
  rw [(TARSKI.singleton_iff I x).mp hx]
  have hcl : EQREL_1.Class (EQREL_1.nabla I) a = I := by
    have hrel : RELAT_1.isRelation (EQREL_1.nabla I) := fun z hz => by
      rcases (ZFMISC_1.def2 I I z).mp hz with ⟨u, v, _, _, rfl⟩; exact ⟨u, v, rfl⟩
    refine TARSKI.extensionality fun y => ⟨fun hy => (ZFMISC_1.th87.mp ((EQREL_1.th18 hrel a y).mp hy)).2,
      fun hy => (EQREL_1.th18 hrel a y).mpr (ZFMISC_1.th87.mpr ⟨ha, hy⟩)⟩
  exact (EQREL_1.def3 (EQREL_1.th4 I)).mpr ⟨a, ha, hcl.symm⟩

/-- `MSUALG_9:5` (`Th5`) — there exists a `ManySortedSet A` of `I` with `{A} = I --> {a}`. -/
theorem th5 (I a : TarskiSet.{u}) :
    ∃ A : TarskiSet.{u}, PBOOLE.isManySortedSet I A ∧
      PZFMISC1.msSingleton I A = FUNCOP_1.mapsTo I (TARSKI.singleton a) := by
  let A := FUNCOP_1.mapsTo I a
  have hAms : PBOOLE.isManySortedSet I A := ⟨FUNCOP_1.mapsTo_isFunction I a, (FUNCOP_1.th13 I a).1⟩
  refine ⟨A, hAms, ?_⟩
  have h1 := PZFMISC1.msSingleton_isManySortedSet I A
  have h2 : PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (TARSKI.singleton a)) :=
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  refine FUNCT_1.th2 h1.1 h2.1 (h1.2.trans h2.2.symm) fun i hi => ?_
  have hi' : i ∈ I := h1.2 ▸ hi
  rw [PZFMISC1.def1 hi', FUNCOP_1.th7 hi', FUNCOP_1.th7 hi']

/-- `MSUALG_9:6` (`Th6`) — every `ManySortedSet A` of `I` is a subset of a non-empty `ManySortedSet B` of `I`. -/
theorem th6 {I A : TarskiSet.{u}} (_hA : PBOOLE.isManySortedSet I A) :
    ∃ B : TarskiSet.{u}, PBOOLE.isManySortedSet I B ∧ RELAT_1.isEmptyYielding B ∧ PBOOLE.msSub I A B := by
  let B := PBOOLE.msLambda I (fun i => FUNCT_1.apply A i ∪ TARSKI.singleton (∅ : TarskiSet.{u}))
  have hBms := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.apply A i ∪ TARSKI.singleton (∅ : TarskiSet.{u}))
  refine ⟨B, hBms, (PBOOLE.def13_redef hBms).mpr fun i hi => ?_, fun i hi x hx => ?_⟩
  · rw [PBOOLE.msLambda_apply _ hi]
    exact fun h0 => (XBOOLE_0.empty_iff _).mp
      (h0 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.singleton_iff _ _).mpr rfl)))
  · rw [PBOOLE.msLambda_apply _ hi]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)

/-- `MSUALG_9:7` (`Th7`) — every finite-yielding `ManySortedSubset B` of a non-empty `ManySortedSet M`
is contained in a non-empty finite-yielding `ManySortedSubset C` of `M`. -/
theorem th7 {I M B : TarskiSet.{u}} (hM : PBOOLE.isManySortedSet I M) (hMne : RELAT_1.isEmptyYielding M)
    (hB : PBOOLE.isManySortedSubset I M B) (hBfin : FINSET_1.isFiniteYielding B) :
    ∃ C : TarskiSet.{u}, PBOOLE.isManySortedSubset I M C ∧ RELAT_1.isEmptyYielding C ∧
      FINSET_1.isFiniteYielding C ∧ PBOOLE.msSub I B C := by
  obtain ⟨D, hDsub, hDne, hDfin⟩ := exists_nonEmpty_finiteYielding_MSSubset hM hMne
  let C := PBOOLE.msLambda I (fun i => FUNCT_1.apply B i ∪ FUNCT_1.apply D i)
  have hCms := PBOOLE.msLambda_isManySortedSet I (fun i => FUNCT_1.apply B i ∪ FUNCT_1.apply D i)
  refine ⟨C, ⟨hCms, fun i hi x hx => ?_⟩, ?_, ?_, fun i hi x hx => ?_⟩
  · rw [PBOOLE.msLambda_apply _ hi] at hx
    rcases (XBOOLE_0.def3 _ _ _).mp hx with hxB | hxD
    · exact hB.2 i hi x hxB
    · exact hDsub.2 i hi x hxD
  · refine (PBOOLE.def13_redef hCms).mpr fun i hi => ?_
    rw [PBOOLE.msLambda_apply _ hi]
    obtain ⟨d, hd⟩ := XBOOLE_0.th7 ((PBOOLE.def13_redef hDsub.1).mp hDne i hi)
    exact fun h0 => (XBOOLE_0.empty_iff d).mp (h0 ▸ (XBOOLE_0.def3 _ _ _).mpr (Or.inr hd))
  · intro y hy
    rcases (FUNCT_1.def3 hCms.1.2).mp hy with ⟨i, hi, rfl⟩
    rw [hCms.2] at hi
    rw [PBOOLE.msLambda_apply _ hi]
    have hBi : FINSET_1.isFinite (FUNCT_1.apply B i) :=
      hBfin _ ((FUNCT_1.def3 hB.1.1.2).mpr ⟨i, hB.1.2.symm ▸ hi, rfl⟩)
    have hDi : FINSET_1.isFinite (FUNCT_1.apply D i) :=
      hDfin _ ((FUNCT_1.def3 hDsub.1.1.2).mpr ⟨i, hDsub.1.2.symm ▸ hi, rfl⟩)
    exact FINSET_1.union_isFinite hBi hDi
  · rw [PBOOLE.msLambda_apply _ hi]
    exact (XBOOLE_0.def3 _ _ _).mpr (Or.inl hx)

/-- `MSUALG_9:8` (`Th8`) — any two `ManySortedFunction`s `F, G : A → {B}` are equal. -/
theorem th8 {I A B F G : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A (PZFMISC1.msSingleton I B) F)
    (hG : PBOOLE.isManySortedFunctionOf I A (PZFMISC1.msSingleton I B) G) : F = G := by
  refine FUNCT_1.th2 hF.1.1 hG.1.1 (hF.1.2.trans hG.1.2.symm) fun i hi => ?_
  have hi' : i ∈ I := hF.1.2 ▸ hi
  have hFi := hF.2 i hi'; have hGi := hG.2 i hi'
  rw [PZFMISC1.def1 hi'] at hFi hGi
  have hne : TARSKI.singleton (FUNCT_1.apply B i) ≠ (∅ : TarskiSet.{u}) :=
    fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.singleton_iff _ _).mpr rfl)
  have hFfun := FUNCT_2.functionOf_isFunction hFi
  have hGfun := FUNCT_2.functionOf_isFunction hGi
  have hFdom := FUNCT_2.functionOf_dom_eq hFi hne
  have hGdom := FUNCT_2.functionOf_dom_eq hGi hne
  refine FUNCT_1.th2 hFfun hGfun (hFdom.trans hGdom.symm) fun x hx => ?_
  have hxA : x ∈ FUNCT_1.apply A i := hFdom ▸ hx
  have h1 := (TARSKI.singleton_iff _ _).mp
    (FUNCT_2.functionOf_rng_sub hFi _ ((FUNCT_1.def3 hFfun.2).mpr ⟨x, hFdom.symm ▸ hxA, rfl⟩))
  have h2 := (TARSKI.singleton_iff _ _).mp
    (FUNCT_2.functionOf_rng_sub hGi _ ((FUNCT_1.def3 hGfun.2).mpr ⟨x, hGdom.symm ▸ hxA, rfl⟩))
  exact h1.trans h2.symm

/-- `MSUALG_9:9` (`Th9`) — any `ManySortedFunction F : A → {B}` with `A` non-empty is `"onto"`. -/
theorem th9 {I A B F : TarskiSet.{u}}
    (hA : PBOOLE.isManySortedSet I A) (hAne : RELAT_1.isEmptyYielding A)
    (hF : PBOOLE.isManySortedFunctionOf I A (PZFMISC1.msSingleton I B) F) :
    MSUALG_3.isMSOnto I (PZFMISC1.msSingleton I B) F := by
  intro i hi
  have hFi := hF.2 i hi
  rw [PZFMISC1.def1 hi] at hFi ⊢
  exact th2 ((PBOOLE.def13_redef hA).mp hAne i hi) hFi

/-- `MSUALG_9:10` (`Th10`) — any `ManySortedFunction F : {A} → B` with `B` non-empty is `"1-1"`. -/
theorem th10 {I A B F : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hF : PBOOLE.isManySortedFunctionOf I (PZFMISC1.msSingleton I A) B F) :
    MSUALG_3.isMSOneToOne F := by
  refine (MSUALG_3.th1 hF.1).mpr fun i hi => ?_
  have hFi := hF.2 i hi
  rw [PZFMISC1.def1 hi] at hFi
  have hdom := FUNCT_2.functionOf_dom_eq hFi ((PBOOLE.def13_redef hB).mp hBne i hi)
  intro x1 x2 hx1 hx2 _
  rw [hdom] at hx1 hx2
  exact ((TARSKI.singleton_iff _ _).mp hx1).trans ((TARSKI.singleton_iff _ _).mp hx2).symm

/-- `MSUALG_9:11` (`Th11`) — for non-empty `X`, `Reverse X` is `"1-1"`. -/
theorem th11 {S : MSUALG_1.ManySortedSign.{u}}
    (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {X : TarskiSet.{u}} (hXms : PBOOLE.isManySortedSet S.carrier X)
    (hXne : RELAT_1.isEmptyYielding X) :
    MSUALG_3.isMSOneToOne (MSAFREE.Reverse S X) := by
  refine (MSUALG_3.th1 (MSAFREE.Reverse_isManySortedFunctionOf hvoid hXms).1).mpr fun s hs => ?_
  rw [MSAFREE.Reverse_apply hs]
  have hfn := MSAFREE.ReverseAt_isFunctionOf hvoid hXms hs
  have hdom := FUNCT_2.functionOf_dom_eq hfn ((PBOOLE.def13_redef hXms).mp hXne s hs)
  intro t1 t2 ht1 ht2 heq
  rw [hdom] at ht1 ht2
  obtain ⟨x1, hx1, rfl⟩ := (MSAFREE.FreeGenAt_mem hvoid hXms hs).mp ht1
  obtain ⟨x2, hx2, rfl⟩ := (MSAFREE.FreeGenAt_mem hvoid hXms hs).mp ht2
  rw [MSAFREE.ReverseAt_apply hvoid hXms hs hx1, MSAFREE.ReverseAt_apply hvoid hXms hs hx2] at heq
  rw [heq]

/-- `MSUALG_9:12` (`Th12`) — for a non-empty finite-yielding `ManySortedSet A` of `I`,
there exists an `"onto"` `ManySortedFunction` from `I --> NAT` to `A`. -/
theorem th12 {I A : TarskiSet.{u}} (hA : PBOOLE.isManySortedSet I A)
    (hAne : RELAT_1.isEmptyYielding A) (hAfin : FINSET_1.isFiniteYielding A) :
    ∃ F : TarskiSet.{u},
      PBOOLE.isManySortedFunctionOf I (FUNCOP_1.mapsTo I NUMBERS.NAT) A F ∧
      MSUALG_3.isMSOnto I A F := by
  have hex : ∀ i, i ∈ I → ∃ f : TarskiSet.{u},
      FUNCT_2.isFunctionOf f NUMBERS.NAT (FUNCT_1.apply A i) ∧
      RELAT_1.rng f = FUNCT_1.apply A i := by
    intro i hi
    have hAi_ne := (PBOOLE.def13_redef hA).mp hAne i hi
    have hAi_fin : FINSET_1.isFinite (FUNCT_1.apply A i) :=
      hAfin _ ((FUNCT_1.def3 hA.1.2).mpr ⟨i, hA.2.symm ▸ hi, rfl⟩)
    obtain ⟨p, hp_fs, hp_rng⟩ := (FINSEQ_1.th52 _).mp hAi_fin
    obtain ⟨a0, ha0⟩ := XBOOLE_0.th7 hAi_ne
    let gfn : TarskiSet.{u} → TarskiSet.{u} := fun n =>
      if n ∈ RELAT_1.dom p then FUNCT_1.apply p n else a0
    let f := PBOOLE.msLambda NUMBERS.NAT gfn
    have hf_ms := PBOOLE.msLambda_isManySortedSet NUMBERS.NAT gfn
    have hf_fn : FUNCT_2.isFunctionOf f NUMBERS.NAT (FUNCT_1.apply A i) := by
      refine FUNCT_2.functionOf_of hf_ms.1 hf_ms.2 fun y hy => ?_
      rcases (FUNCT_1.def3 hf_ms.1.2).mp hy with ⟨n, hn, rfl⟩
      rw [hf_ms.2] at hn
      rw [PBOOLE.msLambda_apply gfn hn]; dsimp only [gfn]
      have := Classical.propDecidable (n ∈ RELAT_1.dom p)
      by_cases hnp : n ∈ RELAT_1.dom p
      · rw [ite_eq_left hnp]
        exact hp_rng ▸ (FUNCT_1.def3 hp_fs.1.2).mpr ⟨n, hnp, rfl⟩
      · rw [ite_eq_right hnp]; exact ha0
    refine ⟨f, hf_fn, TARSKI.extensionality fun y =>
      ⟨fun hy => FUNCT_2.functionOf_rng_sub hf_fn y hy, fun hy => ?_⟩⟩
    rw [hp_rng] at hy
    rcases (FUNCT_1.def3 hp_fs.1.2).mp hy with ⟨k, hk, rfl⟩
    rcases hp_fs.2 with ⟨m, hm, hdom_p⟩
    have hk_nat : k ∈ NUMBERS.NAT := by
      rw [hdom_p] at hk
      exact ((FINSEQ_1.def1 m k).mp hk).1
    refine (FUNCT_1.def3 hf_ms.1.2).mpr ⟨k, hf_ms.2.symm ▸ hk_nat, ?_⟩
    rw [PBOOLE.msLambda_apply gfn hk_nat]; dsimp only [gfn]; rw [ite_eq_left hk]
  let Ffn : TarskiSet.{u} → TarskiSet.{u} := fun i =>
    if hi : i ∈ I then Classical.choose (hex i hi) else ∅
  let F := PBOOLE.msLambda I Ffn
  have hFms := PBOOLE.msLambda_isManySortedSet I Ffn
  refine ⟨F, ⟨hFms, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [PBOOLE.msLambda_apply Ffn hi, FUNCOP_1.th7 hi]; dsimp only [Ffn]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hex i hi)).1
  · rw [PBOOLE.msLambda_apply Ffn hi]; dsimp only [Ffn]; rw [dite_eq_left hi]
    exact (Classical.choose_spec (hex i hi)).2

/-- `MSUALG_9:13` (`Th13`) — two elements of `product A.Sorts` agreeing under all `proj(A.Sorts, i)`
are equal. -/
theorem th13 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {f g : TarskiSet.{u}} (hf : f ∈ CARD_3.product A.Sorts) (hg : g ∈ CARD_3.product A.Sorts)
    (hproj : ∀ i, FUNCT_1.apply (CARD_3.proj A.Sorts i) f = FUNCT_1.apply (CARD_3.proj A.Sorts i) g) :
    f = g := by
  rcases (CARD_3.def5 A.sorts_ms.1 f).mp hf with ⟨f', hff, rfl, hfdom, _⟩
  rcases (CARD_3.def5 A.sorts_ms.1 g).mp hg with ⟨g', hgf, rfl, hgdom, _⟩
  refine FUNCT_1.th2 hff hgf (hfdom.trans hgdom.symm) fun i hi => ?_
  have h1 := hproj i
  rw [(CARD_3.def16 A.Sorts i).2 f ((CARD_3.def16 A.Sorts i).1.symm ▸ hf), (CARD_3.def16 A.Sorts i).2 g ((CARD_3.def16 A.Sorts i).1.symm ▸ hg)] at h1
  exact h1

/-- `MSUALG_9:14` (`Th14`) — two elements of `product Carrier(A, s)` agreeing under all
`proj(Carrier(A, s), a)` for `a ∈ I` are equal. -/
theorem th14 {I s A f g : TarskiSet.{u}}
    (hf : f ∈ CARD_3.product (PRALG_2.Carrier I s A))
    (hg : g ∈ CARD_3.product (PRALG_2.Carrier I s A))
    (hproj : ∀ a, a ∈ I →
      FUNCT_1.apply (CARD_3.proj (PRALG_2.Carrier I s A) a) f =
      FUNCT_1.apply (CARD_3.proj (PRALG_2.Carrier I s A) a) g) :
    f = g := by
  have hCms := PRALG_2.Carrier_isManySortedSet I s A
  rcases (CARD_3.def5 hCms.1 f).mp hf with ⟨f', hff, rfl, hfdom, _⟩
  rcases (CARD_3.def5 hCms.1 g).mp hg with ⟨g', hgf, rfl, hgdom, _⟩
  refine FUNCT_1.th2 hff hgf (hfdom.trans hgdom.symm) fun a ha => ?_
  have haI : a ∈ I := hCms.2 ▸ (hfdom ▸ ha)
  have h1 := hproj a haI
  rw [(CARD_3.def16 (PRALG_2.Carrier I s A) a).2 f ((CARD_3.def16 (PRALG_2.Carrier I s A) a).1.symm ▸ hf), (CARD_3.def16 (PRALG_2.Carrier I s A) a).2 g ((CARD_3.def16 (PRALG_2.Carrier I s A) a).1.symm ▸ hg)] at h1
  exact h1

/-- `MSUALG_9:15` (`Th15`) — a homomorphism `h1 : B → C` into a subalgebra `C` of `A` is also a
homomorphism `B → A`. -/
theorem th15 {S : MSUALG_1.ManySortedSign.{u}} {A B C : MSUALG_1.MSAlgebra S}
    {h1 h2 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (_hBne : MSUALG_1.isNonEmpty B.toManySorted)
    (hCne : MSUALG_1.isNonEmpty C.toManySorted)
    (hCsub : MSUALG_2.isMSSubAlgebra A C)
    (hh1_msf : PBOOLE.isManySortedFunctionOf S.carrier B.Sorts C.Sorts h1)
    (hh1_hom : MSUALG_3.isHomomorphism B C h1)
    (hh2_msf : PBOOLE.isManySortedFunctionOf S.carrier B.Sorts A.Sorts h2)
    (heq : h1 = h2) :
    MSUALG_3.isHomomorphism B A h2 := by
  subst heq
  intro o ho hArgsB x hx
  have hhom := hh1_hom o ho hArgsB x hx
  have hArgsC : MSUALG_1.Args o C ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hCne ho
  have hArgsA : MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hAne ho
  rw [MSUALG_3.hashApp_eq_msApp hSne ho hh1_msf hx hArgsB hArgsC] at hhom
  rw [MSUALG_3.hashApp_eq_msApp hSne ho hh2_msf hx hArgsB hArgsA]
  have hms_mem : MSUALG_3.msApp o h1 x ∈ MSUALG_1.Args o C :=
    MSUALG_3.msApp_mem_Args hSne ho hh1_msf hx hArgsC
  have hDenC : MSUALG_1.Den o C = RELAT_1.restrict (MSUALG_1.Den o A) (MSUALG_1.Args o C) := by
    unfold MSUALG_1.Den
    rw [hCsub.2.2]
    unfold MSUALG_2.Opers MSUALG_2.operRestrict
    rw [PBOOLE.msLambda_apply _ ho]
    rfl
  have hDenA_fun : FUNCT_1.isFunction (MSUALG_1.Den o A) := FUNCT_2.functionOf_isFunction (A.charact_msf.2 o ho)
  rw [hDenC, FUNCT_1.th49 hDenA_fun.2 hms_mem] at hhom
  exact hhom

/-- `MSUALG_9:16` (`Th16`) — if `F : A → B` is a monomorphism, then `A` and `Image F` are isomorphic. -/
theorem th16 {S : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hBne : MSUALG_1.isNonEmpty B.toManySorted)
    (hF_msf : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts B.Sorts F)
    (hmono : MSUALG_3.isMonomorphism A B F) :
    MSUALG_3.areIsomorphic A (MSUALG_3.Image A B F hSne hF_msf hmono.1 hAne hBne) := by
  let Im := MSUALG_3.Image A B F hSne hF_msf hmono.1 hAne hBne
  have hF_im : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts Im.Sorts F := by
    refine ⟨hF_msf.1, fun s hs => ?_⟩
    have hFs_fn := hF_msf.2 s hs
    have hFs_fun := FUNCT_2.functionOf_isFunction hFs_fn
    have hFs_dom := FUNCT_2.functionOf_dom_eq hFs_fn ((PBOOLE.def13_redef B.sorts_ms).mp hBne s hs)
    refine FUNCT_2.functionOf_of hFs_fun hFs_dom fun y hy => ?_
    change y ∈ FUNCT_1.apply (MSUALG_3.imageSorts A F) s
    unfold MSUALG_3.imageSorts PBOOLE.msImage
    rw [PBOOLE.msLambda_apply _ hs]
    rcases (FUNCT_1.def3 hFs_fun.2).mp hy with ⟨x, hx, rfl⟩
    exact (RELAT_1.def13 _ _ _).mpr ⟨x, ((FUNCT_1.def2 (f := FUNCT_1.apply F s) (x := x)).1 hx), hFs_dom ▸ hx⟩
  have hF_onto : MSUALG_3.isMSOnto S.carrier Im.Sorts F := by
    intro s hs
    have hFs_fn := hF_msf.2 s hs
    have hFs_fun := FUNCT_2.functionOf_isFunction hFs_fn
    have hFs_dom := FUNCT_2.functionOf_dom_eq hFs_fn ((PBOOLE.def13_redef B.sorts_ms).mp hBne s hs)
    change RELAT_1.rng (FUNCT_1.apply F s) = FUNCT_1.apply (MSUALG_3.imageSorts A F) s
    unfold MSUALG_3.imageSorts PBOOLE.msImage
    rw [PBOOLE.msLambda_apply _ hs]
    refine TARSKI.extensionality fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · rcases (FUNCT_1.def3 hFs_fun.2).mp hy with ⟨x, hx, rfl⟩
      exact (RELAT_1.def13 _ _ _).mpr ⟨x, ((FUNCT_1.def2 (f := FUNCT_1.apply F s) (x := x)).1 hx), hFs_dom ▸ hx⟩
    · rcases (RELAT_1.def13 _ _ _).mp hy with ⟨x, hxy, _⟩
      exact (RELAT_1.rng_iff _ _).mpr ⟨x, hxy⟩
  have hIm_ne : MSUALG_1.isNonEmpty Im.toManySorted := by
    refine (PBOOLE.def13_redef Im.sorts_ms).mpr fun s hs => ?_
    rw [← hF_onto s hs]
    have hFs_fn := hF_msf.2 s hs
    have hFs_fun := FUNCT_2.functionOf_isFunction hFs_fn
    have hFs_dom := FUNCT_2.functionOf_dom_eq hFs_fn ((PBOOLE.def13_redef B.sorts_ms).mp hBne s hs)
    obtain ⟨a, ha⟩ := XBOOLE_0.th7 ((PBOOLE.def13_redef A.sorts_ms).mp hAne s hs)
    exact fun h0 => (XBOOLE_0.empty_iff _).mp
      (h0 ▸ (FUNCT_1.def3 hFs_fun.2).mpr ⟨a, hFs_dom.symm ▸ ha, rfl⟩)
  have hF_hom : MSUALG_3.isHomomorphism A Im F := by
    intro o ho hArgsA x hx
    have h1 := hmono.1 o ho hArgsA x hx
    have hArgsIm : MSUALG_1.Args o Im ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hIm_ne ho
    have hArgsB : MSUALG_1.Args o B ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hBne ho
    rw [MSUALG_3.hashApp_eq_msApp hSne ho hF_msf hx hArgsA hArgsB] at h1
    rw [MSUALG_3.hashApp_eq_msApp hSne ho hF_im hx hArgsA hArgsIm]
    have hms_mem : MSUALG_3.msApp o F x ∈ MSUALG_1.Args o Im :=
      MSUALG_3.msApp_mem_Args hSne ho hF_im hx hArgsIm
    have hIm_sub := MSUALG_3.Image_isMSSubAlgebra A B F hSne hF_msf hmono.1 hAne hBne
    have hDenIm : MSUALG_1.Den o Im = RELAT_1.restrict (MSUALG_1.Den o B) (MSUALG_1.Args o Im) := by
      unfold MSUALG_1.Den; rw [hIm_sub.2.2]
      unfold MSUALG_2.Opers MSUALG_2.operRestrict; rw [PBOOLE.msLambda_apply _ ho]; rfl
    have hDenB_fun : FUNCT_1.isFunction (MSUALG_1.Den o B) := FUNCT_2.functionOf_isFunction (B.charact_msf.2 o ho)
    rw [hDenIm, FUNCT_1.th49 hDenB_fun.2 hms_mem]
    exact h1
  exact ⟨F, hF_im, ⟨hF_hom, hF_onto⟩, ⟨hF_hom, hmono.2⟩⟩

/-- `MSUALG_9:17` (`Th17`) — if `F : A → B` is `"onto"`, then for every `x ∈ Args(o, B)` there exists
`y ∈ Args(o, A)` with `F # y = x`. -/
theorem th17 {S : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S} {F o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hBne : MSUALG_1.isNonEmpty B.toManySorted)
    (hF_msf : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts B.Sorts F)
    (honto : MSUALG_3.isMSOnto S.carrier B.Sorts F)
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o B) :
    ∃ y : TarskiSet.{u}, y ∈ MSUALG_1.Args o A ∧
      MSUALG_3.hashApp (S := S) o F y = x := by
  have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
    (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
  have h3B := PRALG_2.th3 (U0 := B) hSne ho
  have h3A := PRALG_2.th3 (U0 := A) hSne ho
  have hxB : x ∈ CARD_3.product (RELAT_1.comp (MSUALG_1.theArityOf S o) B.Sorts) := h3B.1 ▸ hx
  have hcB := FUNCT_1.comp_isFunction ha_fs.1.1 B.sorts_ms.1
  have hcA := FUNCT_1.comp_isFunction ha_fs.1.1 A.sorts_ms.1
  rcases (CARD_3.def5 hcB x).mp hxB with ⟨xf, hxfun, rfl, hxdom, hxval⟩
  have hdom_eq : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) B.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    refine TARSKI.extensionality fun n => ⟨fun hn => ((FUNCT_1.th11 ha_fs.1.1.2).mp hn).1, fun hn => ?_⟩
    exact (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hn, B.sorts_ms.2.symm ▸ ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hn, rfl⟩)⟩
  have hdom_eqA : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) A.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf S o) := by
    refine TARSKI.extensionality fun n => ⟨fun hn => ((FUNCT_1.th11 ha_fs.1.1.2).mp hn).1, fun hn => ?_⟩
    exact (FUNCT_1.th11 ha_fs.1.1.2).mpr ⟨hn, A.sorts_ms.2.symm ▸ ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hn, rfl⟩)⟩
  have hex : ∀ n, n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) →
      ∃ a : TarskiSet.{u}, a ∈ FUNCT_1.apply A.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) ∧
        FUNCT_1.apply (FUNCT_1.apply F (FUNCT_1.apply (MSUALG_1.theArityOf S o) n)) a = FUNCT_1.apply x n := by
    intro n hn
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hn, rfl⟩)
    have hn_comp : n ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf S o) B.Sorts) := hdom_eq.symm ▸ hn
    have hxn : FUNCT_1.apply x n ∈ FUNCT_1.apply B.Sorts (FUNCT_1.apply (MSUALG_1.theArityOf S o) n) := by
      have hv := hxval n hn_comp
      rwa [FUNCT_1.th12 ha_fs.1.1.2 B.sorts_ms.1.2 hn_comp] at hv
    have hrng := honto _ hsn
    have hFs_fn := hF_msf.2 _ hsn
    have hFs_fun := FUNCT_2.functionOf_isFunction hFs_fn
    have hFs_dom := FUNCT_2.functionOf_dom_eq hFs_fn ((PBOOLE.def13_redef B.sorts_ms).mp hBne _ hsn)
    rw [← hrng] at hxn
    rcases (FUNCT_1.def3 hFs_fun.2).mp hxn with ⟨a, ha_dom, ha_eq⟩
    exact ⟨a, hFs_dom ▸ ha_dom, ha_eq.symm⟩
  let yfn : TarskiSet.{u} → TarskiSet.{u} := fun n =>
    if hn : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) then Classical.choose (hex n hn) else ∅
  let y := PBOOLE.msLambda (RELAT_1.dom (MSUALG_1.theArityOf S o)) yfn
  have hy_ms := PBOOLE.msLambda_isManySortedSet (RELAT_1.dom (MSUALG_1.theArityOf S o)) yfn
  have hy_args : y ∈ MSUALG_1.Args o A := by
    rw [h3A.1]
    refine (CARD_3.def5 hcA y).mpr ⟨y, hy_ms.1, rfl, hy_ms.2.trans hdom_eqA.symm, fun n hn => ?_⟩
    have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hdom_eqA ▸ hn
    rw [FUNCT_1.th12 ha_fs.1.1.2 A.sorts_ms.1.2 hn, PBOOLE.msLambda_apply yfn hnar]
    dsimp only [yfn]; rw [dite_eq_left hnar]
    exact (Classical.choose_spec (hex n hnar)).1
  refine ⟨y, hy_args, ?_⟩
  rw [MSUALG_3.hashApp_eq_msApp hSne ho hF_msf hy_args (MSUALG_1.Args_nonEmpty hAne ho) (MSUALG_1.Args_nonEmpty hBne ho)]
  have hms_fun := MSUALG_3.msApp_isFunction (S := S) o F y
  have hms_dom := MSUALG_3.msApp_dom (S := S) o F y
  refine FUNCT_1.th2 hms_fun hxfun (hms_dom.trans (hxdom.trans hdom_eq).symm) fun n hn => ?_
  have hnar : n ∈ RELAT_1.dom (MSUALG_1.theArityOf S o) := hms_dom ▸ hn
  unfold MSUALG_3.msApp; rw [PBOOLE.msLambda_apply _ hnar, PBOOLE.msLambda_apply yfn hnar]
  dsimp only [yfn]; rw [dite_eq_left hnar]
  exact (Classical.choose_spec (hex n hnar)).2

/-- `MSUALG_9:18` (`Th18`) — `Den(o, A).x ∈ A.Sorts.(the_result_sort_of o)`. -/
theorem th18 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o A) :
    FUNCT_1.apply (MSUALG_1.Den o A) x ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) := by
  have hfn := A.charact_msf.2 o ho
  have hfun := FUNCT_2.functionOf_isFunction hfn
  have hRes_eq : MSUALG_1.Result o A = FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) :=
    MSUALG_1.Result_eq hSne ho
  have hRes_ne : MSUALG_1.Result o A ≠ (∅ : TarskiSet.{u}) := by
    rw [hRes_eq]
    exact (PBOOLE.def13_redef A.sorts_ms).mp hAne _ (MSUALG_1.theResultSortOf_mem hSne ho)
  have hdom : RELAT_1.dom (MSUALG_1.Den o A) = MSUALG_1.Args o A :=
    FUNCT_2.functionOf_dom_eq hfn hRes_ne
  rw [← hRes_eq]
  exact FUNCT_2.functionOf_rng_sub hfn _ ((FUNCT_1.def3 hfun.2).mpr ⟨x, hdom.symm ▸ hx, rfl⟩)

/-- `MSUALG_9:19` (`Th19`) — if `F1 : A → B` is an epimorphism, `F2 : A → C` is a homomorphism,
and `G ** F1 = F2`, then `G : B → C` is a homomorphism. -/
theorem th19 {S : MSUALG_1.ManySortedSign.{u}} {A B C : MSUALG_1.MSAlgebra S}
    {F1 F2 G : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hBne : MSUALG_1.isNonEmpty B.toManySorted)
    (hCne : MSUALG_1.isNonEmpty C.toManySorted)
    (hF1_msf : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts B.Sorts F1)
    (_hF2_msf : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts C.Sorts F2)
    (hG_msf : PBOOLE.isManySortedFunctionOf S.carrier B.Sorts C.Sorts G)
    (hF1_epi : MSUALG_3.isEpimorphism A B F1)
    (hF2_hom : MSUALG_3.isHomomorphism A C F2)
    (hcomp : PBOOLE.msComp G F1 = F2) :
    MSUALG_3.isHomomorphism B C G := by
  intro o ho _ x hx
  obtain ⟨y, hy, rfl⟩ := th17 hSne hAne hBne hF1_msf hF1_epi.2 ho hx
  have hArgsA : MSUALG_1.Args o A ≠ (∅ : TarskiSet.{u}) := MSUALG_1.Args_nonEmpty hAne ho
  have hres : MSUALG_1.theResultSortOf S o ∈ S.carrier := MSUALG_1.theResultSortOf_mem hSne ho
  have h1 := hF1_epi.1 o ho hArgsA y hy
  have h2 := hF2_hom o ho hArgsA y hy
  have hDenA_mem : FUNCT_1.apply (MSUALG_1.Den o A) y ∈ FUNCT_1.apply A.Sorts (MSUALG_1.theResultSortOf S o) :=
    th18 hSne hAne ho hy
  have hF1s_fn := hF1_msf.2 _ hres
  have hF1s_fun := FUNCT_2.functionOf_isFunction hF1s_fn
  have hF1s_dom := FUNCT_2.functionOf_dom_eq hF1s_fn ((PBOOLE.def13_redef B.sorts_ms).mp hBne _ hres)
  have hGs_fn := hG_msf.2 _ hres
  have hGs_fun := FUNCT_2.functionOf_isFunction hGs_fn
  have hcomp_s : FUNCT_1.apply F2 (MSUALG_1.theResultSortOf S o) =
      RELAT_1.comp (FUNCT_1.apply F1 (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply G (MSUALG_1.theResultSortOf S o)) := by
    rw [← hcomp, (MSUALG_3.th2 hF1_msf.1 hG_msf.1).2 _ hres]
  have hLHS : FUNCT_1.apply (FUNCT_1.apply G (MSUALG_1.theResultSortOf S o))
        (FUNCT_1.apply (MSUALG_1.Den o B) (MSUALG_3.hashApp (S := S) o F1 y)) =
      FUNCT_1.apply (FUNCT_1.apply F2 (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o A) y) := by
    rw [← h1, hcomp_s]
    exact (FUNCT_1.th13 hF1s_fun.2 hGs_fun.2 (hF1s_dom.symm ▸ hDenA_mem)).symm
  rw [hLHS, h2]
  congr 1
  rw [← hcomp]
  exact MSUALG_3.th8 hSne ho hF1_msf hG_msf hy hArgsA
    (MSUALG_1.Args_nonEmpty hBne ho) (MSUALG_1.Args_nonEmpty hCne ho)
    ((PBOOLE.def13_redef B.sorts_ms).mp hBne) ((PBOOLE.def13_redef C.sorts_ms).mp hCne)


/-! ## Section 3: Many-Sorted Projections `Mpr1`, `Mpr2` (Def1–Def2, Th20–Th23) -/

/-- `MSUALG_9:def 1` (`Def1`) — `Mpr1 F`: componentwise first projection `i ↦ pr1 (F.i)`. -/
noncomputable def Mpr1 (I F : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => MCART_1.pr1 (FUNCT_1.apply F i))

theorem Mpr1_isManySortedSet (I F : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (Mpr1 I F) :=
  PBOOLE.msLambda_isManySortedSet I _

theorem def1 {I F i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (Mpr1 I F) i = MCART_1.pr1 (FUNCT_1.apply F i) :=
  PBOOLE.msLambda_apply _ hi

theorem Mpr1_isManySortedFunctionOf {I A B C F : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hC : PBOOLE.isManySortedSet I C) (hCne : RELAT_1.isEmptyYielding C)
    (hF : PBOOLE.isManySortedFunctionOf I A (PBOOLE.msProd I B C) F) :
    PBOOLE.isManySortedFunctionOf I A B (Mpr1 I F) := by
  refine ⟨Mpr1_isManySortedSet I F, fun i hi => ?_⟩
  rw [def1 hi]
  have hFi := hF.2 i hi
  rw [PBOOLE.def16 hi] at hFi
  have hBi_ne := (PBOOLE.def13_redef hB).mp hBne i hi
  have hCi_ne := (PBOOLE.def13_redef hC).mp hCne i hi
  have hprod_ne : ZFMISC_1.product (FUNCT_1.apply B i) (FUNCT_1.apply C i) ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hBi_ne
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hCi_ne
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hc⟩)
  have hFfun := FUNCT_2.functionOf_isFunction hFi
  have hFdom := FUNCT_2.functionOf_dom_eq hFi hprod_ne
  have hpr := MCART_1.pr1_spec (FUNCT_1.apply F i)
  refine FUNCT_2.functionOf_of hpr.1 (hpr.2.1.trans hFdom) fun y hy => ?_
  rcases (FUNCT_1.def3 hpr.1.2).mp hy with ⟨x, hx, rfl⟩
  rw [hpr.2.1] at hx
  rw [hpr.2.2 x hx]
  have hfx := FUNCT_2.functionOf_rng_sub hFi _ ((FUNCT_1.def3 hFfun.2).mpr ⟨x, hx, rfl⟩)
  rcases (ZFMISC_1.def2 _ _ _).mp hfx with ⟨b, c, hb, _, hbc⟩
  rw [hbc, (MCART_1.th7 b c).1]; exact hb

/-- `MSUALG_9:def 2` (`Def2`) — `Mpr2 F`: componentwise second projection `i ↦ pr2 (F.i)`. -/
noncomputable def Mpr2 (I F : TarskiSet.{u}) : TarskiSet.{u} :=
  PBOOLE.msLambda I (fun i => MCART_1.pr2 (FUNCT_1.apply F i))

theorem Mpr2_isManySortedSet (I F : TarskiSet.{u}) :
    PBOOLE.isManySortedSet I (Mpr2 I F) :=
  PBOOLE.msLambda_isManySortedSet I _

theorem def2 {I F i : TarskiSet.{u}} (hi : i ∈ I) :
    FUNCT_1.apply (Mpr2 I F) i = MCART_1.pr2 (FUNCT_1.apply F i) :=
  PBOOLE.msLambda_apply _ hi

theorem Mpr2_isManySortedFunctionOf {I A B C F : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hC : PBOOLE.isManySortedSet I C) (hCne : RELAT_1.isEmptyYielding C)
    (hF : PBOOLE.isManySortedFunctionOf I A (PBOOLE.msProd I B C) F) :
    PBOOLE.isManySortedFunctionOf I A C (Mpr2 I F) := by
  refine ⟨Mpr2_isManySortedSet I F, fun i hi => ?_⟩
  rw [def2 hi]
  have hFi := hF.2 i hi
  rw [PBOOLE.def16 hi] at hFi
  have hBi_ne := (PBOOLE.def13_redef hB).mp hBne i hi
  have hCi_ne := (PBOOLE.def13_redef hC).mp hCne i hi
  have hprod_ne : ZFMISC_1.product (FUNCT_1.apply B i) (FUNCT_1.apply C i) ≠ (∅ : TarskiSet.{u}) := by
    obtain ⟨b, hb⟩ := XBOOLE_0.th7 hBi_ne
    obtain ⟨c, hc⟩ := XBOOLE_0.th7 hCi_ne
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ ZFMISC_1.th87.mpr ⟨hb, hc⟩)
  have hFfun := FUNCT_2.functionOf_isFunction hFi
  have hFdom := FUNCT_2.functionOf_dom_eq hFi hprod_ne
  have hpr := MCART_1.pr2_spec (FUNCT_1.apply F i)
  refine FUNCT_2.functionOf_of hpr.1 (hpr.2.1.trans hFdom) fun y hy => ?_
  rcases (FUNCT_1.def3 hpr.1.2).mp hy with ⟨x, hx, rfl⟩
  rw [hpr.2.1] at hx
  rw [hpr.2.2 x hx]
  have hfx := FUNCT_2.functionOf_rng_sub hFi _ ((FUNCT_1.def3 hFfun.2).mpr ⟨x, hx, rfl⟩)
  rcases (ZFMISC_1.def2 _ _ _).mp hfx with ⟨b, c, _, hc, hbc⟩
  rw [hbc, (MCART_1.th7 b c).2]; exact hc

/-- `MSUALG_9:20` (`Th20`) — for `F : A → [|I --> {a}, I --> {a}|]`, `Mpr1 F = Mpr2 F`. -/
theorem th20 {I a A F : TarskiSet.{u}}
    (hF : PBOOLE.isManySortedFunctionOf I A
      (PBOOLE.msProd I (FUNCOP_1.mapsTo I (TARSKI.singleton a)) (FUNCOP_1.mapsTo I (TARSKI.singleton a))) F) :
    Mpr1 I F = Mpr2 I F := by
  have hms : PBOOLE.isManySortedSet I (FUNCOP_1.mapsTo I (TARSKI.singleton a)) :=
    ⟨FUNCOP_1.mapsTo_isFunction I _, (FUNCOP_1.th13 I _).1⟩
  have hne : RELAT_1.isEmptyYielding (FUNCOP_1.mapsTo I (TARSKI.singleton a)) :=
    (PBOOLE.def13_redef hms).mpr fun i hi => by
      rw [FUNCOP_1.th7 hi]
      exact fun h0 => (XBOOLE_0.empty_iff a).mp (h0 ▸ (TARSKI.singleton_iff a a).mpr rfl)
  obtain ⟨X, _, hX⟩ := th5 I a
  have h1 := Mpr1_isManySortedFunctionOf hms hne hms hne hF
  have h2 := Mpr2_isManySortedFunctionOf hms hne hms hne hF
  rw [← hX] at h1 h2
  exact th8 h1 h2

/-- `MSUALG_9:21` (`Th21`) — if `F : A → [|B, C|]` is `"onto"`, then `Mpr1 F` is `"onto"`. -/
theorem th21 {I A B C F : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hC : PBOOLE.isManySortedSet I C) (hCne : RELAT_1.isEmptyYielding C)
    (hF : PBOOLE.isManySortedFunctionOf I A (PBOOLE.msProd I B C) F)
    (honto : MSUALG_3.isMSOnto I (PBOOLE.msProd I B C) F) :
    MSUALG_3.isMSOnto I B (Mpr1 I F) := by
  have h1 := Mpr1_isManySortedFunctionOf hB hBne hC hCne hF
  intro i hi
  have hpr := MCART_1.pr1_spec (FUNCT_1.apply F i)
  have hFi_fn := hF.2 i hi
  rw [PBOOLE.def16 hi] at hFi_fn
  have hFi_fun := FUNCT_2.functionOf_isFunction hFi_fn
  have hBi_ne := (PBOOLE.def13_redef hB).mp hBne i hi
  have hCi_ne := (PBOOLE.def13_redef hC).mp hCne i hi
  obtain ⟨c0, hc0⟩ := XBOOLE_0.th7 hCi_ne
  refine TARSKI.extensionality fun b =>
    ⟨fun hb => FUNCT_2.functionOf_rng_sub (h1.2 i hi) b hb, fun hb => ?_⟩
  rw [def1 hi]
  have hbc : TARSKI.pair b c0 ∈ RELAT_1.rng (FUNCT_1.apply F i) := by
    rw [honto i hi, PBOOLE.def16 hi]; exact ZFMISC_1.th87.mpr ⟨hb, hc0⟩
  rcases (FUNCT_1.def3 hFi_fun.2).mp hbc with ⟨x, hx, hfx⟩
  refine (FUNCT_1.def3 hpr.1.2).mpr ⟨x, hpr.2.1.symm ▸ hx, ?_⟩
  rw [hpr.2.2 x hx, ← hfx, (MCART_1.th7 b c0).1]

/-- `MSUALG_9:22` (`Th22`) — if `F : A → [|B, C|]` is `"onto"`, then `Mpr2 F` is `"onto"`. -/
theorem th22 {I A B C F : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hC : PBOOLE.isManySortedSet I C) (hCne : RELAT_1.isEmptyYielding C)
    (hF : PBOOLE.isManySortedFunctionOf I A (PBOOLE.msProd I B C) F)
    (honto : MSUALG_3.isMSOnto I (PBOOLE.msProd I B C) F) :
    MSUALG_3.isMSOnto I C (Mpr2 I F) := by
  have h2 := Mpr2_isManySortedFunctionOf hB hBne hC hCne hF
  intro i hi
  have hpr := MCART_1.pr2_spec (FUNCT_1.apply F i)
  have hFi_fn := hF.2 i hi
  rw [PBOOLE.def16 hi] at hFi_fn
  have hFi_fun := FUNCT_2.functionOf_isFunction hFi_fn
  have hBi_ne := (PBOOLE.def13_redef hB).mp hBne i hi
  obtain ⟨b0, hb0⟩ := XBOOLE_0.th7 hBi_ne
  refine TARSKI.extensionality fun c =>
    ⟨fun hc => FUNCT_2.functionOf_rng_sub (h2.2 i hi) c hc, fun hc => ?_⟩
  rw [def2 hi]
  have hbc : TARSKI.pair b0 c ∈ RELAT_1.rng (FUNCT_1.apply F i) := by
    rw [honto i hi, PBOOLE.def16 hi]; exact ZFMISC_1.th87.mpr ⟨hb0, hc⟩
  rcases (FUNCT_1.def3 hFi_fun.2).mp hbc with ⟨x, hx, hfx⟩
  refine (FUNCT_1.def3 hpr.1.2).mpr ⟨x, hpr.2.1.symm ▸ hx, ?_⟩
  rw [hpr.2.2 x hx, ← hfx, (MCART_1.th7 b0 c).2]

/-- `MSUALG_9:23` (`Th23`) — if `M ∈ doms F`, then for `i ∈ I`,
`(F..M).i = [((Mpr1 F)..M).i, ((Mpr2 F)..M).i]`. -/
theorem th23 {I A B C F M i : TarskiSet.{u}}
    (hB : PBOOLE.isManySortedSet I B) (hBne : RELAT_1.isEmptyYielding B)
    (hC : PBOOLE.isManySortedSet I C) (hCne : RELAT_1.isEmptyYielding C)
    (hF : PBOOLE.isManySortedFunctionOf I A (PBOOLE.msProd I B C) F)
    (hM : M ∈ CARD_3.product (FUNCT_6.doms F)) (hi : i ∈ I) :
    FUNCT_1.apply (PRALG_1.applyFamily F M) i =
      TARSKI.pair (FUNCT_1.apply (PRALG_1.applyFamily (Mpr1 I F) M) i)
                  (FUNCT_1.apply (PRALG_1.applyFamily (Mpr2 I F) M) i) := by
  have h1 := Mpr1_isManySortedFunctionOf hB hBne hC hCne hF
  have h2 := Mpr2_isManySortedFunctionOf hB hBne hC hCne hF
  have hdom_F : i ∈ RELAT_1.dom F := hF.1.2.symm ▸ hi
  have hdom_1 : i ∈ RELAT_1.dom (Mpr1 I F) := h1.1.2.symm ▸ hi
  have hdom_2 : i ∈ RELAT_1.dom (Mpr2 I F) := h2.1.2.symm ▸ hi
  have hFi_fn := hF.2 i hi
  rw [PBOOLE.def16 hi] at hFi_fn
  have hFi_fun := FUNCT_2.functionOf_isFunction hFi_fn
  have hdoms_fun := FUNCT_6.doms_isFunction F
  rcases (CARD_3.def5 hdoms_fun M).mp hM with ⟨_, _, rfl, _, hMval⟩
  have hi_inv : i ∈ RELAT_1.invimage F (FUNCT_6.SubFuncs (RELAT_1.rng F)) := by
    refine (RELAT_1.def14 _ _ _).mpr ⟨FUNCT_1.apply F i,
      (FUNCT_1.def2 (f := F) (x := i)).1 hdom_F,
      (FUNCT_6.def1 _ _).mpr ⟨(FUNCT_1.def3 hF.1.1.2).mpr ⟨i, hdom_F, rfl⟩, hFi_fun⟩⟩
  have hi_doms : i ∈ RELAT_1.dom (FUNCT_6.doms F) := (FUNCT_6.def2 F).1.symm ▸ hi_inv
  have hMi_dom : FUNCT_1.apply M i ∈ RELAT_1.dom (FUNCT_1.apply F i) := by
    have hv := hMval i hi_doms
    rw [(FUNCT_6.def2 F).2 i hi_inv] at hv
    exact (RELAT_1.dom_iff _ _).mpr ((XTUPLE_0.def4 _ _).mp hv)
  have hFMi : FUNCT_1.apply (FUNCT_1.apply F i) (FUNCT_1.apply M i) ∈
      ZFMISC_1.product (FUNCT_1.apply B i) (FUNCT_1.apply C i) :=
    FUNCT_2.functionOf_rng_sub hFi_fn _ ((FUNCT_1.def3 hFi_fun.2).mpr ⟨_, hMi_dom, rfl⟩)
  rw [(PRALG_1.def17 F M).2.2 i hdom_F, (PRALG_1.def17 (Mpr1 I F) M).2.2 i hdom_1,
      (PRALG_1.def17 (Mpr2 I F) M).2.2 i hdom_2, def1 hi, def2 hi]
  exact th1 hMi_dom hFMi

/-! ## Section 4: Trivial Many-Sorted Algebras (Reg8–Reg9, Th24–Th26) -/

/-- Cluster registration 8: `(Trivial_Algebra S).Sorts` is finite-yielding and non-empty. -/
theorem TrivialAlgebra_sorts_finiteYielding_nonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    FINSET_1.isFiniteYielding (MSAFREE2.TrivialAlgebra S hSne).Sorts ∧
      MSUALG_1.isNonEmpty (MSAFREE2.TrivialAlgebra S hSne).toManySorted := by
  have hms := (MSAFREE2.TrivialAlgebra S hSne).sorts_ms
  refine ⟨fun y hy => ?_, (PBOOLE.def13_redef hms).mpr fun s hs => ?_⟩
  · rcases (FUNCT_1.def3 hms.1.2).mp hy with ⟨s, hs, rfl⟩
    rw [hms.2] at hs
    change FINSET_1.isFinite (FUNCT_1.apply (FUNCOP_1.mapsTo S.carrier (TARSKI.singleton (∅ : TarskiSet.{u}))) s)
    rw [FUNCOP_1.th7 hs]
    exact FINSET_1.singleton_isFinite _
  · change FUNCT_1.apply (FUNCOP_1.mapsTo S.carrier (TARSKI.singleton (∅ : TarskiSet.{u}))) s ≠ ∅
    rw [FUNCOP_1.th7 hs]
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.singleton_iff _ _).mpr rfl)

/-- Cluster registration 9: `Trivial_Algebra S` is finite-yielding and non-empty. -/
theorem TrivialAlgebra_finiteYielding_nonEmpty {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) :
    FINSET_1.isFiniteYielding (MSAFREE2.TrivialAlgebra S hSne).Sorts ∧
      MSUALG_1.isNonEmpty (MSAFREE2.TrivialAlgebra S hSne).toManySorted :=
  TrivialAlgebra_sorts_finiteYielding_nonEmpty hSne

/-- `MSUALG_9:24` (`Th24`) — for any `F : A → Trivial_Algebra S`,
`(F.(the_result_sort_of o)).(Den(o, A).x) = 0` and `Den(o, Trivial_Algebra S).(F # x) = 0`. -/
theorem th24 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {F o x : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hF : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts (MSAFREE2.TrivialAlgebra S hSne).Sorts F)
    (ho : o ∈ S.carrier') (hx : x ∈ MSUALG_1.Args o A) :
    FUNCT_1.apply (FUNCT_1.apply F (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o A) x) =
        (∅ : TarskiSet.{u}) ∧
      FUNCT_1.apply (MSUALG_1.Den o (MSAFREE2.TrivialAlgebra S hSne)) (MSUALG_3.hashApp (S := S) o F x) =
        (∅ : TarskiSet.{u}) := by
  let T := MSAFREE2.TrivialAlgebra S hSne
  have hTne := (TrivialAlgebra_sorts_finiteYielding_nonEmpty hSne).2
  have hres := MSUALG_1.theResultSortOf_mem hSne ho
  have hTs : FUNCT_1.apply T.Sorts (MSUALG_1.theResultSortOf S o) = TARSKI.singleton (∅ : TarskiSet.{u}) :=
    FUNCOP_1.th7 hres
  constructor
  · have hDenA := th18 hSne hAne ho hx
    have hFs_fn := hF.2 _ hres
    have hFs_fun := FUNCT_2.functionOf_isFunction hFs_fn
    have hFs_dom := FUNCT_2.functionOf_dom_eq hFs_fn ((PBOOLE.def13_redef T.sorts_ms).mp hTne _ hres)
    have hmem : FUNCT_1.apply (FUNCT_1.apply F (MSUALG_1.theResultSortOf S o)) (FUNCT_1.apply (MSUALG_1.Den o A) x) ∈
        FUNCT_1.apply T.Sorts (MSUALG_1.theResultSortOf S o) :=
      FUNCT_2.functionOf_rng_sub hFs_fn _ ((FUNCT_1.def3 hFs_fun.2).mpr ⟨_, hFs_dom.symm ▸ hDenA, rfl⟩)
    rw [hTs] at hmem
    exact (TARSKI.singleton_iff _ _).mp hmem
  · have hArgsA := MSUALG_1.Args_nonEmpty hAne ho
    have hArgsT := MSUALG_1.Args_nonEmpty hTne ho
    have hFx : MSUALG_3.hashApp (S := S) o F x ∈ MSUALG_1.Args o T := by
      rw [MSUALG_3.hashApp_eq_msApp hSne ho hF hx hArgsA hArgsT]
      exact MSUALG_3.msApp_mem_Args hSne ho hF hx hArgsT
    have hmem := th18 hSne hTne ho hFx
    rw [hTs] at hmem
    exact (TARSKI.singleton_iff _ _).mp hmem

/-- `MSUALG_9:25` (`Th25`) — every `ManySortedFunction F : A → Trivial_Algebra S` is an epimorphism. -/
theorem th25 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hF : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts (MSAFREE2.TrivialAlgebra S hSne).Sorts F) :
    MSUALG_3.isEpimorphism A (MSAFREE2.TrivialAlgebra S hSne) F := by
  refine ⟨fun o ho _ x hx => ?_, ?_⟩
  · have h := th24 hSne hAne hF ho hx
    exact h.1.trans h.2.symm
  · obtain ⟨X, _, hX⟩ := th5 S.carrier (∅ : TarskiSet.{u})
    have hTeq : (MSAFREE2.TrivialAlgebra S hSne).Sorts = PZFMISC1.msSingleton S.carrier X := hX.symm
    rw [hTeq] at hF ⊢
    exact th9 A.sorts_ms hAne hF

/-- `MSUALG_9:26` (`Th26`) — any `MSAlgebra A` with `A.Sorts = {X}` is isomorphic to `Trivial_Algebra S`. -/
theorem th26 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hX : ∃ X : TarskiSet.{u}, PBOOLE.isManySortedSet S.carrier X ∧
      A.Sorts = PZFMISC1.msSingleton S.carrier X) :
    MSUALG_3.areIsomorphic A (MSAFREE2.TrivialAlgebra S hSne) := by
  rcases hX with ⟨X, _, hASorts⟩
  let T := MSAFREE2.TrivialAlgebra S hSne
  have hTne := (TrivialAlgebra_sorts_finiteYielding_nonEmpty hSne).2
  have hAne : MSUALG_1.isNonEmpty A.toManySorted := by
    refine (PBOOLE.def13_redef A.sorts_ms).mpr fun s hs => ?_
    rw [hASorts, PZFMISC1.def1 hs]
    exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ (TARSKI.singleton_iff _ _).mpr rfl)
  let F := PBOOLE.msLambda S.carrier (fun s => FUNCOP_1.mapsTo (FUNCT_1.apply A.Sorts s) (∅ : TarskiSet.{u}))
  have hFms := PBOOLE.msLambda_isManySortedSet S.carrier (fun s => FUNCOP_1.mapsTo (FUNCT_1.apply A.Sorts s) (∅ : TarskiSet.{u}))
  have hF : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts T.Sorts F := by
    refine ⟨hFms, fun s hs => ?_⟩
    rw [PBOOLE.msLambda_apply _ hs]
    change FUNCT_2.isFunctionOf (FUNCOP_1.mapsTo (FUNCT_1.apply A.Sorts s) ∅)
      (FUNCT_1.apply A.Sorts s) (FUNCT_1.apply (FUNCOP_1.mapsTo S.carrier (TARSKI.singleton (∅ : TarskiSet.{u}))) s)
    rw [FUNCOP_1.th7 hs]
    refine FUNCT_2.functionOf_of (FUNCOP_1.mapsTo_isFunction _ ∅) (FUNCOP_1.th13 _ ∅).1 fun y hy => ?_
    rcases (FUNCT_1.def3 (FUNCOP_1.mapsTo_isFunction _ ∅).2).mp hy with ⟨x, hx, rfl⟩
    rw [(FUNCOP_1.th13 _ ∅).1] at hx
    rw [FUNCOP_1.th7 hx]; exact (TARSKI.singleton_iff _ _).mpr rfl
  have hepi := th25 hSne hAne hF
  have h11 : MSUALG_3.isMSOneToOne F := by
    rw [hASorts] at hF
    exact th10 T.sorts_ms hTne hF
  exact ⟨F, hF, hepi, ⟨hepi.1, h11⟩⟩

/-! ## Section 5: Many-Sorted Congruences and Quotients (Th27–Th33, Lm1, Th34–Th36) -/

/-- `MSUALG_9:27` (`Th27`) — every `MSCongruence C` of `A` is a `ManySortedSubset` of `[|A.Sorts, A.Sorts|]`. -/
theorem th27 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {C : TarskiSet.{u}}
    (hC : MSUALG_4.isMSCongruence A C) :
    PBOOLE.isManySortedSubset S.carrier (PBOOLE.msProd S.carrier A.Sorts A.Sorts) C := by
  refine ⟨hC.1.1.1, fun s hs => ?_⟩
  rw [PBOOLE.def16 hs]
  exact (hC.1.2 s hs).1

/-- `MSUALG_9:28` (`Th28`) — for a subset `R` of `CongrLatt A` equal to a `SubsetFamily F` of
`[|A.Sorts, A.Sorts|]`, `meet |:F:|` is an `MSCongruence` of `A`. -/
theorem th28 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {R F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hR : R ⊆ (MSUALG_5.CongrLatt hSne A hAne).carrier)
    (hF : CLOSURE2.isSubsetFamily S.carrier (PBOOLE.msProd S.carrier A.Sorts A.Sorts) F)
    (hRF : R = F) :
    MSUALG_4.isMSCongruence A (MSSUBFAM.msMeet S.carrier (PBOOLE.msProd S.carrier A.Sorts A.Sorts) (CLOSURE2.absMS S.carrier F)) := by
  let M := PBOOLE.msProd S.carrier A.Sorts A.Sorts
  have hM : PBOOLE.isManySortedSet S.carrier M := PBOOLE.msProd_isManySortedSet S.carrier A.Sorts A.Sorts
  let Mt := MSSUBFAM.msMeet S.carrier M (CLOSURE2.absMS S.carrier F)
  have hMt_ms : PBOOLE.isManySortedSet S.carrier Mt := MSSUBFAM.msMeet_isManySortedSet S.carrier M _
  change MSUALG_4.isMSCongruence A Mt
  by_cases hFe : F = (∅ : TarskiSet.{u})
  · -- Empty family: meet |:∅:| = [|A.Sorts, A.Sorts|], which is the total congruence
    have hMt_eq : Mt = M := by
      unfold Mt; rw [hFe, CLOSURE2.absMS_empty]
      exact MSSUBFAM.th41 hM rfl
    rw [hMt_eq]
    refine ⟨⟨⟨hM, fun s hs => by rw [PBOOLE.def16 hs]; exact EQREL_1.nabla_isRelationOf _⟩,
      fun s hs => by rw [PBOOLE.def16 hs]; exact EQREL_1.th4 _⟩, fun o x y ho hx hy _ => ?_⟩
    have hres := MSUALG_1.theResultSortOf_mem hSne ho
    rw [PBOOLE.def16 hres]
    exact ZFMISC_1.th87.mpr ⟨th18 hSne hAne ho hx, th18 hSne hAne ho hy⟩
  · -- Non-empty family F: each C ∈ F is an MSCongruence of A
    have hC_of_mem : ∀ C, C ∈ F → MSUALG_4.isMSCongruence A C := fun C hCF =>
      (MSUALG_5.CongrLattCarrier_mem (A := A) (x := C)).mp (hR C (hRF.symm ▸ hCF))
    have hMt_mem : ∀ s, s ∈ S.carrier → ∀ p,
        p ∈ FUNCT_1.apply Mt s ↔
          p ∈ ZFMISC_1.product (FUNCT_1.apply A.Sorts s) (FUNCT_1.apply A.Sorts s) ∧
          ∀ C, C ∈ F → p ∈ FUNCT_1.apply C s := by
      intro s hs p
      unfold Mt
      rw [MSSUBFAM.def1 hs, CLOSURE2.th14 hM hF hFe hs, PBOOLE.def16 hs]
      have heval_ne : CLOSURE2.evalSet F s ≠ (∅ : TarskiSet.{u}) := by
        obtain ⟨C0, hC0⟩ := XBOOLE_0.th7 hFe
        exact fun h0 => (XBOOLE_0.empty_iff _).mp (h0 ▸ CLOSURE2.mem_evalSet.mpr ⟨C0, hC0, rfl⟩)
      rw [(SETFAM_1.Intersect_spec _ _).1 heval_ne, SETFAM_1.def1 heval_ne]
      constructor
      · intro hp
        obtain ⟨C0, hC0⟩ := XBOOLE_0.th7 hFe
        have hC0_mem : p ∈ FUNCT_1.apply C0 s :=
          hp _ (CLOSURE2.mem_evalSet.mpr ⟨C0, hC0, rfl⟩)
        exact ⟨((hC_of_mem C0 hC0).1.2 s hs).1 p hC0_mem,
          fun C hCF => hp _ (CLOSURE2.mem_evalSet.mpr ⟨C, hCF, rfl⟩)⟩
      · rintro ⟨_, hall⟩ Y hY
        rcases CLOSURE2.mem_evalSet.mp hY with ⟨C, hCF, rfl⟩
        exact hall C hCF
    have hEqRel : MSUALG_4.isMSEquivalenceLike A Mt := by
      refine ⟨⟨hMt_ms, fun s hs p hp => ((hMt_mem s hs p).mp hp).1⟩, fun s hs => ?_⟩
      have hrel : RELSET_1.isRelationOf (FUNCT_1.apply Mt s) (FUNCT_1.apply A.Sorts s) (FUNCT_1.apply A.Sorts s) :=
        fun p hp => ((hMt_mem s hs p).mp hp).1
      have hdom : PARTFUN1.isTotal (FUNCT_1.apply Mt s) (FUNCT_1.apply A.Sorts s) := by
        refine TARSKI.extensionality fun x => ⟨fun hx => ?_, fun hx => ?_⟩
        · rcases (RELAT_1.dom_iff _ _).mp hx with ⟨y, hxy⟩
          exact (ZFMISC_1.th87.mp (hrel _ hxy)).1
        · refine (RELAT_1.dom_iff _ _).mpr ⟨x, (hMt_mem s hs _).mpr ⟨ZFMISC_1.th87.mpr ⟨hx, hx⟩, fun C hCF => ?_⟩⟩
          exact EQREL_1.th5 ((hC_of_mem C hCF).1.2 s hs).1 ((hC_of_mem C hCF).1.2 s hs).2.1
            (EQREL_1.isEquivalenceRelation_isReflexive ((hC_of_mem C hCF).1.2 s hs)) hx
      have hfld : RELAT_1.field (FUNCT_1.apply Mt s) = FUNCT_1.apply A.Sorts s :=
        EQREL_1.field_eq_of_total hrel hdom
      refine ⟨hrel, hdom, ?_, ?_⟩
      · intro x y _ _ hxy
        have ⟨hxyP, hall⟩ := (hMt_mem s hs _).mp hxy
        have ⟨hx, hy⟩ := ZFMISC_1.th87.mp hxyP
        refine (hMt_mem s hs _).mpr ⟨ZFMISC_1.th87.mpr ⟨hy, hx⟩, fun C hCF => ?_⟩
        have hCe := (hC_of_mem C hCF).1.2 s hs
        exact EQREL_1.th6 hCe.1 hCe.2.1 hCe.2.2.1 (hall C hCF)
      · intro x y z _ _ _ hxy hyz
        have ⟨hxyP, hall1⟩ := (hMt_mem s hs _).mp hxy
        have ⟨hyzP, hall2⟩ := (hMt_mem s hs _).mp hyz
        refine (hMt_mem s hs _).mpr ⟨ZFMISC_1.th87.mpr ⟨(ZFMISC_1.th87.mp hxyP).1, (ZFMISC_1.th87.mp hyzP).2⟩, fun C hCF => ?_⟩
        have hCe := (hC_of_mem C hCF).1.2 s hs
        exact EQREL_1.th7 hCe.1 hCe.2.1 hCe.2.2.2 (hall1 C hCF) (hall2 C hCF)
    refine ⟨hEqRel, fun o x y ho hx hy hrel_xy => ?_⟩
    have hres := MSUALG_1.theResultSortOf_mem hSne ho
    refine (hMt_mem _ hres _).mpr ⟨ZFMISC_1.th87.mpr ⟨th18 hSne hAne ho hx, th18 hSne hAne ho hy⟩, fun C hCF => ?_⟩
    have hCcong := hC_of_mem C hCF
    refine hCcong.2 o x y ho hx hy fun n hn => ?_
    have ha_fs : FINSEQ_1.isFinSequenceOf S.carrier (MSUALG_1.theArityOf S o) :=
      (FINSEQ_1.def11 S.carrier _).mp (MSUALG_1.theArityOf_mem ho)
    have hsn : FUNCT_1.apply (MSUALG_1.theArityOf S o) n ∈ S.carrier :=
      ha_fs.2 _ ((FUNCT_1.def3 ha_fs.1.1.2).mpr ⟨n, hn, rfl⟩)
    exact ((hMt_mem _ hsn _).mp (hrel_xy n hn)).2 C hCF

/-- `MSUALG_9:29` (`Th29`) — if `C = [|A.Sorts, A.Sorts|]`, then `(QuotMSAlg (A, C)).Sorts = {A.Sorts}`. -/
theorem th29 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {C : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hC : MSUALG_4.isMSCongruence A C)
    (hCeq : C = PBOOLE.msProd S.carrier A.Sorts A.Sorts) :
    (MSUALG_4.QuotMSAlg hSne A hAne C hC).Sorts = PZFMISC1.msSingleton S.carrier A.Sorts := by
  have h1 := (MSUALG_4.QuotMSAlg hSne A hAne C hC).sorts_ms
  have h2 := PZFMISC1.msSingleton_isManySortedSet S.carrier A.Sorts
  refine FUNCT_1.th2 h1.1 h2.1 (h1.2.trans h2.2.symm) fun s hs => ?_
  have hs' : s ∈ S.carrier := h1.2 ▸ hs
  change FUNCT_1.apply (MSUALG_4.ClassMS A C) s = FUNCT_1.apply (PZFMISC1.msSingleton S.carrier A.Sorts) s
  rw [MSUALG_4.ClassMS_apply hs', PZFMISC1.def1 hs', hCeq, PBOOLE.def16 hs']
  exact th4 ((PBOOLE.def13_redef A.sorts_ms).mp hAne s hs')

/-- `MSUALG_9:30` (`Th30`) — `MSHomQuot F ** MSNat_Hom(A, MSCng F) = F`. -/
theorem th30 {S : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S} {F : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hBne : MSUALG_1.isNonEmpty B.toManySorted)
    (hF : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts B.Sorts F)
    (hFhom : MSUALG_3.isHomomorphism A B F) :
    PBOOLE.msComp (MSUALG_4.MSHomQuot A F) (MSUALG_4.MSNatHom A (MSUALG_4.MSCng A F)) = F := by
  have hC := MSUALG_4.MSCng_isMSCongruence hSne hAne hBne hF hFhom
  have hNat := MSUALG_4.MSNatHom_isManySortedFunctionOf hSne hAne hC
  have hHQ := MSUALG_4.MSHomQuot_isManySortedFunctionOf hSne hAne hBne hF hFhom
  have h2 := MSUALG_3.th2 hNat.1 hHQ.1
  refine FUNCT_1.th2 (PBOOLE.msComp_isFunction _ _) hF.1.1 (h2.1.trans hF.1.2.symm) fun s hs => ?_
  have hs' : s ∈ S.carrier := h2.1 ▸ hs
  rw [h2.2 s hs', MSUALG_4.MSNatHom_apply hs', MSUALG_4.MSHomQuot_apply hs']
  have hNs := hNat.2 s hs'
  have hHs := hHQ.2 s hs'
  have hFs := hF.2 s hs'
  rw [MSUALG_4.MSNatHom_apply hs'] at hNs
  rw [MSUALG_4.MSHomQuot_apply hs'] at hHs
  have hNfun := FUNCT_2.functionOf_isFunction hNs
  have hHfun := FUNCT_2.functionOf_isFunction hHs
  have hFfun := FUNCT_2.functionOf_isFunction hFs
  have hQne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne _ hC
  have hNdom := FUNCT_2.functionOf_dom_eq hNs ((PBOOLE.def13_redef (MSUALG_4.QuotMSAlg hSne A hAne _ hC).sorts_ms).mp hQne s hs')
  have hHdom := FUNCT_2.functionOf_dom_eq hHs ((PBOOLE.def13_redef B.sorts_ms).mp hBne s hs')
  have hFdom := FUNCT_2.functionOf_dom_eq hFs ((PBOOLE.def13_redef B.sorts_ms).mp hBne s hs')
  have hcfun := FUNCT_1.comp_isFunction hNfun hHfun
  have hcdom : RELAT_1.dom (RELAT_1.comp (MSUALG_4.MSNatHomAt A (MSUALG_4.MSCng A F) s) (MSUALG_4.MSHomQuotAt A F s)) =
      FUNCT_1.apply A.Sorts s := by
    refine TARSKI.extensionality fun x => ⟨fun hx => hNdom ▸ ((FUNCT_1.th11 hNfun.2).mp hx).1, fun hx => ?_⟩
    refine (FUNCT_1.th11 hNfun.2).mpr ⟨hNdom.symm ▸ hx, hHdom.symm ▸ ?_⟩
    exact FUNCT_2.functionOf_rng_sub hNs _ ((FUNCT_1.def3 hNfun.2).mpr ⟨x, hNdom.symm ▸ hx, rfl⟩)
  refine FUNCT_1.th2 hcfun hFfun (hcdom.trans hFdom.symm) fun x hx => ?_
  have hxA : x ∈ FUNCT_1.apply A.Sorts s := hcdom ▸ hx
  rw [FUNCT_1.th13 hNfun.2 hHfun.2 (hNdom.symm ▸ hxA), MSUALG_4.MSNatHomAt_apply hxA,
      MSUALG_4.MSHomQuotAt_apply hs' hxA]

/-- `MSUALG_9:31` (`Th31`) — every element `a` of `(QuotMSAlg(A, C)).Sorts.s` equals `Class(C, x)`
for some `x ∈ A.Sorts.s`. -/
theorem th31 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S} {C s a : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hC : MSUALG_4.isMSCongruence A C) (hs : s ∈ S.carrier)
    (ha : a ∈ FUNCT_1.apply (MSUALG_4.QuotMSAlg hSne A hAne C hC).Sorts s) :
    ∃ x : TarskiSet.{u}, x ∈ FUNCT_1.apply A.Sorts s ∧ a = MSUALG_4.ClassAt C s x := by
  change a ∈ FUNCT_1.apply (MSUALG_4.ClassMS A C) s at ha
  rw [MSUALG_4.ClassMS_apply hs] at ha
  rcases (EQREL_1.def3 (hC.1.2 s hs)).mp ha with ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- `MSUALG_9:32` (`Th32`) — if `C1 ⊆ C2` are equivalence-like relations on `A` and `[x, y] ∈ C1.i`,
then `Class(C1, x) ⊆ Class(C2, y)` (and if `A` is non-empty, `Class(C1, y) ⊆ Class(C2, x)`). -/
theorem th32 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {C1 C2 i x y : TarskiSet.{u}}
    (hC1 : MSUALG_4.isMSEquivalenceLike A C1) (hC2 : MSUALG_4.isMSEquivalenceLike A C2)
    (hsub : PBOOLE.msSub S.carrier C1 C2) (hi : i ∈ S.carrier)
    (hxy : TARSKI.pair x y ∈ FUNCT_1.apply C1 i) :
    MSUALG_4.ClassAt C1 i x ⊆ MSUALG_4.ClassAt C2 i y ∧
      (MSUALG_1.isNonEmpty A.toManySorted → MSUALG_4.ClassAt C1 i y ⊆ MSUALG_4.ClassAt C2 i x) := by
  have hE1 := hC1.2 i hi
  have hE2 := hC2.2 i hi
  have hrel1 : RELAT_1.isRelation (FUNCT_1.apply C1 i) := fun p hp => by
    rcases (ZFMISC_1.def2 _ _ p).mp (hE1.1 p hp) with ⟨u, v, _, _, rfl⟩; exact ⟨u, v, rfl⟩
  have hrel2 : RELAT_1.isRelation (FUNCT_1.apply C2 i) := fun p hp => by
    rcases (ZFMISC_1.def2 _ _ p).mp (hE2.1 p hp) with ⟨u, v, _, _, rfl⟩; exact ⟨u, v, rfl⟩
  constructor
  · intro z hz
    have hxz : TARSKI.pair x z ∈ FUNCT_1.apply C1 i := (EQREL_1.th18 hrel1 x z).mp hz
    have hyx : TARSKI.pair y x ∈ FUNCT_1.apply C1 i := EQREL_1.th6 hE1.1 hE1.2.1 hE1.2.2.1 hxy
    have hyz : TARSKI.pair y z ∈ FUNCT_1.apply C1 i := EQREL_1.th7 hE1.1 hE1.2.1 hE1.2.2.2 hyx hxz
    exact (EQREL_1.th18 hrel2 y z).mpr (hsub i hi _ hyz)
  · intro _ z hz
    have hyz : TARSKI.pair y z ∈ FUNCT_1.apply C1 i := (EQREL_1.th18 hrel1 y z).mp hz
    have hxz : TARSKI.pair x z ∈ FUNCT_1.apply C1 i := EQREL_1.th7 hE1.1 hE1.2.1 hE1.2.2.2 hxy hyz
    exact (EQREL_1.th18 hrel2 x z).mpr (hsub i hi _ hxz)

/-- `MSUALG_9:33` (`Th33`) — `(MSNat_Hom(A, C)).s.x = (MSNat_Hom(A, C)).s.y ↔ [x, y] ∈ C.s`. -/
theorem th33 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {C s x y : TarskiSet.{u}}
    (hC : MSUALG_4.isMSCongruence A C) (hs : s ∈ S.carrier)
    (hx : x ∈ FUNCT_1.apply A.Sorts s) (hy : y ∈ FUNCT_1.apply A.Sorts s) :
    FUNCT_1.apply (FUNCT_1.apply (MSUALG_4.MSNatHom A C) s) x =
        FUNCT_1.apply (FUNCT_1.apply (MSUALG_4.MSNatHom A C) s) y ↔
      TARSKI.pair x y ∈ FUNCT_1.apply C s := by
  rw [MSUALG_4.MSNatHom_apply hs, MSUALG_4.MSNatHomAt_apply hx, MSUALG_4.MSNatHomAt_apply hy]
  exact (EQREL_1.th35 (hC.1.2 s hs) hx).symm

/-- `MSUALG_9:Lm1` — if `G : QuotMSAlg(A, C1) → QuotMSAlg(A, C2)` sends `Class(C1, xx) ↦ Class(C2, xx)`,
then `G` is `"onto"`. -/
theorem lm1 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {C1 C2 G : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (hG : PBOOLE.isManySortedFunctionOf S.carrier
      (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts
      (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2).Sorts G)
    (hGval : ∀ s, s ∈ S.carrier → ∀ x, x ∈ FUNCT_1.apply (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts s →
      ∀ xx, xx ∈ FUNCT_1.apply A.Sorts s → x = MSUALG_4.ClassAt C1 s xx →
        FUNCT_1.apply (FUNCT_1.apply G s) x = MSUALG_4.ClassAt C2 s xx) :
    MSUALG_3.isMSOnto S.carrier (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2).Sorts G := by
  have hQ2ne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne C2 hC2
  intro s hs
  have hGs := hG.2 s hs
  have hGfun := FUNCT_2.functionOf_isFunction hGs
  have hGdom := FUNCT_2.functionOf_dom_eq hGs
    ((PBOOLE.def13_redef (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2).sorts_ms).mp hQ2ne s hs)
  refine TARSKI.extensionality fun y =>
    ⟨fun hy => FUNCT_2.functionOf_rng_sub hGs y hy, fun hy => ?_⟩
  obtain ⟨xx, hxx, rfl⟩ := th31 hSne hAne hC2 hs hy
  have hx1 : MSUALG_4.ClassAt C1 s xx ∈ FUNCT_1.apply (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts s := by
    change _ ∈ FUNCT_1.apply (MSUALG_4.ClassMS A C1) s
    rw [MSUALG_4.ClassMS_apply hs]
    exact (EQREL_1.def3 (hC1.1.2 s hs)).mpr ⟨xx, hxx, rfl⟩
  refine (FUNCT_1.def3 hGfun.2).mpr ⟨MSUALG_4.ClassAt C1 s xx, hGdom.symm ▸ hx1, ?_⟩
  exact (hGval s hs _ hx1 xx hxx rfl).symm

/-- `MSUALG_9:34` (`Th34`) — if `G : QuotMSAlg(A, C1) → QuotMSAlg(A, C2)` sends
`Class(C1, xx) ↦ Class(C2, xx)`, then `G ** MSNat_Hom(A, C1) = MSNat_Hom(A, C2)`. -/
theorem th34 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {C1 C2 G : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (hG : PBOOLE.isManySortedFunctionOf S.carrier
      (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts
      (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2).Sorts G)
    (hGval : ∀ s, s ∈ S.carrier → ∀ x, x ∈ FUNCT_1.apply (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts s →
      ∀ xx, xx ∈ FUNCT_1.apply A.Sorts s → x = MSUALG_4.ClassAt C1 s xx →
        FUNCT_1.apply (FUNCT_1.apply G s) x = MSUALG_4.ClassAt C2 s xx) :
    PBOOLE.msComp G (MSUALG_4.MSNatHom A C1) = MSUALG_4.MSNatHom A C2 := by
  have hN1 := MSUALG_4.MSNatHom_isManySortedFunctionOf hSne hAne hC1
  have hN2 := MSUALG_4.MSNatHom_isManySortedFunctionOf hSne hAne hC2
  have hQ1ne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne C1 hC1
  have hQ2ne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne C2 hC2
  have h2 := MSUALG_3.th2 hN1.1 hG.1
  refine FUNCT_1.th2 (PBOOLE.msComp_isFunction _ _) hN2.1.1 (h2.1.trans hN2.1.2.symm) fun s hs => ?_
  have hs' : s ∈ S.carrier := h2.1 ▸ hs
  rw [h2.2 s hs', MSUALG_4.MSNatHom_apply hs', MSUALG_4.MSNatHom_apply hs']
  have hN1s := hN1.2 s hs'; rw [MSUALG_4.MSNatHom_apply hs'] at hN1s
  have hN2s := hN2.2 s hs'; rw [MSUALG_4.MSNatHom_apply hs'] at hN2s
  have hGs := hG.2 s hs'
  have hN1fun := FUNCT_2.functionOf_isFunction hN1s
  have hN2fun := FUNCT_2.functionOf_isFunction hN2s
  have hGfun := FUNCT_2.functionOf_isFunction hGs
  have hN1dom := FUNCT_2.functionOf_dom_eq hN1s
    ((PBOOLE.def13_redef (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).sorts_ms).mp hQ1ne s hs')
  have hN2dom := FUNCT_2.functionOf_dom_eq hN2s
    ((PBOOLE.def13_redef (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2).sorts_ms).mp hQ2ne s hs')
  have hGdom := FUNCT_2.functionOf_dom_eq hGs
    ((PBOOLE.def13_redef (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2).sorts_ms).mp hQ2ne s hs')
  have hcfun := FUNCT_1.comp_isFunction hN1fun hGfun
  have hcdom : RELAT_1.dom (RELAT_1.comp (MSUALG_4.MSNatHomAt A C1 s) (FUNCT_1.apply G s)) =
      FUNCT_1.apply A.Sorts s := by
    refine TARSKI.extensionality fun x => ⟨fun hx => hN1dom ▸ ((FUNCT_1.th11 hN1fun.2).mp hx).1, fun hx => ?_⟩
    refine (FUNCT_1.th11 hN1fun.2).mpr ⟨hN1dom.symm ▸ hx, hGdom.symm ▸ ?_⟩
    exact FUNCT_2.functionOf_rng_sub hN1s _ ((FUNCT_1.def3 hN1fun.2).mpr ⟨x, hN1dom.symm ▸ hx, rfl⟩)
  refine FUNCT_1.th2 hcfun hN2fun (hcdom.trans hN2dom.symm) fun x hx => ?_
  have hxA : x ∈ FUNCT_1.apply A.Sorts s := hcdom ▸ hx
  have hcl1 : MSUALG_4.ClassAt C1 s x ∈ FUNCT_1.apply (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts s := by
    change _ ∈ FUNCT_1.apply (MSUALG_4.ClassMS A C1) s
    rw [MSUALG_4.ClassMS_apply hs']
    exact (EQREL_1.def3 (hC1.1.2 s hs')).mpr ⟨x, hxA, rfl⟩
  rw [FUNCT_1.th13 hN1fun.2 hGfun.2 (hN1dom.symm ▸ hxA), MSUALG_4.MSNatHomAt_apply hxA,
      MSUALG_4.MSNatHomAt_apply hxA]
  exact hGval s hs' _ hcl1 x hxA rfl

/-- `MSUALG_9:35` (`Th35`) — if `G : QuotMSAlg(A, C1) → QuotMSAlg(A, C2)` sends
`Class(C1, xx) ↦ Class(C2, xx)`, then `G` is an epimorphism. -/
theorem th35 {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    {C1 C2 G : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hC1 : MSUALG_4.isMSCongruence A C1) (hC2 : MSUALG_4.isMSCongruence A C2)
    (hG : PBOOLE.isManySortedFunctionOf S.carrier
      (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts
      (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2).Sorts G)
    (hGval : ∀ s, s ∈ S.carrier → ∀ x, x ∈ FUNCT_1.apply (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts s →
      ∀ xx, xx ∈ FUNCT_1.apply A.Sorts s → x = MSUALG_4.ClassAt C1 s xx →
        FUNCT_1.apply (FUNCT_1.apply G s) x = MSUALG_4.ClassAt C2 s xx) :
    MSUALG_3.isEpimorphism
      (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1)
      (MSUALG_4.QuotMSAlg hSne A hAne C2 hC2) G := by
  have hQ1ne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne C1 hC1
  have hQ2ne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne C2 hC2
  have hN1 := MSUALG_4.MSNatHom_isManySortedFunctionOf hSne hAne hC1
  have hN2 := MSUALG_4.MSNatHom_isManySortedFunctionOf hSne hAne hC2
  have hN1_epi := MSUALG_4.th3 hSne hAne hC1
  have hN2_epi := MSUALG_4.th3 hSne hAne hC2
  have hcomp := th34 hSne hAne hC1 hC2 hG hGval
  exact ⟨th19 hSne hAne hQ1ne hQ2ne hN1 hN2 hG hN1_epi hN2_epi.1 hcomp,
         lm1 hSne hAne hC1 hC2 hG hGval⟩

/-- `MSUALG_9:36` (`Th36`) — Homomorphism Factorization Theorem: if `F : A → B` is a homomorphism
and `C1 ⊆ MSCng F` is a congruence of `A`, then there exists a homomorphism
`H : QuotMSAlg(A, C1) → B` such that `F = H ** MSNat_Hom(A, C1)`. -/
theorem th36 {S : MSUALG_1.ManySortedSign.{u}} {A B : MSUALG_1.MSAlgebra S}
    {F C1 : TarskiSet.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u}))
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) (hBne : MSUALG_1.isNonEmpty B.toManySorted)
    (hF : PBOOLE.isManySortedFunctionOf S.carrier A.Sorts B.Sorts F)
    (hFhom : MSUALG_3.isHomomorphism A B F)
    (hC1 : MSUALG_4.isMSCongruence A C1)
    (hsub : PBOOLE.msSub S.carrier C1 (MSUALG_4.MSCng A F)) :
    ∃ H : TarskiSet.{u},
      PBOOLE.isManySortedFunctionOf S.carrier (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1).Sorts B.Sorts H ∧
      MSUALG_3.isHomomorphism (MSUALG_4.QuotMSAlg hSne A hAne C1 hC1) B H ∧
      F = PBOOLE.msComp H (MSUALG_4.MSNatHom A C1) := by
  let CF := MSUALG_4.MSCng A F
  have hCF := MSUALG_4.MSCng_isMSCongruence hSne hAne hBne hF hFhom
  let Q1 := MSUALG_4.QuotMSAlg hSne A hAne C1 hC1
  let QF := MSUALG_4.QuotMSAlg hSne A hAne CF hCF
  have hQ1ne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne C1 hC1
  have hQFne := MSUALG_4.QuotMSAlg_isNonEmpty hSne A hAne CF hCF
  -- Construct C12 : Q1 → QF sending Class(C1, xx) ↦ Class(CF, xx)
  let C12At : TarskiSet.{u} → TarskiSet.{u} := fun s =>
    PBOOLE.msLambda (FUNCT_1.apply Q1.Sorts s) (fun c =>
      if h : ∃ xx, xx ∈ FUNCT_1.apply A.Sorts s ∧ c = MSUALG_4.ClassAt C1 s xx
      then MSUALG_4.ClassAt CF s (Classical.choose h) else ∅)
  let C12 := PBOOLE.msLambda S.carrier C12At
  have hC12_ms := PBOOLE.msLambda_isManySortedSet S.carrier C12At
  have hC12_val : ∀ s, s ∈ S.carrier → ∀ c, c ∈ FUNCT_1.apply Q1.Sorts s →
      ∀ xx, xx ∈ FUNCT_1.apply A.Sorts s → c = MSUALG_4.ClassAt C1 s xx →
        FUNCT_1.apply (FUNCT_1.apply C12 s) c = MSUALG_4.ClassAt CF s xx := by
    intro s hs c hc xx hxx hceq
    rw [PBOOLE.msLambda_apply C12At hs]
    dsimp only [C12At]
    rw [PBOOLE.msLambda_apply _ hc]
    have hex : ∃ yy, yy ∈ FUNCT_1.apply A.Sorts s ∧ c = MSUALG_4.ClassAt C1 s yy := ⟨xx, hxx, hceq⟩
    rw [dite_eq_left hex]
    have ⟨hyy, hyeq⟩ := Classical.choose_spec hex
    have hcl_eq : MSUALG_4.ClassAt C1 s (Classical.choose hex) = MSUALG_4.ClassAt C1 s xx := hyeq.symm.trans hceq
    have hpair1 : TARSKI.pair (Classical.choose hex) xx ∈ FUNCT_1.apply C1 s :=
      (EQREL_1.th35 (hC1.1.2 s hs) hyy).mpr hcl_eq
    have hpairF : TARSKI.pair (Classical.choose hex) xx ∈ FUNCT_1.apply CF s := hsub s hs _ hpair1
    exact (EQREL_1.th35 (hCF.1.2 s hs) hyy).mp hpairF
  have hC12_msf : PBOOLE.isManySortedFunctionOf S.carrier Q1.Sorts QF.Sorts C12 := by
    refine ⟨hC12_ms, fun s hs => ?_⟩
    rw [PBOOLE.msLambda_apply C12At hs]
    have hms_s := PBOOLE.msLambda_isManySortedSet (FUNCT_1.apply Q1.Sorts s) (fun c =>
      if h : ∃ xx, xx ∈ FUNCT_1.apply A.Sorts s ∧ c = MSUALG_4.ClassAt C1 s xx
      then MSUALG_4.ClassAt CF s (Classical.choose h) else ∅)
    refine FUNCT_2.functionOf_of hms_s.1 hms_s.2 fun y hy => ?_
    rcases (FUNCT_1.def3 hms_s.1.2).mp hy with ⟨c, hc, rfl⟩
    rw [hms_s.2] at hc
    obtain ⟨xx, hxx, hceq⟩ := th31 hSne hAne hC1 hs hc
    have hv := hC12_val s hs c hc xx hxx hceq
    rw [PBOOLE.msLambda_apply C12At hs] at hv
    rw [hv]
    change _ ∈ FUNCT_1.apply (MSUALG_4.ClassMS A CF) s
    rw [MSUALG_4.ClassMS_apply hs]
    exact (EQREL_1.def3 (hCF.1.2 s hs)).mpr ⟨xx, hxx, rfl⟩
  have hC12_epi := th35 hSne hAne hC1 hCF hC12_msf hC12_val
  have hHQ_msf := MSUALG_4.MSHomQuot_isManySortedFunctionOf hSne hAne hBne hF hFhom
  have hHQ_hom := (MSUALG_4.th4 hSne hAne hBne hF hFhom).1
  let H := PBOOLE.msComp (MSUALG_4.MSHomQuot A F) C12
  have hH_msf : PBOOLE.isManySortedFunctionOf S.carrier Q1.Sorts B.Sorts H :=
    MSUALG_3.msComp_isMSFunOf hC12_msf hHQ_msf
      ((PBOOLE.def13_redef QF.sorts_ms).mp hQFne) ((PBOOLE.def13_redef B.sorts_ms).mp hBne)
  have hH_hom : MSUALG_3.isHomomorphism Q1 B H :=
    MSUALG_3.th10 hSne hC12_msf hHQ_msf hC12_epi.1 hHQ_hom hQ1ne hQFne hBne
  have hNat_eq := th34 hSne hAne hC1 hCF hC12_msf hC12_val
  have hN1 := MSUALG_4.MSNatHom_isManySortedFunctionOf hSne hAne hC1
  refine ⟨H, hH_msf, hH_hom, ?_⟩
  calc F = PBOOLE.msComp (MSUALG_4.MSHomQuot A F) (MSUALG_4.MSNatHom A CF) :=
          (th30 hSne hAne hBne hF hFhom).symm
    _ = PBOOLE.msComp (MSUALG_4.MSHomQuot A F) (PBOOLE.msComp C12 (MSUALG_4.MSNatHom A C1)) := by
          rw [hNat_eq]
    _ = PBOOLE.msComp H (MSUALG_4.MSNatHom A C1) := by
          have hNC : PBOOLE.isManySortedSet S.carrier (PBOOLE.msComp C12 (MSUALG_4.MSNatHom A C1)) :=
            ⟨PBOOLE.msComp_isFunction _ _, (MSUALG_3.th2 hN1.1 hC12_msf.1).1⟩
          have hCH : PBOOLE.isManySortedSet S.carrier H :=
            ⟨PBOOLE.msComp_isFunction _ _, (MSUALG_3.th2 hC12_msf.1 hHQ_msf.1).1⟩
          have hdom1 := (MSUALG_3.th2 hNC hHQ_msf.1).1
          have hdom2 := (MSUALG_3.th2 hN1.1 hCH).1
          refine FUNCT_1.th2 (PBOOLE.msComp_isFunction _ _) (PBOOLE.msComp_isFunction _ _) (hdom1.trans hdom2.symm) fun s hs => ?_
          have hs' : s ∈ S.carrier := hdom1 ▸ hs
          rw [(MSUALG_3.th2 hNC hHQ_msf.1).2 s hs',
              (MSUALG_3.th2 hN1.1 hC12_msf.1).2 s hs',
              (MSUALG_3.th2 hN1.1 hCH).2 s hs',
              (MSUALG_3.th2 hC12_msf.1 hHQ_msf.1).2 s hs']
          exact RELAT_1.th36

end MSUALG_9
