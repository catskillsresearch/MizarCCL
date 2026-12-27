module

public import MizarCCL.MSAFREE1
public import MizarCCL.MSAFREE2
public import MizarCCL.MSUALG_5
public import MizarCCL.CLOSURE2
public import MizarCCL.LATTICE4
public import MizarCCL.WAYBEL12
public import MizarCCL.WAYBEL14
public import MizarCCL.YELLOW12
public import MizarCCL.LATTICE5
public import MizarCCL.YELLOW11
public import MizarCCL.YELLOW13
public import MizarCCL.RLTOPSP1
public import MizarCCL.RSSPACE
public import MizarCCL.EUCLID
public import MizarCCL.TOPREAL1
public import MizarCCL.TOPREAL3
public import MizarCCL.TOPREAL2
public import MizarCCL.TOPREAL4
public import MizarCCL.GOBOARD1
public import MizarCCL.GOBOARD2
public import MizarCCL.SPPOL_1
public import MizarCCL.SPPOL_2
public import MizarCCL.GOBOARD5
public import MizarCCL.GOBOARD6
public import MizarCCL.MOD_2
public import MizarCCL.VECTSP_8
public import MizarCCL.MSUALG_7
public import MizarCCL.BORSUK_3
public import MizarCCL.ISOCAT_1
public import MizarCCL.METRIC_6
public import MizarCCL.COH_SP
public import MizarCCL.MONOID_1
public import MizarCCL.MSATERM
public import MizarCCL.MSUHOM_1
public import MizarCCL.AUTALG_1
public import MizarCCL.CIRCUIT1
public import MizarCCL.EXTENS_1
public import MizarCCL.GRAPH_2
public import MizarCCL.WEIERSTR
public import MizarCCL.COHSP_1
public import MizarCCL.PUA2MSS1
public import MizarCCL.ALTCAT_2
public import MizarCCL.CLOSURE1
public import MizarCCL.MSUALG_6
public import MizarCCL.MSSCYC_1
public import MizarCCL.MSUALG_8
public import MizarCCL.FUNCTOR0
public import MizarCCL.FUNCTOR1
public import MizarCCL.PRALG_3
public import MizarCCL.MSALIMIT
public import MizarCCL.MSUALG_9
public import MizarCCL.INSTALG1
public import MizarCCL.WAYBEL10
public import MizarCCL.ALTCAT_3
public import MizarCCL.WAYBEL13
public import MizarCCL.EQUATION
public import MizarCCL.FUNCTOR2
public import MizarCCL.ALTCAT_4
public import MizarCCL.WAYBEL15
public import MizarCCL.FUNCTOR3
public import MizarCCL.WAYBEL16
public import MizarCCL.WAYBEL17
public import MizarCCL.YELLOW10
public import MizarCCL.WAYBEL18
public import MizarCCL.FRECHET
public import MizarCCL.WAYBEL19
public import MizarCCL.WAYBEL20
public import MizarCCL.WAYBEL21
public import MizarCCL.WAYBEL22
public import MizarCCL.WAYBEL23
public import MizarCCL.YELLOW15
public import MizarCCL.YELLOW18
public import MizarCCL.YELLOW20
public import MizarCCL.FRECHET2
public import MizarCCL.WAYBEL24
public import MizarCCL.YELLOW14
public import MizarCCL.WAYBEL25
public import MizarCCL.YELLOW16
public import MizarCCL.WAYBEL26
public import MizarCCL.WAYBEL27
public import MizarCCL.WAYBEL28
public import MizarCCL.WAYBEL29
public import MizarCCL.WAYBEL30
public import MizarCCL.WAYBEL31
public import MizarCCL.LATTICE7
public import MizarCCL.YELLOW17
public import MizarCCL.WAYBEL32
public import MizarCCL.YELLOW19
public import MizarCCL.WAYBEL33
public import MizarCCL.YELLOW21
public import MizarCCL.WAYBEL34
public import MizarCCL.WAYBEL35

@[expose] public section

/-!
# Article capstones, part 4

Level 1 of the MizarCCL capstone pyramid.
-/

namespace MizarCCL.Capstone

universe u v w x y

/-- Conjunction of the 6 frontier theorems of MSAFREE1. -/
theorem article_MSAFREE1 : (((type_of% @MSAFREE1.th1.{u}) ∧ ((type_of% @MSAFREE1.th3.{u}) ∧
    (type_of% @MSAFREE1.rng_nonEmpty_of_manySortedSet.{u}))) ∧
    ((type_of% @MSAFREE1.exists_disjointValued_manySortedSet.{u}) ∧
    ((type_of% @MSAFREE1.Flatten_uniq.{u}) ∧
    (type_of% @MSAFREE1.exists_nonEmpty_disjointValued_MSAlgebra.{u})))) :=
  (And.intro (And.intro @MSAFREE1.th1.{u} (And.intro @MSAFREE1.th3.{u}
    @MSAFREE1.rng_nonEmpty_of_manySortedSet.{u})) (And.intro
    @MSAFREE1.exists_disjointValued_manySortedSet.{u} (And.intro @MSAFREE1.Flatten_uniq.{u}
    @MSAFREE1.exists_nonEmpty_disjointValued_MSAlgebra.{u})))

/-- Conjunction of the 14 frontier theorems of MSAFREE2. -/
theorem article_MSAFREE2 : ((((type_of% @MSAFREE2.th1.{u}) ∧ ((type_of% @MSAFREE2.th4.{u}) ∧
    (type_of% @MSAFREE2.exists_nonVoid_withInputV_ManySortedSign.{u}))) ∧
    (((type_of% @MSAFREE2.InnerVertices_nonEmpty.{u}) ∧ (type_of% @MSAFREE2.exists_InputValues.{u}))
    ∧ ((type_of% @MSAFREE2.void_isCircuitLike.{u}) ∧ (type_of% @MSAFREE2.actionAt_uniq.{u})))) ∧
    (((type_of% @MSAFREE2.th5.{u}) ∧ ((type_of% @MSAFREE2.Eval_uniq.{u}) ∧
    (type_of% @MSAFREE2.finiteYielding_isFinitelyGenerated.{u}))) ∧
    (((type_of% @MSAFREE2.TrivialAlgebra_sorts.{u}) ∧
    (type_of% @MSAFREE2.TrivialAlgebra_isFiniteYielding_nonEmpty.{u})) ∧
    ((type_of% @MSAFREE2.exists_nonVoid_finite_monotonic_CircuitLike_Sign.{u}) ∧
    (type_of% @MSAFREE2.th12.{u}))))) :=
  (And.intro (And.intro (And.intro @MSAFREE2.th1.{u} (And.intro @MSAFREE2.th4.{u}
    @MSAFREE2.exists_nonVoid_withInputV_ManySortedSign.{u})) (And.intro (And.intro
    @MSAFREE2.InnerVertices_nonEmpty.{u} @MSAFREE2.exists_InputValues.{u}) (And.intro
    @MSAFREE2.void_isCircuitLike.{u} @MSAFREE2.actionAt_uniq.{u}))) (And.intro (And.intro
    @MSAFREE2.th5.{u} (And.intro @MSAFREE2.Eval_uniq.{u}
    @MSAFREE2.finiteYielding_isFinitelyGenerated.{u})) (And.intro (And.intro
    @MSAFREE2.TrivialAlgebra_sorts.{u} @MSAFREE2.TrivialAlgebra_isFiniteYielding_nonEmpty.{u})
    (And.intro @MSAFREE2.exists_nonVoid_finite_monotonic_CircuitLike_Sign.{u} @MSAFREE2.th12.{u}))))

/-- Conjunction of the 6 frontier theorems of MSUALG_5. -/
theorem article_MSUALG_5 : (((type_of% @MSUALG_5.th3.{u}) ∧ ((type_of% @MSUALG_5.th7.{u}) ∧
    (type_of% @MSUALG_5.th12.{u}))) ∧ ((type_of% @MSUALG_5.th13.{u}) ∧
    ((type_of% @MSUALG_5.CongrLatt_isSubLattice.{u}) ∧
    (type_of% @MSUALG_5.CongrLatt_isBounded.{u})))) :=
  (And.intro (And.intro @MSUALG_5.th3.{u} (And.intro @MSUALG_5.th7.{u} @MSUALG_5.th12.{u}))
    (And.intro @MSUALG_5.th13.{u} (And.intro @MSUALG_5.CongrLatt_isSubLattice.{u}
    @MSUALG_5.CongrLatt_isBounded.{u})))

/-- Conjunction of the 42 frontier theorems of CLOSURE2. -/
theorem article_CLOSURE2 : ((((((type_of% @CLOSURE2.th1.{u}) ∧ (type_of% @CLOSURE2.def1_uniq.{u})) ∧
    ((type_of% @CLOSURE2.exists_nonEmpty_functional_wcd_SubsetFamily.{u}) ∧
    ((type_of% @CLOSURE2.exists_empty_finite_SubsetFamily.{u}) ∧
    (type_of% @CLOSURE2.subsetFamily_isFunctional.{u})))) ∧
    (((type_of% @CLOSURE2.subsetFamily_withCommonDomain.{u}) ∧ (type_of% @CLOSURE2.th4.{u})) ∧
    ((type_of% @CLOSURE2.th6.{u}) ∧ ((type_of% @CLOSURE2.th7.{u}) ∧ (type_of% @CLOSURE2.th8.{u})))))
    ∧ ((((type_of% @CLOSURE2.th11.{u}) ∧ (type_of% @CLOSURE2.th12.{u})) ∧
    ((type_of% @CLOSURE2.absSet_empty.{u}) ∧ ((type_of% @CLOSURE2.def2.{u}) ∧
    (type_of% @CLOSURE2.def2_uniq.{u})))) ∧
    (((type_of% @CLOSURE2.absMS_empty_isEmptyYieldingSet.{u}) ∧
    ((type_of% @CLOSURE2.absMS_isNonEmpty.{u}) ∧ (type_of% @CLOSURE2.th16.{u}))) ∧
    ((type_of% @CLOSURE2.th18.{u}) ∧ ((type_of% @CLOSURE2.th25.{u}) ∧
    (type_of% @CLOSURE2.properlyUpperBound_isNonEmpty.{u})))))) ∧
    (((((type_of% @CLOSURE2.properlyLowerBound_isNonEmpty.{u}) ∧
    (type_of% @CLOSURE2.exists_all_attrs_SetOp.{u})) ∧ ((type_of% @CLOSURE2.th30.{u}) ∧
    ((type_of% @CLOSURE2.th31.{u}) ∧ (type_of% @CLOSURE2.th32.{u})))) ∧
    (((type_of% @CLOSURE2.th33.{u}) ∧ (type_of% @CLOSURE2.setOpComp_isSetOp.{u})) ∧
    ((type_of% @CLOSURE2.th34.{u}) ∧ ((type_of% @CLOSURE2.th35.{u}) ∧
    (type_of% @CLOSURE2.th36.{u}))))) ∧ ((((type_of% @CLOSURE2.th37.{u}) ∧
    (type_of% @CLOSURE2.Full_all_attrs.{u})) ∧ ((type_of% @CLOSURE2.Full_isNonEmpty.{u}) ∧
    ((type_of% @CLOSURE2.cs_absolutelyAdditive_isAdditive.{u}) ∧
    (type_of% @CLOSURE2.cs_absolutelyMultiplicative_isMultiplicative.{u})))) ∧
    (((type_of% @CLOSURE2.cs_absolutelyMultiplicative_isProperlyUpperBound.{u}) ∧
    ((type_of% @CLOSURE2.cs_absolutelyAdditive_isProperlyLowerBound.{u}) ∧
    (type_of% @CLOSURE2.ClOpToClSys_isClosureSystem.{u}))) ∧
    ((type_of% @CLOSURE2.ClSysToClOp_isClosureOperator.{u}) ∧ ((type_of% @CLOSURE2.th41.{u}) ∧
    (type_of% @CLOSURE2.th42.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CLOSURE2.th1.{u} @CLOSURE2.def1_uniq.{u})
    (And.intro @CLOSURE2.exists_nonEmpty_functional_wcd_SubsetFamily.{u} (And.intro
    @CLOSURE2.exists_empty_finite_SubsetFamily.{u} @CLOSURE2.subsetFamily_isFunctional.{u})))
    (And.intro (And.intro @CLOSURE2.subsetFamily_withCommonDomain.{u} @CLOSURE2.th4.{u}) (And.intro
    @CLOSURE2.th6.{u} (And.intro @CLOSURE2.th7.{u} @CLOSURE2.th8.{u})))) (And.intro (And.intro
    (And.intro @CLOSURE2.th11.{u} @CLOSURE2.th12.{u}) (And.intro @CLOSURE2.absSet_empty.{u}
    (And.intro @CLOSURE2.def2.{u} @CLOSURE2.def2_uniq.{u}))) (And.intro (And.intro
    @CLOSURE2.absMS_empty_isEmptyYieldingSet.{u} (And.intro @CLOSURE2.absMS_isNonEmpty.{u}
    @CLOSURE2.th16.{u})) (And.intro @CLOSURE2.th18.{u} (And.intro @CLOSURE2.th25.{u}
    @CLOSURE2.properlyUpperBound_isNonEmpty.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @CLOSURE2.properlyLowerBound_isNonEmpty.{u} @CLOSURE2.exists_all_attrs_SetOp.{u}) (And.intro
    @CLOSURE2.th30.{u} (And.intro @CLOSURE2.th31.{u} @CLOSURE2.th32.{u}))) (And.intro (And.intro
    @CLOSURE2.th33.{u} @CLOSURE2.setOpComp_isSetOp.{u}) (And.intro @CLOSURE2.th34.{u} (And.intro
    @CLOSURE2.th35.{u} @CLOSURE2.th36.{u})))) (And.intro (And.intro (And.intro @CLOSURE2.th37.{u}
    @CLOSURE2.Full_all_attrs.{u}) (And.intro @CLOSURE2.Full_isNonEmpty.{u} (And.intro
    @CLOSURE2.cs_absolutelyAdditive_isAdditive.{u}
    @CLOSURE2.cs_absolutelyMultiplicative_isMultiplicative.{u}))) (And.intro (And.intro
    @CLOSURE2.cs_absolutelyMultiplicative_isProperlyUpperBound.{u} (And.intro
    @CLOSURE2.cs_absolutelyAdditive_isProperlyLowerBound.{u}
    @CLOSURE2.ClOpToClSys_isClosureSystem.{u})) (And.intro
    @CLOSURE2.ClSysToClOp_isClosureOperator.{u} (And.intro @CLOSURE2.th41.{u}
    @CLOSURE2.th42.{u}))))))

/-- Conjunction of the 17 frontier theorems of LATTICE4. -/
theorem article_LATTICE4 : (((((type_of% @LATTICE4.th1.{u}) ∧
    (type_of% @LATTICE4.topFilter_isPrime.{u})) ∧ ((type_of% @LATTICE4.th2.{u}) ∧
    (type_of% @LATTICE4.th3.{u}))) ∧ (((type_of% @LATTICE4.def2.{u}) ∧
    (type_of% @LATTICE4.exists_nonEmpty_ClosedSubset.{u})) ∧ ((type_of% @LATTICE4.th8.{u}) ∧
    (type_of% @LATTICE4.th9.{u})))) ∧ ((((type_of% @LATTICE4.th15.{u}) ∧
    (type_of% @LATTICE4.th17.{u})) ∧ ((type_of% @LATTICE4.th22.{u}) ∧
    (type_of% @LATTICE4.th28.{u}))) ∧ (((type_of% @LATTICE4.th31.{u}) ∧
    (type_of% @LATTICE4.SetImp_isNonEmpty.{u})) ∧ ((type_of% @LATTICE4.th39.{u}) ∧
    ((type_of% @LATTICE4.th40.{u}) ∧ (type_of% @LATTICE4.th43.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @LATTICE4.th1.{u} @LATTICE4.topFilter_isPrime.{u})
    (And.intro @LATTICE4.th2.{u} @LATTICE4.th3.{u})) (And.intro (And.intro @LATTICE4.def2.{u}
    @LATTICE4.exists_nonEmpty_ClosedSubset.{u}) (And.intro @LATTICE4.th8.{u} @LATTICE4.th9.{u})))
    (And.intro (And.intro (And.intro @LATTICE4.th15.{u} @LATTICE4.th17.{u}) (And.intro
    @LATTICE4.th22.{u} @LATTICE4.th28.{u})) (And.intro (And.intro @LATTICE4.th31.{u}
    @LATTICE4.SetImp_isNonEmpty.{u}) (And.intro @LATTICE4.th39.{u} (And.intro @LATTICE4.th40.{u}
    @LATTICE4.th43.{u})))))

/-- Conjunction of the 20 frontier theorems of WAYBEL12. -/
theorem article_WAYBEL12 : (((((type_of% @WAYBEL12.lm1.{u}) ∧ (type_of% @WAYBEL12.def1.{u})) ∧
    ((type_of% @WAYBEL12.th2.{u}) ∧ ((type_of% @WAYBEL12.th3.{u}) ∧ (type_of% @WAYBEL12.th6.{u}))))
    ∧ (((type_of% @WAYBEL12.th7.{u}) ∧ (type_of% @WAYBEL12.th11.{u})) ∧
    ((type_of% @WAYBEL12.th13.{u}) ∧ ((type_of% @WAYBEL12.th15.{u}) ∧
    (type_of% @WAYBEL12.th18.{u}))))) ∧ ((((type_of% @WAYBEL12.th20.{u}) ∧
    (type_of% @WAYBEL12.th22.{u})) ∧ ((type_of% @WAYBEL12.th26.{u}) ∧
    ((type_of% @WAYBEL12.lower_isOpen_of_continuous.{u}) ∧ (type_of% @WAYBEL12.th27.{u})))) ∧
    (((type_of% @WAYBEL12.th28.{u}) ∧ (type_of% @WAYBEL12.exists_nonempty_GeneratorSet.{u})) ∧
    ((type_of% @WAYBEL12.exists_denseElem.{u}) ∧ ((type_of% @WAYBEL12.th37.{u}) ∧
    (type_of% @WAYBEL12.exists_denseSubset.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL12.lm1.{u} @WAYBEL12.def1.{u}) (And.intro
    @WAYBEL12.th2.{u} (And.intro @WAYBEL12.th3.{u} @WAYBEL12.th6.{u}))) (And.intro (And.intro
    @WAYBEL12.th7.{u} @WAYBEL12.th11.{u}) (And.intro @WAYBEL12.th13.{u} (And.intro
    @WAYBEL12.th15.{u} @WAYBEL12.th18.{u})))) (And.intro (And.intro (And.intro @WAYBEL12.th20.{u}
    @WAYBEL12.th22.{u}) (And.intro @WAYBEL12.th26.{u} (And.intro
    @WAYBEL12.lower_isOpen_of_continuous.{u} @WAYBEL12.th27.{u}))) (And.intro (And.intro
    @WAYBEL12.th28.{u} @WAYBEL12.exists_nonempty_GeneratorSet.{u}) (And.intro
    @WAYBEL12.exists_denseElem.{u} (And.intro @WAYBEL12.th37.{u}
    @WAYBEL12.exists_denseSubset.{u})))))

/-- Conjunction of the 16 frontier theorems of WAYBEL14. -/
theorem article_WAYBEL14 : (((((type_of% @WAYBEL14.th3.{u}) ∧ (type_of% @WAYBEL14.th4.{u})) ∧
    ((type_of% @WAYBEL14.th6.{u}) ∧ (type_of% @WAYBEL14.th7.{u}))) ∧ (((type_of% @WAYBEL14.th8.{u})
    ∧ (type_of% @WAYBEL14.th11.{u})) ∧ ((type_of% @WAYBEL14.th12.{u}) ∧
    (type_of% @WAYBEL14.th13.{u})))) ∧ ((((type_of% @WAYBEL14.th15.{u}) ∧
    (type_of% @WAYBEL14.th16.{u})) ∧ ((type_of% @WAYBEL14.th21.{u}) ∧
    (type_of% @WAYBEL14.sigma_nonempty.{u}))) ∧ (((type_of% @WAYBEL14.th28.{u}) ∧
    (type_of% @WAYBEL14.th34.{u})) ∧ ((type_of% @WAYBEL14.th40.{u}) ∧
    (type_of% @WAYBEL14.th41.{u}))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL14.th3.{u} @WAYBEL14.th4.{u}) (And.intro
    @WAYBEL14.th6.{u} @WAYBEL14.th7.{u})) (And.intro (And.intro @WAYBEL14.th8.{u}
    @WAYBEL14.th11.{u}) (And.intro @WAYBEL14.th12.{u} @WAYBEL14.th13.{u}))) (And.intro (And.intro
    (And.intro @WAYBEL14.th15.{u} @WAYBEL14.th16.{u}) (And.intro @WAYBEL14.th21.{u}
    @WAYBEL14.sigma_nonempty.{u})) (And.intro (And.intro @WAYBEL14.th28.{u} @WAYBEL14.th34.{u})
    (And.intro @WAYBEL14.th40.{u} @WAYBEL14.th41.{u}))))

/-- Conjunction of the 33 frontier theorems of YELLOW12. -/
theorem article_YELLOW12 : ((((((type_of% @YELLOW12.union_empty.{u}) ∧ (type_of% @YELLOW12.th1.{u}))
    ∧ ((type_of% @YELLOW12.th3.{u}) ∧ (type_of% @YELLOW12.th6.{u}))) ∧
    (((type_of% @YELLOW12.th9.{u}) ∧ (type_of% @YELLOW12.th10.{u})) ∧ ((type_of% @YELLOW12.th11.{u})
    ∧ (type_of% @YELLOW12.th12.{u})))) ∧ ((((type_of% @YELLOW12.th13.{u}) ∧
    (type_of% @YELLOW12.th14.{u})) ∧ ((type_of% @YELLOW12.th15.{u}) ∧
    (type_of% @YELLOW12.th16.{u}))) ∧ (((type_of% @YELLOW12.th17.{u}) ∧
    (type_of% @YELLOW12.th18.{u})) ∧ ((type_of% @YELLOW12.th19.{u}) ∧
    (type_of% @YELLOW12.th20.{u}))))) ∧ (((((type_of% @YELLOW12.th21.{u}) ∧
    (type_of% @YELLOW12.sup_op_isSupsPreserving.{u})) ∧ ((type_of% @YELLOW12.th27.{u}) ∧
    (type_of% @YELLOW12.th28.{u}))) ∧ (((type_of% @YELLOW12.th29.{u}) ∧
    (type_of% @YELLOW12.th30.{u})) ∧ ((type_of% @YELLOW12.th31.{u}) ∧
    (type_of% @YELLOW12.th32.{u})))) ∧ ((((type_of% @YELLOW12.th33.{u}) ∧
    (type_of% @YELLOW12.th34.{u})) ∧ ((type_of% @YELLOW12.th35.{u}) ∧
    (type_of% @YELLOW12.th38.{u}))) ∧ (((type_of% @YELLOW12.th44.{u}) ∧
    (type_of% @YELLOW12.exists_strict_Refinement.{u})) ∧
    ((type_of% @YELLOW12.exists_nonempty_Refinement.{u}) ∧ ((type_of% @YELLOW12.th47.{u}) ∧
    (type_of% @YELLOW12.th50.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @YELLOW12.union_empty.{u}
    @YELLOW12.th1.{u}) (And.intro @YELLOW12.th3.{u} @YELLOW12.th6.{u})) (And.intro (And.intro
    @YELLOW12.th9.{u} @YELLOW12.th10.{u}) (And.intro @YELLOW12.th11.{u} @YELLOW12.th12.{u})))
    (And.intro (And.intro (And.intro @YELLOW12.th13.{u} @YELLOW12.th14.{u}) (And.intro
    @YELLOW12.th15.{u} @YELLOW12.th16.{u})) (And.intro (And.intro @YELLOW12.th17.{u}
    @YELLOW12.th18.{u}) (And.intro @YELLOW12.th19.{u} @YELLOW12.th20.{u})))) (And.intro (And.intro
    (And.intro (And.intro @YELLOW12.th21.{u} @YELLOW12.sup_op_isSupsPreserving.{u}) (And.intro
    @YELLOW12.th27.{u} @YELLOW12.th28.{u})) (And.intro (And.intro @YELLOW12.th29.{u}
    @YELLOW12.th30.{u}) (And.intro @YELLOW12.th31.{u} @YELLOW12.th32.{u}))) (And.intro (And.intro
    (And.intro @YELLOW12.th33.{u} @YELLOW12.th34.{u}) (And.intro @YELLOW12.th35.{u}
    @YELLOW12.th38.{u})) (And.intro (And.intro @YELLOW12.th44.{u}
    @YELLOW12.exists_strict_Refinement.{u}) (And.intro @YELLOW12.exists_nonempty_Refinement.{u}
    (And.intro @YELLOW12.th47.{u} @YELLOW12.th50.{u}))))))

/-- Conjunction of the 10 frontier theorems of LATTICE5. -/
theorem article_LATTICE5 : ((((type_of% @LATTICE5.th1.{u}) ∧ (type_of% @LATTICE5.th2.{u})) ∧
    ((type_of% @LATTICE5.th3.{u}) ∧ ((type_of% @LATTICE5.EqRelLATT_isComplete.{u}) ∧
    (type_of% @LATTICE5.const_isHomomorphism.{u})))) ∧ (((type_of% @LATTICE5.self_isSublattice.{u})
    ∧ (type_of% @LATTICE5.constBottom_isDistanceFunction.{u})) ∧
    ((type_of% @LATTICE5.new_set_nonempty.{u}) ∧ ((type_of% @LATTICE5.lm4.{u}) ∧
    (type_of% @LATTICE5.th44.{u}))))) :=
  (And.intro (And.intro (And.intro @LATTICE5.th1.{u} @LATTICE5.th2.{u}) (And.intro @LATTICE5.th3.{u}
    (And.intro @LATTICE5.EqRelLATT_isComplete.{u} @LATTICE5.const_isHomomorphism.{u}))) (And.intro
    (And.intro @LATTICE5.self_isSublattice.{u} @LATTICE5.constBottom_isDistanceFunction.{u})
    (And.intro @LATTICE5.new_set_nonempty.{u} (And.intro @LATTICE5.lm4.{u} @LATTICE5.th44.{u}))))

/-- Conjunction of the 13 frontier theorems of YELLOW11. -/
theorem article_YELLOW11 : ((((type_of% @YELLOW11.th1.{u}) ∧ ((type_of% @YELLOW11.th6.{u}) ∧
    (type_of% @YELLOW11.th7.{u}))) ∧ ((type_of% @YELLOW11.distributive_isModular.{u}) ∧
    ((type_of% @YELLOW11.th11.{u}) ∧ (type_of% @YELLOW11.th12.{u})))) ∧
    (((type_of% @YELLOW11.intervalSet_isInterval.{u}) ∧
    ((type_of% @YELLOW11.interval_isDirected.{u}) ∧ (type_of% @YELLOW11.th13.{u}))) ∧
    (((type_of% @YELLOW11.subrelstr_interval_isMeetInheriting.{u}) ∧
    (type_of% @YELLOW11.subrelstr_interval_isJoinInheriting.{u})) ∧ ((type_of% @YELLOW11.th14.{u}) ∧
    (type_of% @YELLOW11.exists_finite_nonEmpty_LATTICE.{u}))))) :=
  (And.intro (And.intro (And.intro @YELLOW11.th1.{u} (And.intro @YELLOW11.th6.{u}
    @YELLOW11.th7.{u})) (And.intro @YELLOW11.distributive_isModular.{u} (And.intro
    @YELLOW11.th11.{u} @YELLOW11.th12.{u}))) (And.intro (And.intro
    @YELLOW11.intervalSet_isInterval.{u} (And.intro @YELLOW11.interval_isDirected.{u}
    @YELLOW11.th13.{u})) (And.intro (And.intro @YELLOW11.subrelstr_interval_isMeetInheriting.{u}
    @YELLOW11.subrelstr_interval_isJoinInheriting.{u}) (And.intro @YELLOW11.th14.{u}
    @YELLOW11.exists_finite_nonEmpty_LATTICE.{u}))))

/-- Conjunction of the 24 frontier theorems of YELLOW13. -/
theorem article_YELLOW13 : (((((type_of% @YELLOW13.carrier_isCompactSubset.{u}) ∧
    ((type_of% @YELLOW13.finite_T1_isDiscrete.{u}) ∧ (type_of% @YELLOW13.finite_isCompact.{u}))) ∧
    ((type_of% @YELLOW13.th2.{u}) ∧ ((type_of% @YELLOW13.th3.{u}) ∧ (type_of% @YELLOW13.th4.{u}))))
    ∧ (((type_of% @YELLOW13.th5.{u}) ∧ ((type_of% @YELLOW13.T4_isRegular.{u}) ∧
    (type_of% @YELLOW13.T3_isT2.{u}))) ∧ ((type_of% @YELLOW13.th7.{u}) ∧
    ((type_of% @YELLOW13.th9.{u}) ∧ (type_of% @YELLOW13.th10.{u}))))) ∧
    ((((type_of% @YELLOW13.th14.{u}) ∧ ((type_of% @YELLOW13.th16.{u}) ∧
    (type_of% @YELLOW13.th17.{u}))) ∧ ((type_of% @YELLOW13.def2.{u}) ∧
    ((type_of% @YELLOW13.th20.{u}) ∧ (type_of% @YELLOW13.th22.{u})))) ∧
    (((type_of% @YELLOW13.th24.{u}) ∧ ((type_of% @YELLOW13.th25.{u}) ∧
    (type_of% @YELLOW13.th26.{u}))) ∧ ((type_of% @YELLOW13.th27.{u}) ∧
    ((type_of% @YELLOW13.trivial_reflexive_isTopologicalSemilattice.{u}) ∧
    (type_of% @YELLOW13.th28.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW13.carrier_isCompactSubset.{u} (And.intro
    @YELLOW13.finite_T1_isDiscrete.{u} @YELLOW13.finite_isCompact.{u})) (And.intro @YELLOW13.th2.{u}
    (And.intro @YELLOW13.th3.{u} @YELLOW13.th4.{u}))) (And.intro (And.intro @YELLOW13.th5.{u}
    (And.intro @YELLOW13.T4_isRegular.{u} @YELLOW13.T3_isT2.{u})) (And.intro @YELLOW13.th7.{u}
    (And.intro @YELLOW13.th9.{u} @YELLOW13.th10.{u})))) (And.intro (And.intro (And.intro
    @YELLOW13.th14.{u} (And.intro @YELLOW13.th16.{u} @YELLOW13.th17.{u})) (And.intro
    @YELLOW13.def2.{u} (And.intro @YELLOW13.th20.{u} @YELLOW13.th22.{u}))) (And.intro (And.intro
    @YELLOW13.th24.{u} (And.intro @YELLOW13.th25.{u} @YELLOW13.th26.{u})) (And.intro
    @YELLOW13.th27.{u} (And.intro @YELLOW13.trivial_reflexive_isTopologicalSemilattice.{u}
    @YELLOW13.th28.{u})))))

/-- Conjunction of the 39 frontier theorems of RLTOPSP1. -/
theorem article_RLTOPSP1 : ((((((type_of% @RLTOPSP1.th2.{u}) ∧ (type_of% @RLTOPSP1.th4.{u})) ∧
    ((type_of% @RLTOPSP1.th7.{u}) ∧ (type_of% @RLTOPSP1.th9.{u}))) ∧ (((type_of% @RLTOPSP1.th10.{u})
    ∧ (type_of% @RLTOPSP1.th12.{u})) ∧ ((type_of% @RLTOPSP1.th14.{u}) ∧
    ((type_of% @RLTOPSP1.th15.{u}) ∧ (type_of% @RLTOPSP1.th16.{u}))))) ∧
    ((((type_of% @RLTOPSP1.th18.{u}) ∧ (type_of% @RLTOPSP1.th20.{u})) ∧
    ((type_of% @RLTOPSP1.th21.{u}) ∧ ((type_of% @RLTOPSP1.th22.{u}) ∧
    (type_of% @RLTOPSP1.th23.{u})))) ∧ (((type_of% @RLTOPSP1.th24.{u}) ∧
    (type_of% @RLTOPSP1.th26.{u})) ∧ ((type_of% @RLTOPSP1.th28.{u}) ∧ ((type_of% @RLTOPSP1.th29.{u})
    ∧ (type_of% @RLTOPSP1.th30.{u})))))) ∧ (((((type_of% @RLTOPSP1.linearTopSpace_exists.{u}) ∧
    (type_of% @RLTOPSP1.th38.{u})) ∧ ((type_of% @RLTOPSP1.bounded_exists.{u}) ∧
    ((type_of% @RLTOPSP1.th42.{u}) ∧ (type_of% @RLTOPSP1.th43.{u})))) ∧
    (((type_of% @RLTOPSP1.th45.{u}) ∧ (type_of% @RLTOPSP1.th53.{u})) ∧
    ((type_of% @RLTOPSP1.setSmul_isBounded.{u}) ∧ ((type_of% @RLTOPSP1.t2_of_t1.{u}) ∧
    (type_of% @RLTOPSP1.th60.{u}))))) ∧ ((((type_of% @RLTOPSP1.th61.{u}) ∧
    (type_of% @RLTOPSP1.cl_isConvex.{u})) ∧ ((type_of% @RLTOPSP1.int_isConvex.{u}) ∧
    ((type_of% @RLTOPSP1.cl_isCircled.{u}) ∧ (type_of% @RLTOPSP1.th63.{u})))) ∧
    (((type_of% @RLTOPSP1.cl_isBounded.{u}) ∧ (type_of% @RLTOPSP1.th66.{u})) ∧
    ((type_of% @RLTOPSP1.th67.{u}) ∧ ((type_of% @RLTOPSP1.th69.{u}) ∧
    (type_of% @RLTOPSP1.th71.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RLTOPSP1.th2.{u} @RLTOPSP1.th4.{u})
    (And.intro @RLTOPSP1.th7.{u} @RLTOPSP1.th9.{u})) (And.intro (And.intro @RLTOPSP1.th10.{u}
    @RLTOPSP1.th12.{u}) (And.intro @RLTOPSP1.th14.{u} (And.intro @RLTOPSP1.th15.{u}
    @RLTOPSP1.th16.{u})))) (And.intro (And.intro (And.intro @RLTOPSP1.th18.{u} @RLTOPSP1.th20.{u})
    (And.intro @RLTOPSP1.th21.{u} (And.intro @RLTOPSP1.th22.{u} @RLTOPSP1.th23.{u}))) (And.intro
    (And.intro @RLTOPSP1.th24.{u} @RLTOPSP1.th26.{u}) (And.intro @RLTOPSP1.th28.{u} (And.intro
    @RLTOPSP1.th29.{u} @RLTOPSP1.th30.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @RLTOPSP1.linearTopSpace_exists.{u} @RLTOPSP1.th38.{u}) (And.intro @RLTOPSP1.bounded_exists.{u}
    (And.intro @RLTOPSP1.th42.{u} @RLTOPSP1.th43.{u}))) (And.intro (And.intro @RLTOPSP1.th45.{u}
    @RLTOPSP1.th53.{u}) (And.intro @RLTOPSP1.setSmul_isBounded.{u} (And.intro @RLTOPSP1.t2_of_t1.{u}
    @RLTOPSP1.th60.{u})))) (And.intro (And.intro (And.intro @RLTOPSP1.th61.{u}
    @RLTOPSP1.cl_isConvex.{u}) (And.intro @RLTOPSP1.int_isConvex.{u} (And.intro
    @RLTOPSP1.cl_isCircled.{u} @RLTOPSP1.th63.{u}))) (And.intro (And.intro
    @RLTOPSP1.cl_isBounded.{u} @RLTOPSP1.th66.{u}) (And.intro @RLTOPSP1.th67.{u} (And.intro
    @RLTOPSP1.th69.{u} @RLTOPSP1.th71.{u}))))))

/-- Conjunction of the 6 frontier theorems of RSSPACE. -/
theorem article_RSSPACE : (((type_of% @RSSPACE.th1.{u}) ∧ ((type_of% @RSSPACE.th17.{u}) ∧
    (type_of% @RSSPACE.th13.{u}))) ∧ ((type_of% @RSSPACE.th14.{u, v, w, x, y}) ∧
    ((type_of% @RSSPACE.th15.{u}) ∧ (type_of% @RSSPACE.l2_Space_isRealLinearSpace.{u})))) :=
  (And.intro (And.intro @RSSPACE.th1.{u} (And.intro @RSSPACE.th17.{u} @RSSPACE.th13.{u})) (And.intro
    @RSSPACE.th14.{u, v, w, x, y} (And.intro @RSSPACE.th15.{u}
    @RSSPACE.l2_Space_isRealLinearSpace.{u})))

/-- Conjunction of the 32 frontier theorems of EUCLID. -/
theorem article_EUCLID : ((((((type_of% @EUCLID.REALn_isFinSequenceSetOf.{u}) ∧
    (type_of% @EUCLID.mem_REALn_len.{u})) ∧ ((type_of% @EUCLID.REALn_finSequence_membered.{u}) ∧
    (type_of% @EUCLID.def3.{u}))) ∧ (((type_of% @EUCLID.fabs_mem_REALn.{u}) ∧
    (type_of% @EUCLID.th4.{u})) ∧ ((type_of% @EUCLID.th5.{u}) ∧ (type_of% @EUCLID.th6.{u})))) ∧
    ((((type_of% @EUCLID.th15.{u}) ∧ (type_of% @EUCLID.norm_sub_self.{u})) ∧
    ((type_of% @EUCLID.def8_rls.{u}) ∧ (type_of% @EUCLID.th25.{u}))) ∧ (((type_of% @EUCLID.th66.{u})
    ∧ (type_of% @EUCLID.th67.{u})) ∧ ((type_of% @EUCLID.th71.{u}) ∧ (type_of% @EUCLID.th28.{u})))))
    ∧ (((((type_of% @EUCLID.th31.{u}) ∧ (type_of% @EUCLID.th37.{u})) ∧ ((type_of% @EUCLID.th41.{u})
    ∧ (type_of% @EUCLID.th43.{u}))) ∧ (((type_of% @EUCLID.th44.{u}) ∧ (type_of% @EUCLID.th45.{u})) ∧
    ((type_of% @EUCLID.th46.{u}) ∧ (type_of% @EUCLID.th47.{u})))) ∧ ((((type_of% @EUCLID.th48.{u}) ∧
    (type_of% @EUCLID.th54.{u})) ∧ ((type_of% @EUCLID.th60.{u}) ∧
    (type_of% @EUCLID.oneREAL_mem_TOP_REAL.{u}))) ∧ (((type_of% @EUCLID.th72.{u}) ∧
    (type_of% @EUCLID.th75.{u})) ∧ ((type_of% @EUCLID.th76.{u}) ∧ (type_of% @EUCLID.th77.{u}))))))
    :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @EUCLID.REALn_isFinSequenceSetOf.{u}
    @EUCLID.mem_REALn_len.{u}) (And.intro @EUCLID.REALn_finSequence_membered.{u} @EUCLID.def3.{u}))
    (And.intro (And.intro @EUCLID.fabs_mem_REALn.{u} @EUCLID.th4.{u}) (And.intro @EUCLID.th5.{u}
    @EUCLID.th6.{u}))) (And.intro (And.intro (And.intro @EUCLID.th15.{u} @EUCLID.norm_sub_self.{u})
    (And.intro @EUCLID.def8_rls.{u} @EUCLID.th25.{u})) (And.intro (And.intro @EUCLID.th66.{u}
    @EUCLID.th67.{u}) (And.intro @EUCLID.th71.{u} @EUCLID.th28.{u})))) (And.intro (And.intro
    (And.intro (And.intro @EUCLID.th31.{u} @EUCLID.th37.{u}) (And.intro @EUCLID.th41.{u}
    @EUCLID.th43.{u})) (And.intro (And.intro @EUCLID.th44.{u} @EUCLID.th45.{u}) (And.intro
    @EUCLID.th46.{u} @EUCLID.th47.{u}))) (And.intro (And.intro (And.intro @EUCLID.th48.{u}
    @EUCLID.th54.{u}) (And.intro @EUCLID.th60.{u} @EUCLID.oneREAL_mem_TOP_REAL.{u})) (And.intro
    (And.intro @EUCLID.th72.{u} @EUCLID.th75.{u}) (And.intro @EUCLID.th76.{u} @EUCLID.th77.{u})))))

/-- Conjunction of the 23 frontier theorems of TOPREAL1. -/
theorem article_TOPREAL1 : (((((type_of% @TOPREAL1.sch_FraenkelAlt.{u}) ∧
    (type_of% @TOPREAL1.th7.{u})) ∧ ((type_of% @TOPREAL1.lm2.{u}) ∧
    ((type_of% @TOPREAL1.TOP_REAL_carrier_functional.{u}) ∧ (type_of% @TOPREAL1.th12.{u})))) ∧
    (((type_of% @TOPREAL1.th14.{u}) ∧ ((type_of% @TOPREAL1.beingSPArc_nonempty.{u}) ∧
    (type_of% @TOPREAL1.th27.{u}))) ∧ ((type_of% @TOPREAL1.th29.{u}) ∧
    ((type_of% @TOPREAL1.sch_TRSubsetEx.{u}) ∧ (type_of% @TOPREAL1.sch_TRSubsetUniq.{u}))))) ∧
    ((((type_of% @TOPREAL1.th30.{u}) ∧ ((type_of% @TOPREAL1.th31.{u}) ∧
    (type_of% @TOPREAL1.th32.{u}))) ∧ ((type_of% @TOPREAL1.th33.{u}) ∧
    ((type_of% @TOPREAL1.th34.{u}) ∧ (type_of% @TOPREAL1.th35.{u})))) ∧
    (((type_of% @TOPREAL1.th36.{u}) ∧ ((type_of% @TOPREAL1.th37.{u}) ∧
    (type_of% @TOPREAL1.north_halfline_nonempty.{u}))) ∧
    ((type_of% @TOPREAL1.east_halfline_nonempty.{u}) ∧
    ((type_of% @TOPREAL1.south_halfline_nonempty.{u}) ∧
    (type_of% @TOPREAL1.west_halfline_nonempty.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TOPREAL1.sch_FraenkelAlt.{u} @TOPREAL1.th7.{u})
    (And.intro @TOPREAL1.lm2.{u} (And.intro @TOPREAL1.TOP_REAL_carrier_functional.{u}
    @TOPREAL1.th12.{u}))) (And.intro (And.intro @TOPREAL1.th14.{u} (And.intro
    @TOPREAL1.beingSPArc_nonempty.{u} @TOPREAL1.th27.{u})) (And.intro @TOPREAL1.th29.{u} (And.intro
    @TOPREAL1.sch_TRSubsetEx.{u} @TOPREAL1.sch_TRSubsetUniq.{u})))) (And.intro (And.intro (And.intro
    @TOPREAL1.th30.{u} (And.intro @TOPREAL1.th31.{u} @TOPREAL1.th32.{u})) (And.intro
    @TOPREAL1.th33.{u} (And.intro @TOPREAL1.th34.{u} @TOPREAL1.th35.{u}))) (And.intro (And.intro
    @TOPREAL1.th36.{u} (And.intro @TOPREAL1.th37.{u} @TOPREAL1.north_halfline_nonempty.{u}))
    (And.intro @TOPREAL1.east_halfline_nonempty.{u} (And.intro @TOPREAL1.south_halfline_nonempty.{u}
    @TOPREAL1.west_halfline_nonempty.{u})))))

/-- Conjunction of the 8 frontier theorems of TOPREAL3. -/
theorem article_TOPREAL3 : ((((type_of% @TOPREAL3.th1.{u}) ∧ (type_of% @TOPREAL3.th2.{u})) ∧
    ((type_of% @TOPREAL3.th3.{u}) ∧ (type_of% @TOPREAL3.th4.{u}))) ∧ (((type_of% @TOPREAL3.th5.{u})
    ∧ (type_of% @TOPREAL3.th15.{u})) ∧ ((type_of% @TOPREAL3.th22.{u}) ∧
    (type_of% @TOPREAL3.th46.{u})))) :=
  (And.intro (And.intro (And.intro @TOPREAL3.th1.{u} @TOPREAL3.th2.{u}) (And.intro @TOPREAL3.th3.{u}
    @TOPREAL3.th4.{u})) (And.intro (And.intro @TOPREAL3.th5.{u} @TOPREAL3.th15.{u}) (And.intro
    @TOPREAL3.th22.{u} @TOPREAL3.th46.{u})))

/-- Conjunction of the 2 frontier theorems of TOPREAL2. -/
theorem article_TOPREAL2 : ((type_of% @TOPREAL2.being_simple_closed_curve_exists.{u}) ∧
    (type_of% @TOPREAL2.being_simple_closed_curve_nonempty_compact.{u})) :=
  (And.intro @TOPREAL2.being_simple_closed_curve_exists.{u}
    @TOPREAL2.being_simple_closed_curve_nonempty_compact.{u})

/-- Conjunction of the 4 frontier theorems of TOPREAL4. -/
theorem article_TOPREAL4 : (((type_of% @TOPREAL4.th4.{u}) ∧ (type_of% @TOPREAL4.th5.{u})) ∧
    ((type_of% @TOPREAL4.th28.{u}) ∧ (type_of% @TOPREAL4.th29.{u}))) :=
  (And.intro (And.intro @TOPREAL4.th4.{u} @TOPREAL4.th5.{u}) (And.intro @TOPREAL4.th28.{u}
    @TOPREAL4.th29.{u}))

/-- Conjunction of the 21 frontier theorems of GOBOARD1. -/
theorem article_GOBOARD1 : (((((type_of% @GOBOARD1.th1.{u}) ∧ (type_of% @GOBOARD1.th2.{u})) ∧
    ((type_of% @GOBOARD1.goBoard_exists.{u}) ∧ ((type_of% @GOBOARD1.th6.{u}) ∧
    (type_of% @GOBOARD1.th7.{u})))) ∧ (((type_of% @GOBOARD1.th17.{u}) ∧
    (type_of% @GOBOARD1.th18.{u})) ∧ ((type_of% @GOBOARD1.th19.{u}) ∧ ((type_of% @GOBOARD1.th20.{u})
    ∧ (type_of% @GOBOARD1.th21.{u}))))) ∧ ((((type_of% @GOBOARD1.lm2.{u}) ∧
    (type_of% @GOBOARD1.th23.{u})) ∧ ((type_of% @GOBOARD1.th24.{u}) ∧ ((type_of% @GOBOARD1.th28.{u})
    ∧ (type_of% @GOBOARD1.th29.{u})))) ∧ (((type_of% @GOBOARD1.th32.{u}) ∧
    ((type_of% @GOBOARD1.th33.{u}) ∧ (type_of% @GOBOARD1.th34.{u}))) ∧
    ((type_of% @GOBOARD1.th35.{u}) ∧ ((type_of% @GOBOARD1.th36.{u}) ∧
    (type_of% @GOBOARD1.th37.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @GOBOARD1.th1.{u} @GOBOARD1.th2.{u}) (And.intro
    @GOBOARD1.goBoard_exists.{u} (And.intro @GOBOARD1.th6.{u} @GOBOARD1.th7.{u}))) (And.intro
    (And.intro @GOBOARD1.th17.{u} @GOBOARD1.th18.{u}) (And.intro @GOBOARD1.th19.{u} (And.intro
    @GOBOARD1.th20.{u} @GOBOARD1.th21.{u})))) (And.intro (And.intro (And.intro @GOBOARD1.lm2.{u}
    @GOBOARD1.th23.{u}) (And.intro @GOBOARD1.th24.{u} (And.intro @GOBOARD1.th28.{u}
    @GOBOARD1.th29.{u}))) (And.intro (And.intro @GOBOARD1.th32.{u} (And.intro @GOBOARD1.th33.{u}
    @GOBOARD1.th34.{u})) (And.intro @GOBOARD1.th35.{u} (And.intro @GOBOARD1.th36.{u}
    @GOBOARD1.th37.{u})))))

/-- Conjunction of the 16 frontier theorems of GOBOARD2. -/
theorem article_GOBOARD2 : (((((type_of% @GOBOARD2.th1.{u}) ∧ (type_of% @GOBOARD2.th2.{u})) ∧
    ((type_of% @GOBOARD2.th3.{u}) ∧ (type_of% @GOBOARD2.th4.{u}))) ∧ (((type_of% @GOBOARD2.th5.{u})
    ∧ (type_of% @GOBOARD2.th6.{u})) ∧ ((type_of% @GOBOARD2.th7.{u}) ∧
    (type_of% @GOBOARD2.th8.{u})))) ∧ ((((type_of% @GOBOARD2.X_axis_nonempty.{u}) ∧
    (type_of% @GOBOARD2.Y_axis_nonempty.{u})) ∧ ((type_of% @GOBOARD2.th12.{u}) ∧
    (type_of% @GOBOARD2.th13.{u}))) ∧ (((type_of% @GOBOARD2.th15.{u}) ∧
    (type_of% @GOBOARD2.th16.{u})) ∧ ((type_of% @GOBOARD2.th17.{u}) ∧
    (type_of% @GOBOARD2.th18.{u}))))) :=
  (And.intro (And.intro (And.intro (And.intro @GOBOARD2.th1.{u} @GOBOARD2.th2.{u}) (And.intro
    @GOBOARD2.th3.{u} @GOBOARD2.th4.{u})) (And.intro (And.intro @GOBOARD2.th5.{u} @GOBOARD2.th6.{u})
    (And.intro @GOBOARD2.th7.{u} @GOBOARD2.th8.{u}))) (And.intro (And.intro (And.intro
    @GOBOARD2.X_axis_nonempty.{u} @GOBOARD2.Y_axis_nonempty.{u}) (And.intro @GOBOARD2.th12.{u}
    @GOBOARD2.th13.{u})) (And.intro (And.intro @GOBOARD2.th15.{u} @GOBOARD2.th16.{u}) (And.intro
    @GOBOARD2.th17.{u} @GOBOARD2.th18.{u}))))

/-- Conjunction of the 25 frontier theorems of SPPOL_1. -/
theorem article_SPPOL_1 : (((((type_of% @SPPOL_1.th1.{u}) ∧ ((type_of% @SPPOL_1.th2.{u}) ∧
    (type_of% @SPPOL_1.sch_FinSeqFam9.{u}))) ∧ ((type_of% @SPPOL_1.th4.{u}) ∧
    ((type_of% @SPPOL_1.th8.{u}) ∧ (type_of% @SPPOL_1.th9.{u})))) ∧ (((type_of% @SPPOL_1.th10.{u}) ∧
    ((type_of% @SPPOL_1.th12.{u}) ∧ (type_of% @SPPOL_1.th13.{u}))) ∧ ((type_of% @SPPOL_1.th6.{u}) ∧
    ((type_of% @SPPOL_1.nonTrivial_horizontal_nonVertical.{u}) ∧ (type_of% @SPPOL_1.th40.{u}))))) ∧
    ((((type_of% @SPPOL_1.th41.{u}) ∧ ((type_of% @SPPOL_1.th17.{u}) ∧ (type_of% @SPPOL_1.th18.{u})))
    ∧ ((type_of% @SPPOL_1.th19.{u}) ∧ ((type_of% @SPPOL_1.th21.{u}) ∧
    (type_of% @SPPOL_1.th22.{u})))) ∧ (((type_of% @SPPOL_1.th24.{u}) ∧
    ((type_of% @SPPOL_1.compact_nonempty_horizontal_exists.{u}) ∧ (type_of% @SPPOL_1.th29.{u}))) ∧
    (((type_of% @SPPOL_1.th30.{u}) ∧ (type_of% @SPPOL_1.th31.{u})) ∧ ((type_of% @SPPOL_1.th36.{u}) ∧
    (type_of% @SPPOL_1.th38.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @SPPOL_1.th1.{u} (And.intro @SPPOL_1.th2.{u}
    @SPPOL_1.sch_FinSeqFam9.{u})) (And.intro @SPPOL_1.th4.{u} (And.intro @SPPOL_1.th8.{u}
    @SPPOL_1.th9.{u}))) (And.intro (And.intro @SPPOL_1.th10.{u} (And.intro @SPPOL_1.th12.{u}
    @SPPOL_1.th13.{u})) (And.intro @SPPOL_1.th6.{u} (And.intro
    @SPPOL_1.nonTrivial_horizontal_nonVertical.{u} @SPPOL_1.th40.{u})))) (And.intro (And.intro
    (And.intro @SPPOL_1.th41.{u} (And.intro @SPPOL_1.th17.{u} @SPPOL_1.th18.{u})) (And.intro
    @SPPOL_1.th19.{u} (And.intro @SPPOL_1.th21.{u} @SPPOL_1.th22.{u}))) (And.intro (And.intro
    @SPPOL_1.th24.{u} (And.intro @SPPOL_1.compact_nonempty_horizontal_exists.{u} @SPPOL_1.th29.{u}))
    (And.intro (And.intro @SPPOL_1.th30.{u} @SPPOL_1.th31.{u}) (And.intro @SPPOL_1.th36.{u}
    @SPPOL_1.th38.{u})))))

/-- Conjunction of the 27 frontier theorems of SPPOL_2. -/
theorem article_SPPOL_2 : (((((type_of% @SPPOL_2.th5.{u}) ∧ ((type_of% @SPPOL_2.th14.{u}) ∧
    (type_of% @SPPOL_2.th16.{u}))) ∧ ((type_of% @SPPOL_2.th18.{u}) ∧
    ((type_of% @SPPOL_2.being_SSeq_of_attrs.{u}) ∧
    (type_of% @SPPOL_2.oneToOne_unfolded_snc_special_nontrivial_exists.{u})))) ∧
    (((type_of% @SPPOL_2.cut_isUnfolded.{u}) ∧ ((type_of% @SPPOL_2.drop_isUnfolded.{u}) ∧
    (type_of% @SPPOL_2.cutBefore_isUnfolded.{u}))) ∧ (((type_of% @SPPOL_2.cut_isSNC.{u}) ∧
    (type_of% @SPPOL_2.drop_isSNC.{u})) ∧ ((type_of% @SPPOL_2.cutBefore_isSNC.{u}) ∧
    (type_of% @SPPOL_2.empty_isSpecial.{u}))))) ∧ ((((type_of% @SPPOL_2.cut_isSpecial.{u}) ∧
    ((type_of% @SPPOL_2.drop_isSpecial.{u}) ∧ (type_of% @SPPOL_2.cutBefore_isSpecial.{u}))) ∧
    (((type_of% @SPPOL_2.being_SPArc_exists.{u}) ∧ (type_of% @SPPOL_2.th49.{u})) ∧
    ((type_of% @SPPOL_2.rect_subset.{u}) ∧ (type_of% @SPPOL_2.rect_nonempty.{u})))) ∧
    (((type_of% @SPPOL_2.rect_isCompact.{u}) ∧ ((type_of% @SPPOL_2.th54.{u}) ∧
    (type_of% @SPPOL_2.special_polygonal_exists.{u}))) ∧
    (((type_of% @SPPOL_2.special_polygonal_nonempty.{u}) ∧
    (type_of% @SPPOL_2.special_polygonal_nontrivial.{u})) ∧
    ((type_of% @SPPOL_2.Special_polygon_in_R2_isCompact.{u}) ∧ (type_of% @SPPOL_2.th59.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @SPPOL_2.th5.{u} (And.intro @SPPOL_2.th14.{u}
    @SPPOL_2.th16.{u})) (And.intro @SPPOL_2.th18.{u} (And.intro @SPPOL_2.being_SSeq_of_attrs.{u}
    @SPPOL_2.oneToOne_unfolded_snc_special_nontrivial_exists.{u}))) (And.intro (And.intro
    @SPPOL_2.cut_isUnfolded.{u} (And.intro @SPPOL_2.drop_isUnfolded.{u}
    @SPPOL_2.cutBefore_isUnfolded.{u})) (And.intro (And.intro @SPPOL_2.cut_isSNC.{u}
    @SPPOL_2.drop_isSNC.{u}) (And.intro @SPPOL_2.cutBefore_isSNC.{u}
    @SPPOL_2.empty_isSpecial.{u})))) (And.intro (And.intro (And.intro @SPPOL_2.cut_isSpecial.{u}
    (And.intro @SPPOL_2.drop_isSpecial.{u} @SPPOL_2.cutBefore_isSpecial.{u})) (And.intro (And.intro
    @SPPOL_2.being_SPArc_exists.{u} @SPPOL_2.th49.{u}) (And.intro @SPPOL_2.rect_subset.{u}
    @SPPOL_2.rect_nonempty.{u}))) (And.intro (And.intro @SPPOL_2.rect_isCompact.{u} (And.intro
    @SPPOL_2.th54.{u} @SPPOL_2.special_polygonal_exists.{u})) (And.intro (And.intro
    @SPPOL_2.special_polygonal_nonempty.{u} @SPPOL_2.special_polygonal_nontrivial.{u}) (And.intro
    @SPPOL_2.Special_polygon_in_R2_isCompact.{u} @SPPOL_2.th59.{u})))))

/-- Conjunction of the 3 frontier theorems of GOBOARD5. -/
theorem article_GOBOARD5 : ((type_of% @GOBOARD5.cell_subset.{u}) ∧ ((type_of% @GOBOARD5.th31.{u}) ∧
    (type_of% @GOBOARD5.exists_special_circular_standard.{u}))) :=
  (And.intro @GOBOARD5.cell_subset.{u} (And.intro @GOBOARD5.th31.{u}
    @GOBOARD5.exists_special_circular_standard.{u}))

/-- Conjunction of the 37 frontier theorems of GOBOARD6. -/
theorem article_GOBOARD6 : ((((((type_of% @GOBOARD6.th2.{u}) ∧ (type_of% @GOBOARD6.th3.{u})) ∧
    ((type_of% @GOBOARD6.lm5.{u}) ∧ (type_of% @GOBOARD6.lm6.{u}))) ∧ (((type_of% @GOBOARD6.th27.{u})
    ∧ (type_of% @GOBOARD6.th28.{u})) ∧ ((type_of% @GOBOARD6.th29.{u}) ∧
    ((type_of% @GOBOARD6.th30.{u}) ∧ (type_of% @GOBOARD6.th64.{u}))))) ∧
    ((((type_of% @GOBOARD6.th65.{u}) ∧ (type_of% @GOBOARD6.th66.{u})) ∧
    ((type_of% @GOBOARD6.th67.{u}) ∧ (type_of% @GOBOARD6.th68.{u}))) ∧
    (((type_of% @GOBOARD6.th69.{u}) ∧ (type_of% @GOBOARD6.th70.{u})) ∧
    ((type_of% @GOBOARD6.th71.{u}) ∧ ((type_of% @GOBOARD6.th72.{u}) ∧
    (type_of% @GOBOARD6.th73.{u})))))) ∧ (((((type_of% @GOBOARD6.th74.{u}) ∧
    (type_of% @GOBOARD6.th75.{u})) ∧ ((type_of% @GOBOARD6.th76.{u}) ∧
    (type_of% @GOBOARD6.th77.{u}))) ∧ (((type_of% @GOBOARD6.th78.{u}) ∧
    (type_of% @GOBOARD6.th79.{u})) ∧ ((type_of% @GOBOARD6.th80.{u}) ∧ ((type_of% @GOBOARD6.th81.{u})
    ∧ (type_of% @GOBOARD6.th82.{u}))))) ∧ ((((type_of% @GOBOARD6.th83.{u}) ∧
    (type_of% @GOBOARD6.th84.{u})) ∧ ((type_of% @GOBOARD6.th85.{u}) ∧ ((type_of% @GOBOARD6.th86.{u})
    ∧ (type_of% @GOBOARD6.th87.{u})))) ∧ (((type_of% @GOBOARD6.th88.{u}) ∧
    (type_of% @GOBOARD6.th89.{u})) ∧ ((type_of% @GOBOARD6.th90.{u}) ∧ ((type_of% @GOBOARD6.th91.{u})
    ∧ (type_of% @GOBOARD6.th93.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @GOBOARD6.th2.{u} @GOBOARD6.th3.{u})
    (And.intro @GOBOARD6.lm5.{u} @GOBOARD6.lm6.{u})) (And.intro (And.intro @GOBOARD6.th27.{u}
    @GOBOARD6.th28.{u}) (And.intro @GOBOARD6.th29.{u} (And.intro @GOBOARD6.th30.{u}
    @GOBOARD6.th64.{u})))) (And.intro (And.intro (And.intro @GOBOARD6.th65.{u} @GOBOARD6.th66.{u})
    (And.intro @GOBOARD6.th67.{u} @GOBOARD6.th68.{u})) (And.intro (And.intro @GOBOARD6.th69.{u}
    @GOBOARD6.th70.{u}) (And.intro @GOBOARD6.th71.{u} (And.intro @GOBOARD6.th72.{u}
    @GOBOARD6.th73.{u}))))) (And.intro (And.intro (And.intro (And.intro @GOBOARD6.th74.{u}
    @GOBOARD6.th75.{u}) (And.intro @GOBOARD6.th76.{u} @GOBOARD6.th77.{u})) (And.intro (And.intro
    @GOBOARD6.th78.{u} @GOBOARD6.th79.{u}) (And.intro @GOBOARD6.th80.{u} (And.intro
    @GOBOARD6.th81.{u} @GOBOARD6.th82.{u})))) (And.intro (And.intro (And.intro @GOBOARD6.th83.{u}
    @GOBOARD6.th84.{u}) (And.intro @GOBOARD6.th85.{u} (And.intro @GOBOARD6.th86.{u}
    @GOBOARD6.th87.{u}))) (And.intro (And.intro @GOBOARD6.th88.{u} @GOBOARD6.th89.{u}) (And.intro
    @GOBOARD6.th90.{u} (And.intro @GOBOARD6.th91.{u} @GOBOARD6.th93.{u}))))))

/-- Conjunction of the 27 frontier theorems of MOD_2. -/
theorem article_MOD_2 : (((((type_of% @MOD_2.th1.{u}) ∧ ((type_of% @MOD_2.th3.{u}) ∧
    (type_of% @MOD_2.exists_LModMorphism.{u}))) ∧ ((type_of% @MOD_2.th4.{u}) ∧
    ((type_of% @MOD_2.exists_MorphismOf.{u}) ∧ (type_of% @MOD_2.th5.{u})))) ∧
    (((type_of% @MOD_2.th6.{u}) ∧ ((type_of% @MOD_2.ID_isMorphismOf.{u}) ∧
    (type_of% @MOD_2.th8.{u}))) ∧ (((type_of% @MOD_2.th9.{u}) ∧ (type_of% @MOD_2.th10.{u})) ∧
    ((type_of% @MOD_2.th11.{u}) ∧ (type_of% @MOD_2.th12.{u}))))) ∧ ((((type_of% @MOD_2.th13.{u}) ∧
    ((type_of% @MOD_2.th14.{u}) ∧ (type_of% @MOD_2.th15.{u}))) ∧ (((type_of% @MOD_2.th16.{u}) ∧
    (type_of% @MOD_2.th17.{u})) ∧ ((type_of% @MOD_2.th18.{u}) ∧ (type_of% @MOD_2.lm2.{u})))) ∧
    (((type_of% @MOD_2.lm3.{u}) ∧ ((type_of% @MOD_2.lm4.{u}) ∧ (type_of% @MOD_2.compl3_isUnOp.{u})))
    ∧ (((type_of% @MOD_2.compl3_apply.{u}) ∧ (type_of% @MOD_2.th22.{u})) ∧
    ((type_of% @MOD_2.Z_3_isFanoianField.{u}) ∧ (type_of% @MOD_2.th29.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MOD_2.th1.{u} (And.intro @MOD_2.th3.{u}
    @MOD_2.exists_LModMorphism.{u})) (And.intro @MOD_2.th4.{u} (And.intro
    @MOD_2.exists_MorphismOf.{u} @MOD_2.th5.{u}))) (And.intro (And.intro @MOD_2.th6.{u} (And.intro
    @MOD_2.ID_isMorphismOf.{u} @MOD_2.th8.{u})) (And.intro (And.intro @MOD_2.th9.{u}
    @MOD_2.th10.{u}) (And.intro @MOD_2.th11.{u} @MOD_2.th12.{u})))) (And.intro (And.intro (And.intro
    @MOD_2.th13.{u} (And.intro @MOD_2.th14.{u} @MOD_2.th15.{u})) (And.intro (And.intro
    @MOD_2.th16.{u} @MOD_2.th17.{u}) (And.intro @MOD_2.th18.{u} @MOD_2.lm2.{u}))) (And.intro
    (And.intro @MOD_2.lm3.{u} (And.intro @MOD_2.lm4.{u} @MOD_2.compl3_isUnOp.{u})) (And.intro
    (And.intro @MOD_2.compl3_apply.{u} @MOD_2.th22.{u}) (And.intro @MOD_2.Z_3_isFanoianField.{u}
    @MOD_2.th29.{u})))))

/-- Conjunction of the 12 frontier theorems of VECTSP_8. -/
theorem article_VECTSP_8 : ((((type_of% @VECTSP_8.exists_nonempty_SubVSFamily.{u}) ∧
    ((type_of% @VECTSP_8.carrElem_spec.{u}) ∧ (type_of% @VECTSP_8.carr_isFunctionOf.{u}))) ∧
    ((type_of% @VECTSP_8.th1.{u}) ∧ ((type_of% @VECTSP_8.th2.{u}) ∧ (type_of% @VECTSP_8.th3.{u}))))
    ∧ (((type_of% @VECTSP_8.th4.{u}) ∧ ((type_of% @VECTSP_8.th5.{u}) ∧
    (type_of% @VECTSP_8.th9.{u}))) ∧ ((type_of% @VECTSP_8.th13.{u}) ∧ ((type_of% @VECTSP_8.th14.{u})
    ∧ (type_of% @VECTSP_8.th15.{u}))))) :=
  (And.intro (And.intro (And.intro @VECTSP_8.exists_nonempty_SubVSFamily.{u} (And.intro
    @VECTSP_8.carrElem_spec.{u} @VECTSP_8.carr_isFunctionOf.{u})) (And.intro @VECTSP_8.th1.{u}
    (And.intro @VECTSP_8.th2.{u} @VECTSP_8.th3.{u}))) (And.intro (And.intro @VECTSP_8.th4.{u}
    (And.intro @VECTSP_8.th5.{u} @VECTSP_8.th9.{u})) (And.intro @VECTSP_8.th13.{u} (And.intro
    @VECTSP_8.th14.{u} @VECTSP_8.th15.{u}))))

/-- Conjunction of the 9 frontier theorems of MSUALG_7. -/
theorem article_MSUALG_7 : ((((type_of% @MSUALG_7.th3.{u}) ∧ (type_of% @MSUALG_7.th4.{u})) ∧
    ((type_of% @MSUALG_7.exists_complete_SubLattice.{u}) ∧
    (type_of% @MSUALG_7.meetInheriting_isComplete.{u}))) ∧
    (((type_of% @MSUALG_7.joinInheriting_isComplete.{u}) ∧ (type_of% @MSUALG_7.th18.{u})) ∧
    ((type_of% @MSUALG_7.th19.{u}) ∧ ((type_of% @MSUALG_7.th22.{u}) ∧
    (type_of% @MSUALG_7.th24.{u}))))) :=
  (And.intro (And.intro (And.intro @MSUALG_7.th3.{u} @MSUALG_7.th4.{u}) (And.intro
    @MSUALG_7.exists_complete_SubLattice.{u} @MSUALG_7.meetInheriting_isComplete.{u})) (And.intro
    (And.intro @MSUALG_7.joinInheriting_isComplete.{u} @MSUALG_7.th18.{u}) (And.intro
    @MSUALG_7.th19.{u} (And.intro @MSUALG_7.th22.{u} @MSUALG_7.th24.{u}))))

/-- Conjunction of the 12 frontier theorems of BORSUK_3. -/
theorem article_BORSUK_3 : ((((type_of% @BORSUK_3.th1.{u}) ∧ ((type_of% @BORSUK_3.lm1.{u}) ∧
    (type_of% @BORSUK_3.th3.{u}))) ∧ ((type_of% @BORSUK_3.restrictTop_empty_isEmpty.{u}) ∧
    ((type_of% @BORSUK_3.empty_isCompact.{u}) ∧ (type_of% @BORSUK_3.th10.{u})))) ∧
    (((type_of% @BORSUK_3.th12.{u}) ∧ ((type_of% @BORSUK_3.th13.{u}) ∧
    (type_of% @BORSUK_3.prodTop_singleton_isCompact.{u}))) ∧ ((type_of% @BORSUK_3.th17.{u}) ∧
    ((type_of% @BORSUK_3.exists_empty_subset.{u}) ∧ (type_of% @BORSUK_3.th23.{u}))))) :=
  (And.intro (And.intro (And.intro @BORSUK_3.th1.{u} (And.intro @BORSUK_3.lm1.{u}
    @BORSUK_3.th3.{u})) (And.intro @BORSUK_3.restrictTop_empty_isEmpty.{u} (And.intro
    @BORSUK_3.empty_isCompact.{u} @BORSUK_3.th10.{u}))) (And.intro (And.intro @BORSUK_3.th12.{u}
    (And.intro @BORSUK_3.th13.{u} @BORSUK_3.prodTop_singleton_isCompact.{u})) (And.intro
    @BORSUK_3.th17.{u} (And.intro @BORSUK_3.exists_empty_subset.{u} @BORSUK_3.th23.{u}))))

/-- Conjunction of the 26 frontier theorems of ISOCAT_1. -/
theorem article_ISOCAT_1 : (((((type_of% @ISOCAT_1.th4.{u}) ∧ ((type_of% @ISOCAT_1.th11.{u}) ∧
    (type_of% @ISOCAT_1.th12.{u}))) ∧ ((type_of% @ISOCAT_1.areIsomorphicCat_refl.{u}) ∧
    ((type_of% @ISOCAT_1.areIsomorphicCat_symm.{u}) ∧ (type_of% @ISOCAT_1.th15.{u})))) ∧
    (((type_of% @ISOCAT_1.th16.{u}) ∧ ((type_of% @ISOCAT_1.th17.{u}) ∧
    (type_of% @ISOCAT_1.th18.{u}))) ∧ (((type_of% @ISOCAT_1.th19.{u}) ∧
    (type_of% @ISOCAT_1.th22.{u})) ∧ ((type_of% @ISOCAT_1.th25.{u}) ∧
    (type_of% @ISOCAT_1.th37.{u}))))) ∧ ((((type_of% @ISOCAT_1.th38.{u}) ∧
    ((type_of% @ISOCAT_1.th39.{u}) ∧ (type_of% @ISOCAT_1.th40.{u}))) ∧
    ((type_of% @ISOCAT_1.th41.{u}) ∧ ((type_of% @ISOCAT_1.th42.{u}) ∧
    (type_of% @ISOCAT_1.areEquivalentCat_refl.{u})))) ∧
    (((type_of% @ISOCAT_1.areEquivalentCat_symm.{u}) ∧ ((type_of% @ISOCAT_1.th45.{u}) ∧
    (type_of% @ISOCAT_1.th46.{u}))) ∧ (((type_of% @ISOCAT_1.th47.{u}) ∧
    (type_of% @ISOCAT_1.th48.{u})) ∧ ((type_of% @ISOCAT_1.th51.{u}) ∧
    (type_of% @ISOCAT_1.IdMap_unique.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ISOCAT_1.th4.{u} (And.intro @ISOCAT_1.th11.{u}
    @ISOCAT_1.th12.{u})) (And.intro @ISOCAT_1.areIsomorphicCat_refl.{u} (And.intro
    @ISOCAT_1.areIsomorphicCat_symm.{u} @ISOCAT_1.th15.{u}))) (And.intro (And.intro
    @ISOCAT_1.th16.{u} (And.intro @ISOCAT_1.th17.{u} @ISOCAT_1.th18.{u})) (And.intro (And.intro
    @ISOCAT_1.th19.{u} @ISOCAT_1.th22.{u}) (And.intro @ISOCAT_1.th25.{u} @ISOCAT_1.th37.{u}))))
    (And.intro (And.intro (And.intro @ISOCAT_1.th38.{u} (And.intro @ISOCAT_1.th39.{u}
    @ISOCAT_1.th40.{u})) (And.intro @ISOCAT_1.th41.{u} (And.intro @ISOCAT_1.th42.{u}
    @ISOCAT_1.areEquivalentCat_refl.{u}))) (And.intro (And.intro @ISOCAT_1.areEquivalentCat_symm.{u}
    (And.intro @ISOCAT_1.th45.{u} @ISOCAT_1.th46.{u})) (And.intro (And.intro @ISOCAT_1.th47.{u}
    @ISOCAT_1.th48.{u}) (And.intro @ISOCAT_1.th51.{u} @ISOCAT_1.IdMap_unique.{u})))))

/-- Conjunction of the 21 frontier theorems of METRIC_6. -/
theorem article_METRIC_6 : (((((type_of% @METRIC_6.th4.{u}) ∧ (type_of% @METRIC_6.th5.{u})) ∧
    ((type_of% @METRIC_6.th6.{u}) ∧ ((type_of% @METRIC_6.th7.{u}) ∧
    (type_of% @METRIC_6.distToPoint_unique.{u})))) ∧
    (((type_of% @METRIC_6.sequenceOfDist_unique.{u}) ∧ (type_of% @METRIC_6.th12.{u})) ∧
    ((type_of% @METRIC_6.th13.{u}) ∧ ((type_of% @METRIC_6.th14.{u}) ∧
    (type_of% @METRIC_6.th18.{u}))))) ∧ ((((type_of% @METRIC_6.th19.{u}) ∧
    (type_of% @METRIC_6.th20.{u})) ∧ ((type_of% @METRIC_6.th21.{u}) ∧ ((type_of% @METRIC_6.th22.{u})
    ∧ (type_of% @METRIC_6.th24.{u})))) ∧ (((type_of% @METRIC_6.th25.{u}) ∧
    ((type_of% @METRIC_6.th27.{u}) ∧ (type_of% @METRIC_6.constant_isConvergent.{u}))) ∧
    ((type_of% @METRIC_6.cauchy_isBounded.{u}) ∧
    ((type_of% @METRIC_6.exists_constant_convergent_cauchy_bounded_seq.{u}) ∧
    (type_of% @METRIC_6.th29.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @METRIC_6.th4.{u} @METRIC_6.th5.{u}) (And.intro
    @METRIC_6.th6.{u} (And.intro @METRIC_6.th7.{u} @METRIC_6.distToPoint_unique.{u}))) (And.intro
    (And.intro @METRIC_6.sequenceOfDist_unique.{u} @METRIC_6.th12.{u}) (And.intro @METRIC_6.th13.{u}
    (And.intro @METRIC_6.th14.{u} @METRIC_6.th18.{u})))) (And.intro (And.intro (And.intro
    @METRIC_6.th19.{u} @METRIC_6.th20.{u}) (And.intro @METRIC_6.th21.{u} (And.intro
    @METRIC_6.th22.{u} @METRIC_6.th24.{u}))) (And.intro (And.intro @METRIC_6.th25.{u} (And.intro
    @METRIC_6.th27.{u} @METRIC_6.constant_isConvergent.{u})) (And.intro
    @METRIC_6.cauchy_isBounded.{u} (And.intro
    @METRIC_6.exists_constant_convergent_cauchy_bounded_seq.{u} @METRIC_6.th29.{u})))))

/-- Conjunction of the 25 frontier theorems of COH_SP. -/
theorem article_COH_SP : (((((type_of% @COH_SP.exists_isCoherenceSpace.{u}) ∧
    ((type_of% @COH_SP.th8.{u}) ∧ (type_of% @COH_SP.th9.{u}))) ∧ ((type_of% @COH_SP.th10.{u}) ∧
    ((type_of% @COH_SP.th11.{u}) ∧ (type_of% @COH_SP.CohSp_unique.{u})))) ∧
    (((type_of% @COH_SP.th12.{u}) ∧ ((type_of% @COH_SP.th13.{u}) ∧ (type_of% @COH_SP.th15.{u}))) ∧
    ((type_of% @COH_SP.mem_CSp_isCoherenceSpace.{u}) ∧ ((type_of% @COH_SP.FuncsC_nonempty.{u}) ∧
    (type_of% @COH_SP.FuncsC_functional.{u}))))) ∧ ((((type_of% @COH_SP.MapsC_snd_isFunction.{u}) ∧
    ((type_of% @COH_SP.CohCat_isCategory.{u}) ∧ (type_of% @COH_SP.Toler_nonempty.{u}))) ∧
    ((type_of% @COH_SP.Toler_on_subsets_nonempty.{u}) ∧ ((type_of% @COH_SP.th28.{u}) ∧
    (type_of% @COH_SP.th32.{u})))) ∧ (((type_of% @COH_SP.th33.{u}) ∧ ((type_of% @COH_SP.th37.{u}) ∧
    (type_of% @COH_SP.th38.{u}))) ∧ (((type_of% @COH_SP.FuncsT_nonempty.{u}) ∧
    (type_of% @COH_SP.FuncsT_functional.{u})) ∧ ((type_of% @COH_SP.MapsT_snd_isFunction.{u}) ∧
    (type_of% @COH_SP.TolCat_isCategory.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @COH_SP.exists_isCoherenceSpace.{u} (And.intro
    @COH_SP.th8.{u} @COH_SP.th9.{u})) (And.intro @COH_SP.th10.{u} (And.intro @COH_SP.th11.{u}
    @COH_SP.CohSp_unique.{u}))) (And.intro (And.intro @COH_SP.th12.{u} (And.intro @COH_SP.th13.{u}
    @COH_SP.th15.{u})) (And.intro @COH_SP.mem_CSp_isCoherenceSpace.{u} (And.intro
    @COH_SP.FuncsC_nonempty.{u} @COH_SP.FuncsC_functional.{u})))) (And.intro (And.intro (And.intro
    @COH_SP.MapsC_snd_isFunction.{u} (And.intro @COH_SP.CohCat_isCategory.{u}
    @COH_SP.Toler_nonempty.{u})) (And.intro @COH_SP.Toler_on_subsets_nonempty.{u} (And.intro
    @COH_SP.th28.{u} @COH_SP.th32.{u}))) (And.intro (And.intro @COH_SP.th33.{u} (And.intro
    @COH_SP.th37.{u} @COH_SP.th38.{u})) (And.intro (And.intro @COH_SP.FuncsT_nonempty.{u}
    @COH_SP.FuncsT_functional.{u}) (And.intro @COH_SP.MapsT_snd_isFunction.{u}
    @COH_SP.TolCat_isCategory.{u})))))

/-- Conjunction of the 25 frontier theorems of MONOID_1. -/
theorem article_MONOID_1 : (((((type_of% @MONOID_1.apply3_mem.{u}) ∧
    ((type_of% @MONOID_1.appliedLeft_mem_Funcs.{u}) ∧
    (type_of% @MONOID_1.appliedRight_mem_Funcs.{u}))) ∧ ((type_of% @MONOID_1.th1.{u}) ∧
    ((type_of% @MONOID_1.funcOp_exists.{u}) ∧ (type_of% @MONOID_1.th15.{u})))) ∧
    (((type_of% @MONOID_1.funcMagma_nonempty.{u}) ∧ ((type_of% @MONOID_1.th17.{u}) ∧
    (type_of% @MONOID_1.th18.{u}))) ∧ ((type_of% @MONOID_1.lm1.{u}) ∧
    ((type_of% @MONOID_1.funcMagma_apply_mem.{u}) ∧
    (type_of% @MONOID_1.funcMagma_rng_nonempty.{u}))))) ∧ ((((type_of% @MONOID_1.th22.{u}) ∧
    ((type_of% @MONOID_1.th25.{u}) ∧ (type_of% @MONOID_1.th28.{u}))) ∧
    ((type_of% @MONOID_1.finiteMultiSet_over_isMonoidalSubStr.{u}) ∧ ((type_of% @MONOID_1.th33.{u})
    ∧ (type_of% @MONOID_1.th38.{u})))) ∧ (((type_of% @MONOID_1.th42.{u}) ∧
    ((type_of% @MONOID_1.th43.{u}) ∧ (type_of% @MONOID_1.boolMagma_nonempty.{u}))) ∧
    (((type_of% @MONOID_1.boolLoopStr_isWellUnital.{u}) ∧ (type_of% @MONOID_1.th55.{u})) ∧
    ((type_of% @MONOID_1.th56.{u}) ∧ (type_of% @MONOID_1.th57.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MONOID_1.apply3_mem.{u} (And.intro
    @MONOID_1.appliedLeft_mem_Funcs.{u} @MONOID_1.appliedRight_mem_Funcs.{u})) (And.intro
    @MONOID_1.th1.{u} (And.intro @MONOID_1.funcOp_exists.{u} @MONOID_1.th15.{u}))) (And.intro
    (And.intro @MONOID_1.funcMagma_nonempty.{u} (And.intro @MONOID_1.th17.{u} @MONOID_1.th18.{u}))
    (And.intro @MONOID_1.lm1.{u} (And.intro @MONOID_1.funcMagma_apply_mem.{u}
    @MONOID_1.funcMagma_rng_nonempty.{u})))) (And.intro (And.intro (And.intro @MONOID_1.th22.{u}
    (And.intro @MONOID_1.th25.{u} @MONOID_1.th28.{u})) (And.intro
    @MONOID_1.finiteMultiSet_over_isMonoidalSubStr.{u} (And.intro @MONOID_1.th33.{u}
    @MONOID_1.th38.{u}))) (And.intro (And.intro @MONOID_1.th42.{u} (And.intro @MONOID_1.th43.{u}
    @MONOID_1.boolMagma_nonempty.{u})) (And.intro (And.intro @MONOID_1.boolLoopStr_isWellUnital.{u}
    @MONOID_1.th55.{u}) (And.intro @MONOID_1.th56.{u} @MONOID_1.th57.{u})))))

/-- Conjunction of the 21 frontier theorems of MSATERM. -/
theorem article_MSATERM : (((((type_of% @MSATERM.Terms_nonempty.{u}) ∧ (type_of% @MSATERM.th1.{u}))
    ∧ ((type_of% @MSATERM.th3.{u}) ∧ ((type_of% @MSATERM.th6.{u}) ∧ (type_of% @MSATERM.th7.{u})))) ∧
    (((type_of% @MSATERM.th8.{u}) ∧ (type_of% @MSATERM.th9.{u})) ∧
    ((type_of% @MSATERM.sch_TermInd2.{u}) ∧ ((type_of% @MSATERM.th13.{u}) ∧
    (type_of% @MSATERM.th18.{u}))))) ∧ ((((type_of% @MSATERM.th19.{u}) ∧
    (type_of% @MSATERM.th21.{u})) ∧ ((type_of% @MSATERM.th25.{u}) ∧ ((type_of% @MSATERM.th27.{u}) ∧
    (type_of% @MSATERM.th28.{u})))) ∧ (((type_of% @MSATERM.exists_isVariablesOf.{u}) ∧
    ((type_of% @MSATERM.def10.{u}) ∧ (type_of% @MSATERM.th40.{u}))) ∧ ((type_of% @MSATERM.th41.{u})
    ∧ ((type_of% @MSATERM.th42.{u}) ∧ (type_of% @MSATERM.th43.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MSATERM.Terms_nonempty.{u} @MSATERM.th1.{u})
    (And.intro @MSATERM.th3.{u} (And.intro @MSATERM.th6.{u} @MSATERM.th7.{u}))) (And.intro
    (And.intro @MSATERM.th8.{u} @MSATERM.th9.{u}) (And.intro @MSATERM.sch_TermInd2.{u} (And.intro
    @MSATERM.th13.{u} @MSATERM.th18.{u})))) (And.intro (And.intro (And.intro @MSATERM.th19.{u}
    @MSATERM.th21.{u}) (And.intro @MSATERM.th25.{u} (And.intro @MSATERM.th27.{u}
    @MSATERM.th28.{u}))) (And.intro (And.intro @MSATERM.exists_isVariablesOf.{u} (And.intro
    @MSATERM.def10.{u} @MSATERM.th40.{u})) (And.intro @MSATERM.th41.{u} (And.intro @MSATERM.th42.{u}
    @MSATERM.th43.{u})))))

/-- Conjunction of the 7 frontier theorems of MSUHOM_1. -/
theorem article_MSUHOM_1 : (((type_of% @MSUHOM_1.th3.{u}) ∧ ((type_of% @MSUHOM_1.th5.{u}) ∧
    (type_of% @MSUHOM_1.th6.{u}))) ∧ (((type_of% @MSUHOM_1.th7.{u}) ∧
    (type_of% @MSUHOM_1.algOver_isNonEmpty.{u})) ∧ ((type_of% @MSUHOM_1.th13.{u}) ∧
    (type_of% @MSUHOM_1.th25.{u})))) :=
  (And.intro (And.intro @MSUHOM_1.th3.{u} (And.intro @MSUHOM_1.th5.{u} @MSUHOM_1.th6.{u}))
    (And.intro (And.intro @MSUHOM_1.th7.{u} @MSUHOM_1.algOver_isNonEmpty.{u}) (And.intro
    @MSUHOM_1.th13.{u} @MSUHOM_1.th25.{u})))

/-- Conjunction of the 16 frontier theorems of AUTALG_1. -/
theorem article_AUTALG_1 : (((((type_of% @AUTALG_1.th2.{u}) ∧ (type_of% @AUTALG_1.th9.{u})) ∧
    ((type_of% @AUTALG_1.th10.{u}) ∧ (type_of% @AUTALG_1.th12.{u}))) ∧
    (((type_of% @AUTALG_1.th13.{u}) ∧ (type_of% @AUTALG_1.th14.{u})) ∧
    ((type_of% @AUTALG_1.th15.{u}) ∧ (type_of% @AUTALG_1.th16.{u})))) ∧
    ((((type_of% @AUTALG_1.th17.{u}) ∧ (type_of% @AUTALG_1.msFuncs_diag_isNonEmpty.{u})) ∧
    ((type_of% @AUTALG_1.MSFuncs_nonEmpty.{u}) ∧ (type_of% @AUTALG_1.th23.{u}))) ∧
    (((type_of% @AUTALG_1.lm3.{u}) ∧ (type_of% @AUTALG_1.th30.{u})) ∧ ((type_of% @AUTALG_1.th32.{u})
    ∧ (type_of% @AUTALG_1.th35.{u}))))) :=
  (And.intro (And.intro (And.intro (And.intro @AUTALG_1.th2.{u} @AUTALG_1.th9.{u}) (And.intro
    @AUTALG_1.th10.{u} @AUTALG_1.th12.{u})) (And.intro (And.intro @AUTALG_1.th13.{u}
    @AUTALG_1.th14.{u}) (And.intro @AUTALG_1.th15.{u} @AUTALG_1.th16.{u}))) (And.intro (And.intro
    (And.intro @AUTALG_1.th17.{u} @AUTALG_1.msFuncs_diag_isNonEmpty.{u}) (And.intro
    @AUTALG_1.MSFuncs_nonEmpty.{u} @AUTALG_1.th23.{u})) (And.intro (And.intro @AUTALG_1.lm3.{u}
    @AUTALG_1.th30.{u}) (And.intro @AUTALG_1.th32.{u} @AUTALG_1.th35.{u}))))

/-- Conjunction of the 10 frontier theorems of CIRCUIT1. -/
theorem article_CIRCUIT1 : ((((type_of% @CIRCUIT1.th1.{u}) ∧ (type_of% @CIRCUIT1.th2.{u})) ∧
    ((type_of% @CIRCUIT1.th8.{u}) ∧ ((type_of% @CIRCUIT1.th13.{u}) ∧
    (type_of% @CIRCUIT1.th14.{u})))) ∧ (((type_of% @CIRCUIT1.th15.{u}) ∧
    (type_of% @CIRCUIT1.th16.{u})) ∧ ((type_of% @CIRCUIT1.th17.{u}) ∧ ((type_of% @CIRCUIT1.th18.{u})
    ∧ (type_of% @CIRCUIT1.th19.{u}))))) :=
  (And.intro (And.intro (And.intro @CIRCUIT1.th1.{u} @CIRCUIT1.th2.{u}) (And.intro @CIRCUIT1.th8.{u}
    (And.intro @CIRCUIT1.th13.{u} @CIRCUIT1.th14.{u}))) (And.intro (And.intro @CIRCUIT1.th15.{u}
    @CIRCUIT1.th16.{u}) (And.intro @CIRCUIT1.th17.{u} (And.intro @CIRCUIT1.th18.{u}
    @CIRCUIT1.th19.{u}))))

/-- Conjunction of the 13 frontier theorems of EXTENS_1. -/
theorem article_EXTENS_1 : ((((type_of% @EXTENS_1.th1.{u}) ∧ ((type_of% @EXTENS_1.th2.{u}) ∧
    (type_of% @EXTENS_1.th3.{u}))) ∧ ((type_of% @EXTENS_1.th5.{u}) ∧ ((type_of% @EXTENS_1.th6.{u}) ∧
    (type_of% @EXTENS_1.th7.{u})))) ∧ (((type_of% @EXTENS_1.th8.{u}) ∧
    ((type_of% @EXTENS_1.th11.{u}) ∧ (type_of% @EXTENS_1.exists_nonEmpty_GeneratorSet.{u}))) ∧
    (((type_of% @EXTENS_1.th17.{u}) ∧ (type_of% @EXTENS_1.th18.{u})) ∧
    ((type_of% @EXTENS_1.th15.{u}) ∧ (type_of% @EXTENS_1.th16.{u}))))) :=
  (And.intro (And.intro (And.intro @EXTENS_1.th1.{u} (And.intro @EXTENS_1.th2.{u}
    @EXTENS_1.th3.{u})) (And.intro @EXTENS_1.th5.{u} (And.intro @EXTENS_1.th6.{u}
    @EXTENS_1.th7.{u}))) (And.intro (And.intro @EXTENS_1.th8.{u} (And.intro @EXTENS_1.th11.{u}
    @EXTENS_1.exists_nonEmpty_GeneratorSet.{u})) (And.intro (And.intro @EXTENS_1.th17.{u}
    @EXTENS_1.th18.{u}) (And.intro @EXTENS_1.th15.{u} @EXTENS_1.th16.{u}))))

/-- Conjunction of the 31 frontier theorems of GRAPH_2. -/
theorem article_GRAPH_2 : (((((type_of% @GRAPH_2.th4.{u}) ∧ ((type_of% @GRAPH_2.th5.{u}) ∧
    (type_of% @GRAPH_2.th6.{u}))) ∧ (((type_of% @GRAPH_2.th10.{u}) ∧ (type_of% @GRAPH_2.th12.{u})) ∧
    ((type_of% @GRAPH_2.th18.{u}) ∧ (type_of% @GRAPH_2.exists_TwoValued_Alternating.{u})))) ∧
    ((((type_of% @GRAPH_2.th22.{u}) ∧ (type_of% @GRAPH_2.th24.{u})) ∧ ((type_of% @GRAPH_2.th25.{u})
    ∧ (type_of% @GRAPH_2.th29.{u}))) ∧ (((type_of% @GRAPH_2.th41.{u}) ∧
    (type_of% @GRAPH_2.th43.{u})) ∧ ((type_of% @GRAPH_2.exists_simple_Chain.{u}) ∧
    (type_of% @GRAPH_2.th45.{u}))))) ∧ (((((type_of% @GRAPH_2.th47.{u}) ∧
    (type_of% @GRAPH_2.th49.{u})) ∧ ((type_of% @GRAPH_2.th50.{u}) ∧
    (type_of% @GRAPH_2.exists_simple_Path.{u}))) ∧ (((type_of% @GRAPH_2.th52.{u}) ∧
    (type_of% @GRAPH_2.empty_isOriented.{u})) ∧ ((type_of% @GRAPH_2.th55.{u}) ∧
    (type_of% @GRAPH_2.th53.{u})))) ∧ ((((type_of% @GRAPH_2.th54.{u}) ∧
    (type_of% @GRAPH_2.th56.{u})) ∧ ((type_of% @GRAPH_2.th57.{u}) ∧ (type_of% @GRAPH_2.th58.{u}))) ∧
    (((type_of% @GRAPH_2.th60.{u}) ∧ (type_of% @GRAPH_2.th61.{u})) ∧ ((type_of% @GRAPH_2.th62.{u}) ∧
    (type_of% @GRAPH_2.th63.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @GRAPH_2.th4.{u} (And.intro @GRAPH_2.th5.{u}
    @GRAPH_2.th6.{u})) (And.intro (And.intro @GRAPH_2.th10.{u} @GRAPH_2.th12.{u}) (And.intro
    @GRAPH_2.th18.{u} @GRAPH_2.exists_TwoValued_Alternating.{u}))) (And.intro (And.intro (And.intro
    @GRAPH_2.th22.{u} @GRAPH_2.th24.{u}) (And.intro @GRAPH_2.th25.{u} @GRAPH_2.th29.{u})) (And.intro
    (And.intro @GRAPH_2.th41.{u} @GRAPH_2.th43.{u}) (And.intro @GRAPH_2.exists_simple_Chain.{u}
    @GRAPH_2.th45.{u})))) (And.intro (And.intro (And.intro (And.intro @GRAPH_2.th47.{u}
    @GRAPH_2.th49.{u}) (And.intro @GRAPH_2.th50.{u} @GRAPH_2.exists_simple_Path.{u})) (And.intro
    (And.intro @GRAPH_2.th52.{u} @GRAPH_2.empty_isOriented.{u}) (And.intro @GRAPH_2.th55.{u}
    @GRAPH_2.th53.{u}))) (And.intro (And.intro (And.intro @GRAPH_2.th54.{u} @GRAPH_2.th56.{u})
    (And.intro @GRAPH_2.th57.{u} @GRAPH_2.th58.{u})) (And.intro (And.intro @GRAPH_2.th60.{u}
    @GRAPH_2.th61.{u}) (And.intro @GRAPH_2.th62.{u} @GRAPH_2.th63.{u})))))

/-- Conjunction of the 12 frontier theorems of WEIERSTR. -/
theorem article_WEIERSTR : ((((type_of% @WEIERSTR.th5.{u}) ∧ ((type_of% @WEIERSTR.th6.{u}) ∧
    (type_of% @WEIERSTR.th10.{u}))) ∧ ((type_of% @WEIERSTR.distPoint_uniq.{u}) ∧
    ((type_of% @WEIERSTR.distMax_uniq.{u}) ∧ (type_of% @WEIERSTR.distMin_uniq.{u})))) ∧
    (((type_of% @WEIERSTR.lm2.{u}) ∧ ((type_of% @WEIERSTR.th30.{u}) ∧
    (type_of% @WEIERSTR.th31.{u}))) ∧ ((type_of% @WEIERSTR.th32.{u}) ∧
    ((type_of% @WEIERSTR.th33.{u}) ∧ (type_of% @WEIERSTR.th34.{u}))))) :=
  (And.intro (And.intro (And.intro @WEIERSTR.th5.{u} (And.intro @WEIERSTR.th6.{u}
    @WEIERSTR.th10.{u})) (And.intro @WEIERSTR.distPoint_uniq.{u} (And.intro
    @WEIERSTR.distMax_uniq.{u} @WEIERSTR.distMin_uniq.{u}))) (And.intro (And.intro @WEIERSTR.lm2.{u}
    (And.intro @WEIERSTR.th30.{u} @WEIERSTR.th31.{u})) (And.intro @WEIERSTR.th32.{u} (And.intro
    @WEIERSTR.th33.{u} @WEIERSTR.th34.{u}))))

/-- Conjunction of the 51 frontier theorems of COHSP_1. -/
theorem article_COHSP_1 : ((((((type_of% @COHSP_1.exists_finite_CoherenceSpace.{u}) ∧
    ((type_of% @COHSP_1.th3.{u}) ∧ (type_of% @COHSP_1.singleton_empty_isCoherenceSpace.{u}))) ∧
    ((type_of% @COHSP_1.bool_isCoherenceSpace.{u}) ∧
    ((type_of% @COHSP_1.Sub_of_Fin_nonempty_subsetClosed.{u}) ∧ (type_of% @COHSP_1.th4.{u})))) ∧
    (((type_of% @COHSP_1.exists_finite_elem_CoherenceSpace.{u}) ∧
    ((type_of% @COHSP_1.isFiltered_nonempty.{u}) ∧ (type_of% @COHSP_1.th7.{u}))) ∧
    ((type_of% @COHSP_1.th11.{u}) ∧ ((type_of% @COHSP_1.exists_directed_filtered_finite.{u}) ∧
    (type_of% @COHSP_1.exists_directed_filtered_finite_subset.{u}))))) ∧
    ((((type_of% @COHSP_1.exists_preBoolean_nonempty_subset.{u}) ∧ ((type_of% @COHSP_1.th15.{u}) ∧
    (type_of% @COHSP_1.th17.{u}))) ∧ ((type_of% @COHSP_1.exists_ULinear_FunctionOf.{u}) ∧
    ((type_of% @COHSP_1.graph_sub.{u}) ∧ (type_of% @COHSP_1.graph_isRelation.{u})))) ∧
    (((type_of% @COHSP_1.th27.{u}) ∧ ((type_of% @COHSP_1.th28.{u}) ∧ (type_of% @COHSP_1.th29.{u})))
    ∧ (((type_of% @COHSP_1.th30.{u}) ∧ (type_of% @COHSP_1.Trace_isRelation.{u})) ∧
    ((type_of% @COHSP_1.th43.{u}) ∧ (type_of% @COHSP_1.StabCoh_isCoherenceSpace.{u})))))) ∧
    (((((type_of% @COHSP_1.th47.{u}) ∧ ((type_of% @COHSP_1.th48.{u}) ∧
    (type_of% @COHSP_1.LinTrace_isRelation.{u}))) ∧ ((type_of% @COHSP_1.th55.{u}) ∧
    ((type_of% @COHSP_1.th60.{u}) ∧ (type_of% @COHSP_1.LinCoh_isCoherenceSpace.{u})))) ∧
    (((type_of% @COHSP_1.th63.{u}) ∧ ((type_of% @COHSP_1.th64.{u}) ∧ (type_of% @COHSP_1.th67.{u})))
    ∧ (((type_of% @COHSP_1.th69.{u}) ∧ (type_of% @COHSP_1.th71.{u})) ∧ ((type_of% @COHSP_1.th72.{u})
    ∧ (type_of% @COHSP_1.th74.{u}))))) ∧ ((((type_of% @COHSP_1.th88.{u}) ∧
    ((type_of% @COHSP_1.cohMeet_isCoherenceSpace.{u}) ∧
    (type_of% @COHSP_1.cohJoin_isCoherenceSpace.{u}))) ∧ ((type_of% @COHSP_1.th89.{u}) ∧
    ((type_of% @COHSP_1.th90.{u}) ∧ (type_of% @COHSP_1.th91.{u})))) ∧ (((type_of% @COHSP_1.th92.{u})
    ∧ ((type_of% @COHSP_1.th93.{u}) ∧ (type_of% @COHSP_1.th94.{u}))) ∧
    (((type_of% @COHSP_1.th95.{u}) ∧ (type_of% @COHSP_1.cohTensor_isCoherenceSpace.{u})) ∧
    ((type_of% @COHSP_1.th98.{u}) ∧ (type_of% @COHSP_1.th99.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @COHSP_1.exists_finite_CoherenceSpace.{u}
    (And.intro @COHSP_1.th3.{u} @COHSP_1.singleton_empty_isCoherenceSpace.{u})) (And.intro
    @COHSP_1.bool_isCoherenceSpace.{u} (And.intro @COHSP_1.Sub_of_Fin_nonempty_subsetClosed.{u}
    @COHSP_1.th4.{u}))) (And.intro (And.intro @COHSP_1.exists_finite_elem_CoherenceSpace.{u}
    (And.intro @COHSP_1.isFiltered_nonempty.{u} @COHSP_1.th7.{u})) (And.intro @COHSP_1.th11.{u}
    (And.intro @COHSP_1.exists_directed_filtered_finite.{u}
    @COHSP_1.exists_directed_filtered_finite_subset.{u})))) (And.intro (And.intro (And.intro
    @COHSP_1.exists_preBoolean_nonempty_subset.{u} (And.intro @COHSP_1.th15.{u} @COHSP_1.th17.{u}))
    (And.intro @COHSP_1.exists_ULinear_FunctionOf.{u} (And.intro @COHSP_1.graph_sub.{u}
    @COHSP_1.graph_isRelation.{u}))) (And.intro (And.intro @COHSP_1.th27.{u} (And.intro
    @COHSP_1.th28.{u} @COHSP_1.th29.{u})) (And.intro (And.intro @COHSP_1.th30.{u}
    @COHSP_1.Trace_isRelation.{u}) (And.intro @COHSP_1.th43.{u}
    @COHSP_1.StabCoh_isCoherenceSpace.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @COHSP_1.th47.{u} (And.intro @COHSP_1.th48.{u} @COHSP_1.LinTrace_isRelation.{u})) (And.intro
    @COHSP_1.th55.{u} (And.intro @COHSP_1.th60.{u} @COHSP_1.LinCoh_isCoherenceSpace.{u})))
    (And.intro (And.intro @COHSP_1.th63.{u} (And.intro @COHSP_1.th64.{u} @COHSP_1.th67.{u}))
    (And.intro (And.intro @COHSP_1.th69.{u} @COHSP_1.th71.{u}) (And.intro @COHSP_1.th72.{u}
    @COHSP_1.th74.{u})))) (And.intro (And.intro (And.intro @COHSP_1.th88.{u} (And.intro
    @COHSP_1.cohMeet_isCoherenceSpace.{u} @COHSP_1.cohJoin_isCoherenceSpace.{u})) (And.intro
    @COHSP_1.th89.{u} (And.intro @COHSP_1.th90.{u} @COHSP_1.th91.{u}))) (And.intro (And.intro
    @COHSP_1.th92.{u} (And.intro @COHSP_1.th93.{u} @COHSP_1.th94.{u})) (And.intro (And.intro
    @COHSP_1.th95.{u} @COHSP_1.cohTensor_isCoherenceSpace.{u}) (And.intro @COHSP_1.th98.{u}
    @COHSP_1.th99.{u}))))))

/-- Conjunction of the 15 frontier theorems of PUA2MSS1. -/
theorem article_PUA2MSS1 : ((((type_of% @PUA2MSS1.th8.{u}) ∧ ((type_of% @PUA2MSS1.th10.{u}) ∧
    (type_of% @PUA2MSS1.isIndexedPartition_nonempty_vals.{u}))) ∧
    (((type_of% @PUA2MSS1.isIndexedPartition_nonempty.{u}) ∧
    (type_of% @PUA2MSS1.sch_RelationUniq.{u})) ∧ ((type_of% @PUA2MSS1.th18.{u}) ∧
    (type_of% @PUA2MSS1.th23.{u})))) ∧ ((((type_of% @PUA2MSS1.exists_isAlgebraIndexedPartition.{u})
    ∧ (type_of% @PUA2MSS1.th25.{u})) ∧ ((type_of% @PUA2MSS1.isRougherThan_refl.{u}) ∧
    (type_of% @PUA2MSS1.th30.{u}))) ∧ (((type_of% @PUA2MSS1.MSSign_uniq.{u}) ∧
    (type_of% @PUA2MSS1.MSSign_nonEmpty_nonVoid.{u})) ∧ ((type_of% @PUA2MSS1.th31.{u}) ∧
    (type_of% @PUA2MSS1.th33.{u}))))) :=
  (And.intro (And.intro (And.intro @PUA2MSS1.th8.{u} (And.intro @PUA2MSS1.th10.{u}
    @PUA2MSS1.isIndexedPartition_nonempty_vals.{u})) (And.intro (And.intro
    @PUA2MSS1.isIndexedPartition_nonempty.{u} @PUA2MSS1.sch_RelationUniq.{u}) (And.intro
    @PUA2MSS1.th18.{u} @PUA2MSS1.th23.{u}))) (And.intro (And.intro (And.intro
    @PUA2MSS1.exists_isAlgebraIndexedPartition.{u} @PUA2MSS1.th25.{u}) (And.intro
    @PUA2MSS1.isRougherThan_refl.{u} @PUA2MSS1.th30.{u})) (And.intro (And.intro
    @PUA2MSS1.MSSign_uniq.{u} @PUA2MSS1.MSSign_nonEmpty_nonVoid.{u}) (And.intro @PUA2MSS1.th31.{u}
    @PUA2MSS1.th33.{u}))))

/-- Conjunction of the 21 frontier theorems of ALTCAT_2. -/
theorem article_ALTCAT_2 : (((((type_of% @ALTCAT_2.th1.{u}) ∧ (type_of% @ALTCAT_2.th2.{u})) ∧
    ((type_of% @ALTCAT_2.th3.{u}) ∧ ((type_of% @ALTCAT_2.th4.{u}) ∧ (type_of% @ALTCAT_2.th6.{u}))))
    ∧ (((type_of% @ALTCAT_2.msComp_isManySortedSet.{u}) ∧ (type_of% @ALTCAT_2.th9.{u})) ∧
    ((type_of% @ALTCAT_2.sch_DomOnSingletons.{u}) ∧ ((type_of% @ALTCAT_2.sch_ValOnSingletons.{u}) ∧
    (type_of% @ALTCAT_2.Alter_isAltCategory.{u}))))) ∧
    ((((type_of% @ALTCAT_2.exists_nonEmpty_AltGraph.{u}) ∧
    (type_of% @ALTCAT_2.isAssociative_iff.{u})) ∧
    ((type_of% @ALTCAT_2.exists_nonEmpty_reflexive_AltCatStr.{u}) ∧
    ((type_of% @ALTCAT_2.theEmptyCategory_empty.{u}) ∧ (type_of% @ALTCAT_2.th19.{u})))) ∧
    (((type_of% @ALTCAT_2.ObCat_isSubCatStr.{u}) ∧
    ((type_of% @ALTCAT_2.ObCat_transitive_nonEmpty.{u}) ∧
    (type_of% @ALTCAT_2.ObCat_full_idInheriting.{u}))) ∧ ((type_of% @ALTCAT_2.th27.{u}) ∧
    ((type_of% @ALTCAT_2.th29.{u}) ∧ (type_of% @ALTCAT_2.th30.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ALTCAT_2.th1.{u} @ALTCAT_2.th2.{u}) (And.intro
    @ALTCAT_2.th3.{u} (And.intro @ALTCAT_2.th4.{u} @ALTCAT_2.th6.{u}))) (And.intro (And.intro
    @ALTCAT_2.msComp_isManySortedSet.{u} @ALTCAT_2.th9.{u}) (And.intro
    @ALTCAT_2.sch_DomOnSingletons.{u} (And.intro @ALTCAT_2.sch_ValOnSingletons.{u}
    @ALTCAT_2.Alter_isAltCategory.{u})))) (And.intro (And.intro (And.intro
    @ALTCAT_2.exists_nonEmpty_AltGraph.{u} @ALTCAT_2.isAssociative_iff.{u}) (And.intro
    @ALTCAT_2.exists_nonEmpty_reflexive_AltCatStr.{u} (And.intro
    @ALTCAT_2.theEmptyCategory_empty.{u} @ALTCAT_2.th19.{u}))) (And.intro (And.intro
    @ALTCAT_2.ObCat_isSubCatStr.{u} (And.intro @ALTCAT_2.ObCat_transitive_nonEmpty.{u}
    @ALTCAT_2.ObCat_full_idInheriting.{u})) (And.intro @ALTCAT_2.th27.{u} (And.intro
    @ALTCAT_2.th29.{u} @ALTCAT_2.th30.{u})))))

/-- Conjunction of the 40 frontier theorems of CLOSURE1. -/
theorem article_CLOSURE1 : ((((((type_of% @CLOSURE1.th3.{u}) ∧ (type_of% @CLOSURE1.th5.{u})) ∧
    ((type_of% @CLOSURE1.th6.{u}) ∧ ((type_of% @CLOSURE1.exists_empty_finite_elem_bool.{u}) ∧
    (type_of% @CLOSURE1.th11.{u})))) ∧ (((type_of% @CLOSURE1.exists_all_attrs_MSSetOp.{u}) ∧
    (type_of% @CLOSURE1.th16.{u})) ∧ ((type_of% @CLOSURE1.th17.{u}) ∧ ((type_of% @CLOSURE1.th18.{u})
    ∧ (type_of% @CLOSURE1.th19.{u}))))) ∧ ((((type_of% @CLOSURE1.th20.{u}) ∧
    (type_of% @CLOSURE1.th21.{u})) ∧ ((type_of% @CLOSURE1.th22.{u}) ∧ ((type_of% @CLOSURE1.th23.{u})
    ∧ (type_of% @CLOSURE1.th24.{u})))) ∧ (((type_of% @CLOSURE1.th26.{u}) ∧
    (type_of% @CLOSURE1.th27.{u})) ∧ ((type_of% @CLOSURE1.exists_all_attrs_MSClosureStr.{u}) ∧
    ((type_of% @CLOSURE1.family_isAdditive.{u}) ∧
    (type_of% @CLOSURE1.family_isAbsolutelyAdditive.{u})))))) ∧
    (((((type_of% @CLOSURE1.family_isMultiplicative.{u}) ∧
    (type_of% @CLOSURE1.family_isAbsolutelyMultiplicative.{u})) ∧
    ((type_of% @CLOSURE1.family_isProperlyUpperBound.{u}) ∧
    ((type_of% @CLOSURE1.family_isProperlyLowerBound.{u}) ∧
    (type_of% @CLOSURE1.mk_isNonEmpty.{u})))) ∧ (((type_of% @CLOSURE1.mk_isAdditive.{u}) ∧
    (type_of% @CLOSURE1.mk_isAbsolutelyAdditive.{u})) ∧
    ((type_of% @CLOSURE1.mk_isMultiplicative.{u}) ∧
    ((type_of% @CLOSURE1.mk_isAbsolutelyMultiplicative.{u}) ∧
    (type_of% @CLOSURE1.mk_isProperlyUpperBound.{u}))))) ∧
    ((((type_of% @CLOSURE1.mk_isProperlyLowerBound.{u}) ∧
    (type_of% @CLOSURE1.absolutelyAdditive_isAdditive.{u})) ∧
    ((type_of% @CLOSURE1.absolutelyMultiplicative_isMultiplicative.{u}) ∧
    ((type_of% @CLOSURE1.absolutelyAdditive_isProperlyLowerBound.{u}) ∧
    (type_of% @CLOSURE1.MSFixPoints_emptyYielding.{u})))) ∧ (((type_of% @CLOSURE1.th29.{u}) ∧
    (type_of% @CLOSURE1.ClOpToClSys_isNonEmpty.{u})) ∧ ((type_of% @CLOSURE1.ClSysToClOp_uniq.{u}) ∧
    ((type_of% @CLOSURE1.th39.{u}) ∧ (type_of% @CLOSURE1.th40.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CLOSURE1.th3.{u} @CLOSURE1.th5.{u})
    (And.intro @CLOSURE1.th6.{u} (And.intro @CLOSURE1.exists_empty_finite_elem_bool.{u}
    @CLOSURE1.th11.{u}))) (And.intro (And.intro @CLOSURE1.exists_all_attrs_MSSetOp.{u}
    @CLOSURE1.th16.{u}) (And.intro @CLOSURE1.th17.{u} (And.intro @CLOSURE1.th18.{u}
    @CLOSURE1.th19.{u})))) (And.intro (And.intro (And.intro @CLOSURE1.th20.{u} @CLOSURE1.th21.{u})
    (And.intro @CLOSURE1.th22.{u} (And.intro @CLOSURE1.th23.{u} @CLOSURE1.th24.{u}))) (And.intro
    (And.intro @CLOSURE1.th26.{u} @CLOSURE1.th27.{u}) (And.intro
    @CLOSURE1.exists_all_attrs_MSClosureStr.{u} (And.intro @CLOSURE1.family_isAdditive.{u}
    @CLOSURE1.family_isAbsolutelyAdditive.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @CLOSURE1.family_isMultiplicative.{u} @CLOSURE1.family_isAbsolutelyMultiplicative.{u})
    (And.intro @CLOSURE1.family_isProperlyUpperBound.{u} (And.intro
    @CLOSURE1.family_isProperlyLowerBound.{u} @CLOSURE1.mk_isNonEmpty.{u}))) (And.intro (And.intro
    @CLOSURE1.mk_isAdditive.{u} @CLOSURE1.mk_isAbsolutelyAdditive.{u}) (And.intro
    @CLOSURE1.mk_isMultiplicative.{u} (And.intro @CLOSURE1.mk_isAbsolutelyMultiplicative.{u}
    @CLOSURE1.mk_isProperlyUpperBound.{u})))) (And.intro (And.intro (And.intro
    @CLOSURE1.mk_isProperlyLowerBound.{u} @CLOSURE1.absolutelyAdditive_isAdditive.{u}) (And.intro
    @CLOSURE1.absolutelyMultiplicative_isMultiplicative.{u} (And.intro
    @CLOSURE1.absolutelyAdditive_isProperlyLowerBound.{u} @CLOSURE1.MSFixPoints_emptyYielding.{u})))
    (And.intro (And.intro @CLOSURE1.th29.{u} @CLOSURE1.ClOpToClSys_isNonEmpty.{u}) (And.intro
    @CLOSURE1.ClSysToClOp_uniq.{u} (And.intro @CLOSURE1.th39.{u} @CLOSURE1.th40.{u}))))))

/-- Conjunction of the 27 frontier theorems of MSUALG_6. -/
theorem article_MSUALG_6 : (((((type_of% @MSUALG_6.exists_nonEmpty_MSAlgebra.{u}) ∧
    ((type_of% @MSUALG_6.th13.{u}) ∧ (type_of% @MSUALG_6.th20.{u}))) ∧
    ((type_of% @MSUALG_6.th22.{u}) ∧ ((type_of% @MSUALG_6.th24.{u}) ∧
    (type_of% @MSUALG_6.th27.{u})))) ∧ (((type_of% @MSUALG_6.invariant_isCompatible.{u}) ∧
    ((type_of% @MSUALG_6.compatible_isInvariant.{u}) ∧ (type_of% @MSUALG_6.id_nonempty.{u}))) ∧
    (((type_of% @MSUALG_6.sch_MSRExistence.{u}) ∧ (type_of% @MSUALG_6.sch_MSRLambdaU.{u})) ∧
    ((type_of% @MSUALG_6.msEquiv_isNonEmpty.{u}) ∧
    (type_of% @MSUALG_6.exists_inv_stab_equiv.{u}))))) ∧
    ((((type_of% @MSUALG_6.InvCl_isNonEmpty.{u}) ∧ ((type_of% @MSUALG_6.StabCl_isNonEmpty.{u}) ∧
    (type_of% @MSUALG_6.TRS_isNonEmpty.{u}))) ∧ (((type_of% @MSUALG_6.th33.{u}) ∧
    (type_of% @MSUALG_6.th34.{u})) ∧ ((type_of% @MSUALG_6.th35.{u}) ∧
    (type_of% @MSUALG_6.th36.{u})))) ∧ (((type_of% @MSUALG_6.th37.{u}) ∧
    ((type_of% @MSUALG_6.th38.{u}) ∧ (type_of% @MSUALG_6.th50.{u}))) ∧
    (((type_of% @MSUALG_6.th51.{u}) ∧ (type_of% @MSUALG_6.th52.{u})) ∧
    ((type_of% @MSUALG_6.th53.{u}) ∧ (type_of% @MSUALG_6.th54.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MSUALG_6.exists_nonEmpty_MSAlgebra.{u} (And.intro
    @MSUALG_6.th13.{u} @MSUALG_6.th20.{u})) (And.intro @MSUALG_6.th22.{u} (And.intro
    @MSUALG_6.th24.{u} @MSUALG_6.th27.{u}))) (And.intro (And.intro
    @MSUALG_6.invariant_isCompatible.{u} (And.intro @MSUALG_6.compatible_isInvariant.{u}
    @MSUALG_6.id_nonempty.{u})) (And.intro (And.intro @MSUALG_6.sch_MSRExistence.{u}
    @MSUALG_6.sch_MSRLambdaU.{u}) (And.intro @MSUALG_6.msEquiv_isNonEmpty.{u}
    @MSUALG_6.exists_inv_stab_equiv.{u})))) (And.intro (And.intro (And.intro
    @MSUALG_6.InvCl_isNonEmpty.{u} (And.intro @MSUALG_6.StabCl_isNonEmpty.{u}
    @MSUALG_6.TRS_isNonEmpty.{u})) (And.intro (And.intro @MSUALG_6.th33.{u} @MSUALG_6.th34.{u})
    (And.intro @MSUALG_6.th35.{u} @MSUALG_6.th36.{u}))) (And.intro (And.intro @MSUALG_6.th37.{u}
    (And.intro @MSUALG_6.th38.{u} @MSUALG_6.th50.{u})) (And.intro (And.intro @MSUALG_6.th51.{u}
    @MSUALG_6.th52.{u}) (And.intro @MSUALG_6.th53.{u} @MSUALG_6.th54.{u})))))

/-- Conjunction of the 19 frontier theorems of MSSCYC_1. -/
theorem article_MSSCYC_1 : (((((type_of% @MSSCYC_1.th2.{u}) ∧ (type_of% @MSSCYC_1.th3.{u})) ∧
    ((type_of% @MSSCYC_1.exists_finite_simple_connected_nonVoid_Graph.{u}) ∧
    (type_of% @MSSCYC_1.exists_directed_nonEmpty_oneToOne_Chain.{u}))) ∧
    (((type_of% @MSSCYC_1.th8.{u}) ∧ (type_of% @MSSCYC_1.th10.{u})) ∧ ((type_of% @MSSCYC_1.th13.{u})
    ∧ ((type_of% @MSSCYC_1.void_isDirectedCycleLess.{u}) ∧
    (type_of% @MSSCYC_1.nonWellFounded_nonVoid.{u}))))) ∧
    ((((type_of% @MSSCYC_1.exists_nonWellFounded_Graph.{u}) ∧
    (type_of% @MSSCYC_1.exists_directedCycleLess_Graph.{u})) ∧ ((type_of% @MSSCYC_1.th19.{u}) ∧
    ((type_of% @MSSCYC_1.th20.{u}) ∧
    (type_of% @MSSCYC_1.exists_nonEmpty_finiteYielding_GeneratorSet.{u})))) ∧
    (((type_of% @MSSCYC_1.th23.{u}) ∧ (type_of% @MSSCYC_1.FreeGenAt_isFinite.{u})) ∧
    ((type_of% @MSSCYC_1.th25.{u}) ∧ ((type_of% @MSSCYC_1.th26.{u}) ∧
    (type_of% @MSSCYC_1.th27.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MSSCYC_1.th2.{u} @MSSCYC_1.th3.{u}) (And.intro
    @MSSCYC_1.exists_finite_simple_connected_nonVoid_Graph.{u}
    @MSSCYC_1.exists_directed_nonEmpty_oneToOne_Chain.{u})) (And.intro (And.intro @MSSCYC_1.th8.{u}
    @MSSCYC_1.th10.{u}) (And.intro @MSSCYC_1.th13.{u} (And.intro
    @MSSCYC_1.void_isDirectedCycleLess.{u} @MSSCYC_1.nonWellFounded_nonVoid.{u})))) (And.intro
    (And.intro (And.intro @MSSCYC_1.exists_nonWellFounded_Graph.{u}
    @MSSCYC_1.exists_directedCycleLess_Graph.{u}) (And.intro @MSSCYC_1.th19.{u} (And.intro
    @MSSCYC_1.th20.{u} @MSSCYC_1.exists_nonEmpty_finiteYielding_GeneratorSet.{u}))) (And.intro
    (And.intro @MSSCYC_1.th23.{u} @MSSCYC_1.FreeGenAt_isFinite.{u}) (And.intro @MSSCYC_1.th25.{u}
    (And.intro @MSSCYC_1.th26.{u} @MSSCYC_1.th27.{u})))))

/-- Conjunction of the 11 frontier theorems of MSUALG_8. -/
theorem article_MSUALG_8 : ((((type_of% @MSUALG_8.sch_NonUniqSeqEx.{u}) ∧
    (type_of% @MSUALG_8.th3.{u})) ∧ ((type_of% @MSUALG_8.th4.{u}) ∧
    ((type_of% @MSUALG_8.EqRelLatt_isComplete.{u}) ∧
    (type_of% @MSUALG_8.CongrCl_elem_isMSCongruence.{u})))) ∧
    (((type_of% @MSUALG_8.CongrCl_set_isMSCongruence.{u}) ∧ ((type_of% @MSUALG_8.th12.{u}) ∧
    (type_of% @MSUALG_8.th13.{u}))) ∧ ((type_of% @MSUALG_8.th14.{u}) ∧
    ((type_of% @MSUALG_8.th15.{u}) ∧ (type_of% @MSUALG_8.CongrLatt_isMeetAndJoinInheriting.{u})))))
    :=
  (And.intro (And.intro (And.intro @MSUALG_8.sch_NonUniqSeqEx.{u} @MSUALG_8.th3.{u}) (And.intro
    @MSUALG_8.th4.{u} (And.intro @MSUALG_8.EqRelLatt_isComplete.{u}
    @MSUALG_8.CongrCl_elem_isMSCongruence.{u}))) (And.intro (And.intro
    @MSUALG_8.CongrCl_set_isMSCongruence.{u} (And.intro @MSUALG_8.th12.{u} @MSUALG_8.th13.{u}))
    (And.intro @MSUALG_8.th14.{u} (And.intro @MSUALG_8.th15.{u}
    @MSUALG_8.CongrLatt_isMeetAndJoinInheriting.{u}))))

/-- Conjunction of the 11 frontier theorems of FUNCTOR0. -/
theorem article_FUNCTOR0 : ((((type_of% @FUNCTOR0.sch_ValOnPair.{u}) ∧
    (type_of% @FUNCTOR0.productFunc_empty_right.{u})) ∧
    ((type_of% @FUNCTOR0.swapDom_isFunctionYielding.{u}) ∧
    ((type_of% @FUNCTOR0.swapDom_isFunctionOf.{u}) ∧ (type_of% @FUNCTOR0.th16.{u})))) ∧
    (((type_of% @FUNCTOR0.swapDom_isMSUnTrans.{u}) ∧
    ((type_of% @FUNCTOR0.exists_Covariant_Contravariant_FunctorStr.{u}) ∧
    (type_of% @FUNCTOR0.th25.{u}))) ∧ ((type_of% @FUNCTOR0.th26.{u}) ∧
    ((type_of% @FUNCTOR0.th28.{u}) ∧ (type_of% @FUNCTOR0.areIsomorphic_refl.{u}))))) :=
  (And.intro (And.intro (And.intro @FUNCTOR0.sch_ValOnPair.{u}
    @FUNCTOR0.productFunc_empty_right.{u}) (And.intro @FUNCTOR0.swapDom_isFunctionYielding.{u}
    (And.intro @FUNCTOR0.swapDom_isFunctionOf.{u} @FUNCTOR0.th16.{u}))) (And.intro (And.intro
    @FUNCTOR0.swapDom_isMSUnTrans.{u} (And.intro
    @FUNCTOR0.exists_Covariant_Contravariant_FunctorStr.{u} @FUNCTOR0.th25.{u})) (And.intro
    @FUNCTOR0.th26.{u} (And.intro @FUNCTOR0.th28.{u} @FUNCTOR0.areIsomorphic_refl.{u}))))

/-- Conjunction of the 15 frontier theorems of FUNCTOR1. -/
theorem article_FUNCTOR1 :
    ((((type_of% @FUNCTOR1.exists_transitive_withUnits_reflexive_AltCatStr.{u}) ∧
    ((type_of% @FUNCTOR1.exists_nonEmpty_reflexive_SubCatStr.{u}) ∧
    (type_of% @FUNCTOR1.restrictFunctor_feasible.{u}))) ∧ (((type_of% @FUNCTOR1.id_isOnto.{u}) ∧
    (type_of% @FUNCTOR1.th1.{u})) ∧ ((type_of% @FUNCTOR1.th2.{u}) ∧ (type_of% @FUNCTOR1.th3.{u}))))
    ∧ ((((type_of% @FUNCTOR1.th5.{u}) ∧ (type_of% @FUNCTOR1.th13.{u})) ∧
    ((type_of% @FUNCTOR1.th14.{u}) ∧ (type_of% @FUNCTOR1.th15.{u}))) ∧
    (((type_of% @FUNCTOR1.th16.{u}) ∧ (type_of% @FUNCTOR1.th17.{u})) ∧
    ((type_of% @FUNCTOR1.th20.{u}) ∧ (type_of% @FUNCTOR1.th21.{u}))))) :=
  (And.intro (And.intro (And.intro @FUNCTOR1.exists_transitive_withUnits_reflexive_AltCatStr.{u}
    (And.intro @FUNCTOR1.exists_nonEmpty_reflexive_SubCatStr.{u}
    @FUNCTOR1.restrictFunctor_feasible.{u})) (And.intro (And.intro @FUNCTOR1.id_isOnto.{u}
    @FUNCTOR1.th1.{u}) (And.intro @FUNCTOR1.th2.{u} @FUNCTOR1.th3.{u}))) (And.intro (And.intro
    (And.intro @FUNCTOR1.th5.{u} @FUNCTOR1.th13.{u}) (And.intro @FUNCTOR1.th14.{u}
    @FUNCTOR1.th15.{u})) (And.intro (And.intro @FUNCTOR1.th16.{u} @FUNCTOR1.th17.{u}) (And.intro
    @FUNCTOR1.th20.{u} @FUNCTOR1.th21.{u}))))

/-- Conjunction of the 10 frontier theorems of PRALG_3. -/
theorem article_PRALG_3 : ((((type_of% @PRALG_3.id_isNonEmpty.{u}) ∧ (type_of% @PRALG_3.th1.{u})) ∧
    ((type_of% @PRALG_3.th2.{u}) ∧ ((type_of% @PRALG_3.th4.{u}) ∧ (type_of% @PRALG_3.th6.{u})))) ∧
    (((type_of% @PRALG_3.const_product_isFunction.{u}) ∧ (type_of% @PRALG_3.th10.{u})) ∧
    ((type_of% @PRALG_3.th12.{u}) ∧ ((type_of% @PRALG_3.th13.{u}) ∧ (type_of% @PRALG_3.th30.{u})))))
    :=
  (And.intro (And.intro (And.intro @PRALG_3.id_isNonEmpty.{u} @PRALG_3.th1.{u}) (And.intro
    @PRALG_3.th2.{u} (And.intro @PRALG_3.th4.{u} @PRALG_3.th6.{u}))) (And.intro (And.intro
    @PRALG_3.const_product_isFunction.{u} @PRALG_3.th10.{u}) (And.intro @PRALG_3.th12.{u} (And.intro
    @PRALG_3.th13.{u} @PRALG_3.th30.{u}))))

/-- Conjunction of the 12 frontier theorems of MSALIMIT. -/
theorem article_MSALIMIT : ((((type_of% @MSALIMIT.OPER_apply_isFunction.{u}) ∧
    ((type_of% @MSALIMIT.SORTS_apply_isFunctional.{u}) ∧ (type_of% @MSALIMIT.exists_Binding.{u}))) ∧
    ((type_of% @MSALIMIT.th1.{u}) ∧ ((type_of% @MSALIMIT.exists_normalized_Binding.{u}) ∧
    (type_of% @MSALIMIT.th4.{u})))) ∧ (((type_of% @MSALIMIT.th5.{u}) ∧
    ((type_of% @MSALIMIT.encodeManySortedSign_inj.{u}) ∧
    (type_of% @MSALIMIT.TrivialMSSign_isEmpty_isVoid.{u}))) ∧
    ((type_of% @MSALIMIT.exists_empty_void_ManySortedSign.{u}) ∧
    ((type_of% @MSALIMIT.MSS_set_nonEmpty_MSSMembered.{u}) ∧ (type_of% @MSALIMIT.def10.{u}))))) :=
  (And.intro (And.intro (And.intro @MSALIMIT.OPER_apply_isFunction.{u} (And.intro
    @MSALIMIT.SORTS_apply_isFunctional.{u} @MSALIMIT.exists_Binding.{u})) (And.intro
    @MSALIMIT.th1.{u} (And.intro @MSALIMIT.exists_normalized_Binding.{u} @MSALIMIT.th4.{u})))
    (And.intro (And.intro @MSALIMIT.th5.{u} (And.intro @MSALIMIT.encodeManySortedSign_inj.{u}
    @MSALIMIT.TrivialMSSign_isEmpty_isVoid.{u})) (And.intro
    @MSALIMIT.exists_empty_void_ManySortedSign.{u} (And.intro
    @MSALIMIT.MSS_set_nonEmpty_MSSMembered.{u} @MSALIMIT.def10.{u}))))

/-- Conjunction of the 24 frontier theorems of MSUALG_9. -/
theorem article_MSUALG_9 : (((((type_of% @MSUALG_9.exists_finiteYielding_mem_Bool.{u}) ∧
    ((type_of% @MSUALG_9.Args_mem_isFinSequence.{u}) ∧
    (type_of% @MSUALG_9.SORTS_mem_isFunction.{u}))) ∧
    ((type_of% @MSUALG_9.FreeGen_isFree_nonEmpty.{u}) ∧ ((type_of% @MSUALG_9.FreeMSA_isFree.{u}) ∧
    (type_of% @MSUALG_9.prodMSAlg_isNonEmpty.{u})))) ∧ (((type_of% @MSUALG_9.th6.{u}) ∧
    ((type_of% @MSUALG_9.th7.{u}) ∧ (type_of% @MSUALG_9.th11.{u}))) ∧ ((type_of% @MSUALG_9.th12.{u})
    ∧ ((type_of% @MSUALG_9.th13.{u}) ∧ (type_of% @MSUALG_9.th16.{u}))))) ∧
    ((((type_of% @MSUALG_9.th20.{u}) ∧ ((type_of% @MSUALG_9.th21.{u}) ∧
    (type_of% @MSUALG_9.th22.{u}))) ∧ ((type_of% @MSUALG_9.th23.{u}) ∧
    ((type_of% @MSUALG_9.TrivialAlgebra_finiteYielding_nonEmpty.{u}) ∧
    (type_of% @MSUALG_9.th26.{u})))) ∧ (((type_of% @MSUALG_9.th27.{u}) ∧
    ((type_of% @MSUALG_9.th28.{u}) ∧ (type_of% @MSUALG_9.th29.{u}))) ∧
    ((type_of% @MSUALG_9.th32.{u}) ∧ ((type_of% @MSUALG_9.th33.{u}) ∧
    (type_of% @MSUALG_9.th36.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MSUALG_9.exists_finiteYielding_mem_Bool.{u}
    (And.intro @MSUALG_9.Args_mem_isFinSequence.{u} @MSUALG_9.SORTS_mem_isFunction.{u})) (And.intro
    @MSUALG_9.FreeGen_isFree_nonEmpty.{u} (And.intro @MSUALG_9.FreeMSA_isFree.{u}
    @MSUALG_9.prodMSAlg_isNonEmpty.{u}))) (And.intro (And.intro @MSUALG_9.th6.{u} (And.intro
    @MSUALG_9.th7.{u} @MSUALG_9.th11.{u})) (And.intro @MSUALG_9.th12.{u} (And.intro
    @MSUALG_9.th13.{u} @MSUALG_9.th16.{u})))) (And.intro (And.intro (And.intro @MSUALG_9.th20.{u}
    (And.intro @MSUALG_9.th21.{u} @MSUALG_9.th22.{u})) (And.intro @MSUALG_9.th23.{u} (And.intro
    @MSUALG_9.TrivialAlgebra_finiteYielding_nonEmpty.{u} @MSUALG_9.th26.{u}))) (And.intro (And.intro
    @MSUALG_9.th27.{u} (And.intro @MSUALG_9.th28.{u} @MSUALG_9.th29.{u})) (And.intro
    @MSUALG_9.th32.{u} (And.intro @MSUALG_9.th33.{u} @MSUALG_9.th36.{u})))))

/-- Conjunction of the 30 frontier theorems of INSTALG1. -/
theorem article_INSTALG1 : (((((type_of% @INSTALG1.th4.{u}) ∧ ((type_of% @INSTALG1.th5.{u}) ∧
    (type_of% @INSTALG1.th6.{u}))) ∧ (((type_of% @INSTALG1.void_isFeasible.{u}) ∧
    (type_of% @INSTALG1.empty_feasible_isVoid.{u})) ∧
    ((type_of% @INSTALG1.nonVoid_feasible_isNonEmpty.{u}) ∧
    (type_of% @INSTALG1.exists_nonVoid_nonEmpty_ManySortedSign.{u})))) ∧
    ((((type_of% @INSTALG1.th9.{u}) ∧ (type_of% @INSTALG1.th14.{u})) ∧
    ((type_of% @INSTALG1.th17.{u}) ∧ (type_of% @INSTALG1.exists_nonEmpty_subsignature.{u}))) ∧
    (((type_of% @INSTALG1.exists_nonVoid_subsignature.{u}) ∧ (type_of% @INSTALG1.th18.{u})) ∧
    ((type_of% @INSTALG1.th19.{u}) ∧ (type_of% @INSTALG1.th20.{u}))))) ∧
    ((((type_of% @INSTALG1.def3.{u}) ∧ ((type_of% @INSTALG1.th21.{u}) ∧
    (type_of% @INSTALG1.subReduct_isNonEmpty.{u}))) ∧ (((type_of% @INSTALG1.th26.{u}) ∧
    (type_of% @INSTALG1.th28.{u})) ∧ ((type_of% @INSTALG1.th30.{u}) ∧
    (type_of% @INSTALG1.th32.{u})))) ∧ ((((type_of% @INSTALG1.th35.{u}) ∧
    (type_of% @INSTALG1.th37.{u})) ∧ ((type_of% @INSTALG1.th38.{u}) ∧
    (type_of% @INSTALG1.th39.{u}))) ∧ (((type_of% @INSTALG1.th41.{u}) ∧
    (type_of% @INSTALG1.th42.{u})) ∧ ((type_of% @INSTALG1.th43.{u}) ∧
    (type_of% @INSTALG1.th44.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @INSTALG1.th4.{u} (And.intro @INSTALG1.th5.{u}
    @INSTALG1.th6.{u})) (And.intro (And.intro @INSTALG1.void_isFeasible.{u}
    @INSTALG1.empty_feasible_isVoid.{u}) (And.intro @INSTALG1.nonVoid_feasible_isNonEmpty.{u}
    @INSTALG1.exists_nonVoid_nonEmpty_ManySortedSign.{u}))) (And.intro (And.intro (And.intro
    @INSTALG1.th9.{u} @INSTALG1.th14.{u}) (And.intro @INSTALG1.th17.{u}
    @INSTALG1.exists_nonEmpty_subsignature.{u})) (And.intro (And.intro
    @INSTALG1.exists_nonVoid_subsignature.{u} @INSTALG1.th18.{u}) (And.intro @INSTALG1.th19.{u}
    @INSTALG1.th20.{u})))) (And.intro (And.intro (And.intro @INSTALG1.def3.{u} (And.intro
    @INSTALG1.th21.{u} @INSTALG1.subReduct_isNonEmpty.{u})) (And.intro (And.intro @INSTALG1.th26.{u}
    @INSTALG1.th28.{u}) (And.intro @INSTALG1.th30.{u} @INSTALG1.th32.{u}))) (And.intro (And.intro
    (And.intro @INSTALG1.th35.{u} @INSTALG1.th37.{u}) (And.intro @INSTALG1.th38.{u}
    @INSTALG1.th39.{u})) (And.intro (And.intro @INSTALG1.th41.{u} @INSTALG1.th42.{u}) (And.intro
    @INSTALG1.th43.{u} @INSTALG1.th44.{u})))))

/-- Conjunction of the 19 frontier theorems of WAYBEL10. -/
theorem article_WAYBEL10 : (((((type_of% @WAYBEL10.sch_SubrelstrEx.{u}) ∧
    (type_of% @WAYBEL10.sch_SubrelstrEq2.{u})) ∧ ((type_of% @WAYBEL10.mapsTo_isNonEmpty.{u}) ∧
    (type_of% @WAYBEL10.projection_isMonotone_idempotent.{u}))) ∧
    (((type_of% @WAYBEL10.corestr_isMonotone.{u}) ∧ (type_of% @WAYBEL10.th4.{u})) ∧
    ((type_of% @WAYBEL10.exists_special_endomorphism.{u}) ∧ ((type_of% @WAYBEL10.th6.{u}) ∧
    (type_of% @WAYBEL10.restrict_isMonotone.{u}))))) ∧ ((((type_of% @WAYBEL10.th8.{u}) ∧
    (type_of% @WAYBEL10.MonMaps_isNonEmpty.{u})) ∧ ((type_of% @WAYBEL10.ClOpers_uniq.{u}) ∧
    ((type_of% @WAYBEL10.Sub_isComplete.{u}) ∧ (type_of% @WAYBEL10.infsInheriting_isNonEmpty.{u}))))
    ∧ (((type_of% @WAYBEL10.supsInheriting_isNonEmpty.{u}) ∧
    (type_of% @WAYBEL10.ClosureSystems_uniq.{u})) ∧ ((type_of% @WAYBEL10.th21.{u}) ∧
    ((type_of% @WAYBEL10.th22.{u}) ∧ (type_of% @WAYBEL10.th29.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL10.sch_SubrelstrEx.{u}
    @WAYBEL10.sch_SubrelstrEq2.{u}) (And.intro @WAYBEL10.mapsTo_isNonEmpty.{u}
    @WAYBEL10.projection_isMonotone_idempotent.{u})) (And.intro (And.intro
    @WAYBEL10.corestr_isMonotone.{u} @WAYBEL10.th4.{u}) (And.intro
    @WAYBEL10.exists_special_endomorphism.{u} (And.intro @WAYBEL10.th6.{u}
    @WAYBEL10.restrict_isMonotone.{u})))) (And.intro (And.intro (And.intro @WAYBEL10.th8.{u}
    @WAYBEL10.MonMaps_isNonEmpty.{u}) (And.intro @WAYBEL10.ClOpers_uniq.{u} (And.intro
    @WAYBEL10.Sub_isComplete.{u} @WAYBEL10.infsInheriting_isNonEmpty.{u}))) (And.intro (And.intro
    @WAYBEL10.supsInheriting_isNonEmpty.{u} @WAYBEL10.ClosureSystems_uniq.{u}) (And.intro
    @WAYBEL10.th21.{u} (And.intro @WAYBEL10.th22.{u} @WAYBEL10.th29.{u})))))

/-- Conjunction of the 23 frontier theorems of ALTCAT_3. -/
theorem article_ALTCAT_3 : (((((type_of% @ALTCAT_3.areIso_refl.{u}) ∧
    (type_of% @ALTCAT_3.areIso_symm.{u})) ∧ ((type_of% @ALTCAT_3.th8.{u}) ∧
    ((type_of% @ALTCAT_3.th11.{u}) ∧ (type_of% @ALTCAT_3.th12.{u})))) ∧
    (((type_of% @ALTCAT_3.th13.{u}) ∧ ((type_of% @ALTCAT_3.th14.{u}) ∧
    (type_of% @ALTCAT_3.th17.{u}))) ∧ ((type_of% @ALTCAT_3.th20.{u}) ∧
    ((type_of% @ALTCAT_3.th21.{u}) ∧ (type_of% @ALTCAT_3.th22.{u}))))) ∧
    ((((type_of% @ALTCAT_3.th23.{u}) ∧ ((type_of% @ALTCAT_3.th24.{u}) ∧
    (type_of% @ALTCAT_3.exists_endo_with_units.{u}))) ∧
    ((type_of% @ALTCAT_3.exists_endo_category.{u}) ∧ ((type_of% @ALTCAT_3.comp_endo_mono.{u}) ∧
    (type_of% @ALTCAT_3.comp_endo_epi.{u})))) ∧ (((type_of% @ALTCAT_3.comp_endo_iso.{u}) ∧
    ((type_of% @ALTCAT_3.comp_endo_retraction.{u}) ∧
    (type_of% @ALTCAT_3.comp_endo_coretraction.{u}))) ∧ ((type_of% @ALTCAT_3.th28.{u}) ∧
    ((type_of% @ALTCAT_3.th29.{u}) ∧ (type_of% @ALTCAT_3.th30.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ALTCAT_3.areIso_refl.{u} @ALTCAT_3.areIso_symm.{u})
    (And.intro @ALTCAT_3.th8.{u} (And.intro @ALTCAT_3.th11.{u} @ALTCAT_3.th12.{u}))) (And.intro
    (And.intro @ALTCAT_3.th13.{u} (And.intro @ALTCAT_3.th14.{u} @ALTCAT_3.th17.{u})) (And.intro
    @ALTCAT_3.th20.{u} (And.intro @ALTCAT_3.th21.{u} @ALTCAT_3.th22.{u})))) (And.intro (And.intro
    (And.intro @ALTCAT_3.th23.{u} (And.intro @ALTCAT_3.th24.{u}
    @ALTCAT_3.exists_endo_with_units.{u})) (And.intro @ALTCAT_3.exists_endo_category.{u} (And.intro
    @ALTCAT_3.comp_endo_mono.{u} @ALTCAT_3.comp_endo_epi.{u}))) (And.intro (And.intro
    @ALTCAT_3.comp_endo_iso.{u} (And.intro @ALTCAT_3.comp_endo_retraction.{u}
    @ALTCAT_3.comp_endo_coretraction.{u})) (And.intro @ALTCAT_3.th28.{u} (And.intro
    @ALTCAT_3.th29.{u} @ALTCAT_3.th30.{u})))))

/-- Conjunction of the 8 frontier theorems of WAYBEL13. -/
theorem article_WAYBEL13 : ((((type_of% @WAYBEL13.th3.{u}) ∧ (type_of% @WAYBEL13.th5.{u})) ∧
    ((type_of% @WAYBEL13.th7.{u}) ∧ (type_of% @WAYBEL13.exists_principal_ideal.{u}))) ∧
    (((type_of% @WAYBEL13.th17.{u}) ∧ (type_of% @WAYBEL13.isomorphic_infs_sups_preserving.{u})) ∧
    ((type_of% @WAYBEL13.th24.{u}) ∧ (type_of% @WAYBEL13.th34.{u})))) :=
  (And.intro (And.intro (And.intro @WAYBEL13.th3.{u} @WAYBEL13.th5.{u}) (And.intro @WAYBEL13.th7.{u}
    @WAYBEL13.exists_principal_ideal.{u})) (And.intro (And.intro @WAYBEL13.th17.{u}
    @WAYBEL13.isomorphic_infs_sups_preserving.{u}) (And.intro @WAYBEL13.th24.{u}
    @WAYBEL13.th34.{u})))

/-- Conjunction of the 24 frontier theorems of EQUATION. -/
theorem article_EQUATION : (((((type_of% @EQUATION.th2.{u}) ∧ ((type_of% @EQUATION.th4.{u}) ∧
    (type_of% @EQUATION.th8.{u}))) ∧ ((type_of% @EQUATION.th9.{u}) ∧ ((type_of% @EQUATION.th10.{u})
    ∧ (type_of% @EQUATION.th11.{u})))) ∧ (((type_of% @EQUATION.th12.{u}) ∧
    ((type_of% @EQUATION.th13.{u}) ∧ (type_of% @EQUATION.th14.{u}))) ∧
    ((type_of% @EQUATION.th15.{u}) ∧ ((type_of% @EQUATION.th16.{u}) ∧
    (type_of% @EQUATION.th20.{u}))))) ∧ ((((type_of% @EQUATION.SuperAlgebraSet_nonempty.{u}) ∧
    ((type_of% @EQUATION.exists_nonempty_free_MSAlgebra.{u}) ∧
    (type_of% @EQUATION.exists_feasible_subalgebra.{u}))) ∧ ((type_of% @EQUATION.th23.{u}) ∧
    ((type_of% @EQUATION.th27.{u}) ∧ (type_of% @EQUATION.th28.{u})))) ∧
    (((type_of% @EQUATION.Equations_isNonEmpty.{u}) ∧ ((type_of% @EQUATION.eqPair_mem_Equations.{u})
    ∧ (type_of% @EQUATION.th32.{u}))) ∧ ((type_of% @EQUATION.th34.{u}) ∧
    ((type_of% @EQUATION.th36.{u}) ∧ (type_of% @EQUATION.th38.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @EQUATION.th2.{u} (And.intro @EQUATION.th4.{u}
    @EQUATION.th8.{u})) (And.intro @EQUATION.th9.{u} (And.intro @EQUATION.th10.{u}
    @EQUATION.th11.{u}))) (And.intro (And.intro @EQUATION.th12.{u} (And.intro @EQUATION.th13.{u}
    @EQUATION.th14.{u})) (And.intro @EQUATION.th15.{u} (And.intro @EQUATION.th16.{u}
    @EQUATION.th20.{u})))) (And.intro (And.intro (And.intro @EQUATION.SuperAlgebraSet_nonempty.{u}
    (And.intro @EQUATION.exists_nonempty_free_MSAlgebra.{u}
    @EQUATION.exists_feasible_subalgebra.{u})) (And.intro @EQUATION.th23.{u} (And.intro
    @EQUATION.th27.{u} @EQUATION.th28.{u}))) (And.intro (And.intro
    @EQUATION.Equations_isNonEmpty.{u} (And.intro @EQUATION.eqPair_mem_Equations.{u}
    @EQUATION.th32.{u})) (And.intro @EQUATION.th34.{u} (And.intro @EQUATION.th36.{u}
    @EQUATION.th38.{u})))))

/-- Conjunction of the 10 frontier theorems of FUNCTOR2. -/
theorem article_FUNCTOR2 : ((((type_of% @FUNCTOR2.functor_feasible_idPreserving.{u}) ∧
    (type_of% @FUNCTOR2.functor_covariant_iff.{u})) ∧
    ((type_of% @FUNCTOR2.functor_contravariant_iff.{u}) ∧
    ((type_of% @FUNCTOR2.exists_transformation.{u}) ∧ (type_of% @FUNCTOR2.th9.{u})))) ∧
    (((type_of% @FUNCTOR2.th10.{u}) ∧ (type_of% @FUNCTOR2.th11.{u})) ∧
    ((type_of% @FUNCTOR2.def9.{u}) ∧ ((type_of% @FUNCTOR2.def9_otherwise.{u}) ∧
    (type_of% @FUNCTOR2.def11.{u}))))) :=
  (And.intro (And.intro (And.intro @FUNCTOR2.functor_feasible_idPreserving.{u}
    @FUNCTOR2.functor_covariant_iff.{u}) (And.intro @FUNCTOR2.functor_contravariant_iff.{u}
    (And.intro @FUNCTOR2.exists_transformation.{u} @FUNCTOR2.th9.{u}))) (And.intro (And.intro
    @FUNCTOR2.th10.{u} @FUNCTOR2.th11.{u}) (And.intro @FUNCTOR2.def9.{u} (And.intro
    @FUNCTOR2.def9_otherwise.{u} @FUNCTOR2.def11.{u}))))

/-- Conjunction of the 29 frontier theorems of ALTCAT_4. -/
theorem article_ALTCAT_4 : (((((type_of% @ALTCAT_4.homSet_self_nonEmpty.{u}) ∧
    ((type_of% @ALTCAT_4.idm_epi_mono_retr_coretr.{u}) ∧ (type_of% @ALTCAT_4.th5.{u}))) ∧
    (((type_of% @ALTCAT_4.th6.{u}) ∧ (type_of% @ALTCAT_4.th7.{u})) ∧ ((type_of% @ALTCAT_4.th8.{u}) ∧
    (type_of% @ALTCAT_4.th9.{u})))) ∧ (((type_of% @ALTCAT_4.th10.{u}) ∧
    ((type_of% @ALTCAT_4.th11.{u}) ∧ (type_of% @ALTCAT_4.th12.{u}))) ∧
    (((type_of% @ALTCAT_4.th21.{u}) ∧ (type_of% @ALTCAT_4.th25.{u})) ∧
    ((type_of% @ALTCAT_4.th29.{u}) ∧ (type_of% @ALTCAT_4.th33.{u}))))) ∧
    ((((type_of% @ALTCAT_4.th34.{u}) ∧ ((type_of% @ALTCAT_4.exists_full_nonEmpty_subcategory.{u}) ∧
    (type_of% @ALTCAT_4.th39.{u}))) ∧ (((type_of% @ALTCAT_4.wideSubCat_carrier.{u}) ∧
    (type_of% @ALTCAT_4.def3.{u})) ∧ ((type_of% @ALTCAT_4.def4.{u}) ∧
    (type_of% @ALTCAT_4.th47.{u})))) ∧ ((((type_of% @ALTCAT_4.th48.{u}) ∧
    (type_of% @ALTCAT_4.th53.{u})) ∧ ((type_of% @ALTCAT_4.th54.{u}) ∧
    (type_of% @ALTCAT_4.th55.{u}))) ∧ (((type_of% @ALTCAT_4.th56.{u}) ∧
    (type_of% @ALTCAT_4.th57.{u})) ∧ ((type_of% @ALTCAT_4.th58.{u}) ∧
    (type_of% @ALTCAT_4.th59.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ALTCAT_4.homSet_self_nonEmpty.{u} (And.intro
    @ALTCAT_4.idm_epi_mono_retr_coretr.{u} @ALTCAT_4.th5.{u})) (And.intro (And.intro
    @ALTCAT_4.th6.{u} @ALTCAT_4.th7.{u}) (And.intro @ALTCAT_4.th8.{u} @ALTCAT_4.th9.{u})))
    (And.intro (And.intro @ALTCAT_4.th10.{u} (And.intro @ALTCAT_4.th11.{u} @ALTCAT_4.th12.{u}))
    (And.intro (And.intro @ALTCAT_4.th21.{u} @ALTCAT_4.th25.{u}) (And.intro @ALTCAT_4.th29.{u}
    @ALTCAT_4.th33.{u})))) (And.intro (And.intro (And.intro @ALTCAT_4.th34.{u} (And.intro
    @ALTCAT_4.exists_full_nonEmpty_subcategory.{u} @ALTCAT_4.th39.{u})) (And.intro (And.intro
    @ALTCAT_4.wideSubCat_carrier.{u} @ALTCAT_4.def3.{u}) (And.intro @ALTCAT_4.def4.{u}
    @ALTCAT_4.th47.{u}))) (And.intro (And.intro (And.intro @ALTCAT_4.th48.{u} @ALTCAT_4.th53.{u})
    (And.intro @ALTCAT_4.th54.{u} @ALTCAT_4.th55.{u})) (And.intro (And.intro @ALTCAT_4.th56.{u}
    @ALTCAT_4.th57.{u}) (And.intro @ALTCAT_4.th58.{u} @ALTCAT_4.th59.{u})))))

/-- Conjunction of the 11 frontier theorems of WAYBEL15. -/
theorem article_WAYBEL15 : ((((type_of% @WAYBEL15.th2.{u}) ∧ (type_of% @WAYBEL15.th3.{u})) ∧
    ((type_of% @WAYBEL15.BoolePoset_isArithmetic.{u}) ∧ ((type_of% @WAYBEL15.th16.{u}) ∧
    (type_of% @WAYBEL15.th17.{u})))) ∧ (((type_of% @WAYBEL15.th21.{u}) ∧
    ((type_of% @WAYBEL15.th22.{u}) ∧ (type_of% @WAYBEL15.th28.{u}))) ∧
    ((type_of% @WAYBEL15.th30.{u}) ∧ ((type_of% @WAYBEL15.th31.{u}) ∧
    (type_of% @WAYBEL15.th32.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL15.th2.{u} @WAYBEL15.th3.{u}) (And.intro
    @WAYBEL15.BoolePoset_isArithmetic.{u} (And.intro @WAYBEL15.th16.{u} @WAYBEL15.th17.{u})))
    (And.intro (And.intro @WAYBEL15.th21.{u} (And.intro @WAYBEL15.th22.{u} @WAYBEL15.th28.{u}))
    (And.intro @WAYBEL15.th30.{u} (And.intro @WAYBEL15.th31.{u} @WAYBEL15.th32.{u}))))

/-- Conjunction of the 26 frontier theorems of FUNCTOR3. -/
theorem article_FUNCTOR3 : (((((type_of% @FUNCTOR3.exists_category.{u}) ∧
    ((type_of% @FUNCTOR3.exists_functorStr_comp.{u}) ∧
    (type_of% @FUNCTOR3.exists_functorStr_id_comp.{u}))) ∧
    ((type_of% @FUNCTOR3.exists_cov_contra_functor.{u}) ∧ ((type_of% @FUNCTOR3.th1.{u}) ∧
    (type_of% @FUNCTOR3.compFunctor_isCovariantFunctor_contra_contra.{u})))) ∧
    (((type_of% @FUNCTOR3.compFunctor_isContravariantFunctor_cov_contra.{u}) ∧
    ((type_of% @FUNCTOR3.compFunctor_isContravariantFunctor_contra_cov.{u}) ∧
    (type_of% @FUNCTOR3.th10.{u}))) ∧ (((type_of% @FUNCTOR3.th15.{u}) ∧
    (type_of% @FUNCTOR3.th16.{u})) ∧ ((type_of% @FUNCTOR3.th17.{u}) ∧
    (type_of% @FUNCTOR3.th23.{u}))))) ∧ ((((type_of% @FUNCTOR3.th24.{u}) ∧
    ((type_of% @FUNCTOR3.th25.{u}) ∧ (type_of% @FUNCTOR3.th26.{u}))) ∧
    ((type_of% @FUNCTOR3.th27.{u}) ∧ ((type_of% @FUNCTOR3.th30.{u}) ∧
    (type_of% @FUNCTOR3.th31.{u})))) ∧ (((type_of% @FUNCTOR3.th37.{u}) ∧
    ((type_of% @FUNCTOR3.th39.{u}) ∧ (type_of% @FUNCTOR3.th40.{u}))) ∧
    (((type_of% @FUNCTOR3.idt_isNaturalEquivalence.{u}) ∧ (type_of% @FUNCTOR3.th41.{u})) ∧
    ((type_of% @FUNCTOR3.th42.{u}) ∧ (type_of% @FUNCTOR3.th43.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @FUNCTOR3.exists_category.{u} (And.intro
    @FUNCTOR3.exists_functorStr_comp.{u} @FUNCTOR3.exists_functorStr_id_comp.{u})) (And.intro
    @FUNCTOR3.exists_cov_contra_functor.{u} (And.intro @FUNCTOR3.th1.{u}
    @FUNCTOR3.compFunctor_isCovariantFunctor_contra_contra.{u}))) (And.intro (And.intro
    @FUNCTOR3.compFunctor_isContravariantFunctor_cov_contra.{u} (And.intro
    @FUNCTOR3.compFunctor_isContravariantFunctor_contra_cov.{u} @FUNCTOR3.th10.{u})) (And.intro
    (And.intro @FUNCTOR3.th15.{u} @FUNCTOR3.th16.{u}) (And.intro @FUNCTOR3.th17.{u}
    @FUNCTOR3.th23.{u})))) (And.intro (And.intro (And.intro @FUNCTOR3.th24.{u} (And.intro
    @FUNCTOR3.th25.{u} @FUNCTOR3.th26.{u})) (And.intro @FUNCTOR3.th27.{u} (And.intro
    @FUNCTOR3.th30.{u} @FUNCTOR3.th31.{u}))) (And.intro (And.intro @FUNCTOR3.th37.{u} (And.intro
    @FUNCTOR3.th39.{u} @FUNCTOR3.th40.{u})) (And.intro (And.intro
    @FUNCTOR3.idt_isNaturalEquivalence.{u} @FUNCTOR3.th41.{u}) (And.intro @FUNCTOR3.th42.{u}
    @FUNCTOR3.th43.{u})))))

/-- Conjunction of the 11 frontier theorems of WAYBEL16. -/
theorem article_WAYBEL16 : ((((type_of% @WAYBEL16.th1.{u}) ∧ (type_of% @WAYBEL16.th2.{u})) ∧
    ((type_of% @WAYBEL16.th4.{u}) ∧ ((type_of% @WAYBEL16.th6.{u}) ∧ (type_of% @WAYBEL16.th8.{u}))))
    ∧ (((type_of% @WAYBEL16.exists_CLHomomorphism.{u}) ∧ ((type_of% @WAYBEL16.th16.{u}) ∧
    (type_of% @WAYBEL16.Irr_sub.{u}))) ∧ ((type_of% @WAYBEL16.th30.{u}) ∧
    ((type_of% @WAYBEL16.th33.{u}) ∧ (type_of% @WAYBEL16.th36.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL16.th1.{u} @WAYBEL16.th2.{u}) (And.intro @WAYBEL16.th4.{u}
    (And.intro @WAYBEL16.th6.{u} @WAYBEL16.th8.{u}))) (And.intro (And.intro
    @WAYBEL16.exists_CLHomomorphism.{u} (And.intro @WAYBEL16.th16.{u} @WAYBEL16.Irr_sub.{u}))
    (And.intro @WAYBEL16.th30.{u} (And.intro @WAYBEL16.th33.{u} @WAYBEL16.th36.{u}))))

/-- Conjunction of the 13 frontier theorems of WAYBEL17. -/
theorem article_WAYBEL17 : ((((type_of% @WAYBEL17.sch_FuncFraenkelSL.{u}) ∧
    ((type_of% @WAYBEL17.th2.{u}) ∧ (type_of% @WAYBEL17.lm1.{u}))) ∧ ((type_of% @WAYBEL17.lm2.{u}) ∧
    ((type_of% @WAYBEL17.continuous_isMonotone.{u}) ∧ (type_of% @WAYBEL17.SCMaps_nonempty.{u})))) ∧
    (((type_of% @WAYBEL17.th9.{u}) ∧ ((type_of% @WAYBEL17.sch_NetFraenkelS.{u}) ∧
    (type_of% @WAYBEL17.compNet_monotone.{u}))) ∧ (((type_of% @WAYBEL17.lm8.{u}) ∧
    (type_of% @WAYBEL17.th21.{u})) ∧ ((type_of% @WAYBEL17.th27.{u}) ∧
    (type_of% @WAYBEL17.th28.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL17.sch_FuncFraenkelSL.{u} (And.intro @WAYBEL17.th2.{u}
    @WAYBEL17.lm1.{u})) (And.intro @WAYBEL17.lm2.{u} (And.intro @WAYBEL17.continuous_isMonotone.{u}
    @WAYBEL17.SCMaps_nonempty.{u}))) (And.intro (And.intro @WAYBEL17.th9.{u} (And.intro
    @WAYBEL17.sch_NetFraenkelS.{u} @WAYBEL17.compNet_monotone.{u})) (And.intro (And.intro
    @WAYBEL17.lm8.{u} @WAYBEL17.th21.{u}) (And.intro @WAYBEL17.th27.{u} @WAYBEL17.th28.{u}))))

/-- Conjunction of the 45 frontier theorems of YELLOW10. -/
theorem article_YELLOW10 : ((((((type_of% @YELLOW10.th1.{u}) ∧ (type_of% @YELLOW10.th2.{u})) ∧
    ((type_of% @YELLOW10.th6.{u}) ∧ ((type_of% @YELLOW10.th7.{u}) ∧ (type_of% @YELLOW10.th8.{u}))))
    ∧ (((type_of% @YELLOW10.th9.{u}) ∧ ((type_of% @YELLOW10.th10.{u}) ∧
    (type_of% @YELLOW10.th11.{u}))) ∧ ((type_of% @YELLOW10.th12.{u}) ∧
    ((type_of% @YELLOW10.th14.{u}) ∧ (type_of% @YELLOW10.isComplementOf_symm.{u}))))) ∧
    ((((type_of% @YELLOW10.th25.{u}) ∧ (type_of% @YELLOW10.th29.{u})) ∧
    ((type_of% @YELLOW10.th30.{u}) ∧ ((type_of% @YELLOW10.th34.{u}) ∧
    (type_of% @YELLOW10.th35.{u})))) ∧ (((type_of% @YELLOW10.th38.{u}) ∧
    ((type_of% @YELLOW10.th39.{u}) ∧ (type_of% @YELLOW10.th42.{u}))) ∧
    ((type_of% @YELLOW10.th43.{u}) ∧ ((type_of% @YELLOW10.th48.{u}) ∧
    (type_of% @YELLOW10.th49.{u})))))) ∧ (((((type_of% @YELLOW10.empty_isOpen.{u}) ∧
    (type_of% @YELLOW10.th54.{u})) ∧ ((type_of% @YELLOW10.th55.{u}) ∧ ((type_of% @YELLOW10.th56.{u})
    ∧ (type_of% @YELLOW10.th57.{u})))) ∧ (((type_of% @YELLOW10.th58.{u}) ∧
    ((type_of% @YELLOW10.th59.{u}) ∧ (type_of% @YELLOW10.th60.{u}))) ∧
    ((type_of% @YELLOW10.th61.{u}) ∧ ((type_of% @YELLOW10.relStr_meetComplete.{u}) ∧
    (type_of% @YELLOW10.prodRelStr_meetComplete.{u}))))) ∧ ((((type_of% @YELLOW10.th63.{u}) ∧
    ((type_of% @YELLOW10.prodRelStr_complemented.{u}) ∧ (type_of% @YELLOW10.th64.{u}))) ∧
    ((type_of% @YELLOW10.prodRelStr_distributive.{u}) ∧ ((type_of% @YELLOW10.th65.{u}) ∧
    (type_of% @YELLOW10.th66.{u})))) ∧ (((type_of% @YELLOW10.prodRelStr_satisfying_MC.{u}) ∧
    ((type_of% @YELLOW10.th67.{u}) ∧ (type_of% @YELLOW10.prodRelStr_continuous.{u}))) ∧
    ((type_of% @YELLOW10.th68.{u}) ∧ ((type_of% @YELLOW10.prodRelStr_arithmetic.{u}) ∧
    (type_of% @YELLOW10.th70.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @YELLOW10.th1.{u} @YELLOW10.th2.{u})
    (And.intro @YELLOW10.th6.{u} (And.intro @YELLOW10.th7.{u} @YELLOW10.th8.{u}))) (And.intro
    (And.intro @YELLOW10.th9.{u} (And.intro @YELLOW10.th10.{u} @YELLOW10.th11.{u})) (And.intro
    @YELLOW10.th12.{u} (And.intro @YELLOW10.th14.{u} @YELLOW10.isComplementOf_symm.{u}))))
    (And.intro (And.intro (And.intro @YELLOW10.th25.{u} @YELLOW10.th29.{u}) (And.intro
    @YELLOW10.th30.{u} (And.intro @YELLOW10.th34.{u} @YELLOW10.th35.{u}))) (And.intro (And.intro
    @YELLOW10.th38.{u} (And.intro @YELLOW10.th39.{u} @YELLOW10.th42.{u})) (And.intro
    @YELLOW10.th43.{u} (And.intro @YELLOW10.th48.{u} @YELLOW10.th49.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @YELLOW10.empty_isOpen.{u} @YELLOW10.th54.{u}) (And.intro
    @YELLOW10.th55.{u} (And.intro @YELLOW10.th56.{u} @YELLOW10.th57.{u}))) (And.intro (And.intro
    @YELLOW10.th58.{u} (And.intro @YELLOW10.th59.{u} @YELLOW10.th60.{u})) (And.intro
    @YELLOW10.th61.{u} (And.intro @YELLOW10.relStr_meetComplete.{u}
    @YELLOW10.prodRelStr_meetComplete.{u})))) (And.intro (And.intro (And.intro @YELLOW10.th63.{u}
    (And.intro @YELLOW10.prodRelStr_complemented.{u} @YELLOW10.th64.{u})) (And.intro
    @YELLOW10.prodRelStr_distributive.{u} (And.intro @YELLOW10.th65.{u} @YELLOW10.th66.{u})))
    (And.intro (And.intro @YELLOW10.prodRelStr_satisfying_MC.{u} (And.intro @YELLOW10.th67.{u}
    @YELLOW10.prodRelStr_continuous.{u})) (And.intro @YELLOW10.th68.{u} (And.intro
    @YELLOW10.prodRelStr_arithmetic.{u} @YELLOW10.th70.{u}))))))

/-- Conjunction of the 10 frontier theorems of WAYBEL18. -/
theorem article_WAYBEL18 : ((((type_of% @WAYBEL18.th2.{u}) ∧
    (type_of% @WAYBEL18.exists_TopStructYielding.{u})) ∧
    ((type_of% @WAYBEL18.exists_TopStructYielding_nonEmpty.{u}) ∧
    ((type_of% @WAYBEL18.productTop_uniq.{u}) ∧ (type_of% @WAYBEL18.th8.{u})))) ∧
    (((type_of% @WAYBEL18.th9.{u}) ∧ (type_of% @WAYBEL18.corestr_onto.{u})) ∧
    ((type_of% @WAYBEL18.def9.{u}) ∧ ((type_of% @WAYBEL18.product_mapsTo_transitive.{u}) ∧
    (type_of% @WAYBEL18.th17.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL18.th2.{u} @WAYBEL18.exists_TopStructYielding.{u})
    (And.intro @WAYBEL18.exists_TopStructYielding_nonEmpty.{u} (And.intro
    @WAYBEL18.productTop_uniq.{u} @WAYBEL18.th8.{u}))) (And.intro (And.intro @WAYBEL18.th9.{u}
    @WAYBEL18.corestr_onto.{u}) (And.intro @WAYBEL18.def9.{u} (And.intro
    @WAYBEL18.product_mapsTo_transitive.{u} @WAYBEL18.th17.{u}))))

/-- Conjunction of the 7 frontier theorems of FRECHET. -/
theorem article_FRECHET : (((type_of% @FRECHET.basisAt_nonempty.{u}) ∧ ((type_of% @FRECHET.th26.{u})
    ∧ (type_of% @FRECHET.def8.{u}))) ∧ (((type_of% @FRECHET.def8_unique.{u}) ∧
    (type_of% @FRECHET.th34.{u})) ∧ ((type_of% @FRECHET.th35.{u}) ∧ (type_of% @FRECHET.th36.{u}))))
    :=
  (And.intro (And.intro @FRECHET.basisAt_nonempty.{u} (And.intro @FRECHET.th26.{u}
    @FRECHET.def8.{u})) (And.intro (And.intro @FRECHET.def8_unique.{u} @FRECHET.th34.{u}) (And.intro
    @FRECHET.th35.{u} @FRECHET.th36.{u})))

/-- Conjunction of the 20 frontier theorems of WAYBEL19. -/
theorem article_WAYBEL19 : (((((type_of% @WAYBEL19.lm1.{u}) ∧
    (type_of% @WAYBEL19.trivial_reflexive_isLower.{u})) ∧ ((type_of% @WAYBEL19.th2.{u}) ∧
    ((type_of% @WAYBEL19.th3.{u}) ∧ (type_of% @WAYBEL19.th7.{u})))) ∧
    (((type_of% @WAYBEL19.th12.{u}) ∧ (type_of% @WAYBEL19.th13.{u})) ∧
    ((type_of% @WAYBEL19.lower_TopPoset_isT0.{u}) ∧
    ((type_of% @WAYBEL19.topAugmentation_isLowerBounded.{u}) ∧ (type_of% @WAYBEL19.th16.{u}))))) ∧
    ((((type_of% @WAYBEL19.th17.{u}) ∧ (type_of% @WAYBEL19.th18.{u})) ∧
    ((type_of% @WAYBEL19.topAugmentation_isContinuous.{u}) ∧ ((type_of% @WAYBEL19.th23.{u}) ∧
    (type_of% @WAYBEL19.th27.{u})))) ∧ (((type_of% @WAYBEL19.exists_Scott_complete_TopLattice.{u}) ∧
    (type_of% @WAYBEL19.exists_Lawson_continuous_complete_TopLattice.{u})) ∧
    ((type_of% @WAYBEL19.th31.{u}) ∧ ((type_of% @WAYBEL19.th34.{u}) ∧
    (type_of% @WAYBEL19.th42.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL19.lm1.{u}
    @WAYBEL19.trivial_reflexive_isLower.{u}) (And.intro @WAYBEL19.th2.{u} (And.intro
    @WAYBEL19.th3.{u} @WAYBEL19.th7.{u}))) (And.intro (And.intro @WAYBEL19.th12.{u}
    @WAYBEL19.th13.{u}) (And.intro @WAYBEL19.lower_TopPoset_isT0.{u} (And.intro
    @WAYBEL19.topAugmentation_isLowerBounded.{u} @WAYBEL19.th16.{u})))) (And.intro (And.intro
    (And.intro @WAYBEL19.th17.{u} @WAYBEL19.th18.{u}) (And.intro
    @WAYBEL19.topAugmentation_isContinuous.{u} (And.intro @WAYBEL19.th23.{u} @WAYBEL19.th27.{u})))
    (And.intro (And.intro @WAYBEL19.exists_Scott_complete_TopLattice.{u}
    @WAYBEL19.exists_Lawson_continuous_complete_TopLattice.{u}) (And.intro @WAYBEL19.th31.{u}
    (And.intro @WAYBEL19.th34.{u} @WAYBEL19.th42.{u})))))

/-- Conjunction of the 20 frontier theorems of WAYBEL20. -/
theorem article_WAYBEL20 : (((((type_of% @WAYBEL20.th5.{u}) ∧ (type_of% @WAYBEL20.th6.{u})) ∧
    ((type_of% @WAYBEL20.th10.{u}) ∧ ((type_of% @WAYBEL20.th11.{u}) ∧
    (type_of% @WAYBEL20.th20.{u})))) ∧ (((type_of% @WAYBEL20.th21.{u}) ∧
    (type_of% @WAYBEL20.th22.{u})) ∧ ((type_of% @WAYBEL20.th26.{u}) ∧ ((type_of% @WAYBEL20.th29.{u})
    ∧ (type_of% @WAYBEL20.th30.{u}))))) ∧ ((((type_of% @WAYBEL20.th31.{u}) ∧
    (type_of% @WAYBEL20.th32.{u})) ∧ ((type_of% @WAYBEL20.reg_exists_dsp_kernel.{u}) ∧
    ((type_of% @WAYBEL20.kernel_congruence_coherence.{u}) ∧
    (type_of% @WAYBEL20.quotient_spec.{u})))) ∧ (((type_of% @WAYBEL20.quotient_uniq.{u}) ∧
    (type_of% @WAYBEL20.th41.{u})) ∧ ((type_of% @WAYBEL20.th42.{u}) ∧ ((type_of% @WAYBEL20.th43.{u})
    ∧ (type_of% @WAYBEL20.th44.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL20.th5.{u} @WAYBEL20.th6.{u}) (And.intro
    @WAYBEL20.th10.{u} (And.intro @WAYBEL20.th11.{u} @WAYBEL20.th20.{u}))) (And.intro (And.intro
    @WAYBEL20.th21.{u} @WAYBEL20.th22.{u}) (And.intro @WAYBEL20.th26.{u} (And.intro
    @WAYBEL20.th29.{u} @WAYBEL20.th30.{u})))) (And.intro (And.intro (And.intro @WAYBEL20.th31.{u}
    @WAYBEL20.th32.{u}) (And.intro @WAYBEL20.reg_exists_dsp_kernel.{u} (And.intro
    @WAYBEL20.kernel_congruence_coherence.{u} @WAYBEL20.quotient_spec.{u}))) (And.intro (And.intro
    @WAYBEL20.quotient_uniq.{u} @WAYBEL20.th41.{u}) (And.intro @WAYBEL20.th42.{u} (And.intro
    @WAYBEL20.th43.{u} @WAYBEL20.th44.{u})))))

/-- Conjunction of the 22 frontier theorems of WAYBEL21. -/
theorem article_WAYBEL21 : (((((type_of% @WAYBEL21.exists_SemilatticeHomomorphism.{u}) ∧
    (type_of% @WAYBEL21.th1.{u})) ∧ ((type_of% @WAYBEL21.th3.{u}) ∧ ((type_of% @WAYBEL21.th6.{u}) ∧
    (type_of% @WAYBEL21.th7.{u})))) ∧ (((type_of% @WAYBEL21.th9.{u}) ∧
    ((type_of% @WAYBEL21.th11.{u}) ∧ (type_of% @WAYBEL21.th12.{u}))) ∧
    ((type_of% @WAYBEL21.reg_exists_complete_CLSubFrame.{u}) ∧ ((type_of% @WAYBEL21.th17.{u}) ∧
    (type_of% @WAYBEL21.th19.{u}))))) ∧ ((((type_of% @WAYBEL21.th20.{u}) ∧
    (type_of% @WAYBEL21.th21.{u})) ∧ ((type_of% @WAYBEL21.th22.{u}) ∧ ((type_of% @WAYBEL21.th23.{u})
    ∧ (type_of% @WAYBEL21.def2.{u})))) ∧ (((type_of% @WAYBEL21.reg_exists_monotone_antitone_net.{u})
    ∧ ((type_of% @WAYBEL21.th26.{u}) ∧ (type_of% @WAYBEL21.th31.{u}))) ∧
    ((type_of% @WAYBEL21.th34.{u}) ∧ ((type_of% @WAYBEL21.th47.{u}) ∧
    (type_of% @WAYBEL21.th54.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL21.exists_SemilatticeHomomorphism.{u}
    @WAYBEL21.th1.{u}) (And.intro @WAYBEL21.th3.{u} (And.intro @WAYBEL21.th6.{u}
    @WAYBEL21.th7.{u}))) (And.intro (And.intro @WAYBEL21.th9.{u} (And.intro @WAYBEL21.th11.{u}
    @WAYBEL21.th12.{u})) (And.intro @WAYBEL21.reg_exists_complete_CLSubFrame.{u} (And.intro
    @WAYBEL21.th17.{u} @WAYBEL21.th19.{u})))) (And.intro (And.intro (And.intro @WAYBEL21.th20.{u}
    @WAYBEL21.th21.{u}) (And.intro @WAYBEL21.th22.{u} (And.intro @WAYBEL21.th23.{u}
    @WAYBEL21.def2.{u}))) (And.intro (And.intro @WAYBEL21.reg_exists_monotone_antitone_net.{u}
    (And.intro @WAYBEL21.th26.{u} @WAYBEL21.th31.{u})) (And.intro @WAYBEL21.th34.{u} (And.intro
    @WAYBEL21.th47.{u} @WAYBEL21.th54.{u})))))

/-- Conjunction of the 2 frontier theorems of WAYBEL22. -/
theorem article_WAYBEL22 : ((type_of% @WAYBEL22.th12.{u}) ∧ (type_of% @WAYBEL22.th18.{u})) :=
  (And.intro @WAYBEL22.th12.{u} @WAYBEL22.th18.{u})

/-- Conjunction of the 52 frontier theorems of WAYBEL23. -/
theorem article_WAYBEL23 : ((((((type_of% @WAYBEL23.union_Ids_subset.{u}) ∧
    ((type_of% @WAYBEL23.lm1.{u}) ∧ (type_of% @WAYBEL23.th2.{u}))) ∧ ((type_of% @WAYBEL23.th4.{u}) ∧
    ((type_of% @WAYBEL23.th9.{u}) ∧ (type_of% @WAYBEL23.th10.{u})))) ∧
    (((type_of% @WAYBEL23.th13.{u}) ∧ ((type_of% @WAYBEL23.th14.{u}) ∧
    (type_of% @WAYBEL23.reg_infsClosed_meetClosed.{u}))) ∧
    (((type_of% @WAYBEL23.reg_supsClosed_joinClosed.{u}) ∧
    (type_of% @WAYBEL23.reg_exists_infsClosed_supsClosed.{u})) ∧ ((type_of% @WAYBEL23.th15.{u}) ∧
    (type_of% @WAYBEL23.th16.{u}))))) ∧ ((((type_of% @WAYBEL23.th17.{u}) ∧
    ((type_of% @WAYBEL23.th18.{u}) ∧ (type_of% @WAYBEL23.th19.{u}))) ∧
    ((type_of% @WAYBEL23.th20.{u}) ∧ ((type_of% @WAYBEL23.reg_subrelstr_withInfima.{u}) ∧
    (type_of% @WAYBEL23.th27.{u})))) ∧ (((type_of% @WAYBEL23.th28.{u}) ∧
    ((type_of% @WAYBEL23.reg_meetClosed_filtered.{u}) ∧
    (type_of% @WAYBEL23.reg_joinClosed_directed.{u}))) ∧ (((type_of% @WAYBEL23.th31.{u}) ∧
    (type_of% @WAYBEL23.th32.{u})) ∧ ((type_of% @WAYBEL23.th34.{u}) ∧
    (type_of% @WAYBEL23.th35.{u})))))) ∧ (((((type_of% @WAYBEL23.th36.{u}) ∧
    ((type_of% @WAYBEL23.th37.{u}) ∧ (type_of% @WAYBEL23.th38.{u}))) ∧
    ((type_of% @WAYBEL23.th40.{u}) ∧ ((type_of% @WAYBEL23.th41.{u}) ∧
    (type_of% @WAYBEL23.weight_isCardinal.{u})))) ∧ (((type_of% @WAYBEL23.reg_withTop_nonempty.{u})
    ∧ ((type_of% @WAYBEL23.reg_CLBasis_nonempty.{u}) ∧
    (type_of% @WAYBEL23.reg_subrelstr_reflexive.{u}))) ∧
    (((type_of% @WAYBEL23.reg_subrelstr_transitive.{u}) ∧
    (type_of% @WAYBEL23.reg_subrelstr_antisymmetric.{u})) ∧ ((type_of% @WAYBEL23.th52.{u}) ∧
    (type_of% @WAYBEL23.th54.{u}))))) ∧ ((((type_of% @WAYBEL23.th55.{u}) ∧
    ((type_of% @WAYBEL23.th57.{u}) ∧ (type_of% @WAYBEL23.reg_supMap_monotone.{u}))) ∧
    ((type_of% @WAYBEL23.reg_idsMap_monotone.{u}) ∧ ((type_of% @WAYBEL23.reg_baseMapFn_monotone.{u})
    ∧ (type_of% @WAYBEL23.th61.{u})))) ∧ (((type_of% @WAYBEL23.th62.{u}) ∧
    ((type_of% @WAYBEL23.th67.{u}) ∧ (type_of% @WAYBEL23.reg_supMap_infs_sups.{u}))) ∧
    (((type_of% @WAYBEL23.th68.{u}) ∧ (type_of% @WAYBEL23.th72.{u})) ∧
    ((type_of% @WAYBEL23.th73.{u}) ∧ (type_of% @WAYBEL23.th74.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @WAYBEL23.union_Ids_subset.{u} (And.intro
    @WAYBEL23.lm1.{u} @WAYBEL23.th2.{u})) (And.intro @WAYBEL23.th4.{u} (And.intro @WAYBEL23.th9.{u}
    @WAYBEL23.th10.{u}))) (And.intro (And.intro @WAYBEL23.th13.{u} (And.intro @WAYBEL23.th14.{u}
    @WAYBEL23.reg_infsClosed_meetClosed.{u})) (And.intro (And.intro
    @WAYBEL23.reg_supsClosed_joinClosed.{u} @WAYBEL23.reg_exists_infsClosed_supsClosed.{u})
    (And.intro @WAYBEL23.th15.{u} @WAYBEL23.th16.{u})))) (And.intro (And.intro (And.intro
    @WAYBEL23.th17.{u} (And.intro @WAYBEL23.th18.{u} @WAYBEL23.th19.{u})) (And.intro
    @WAYBEL23.th20.{u} (And.intro @WAYBEL23.reg_subrelstr_withInfima.{u} @WAYBEL23.th27.{u})))
    (And.intro (And.intro @WAYBEL23.th28.{u} (And.intro @WAYBEL23.reg_meetClosed_filtered.{u}
    @WAYBEL23.reg_joinClosed_directed.{u})) (And.intro (And.intro @WAYBEL23.th31.{u}
    @WAYBEL23.th32.{u}) (And.intro @WAYBEL23.th34.{u} @WAYBEL23.th35.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @WAYBEL23.th36.{u} (And.intro @WAYBEL23.th37.{u} @WAYBEL23.th38.{u}))
    (And.intro @WAYBEL23.th40.{u} (And.intro @WAYBEL23.th41.{u} @WAYBEL23.weight_isCardinal.{u})))
    (And.intro (And.intro @WAYBEL23.reg_withTop_nonempty.{u} (And.intro
    @WAYBEL23.reg_CLBasis_nonempty.{u} @WAYBEL23.reg_subrelstr_reflexive.{u})) (And.intro (And.intro
    @WAYBEL23.reg_subrelstr_transitive.{u} @WAYBEL23.reg_subrelstr_antisymmetric.{u}) (And.intro
    @WAYBEL23.th52.{u} @WAYBEL23.th54.{u})))) (And.intro (And.intro (And.intro @WAYBEL23.th55.{u}
    (And.intro @WAYBEL23.th57.{u} @WAYBEL23.reg_supMap_monotone.{u})) (And.intro
    @WAYBEL23.reg_idsMap_monotone.{u} (And.intro @WAYBEL23.reg_baseMapFn_monotone.{u}
    @WAYBEL23.th61.{u}))) (And.intro (And.intro @WAYBEL23.th62.{u} (And.intro @WAYBEL23.th67.{u}
    @WAYBEL23.reg_supMap_infs_sups.{u})) (And.intro (And.intro @WAYBEL23.th68.{u}
    @WAYBEL23.th72.{u}) (And.intro @WAYBEL23.th73.{u} @WAYBEL23.th74.{u}))))))

/-- Conjunction of the 18 frontier theorems of YELLOW15. -/
theorem article_YELLOW15 : (((((type_of% @YELLOW15.th7.{u}) ∧ (type_of% @YELLOW15.th8.{u})) ∧
    ((type_of% @YELLOW15.th9.{u}) ∧ (type_of% @YELLOW15.th10.{u}))) ∧
    (((type_of% @YELLOW15.th11.{u}) ∧ (type_of% @YELLOW15.th12.{u})) ∧
    ((type_of% @YELLOW15.th13.{u}) ∧ ((type_of% @YELLOW15.th14.{u}) ∧
    (type_of% @YELLOW15.th15.{u}))))) ∧ ((((type_of% @YELLOW15.reg_finseq_boolean_valued.{u}) ∧
    (type_of% @YELLOW15.Components_def2.{u})) ∧ ((type_of% @YELLOW15.reg_Components_finite.{u}) ∧
    (type_of% @YELLOW15.th17.{u}))) ∧ (((type_of% @YELLOW15.th20.{u}) ∧
    (type_of% @YELLOW15.th21.{u})) ∧ ((type_of% @YELLOW15.th22.{u}) ∧
    ((type_of% @YELLOW15.reg_carrier_closed_bounded.{u}) ∧ (type_of% @YELLOW15.th29.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW15.th7.{u} @YELLOW15.th8.{u}) (And.intro
    @YELLOW15.th9.{u} @YELLOW15.th10.{u})) (And.intro (And.intro @YELLOW15.th11.{u}
    @YELLOW15.th12.{u}) (And.intro @YELLOW15.th13.{u} (And.intro @YELLOW15.th14.{u}
    @YELLOW15.th15.{u})))) (And.intro (And.intro (And.intro @YELLOW15.reg_finseq_boolean_valued.{u}
    @YELLOW15.Components_def2.{u}) (And.intro @YELLOW15.reg_Components_finite.{u}
    @YELLOW15.th17.{u})) (And.intro (And.intro @YELLOW15.th20.{u} @YELLOW15.th21.{u}) (And.intro
    @YELLOW15.th22.{u} (And.intro @YELLOW15.reg_carrier_closed_bounded.{u} @YELLOW15.th29.{u})))))

/-- Conjunction of the 21 frontier theorems of YELLOW18. -/
theorem article_YELLOW18 : (((((type_of% @YELLOW18.reg_funcYielding_triple.{u}) ∧
    (type_of% @YELLOW18.areEquivalent_refl.{u})) ∧ ((type_of% @YELLOW18.th13.{u}) ∧
    ((type_of% @YELLOW18.th14.{u}) ∧ (type_of% @YELLOW18.reg_dualizingFunc_opp_inv_bijective.{u}))))
    ∧ (((type_of% @YELLOW18.th16.{u}) ∧ (type_of% @YELLOW18.th18.{u})) ∧
    ((type_of% @YELLOW18.th19.{u}) ∧ ((type_of% @YELLOW18.th22.{u}) ∧
    (type_of% @YELLOW18.areDual_symm.{u}))))) ∧ ((((type_of% @YELLOW18.th26.{u}) ∧
    (type_of% @YELLOW18.th27.{u})) ∧ ((type_of% @YELLOW18.th28.{u}) ∧ ((type_of% @YELLOW18.th29.{u})
    ∧ (type_of% @YELLOW18.carrierOf_otherwise.{u})))) ∧
    (((type_of% @YELLOW18.reg_exists_concrete_quasiFunctional_category.{u}) ∧
    ((type_of% @YELLOW18.sch_ConcreteCategoryUniq3.{u}) ∧ (type_of% @YELLOW18.th42.{u}))) ∧
    ((type_of% @YELLOW18.sch_NonUniqMSFunctionEx.{u}) ∧
    ((type_of% @YELLOW18.Concretization_uniq.{u}) ∧ (type_of% @YELLOW18.th46.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW18.reg_funcYielding_triple.{u}
    @YELLOW18.areEquivalent_refl.{u}) (And.intro @YELLOW18.th13.{u} (And.intro @YELLOW18.th14.{u}
    @YELLOW18.reg_dualizingFunc_opp_inv_bijective.{u}))) (And.intro (And.intro @YELLOW18.th16.{u}
    @YELLOW18.th18.{u}) (And.intro @YELLOW18.th19.{u} (And.intro @YELLOW18.th22.{u}
    @YELLOW18.areDual_symm.{u})))) (And.intro (And.intro (And.intro @YELLOW18.th26.{u}
    @YELLOW18.th27.{u}) (And.intro @YELLOW18.th28.{u} (And.intro @YELLOW18.th29.{u}
    @YELLOW18.carrierOf_otherwise.{u}))) (And.intro (And.intro
    @YELLOW18.reg_exists_concrete_quasiFunctional_category.{u} (And.intro
    @YELLOW18.sch_ConcreteCategoryUniq3.{u} @YELLOW18.th42.{u})) (And.intro
    @YELLOW18.sch_NonUniqMSFunctionEx.{u} (And.intro @YELLOW18.Concretization_uniq.{u}
    @YELLOW18.th46.{u})))))

/-- Conjunction of the 32 frontier theorems of YELLOW20. -/
theorem article_YELLOW20 : ((((((type_of% @YELLOW20.th6.{u}) ∧ (type_of% @YELLOW20.th8.{u})) ∧
    ((type_of% @YELLOW20.th9.{u}) ∧ (type_of% @YELLOW20.th12.{u}))) ∧
    (((type_of% @YELLOW20.th13.{u}) ∧ (type_of% @YELLOW20.th19.{u})) ∧
    ((type_of% @YELLOW20.sch_FullSubcategoryUniq.{u}) ∧
    (type_of% @YELLOW20.reg_apply2_isFunction.{u})))) ∧
    ((((type_of% @YELLOW20.def5_restrict_covariant.{u}) ∧
    (type_of% @YELLOW20.def6_restrict_contravariant.{u})) ∧ ((type_of% @YELLOW20.th28.{u}) ∧
    (type_of% @YELLOW20.th29.{u}))) ∧ (((type_of% @YELLOW20.th30.{u}) ∧
    (type_of% @YELLOW20.th37.{u})) ∧ ((type_of% @YELLOW20.th38.{u}) ∧
    (type_of% @YELLOW20.th39.{u}))))) ∧ (((((type_of% @YELLOW20.th40.{u}) ∧
    (type_of% @YELLOW20.th41.{u})) ∧ ((type_of% @YELLOW20.th42.{u}) ∧
    (type_of% @YELLOW20.th43.{u}))) ∧ (((type_of% @YELLOW20.th44.{u}) ∧
    (type_of% @YELLOW20.th45.{u})) ∧ ((type_of% @YELLOW20.th46.{u}) ∧
    (type_of% @YELLOW20.th49.{u})))) ∧ ((((type_of% @YELLOW20.th50.{u}) ∧
    (type_of% @YELLOW20.th51.{u})) ∧ ((type_of% @YELLOW20.th52.{u}) ∧
    (type_of% @YELLOW20.th53.{u}))) ∧ (((type_of% @YELLOW20.th54.{u}) ∧
    (type_of% @YELLOW20.th55.{u})) ∧ ((type_of% @YELLOW20.th56.{u}) ∧
    (type_of% @YELLOW20.th57.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @YELLOW20.th6.{u} @YELLOW20.th8.{u})
    (And.intro @YELLOW20.th9.{u} @YELLOW20.th12.{u})) (And.intro (And.intro @YELLOW20.th13.{u}
    @YELLOW20.th19.{u}) (And.intro @YELLOW20.sch_FullSubcategoryUniq.{u}
    @YELLOW20.reg_apply2_isFunction.{u}))) (And.intro (And.intro (And.intro
    @YELLOW20.def5_restrict_covariant.{u} @YELLOW20.def6_restrict_contravariant.{u}) (And.intro
    @YELLOW20.th28.{u} @YELLOW20.th29.{u})) (And.intro (And.intro @YELLOW20.th30.{u}
    @YELLOW20.th37.{u}) (And.intro @YELLOW20.th38.{u} @YELLOW20.th39.{u})))) (And.intro (And.intro
    (And.intro (And.intro @YELLOW20.th40.{u} @YELLOW20.th41.{u}) (And.intro @YELLOW20.th42.{u}
    @YELLOW20.th43.{u})) (And.intro (And.intro @YELLOW20.th44.{u} @YELLOW20.th45.{u}) (And.intro
    @YELLOW20.th46.{u} @YELLOW20.th49.{u}))) (And.intro (And.intro (And.intro @YELLOW20.th50.{u}
    @YELLOW20.th51.{u}) (And.intro @YELLOW20.th52.{u} @YELLOW20.th53.{u})) (And.intro (And.intro
    @YELLOW20.th54.{u} @YELLOW20.th55.{u}) (And.intro @YELLOW20.th56.{u} @YELLOW20.th57.{u})))))

/-- Conjunction of the 18 frontier theorems of FRECHET2. -/
theorem article_FRECHET2 : (((((type_of% @FRECHET2.th1.{u}) ∧ (type_of% @FRECHET2.th5.{u})) ∧
    ((type_of% @FRECHET2.th7.{u}) ∧ (type_of% @FRECHET2.th8.{u}))) ∧ (((type_of% @FRECHET2.th10.{u})
    ∧ (type_of% @FRECHET2.th12.{u})) ∧ ((type_of% @FRECHET2.th23.{u}) ∧
    ((type_of% @FRECHET2.th26.{u}) ∧ (type_of% @FRECHET2.th27.{u}))))) ∧
    ((((type_of% @FRECHET2.th29.{u}) ∧ (type_of% @FRECHET2.th30.{u})) ∧
    ((type_of% @FRECHET2.th32.{u}) ∧ (type_of% @FRECHET2.th34.{u}))) ∧
    (((type_of% @FRECHET2.th41.{u}) ∧ (type_of% @FRECHET2.th42.{u})) ∧
    ((type_of% @FRECHET2.th43.{u}) ∧ ((type_of% @FRECHET2.th44.{u}) ∧
    (type_of% @FRECHET2.th45.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @FRECHET2.th1.{u} @FRECHET2.th5.{u}) (And.intro
    @FRECHET2.th7.{u} @FRECHET2.th8.{u})) (And.intro (And.intro @FRECHET2.th10.{u}
    @FRECHET2.th12.{u}) (And.intro @FRECHET2.th23.{u} (And.intro @FRECHET2.th26.{u}
    @FRECHET2.th27.{u})))) (And.intro (And.intro (And.intro @FRECHET2.th29.{u} @FRECHET2.th30.{u})
    (And.intro @FRECHET2.th32.{u} @FRECHET2.th34.{u})) (And.intro (And.intro @FRECHET2.th41.{u}
    @FRECHET2.th42.{u}) (And.intro @FRECHET2.th43.{u} (And.intro @FRECHET2.th44.{u}
    @FRECHET2.th45.{u})))))

/-- Conjunction of the 25 frontier theorems of WAYBEL24. -/
theorem article_WAYBEL24 : (((((type_of% @WAYBEL24.th1.{u}) ∧
    ((type_of% @WAYBEL24.reg_const_monotone.{u}) ∧ (type_of% @WAYBEL24.th2.{u}))) ∧
    ((type_of% @WAYBEL24.th3.{u}) ∧ ((type_of% @WAYBEL24.sch_FuncFraenkelSL.{u}) ∧
    (type_of% @WAYBEL24.sch_Fraenkel6A.{u})))) ∧ (((type_of% @WAYBEL24.th5.{u}) ∧
    ((type_of% @WAYBEL24.th6.{u}) ∧ (type_of% @WAYBEL24.th9.{u}))) ∧
    ((type_of% @WAYBEL24.reg_antitone_exists.{u}) ∧ ((type_of% @WAYBEL24.reg_Proj1_monotone.{u}) ∧
    (type_of% @WAYBEL24.reg_Proj2_monotone.{u}))))) ∧ ((((type_of% @WAYBEL24.reg_Proj1_antitone.{u})
    ∧ ((type_of% @WAYBEL24.reg_Proj2_antitone.{u}) ∧ (type_of% @WAYBEL24.th13.{u}))) ∧
    ((type_of% @WAYBEL24.def3_unique.{u}) ∧
    ((type_of% @WAYBEL24.reg_powerRelStr_constitutedFunctions.{u}) ∧
    (type_of% @WAYBEL24.th22.{u})))) ∧ (((type_of% @WAYBEL24.th23.{u}) ∧
    ((type_of% @WAYBEL24.th24.{u}) ∧ (type_of% @WAYBEL24.lm1.{u}))) ∧
    (((type_of% @WAYBEL24.th34.{u}) ∧ (type_of% @WAYBEL24.reg_ContMaps_complete.{u})) ∧
    ((type_of% @WAYBEL24.th36.{u}) ∧ (type_of% @WAYBEL24.th37.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL24.th1.{u} (And.intro
    @WAYBEL24.reg_const_monotone.{u} @WAYBEL24.th2.{u})) (And.intro @WAYBEL24.th3.{u} (And.intro
    @WAYBEL24.sch_FuncFraenkelSL.{u} @WAYBEL24.sch_Fraenkel6A.{u}))) (And.intro (And.intro
    @WAYBEL24.th5.{u} (And.intro @WAYBEL24.th6.{u} @WAYBEL24.th9.{u})) (And.intro
    @WAYBEL24.reg_antitone_exists.{u} (And.intro @WAYBEL24.reg_Proj1_monotone.{u}
    @WAYBEL24.reg_Proj2_monotone.{u})))) (And.intro (And.intro (And.intro
    @WAYBEL24.reg_Proj1_antitone.{u} (And.intro @WAYBEL24.reg_Proj2_antitone.{u}
    @WAYBEL24.th13.{u})) (And.intro @WAYBEL24.def3_unique.{u} (And.intro
    @WAYBEL24.reg_powerRelStr_constitutedFunctions.{u} @WAYBEL24.th22.{u}))) (And.intro (And.intro
    @WAYBEL24.th23.{u} (And.intro @WAYBEL24.th24.{u} @WAYBEL24.lm1.{u})) (And.intro (And.intro
    @WAYBEL24.th34.{u} @WAYBEL24.reg_ContMaps_complete.{u}) (And.intro @WAYBEL24.th36.{u}
    @WAYBEL24.th37.{u})))))

/-- Conjunction of the 31 frontier theorems of YELLOW14. -/
theorem article_YELLOW14 : (((((type_of% @YELLOW14.th1.{u}) ∧ ((type_of% @YELLOW14.th2.{u}) ∧
    (type_of% @YELLOW14.th5.{u}))) ∧ (((type_of% @YELLOW14.th6.{u}) ∧
    (type_of% @YELLOW14.def1_redef.{u})) ∧
    ((type_of% @YELLOW14.reg_exists_nonempty_constitutedFunctions_OneSorted.{u}) ∧
    (type_of% @YELLOW14.reg_exists_nonempty_constitutedFunctions_RelStr.{u})))) ∧
    ((((type_of% @YELLOW14.reg_exists_nonempty_functionYielding_NetStr.{u}) ∧
    (type_of% @YELLOW14.reg_exists_functionYielding_net.{u})) ∧
    ((type_of% @YELLOW14.reg_rng_netmap_nonempty.{u}) ∧ (type_of% @YELLOW14.th7.{u}))) ∧
    (((type_of% @YELLOW14.th8.{u}) ∧ (type_of% @YELLOW14.def3_redef.{u})) ∧
    ((type_of% @YELLOW14.th13.{u}) ∧ (type_of% @YELLOW14.th14.{u}))))) ∧
    (((((type_of% @YELLOW14.th15.{u}) ∧ (type_of% @YELLOW14.th17.{u})) ∧
    ((type_of% @YELLOW14.th19.{u}) ∧ (type_of% @YELLOW14.reg_scott_open_iff.{u}))) ∧
    (((type_of% @YELLOW14.th22.{u}) ∧ (type_of% @YELLOW14.th23.{u})) ∧
    ((type_of% @YELLOW14.th24.{u}) ∧ (type_of% @YELLOW14.th25.{u})))) ∧
    ((((type_of% @YELLOW14.th26.{u}) ∧ (type_of% @YELLOW14.th27.{u})) ∧
    ((type_of% @YELLOW14.th28.{u}) ∧ (type_of% @YELLOW14.th32.{u}))) ∧
    (((type_of% @YELLOW14.th34.{u}) ∧ (type_of% @YELLOW14.reg_incl_continuous.{u})) ∧
    ((type_of% @YELLOW14.th36.{u}) ∧ (type_of% @YELLOW14.reg_productConst_T1.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW14.th1.{u} (And.intro @YELLOW14.th2.{u}
    @YELLOW14.th5.{u})) (And.intro (And.intro @YELLOW14.th6.{u} @YELLOW14.def1_redef.{u}) (And.intro
    @YELLOW14.reg_exists_nonempty_constitutedFunctions_OneSorted.{u}
    @YELLOW14.reg_exists_nonempty_constitutedFunctions_RelStr.{u}))) (And.intro (And.intro
    (And.intro @YELLOW14.reg_exists_nonempty_functionYielding_NetStr.{u}
    @YELLOW14.reg_exists_functionYielding_net.{u}) (And.intro @YELLOW14.reg_rng_netmap_nonempty.{u}
    @YELLOW14.th7.{u})) (And.intro (And.intro @YELLOW14.th8.{u} @YELLOW14.def3_redef.{u}) (And.intro
    @YELLOW14.th13.{u} @YELLOW14.th14.{u})))) (And.intro (And.intro (And.intro (And.intro
    @YELLOW14.th15.{u} @YELLOW14.th17.{u}) (And.intro @YELLOW14.th19.{u}
    @YELLOW14.reg_scott_open_iff.{u})) (And.intro (And.intro @YELLOW14.th22.{u} @YELLOW14.th23.{u})
    (And.intro @YELLOW14.th24.{u} @YELLOW14.th25.{u}))) (And.intro (And.intro (And.intro
    @YELLOW14.th26.{u} @YELLOW14.th27.{u}) (And.intro @YELLOW14.th28.{u} @YELLOW14.th32.{u}))
    (And.intro (And.intro @YELLOW14.th34.{u} @YELLOW14.reg_incl_continuous.{u}) (And.intro
    @YELLOW14.th36.{u} @YELLOW14.reg_productConst_T1.{u})))))

/-- Conjunction of the 29 frontier theorems of WAYBEL25. -/
theorem article_WAYBEL25 : (((((type_of% @WAYBEL25.th1.{u}) ∧
    ((type_of% @WAYBEL25.reg_Sierpinski_non_T1.{u}) ∧
    (type_of% @WAYBEL25.reg_exists_injective_T0.{u}))) ∧ (((type_of% @WAYBEL25.th7.{u}) ∧
    (type_of% @WAYBEL25.th8.{u})) ∧ ((type_of% @WAYBEL25.th10.{u}) ∧
    (type_of% @WAYBEL25.th11.{u})))) ∧ (((type_of% @WAYBEL25.reg_TopStruct_injective.{u}) ∧
    ((type_of% @WAYBEL25.lm1.{u}) ∧ (type_of% @WAYBEL25.reg_Omega_empty.{u}))) ∧
    (((type_of% @WAYBEL25.reg_Omega_nonempty.{u}) ∧ (type_of% @WAYBEL25.reg_Omega_isTopSpace.{u})) ∧
    ((type_of% @WAYBEL25.th13.{u}) ∧ (type_of% @WAYBEL25.reg_Omega_complete.{u}))))) ∧
    ((((type_of% @WAYBEL25.lm3.{u}) ∧
    ((type_of% @WAYBEL25.reg_Cl_singleton_nonempty_lower_directed.{u}) ∧
    (type_of% @WAYBEL25.reg_net_ContMaps_FunctionYielding.{u}))) ∧ (((type_of% @WAYBEL25.def3.{u}) ∧
    (type_of% @WAYBEL25.commuteNet_isNet.{u})) ∧ ((type_of% @WAYBEL25.lm6.{u}) ∧
    (type_of% @WAYBEL25.reg_trivial_monotoneConvergence.{u})))) ∧ ((((type_of% @WAYBEL25.th28.{u}) ∧
    (type_of% @WAYBEL25.reg_Scott_TopAugmentation_monotoneConvergence.{u})) ∧
    ((type_of% @WAYBEL25.th30.{u}) ∧ (type_of% @WAYBEL25.th33.{u}))) ∧
    (((type_of% @WAYBEL25.th34.{u}) ∧ (type_of% @WAYBEL25.th38.{u})) ∧
    ((type_of% @WAYBEL25.th39.{u}) ∧ (type_of% @WAYBEL25.th43.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL25.th1.{u} (And.intro
    @WAYBEL25.reg_Sierpinski_non_T1.{u} @WAYBEL25.reg_exists_injective_T0.{u})) (And.intro
    (And.intro @WAYBEL25.th7.{u} @WAYBEL25.th8.{u}) (And.intro @WAYBEL25.th10.{u}
    @WAYBEL25.th11.{u}))) (And.intro (And.intro @WAYBEL25.reg_TopStruct_injective.{u} (And.intro
    @WAYBEL25.lm1.{u} @WAYBEL25.reg_Omega_empty.{u})) (And.intro (And.intro
    @WAYBEL25.reg_Omega_nonempty.{u} @WAYBEL25.reg_Omega_isTopSpace.{u}) (And.intro
    @WAYBEL25.th13.{u} @WAYBEL25.reg_Omega_complete.{u})))) (And.intro (And.intro (And.intro
    @WAYBEL25.lm3.{u} (And.intro @WAYBEL25.reg_Cl_singleton_nonempty_lower_directed.{u}
    @WAYBEL25.reg_net_ContMaps_FunctionYielding.{u})) (And.intro (And.intro @WAYBEL25.def3.{u}
    @WAYBEL25.commuteNet_isNet.{u}) (And.intro @WAYBEL25.lm6.{u}
    @WAYBEL25.reg_trivial_monotoneConvergence.{u}))) (And.intro (And.intro (And.intro
    @WAYBEL25.th28.{u} @WAYBEL25.reg_Scott_TopAugmentation_monotoneConvergence.{u}) (And.intro
    @WAYBEL25.th30.{u} @WAYBEL25.th33.{u})) (And.intro (And.intro @WAYBEL25.th34.{u}
    @WAYBEL25.th38.{u}) (And.intro @WAYBEL25.th39.{u} @WAYBEL25.th43.{u})))))

/-- Conjunction of the 23 frontier theorems of YELLOW16. -/
theorem article_YELLOW16 : (((((type_of% @YELLOW16.th2.{u}) ∧ (type_of% @YELLOW16.th3.{u})) ∧
    ((type_of% @YELLOW16.th4.{u}) ∧ ((type_of% @YELLOW16.reg_exists_idempotent.{u}) ∧
    (type_of% @YELLOW16.th9.{u})))) ∧ (((type_of% @YELLOW16.th11.{u}) ∧
    ((type_of% @YELLOW16.th17.{u}) ∧ (type_of% @YELLOW16.th23.{u}))) ∧
    ((type_of% @YELLOW16.th24.{u}) ∧ ((type_of% @YELLOW16.th25.{u}) ∧
    (type_of% @YELLOW16.th27.{u}))))) ∧ ((((type_of% @YELLOW16.th28.{u}) ∧
    ((type_of% @YELLOW16.reg_exists_PosetYielding.{u}) ∧ (type_of% @YELLOW16.relAt_nonempty.{u}))) ∧
    ((type_of% @YELLOW16.th40.{u}) ∧ ((type_of% @YELLOW16.th41.{u}) ∧
    (type_of% @YELLOW16.sch_PowerInfsInheriting.{u})))) ∧ (((type_of% @YELLOW16.th42.{u}) ∧
    ((type_of% @YELLOW16.th43.{u}) ∧ (type_of% @YELLOW16.th44.{u}))) ∧
    ((type_of% @YELLOW16.th45.{u}) ∧ ((type_of% @YELLOW16.th51.{u}) ∧
    (type_of% @YELLOW16.th52.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW16.th2.{u} @YELLOW16.th3.{u}) (And.intro
    @YELLOW16.th4.{u} (And.intro @YELLOW16.reg_exists_idempotent.{u} @YELLOW16.th9.{u}))) (And.intro
    (And.intro @YELLOW16.th11.{u} (And.intro @YELLOW16.th17.{u} @YELLOW16.th23.{u})) (And.intro
    @YELLOW16.th24.{u} (And.intro @YELLOW16.th25.{u} @YELLOW16.th27.{u})))) (And.intro (And.intro
    (And.intro @YELLOW16.th28.{u} (And.intro @YELLOW16.reg_exists_PosetYielding.{u}
    @YELLOW16.relAt_nonempty.{u})) (And.intro @YELLOW16.th40.{u} (And.intro @YELLOW16.th41.{u}
    @YELLOW16.sch_PowerInfsInheriting.{u}))) (And.intro (And.intro @YELLOW16.th42.{u} (And.intro
    @YELLOW16.th43.{u} @YELLOW16.th44.{u})) (And.intro @YELLOW16.th45.{u} (And.intro
    @YELLOW16.th51.{u} @YELLOW16.th52.{u})))))

/-- Conjunction of the 9 frontier theorems of WAYBEL26. -/
theorem article_WAYBEL26 : ((((type_of% @WAYBEL26.th1.{u}) ∧ (type_of% @WAYBEL26.th7.{u})) ∧
    ((type_of% @WAYBEL26.th9.{u}) ∧ (type_of% @WAYBEL26.th17.{u}))) ∧
    (((type_of% @WAYBEL26.reg_exists_injective_monotoneConvergence.{u}) ∧
    (type_of% @WAYBEL26.reg_exists_nontrivial_complete_Scott.{u})) ∧ ((type_of% @WAYBEL26.th37.{u})
    ∧ ((type_of% @WAYBEL26.reg_union_disjoin_relation.{u}) ∧ (type_of% @WAYBEL26.th39.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL26.th1.{u} @WAYBEL26.th7.{u}) (And.intro @WAYBEL26.th9.{u}
    @WAYBEL26.th17.{u})) (And.intro (And.intro
    @WAYBEL26.reg_exists_injective_monotoneConvergence.{u}
    @WAYBEL26.reg_exists_nontrivial_complete_Scott.{u}) (And.intro @WAYBEL26.th37.{u} (And.intro
    @WAYBEL26.reg_union_disjoin_relation.{u} @WAYBEL26.th39.{u}))))

/-- Conjunction of the 24 frontier theorems of WAYBEL27. -/
theorem article_WAYBEL27 : (((((type_of% @WAYBEL27.reg_exists_currying.{u}) ∧
    ((type_of% @WAYBEL27.reg_restrict_uncurrying.{u}) ∧
    (type_of% @WAYBEL27.reg_restrict_currying.{u}))) ∧
    ((type_of% @WAYBEL27.reg_exists_uncurrying_funcs.{u}) ∧
    ((type_of% @WAYBEL27.reg_exists_currying_funcs.{u}) ∧ (type_of% @WAYBEL27.th3.{u})))) ∧
    (((type_of% @WAYBEL27.th4.{u}) ∧ ((type_of% @WAYBEL27.th5.{u}) ∧
    (type_of% @WAYBEL27.reg_carrier_functional.{u}))) ∧
    ((type_of% @WAYBEL27.reg_exists_nonempty_constituted_functions.{u}) ∧
    ((type_of% @WAYBEL27.reg_subrelstr_constituted_functions.{u}) ∧
    (type_of% @WAYBEL27.th10.{u}))))) ∧ ((((type_of% @WAYBEL27.th11.{u}) ∧
    ((type_of% @WAYBEL27.th15.{u}) ∧ (type_of% @WAYBEL27.th16.{u}))) ∧
    ((type_of% @WAYBEL27.th19.{u}) ∧ ((type_of% @WAYBEL27.th25.{u}) ∧
    (type_of% @WAYBEL27.def5.{u})))) ∧ (((type_of% @WAYBEL27.th28.{u}) ∧
    ((type_of% @WAYBEL27.th29.{u}) ∧ (type_of% @WAYBEL27.lm1.{u}))) ∧ ((type_of% @WAYBEL27.th43.{u})
    ∧ ((type_of% @WAYBEL27.th44.{u}) ∧ (type_of% @WAYBEL27.th47.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL27.reg_exists_currying.{u} (And.intro
    @WAYBEL27.reg_restrict_uncurrying.{u} @WAYBEL27.reg_restrict_currying.{u})) (And.intro
    @WAYBEL27.reg_exists_uncurrying_funcs.{u} (And.intro @WAYBEL27.reg_exists_currying_funcs.{u}
    @WAYBEL27.th3.{u}))) (And.intro (And.intro @WAYBEL27.th4.{u} (And.intro @WAYBEL27.th5.{u}
    @WAYBEL27.reg_carrier_functional.{u})) (And.intro
    @WAYBEL27.reg_exists_nonempty_constituted_functions.{u} (And.intro
    @WAYBEL27.reg_subrelstr_constituted_functions.{u} @WAYBEL27.th10.{u})))) (And.intro (And.intro
    (And.intro @WAYBEL27.th11.{u} (And.intro @WAYBEL27.th15.{u} @WAYBEL27.th16.{u})) (And.intro
    @WAYBEL27.th19.{u} (And.intro @WAYBEL27.th25.{u} @WAYBEL27.def5.{u}))) (And.intro (And.intro
    @WAYBEL27.th28.{u} (And.intro @WAYBEL27.th29.{u} @WAYBEL27.lm1.{u})) (And.intro
    @WAYBEL27.th43.{u} (And.intro @WAYBEL27.th44.{u} @WAYBEL27.th47.{u})))))

/-- Conjunction of the 17 frontier theorems of WAYBEL28. -/
theorem article_WAYBEL28 : (((((type_of% @WAYBEL28.th2.{u}) ∧
    (type_of% @WAYBEL28.reg_exists_directed_greaterOrEqualToId.{u})) ∧
    ((type_of% @WAYBEL28.reg_exists_reflexive_greaterOrEqualToId.{u}) ∧
    (type_of% @WAYBEL28.def2.{u}))) ∧ (((type_of% @WAYBEL28.th6.{u}) ∧ (type_of% @WAYBEL28.th7.{u}))
    ∧ ((type_of% @WAYBEL28.th8.{u}) ∧ (type_of% @WAYBEL28.reg_mkNet.{u})))) ∧
    ((((type_of% @WAYBEL28.th9.{u}) ∧ (type_of% @WAYBEL28.reg_reindex.{u})) ∧
    ((type_of% @WAYBEL28.th11.{u}) ∧ (type_of% @WAYBEL28.def_reindex_redef.{u}))) ∧
    (((type_of% @WAYBEL28.th15.{u}) ∧ (type_of% @WAYBEL28.th17.{u})) ∧
    ((type_of% @WAYBEL28.th18.{u}) ∧ ((type_of% @WAYBEL28.th19.{u}) ∧
    (type_of% @WAYBEL28.th30.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL28.th2.{u}
    @WAYBEL28.reg_exists_directed_greaterOrEqualToId.{u}) (And.intro
    @WAYBEL28.reg_exists_reflexive_greaterOrEqualToId.{u} @WAYBEL28.def2.{u})) (And.intro (And.intro
    @WAYBEL28.th6.{u} @WAYBEL28.th7.{u}) (And.intro @WAYBEL28.th8.{u} @WAYBEL28.reg_mkNet.{u})))
    (And.intro (And.intro (And.intro @WAYBEL28.th9.{u} @WAYBEL28.reg_reindex.{u}) (And.intro
    @WAYBEL28.th11.{u} @WAYBEL28.def_reindex_redef.{u})) (And.intro (And.intro @WAYBEL28.th15.{u}
    @WAYBEL28.th17.{u}) (And.intro @WAYBEL28.th18.{u} (And.intro @WAYBEL28.th19.{u}
    @WAYBEL28.th30.{u})))))

/-- Conjunction of the 26 frontier theorems of WAYBEL29. -/
theorem article_WAYBEL29 : (((((type_of% @WAYBEL29.th5.{u}) ∧ ((type_of% @WAYBEL29.th6.{u}) ∧
    (type_of% @WAYBEL29.th7.{u}))) ∧ ((type_of% @WAYBEL29.th10.{u}) ∧
    ((type_of% @WAYBEL29.reg_ContMaps_upComplete.{u}) ∧ (type_of% @WAYBEL29.th12.{u})))) ∧
    (((type_of% @WAYBEL29.reg_power_lowerBounded.{u}) ∧
    ((type_of% @WAYBEL29.reg_ContMaps_lowerBounded.{u}) ∧
    (type_of% @WAYBEL29.reg_TopAugmentation_upComplete.{u}))) ∧ (((type_of% @WAYBEL29.th14.{u}) ∧
    (type_of% @WAYBEL29.th16.{u})) ∧ ((type_of% @WAYBEL29.def2.{u}) ∧
    (type_of% @WAYBEL29.th17.{u}))))) ∧ ((((type_of% @WAYBEL29.th19.{u}) ∧
    ((type_of% @WAYBEL29.reg_alpha_inverse_isomorphic.{u}) ∧
    (type_of% @WAYBEL29.reg_oContMaps_Sierpinski_complete.{u}))) ∧ ((type_of% @WAYBEL29.th20.{u}) ∧
    ((type_of% @WAYBEL29.th21.{u}) ∧ (type_of% @WAYBEL29.reg_commute_bijective.{u})))) ∧
    (((type_of% @WAYBEL29.reg_commute_Sierpinski_isomorphic.{u}) ∧ ((type_of% @WAYBEL29.th24.{u}) ∧
    (type_of% @WAYBEL29.th26.{u}))) ∧ (((type_of% @WAYBEL29.th27.{u}) ∧
    (type_of% @WAYBEL29.th28.{u})) ∧ ((type_of% @WAYBEL29.th29.{u}) ∧
    (type_of% @WAYBEL29.th33.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL29.th5.{u} (And.intro @WAYBEL29.th6.{u}
    @WAYBEL29.th7.{u})) (And.intro @WAYBEL29.th10.{u} (And.intro
    @WAYBEL29.reg_ContMaps_upComplete.{u} @WAYBEL29.th12.{u}))) (And.intro (And.intro
    @WAYBEL29.reg_power_lowerBounded.{u} (And.intro @WAYBEL29.reg_ContMaps_lowerBounded.{u}
    @WAYBEL29.reg_TopAugmentation_upComplete.{u})) (And.intro (And.intro @WAYBEL29.th14.{u}
    @WAYBEL29.th16.{u}) (And.intro @WAYBEL29.def2.{u} @WAYBEL29.th17.{u})))) (And.intro (And.intro
    (And.intro @WAYBEL29.th19.{u} (And.intro @WAYBEL29.reg_alpha_inverse_isomorphic.{u}
    @WAYBEL29.reg_oContMaps_Sierpinski_complete.{u})) (And.intro @WAYBEL29.th20.{u} (And.intro
    @WAYBEL29.th21.{u} @WAYBEL29.reg_commute_bijective.{u}))) (And.intro (And.intro
    @WAYBEL29.reg_commute_Sierpinski_isomorphic.{u} (And.intro @WAYBEL29.th24.{u}
    @WAYBEL29.th26.{u})) (And.intro (And.intro @WAYBEL29.th27.{u} @WAYBEL29.th28.{u}) (And.intro
    @WAYBEL29.th29.{u} @WAYBEL29.th33.{u})))))

/-- Conjunction of the 30 frontier theorems of WAYBEL30. -/
theorem article_WAYBEL30 : (((((type_of% @WAYBEL30.reg_Ids_upComplete.{u}) ∧
    ((type_of% @WAYBEL30.reg_Ids_satisfyingMC.{u}) ∧
    (type_of% @WAYBEL30.reg_TopAugmentation_trivial.{u}))) ∧ (((type_of% @WAYBEL30.th5.{u}) ∧
    (type_of% @WAYBEL30.th6.{u})) ∧ ((type_of% @WAYBEL30.th7.{u}) ∧
    (type_of% @WAYBEL30.reg_lambda_nonempty.{u})))) ∧
    ((((type_of% @WAYBEL30.reg_Lawson_sigma_lambda_complete.{u}) ∧ (type_of% @WAYBEL30.th8.{u})) ∧
    ((type_of% @WAYBEL30.th11.{u}) ∧ (type_of% @WAYBEL30.reg_oneElement_Scott.{u}))) ∧
    (((type_of% @WAYBEL30.reg_trivial_Lawson.{u}) ∧
    (type_of% @WAYBEL30.reg_exists_continuous_meetContinuous_Scott.{u})) ∧
    ((type_of% @WAYBEL30.reg_exists_continuous_compact_Hausdorff_Lawson.{u}) ∧
    (type_of% @WAYBEL30.EmptySch.{u}))))) ∧ ((((type_of% @WAYBEL30.reg_uparrow_propertyS.{u}) ∧
    ((type_of% @WAYBEL30.th18.{u}) ∧ (type_of% @WAYBEL30.reg_meetMap_continuous.{u}))) ∧
    (((type_of% @WAYBEL30.th23.{u}) ∧ (type_of% @WAYBEL30.directedKernel_sub.{u})) ∧
    ((type_of% @WAYBEL30.reg_meetContinuous_Lawson_Hausdorff_continuous.{u}) ∧
    (type_of% @WAYBEL30.reg_compactSemilattices_small.{u})))) ∧
    ((((type_of% @WAYBEL30.reg_antiDiscrete_semilattices.{u}) ∧
    (type_of% @WAYBEL30.reg_oneElement_compactSemilattices.{u})) ∧
    ((type_of% @WAYBEL30.reg_exists_trivial_lower_TopLattice.{u}) ∧ (type_of% @WAYBEL30.th36.{u})))
    ∧ (((type_of% @WAYBEL30.th37.{u}) ∧ (type_of% @WAYBEL30.th38.{u})) ∧
    ((type_of% @WAYBEL30.th39.{u}) ∧
    (type_of% @WAYBEL30.reg_algebraic_Lawson_sigma_algebraic.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL30.reg_Ids_upComplete.{u} (And.intro
    @WAYBEL30.reg_Ids_satisfyingMC.{u} @WAYBEL30.reg_TopAugmentation_trivial.{u})) (And.intro
    (And.intro @WAYBEL30.th5.{u} @WAYBEL30.th6.{u}) (And.intro @WAYBEL30.th7.{u}
    @WAYBEL30.reg_lambda_nonempty.{u}))) (And.intro (And.intro (And.intro
    @WAYBEL30.reg_Lawson_sigma_lambda_complete.{u} @WAYBEL30.th8.{u}) (And.intro @WAYBEL30.th11.{u}
    @WAYBEL30.reg_oneElement_Scott.{u})) (And.intro (And.intro @WAYBEL30.reg_trivial_Lawson.{u}
    @WAYBEL30.reg_exists_continuous_meetContinuous_Scott.{u}) (And.intro
    @WAYBEL30.reg_exists_continuous_compact_Hausdorff_Lawson.{u} @WAYBEL30.EmptySch.{u}))))
    (And.intro (And.intro (And.intro @WAYBEL30.reg_uparrow_propertyS.{u} (And.intro
    @WAYBEL30.th18.{u} @WAYBEL30.reg_meetMap_continuous.{u})) (And.intro (And.intro
    @WAYBEL30.th23.{u} @WAYBEL30.directedKernel_sub.{u}) (And.intro
    @WAYBEL30.reg_meetContinuous_Lawson_Hausdorff_continuous.{u}
    @WAYBEL30.reg_compactSemilattices_small.{u}))) (And.intro (And.intro (And.intro
    @WAYBEL30.reg_antiDiscrete_semilattices.{u} @WAYBEL30.reg_oneElement_compactSemilattices.{u})
    (And.intro @WAYBEL30.reg_exists_trivial_lower_TopLattice.{u} @WAYBEL30.th36.{u})) (And.intro
    (And.intro @WAYBEL30.th37.{u} @WAYBEL30.th38.{u}) (And.intro @WAYBEL30.th39.{u}
    @WAYBEL30.reg_algebraic_Lawson_sigma_algebraic.{u})))))

/-- Conjunction of the 12 frontier theorems of WAYBEL31. -/
theorem article_WAYBEL31 : ((((type_of% @WAYBEL31.UparrowUnion.{u}) ∧
    ((type_of% @WAYBEL31.DownarrowUnion.{u}) ∧ (type_of% @WAYBEL31.def1.{u}))) ∧
    ((type_of% @WAYBEL31.reg_finite_arithmetic.{u}) ∧
    ((type_of% @WAYBEL31.reg_exists_finite_oneElement_lattice.{u}) ∧
    (type_of% @WAYBEL31.th14.{u})))) ∧ (((type_of% @WAYBEL31.th15.{u}) ∧
    ((type_of% @WAYBEL31.th18.{u}) ∧ (type_of% @WAYBEL31.th25.{u}))) ∧
    ((type_of% @WAYBEL31.th27.{u}) ∧ ((type_of% @WAYBEL31.th28.{u}) ∧
    (type_of% @WAYBEL31.th29.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL31.UparrowUnion.{u} (And.intro
    @WAYBEL31.DownarrowUnion.{u} @WAYBEL31.def1.{u})) (And.intro @WAYBEL31.reg_finite_arithmetic.{u}
    (And.intro @WAYBEL31.reg_exists_finite_oneElement_lattice.{u} @WAYBEL31.th14.{u}))) (And.intro
    (And.intro @WAYBEL31.th15.{u} (And.intro @WAYBEL31.th18.{u} @WAYBEL31.th25.{u})) (And.intro
    @WAYBEL31.th27.{u} (And.intro @WAYBEL31.th28.{u} @WAYBEL31.th29.{u}))))

/-- Conjunction of the 8 frontier theorems of LATTICE7. -/
theorem article_LATTICE7 : ((((type_of% @LATTICE7.def1.{u}) ∧
    (type_of% @LATTICE7.reg_exists_nonempty_chain.{u})) ∧ ((type_of% @LATTICE7.th6.{u}) ∧
    (type_of% @LATTICE7.th7.{u}))) ∧ (((type_of% @LATTICE7.def8.{u}) ∧
    (type_of% @LATTICE7.reg_exists_nonempty_ringOfSets.{u})) ∧ ((type_of% @LATTICE7.th16.{u}) ∧
    (type_of% @LATTICE7.reg_exists_finite_distributive_lattice.{u})))) :=
  (And.intro (And.intro (And.intro @LATTICE7.def1.{u} @LATTICE7.reg_exists_nonempty_chain.{u})
    (And.intro @LATTICE7.th6.{u} @LATTICE7.th7.{u})) (And.intro (And.intro @LATTICE7.def8.{u}
    @LATTICE7.reg_exists_nonempty_ringOfSets.{u}) (And.intro @LATTICE7.th16.{u}
    @LATTICE7.reg_exists_finite_distributive_lattice.{u})))

/-- Conjunction of the 4 frontier theorems of YELLOW17. -/
theorem article_YELLOW17 : (((type_of% @YELLOW17.th3.{u}) ∧ (type_of% @YELLOW17.th8.{u})) ∧
    ((type_of% @YELLOW17.th9.{u}) ∧ (type_of% @YELLOW17.th23.{u}))) :=
  (And.intro (And.intro @YELLOW17.th3.{u} @YELLOW17.th8.{u}) (And.intro @YELLOW17.th9.{u}
    @YELLOW17.th23.{u}))

/-- Conjunction of the 27 frontier theorems of WAYBEL32. -/
theorem article_WAYBEL32 : (((((type_of% @WAYBEL32.reg_exists_Scott_upComplete_TopLattice.{u}) ∧
    ((type_of% @WAYBEL32.reg_exists_upper_trivial_upComplete_TopLattice.{u}) ∧
    (type_of% @WAYBEL32.th2.{u}))) ∧ ((type_of% @WAYBEL32.reg_Scott_to_correct.{u}) ∧
    ((type_of% @WAYBEL32.reg_exists_Scott_correct.{u}) ∧ (type_of% @WAYBEL32.th8.{u})))) ∧
    (((type_of% @WAYBEL32.reg_exists_Scott_sigma.{u}) ∧ ((type_of% @WAYBEL32.th12.{u}) ∧
    (type_of% @WAYBEL32.th13.{u}))) ∧ (((type_of% @WAYBEL32.reg_TopAugmentation_upComplete.{u}) ∧
    (type_of% @WAYBEL32.th15.{u})) ∧ ((type_of% @WAYBEL32.th16.{u}) ∧
    (type_of% @WAYBEL32.reg_lower_propertyS.{u}))))) ∧ ((((type_of% @WAYBEL32.th18.{u}) ∧
    ((type_of% @WAYBEL32.th20.{u}) ∧ (type_of% @WAYBEL32.reg_exists_orderConsistent_correct.{u}))) ∧
    (((type_of% @WAYBEL32.reg_exists_orderConsistent_complete_TopLattice.{u}) ∧
    (type_of% @WAYBEL32.th22.{u})) ∧ ((type_of% @WAYBEL32.def3.{u}) ∧
    (type_of% @WAYBEL32.reg_netOfMap_transitive.{u})))) ∧
    (((type_of% @WAYBEL32.reg_netOfMap_directed.{u}) ∧ ((type_of% @WAYBEL32.def4.{u}) ∧
    (type_of% @WAYBEL32.reg_infNet_transitive.{u}))) ∧
    (((type_of% @WAYBEL32.reg_infNet_directed.{u}) ∧ (type_of% @WAYBEL32.th25.{u})) ∧
    ((type_of% @WAYBEL32.th27.{u}) ∧ (type_of% @WAYBEL32.th29.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL32.reg_exists_Scott_upComplete_TopLattice.{u}
    (And.intro @WAYBEL32.reg_exists_upper_trivial_upComplete_TopLattice.{u} @WAYBEL32.th2.{u}))
    (And.intro @WAYBEL32.reg_Scott_to_correct.{u} (And.intro @WAYBEL32.reg_exists_Scott_correct.{u}
    @WAYBEL32.th8.{u}))) (And.intro (And.intro @WAYBEL32.reg_exists_Scott_sigma.{u} (And.intro
    @WAYBEL32.th12.{u} @WAYBEL32.th13.{u})) (And.intro (And.intro
    @WAYBEL32.reg_TopAugmentation_upComplete.{u} @WAYBEL32.th15.{u}) (And.intro @WAYBEL32.th16.{u}
    @WAYBEL32.reg_lower_propertyS.{u})))) (And.intro (And.intro (And.intro @WAYBEL32.th18.{u}
    (And.intro @WAYBEL32.th20.{u} @WAYBEL32.reg_exists_orderConsistent_correct.{u})) (And.intro
    (And.intro @WAYBEL32.reg_exists_orderConsistent_complete_TopLattice.{u} @WAYBEL32.th22.{u})
    (And.intro @WAYBEL32.def3.{u} @WAYBEL32.reg_netOfMap_transitive.{u}))) (And.intro (And.intro
    @WAYBEL32.reg_netOfMap_directed.{u} (And.intro @WAYBEL32.def4.{u}
    @WAYBEL32.reg_infNet_transitive.{u})) (And.intro (And.intro @WAYBEL32.reg_infNet_directed.{u}
    @WAYBEL32.th25.{u}) (And.intro @WAYBEL32.th27.{u} @WAYBEL32.th29.{u})))))

/-- Conjunction of the 18 frontier theorems of YELLOW19. -/
theorem article_YELLOW19 : (((((type_of% @YELLOW19.th2.{u}) ∧ (type_of% @YELLOW19.th5.{u})) ∧
    ((type_of% @YELLOW19.th6.{u}) ∧ (type_of% @YELLOW19.reg_tailSubset_nonempty.{u}))) ∧
    (((type_of% @YELLOW19.th9.{u}) ∧ (type_of% @YELLOW19.def4.{u})) ∧ ((type_of% @YELLOW19.th15.{u})
    ∧ ((type_of% @YELLOW19.th23.{u}) ∧ (type_of% @YELLOW19.th24.{u}))))) ∧
    ((((type_of% @YELLOW19.th27.{u}) ∧ (type_of% @YELLOW19.th28.{u})) ∧
    ((type_of% @YELLOW19.th30.{u}) ∧ (type_of% @YELLOW19.th32.{u}))) ∧
    (((type_of% @YELLOW19.th34.{u}) ∧ (type_of% @YELLOW19.reg_fullSubNetStr_transitive.{u})) ∧
    ((type_of% @YELLOW19.reg_exists_fullSubNetStr.{u}) ∧ ((type_of% @YELLOW19.th35.{u}) ∧
    (type_of% @YELLOW19.th36.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW19.th2.{u} @YELLOW19.th5.{u}) (And.intro
    @YELLOW19.th6.{u} @YELLOW19.reg_tailSubset_nonempty.{u})) (And.intro (And.intro
    @YELLOW19.th9.{u} @YELLOW19.def4.{u}) (And.intro @YELLOW19.th15.{u} (And.intro
    @YELLOW19.th23.{u} @YELLOW19.th24.{u})))) (And.intro (And.intro (And.intro @YELLOW19.th27.{u}
    @YELLOW19.th28.{u}) (And.intro @YELLOW19.th30.{u} @YELLOW19.th32.{u})) (And.intro (And.intro
    @YELLOW19.th34.{u} @YELLOW19.reg_fullSubNetStr_transitive.{u}) (And.intro
    @YELLOW19.reg_exists_fullSubNetStr.{u} (And.intro @YELLOW19.th35.{u} @YELLOW19.th36.{u})))))

/-- Conjunction of the 23 frontier theorems of WAYBEL33. -/
theorem article_WAYBEL33 : (((((type_of% @WAYBEL33.th1.{u}) ∧
    (type_of% @WAYBEL33.reg_trivial_isLimInf.{u})) ∧
    ((type_of% @WAYBEL33.reg_exists_limInf_continuous_complete.{u}) ∧ ((type_of% @WAYBEL33.th2.{u})
    ∧ (type_of% @WAYBEL33.th3.{u})))) ∧ (((type_of% @WAYBEL33.lm1.{u}) ∧
    ((type_of% @WAYBEL33.lm2.{u}) ∧ (type_of% @WAYBEL33.th4.{u}))) ∧ ((type_of% @WAYBEL33.th5.{u}) ∧
    ((type_of% @WAYBEL33.th6.{u}) ∧ (type_of% @WAYBEL33.th7.{u}))))) ∧
    ((((type_of% @WAYBEL33.lm3.{u}) ∧ ((type_of% @WAYBEL33.th8.{u}) ∧ (type_of% @WAYBEL33.th9.{u})))
    ∧ ((type_of% @WAYBEL33.reg_TopAugmentation_meetComplete.{u}) ∧
    ((type_of% @WAYBEL33.reg_TopAugmentation_withInfima.{u}) ∧
    (type_of% @WAYBEL33.reg_exists_limInf_TopAugmentation.{u})))) ∧ (((type_of% @WAYBEL33.th10.{u})
    ∧ ((type_of% @WAYBEL33.def3.{u}) ∧ (type_of% @WAYBEL33.reg_Xi_isLimInf.{u}))) ∧
    ((type_of% @WAYBEL33.th20.{u}) ∧ ((type_of% @WAYBEL33.th22.{u}) ∧
    (type_of% @WAYBEL33.th27.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL33.th1.{u} @WAYBEL33.reg_trivial_isLimInf.{u})
    (And.intro @WAYBEL33.reg_exists_limInf_continuous_complete.{u} (And.intro @WAYBEL33.th2.{u}
    @WAYBEL33.th3.{u}))) (And.intro (And.intro @WAYBEL33.lm1.{u} (And.intro @WAYBEL33.lm2.{u}
    @WAYBEL33.th4.{u})) (And.intro @WAYBEL33.th5.{u} (And.intro @WAYBEL33.th6.{u}
    @WAYBEL33.th7.{u})))) (And.intro (And.intro (And.intro @WAYBEL33.lm3.{u} (And.intro
    @WAYBEL33.th8.{u} @WAYBEL33.th9.{u})) (And.intro @WAYBEL33.reg_TopAugmentation_meetComplete.{u}
    (And.intro @WAYBEL33.reg_TopAugmentation_withInfima.{u}
    @WAYBEL33.reg_exists_limInf_TopAugmentation.{u}))) (And.intro (And.intro @WAYBEL33.th10.{u}
    (And.intro @WAYBEL33.def3.{u} @WAYBEL33.reg_Xi_isLimInf.{u})) (And.intro @WAYBEL33.th20.{u}
    (And.intro @WAYBEL33.th22.{u} @WAYBEL33.th27.{u})))))

/-- Conjunction of the 29 frontier theorems of YELLOW21. -/
theorem article_YELLOW21 : (((((type_of% @YELLOW21.reg_POSETS_nonempty.{u}) ∧
    ((type_of% @YELLOW21.reg_POSETS_POSetSetLike.{u}) ∧
    (type_of% @YELLOW21.reg_withCompleteLattices_latticeWise.{u}))) ∧
    (((type_of% @YELLOW21.reg_exists_withCompleteLattices.{u}) ∧
    (type_of% @YELLOW21.latt_complete_redef.{u})) ∧ ((type_of% @YELLOW21.def7.{u}) ∧
    (type_of% @YELLOW21.sch_CLCatUniq1.{u})))) ∧ (((type_of% @YELLOW21.sch_CLCatUniq2.{u}) ∧
    ((type_of% @YELLOW21.sch_CLCovariantFunctorEx.{u}) ∧
    (type_of% @YELLOW21.sch_CLContravariantFunctorEx.{u}))) ∧
    (((type_of% @YELLOW21.sch_CLCatIsomorphism.{u}) ∧
    (type_of% @YELLOW21.sch_CLCatAntiIsomorphism.{u})) ∧
    ((type_of% @YELLOW21.reg_exists_withAllIsomorphisms.{u}) ∧ (type_of% @YELLOW21.th4.{u}))))) ∧
    ((((type_of% @YELLOW21.th5.{u}) ∧ ((type_of% @YELLOW21.sch_CLCatEquivalence.{u}) ∧
    (type_of% @YELLOW21.reg_wellOrdering_properties.{u}))) ∧
    (((type_of% @YELLOW21.reg_exists_wellOrdering.{u}) ∧
    (type_of% @YELLOW21.reg_pullback_reflexive.{u})) ∧
    ((type_of% @YELLOW21.reg_pullback_antisymmetric.{u}) ∧
    (type_of% @YELLOW21.reg_pullback_transitive.{u})))) ∧ ((((type_of% @YELLOW21.reg_UPS.{u}) ∧
    (type_of% @YELLOW21.th13.{u})) ∧ ((type_of% @YELLOW21.reg_subcategory_paraFunctional.{u}) ∧
    (type_of% @YELLOW21.reg_subcategory_carrierUnderlaid.{u}))) ∧
    (((type_of% @YELLOW21.reg_fullSubcategory_withAllIsomorphisms.{u}) ∧
    (type_of% @YELLOW21.th17.{u})) ∧ ((type_of% @YELLOW21.th19.{u}) ∧
    (type_of% @YELLOW21.reg_ALG_hom_nonempty.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW21.reg_POSETS_nonempty.{u} (And.intro
    @YELLOW21.reg_POSETS_POSetSetLike.{u} @YELLOW21.reg_withCompleteLattices_latticeWise.{u}))
    (And.intro (And.intro @YELLOW21.reg_exists_withCompleteLattices.{u}
    @YELLOW21.latt_complete_redef.{u}) (And.intro @YELLOW21.def7.{u} @YELLOW21.sch_CLCatUniq1.{u})))
    (And.intro (And.intro @YELLOW21.sch_CLCatUniq2.{u} (And.intro
    @YELLOW21.sch_CLCovariantFunctorEx.{u} @YELLOW21.sch_CLContravariantFunctorEx.{u})) (And.intro
    (And.intro @YELLOW21.sch_CLCatIsomorphism.{u} @YELLOW21.sch_CLCatAntiIsomorphism.{u}) (And.intro
    @YELLOW21.reg_exists_withAllIsomorphisms.{u} @YELLOW21.th4.{u})))) (And.intro (And.intro
    (And.intro @YELLOW21.th5.{u} (And.intro @YELLOW21.sch_CLCatEquivalence.{u}
    @YELLOW21.reg_wellOrdering_properties.{u})) (And.intro (And.intro
    @YELLOW21.reg_exists_wellOrdering.{u} @YELLOW21.reg_pullback_reflexive.{u}) (And.intro
    @YELLOW21.reg_pullback_antisymmetric.{u} @YELLOW21.reg_pullback_transitive.{u}))) (And.intro
    (And.intro (And.intro @YELLOW21.reg_UPS.{u} @YELLOW21.th13.{u}) (And.intro
    @YELLOW21.reg_subcategory_paraFunctional.{u} @YELLOW21.reg_subcategory_carrierUnderlaid.{u}))
    (And.intro (And.intro @YELLOW21.reg_fullSubcategory_withAllIsomorphisms.{u} @YELLOW21.th17.{u})
    (And.intro @YELLOW21.th19.{u} @YELLOW21.reg_ALG_hom_nonempty.{u})))))

/-- Conjunction of the 52 frontier theorems of WAYBEL34. -/
theorem article_WAYBEL34 : ((((((type_of% @WAYBEL34.reg_exists_Galois.{u}) ∧
    ((type_of% @WAYBEL34.th1.{u}) ∧ (type_of% @WAYBEL34.reg_LowerAdj.{u}))) ∧
    ((type_of% @WAYBEL34.reg_UpperAdj.{u}) ∧ ((type_of% @WAYBEL34.th2.{u}) ∧
    (type_of% @WAYBEL34.th3.{u})))) ∧ (((type_of% @WAYBEL34.oppFun_functionOf.{u}) ∧
    ((type_of% @WAYBEL34.th4.{u}) ∧ (type_of% @WAYBEL34.th5.{u}))) ∧ (((type_of% @WAYBEL34.lm3.{u})
    ∧ (type_of% @WAYBEL34.lm4.{u})) ∧ ((type_of% @WAYBEL34.reg_SUP_complete.{u}) ∧
    (type_of% @WAYBEL34.th14.{u}))))) ∧ ((((type_of% @WAYBEL34.th16.{u}) ∧
    ((type_of% @WAYBEL34.th19.{u}) ∧ (type_of% @WAYBEL34.th20.{u}))) ∧
    ((type_of% @WAYBEL34.inf_spec.{u}) ∧ ((type_of% @WAYBEL34.th24.{u}) ∧
    (type_of% @WAYBEL34.th26.{u})))) ∧ (((type_of% @WAYBEL34.reg_Image_sups.{u}) ∧
    ((type_of% @WAYBEL34.th27.{u}) ∧ (type_of% @WAYBEL34.reg_Image_projection.{u}))) ∧
    (((type_of% @WAYBEL34.th31.{u}) ∧ (type_of% @WAYBEL34.th33.{u})) ∧
    ((type_of% @WAYBEL34.th34.{u}) ∧ (type_of% @WAYBEL34.th37.{u})))))) ∧
    (((((type_of% @WAYBEL34.th38.{u}) ∧ ((type_of% @WAYBEL34.th39.{u}) ∧
    (type_of% @WAYBEL34.th47.{u}))) ∧ ((type_of% @WAYBEL34.reg_CL_complete.{u}) ∧
    ((type_of% @WAYBEL34.th48.{u}) ∧ (type_of% @WAYBEL34.th50.{u})))) ∧
    (((type_of% @WAYBEL34.th52.{u}) ∧ ((type_of% @WAYBEL34.th53.{u}) ∧
    (type_of% @WAYBEL34.th54.{u}))) ∧ (((type_of% @WAYBEL34.th55.{u}) ∧
    (type_of% @WAYBEL34.reg_exists_directedSups_infs.{u})) ∧
    ((type_of% @WAYBEL34.reg_exists_filteredInfs_sups.{u}) ∧ (type_of% @WAYBEL34.th59.{u}))))) ∧
    ((((type_of% @WAYBEL34.def17.{u}) ∧ ((type_of% @WAYBEL34.reg_sups_bottomPreserving.{u}) ∧
    (type_of% @WAYBEL34.reg_finiteSupsInheriting.{u}))) ∧
    ((type_of% @WAYBEL34.reg_supsInheriting_finite.{u}) ∧
    ((type_of% @WAYBEL34.reg_exists_supsPreserving.{u}) ∧
    (type_of% @WAYBEL34.reg_exists_supsInheriting.{u})))) ∧ (((type_of% @WAYBEL34.th60.{u}) ∧
    ((type_of% @WAYBEL34.th62.{u}) ∧ (type_of% @WAYBEL34.reg_finiteSups_join_bottom.{u}))) ∧
    (((type_of% @WAYBEL34.reg_exists_sups_finiteSups.{u}) ∧
    (type_of% @WAYBEL34.reg_CompactSublatt_lowerBounded.{u})) ∧ ((type_of% @WAYBEL34.th64.{u}) ∧
    (type_of% @WAYBEL34.th67.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @WAYBEL34.reg_exists_Galois.{u} (And.intro
    @WAYBEL34.th1.{u} @WAYBEL34.reg_LowerAdj.{u})) (And.intro @WAYBEL34.reg_UpperAdj.{u} (And.intro
    @WAYBEL34.th2.{u} @WAYBEL34.th3.{u}))) (And.intro (And.intro @WAYBEL34.oppFun_functionOf.{u}
    (And.intro @WAYBEL34.th4.{u} @WAYBEL34.th5.{u})) (And.intro (And.intro @WAYBEL34.lm3.{u}
    @WAYBEL34.lm4.{u}) (And.intro @WAYBEL34.reg_SUP_complete.{u} @WAYBEL34.th14.{u})))) (And.intro
    (And.intro (And.intro @WAYBEL34.th16.{u} (And.intro @WAYBEL34.th19.{u} @WAYBEL34.th20.{u}))
    (And.intro @WAYBEL34.inf_spec.{u} (And.intro @WAYBEL34.th24.{u} @WAYBEL34.th26.{u}))) (And.intro
    (And.intro @WAYBEL34.reg_Image_sups.{u} (And.intro @WAYBEL34.th27.{u}
    @WAYBEL34.reg_Image_projection.{u})) (And.intro (And.intro @WAYBEL34.th31.{u}
    @WAYBEL34.th33.{u}) (And.intro @WAYBEL34.th34.{u} @WAYBEL34.th37.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @WAYBEL34.th38.{u} (And.intro @WAYBEL34.th39.{u} @WAYBEL34.th47.{u}))
    (And.intro @WAYBEL34.reg_CL_complete.{u} (And.intro @WAYBEL34.th48.{u} @WAYBEL34.th50.{u})))
    (And.intro (And.intro @WAYBEL34.th52.{u} (And.intro @WAYBEL34.th53.{u} @WAYBEL34.th54.{u}))
    (And.intro (And.intro @WAYBEL34.th55.{u} @WAYBEL34.reg_exists_directedSups_infs.{u}) (And.intro
    @WAYBEL34.reg_exists_filteredInfs_sups.{u} @WAYBEL34.th59.{u})))) (And.intro (And.intro
    (And.intro @WAYBEL34.def17.{u} (And.intro @WAYBEL34.reg_sups_bottomPreserving.{u}
    @WAYBEL34.reg_finiteSupsInheriting.{u})) (And.intro @WAYBEL34.reg_supsInheriting_finite.{u}
    (And.intro @WAYBEL34.reg_exists_supsPreserving.{u} @WAYBEL34.reg_exists_supsInheriting.{u})))
    (And.intro (And.intro @WAYBEL34.th60.{u} (And.intro @WAYBEL34.th62.{u}
    @WAYBEL34.reg_finiteSups_join_bottom.{u})) (And.intro (And.intro
    @WAYBEL34.reg_exists_sups_finiteSups.{u} @WAYBEL34.reg_CompactSublatt_lowerBounded.{u})
    (And.intro @WAYBEL34.th64.{u} @WAYBEL34.th67.{u}))))))

/-- Conjunction of the 29 frontier theorems of WAYBEL35. -/
theorem article_WAYBEL35 : (((((type_of% @WAYBEL35.lm1.{u}) ∧
    ((type_of% @WAYBEL35.reg_exists_aux1.{u}) ∧ (type_of% @WAYBEL35.reg_exists_aux12.{u}))) ∧
    (((type_of% @WAYBEL35.reg_exists_aux3.{u}) ∧ (type_of% @WAYBEL35.reg_exists_aux4.{u})) ∧
    ((type_of% @WAYBEL35.reg_extraOrder_aux.{u}) ∧ (type_of% @WAYBEL35.reg_aux_extraOrder.{u})))) ∧
    (((type_of% @WAYBEL35.reg_extraOrder_auxiliary.{u}) ∧
    ((type_of% @WAYBEL35.reg_auxiliary_extraOrder.{u}) ∧
    (type_of% @WAYBEL35.reg_exists_extraOrder.{u}))) ∧
    (((type_of% @WAYBEL35.reg_LowerMap_monotone.{u}) ∧ (type_of% @WAYBEL35.th3.{u})) ∧
    ((type_of% @WAYBEL35.th4.{u}) ∧ (type_of% @WAYBEL35.reg_StrictChains_nonempty.{u}))))) ∧
    ((((type_of% @WAYBEL35.th6.{u}) ∧ ((type_of% @WAYBEL35.th9.{u}) ∧
    (type_of% @WAYBEL35.th10.{u}))) ∧ (((type_of% @WAYBEL35.th11.{u}) ∧
    (type_of% @WAYBEL35.th12.{u})) ∧ ((type_of% @WAYBEL35.reg_trivial_satisfyingSIC.{u}) ∧
    (type_of% @WAYBEL35.reg_exists_oneElement_chain_relstr.{u})))) ∧
    ((((type_of% @WAYBEL35.th14.{u}) ∧ (type_of% @WAYBEL35.SetBelow_sub.{u})) ∧
    ((type_of% @WAYBEL35.th20.{u}) ∧ (type_of% @WAYBEL35.th21.{u}))) ∧
    (((type_of% @WAYBEL35.def10_of_exists.{u}) ∧ (type_of% @WAYBEL35.th23.{u})) ∧
    ((type_of% @WAYBEL35.th25.{u}) ∧ (type_of% @WAYBEL35.th26.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL35.lm1.{u} (And.intro
    @WAYBEL35.reg_exists_aux1.{u} @WAYBEL35.reg_exists_aux12.{u})) (And.intro (And.intro
    @WAYBEL35.reg_exists_aux3.{u} @WAYBEL35.reg_exists_aux4.{u}) (And.intro
    @WAYBEL35.reg_extraOrder_aux.{u} @WAYBEL35.reg_aux_extraOrder.{u}))) (And.intro (And.intro
    @WAYBEL35.reg_extraOrder_auxiliary.{u} (And.intro @WAYBEL35.reg_auxiliary_extraOrder.{u}
    @WAYBEL35.reg_exists_extraOrder.{u})) (And.intro (And.intro @WAYBEL35.reg_LowerMap_monotone.{u}
    @WAYBEL35.th3.{u}) (And.intro @WAYBEL35.th4.{u} @WAYBEL35.reg_StrictChains_nonempty.{u}))))
    (And.intro (And.intro (And.intro @WAYBEL35.th6.{u} (And.intro @WAYBEL35.th9.{u}
    @WAYBEL35.th10.{u})) (And.intro (And.intro @WAYBEL35.th11.{u} @WAYBEL35.th12.{u}) (And.intro
    @WAYBEL35.reg_trivial_satisfyingSIC.{u} @WAYBEL35.reg_exists_oneElement_chain_relstr.{u})))
    (And.intro (And.intro (And.intro @WAYBEL35.th14.{u} @WAYBEL35.SetBelow_sub.{u}) (And.intro
    @WAYBEL35.th20.{u} @WAYBEL35.th21.{u})) (And.intro (And.intro @WAYBEL35.def10_of_exists.{u}
    @WAYBEL35.th23.{u}) (And.intro @WAYBEL35.th25.{u} @WAYBEL35.th26.{u})))))

end MizarCCL.Capstone
