module

public import MizarCCL.FINSOP_1
public import MizarCCL.SETWOP_2
public import MizarCCL.RFUNCT_1
public import MizarCCL.RVSUM_1
public import MizarCCL.NEWTON
public import MizarCCL.CARD_4
public import MizarCCL.CARD_5
public import MizarCCL.TREES_2
public import MizarCCL.VALUED_2
public import MizarCCL.SEQM_3
public import MizarCCL.RFINSEQ
public import MizarCCL.SEQ_4
public import MizarCCL.RCOMP_1
public import MizarCCL.RFUNCT_2
public import MizarCCL.PREPOWER
public import MizarCCL.FINSEQ_5
public import MizarCCL.REWRITE1
public import MizarCCL.FUNCT_7
public import MizarCCL.SCHEME1
public import MizarCCL.ABIAN
public import MizarCCL.POWER
public import MizarCCL.SERIES_1
public import MizarCCL.COMSEQ_3
public import MizarCCL.SUPINF_2
public import MizarCCL.TREES_A
public import MizarCCL.PRE_FF
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.CARD_FIL
public import MizarCCL.BINARITH
public import MizarCCL.PRE_CIRC
public import MizarCCL.FINSEQ_6
public import MizarCCL.MBOOLEAN
public import MizarCCL.WSIERP_1
public import MizarCCL.PZFMISC1
public import MizarCCL.TREES_9
public import MizarCCL.MSSUBFAM
public import MizarCCL.PROB_1
public import MizarCCL.PROB_2
public import MizarCCL.LIMFUNC1
public import MizarCCL.MEASURE1
public import MizarCCL.MEASURE2
public import MizarCCL.RFUNCT_3
public import MizarCCL.NAT_2
public import MizarCCL.ARROW
public import MizarCCL.PRE_POLY
public import MizarCCL.CARD_LAR
public import MizarCCL.ZF_LANG
public import MizarCCL.ZF_MODEL
public import MizarCCL.ZFMODEL1
public import MizarCCL.ZF_LANG1
public import MizarCCL.ZF_REFLE
public import MizarCCL.QC_LANG1
public import MizarCCL.QC_LANG2
public import MizarCCL.QC_LANG3
public import MizarCCL.CQC_LANG
public import MizarCCL.CQC_THE1
public import MizarCCL.VALUAT_1
public import MizarCCL.ZF_FUND1
public import MizarCCL.CQC_SIM1
public import MizarCCL.STRUCT_0
public import MizarCCL.ALGSTR_0
public import MizarCCL.PRE_TOPC
public import MizarCCL.ORDERS_2
public import MizarCCL.GRAPH_1
public import MizarCCL.CAT_1
public import MizarCCL.LATTICES
public import MizarCCL.TOPS_1
public import MizarCCL.CONNSP_1
public import MizarCCL.TOPS_2
public import MizarCCL.RLVECT_1
public import MizarCCL.RLSUB_1
public import MizarCCL.GROUP_1
public import MizarCCL.VECTSP_1
public import MizarCCL.ALGSTR_1
public import MizarCCL.COMPTS_1
public import MizarCCL.RLSUB_2
public import MizarCCL.MIDSP_1
public import MizarCCL.FUNCSDOM
public import MizarCCL.VECTSP_2
public import MizarCCL.FILTER_0
public import MizarCCL.LATTICE2
public import MizarCCL.RLVECT_2
public import MizarCCL.METRIC_1
public import MizarCCL.REAL_LAT
public import MizarCCL.CAT_2
public import MizarCCL.RLVECT_3
public import MizarCCL.GROUP_2
public import MizarCCL.VECTSP_4
public import MizarCCL.VECTSP_5
public import MizarCCL.NORMSP_0
public import MizarCCL.NORMSP_1

@[expose] public section

/-!
# Article capstones, part 2

Level 1 of the MizarCCL capstone pyramid.
-/

namespace MizarCCL.Capstone

universe u v w x y

/-- Conjunction of the 7 frontier theorems of FINSOP_1. -/
theorem article_FINSOP_1 : (((type_of% @FINSOP_1.th9.{u}) ∧ ((type_of% @FINSOP_1.th13.{u}) ∧
    (type_of% @FINSOP_1.th15.{u}))) ∧ (((type_of% @FINSOP_1.th17.{u}) ∧
    (type_of% @FINSOP_1.th19.{u})) ∧ ((type_of% @FINSOP_1.th20.{u}) ∧
    (type_of% @FINSOP_1.th21.{u})))) :=
  (And.intro (And.intro @FINSOP_1.th9.{u} (And.intro @FINSOP_1.th13.{u} @FINSOP_1.th15.{u}))
    (And.intro (And.intro @FINSOP_1.th17.{u} @FINSOP_1.th19.{u}) (And.intro @FINSOP_1.th20.{u}
    @FINSOP_1.th21.{u})))

/-- Conjunction of the 20 frontier theorems of SETWOP_2. -/
theorem article_SETWOP_2 : (((((type_of% @SETWOP_2.th3.{u}) ∧ (type_of% @SETWOP_2.th6.{u})) ∧
    ((type_of% @SETWOP_2.th10.{u}) ∧ ((type_of% @SETWOP_2.th11.{u}) ∧
    (type_of% @SETWOP_2.th14.{u})))) ∧ (((type_of% @SETWOP_2.th15.{u}) ∧
    (type_of% @SETWOP_2.th18.{u})) ∧ ((type_of% @SETWOP_2.th19.{u}) ∧ ((type_of% @SETWOP_2.def1.{u})
    ∧ (type_of% @SETWOP_2.th21.{u}))))) ∧ ((((type_of% @SETWOP_2.th22.{u}) ∧
    (type_of% @SETWOP_2.th23.{u})) ∧ ((type_of% @SETWOP_2.th24.{u}) ∧
    ((type_of% @SETWOP_2.finSeg_mem_Fin.{u}) ∧ (type_of% @SETWOP_2.def2.{u})))) ∧
    (((type_of% @SETWOP_2.th30.{u}) ∧ (type_of% @SETWOP_2.th31.{u})) ∧
    ((type_of% @SETWOP_2.th37.{u}) ∧ ((type_of% @SETWOP_2.th40.{u}) ∧
    (type_of% @SETWOP_2.th41.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @SETWOP_2.th3.{u} @SETWOP_2.th6.{u}) (And.intro
    @SETWOP_2.th10.{u} (And.intro @SETWOP_2.th11.{u} @SETWOP_2.th14.{u}))) (And.intro (And.intro
    @SETWOP_2.th15.{u} @SETWOP_2.th18.{u}) (And.intro @SETWOP_2.th19.{u} (And.intro
    @SETWOP_2.def1.{u} @SETWOP_2.th21.{u})))) (And.intro (And.intro (And.intro @SETWOP_2.th22.{u}
    @SETWOP_2.th23.{u}) (And.intro @SETWOP_2.th24.{u} (And.intro @SETWOP_2.finSeg_mem_Fin.{u}
    @SETWOP_2.def2.{u}))) (And.intro (And.intro @SETWOP_2.th30.{u} @SETWOP_2.th31.{u}) (And.intro
    @SETWOP_2.th37.{u} (And.intro @SETWOP_2.th40.{u} @SETWOP_2.th41.{u})))))

/-- Conjunction of the 47 frontier theorems of RFUNCT_1. -/
theorem article_RFUNCT_1 : ((((((type_of% @RFUNCT_1.def1.{u}) ∧
    (type_of% @RFUNCT_1.pdiv_isPartFunc_COMPLEX.{u})) ∧
    ((type_of% @RFUNCT_1.pdiv_isPartFunc_REAL.{u}) ∧ ((type_of% @RFUNCT_1.def2.{u}) ∧
    (type_of% @RFUNCT_1.pinv_isPartFunc_COMPLEX.{u})))) ∧
    (((type_of% @RFUNCT_1.pinv_isPartFunc_REAL.{u}) ∧ ((type_of% @RFUNCT_1.th11.{u}) ∧
    (type_of% @RFUNCT_1.th15.{u}))) ∧ ((type_of% @RFUNCT_1.th18.{u}) ∧
    ((type_of% @RFUNCT_1.th21.{u}) ∧ (type_of% @RFUNCT_1.th25.{u}))))) ∧
    ((((type_of% @RFUNCT_1.th33.{u}) ∧ ((type_of% @RFUNCT_1.th37.{u}) ∧
    (type_of% @RFUNCT_1.th39.{u}))) ∧ ((type_of% @RFUNCT_1.th41.{u}) ∧
    ((type_of% @RFUNCT_1.th42.{u}) ∧ (type_of% @RFUNCT_1.th43.{u})))) ∧
    (((type_of% @RFUNCT_1.th47.{u}) ∧ ((type_of% @RFUNCT_1.th48.{u}) ∧
    (type_of% @RFUNCT_1.th50.{u}))) ∧ ((type_of% @RFUNCT_1.th52.{u}) ∧
    ((type_of% @RFUNCT_1.th53.{u}) ∧ (type_of% @RFUNCT_1.th54.{u})))))) ∧
    (((((type_of% @RFUNCT_1.th55.{u}) ∧ ((type_of% @RFUNCT_1.th56.{u}) ∧
    (type_of% @RFUNCT_1.th57.{u}))) ∧ ((type_of% @RFUNCT_1.th58.{u}) ∧
    ((type_of% @RFUNCT_1.th59.{u}) ∧ (type_of% @RFUNCT_1.th60.{u})))) ∧
    (((type_of% @RFUNCT_1.chi_isPartFunc_REAL.{u}) ∧ ((type_of% @RFUNCT_1.th62.{u}) ∧
    (type_of% @RFUNCT_1.th65.{u}))) ∧ ((type_of% @RFUNCT_1.th66.{u}) ∧
    ((type_of% @RFUNCT_1.th67.{u}) ∧ (type_of% @RFUNCT_1.th68.{u}))))) ∧
    ((((type_of% @RFUNCT_1.th69.{u}) ∧ ((type_of% @RFUNCT_1.th75.{u}) ∧
    (type_of% @RFUNCT_1.th77.{u}))) ∧ ((type_of% @RFUNCT_1.th78.{u}) ∧
    ((type_of% @RFUNCT_1.th79.{u}) ∧ (type_of% @RFUNCT_1.th81.{u})))) ∧
    (((type_of% @RFUNCT_1.th84.{u}) ∧ ((type_of% @RFUNCT_1.th87.{u}) ∧
    (type_of% @RFUNCT_1.th88.{u}))) ∧ ((type_of% @RFUNCT_1.th91.{u}) ∧
    ((type_of% @RFUNCT_1.th92.{u}) ∧ (type_of% @RFUNCT_1.th94.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RFUNCT_1.def1.{u}
    @RFUNCT_1.pdiv_isPartFunc_COMPLEX.{u}) (And.intro @RFUNCT_1.pdiv_isPartFunc_REAL.{u} (And.intro
    @RFUNCT_1.def2.{u} @RFUNCT_1.pinv_isPartFunc_COMPLEX.{u}))) (And.intro (And.intro
    @RFUNCT_1.pinv_isPartFunc_REAL.{u} (And.intro @RFUNCT_1.th11.{u} @RFUNCT_1.th15.{u})) (And.intro
    @RFUNCT_1.th18.{u} (And.intro @RFUNCT_1.th21.{u} @RFUNCT_1.th25.{u})))) (And.intro (And.intro
    (And.intro @RFUNCT_1.th33.{u} (And.intro @RFUNCT_1.th37.{u} @RFUNCT_1.th39.{u})) (And.intro
    @RFUNCT_1.th41.{u} (And.intro @RFUNCT_1.th42.{u} @RFUNCT_1.th43.{u}))) (And.intro (And.intro
    @RFUNCT_1.th47.{u} (And.intro @RFUNCT_1.th48.{u} @RFUNCT_1.th50.{u})) (And.intro
    @RFUNCT_1.th52.{u} (And.intro @RFUNCT_1.th53.{u} @RFUNCT_1.th54.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @RFUNCT_1.th55.{u} (And.intro @RFUNCT_1.th56.{u} @RFUNCT_1.th57.{u}))
    (And.intro @RFUNCT_1.th58.{u} (And.intro @RFUNCT_1.th59.{u} @RFUNCT_1.th60.{u}))) (And.intro
    (And.intro @RFUNCT_1.chi_isPartFunc_REAL.{u} (And.intro @RFUNCT_1.th62.{u} @RFUNCT_1.th65.{u}))
    (And.intro @RFUNCT_1.th66.{u} (And.intro @RFUNCT_1.th67.{u} @RFUNCT_1.th68.{u})))) (And.intro
    (And.intro (And.intro @RFUNCT_1.th69.{u} (And.intro @RFUNCT_1.th75.{u} @RFUNCT_1.th77.{u}))
    (And.intro @RFUNCT_1.th78.{u} (And.intro @RFUNCT_1.th79.{u} @RFUNCT_1.th81.{u}))) (And.intro
    (And.intro @RFUNCT_1.th84.{u} (And.intro @RFUNCT_1.th87.{u} @RFUNCT_1.th88.{u})) (And.intro
    @RFUNCT_1.th91.{u} (And.intro @RFUNCT_1.th92.{u} @RFUNCT_1.th94.{u}))))))

/-- Conjunction of the 66 frontier theorems of RVSUM_1. -/
theorem article_RVSUM_1 : (((((((type_of% @RVSUM_1.diffreal_eq.{u}) ∧
    (type_of% @RVSUM_1.sqrreal_uniq.{u})) ∧ ((type_of% @RVSUM_1.th3.{u}) ∧
    (type_of% @RVSUM_1.th4.{u}))) ∧ (((type_of% @RVSUM_1.th10.{u}) ∧ (type_of% @RVSUM_1.th15.{u})) ∧
    ((type_of% @RVSUM_1.fneg_eq_comp.{u}) ∧ (type_of% @RVSUM_1.th18.{u})))) ∧
    ((((type_of% @RVSUM_1.th19.{u}) ∧ (type_of% @RVSUM_1.th24.{u})) ∧ ((type_of% @RVSUM_1.th25.{u})
    ∧ (type_of% @RVSUM_1.th26.{u}))) ∧ (((type_of% @RVSUM_1.fsub_eq_funcop.{u}) ∧
    (type_of% @RVSUM_1.th27.{u})) ∧ ((type_of% @RVSUM_1.th28.{u}) ∧ (type_of% @RVSUM_1.th29.{u})))))
    ∧ (((((type_of% @RVSUM_1.th30.{u}) ∧ (type_of% @RVSUM_1.th31.{u})) ∧
    ((type_of% @RVSUM_1.th33.{u}) ∧ (type_of% @RVSUM_1.th34.{u}))) ∧ (((type_of% @RVSUM_1.th36.{u})
    ∧ (type_of% @RVSUM_1.th38.{u})) ∧ ((type_of% @RVSUM_1.th39.{u}) ∧
    (type_of% @RVSUM_1.th42.{u})))) ∧ ((((type_of% @RVSUM_1.th43.{u}) ∧
    (type_of% @RVSUM_1.th46.{u})) ∧ ((type_of% @RVSUM_1.th47.{u}) ∧ (type_of% @RVSUM_1.th50.{u}))) ∧
    (((type_of% @RVSUM_1.th51.{u}) ∧ (type_of% @RVSUM_1.th52.{u})) ∧ ((type_of% @RVSUM_1.th54.{u}) ∧
    ((type_of% @RVSUM_1.fsq_eq_comp.{u}) ∧ (type_of% @RVSUM_1.th55.{u}))))))) ∧
    ((((((type_of% @RVSUM_1.th61.{u}) ∧ (type_of% @RVSUM_1.th62.{u})) ∧
    ((type_of% @RVSUM_1.th64.{u}) ∧ (type_of% @RVSUM_1.th67.{u}))) ∧ (((type_of% @RVSUM_1.th70.{u})
    ∧ (type_of% @RVSUM_1.Sum_isComplex.{u})) ∧ ((type_of% @RVSUM_1.th98.{u}) ∧
    (type_of% @RVSUM_1.th100.{u})))) ∧ ((((type_of% @RVSUM_1.th101.{u}) ∧
    (type_of% @RVSUM_1.th102.{u})) ∧ ((type_of% @RVSUM_1.th103.{u}) ∧
    (type_of% @RVSUM_1.th104.{u}))) ∧ (((type_of% @RVSUM_1.th105.{u}) ∧
    (type_of% @RVSUM_1.th106.{u})) ∧ ((type_of% @RVSUM_1.th108.{u}) ∧
    (type_of% @RVSUM_1.th109.{u}))))) ∧ (((((type_of% @RVSUM_1.th110.{u}) ∧
    (type_of% @RVSUM_1.th111.{u})) ∧ ((type_of% @RVSUM_1.th112.{u}) ∧
    (type_of% @RVSUM_1.th130.{u}))) ∧ (((type_of% @RVSUM_1.th132.{u}) ∧
    (type_of% @RVSUM_1.th133.{u})) ∧ ((type_of% @RVSUM_1.th134.{u}) ∧
    (type_of% @RVSUM_1.th135.{u})))) ∧ ((((type_of% @RVSUM_1.th136.{u}) ∧
    (type_of% @RVSUM_1.th137.{u})) ∧ ((type_of% @RVSUM_1.th138.{u}) ∧
    (type_of% @RVSUM_1.th140.{u}))) ∧ (((type_of% @RVSUM_1.areOrthogonal_symm.{u}) ∧
    (type_of% @RVSUM_1.th141.{u})) ∧ ((type_of% @RVSUM_1.th142.{u}) ∧ ((type_of% @RVSUM_1.th144.{u})
    ∧ (type_of% @RVSUM_1.th145.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @RVSUM_1.diffreal_eq.{u}
    @RVSUM_1.sqrreal_uniq.{u}) (And.intro @RVSUM_1.th3.{u} @RVSUM_1.th4.{u})) (And.intro (And.intro
    @RVSUM_1.th10.{u} @RVSUM_1.th15.{u}) (And.intro @RVSUM_1.fneg_eq_comp.{u} @RVSUM_1.th18.{u})))
    (And.intro (And.intro (And.intro @RVSUM_1.th19.{u} @RVSUM_1.th24.{u}) (And.intro
    @RVSUM_1.th25.{u} @RVSUM_1.th26.{u})) (And.intro (And.intro @RVSUM_1.fsub_eq_funcop.{u}
    @RVSUM_1.th27.{u}) (And.intro @RVSUM_1.th28.{u} @RVSUM_1.th29.{u})))) (And.intro (And.intro
    (And.intro (And.intro @RVSUM_1.th30.{u} @RVSUM_1.th31.{u}) (And.intro @RVSUM_1.th33.{u}
    @RVSUM_1.th34.{u})) (And.intro (And.intro @RVSUM_1.th36.{u} @RVSUM_1.th38.{u}) (And.intro
    @RVSUM_1.th39.{u} @RVSUM_1.th42.{u}))) (And.intro (And.intro (And.intro @RVSUM_1.th43.{u}
    @RVSUM_1.th46.{u}) (And.intro @RVSUM_1.th47.{u} @RVSUM_1.th50.{u})) (And.intro (And.intro
    @RVSUM_1.th51.{u} @RVSUM_1.th52.{u}) (And.intro @RVSUM_1.th54.{u} (And.intro
    @RVSUM_1.fsq_eq_comp.{u} @RVSUM_1.th55.{u})))))) (And.intro (And.intro (And.intro (And.intro
    (And.intro @RVSUM_1.th61.{u} @RVSUM_1.th62.{u}) (And.intro @RVSUM_1.th64.{u} @RVSUM_1.th67.{u}))
    (And.intro (And.intro @RVSUM_1.th70.{u} @RVSUM_1.Sum_isComplex.{u}) (And.intro @RVSUM_1.th98.{u}
    @RVSUM_1.th100.{u}))) (And.intro (And.intro (And.intro @RVSUM_1.th101.{u} @RVSUM_1.th102.{u})
    (And.intro @RVSUM_1.th103.{u} @RVSUM_1.th104.{u})) (And.intro (And.intro @RVSUM_1.th105.{u}
    @RVSUM_1.th106.{u}) (And.intro @RVSUM_1.th108.{u} @RVSUM_1.th109.{u})))) (And.intro (And.intro
    (And.intro (And.intro @RVSUM_1.th110.{u} @RVSUM_1.th111.{u}) (And.intro @RVSUM_1.th112.{u}
    @RVSUM_1.th130.{u})) (And.intro (And.intro @RVSUM_1.th132.{u} @RVSUM_1.th133.{u}) (And.intro
    @RVSUM_1.th134.{u} @RVSUM_1.th135.{u}))) (And.intro (And.intro (And.intro @RVSUM_1.th136.{u}
    @RVSUM_1.th137.{u}) (And.intro @RVSUM_1.th138.{u} @RVSUM_1.th140.{u})) (And.intro (And.intro
    @RVSUM_1.areOrthogonal_symm.{u} @RVSUM_1.th141.{u}) (And.intro @RVSUM_1.th142.{u} (And.intro
    @RVSUM_1.th144.{u} @RVSUM_1.th145.{u})))))))

/-- Conjunction of the 36 frontier theorems of NEWTON. -/
theorem article_NEWTON : ((((((type_of% @NEWTON.th1.{u}) ∧ (type_of% @NEWTON.th3.{u})) ∧
    ((type_of% @NEWTON.def1.{u}) ∧ (type_of% @NEWTON.def2.{u}))) ∧ (((type_of% @NEWTON.th14.{u}) ∧
    (type_of% @NEWTON.th18.{u})) ∧ ((type_of% @NEWTON.th24.{u}) ∧ ((type_of% @NEWTON.th26.{u}) ∧
    (type_of% @NEWTON.th32.{u}))))) ∧ ((((type_of% @NEWTON.th34.{u}) ∧ (type_of% @NEWTON.th36.{u}))
    ∧ ((type_of% @NEWTON.th37.{u}) ∧ (type_of% @NEWTON.th38.{u}))) ∧ (((type_of% @NEWTON.th46.{u}) ∧
    (type_of% @NEWTON.th47.{u})) ∧ ((type_of% @NEWTON.th55.{u}) ∧ ((type_of% @NEWTON.th58.{u}) ∧
    (type_of% @NEWTON.th59.{u})))))) ∧ (((((type_of% @NEWTON.th60.{u}) ∧
    (type_of% @NEWTON.th61.{u})) ∧ ((type_of% @NEWTON.th62.{u}) ∧ (type_of% @NEWTON.th63.{u}))) ∧
    (((type_of% @NEWTON.th67.{u}) ∧ (type_of% @NEWTON.SetPrimes_subset_NAT.{u})) ∧
    ((type_of% @NEWTON.SetPrimenumber_subset_NAT.{u}) ∧ ((type_of% @NEWTON.th73.{u}) ∧
    (type_of% @NEWTON.th77.{u}))))) ∧ ((((type_of% @NEWTON.th78.{u}) ∧ (type_of% @NEWTON.th79.{u}))
    ∧ ((type_of% @NEWTON.th80.{u}) ∧ (type_of% @NEWTON.th81.{u}))) ∧ (((type_of% @NEWTON.th82.{u}) ∧
    (type_of% @NEWTON.th84.{u})) ∧ ((type_of% @NEWTON.pow_mem_NAT.{u}) ∧
    ((type_of% @NEWTON.sch_Euklides9.{u}) ∧ (type_of% @NEWTON.th89.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @NEWTON.th1.{u} @NEWTON.th3.{u}) (And.intro
    @NEWTON.def1.{u} @NEWTON.def2.{u})) (And.intro (And.intro @NEWTON.th14.{u} @NEWTON.th18.{u})
    (And.intro @NEWTON.th24.{u} (And.intro @NEWTON.th26.{u} @NEWTON.th32.{u})))) (And.intro
    (And.intro (And.intro @NEWTON.th34.{u} @NEWTON.th36.{u}) (And.intro @NEWTON.th37.{u}
    @NEWTON.th38.{u})) (And.intro (And.intro @NEWTON.th46.{u} @NEWTON.th47.{u}) (And.intro
    @NEWTON.th55.{u} (And.intro @NEWTON.th58.{u} @NEWTON.th59.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @NEWTON.th60.{u} @NEWTON.th61.{u}) (And.intro @NEWTON.th62.{u}
    @NEWTON.th63.{u})) (And.intro (And.intro @NEWTON.th67.{u} @NEWTON.SetPrimes_subset_NAT.{u})
    (And.intro @NEWTON.SetPrimenumber_subset_NAT.{u} (And.intro @NEWTON.th73.{u}
    @NEWTON.th77.{u})))) (And.intro (And.intro (And.intro @NEWTON.th78.{u} @NEWTON.th79.{u})
    (And.intro @NEWTON.th80.{u} @NEWTON.th81.{u})) (And.intro (And.intro @NEWTON.th82.{u}
    @NEWTON.th84.{u}) (And.intro @NEWTON.pow_mem_NAT.{u} (And.intro @NEWTON.sch_Euklides9.{u}
    @NEWTON.th89.{u}))))))

/-- Conjunction of the 9 frontier theorems of CARD_4. -/
theorem article_CARD_4 : ((((type_of% @CARD_4.th3.{u}) ∧ (type_of% @CARD_4.th12.{u})) ∧
    ((type_of% @CARD_4.th13.{u}) ∧ (type_of% @CARD_4.th14.{u}))) ∧
    (((type_of% @CARD_4.sch_FraenCoun1.{u}) ∧ (type_of% @CARD_4.sch_FraenCoun2.{u})) ∧
    ((type_of% @CARD_4.sch_FraenCoun3.{u}) ∧ ((type_of% @CARD_4.th20.{u}) ∧
    (type_of% @CARD_4.th22.{u}))))) :=
  (And.intro (And.intro (And.intro @CARD_4.th3.{u} @CARD_4.th12.{u}) (And.intro @CARD_4.th13.{u}
    @CARD_4.th14.{u})) (And.intro (And.intro @CARD_4.sch_FraenCoun1.{u} @CARD_4.sch_FraenCoun2.{u})
    (And.intro @CARD_4.sch_FraenCoun3.{u} (And.intro @CARD_4.th20.{u} @CARD_4.th22.{u}))))

/-- Conjunction of the 14 frontier theorems of CARD_5. -/
theorem article_CARD_5 : ((((type_of% @CARD_5.th10.{u}) ∧ ((type_of% @CARD_5.th11.{u}) ∧
    (type_of% @CARD_5.th12.{u}))) ∧ (((type_of% @CARD_5.th13.{u}) ∧
    (type_of% @CARD_5.cf_unique.{u})) ∧ ((type_of% @CARD_5.th15.{u}) ∧
    (type_of% @CARD_5.th21.{u})))) ∧ (((type_of% @CARD_5.th25.{u}) ∧ ((type_of% @CARD_5.th30.{u}) ∧
    (type_of% @CARD_5.th32.{u}))) ∧ (((type_of% @CARD_5.th34.{u}) ∧ (type_of% @CARD_5.th35.{u})) ∧
    ((type_of% @CARD_5.th38.{u}) ∧ (type_of% @CARD_5.th39.{u}))))) :=
  (And.intro (And.intro (And.intro @CARD_5.th10.{u} (And.intro @CARD_5.th11.{u} @CARD_5.th12.{u}))
    (And.intro (And.intro @CARD_5.th13.{u} @CARD_5.cf_unique.{u}) (And.intro @CARD_5.th15.{u}
    @CARD_5.th21.{u}))) (And.intro (And.intro @CARD_5.th25.{u} (And.intro @CARD_5.th30.{u}
    @CARD_5.th32.{u})) (And.intro (And.intro @CARD_5.th34.{u} @CARD_5.th35.{u}) (And.intro
    @CARD_5.th38.{u} @CARD_5.th39.{u}))))

/-- Conjunction of the 33 frontier theorems of TREES_2. -/
theorem article_TREES_2 : ((((((type_of% @TREES_2.th2.{u}) ∧
    (type_of% @TREES_2.sch_TreeStructInd.{u})) ∧ ((type_of% @TREES_2.def1.{u}) ∧
    (type_of% @TREES_2.th6.{u}))) ∧ (((type_of% @TREES_2.th8.{u}) ∧
    (type_of% @TREES_2.level_isLevel.{u})) ∧ ((type_of% @TREES_2.th9.{u}) ∧
    (type_of% @TREES_2.th10.{u})))) ∧ ((((type_of% @TREES_2.th11.{u}) ∧
    (type_of% @TREES_2.th13.{u})) ∧ ((type_of% @TREES_2.th15.{u}) ∧ (type_of% @TREES_2.th16.{u}))) ∧
    (((type_of% @TREES_2.sch_FraenkelFinCard.{u}) ∧ (type_of% @TREES_2.th19.{u})) ∧
    ((type_of% @TREES_2.th20.{u}) ∧ (type_of% @TREES_2.th21.{u}))))) ∧
    (((((type_of% @TREES_2.th22.{u}) ∧ (type_of% @TREES_2.th23.{u})) ∧ ((type_of% @TREES_2.th26.{u})
    ∧ (type_of% @TREES_2.th27.{u}))) ∧ (((type_of% @TREES_2.sch_FuncExOfMinNat.{u}) ∧
    (type_of% @TREES_2.th30.{u})) ∧ ((type_of% @TREES_2.apply_mem_D.{u}) ∧
    (type_of% @TREES_2.th31.{u})))) ∧ ((((type_of% @TREES_2.sch_DTreeEx.{u}) ∧
    (type_of% @TREES_2.Leaves_subset.{u})) ∧ ((type_of% @TREES_2.th36.{u}) ∧
    (type_of% @TREES_2.sch_DTreeStructEx.{u}))) ∧ (((type_of% @TREES_2.sch_DTreeStructFinEx.{u}) ∧
    (type_of% @TREES_2.th37.{u})) ∧ ((type_of% @TREES_2.th38.{u}) ∧ ((type_of% @TREES_2.th39.{u}) ∧
    (type_of% @TREES_2.th40.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TREES_2.th2.{u}
    @TREES_2.sch_TreeStructInd.{u}) (And.intro @TREES_2.def1.{u} @TREES_2.th6.{u})) (And.intro
    (And.intro @TREES_2.th8.{u} @TREES_2.level_isLevel.{u}) (And.intro @TREES_2.th9.{u}
    @TREES_2.th10.{u}))) (And.intro (And.intro (And.intro @TREES_2.th11.{u} @TREES_2.th13.{u})
    (And.intro @TREES_2.th15.{u} @TREES_2.th16.{u})) (And.intro (And.intro
    @TREES_2.sch_FraenkelFinCard.{u} @TREES_2.th19.{u}) (And.intro @TREES_2.th20.{u}
    @TREES_2.th21.{u})))) (And.intro (And.intro (And.intro (And.intro @TREES_2.th22.{u}
    @TREES_2.th23.{u}) (And.intro @TREES_2.th26.{u} @TREES_2.th27.{u})) (And.intro (And.intro
    @TREES_2.sch_FuncExOfMinNat.{u} @TREES_2.th30.{u}) (And.intro @TREES_2.apply_mem_D.{u}
    @TREES_2.th31.{u}))) (And.intro (And.intro (And.intro @TREES_2.sch_DTreeEx.{u}
    @TREES_2.Leaves_subset.{u}) (And.intro @TREES_2.th36.{u} @TREES_2.sch_DTreeStructEx.{u}))
    (And.intro (And.intro @TREES_2.sch_DTreeStructFinEx.{u} @TREES_2.th37.{u}) (And.intro
    @TREES_2.th38.{u} (And.intro @TREES_2.th39.{u} @TREES_2.th40.{u}))))))

/-- Conjunction of the 57 frontier theorems of VALUED_2. -/
theorem article_VALUED_2 : ((((((type_of% @VALUED_2.mem_DOMS.{u}) ∧ ((type_of% @VALUED_2.th1.{u}) ∧
    (type_of% @VALUED_2.th2.{u}))) ∧ (((type_of% @VALUED_2.th3.{u}) ∧ (type_of% @VALUED_2.th4.{u}))
    ∧ ((type_of% @VALUED_2.th5.{u}) ∧ (type_of% @VALUED_2.th6.{u})))) ∧
    (((type_of% @VALUED_2.th8.{u}) ∧ ((type_of% @VALUED_2.th11.{u}) ∧
    (type_of% @VALUED_2.th13.{u}))) ∧ (((type_of% @VALUED_2.th14.{u}) ∧
    (type_of% @VALUED_2.th15.{u})) ∧ ((type_of% @VALUED_2.th19.{u}) ∧
    (type_of% @VALUED_2.th20.{u}))))) ∧ ((((type_of% @VALUED_2.th26.{u}) ∧
    ((type_of% @VALUED_2.th32.{u}) ∧ (type_of% @VALUED_2.th33.{u}))) ∧
    (((type_of% @VALUED_2.th34.{u}) ∧ (type_of% @VALUED_2.th35.{u})) ∧
    ((type_of% @VALUED_2.th36.{u}) ∧ (type_of% @VALUED_2.th38.{u})))) ∧
    (((type_of% @VALUED_2.th39.{u}) ∧ ((type_of% @VALUED_2.th40.{u}) ∧
    (type_of% @VALUED_2.th42.{u}))) ∧ (((type_of% @VALUED_2.def34_dom.{u}) ∧
    (type_of% @VALUED_2.def34_apply.{u})) ∧ ((type_of% @VALUED_2.th43.{u}) ∧
    (type_of% @VALUED_2.th44.{u})))))) ∧ (((((type_of% @VALUED_2.th48.{u}) ∧
    ((type_of% @VALUED_2.th49.{u}) ∧ (type_of% @VALUED_2.th50.{u}))) ∧
    (((type_of% @VALUED_2.th51.{u}) ∧ (type_of% @VALUED_2.th52.{u})) ∧
    ((type_of% @VALUED_2.th56.{u}) ∧ (type_of% @VALUED_2.th57.{u})))) ∧
    (((type_of% @VALUED_2.th58.{u}) ∧ ((type_of% @VALUED_2.th62.{u}) ∧
    (type_of% @VALUED_2.th64.{u}))) ∧ (((type_of% @VALUED_2.th65.{u}) ∧
    (type_of% @VALUED_2.th66.{u})) ∧ ((type_of% @VALUED_2.th67.{u}) ∧
    (type_of% @VALUED_2.th68.{u}))))) ∧ ((((type_of% @VALUED_2.th69.{u}) ∧
    ((type_of% @VALUED_2.th72.{u}) ∧ (type_of% @VALUED_2.th73.{u}))) ∧
    (((type_of% @VALUED_2.th77.{u}) ∧ (type_of% @VALUED_2.th79.{u})) ∧
    ((type_of% @VALUED_2.th80.{u}) ∧ (type_of% @VALUED_2.th82.{u})))) ∧
    ((((type_of% @VALUED_2.th89.{u}) ∧ (type_of% @VALUED_2.th91.{u})) ∧
    ((type_of% @VALUED_2.th92.{u}) ∧ (type_of% @VALUED_2.th93.{u}))) ∧
    (((type_of% @VALUED_2.th94.{u}) ∧ (type_of% @VALUED_2.th95.{u})) ∧
    ((type_of% @VALUED_2.th96.{u}) ∧ (type_of% @VALUED_2.th97.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @VALUED_2.mem_DOMS.{u} (And.intro
    @VALUED_2.th1.{u} @VALUED_2.th2.{u})) (And.intro (And.intro @VALUED_2.th3.{u} @VALUED_2.th4.{u})
    (And.intro @VALUED_2.th5.{u} @VALUED_2.th6.{u}))) (And.intro (And.intro @VALUED_2.th8.{u}
    (And.intro @VALUED_2.th11.{u} @VALUED_2.th13.{u})) (And.intro (And.intro @VALUED_2.th14.{u}
    @VALUED_2.th15.{u}) (And.intro @VALUED_2.th19.{u} @VALUED_2.th20.{u})))) (And.intro (And.intro
    (And.intro @VALUED_2.th26.{u} (And.intro @VALUED_2.th32.{u} @VALUED_2.th33.{u})) (And.intro
    (And.intro @VALUED_2.th34.{u} @VALUED_2.th35.{u}) (And.intro @VALUED_2.th36.{u}
    @VALUED_2.th38.{u}))) (And.intro (And.intro @VALUED_2.th39.{u} (And.intro @VALUED_2.th40.{u}
    @VALUED_2.th42.{u})) (And.intro (And.intro @VALUED_2.def34_dom.{u} @VALUED_2.def34_apply.{u})
    (And.intro @VALUED_2.th43.{u} @VALUED_2.th44.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @VALUED_2.th48.{u} (And.intro @VALUED_2.th49.{u} @VALUED_2.th50.{u})) (And.intro
    (And.intro @VALUED_2.th51.{u} @VALUED_2.th52.{u}) (And.intro @VALUED_2.th56.{u}
    @VALUED_2.th57.{u}))) (And.intro (And.intro @VALUED_2.th58.{u} (And.intro @VALUED_2.th62.{u}
    @VALUED_2.th64.{u})) (And.intro (And.intro @VALUED_2.th65.{u} @VALUED_2.th66.{u}) (And.intro
    @VALUED_2.th67.{u} @VALUED_2.th68.{u})))) (And.intro (And.intro (And.intro @VALUED_2.th69.{u}
    (And.intro @VALUED_2.th72.{u} @VALUED_2.th73.{u})) (And.intro (And.intro @VALUED_2.th77.{u}
    @VALUED_2.th79.{u}) (And.intro @VALUED_2.th80.{u} @VALUED_2.th82.{u}))) (And.intro (And.intro
    (And.intro @VALUED_2.th89.{u} @VALUED_2.th91.{u}) (And.intro @VALUED_2.th92.{u}
    @VALUED_2.th93.{u})) (And.intro (And.intro @VALUED_2.th94.{u} @VALUED_2.th95.{u}) (And.intro
    @VALUED_2.th96.{u} @VALUED_2.th97.{u}))))))

/-- Conjunction of the 26 frontier theorems of SEQM_3. -/
theorem article_SEQM_3 : (((((type_of% @SEQM_3.def5.{u}) ∧ ((type_of% @SEQM_3.th9.{u}) ∧
    (type_of% @SEQM_3.th10.{u}))) ∧ ((type_of% @SEQM_3.th15.{u}) ∧ ((type_of% @SEQM_3.th16.{u}) ∧
    (type_of% @SEQM_3.th17.{u})))) ∧ (((type_of% @SEQM_3.th18.{u}) ∧ ((type_of% @SEQM_3.th20.{u}) ∧
    (type_of% @SEQM_3.th21.{u}))) ∧ (((type_of% @SEQM_3.th22.{u}) ∧ (type_of% @SEQM_3.th23.{u})) ∧
    ((type_of% @SEQM_3.th26.{u}) ∧ (type_of% @SEQM_3.th30.{u}))))) ∧ ((((type_of% @SEQM_3.th31.{u})
    ∧ ((type_of% @SEQM_3.th32.{u}) ∧ (type_of% @SEQM_3.th33.{u}))) ∧ ((type_of% @SEQM_3.th35.{u}) ∧
    ((type_of% @SEQM_3.th37.{u}) ∧ (type_of% @SEQM_3.th38.{u})))) ∧ (((type_of% @SEQM_3.th39.{u}) ∧
    ((type_of% @SEQM_3.th40.{u, v}) ∧ (type_of% @SEQM_3.th42.{u}))) ∧ (((type_of% @SEQM_3.th43.{u})
    ∧ (type_of% @SEQM_3.th44.{u})) ∧ ((type_of% @SEQM_3.def10.{u}) ∧
    (type_of% @SEQM_3.th46.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @SEQM_3.def5.{u} (And.intro @SEQM_3.th9.{u}
    @SEQM_3.th10.{u})) (And.intro @SEQM_3.th15.{u} (And.intro @SEQM_3.th16.{u} @SEQM_3.th17.{u})))
    (And.intro (And.intro @SEQM_3.th18.{u} (And.intro @SEQM_3.th20.{u} @SEQM_3.th21.{u})) (And.intro
    (And.intro @SEQM_3.th22.{u} @SEQM_3.th23.{u}) (And.intro @SEQM_3.th26.{u} @SEQM_3.th30.{u}))))
    (And.intro (And.intro (And.intro @SEQM_3.th31.{u} (And.intro @SEQM_3.th32.{u} @SEQM_3.th33.{u}))
    (And.intro @SEQM_3.th35.{u} (And.intro @SEQM_3.th37.{u} @SEQM_3.th38.{u}))) (And.intro
    (And.intro @SEQM_3.th39.{u} (And.intro @SEQM_3.th40.{u, v} @SEQM_3.th42.{u})) (And.intro
    (And.intro @SEQM_3.th43.{u} @SEQM_3.th44.{u}) (And.intro @SEQM_3.def10.{u} @SEQM_3.th46.{u})))))

/-- Conjunction of the 13 frontier theorems of RFINSEQ. -/
theorem article_RFINSEQ : ((((type_of% @RFINSEQ.coim_isFinite.{u}) ∧ ((type_of% @RFINSEQ.th2.{u}) ∧
    (type_of% @RFINSEQ.th14.{u}))) ∧ ((type_of% @RFINSEQ.th15.{u}) ∧ ((type_of% @RFINSEQ.th17.{u}) ∧
    (type_of% @RFINSEQ.th21.{u})))) ∧ (((type_of% @RFINSEQ.th24.{u}) ∧ ((type_of% @RFINSEQ.th25.{u})
    ∧ (type_of% @RFINSEQ.th26.{u}))) ∧ (((type_of% @RFINSEQ.th27.{u}) ∧
    (type_of% @RFINSEQ.th28.{u})) ∧ ((type_of% @RFINSEQ.th32.{u}) ∧ (type_of% @RFINSEQ.th33.{u})))))
    :=
  (And.intro (And.intro (And.intro @RFINSEQ.coim_isFinite.{u} (And.intro @RFINSEQ.th2.{u}
    @RFINSEQ.th14.{u})) (And.intro @RFINSEQ.th15.{u} (And.intro @RFINSEQ.th17.{u}
    @RFINSEQ.th21.{u}))) (And.intro (And.intro @RFINSEQ.th24.{u} (And.intro @RFINSEQ.th25.{u}
    @RFINSEQ.th26.{u})) (And.intro (And.intro @RFINSEQ.th27.{u} @RFINSEQ.th28.{u}) (And.intro
    @RFINSEQ.th32.{u} @RFINSEQ.th33.{u}))))

/-- Conjunction of the 76 frontier theorems of SEQ_4. -/
theorem article_SEQ_4 : (((((((type_of% @SEQ_4.th1.{u}) ∧ (type_of% @SEQ_4.th4.{u})) ∧
    ((type_of% @SEQ_4.th11.{u}) ∧ (type_of% @SEQ_4.th12.{u}))) ∧ (((type_of% @SEQ_4.th13.{u}) ∧
    (type_of% @SEQ_4.th14.{u})) ∧ ((type_of% @SEQ_4.th15.{u}) ∧ ((type_of% @SEQ_4.th18b.{u}) ∧
    (type_of% @SEQ_4.th23b.{u}))))) ∧ ((((type_of% @SEQ_4.th27b.{u}) ∧ (type_of% @SEQ_4.th29b.{u}))
    ∧ ((type_of% @SEQ_4.th30b.{u}) ∧ ((type_of% @SEQ_4.th33b.{u}) ∧ (type_of% @SEQ_4.th34b.{u})))) ∧
    (((type_of% @SEQ_4.th37b.{u}) ∧ (type_of% @SEQ_4.th38b.{u})) ∧ ((type_of% @SEQ_4.th42.{u}) ∧
    ((type_of% @SEQ_4.th46.{u}) ∧ (type_of% @SEQ_4.th47.{u})))))) ∧ (((((type_of% @SEQ_4.th48.{u}) ∧
    (type_of% @SEQ_4.min_mem_NAT.{u})) ∧ ((type_of% @SEQ_4.th49.{u}) ∧ (type_of% @SEQ_4.th52.{u})))
    ∧ (((type_of% @SEQ_4.diffcomplex_eq.{u}) ∧ (type_of% @SEQ_4.th53.{u})) ∧
    ((type_of% @SEQ_4.th55.{u}) ∧ ((type_of% @SEQ_4.th56.{u}) ∧
    (type_of% @SEQ_4.abscomplex_isFunctionOf.{u}))))) ∧ ((((type_of% @SEQ_4.def5.{u}) ∧
    (type_of% @SEQ_4.COMPLEXn_nonempty.{u})) ∧ ((type_of% @SEQ_4.th59.{u}) ∧
    ((type_of% @SEQ_4.th62.{u}) ∧ (type_of% @SEQ_4.th64.{u})))) ∧ (((type_of% @SEQ_4.th65.{u}) ∧
    (type_of% @SEQ_4.th66.{u})) ∧ ((type_of% @SEQ_4.th68.{u}) ∧ ((type_of% @SEQ_4.th69.{u}) ∧
    (type_of% @SEQ_4.th70.{u}))))))) ∧ ((((((type_of% @SEQ_4.th72.{u}) ∧ (type_of% @SEQ_4.th77.{u}))
    ∧ ((type_of% @SEQ_4.th83.{u}) ∧ (type_of% @SEQ_4.th84.{u}))) ∧ (((type_of% @SEQ_4.th85.{u}) ∧
    (type_of% @SEQ_4.th86.{u})) ∧ ((type_of% @SEQ_4.th87.{u}) ∧ ((type_of% @SEQ_4.th88.{u}) ∧
    (type_of% @SEQ_4.th97.{u}))))) ∧ ((((type_of% @SEQ_4.th100.{u}) ∧ (type_of% @SEQ_4.th101.{u})) ∧
    ((type_of% @SEQ_4.th103.{u}) ∧ ((type_of% @SEQ_4.th106.{u}) ∧ (type_of% @SEQ_4.th107.{u})))) ∧
    (((type_of% @SEQ_4.th108.{u}) ∧ (type_of% @SEQ_4.th109.{u})) ∧ ((type_of% @SEQ_4.Ball_sub.{u}) ∧
    ((type_of% @SEQ_4.th111.{u}) ∧ (type_of% @SEQ_4.th112.{u})))))) ∧
    (((((type_of% @SEQ_4.def17.{u}) ∧ (type_of% @SEQ_4.th117.{u})) ∧ ((type_of% @SEQ_4.th118.{u}) ∧
    (type_of% @SEQ_4.th121.{u}))) ∧ (((type_of% @SEQ_4.th122.{u}) ∧ (type_of% @SEQ_4.def19.{u})) ∧
    ((type_of% @SEQ_4.th128.{u}) ∧ ((type_of% @SEQ_4.th129.{u}) ∧ (type_of% @SEQ_4.th130.{u}))))) ∧
    ((((type_of% @SEQ_4.th131.{u}) ∧ (type_of% @SEQ_4.th132.{u})) ∧ ((type_of% @SEQ_4.th134.{u}) ∧
    ((type_of% @SEQ_4.th135.{u}) ∧ (type_of% @SEQ_4.th136.{u})))) ∧
    (((type_of% @SEQ_4.def21_unique.{u}) ∧
    (type_of% @SEQ_4.exists_nonempty_bounded_subset_REAL.{u})) ∧ ((type_of% @SEQ_4.th142.{u}) ∧
    ((type_of% @SEQ_4.th143.{u}) ∧ (type_of% @SEQ_4.th144.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @SEQ_4.th1.{u} @SEQ_4.th4.{u})
    (And.intro @SEQ_4.th11.{u} @SEQ_4.th12.{u})) (And.intro (And.intro @SEQ_4.th13.{u}
    @SEQ_4.th14.{u}) (And.intro @SEQ_4.th15.{u} (And.intro @SEQ_4.th18b.{u} @SEQ_4.th23b.{u}))))
    (And.intro (And.intro (And.intro @SEQ_4.th27b.{u} @SEQ_4.th29b.{u}) (And.intro @SEQ_4.th30b.{u}
    (And.intro @SEQ_4.th33b.{u} @SEQ_4.th34b.{u}))) (And.intro (And.intro @SEQ_4.th37b.{u}
    @SEQ_4.th38b.{u}) (And.intro @SEQ_4.th42.{u} (And.intro @SEQ_4.th46.{u} @SEQ_4.th47.{u})))))
    (And.intro (And.intro (And.intro (And.intro @SEQ_4.th48.{u} @SEQ_4.min_mem_NAT.{u}) (And.intro
    @SEQ_4.th49.{u} @SEQ_4.th52.{u})) (And.intro (And.intro @SEQ_4.diffcomplex_eq.{u}
    @SEQ_4.th53.{u}) (And.intro @SEQ_4.th55.{u} (And.intro @SEQ_4.th56.{u}
    @SEQ_4.abscomplex_isFunctionOf.{u})))) (And.intro (And.intro (And.intro @SEQ_4.def5.{u}
    @SEQ_4.COMPLEXn_nonempty.{u}) (And.intro @SEQ_4.th59.{u} (And.intro @SEQ_4.th62.{u}
    @SEQ_4.th64.{u}))) (And.intro (And.intro @SEQ_4.th65.{u} @SEQ_4.th66.{u}) (And.intro
    @SEQ_4.th68.{u} (And.intro @SEQ_4.th69.{u} @SEQ_4.th70.{u})))))) (And.intro (And.intro
    (And.intro (And.intro (And.intro @SEQ_4.th72.{u} @SEQ_4.th77.{u}) (And.intro @SEQ_4.th83.{u}
    @SEQ_4.th84.{u})) (And.intro (And.intro @SEQ_4.th85.{u} @SEQ_4.th86.{u}) (And.intro
    @SEQ_4.th87.{u} (And.intro @SEQ_4.th88.{u} @SEQ_4.th97.{u})))) (And.intro (And.intro (And.intro
    @SEQ_4.th100.{u} @SEQ_4.th101.{u}) (And.intro @SEQ_4.th103.{u} (And.intro @SEQ_4.th106.{u}
    @SEQ_4.th107.{u}))) (And.intro (And.intro @SEQ_4.th108.{u} @SEQ_4.th109.{u}) (And.intro
    @SEQ_4.Ball_sub.{u} (And.intro @SEQ_4.th111.{u} @SEQ_4.th112.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @SEQ_4.def17.{u} @SEQ_4.th117.{u}) (And.intro @SEQ_4.th118.{u}
    @SEQ_4.th121.{u})) (And.intro (And.intro @SEQ_4.th122.{u} @SEQ_4.def19.{u}) (And.intro
    @SEQ_4.th128.{u} (And.intro @SEQ_4.th129.{u} @SEQ_4.th130.{u})))) (And.intro (And.intro
    (And.intro @SEQ_4.th131.{u} @SEQ_4.th132.{u}) (And.intro @SEQ_4.th134.{u} (And.intro
    @SEQ_4.th135.{u} @SEQ_4.th136.{u}))) (And.intro (And.intro @SEQ_4.def21_unique.{u}
    @SEQ_4.exists_nonempty_bounded_subset_REAL.{u}) (And.intro @SEQ_4.th142.{u} (And.intro
    @SEQ_4.th143.{u} @SEQ_4.th144.{u})))))))

/-- Conjunction of the 16 frontier theorems of RCOMP_1. -/
theorem article_RCOMP_1 : (((((type_of% @RCOMP_1.halfOpenR_subset_REAL.{u}) ∧
    (type_of% @RCOMP_1.halfOpenL_subset_REAL.{u})) ∧ ((type_of% @RCOMP_1.th3.{u}) ∧
    (type_of% @RCOMP_1.th6.{u}))) ∧ (((type_of% @RCOMP_1.openInt_isOpen.{u}) ∧
    (type_of% @RCOMP_1.compact_isClosed.{u})) ∧ ((type_of% @RCOMP_1.th9.{u}) ∧
    (type_of% @RCOMP_1.th11.{u})))) ∧ ((((type_of% @RCOMP_1.th15.{u}) ∧
    (type_of% @RCOMP_1.exists_open_subset_REAL.{u})) ∧ ((type_of% @RCOMP_1.exists_neighbourhood.{u})
    ∧ (type_of% @RCOMP_1.neighbourhood_isOpen.{u}))) ∧ (((type_of% @RCOMP_1.th16.{u}) ∧
    (type_of% @RCOMP_1.th17.{u})) ∧ ((type_of% @RCOMP_1.th20.{u}) ∧ (type_of% @RCOMP_1.th23.{u})))))
    :=
  (And.intro (And.intro (And.intro (And.intro @RCOMP_1.halfOpenR_subset_REAL.{u}
    @RCOMP_1.halfOpenL_subset_REAL.{u}) (And.intro @RCOMP_1.th3.{u} @RCOMP_1.th6.{u})) (And.intro
    (And.intro @RCOMP_1.openInt_isOpen.{u} @RCOMP_1.compact_isClosed.{u}) (And.intro
    @RCOMP_1.th9.{u} @RCOMP_1.th11.{u}))) (And.intro (And.intro (And.intro @RCOMP_1.th15.{u}
    @RCOMP_1.exists_open_subset_REAL.{u}) (And.intro @RCOMP_1.exists_neighbourhood.{u}
    @RCOMP_1.neighbourhood_isOpen.{u})) (And.intro (And.intro @RCOMP_1.th16.{u} @RCOMP_1.th17.{u})
    (And.intro @RCOMP_1.th20.{u} @RCOMP_1.th23.{u}))))

/-- Conjunction of the 43 frontier theorems of RFUNCT_2. -/
theorem article_RFUNCT_2 : ((((((type_of% @RFUNCT_2.th1.{u}) ∧ (type_of% @RFUNCT_2.th2.{u})) ∧
    ((type_of% @RFUNCT_2.th4.{u}) ∧ ((type_of% @RFUNCT_2.th5.{u}) ∧ (type_of% @RFUNCT_2.th6.{u}))))
    ∧ (((type_of% @RFUNCT_2.th7.{u}) ∧ (type_of% @RFUNCT_2.th13.{u})) ∧
    ((type_of% @RFUNCT_2.th14.{u}) ∧ ((type_of% @RFUNCT_2.th15.{u}) ∧
    (type_of% @RFUNCT_2.th16.{u}))))) ∧ ((((type_of% @RFUNCT_2.th17.{u}) ∧
    (type_of% @RFUNCT_2.th19.{u})) ∧ ((type_of% @RFUNCT_2.nondec_isMonotone.{u}) ∧
    ((type_of% @RFUNCT_2.noninc_isMonotone.{u}) ∧ (type_of% @RFUNCT_2.th24.{u})))) ∧
    (((type_of% @RFUNCT_2.th25.{u}) ∧ ((type_of% @RFUNCT_2.exists_trivial_partFunc.{u}) ∧
    (type_of% @RFUNCT_2.restrict_isIncreasing.{u}))) ∧
    ((type_of% @RFUNCT_2.restrict_isDecreasing.{u}) ∧
    ((type_of% @RFUNCT_2.restrict_isNonDecreasing.{u}) ∧
    (type_of% @RFUNCT_2.restrict_isNonIncreasing.{u})))))) ∧ (((((type_of% @RFUNCT_2.th26.{u}) ∧
    (type_of% @RFUNCT_2.th27.{u})) ∧ ((type_of% @RFUNCT_2.th28.{u}) ∧ ((type_of% @RFUNCT_2.th29.{u})
    ∧ (type_of% @RFUNCT_2.th30.{u})))) ∧ (((type_of% @RFUNCT_2.th31.{u}) ∧
    ((type_of% @RFUNCT_2.th33.{u}) ∧ (type_of% @RFUNCT_2.th35.{u}))) ∧
    ((type_of% @RFUNCT_2.th38.{u}) ∧ ((type_of% @RFUNCT_2.th39.{u}) ∧
    (type_of% @RFUNCT_2.th40.{u}))))) ∧ ((((type_of% @RFUNCT_2.th41.{u}) ∧
    (type_of% @RFUNCT_2.th42.{u})) ∧ ((type_of% @RFUNCT_2.th44.{u}) ∧ ((type_of% @RFUNCT_2.th45.{u})
    ∧ (type_of% @RFUNCT_2.th46.{u})))) ∧ (((type_of% @RFUNCT_2.th47.{u}) ∧
    ((type_of% @RFUNCT_2.th48.{u}) ∧ (type_of% @RFUNCT_2.th49.{u}))) ∧
    ((type_of% @RFUNCT_2.th50.{u}) ∧ ((type_of% @RFUNCT_2.th51.{u}) ∧
    (type_of% @RFUNCT_2.th52.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RFUNCT_2.th1.{u} @RFUNCT_2.th2.{u})
    (And.intro @RFUNCT_2.th4.{u} (And.intro @RFUNCT_2.th5.{u} @RFUNCT_2.th6.{u}))) (And.intro
    (And.intro @RFUNCT_2.th7.{u} @RFUNCT_2.th13.{u}) (And.intro @RFUNCT_2.th14.{u} (And.intro
    @RFUNCT_2.th15.{u} @RFUNCT_2.th16.{u})))) (And.intro (And.intro (And.intro @RFUNCT_2.th17.{u}
    @RFUNCT_2.th19.{u}) (And.intro @RFUNCT_2.nondec_isMonotone.{u} (And.intro
    @RFUNCT_2.noninc_isMonotone.{u} @RFUNCT_2.th24.{u}))) (And.intro (And.intro @RFUNCT_2.th25.{u}
    (And.intro @RFUNCT_2.exists_trivial_partFunc.{u} @RFUNCT_2.restrict_isIncreasing.{u}))
    (And.intro @RFUNCT_2.restrict_isDecreasing.{u} (And.intro @RFUNCT_2.restrict_isNonDecreasing.{u}
    @RFUNCT_2.restrict_isNonIncreasing.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @RFUNCT_2.th26.{u} @RFUNCT_2.th27.{u}) (And.intro @RFUNCT_2.th28.{u} (And.intro
    @RFUNCT_2.th29.{u} @RFUNCT_2.th30.{u}))) (And.intro (And.intro @RFUNCT_2.th31.{u} (And.intro
    @RFUNCT_2.th33.{u} @RFUNCT_2.th35.{u})) (And.intro @RFUNCT_2.th38.{u} (And.intro
    @RFUNCT_2.th39.{u} @RFUNCT_2.th40.{u})))) (And.intro (And.intro (And.intro @RFUNCT_2.th41.{u}
    @RFUNCT_2.th42.{u}) (And.intro @RFUNCT_2.th44.{u} (And.intro @RFUNCT_2.th45.{u}
    @RFUNCT_2.th46.{u}))) (And.intro (And.intro @RFUNCT_2.th47.{u} (And.intro @RFUNCT_2.th48.{u}
    @RFUNCT_2.th49.{u})) (And.intro @RFUNCT_2.th50.{u} (And.intro @RFUNCT_2.th51.{u}
    @RFUNCT_2.th52.{u}))))))

/-- Conjunction of the 20 frontier theorems of PREPOWER. -/
theorem article_PREPOWER : (((((type_of% @PREPOWER.th2.{u}) ∧ (type_of% @PREPOWER.th3.{u})) ∧
    ((type_of% @PREPOWER.th13.{u}) ∧ ((type_of% @PREPOWER.th15.{u}) ∧
    (type_of% @PREPOWER.th24.{u})))) ∧ (((type_of% @PREPOWER.th32.{u}) ∧
    (type_of% @PREPOWER.th38.{u})) ∧ ((type_of% @PREPOWER.th58.{u}) ∧ ((type_of% @PREPOWER.th61.{u})
    ∧ (type_of% @PREPOWER.th65.{u}))))) ∧ ((((type_of% @PREPOWER.th66.{u}) ∧
    (type_of% @PREPOWER.exists_rational_sequence.{u})) ∧ ((type_of% @PREPOWER.th72.{u}) ∧
    ((type_of% @PREPOWER.th85.{u}) ∧ (type_of% @PREPOWER.th87.{u})))) ∧
    (((type_of% @PREPOWER.th92.{u}) ∧ (type_of% @PREPOWER.th93.{u})) ∧
    ((type_of% @PREPOWER.th95.{u}) ∧ ((type_of% @PREPOWER.th97.{u}) ∧
    (type_of% @PREPOWER.th98.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @PREPOWER.th2.{u} @PREPOWER.th3.{u}) (And.intro
    @PREPOWER.th13.{u} (And.intro @PREPOWER.th15.{u} @PREPOWER.th24.{u}))) (And.intro (And.intro
    @PREPOWER.th32.{u} @PREPOWER.th38.{u}) (And.intro @PREPOWER.th58.{u} (And.intro
    @PREPOWER.th61.{u} @PREPOWER.th65.{u})))) (And.intro (And.intro (And.intro @PREPOWER.th66.{u}
    @PREPOWER.exists_rational_sequence.{u}) (And.intro @PREPOWER.th72.{u} (And.intro
    @PREPOWER.th85.{u} @PREPOWER.th87.{u}))) (And.intro (And.intro @PREPOWER.th92.{u}
    @PREPOWER.th93.{u}) (And.intro @PREPOWER.th95.{u} (And.intro @PREPOWER.th97.{u}
    @PREPOWER.th98.{u})))))

/-- Conjunction of the 36 frontier theorems of FINSEQ_5. -/
theorem article_FINSEQ_5 : ((((((type_of% @FINSEQ_5.th1.{u}) ∧ (type_of% @FINSEQ_5.th3.{u})) ∧
    ((type_of% @FINSEQ_5.th4.{u}) ∧ (type_of% @FINSEQ_5.th5.{u}))) ∧
    (((type_of% @FINSEQ_5.singletonSeq_isTrivial.{u}) ∧
    (type_of% @FINSEQ_5.exists_oneToOne_nonempty_finSeq.{u})) ∧ ((type_of% @FINSEQ_5.th9.{u}) ∧
    ((type_of% @FINSEQ_5.exists_oneToOne_nonempty_finSeqOf.{u}) ∧ (type_of% @FINSEQ_5.th12.{u})))))
    ∧ ((((type_of% @FINSEQ_5.th13.{u}) ∧ (type_of% @FINSEQ_5.th23.{u})) ∧
    ((type_of% @FINSEQ_5.th25.{u}) ∧ (type_of% @FINSEQ_5.th30.{u}))) ∧
    (((type_of% @FINSEQ_5.th37.{u}) ∧ (type_of% @FINSEQ_5.th40.{u})) ∧
    ((type_of% @FINSEQ_5.th41.{u}) ∧ ((type_of% @FINSEQ_5.th47.{u}) ∧
    (type_of% @FINSEQ_5.th51.{u})))))) ∧ (((((type_of% @FINSEQ_5.th55.{u}) ∧
    (type_of% @FINSEQ_5.th61.{u})) ∧ ((type_of% @FINSEQ_5.rev_isFinSequenceOf.{u}) ∧
    (type_of% @FINSEQ_5.th65.{u}))) ∧ (((type_of% @FINSEQ_5.ins_isFinSequenceOf.{u}) ∧
    (type_of% @FINSEQ_5.th67.{u})) ∧ ((type_of% @FINSEQ_5.th68.{u}) ∧
    ((type_of% @FINSEQ_5.ins_nonempty.{u}) ∧ (type_of% @FINSEQ_5.th71.{u}))))) ∧
    ((((type_of% @FINSEQ_5.th73.{u}) ∧ (type_of% @FINSEQ_5.th75.{u})) ∧
    ((type_of% @FINSEQ_5.th77.{u}) ∧ (type_of% @FINSEQ_5.th78.{u}))) ∧
    (((type_of% @FINSEQ_5.th79.{u}) ∧ (type_of% @FINSEQ_5.exists_nontrivial_finSeq.{u})) ∧
    ((type_of% @FINSEQ_5.th81.{u}) ∧ ((type_of% @FINSEQ_5.th83.{u}) ∧
    (type_of% @FINSEQ_5.th84.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FINSEQ_5.th1.{u} @FINSEQ_5.th3.{u})
    (And.intro @FINSEQ_5.th4.{u} @FINSEQ_5.th5.{u})) (And.intro (And.intro
    @FINSEQ_5.singletonSeq_isTrivial.{u} @FINSEQ_5.exists_oneToOne_nonempty_finSeq.{u}) (And.intro
    @FINSEQ_5.th9.{u} (And.intro @FINSEQ_5.exists_oneToOne_nonempty_finSeqOf.{u}
    @FINSEQ_5.th12.{u})))) (And.intro (And.intro (And.intro @FINSEQ_5.th13.{u} @FINSEQ_5.th23.{u})
    (And.intro @FINSEQ_5.th25.{u} @FINSEQ_5.th30.{u})) (And.intro (And.intro @FINSEQ_5.th37.{u}
    @FINSEQ_5.th40.{u}) (And.intro @FINSEQ_5.th41.{u} (And.intro @FINSEQ_5.th47.{u}
    @FINSEQ_5.th51.{u}))))) (And.intro (And.intro (And.intro (And.intro @FINSEQ_5.th55.{u}
    @FINSEQ_5.th61.{u}) (And.intro @FINSEQ_5.rev_isFinSequenceOf.{u} @FINSEQ_5.th65.{u})) (And.intro
    (And.intro @FINSEQ_5.ins_isFinSequenceOf.{u} @FINSEQ_5.th67.{u}) (And.intro @FINSEQ_5.th68.{u}
    (And.intro @FINSEQ_5.ins_nonempty.{u} @FINSEQ_5.th71.{u})))) (And.intro (And.intro (And.intro
    @FINSEQ_5.th73.{u} @FINSEQ_5.th75.{u}) (And.intro @FINSEQ_5.th77.{u} @FINSEQ_5.th78.{u}))
    (And.intro (And.intro @FINSEQ_5.th79.{u} @FINSEQ_5.exists_nontrivial_finSeq.{u}) (And.intro
    @FINSEQ_5.th81.{u} (And.intro @FINSEQ_5.th83.{u} @FINSEQ_5.th84.{u}))))))

/-- Conjunction of the 35 frontier theorems of REWRITE1. -/
theorem article_REWRITE1 : ((((((type_of% @REWRITE1.th3.{u}) ∧ (type_of% @REWRITE1.th4.{u})) ∧
    ((type_of% @REWRITE1.th5.{u}) ∧ (type_of% @REWRITE1.isRedSequence_exists.{u}))) ∧
    (((type_of% @REWRITE1.th19.{u}) ∧ (type_of% @REWRITE1.th23.{u})) ∧
    ((type_of% @REWRITE1.th27.{u}) ∧ (type_of% @REWRITE1.th28.{u})))) ∧
    ((((type_of% @REWRITE1.th36.{u}) ∧ (type_of% @REWRITE1.th39.{u})) ∧
    ((type_of% @REWRITE1.th40.{u}) ∧ (type_of% @REWRITE1.th41.{u}))) ∧
    (((type_of% @REWRITE1.th42.{u}) ∧ (type_of% @REWRITE1.th43.{u})) ∧
    ((type_of% @REWRITE1.def12_unique.{u}) ∧ ((type_of% @REWRITE1.empty_normalizing.{u}) ∧
    (type_of% @REWRITE1.th47.{u})))))) ∧ (((((type_of% @REWRITE1.commutesWeakly_symm.{u}) ∧
    (type_of% @REWRITE1.th48.{u})) ∧ ((type_of% @REWRITE1.th50.{u}) ∧
    (type_of% @REWRITE1.th52.{u}))) ∧ (((type_of% @REWRITE1.un_weaklyNormalizing_churchRosser.{u}) ∧
    (type_of% @REWRITE1.empty_subcommutative.{u})) ∧ ((type_of% @REWRITE1.th53.{u}) ∧
    ((type_of% @REWRITE1.newman_lemma.{u}) ∧ (type_of% @REWRITE1.complete_iff.{u}))))) ∧
    ((((type_of% @REWRITE1.exists_nonempty_complete.{u}) ∧ (type_of% @REWRITE1.th56.{u})) ∧
    ((type_of% @REWRITE1.th58.{u}) ∧ (type_of% @REWRITE1.areEquivalent_symm.{u}))) ∧
    (((type_of% @REWRITE1.th60.{u}) ∧ (type_of% @REWRITE1.th61.{u})) ∧
    ((type_of% @REWRITE1.isCompletion_exists.{u}) ∧ ((type_of% @REWRITE1.th64.{u}) ∧
    (type_of% @REWRITE1.th65.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @REWRITE1.th3.{u} @REWRITE1.th4.{u})
    (And.intro @REWRITE1.th5.{u} @REWRITE1.isRedSequence_exists.{u})) (And.intro (And.intro
    @REWRITE1.th19.{u} @REWRITE1.th23.{u}) (And.intro @REWRITE1.th27.{u} @REWRITE1.th28.{u})))
    (And.intro (And.intro (And.intro @REWRITE1.th36.{u} @REWRITE1.th39.{u}) (And.intro
    @REWRITE1.th40.{u} @REWRITE1.th41.{u})) (And.intro (And.intro @REWRITE1.th42.{u}
    @REWRITE1.th43.{u}) (And.intro @REWRITE1.def12_unique.{u} (And.intro
    @REWRITE1.empty_normalizing.{u} @REWRITE1.th47.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @REWRITE1.commutesWeakly_symm.{u} @REWRITE1.th48.{u}) (And.intro @REWRITE1.th50.{u}
    @REWRITE1.th52.{u})) (And.intro (And.intro @REWRITE1.un_weaklyNormalizing_churchRosser.{u}
    @REWRITE1.empty_subcommutative.{u}) (And.intro @REWRITE1.th53.{u} (And.intro
    @REWRITE1.newman_lemma.{u} @REWRITE1.complete_iff.{u})))) (And.intro (And.intro (And.intro
    @REWRITE1.exists_nonempty_complete.{u} @REWRITE1.th56.{u}) (And.intro @REWRITE1.th58.{u}
    @REWRITE1.areEquivalent_symm.{u})) (And.intro (And.intro @REWRITE1.th60.{u} @REWRITE1.th61.{u})
    (And.intro @REWRITE1.isCompletion_exists.{u} (And.intro @REWRITE1.th64.{u}
    @REWRITE1.th65.{u}))))))

/-- Conjunction of the 79 frontier theorems of FUNCT_7. -/
theorem article_FUNCT_7 : (((((((type_of% @FUNCT_7.th2.{u}) ∧ (type_of% @FUNCT_7.th5.{u})) ∧
    ((type_of% @FUNCT_7.dotArrow_nonempty.{u}) ∧ (type_of% @FUNCT_7.pairMapsTo_nonempty.{u}))) ∧
    (((type_of% @FUNCT_7.th7.{u}) ∧ (type_of% @FUNCT_7.th8.{u})) ∧ ((type_of% @FUNCT_7.th11.{u}) ∧
    ((type_of% @FUNCT_7.th13.{u}) ∧ (type_of% @FUNCT_7.th14.{u}))))) ∧
    ((((type_of% @FUNCT_7.th15.{u}) ∧ (type_of% @FUNCT_7.th16.{u})) ∧ ((type_of% @FUNCT_7.th17.{u})
    ∧ ((type_of% @FUNCT_7.th19.{u}) ∧ (type_of% @FUNCT_7.th20.{u})))) ∧
    (((type_of% @FUNCT_7.th21.{u}) ∧
    (type_of% @FUNCT_7.exists_nonempty_functionYielding_finseq.{u})) ∧
    ((type_of% @FUNCT_7.sch1_Kappa2D.{u}) ∧ ((type_of% @FUNCT_7.sch2_FinMono.{u}) ∧
    (type_of% @FUNCT_7.sch3_CardMono.{u})))))) ∧ (((((type_of% @FUNCT_7.th24.{u}) ∧
    (type_of% @FUNCT_7.th33.{u})) ∧ ((type_of% @FUNCT_7.th36.{u}) ∧ ((type_of% @FUNCT_7.th37.{u}) ∧
    (type_of% @FUNCT_7.th38.{u})))) ∧ (((type_of% @FUNCT_7.def4.{u}) ∧ (type_of% @FUNCT_7.th43.{u}))
    ∧ ((type_of% @FUNCT_7.th48.{u}) ∧ ((type_of% @FUNCT_7.th50.{u}) ∧
    (type_of% @FUNCT_7.th55.{u}))))) ∧ ((((type_of% @FUNCT_7.th56.{u}) ∧
    (type_of% @FUNCT_7.th60.{u})) ∧ ((type_of% @FUNCT_7.exists_nonempty_funcSeqLike.{u}) ∧
    ((type_of% @FUNCT_7.th63.{u}) ∧ (type_of% @FUNCT_7.th64.{u})))) ∧ (((type_of% @FUNCT_7.th65.{u})
    ∧ (type_of% @FUNCT_7.isFuncSequenceOf_exists.{u})) ∧
    ((type_of% @FUNCT_7.compose_isFunctionOf.{u}) ∧
    ((type_of% @FUNCT_7.funcSequenceAlong_isFuncSeqLike.{u}) ∧ (type_of% @FUNCT_7.th67.{u}))))))) ∧
    ((((((type_of% @FUNCT_7.relSeq_apply_isRelation.{u}) ∧ (type_of% @FUNCT_7.th73.{u})) ∧
    ((type_of% @FUNCT_7.th76.{u}) ∧ ((type_of% @FUNCT_7.th81.{u}) ∧ (type_of% @FUNCT_7.th82.{u}))))
    ∧ (((type_of% @FUNCT_7.th84.{u}) ∧ (type_of% @FUNCT_7.th85.{u})) ∧ ((type_of% @FUNCT_7.th86.{u})
    ∧ ((type_of% @FUNCT_7.th87.{u}) ∧ (type_of% @FUNCT_7.th88.{u}))))) ∧
    ((((type_of% @FUNCT_7.th91.{u}) ∧ (type_of% @FUNCT_7.th92.{u})) ∧ ((type_of% @FUNCT_7.th93.{u})
    ∧ ((type_of% @FUNCT_7.th95.{u}) ∧ (type_of% @FUNCT_7.th97.{u})))) ∧
    (((type_of% @FUNCT_7.th98.{u}) ∧ (type_of% @FUNCT_7.th101.{u})) ∧ ((type_of% @FUNCT_7.sch6.{u})
    ∧ ((type_of% @FUNCT_7.th106.{u}) ∧ (type_of% @FUNCT_7.th107.{u})))))) ∧
    (((((type_of% @FUNCT_7.th108.{u}) ∧ (type_of% @FUNCT_7.th109.{u})) ∧
    ((type_of% @FUNCT_7.th112.{u}) ∧ ((type_of% @FUNCT_7.th113.{u}) ∧
    (type_of% @FUNCT_7.th114.{u})))) ∧ (((type_of% @FUNCT_7.th117.{u}) ∧
    (type_of% @FUNCT_7.followedBy2_isFunctionOf.{u})) ∧ ((type_of% @FUNCT_7.th126.{u}) ∧
    ((type_of% @FUNCT_7.th127.{u}) ∧ (type_of% @FUNCT_7.update_isFunctionOf.{u}))))) ∧
    ((((type_of% @FUNCT_7.th128.{u}) ∧ (type_of% @FUNCT_7.th129.{u})) ∧
    ((type_of% @FUNCT_7.th130.{u}) ∧ ((type_of% @FUNCT_7.th132.{u}) ∧
    (type_of% @FUNCT_7.th133.{u})))) ∧ (((type_of% @FUNCT_7.th136.{u}) ∧
    (type_of% @FUNCT_7.th137.{u})) ∧ ((type_of% @FUNCT_7.update_isXvalued.{u}) ∧
    ((type_of% @FUNCT_7.th138.{u}) ∧ (type_of% @FUNCT_7.th139.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @FUNCT_7.th2.{u}
    @FUNCT_7.th5.{u}) (And.intro @FUNCT_7.dotArrow_nonempty.{u} @FUNCT_7.pairMapsTo_nonempty.{u}))
    (And.intro (And.intro @FUNCT_7.th7.{u} @FUNCT_7.th8.{u}) (And.intro @FUNCT_7.th11.{u} (And.intro
    @FUNCT_7.th13.{u} @FUNCT_7.th14.{u})))) (And.intro (And.intro (And.intro @FUNCT_7.th15.{u}
    @FUNCT_7.th16.{u}) (And.intro @FUNCT_7.th17.{u} (And.intro @FUNCT_7.th19.{u}
    @FUNCT_7.th20.{u}))) (And.intro (And.intro @FUNCT_7.th21.{u}
    @FUNCT_7.exists_nonempty_functionYielding_finseq.{u}) (And.intro @FUNCT_7.sch1_Kappa2D.{u}
    (And.intro @FUNCT_7.sch2_FinMono.{u} @FUNCT_7.sch3_CardMono.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @FUNCT_7.th24.{u} @FUNCT_7.th33.{u}) (And.intro @FUNCT_7.th36.{u}
    (And.intro @FUNCT_7.th37.{u} @FUNCT_7.th38.{u}))) (And.intro (And.intro @FUNCT_7.def4.{u}
    @FUNCT_7.th43.{u}) (And.intro @FUNCT_7.th48.{u} (And.intro @FUNCT_7.th50.{u}
    @FUNCT_7.th55.{u})))) (And.intro (And.intro (And.intro @FUNCT_7.th56.{u} @FUNCT_7.th60.{u})
    (And.intro @FUNCT_7.exists_nonempty_funcSeqLike.{u} (And.intro @FUNCT_7.th63.{u}
    @FUNCT_7.th64.{u}))) (And.intro (And.intro @FUNCT_7.th65.{u}
    @FUNCT_7.isFuncSequenceOf_exists.{u}) (And.intro @FUNCT_7.compose_isFunctionOf.{u} (And.intro
    @FUNCT_7.funcSequenceAlong_isFuncSeqLike.{u} @FUNCT_7.th67.{u})))))) (And.intro (And.intro
    (And.intro (And.intro (And.intro @FUNCT_7.relSeq_apply_isRelation.{u} @FUNCT_7.th73.{u})
    (And.intro @FUNCT_7.th76.{u} (And.intro @FUNCT_7.th81.{u} @FUNCT_7.th82.{u}))) (And.intro
    (And.intro @FUNCT_7.th84.{u} @FUNCT_7.th85.{u}) (And.intro @FUNCT_7.th86.{u} (And.intro
    @FUNCT_7.th87.{u} @FUNCT_7.th88.{u})))) (And.intro (And.intro (And.intro @FUNCT_7.th91.{u}
    @FUNCT_7.th92.{u}) (And.intro @FUNCT_7.th93.{u} (And.intro @FUNCT_7.th95.{u}
    @FUNCT_7.th97.{u}))) (And.intro (And.intro @FUNCT_7.th98.{u} @FUNCT_7.th101.{u}) (And.intro
    @FUNCT_7.sch6.{u} (And.intro @FUNCT_7.th106.{u} @FUNCT_7.th107.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @FUNCT_7.th108.{u} @FUNCT_7.th109.{u}) (And.intro @FUNCT_7.th112.{u}
    (And.intro @FUNCT_7.th113.{u} @FUNCT_7.th114.{u}))) (And.intro (And.intro @FUNCT_7.th117.{u}
    @FUNCT_7.followedBy2_isFunctionOf.{u}) (And.intro @FUNCT_7.th126.{u} (And.intro
    @FUNCT_7.th127.{u} @FUNCT_7.update_isFunctionOf.{u})))) (And.intro (And.intro (And.intro
    @FUNCT_7.th128.{u} @FUNCT_7.th129.{u}) (And.intro @FUNCT_7.th130.{u} (And.intro
    @FUNCT_7.th132.{u} @FUNCT_7.th133.{u}))) (And.intro (And.intro @FUNCT_7.th136.{u}
    @FUNCT_7.th137.{u}) (And.intro @FUNCT_7.update_isXvalued.{u} (And.intro @FUNCT_7.th138.{u}
    @FUNCT_7.th139.{u})))))))

/-- Conjunction of the 19 frontier theorems of SCHEME1. -/
theorem article_SCHEME1 : (((((type_of% @SCHEME1.th1.{u}) ∧ (type_of% @SCHEME1.th2.{u})) ∧
    ((type_of% @SCHEME1.th3.{u}) ∧ (type_of% @SCHEME1.th4.{u}))) ∧
    (((type_of% @SCHEME1.sch1_ExRealSubseq.{u}) ∧ (type_of% @SCHEME1.sch2_ExRealSeq2.{u})) ∧
    ((type_of% @SCHEME1.sch3_ExRealSeq3.{u}) ∧ ((type_of% @SCHEME1.sch4_ExRealSeq4.{u}) ∧
    (type_of% @SCHEME1.sch5_ExRealSeq5.{u}))))) ∧ ((((type_of% @SCHEME1.sch7_PartFuncExD29.{u}) ∧
    (type_of% @SCHEME1.sch8_PartFuncExD299.{u})) ∧ ((type_of% @SCHEME1.sch10_PartFuncExD39.{u}) ∧
    ((type_of% @SCHEME1.sch14_PartFuncExS4.{u}) ∧ (type_of% @SCHEME1.sch17_PartFuncExCS2.{u})))) ∧
    (((type_of% @SCHEME1.sch18_PartFuncExCS3.{u}) ∧ (type_of% @SCHEME1.sch19_ExFuncD3.{u})) ∧
    ((type_of% @SCHEME1.sch20_ExFuncD4.{u}) ∧ ((type_of% @SCHEME1.sch21_FuncExCD2.{u}) ∧
    (type_of% @SCHEME1.sch22_FuncExCD3.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @SCHEME1.th1.{u} @SCHEME1.th2.{u}) (And.intro
    @SCHEME1.th3.{u} @SCHEME1.th4.{u})) (And.intro (And.intro @SCHEME1.sch1_ExRealSubseq.{u}
    @SCHEME1.sch2_ExRealSeq2.{u}) (And.intro @SCHEME1.sch3_ExRealSeq3.{u} (And.intro
    @SCHEME1.sch4_ExRealSeq4.{u} @SCHEME1.sch5_ExRealSeq5.{u})))) (And.intro (And.intro (And.intro
    @SCHEME1.sch7_PartFuncExD29.{u} @SCHEME1.sch8_PartFuncExD299.{u}) (And.intro
    @SCHEME1.sch10_PartFuncExD39.{u} (And.intro @SCHEME1.sch14_PartFuncExS4.{u}
    @SCHEME1.sch17_PartFuncExCS2.{u}))) (And.intro (And.intro @SCHEME1.sch18_PartFuncExCS3.{u}
    @SCHEME1.sch19_ExFuncD3.{u}) (And.intro @SCHEME1.sch20_ExFuncD4.{u} (And.intro
    @SCHEME1.sch21_FuncExCD2.{u} @SCHEME1.sch22_FuncExCD3.{u})))))

/-- Conjunction of the 24 frontier theorems of ABIAN. -/
theorem article_ABIAN : (((((type_of% @ABIAN.def1.{u}) ∧ ((type_of% @ABIAN.even_sub_one_isOdd.{u}) ∧
    (type_of% @ABIAN.odd_sub_one_isEven.{u}))) ∧ ((type_of% @ABIAN.mul_even_isEven.{u}) ∧
    ((type_of% @ABIAN.even_sub_odd_isOdd.{u}) ∧ (type_of% @ABIAN.odd_sub_even_isOdd.{u})))) ∧
    (((type_of% @ABIAN.odd_sub_odd_isEven.{u}) ∧ ((type_of% @ABIAN.even_sub_even_isEven.{u}) ∧
    (type_of% @ABIAN.even_add_two_isEven.{u}))) ∧ ((type_of% @ABIAN.odd_add_two_isOdd.{u}) ∧
    ((type_of% @ABIAN.odd_ne_zero.{u}) ∧ (type_of% @ABIAN.th2.{u}))))) ∧
    ((((type_of% @ABIAN.th10.{u}) ∧ ((type_of% @ABIAN.def3.{u}) ∧ (type_of% @ABIAN.def4.{u}))) ∧
    ((type_of% @ABIAN.def5.{u}) ∧ ((type_of% @ABIAN.def6.{u}) ∧
    (type_of% @ABIAN.singleton_covering.{u})))) ∧ (((type_of% @ABIAN.th5.{u}) ∧
    ((type_of% @ABIAN.emptyMembered_isTrivial.{u}) ∧
    (type_of% @ABIAN.exists_nonEmpty_functionOf.{u}))) ∧
    ((type_of% @ABIAN.nonEmpty_apply_ne_empty.{u}) ∧ ((type_of% @ABIAN.bool_withNonemptyElement.{u})
    ∧ (type_of% @ABIAN.th8.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ABIAN.def1.{u} (And.intro
    @ABIAN.even_sub_one_isOdd.{u} @ABIAN.odd_sub_one_isEven.{u})) (And.intro
    @ABIAN.mul_even_isEven.{u} (And.intro @ABIAN.even_sub_odd_isOdd.{u}
    @ABIAN.odd_sub_even_isOdd.{u}))) (And.intro (And.intro @ABIAN.odd_sub_odd_isEven.{u} (And.intro
    @ABIAN.even_sub_even_isEven.{u} @ABIAN.even_add_two_isEven.{u})) (And.intro
    @ABIAN.odd_add_two_isOdd.{u} (And.intro @ABIAN.odd_ne_zero.{u} @ABIAN.th2.{u})))) (And.intro
    (And.intro (And.intro @ABIAN.th10.{u} (And.intro @ABIAN.def3.{u} @ABIAN.def4.{u})) (And.intro
    @ABIAN.def5.{u} (And.intro @ABIAN.def6.{u} @ABIAN.singleton_covering.{u}))) (And.intro
    (And.intro @ABIAN.th5.{u} (And.intro @ABIAN.emptyMembered_isTrivial.{u}
    @ABIAN.exists_nonEmpty_functionOf.{u})) (And.intro @ABIAN.nonEmpty_apply_ne_empty.{u} (And.intro
    @ABIAN.bool_withNonemptyElement.{u} @ABIAN.th8.{u})))))

/-- Conjunction of the 28 frontier theorems of POWER. -/
theorem article_POWER : (((((type_of% @POWER.th3.{u}) ∧ ((type_of% @POWER.th6.{u}) ∧
    (type_of% @POWER.th8.{u}))) ∧ (((type_of% @POWER.th9.{u}) ∧ (type_of% @POWER.th13.{u})) ∧
    ((type_of% @POWER.th14.{u}) ∧ (type_of% @POWER.th15.{u})))) ∧ (((type_of% @POWER.th17.{u}) ∧
    ((type_of% @POWER.th19.{u}) ∧ (type_of% @POWER.th21.{u}))) ∧ (((type_of% @POWER.th23.{u}) ∧
    (type_of% @POWER.th30.{u})) ∧ ((type_of% @POWER.th38.{u}) ∧ (type_of% @POWER.th42.{u}))))) ∧
    ((((type_of% @POWER.th43.{u}) ∧ ((type_of% @POWER.th44.{u}) ∧ (type_of% @POWER.th47.{u}))) ∧
    (((type_of% @POWER.th48.{u}) ∧ (type_of% @POWER.th51.{u})) ∧ ((type_of% @POWER.th54.{u}) ∧
    (type_of% @POWER.th55.{u})))) ∧ (((type_of% @POWER.th56.{u}) ∧ ((type_of% @POWER.th58.{u}) ∧
    (type_of% @POWER.number_e_isReal.{u}))) ∧ (((type_of% @POWER.def4.{u}) ∧
    (type_of% @POWER.th62.{u})) ∧ ((type_of% @POWER.th63.{u}) ∧ (type_of% @POWER.th64.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @POWER.th3.{u} (And.intro @POWER.th6.{u}
    @POWER.th8.{u})) (And.intro (And.intro @POWER.th9.{u} @POWER.th13.{u}) (And.intro
    @POWER.th14.{u} @POWER.th15.{u}))) (And.intro (And.intro @POWER.th17.{u} (And.intro
    @POWER.th19.{u} @POWER.th21.{u})) (And.intro (And.intro @POWER.th23.{u} @POWER.th30.{u})
    (And.intro @POWER.th38.{u} @POWER.th42.{u})))) (And.intro (And.intro (And.intro @POWER.th43.{u}
    (And.intro @POWER.th44.{u} @POWER.th47.{u})) (And.intro (And.intro @POWER.th48.{u}
    @POWER.th51.{u}) (And.intro @POWER.th54.{u} @POWER.th55.{u}))) (And.intro (And.intro
    @POWER.th56.{u} (And.intro @POWER.th58.{u} @POWER.number_e_isReal.{u})) (And.intro (And.intro
    @POWER.def4.{u} @POWER.th62.{u}) (And.intro @POWER.th63.{u} @POWER.th64.{u})))))

/-- Conjunction of the 9 frontier theorems of SERIES_1. -/
theorem article_SERIES_1 : ((((type_of% @SERIES_1.th8.{u}) ∧ (type_of% @SERIES_1.th18.{u})) ∧
    ((type_of% @SERIES_1.th23.{u}) ∧ (type_of% @SERIES_1.th36.{u}))) ∧
    (((type_of% @SERIES_1.th37.{u}) ∧ (type_of% @SERIES_1.th39.{u})) ∧
    ((type_of% @SERIES_1.th40.{u}) ∧ ((type_of% @SERIES_1.th42.{u}) ∧
    (type_of% @SERIES_1.SumNM_isReal.{u}))))) :=
  (And.intro (And.intro (And.intro @SERIES_1.th8.{u} @SERIES_1.th18.{u}) (And.intro
    @SERIES_1.th23.{u} @SERIES_1.th36.{u})) (And.intro (And.intro @SERIES_1.th37.{u}
    @SERIES_1.th39.{u}) (And.intro @SERIES_1.th40.{u} (And.intro @SERIES_1.th42.{u}
    @SERIES_1.SumNM_isReal.{u}))))

/-- Conjunction of the 58 frontier theorems of COMSEQ_3. -/
theorem article_COMSEQ_3 : ((((((type_of% @COMSEQ_3.th1.{u}) ∧
    ((type_of% @COMSEQ_3.real_summable_isConvergent.{u}) ∧
    (type_of% @COMSEQ_3.real_absSummable_isSummable.{u}))) ∧
    (((type_of% @COMSEQ_3.exists_absSummable_RealSeq.{u}) ∧ (type_of% @COMSEQ_3.th4.{u})) ∧
    ((type_of% @COMSEQ_3.th6.{u}) ∧ (type_of% @COMSEQ_3.th7.{u})))) ∧ (((type_of% @COMSEQ_3.th8.{u})
    ∧ ((type_of% @COMSEQ_3.th9.{u}) ∧ (type_of% @COMSEQ_3.th10.{u}))) ∧
    (((type_of% @COMSEQ_3.def1_unique.{u}) ∧ (type_of% @COMSEQ_3.th11.{u})) ∧
    ((type_of% @COMSEQ_3.ReFun_isPartFunc.{u}) ∧ (type_of% @COMSEQ_3.ImFun_isPartFunc.{u}))))) ∧
    ((((type_of% @COMSEQ_3.th14.{u}) ∧ ((type_of% @COMSEQ_3.th15.{u}) ∧
    (type_of% @COMSEQ_3.th16.{u}))) ∧ (((type_of% @COMSEQ_3.th18.{u}) ∧
    (type_of% @COMSEQ_3.th19.{u})) ∧ ((type_of% @COMSEQ_3.th20.{u}) ∧
    (type_of% @COMSEQ_3.th21.{u})))) ∧ ((((type_of% @COMSEQ_3.th24.{u}) ∧
    (type_of% @COMSEQ_3.th30.{u})) ∧ ((type_of% @COMSEQ_3.th32.{u}) ∧
    (type_of% @COMSEQ_3.th33.{u}))) ∧ (((type_of% @COMSEQ_3.th34.{u}) ∧
    (type_of% @COMSEQ_3.th35.{u})) ∧ ((type_of% @COMSEQ_3.th37.{u}) ∧
    (type_of% @COMSEQ_3.ReFun_isConvergent.{u})))))) ∧
    (((((type_of% @COMSEQ_3.ImFun_isConvergent.{u}) ∧ ((type_of% @COMSEQ_3.th45.{u}) ∧
    (type_of% @COMSEQ_3.th47.{u}))) ∧ (((type_of% @COMSEQ_3.th48.{u}) ∧
    (type_of% @COMSEQ_3.th49.{u})) ∧ ((type_of% @COMSEQ_3.th50.{u}) ∧
    (type_of% @COMSEQ_3.exists_absSummable_ComplexSeq.{u})))) ∧
    (((type_of% @COMSEQ_3.summable_PartialSums_isConvergent.{u}) ∧
    ((type_of% @COMSEQ_3.absSummable_fabs_isSummable.{u}) ∧
    (type_of% @COMSEQ_3.ReFun_isSummable.{u}))) ∧ (((type_of% @COMSEQ_3.ImFun_isSummable.{u}) ∧
    (type_of% @COMSEQ_3.summable_isConvergent.{u})) ∧ ((type_of% @COMSEQ_3.th54.{u}) ∧
    (type_of% @COMSEQ_3.th55.{u}))))) ∧ ((((type_of% @COMSEQ_3.th59.{u}) ∧
    ((type_of% @COMSEQ_3.th60.{u}) ∧ (type_of% @COMSEQ_3.th61.{u}))) ∧
    (((type_of% @COMSEQ_3.th63.{u}) ∧ (type_of% @COMSEQ_3.th65.{u})) ∧
    ((type_of% @COMSEQ_3.th66.{u}) ∧ (type_of% @COMSEQ_3.th67.{u})))) ∧
    ((((type_of% @COMSEQ_3.th69.{u}) ∧ (type_of% @COMSEQ_3.th70.{u})) ∧
    ((type_of% @COMSEQ_3.th71.{u}) ∧ (type_of% @COMSEQ_3.th72.{u}))) ∧
    (((type_of% @COMSEQ_3.th73.{u}) ∧ (type_of% @COMSEQ_3.th74.{u})) ∧
    ((type_of% @COMSEQ_3.th75.{u}) ∧ (type_of% @COMSEQ_3.th76.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @COMSEQ_3.th1.{u} (And.intro
    @COMSEQ_3.real_summable_isConvergent.{u} @COMSEQ_3.real_absSummable_isSummable.{u})) (And.intro
    (And.intro @COMSEQ_3.exists_absSummable_RealSeq.{u} @COMSEQ_3.th4.{u}) (And.intro
    @COMSEQ_3.th6.{u} @COMSEQ_3.th7.{u}))) (And.intro (And.intro @COMSEQ_3.th8.{u} (And.intro
    @COMSEQ_3.th9.{u} @COMSEQ_3.th10.{u})) (And.intro (And.intro @COMSEQ_3.def1_unique.{u}
    @COMSEQ_3.th11.{u}) (And.intro @COMSEQ_3.ReFun_isPartFunc.{u} @COMSEQ_3.ImFun_isPartFunc.{u}))))
    (And.intro (And.intro (And.intro @COMSEQ_3.th14.{u} (And.intro @COMSEQ_3.th15.{u}
    @COMSEQ_3.th16.{u})) (And.intro (And.intro @COMSEQ_3.th18.{u} @COMSEQ_3.th19.{u}) (And.intro
    @COMSEQ_3.th20.{u} @COMSEQ_3.th21.{u}))) (And.intro (And.intro (And.intro @COMSEQ_3.th24.{u}
    @COMSEQ_3.th30.{u}) (And.intro @COMSEQ_3.th32.{u} @COMSEQ_3.th33.{u})) (And.intro (And.intro
    @COMSEQ_3.th34.{u} @COMSEQ_3.th35.{u}) (And.intro @COMSEQ_3.th37.{u}
    @COMSEQ_3.ReFun_isConvergent.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @COMSEQ_3.ImFun_isConvergent.{u} (And.intro @COMSEQ_3.th45.{u} @COMSEQ_3.th47.{u})) (And.intro
    (And.intro @COMSEQ_3.th48.{u} @COMSEQ_3.th49.{u}) (And.intro @COMSEQ_3.th50.{u}
    @COMSEQ_3.exists_absSummable_ComplexSeq.{u}))) (And.intro (And.intro
    @COMSEQ_3.summable_PartialSums_isConvergent.{u} (And.intro
    @COMSEQ_3.absSummable_fabs_isSummable.{u} @COMSEQ_3.ReFun_isSummable.{u})) (And.intro (And.intro
    @COMSEQ_3.ImFun_isSummable.{u} @COMSEQ_3.summable_isConvergent.{u}) (And.intro
    @COMSEQ_3.th54.{u} @COMSEQ_3.th55.{u})))) (And.intro (And.intro (And.intro @COMSEQ_3.th59.{u}
    (And.intro @COMSEQ_3.th60.{u} @COMSEQ_3.th61.{u})) (And.intro (And.intro @COMSEQ_3.th63.{u}
    @COMSEQ_3.th65.{u}) (And.intro @COMSEQ_3.th66.{u} @COMSEQ_3.th67.{u}))) (And.intro (And.intro
    (And.intro @COMSEQ_3.th69.{u} @COMSEQ_3.th70.{u}) (And.intro @COMSEQ_3.th71.{u}
    @COMSEQ_3.th72.{u})) (And.intro (And.intro @COMSEQ_3.th73.{u} @COMSEQ_3.th74.{u}) (And.intro
    @COMSEQ_3.th75.{u} @COMSEQ_3.th76.{u}))))))

/-- Conjunction of the 38 frontier theorems of SUPINF_2. -/
theorem article_SUPINF_2 : ((((((type_of% @SUPINF_2.zero_isExtReal_redef.{u}) ∧
    (type_of% @SUPINF_2.neg_isExtReal_redef.{u})) ∧ ((type_of% @SUPINF_2.add_isExtReal_redef.{u}) ∧
    (type_of% @SUPINF_2.sub_isExtReal_redef.{u}))) ∧ (((type_of% @SUPINF_2.th3.{u}) ∧
    (type_of% @SUPINF_2.extAddSet_sub_ExtREAL.{u})) ∧
    ((type_of% @SUPINF_2.extNegSet_sub_ExtREAL.{u}) ∧ ((type_of% @SUPINF_2.th6.{u}) ∧
    (type_of% @SUPINF_2.th7.{u}))))) ∧ ((((type_of% @SUPINF_2.inf_isExtReal_redef.{u}) ∧
    (type_of% @SUPINF_2.sup_isExtReal_redef.{u})) ∧ ((type_of% @SUPINF_2.th10.{u}) ∧
    ((type_of% @SUPINF_2.th11.{u}) ∧ (type_of% @SUPINF_2.def1.{u})))) ∧
    (((type_of% @SUPINF_2.def2.{u}) ∧ (type_of% @SUPINF_2.def5.{u})) ∧
    ((type_of% @SUPINF_2.def6.{u}) ∧ ((type_of% @SUPINF_2.def7.{u}) ∧
    (type_of% @SUPINF_2.bounded_iff_above_below.{u})))))) ∧ (((((type_of% @SUPINF_2.th21.{u}) ∧
    (type_of% @SUPINF_2.th24.{u})) ∧ ((type_of% @SUPINF_2.th25.{u}) ∧
    (type_of% @SUPINF_2.th30.{u}))) ∧ (((type_of% @SUPINF_2.th33.{u}) ∧
    (type_of% @SUPINF_2.exists_countable_ExtREAL.{u})) ∧ ((type_of% @SUPINF_2.def9.{u}) ∧
    ((type_of% @SUPINF_2.exists_nonnegative_DenumSet.{u}) ∧ (type_of% @SUPINF_2.def10.{u}))))) ∧
    ((((type_of% @SUPINF_2.exists_NumOf.{u}) ∧ (type_of% @SUPINF_2.def15.{u})) ∧
    ((type_of% @SUPINF_2.def16.{u}) ∧ ((type_of% @SUPINF_2.def17.{u}) ∧
    (type_of% @SUPINF_2.def18.{u})))) ∧ (((type_of% @SUPINF_2.th46.{u}) ∧
    (type_of% @SUPINF_2.th47.{u})) ∧ ((type_of% @SUPINF_2.th50.{u}) ∧ ((type_of% @SUPINF_2.th51.{u})
    ∧ (type_of% @SUPINF_2.th52.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @SUPINF_2.zero_isExtReal_redef.{u}
    @SUPINF_2.neg_isExtReal_redef.{u}) (And.intro @SUPINF_2.add_isExtReal_redef.{u}
    @SUPINF_2.sub_isExtReal_redef.{u})) (And.intro (And.intro @SUPINF_2.th3.{u}
    @SUPINF_2.extAddSet_sub_ExtREAL.{u}) (And.intro @SUPINF_2.extNegSet_sub_ExtREAL.{u} (And.intro
    @SUPINF_2.th6.{u} @SUPINF_2.th7.{u})))) (And.intro (And.intro (And.intro
    @SUPINF_2.inf_isExtReal_redef.{u} @SUPINF_2.sup_isExtReal_redef.{u}) (And.intro
    @SUPINF_2.th10.{u} (And.intro @SUPINF_2.th11.{u} @SUPINF_2.def1.{u}))) (And.intro (And.intro
    @SUPINF_2.def2.{u} @SUPINF_2.def5.{u}) (And.intro @SUPINF_2.def6.{u} (And.intro
    @SUPINF_2.def7.{u} @SUPINF_2.bounded_iff_above_below.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @SUPINF_2.th21.{u} @SUPINF_2.th24.{u}) (And.intro @SUPINF_2.th25.{u}
    @SUPINF_2.th30.{u})) (And.intro (And.intro @SUPINF_2.th33.{u}
    @SUPINF_2.exists_countable_ExtREAL.{u}) (And.intro @SUPINF_2.def9.{u} (And.intro
    @SUPINF_2.exists_nonnegative_DenumSet.{u} @SUPINF_2.def10.{u})))) (And.intro (And.intro
    (And.intro @SUPINF_2.exists_NumOf.{u} @SUPINF_2.def15.{u}) (And.intro @SUPINF_2.def16.{u}
    (And.intro @SUPINF_2.def17.{u} @SUPINF_2.def18.{u}))) (And.intro (And.intro @SUPINF_2.th46.{u}
    @SUPINF_2.th47.{u}) (And.intro @SUPINF_2.th50.{u} (And.intro @SUPINF_2.th51.{u}
    @SUPINF_2.th52.{u}))))))

/-- Conjunction of the 8 frontier theorems of TREES_A. -/
theorem article_TREES_A : ((((type_of% @TREES_A.th8.{u}) ∧
    (type_of% @TREES_A.exists_nonempty_AntiChainOfPrefixes.{u})) ∧ ((type_of% @TREES_A.th12.{u}) ∧
    (type_of% @TREES_A.th13.{u}))) ∧ (((type_of% @TREES_A.th14.{u}) ∧ (type_of% @TREES_A.th15.{u}))
    ∧ ((type_of% @TREES_A.th16.{u}) ∧ (type_of% @TREES_A.def3.{u})))) :=
  (And.intro (And.intro (And.intro @TREES_A.th8.{u}
    @TREES_A.exists_nonempty_AntiChainOfPrefixes.{u}) (And.intro @TREES_A.th12.{u}
    @TREES_A.th13.{u})) (And.intro (And.intro @TREES_A.th14.{u} @TREES_A.th15.{u}) (And.intro
    @TREES_A.th16.{u} @TREES_A.def3.{u})))

/-- Conjunction of the 15 frontier theorems of PRE_FF. -/
theorem article_PRE_FF : ((((type_of% @PRE_FF.Fib_mem_NAT.{u}) ∧ ((type_of% @PRE_FF.def1.{u}) ∧
    (type_of% @PRE_FF.th1.{u}))) ∧ (((type_of% @PRE_FF.th2.{u}) ∧ (type_of% @PRE_FF.th3.{u})) ∧
    ((type_of% @PRE_FF.th5.{u}) ∧ (type_of% @PRE_FF.th6.{u})))) ∧ ((((type_of% @PRE_FF.th7.{u}) ∧
    (type_of% @PRE_FF.th14.{u})) ∧ ((type_of% @PRE_FF.def2_pos.{u}) ∧ (type_of% @PRE_FF.th16.{u})))
    ∧ (((type_of% @PRE_FF.th17.{u}) ∧ (type_of% @PRE_FF.th18.{u})) ∧ ((type_of% @PRE_FF.th19.{u}) ∧
    (type_of% @PRE_FF.th20.{u}))))) :=
  (And.intro (And.intro (And.intro @PRE_FF.Fib_mem_NAT.{u} (And.intro @PRE_FF.def1.{u}
    @PRE_FF.th1.{u})) (And.intro (And.intro @PRE_FF.th2.{u} @PRE_FF.th3.{u}) (And.intro
    @PRE_FF.th5.{u} @PRE_FF.th6.{u}))) (And.intro (And.intro (And.intro @PRE_FF.th7.{u}
    @PRE_FF.th14.{u}) (And.intro @PRE_FF.def2_pos.{u} @PRE_FF.th16.{u})) (And.intro (And.intro
    @PRE_FF.th17.{u} @PRE_FF.th18.{u}) (And.intro @PRE_FF.th19.{u} @PRE_FF.th20.{u}))))

/-- Conjunction of the 57 frontier theorems of TREES_3. -/
theorem article_TREES_3 : ((((((type_of% @TREES_3.Trees_ne_empty.{u}) ∧
    ((type_of% @TREES_3.FinTrees_subset_Trees.{u}) ∧ (type_of% @TREES_3.FinTrees_ne_empty.{u}))) ∧
    (((type_of% @TREES_3.th1.{u}) ∧ (type_of% @TREES_3.th2.{u})) ∧ ((type_of% @TREES_3.th4.{u}) ∧
    (type_of% @TREES_3.th5.{u})))) ∧ (((type_of% @TREES_3.th7.{u}) ∧ ((type_of% @TREES_3.th8.{u}) ∧
    (type_of% @TREES_3.th10.{u}))) ∧ (((type_of% @TREES_3.th11.{u}) ∧ (type_of% @TREES_3.th15.{u}))
    ∧ ((type_of% @TREES_3.th16.{u}) ∧ (type_of% @TREES_3.th17.{u}))))) ∧
    ((((type_of% @TREES_3.exists_finite_nonempty_constitutedFinTrees.{u}) ∧
    ((type_of% @TREES_3.exists_finite_nonempty_constitutedDTrees.{u}) ∧
    (type_of% @TREES_3.isConstitutedDTrees_isFunctional.{u}))) ∧
    (((type_of% @TREES_3.Trees_isConstitutedTrees.{u}) ∧ (type_of% @TREES_3.funcs_isDTreeSet.{u})) ∧
    ((type_of% @TREES_3.funcOf_tree_isDecoratedTree.{u}) ∧ (type_of% @TREES_3.def8.{u})))) ∧
    (((type_of% @TREES_3.elem_of_FinTreesOf_dom_finite.{u}) ∧
    ((type_of% @TREES_3.finSeqOf_constitutedTrees_isTreeYielding.{u}) ∧
    (type_of% @TREES_3.constSeq_isFinTreeYielding.{u}))) ∧
    (((type_of% @TREES_3.constSeq_isDTreeYielding.{u}) ∧
    (type_of% @TREES_3.complex_isDecoratedTree2.{u})) ∧ ((type_of% @TREES_3.th40.{u}) ∧
    (type_of% @TREES_3.Leaves_finite_nonempty.{u})))))) ∧
    (((((type_of% @TREES_3.elem_of_subset_tree.{u}) ∧ ((type_of% @TREES_3.leaf_mem_Leaves.{u}) ∧
    (type_of% @TREES_3.withReplacement_isTSubstitution.{u}))) ∧
    (((type_of% @TREES_3.exists_finite_TSubstitution.{u}) ∧ (type_of% @TREES_3.th41.{u})) ∧
    ((type_of% @TREES_3.th42.{u}) ∧ (type_of% @TREES_3.union_isTree.{u})))) ∧
    (((type_of% @TREES_3.th47.{u}) ∧ ((type_of% @TREES_3.hatTree_isTree.{u}) ∧
    (type_of% @TREES_3.treePair_isTree.{u}))) ∧ (((type_of% @TREES_3.th56.{u}) ∧
    (type_of% @TREES_3.th59.{u})) ∧ ((type_of% @TREES_3.hatTree_isFinite.{u}) ∧
    (type_of% @TREES_3.treePair_isFinite.{u}))))) ∧ ((((type_of% @TREES_3.th61.{u}) ∧
    ((type_of% @TREES_3.th62.{u}) ∧ (type_of% @TREES_3.th63.{u}))) ∧ (((type_of% @TREES_3.th64.{u})
    ∧ (type_of% @TREES_3.th65.{u})) ∧ ((type_of% @TREES_3.th66.{u}) ∧
    (type_of% @TREES_3.th69.{u})))) ∧ ((((type_of% @TREES_3.th70.{u}) ∧
    (type_of% @TREES_3.th71.{u})) ∧ ((type_of% @TREES_3.th72.{u}) ∧ (type_of% @TREES_3.th73.{u}))) ∧
    (((type_of% @TREES_3.th74.{u}) ∧ (type_of% @TREES_3.th75.{u})) ∧ ((type_of% @TREES_3.th76.{u}) ∧
    (type_of% @TREES_3.th81.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TREES_3.Trees_ne_empty.{u} (And.intro
    @TREES_3.FinTrees_subset_Trees.{u} @TREES_3.FinTrees_ne_empty.{u})) (And.intro (And.intro
    @TREES_3.th1.{u} @TREES_3.th2.{u}) (And.intro @TREES_3.th4.{u} @TREES_3.th5.{u}))) (And.intro
    (And.intro @TREES_3.th7.{u} (And.intro @TREES_3.th8.{u} @TREES_3.th10.{u})) (And.intro
    (And.intro @TREES_3.th11.{u} @TREES_3.th15.{u}) (And.intro @TREES_3.th16.{u}
    @TREES_3.th17.{u})))) (And.intro (And.intro (And.intro
    @TREES_3.exists_finite_nonempty_constitutedFinTrees.{u} (And.intro
    @TREES_3.exists_finite_nonempty_constitutedDTrees.{u}
    @TREES_3.isConstitutedDTrees_isFunctional.{u})) (And.intro (And.intro
    @TREES_3.Trees_isConstitutedTrees.{u} @TREES_3.funcs_isDTreeSet.{u}) (And.intro
    @TREES_3.funcOf_tree_isDecoratedTree.{u} @TREES_3.def8.{u}))) (And.intro (And.intro
    @TREES_3.elem_of_FinTreesOf_dom_finite.{u} (And.intro
    @TREES_3.finSeqOf_constitutedTrees_isTreeYielding.{u} @TREES_3.constSeq_isFinTreeYielding.{u}))
    (And.intro (And.intro @TREES_3.constSeq_isDTreeYielding.{u}
    @TREES_3.complex_isDecoratedTree2.{u}) (And.intro @TREES_3.th40.{u}
    @TREES_3.Leaves_finite_nonempty.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @TREES_3.elem_of_subset_tree.{u} (And.intro @TREES_3.leaf_mem_Leaves.{u}
    @TREES_3.withReplacement_isTSubstitution.{u})) (And.intro (And.intro
    @TREES_3.exists_finite_TSubstitution.{u} @TREES_3.th41.{u}) (And.intro @TREES_3.th42.{u}
    @TREES_3.union_isTree.{u}))) (And.intro (And.intro @TREES_3.th47.{u} (And.intro
    @TREES_3.hatTree_isTree.{u} @TREES_3.treePair_isTree.{u})) (And.intro (And.intro
    @TREES_3.th56.{u} @TREES_3.th59.{u}) (And.intro @TREES_3.hatTree_isFinite.{u}
    @TREES_3.treePair_isFinite.{u})))) (And.intro (And.intro (And.intro @TREES_3.th61.{u} (And.intro
    @TREES_3.th62.{u} @TREES_3.th63.{u})) (And.intro (And.intro @TREES_3.th64.{u} @TREES_3.th65.{u})
    (And.intro @TREES_3.th66.{u} @TREES_3.th69.{u}))) (And.intro (And.intro (And.intro
    @TREES_3.th70.{u} @TREES_3.th71.{u}) (And.intro @TREES_3.th72.{u} @TREES_3.th73.{u})) (And.intro
    (And.intro @TREES_3.th74.{u} @TREES_3.th75.{u}) (And.intro @TREES_3.th76.{u}
    @TREES_3.th81.{u}))))))

/-- Conjunction of the 19 frontier theorems of TREES_4. -/
theorem article_TREES_4 : (((((type_of% @TREES_4.th6.{u}) ∧ (type_of% @TREES_4.th7.{u})) ∧
    ((type_of% @TREES_4.th14.{u}) ∧ (type_of% @TREES_4.th16.{u}))) ∧ (((type_of% @TREES_4.th18.{u})
    ∧ (type_of% @TREES_4.th19.{u})) ∧ ((type_of% @TREES_4.th21.{u}) ∧ ((type_of% @TREES_4.th22.{u})
    ∧ (type_of% @TREES_4.flatTree_isDecoratedTreeOf.{u}))))) ∧
    ((((type_of% @TREES_4.joinDTree1_isDecoratedTreeOf.{u}) ∧
    (type_of% @TREES_4.joinDTree2_isDecoratedTreeOf.{u})) ∧ ((type_of% @TREES_4.finSeqOf_subset.{u})
    ∧ ((type_of% @TREES_4.finSeqOf_subset_isDTreeYielding.{u}) ∧
    (type_of% @TREES_4.substDTree_isDecoratedTreeOf.{u})))) ∧ (((type_of% @TREES_4.th23.{u}) ∧
    (type_of% @TREES_4.th25.{u})) ∧ ((type_of% @TREES_4.th26.{u}) ∧ ((type_of% @TREES_4.th31.{u}) ∧
    (type_of% @TREES_4.th32.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TREES_4.th6.{u} @TREES_4.th7.{u}) (And.intro
    @TREES_4.th14.{u} @TREES_4.th16.{u})) (And.intro (And.intro @TREES_4.th18.{u} @TREES_4.th19.{u})
    (And.intro @TREES_4.th21.{u} (And.intro @TREES_4.th22.{u}
    @TREES_4.flatTree_isDecoratedTreeOf.{u})))) (And.intro (And.intro (And.intro
    @TREES_4.joinDTree1_isDecoratedTreeOf.{u} @TREES_4.joinDTree2_isDecoratedTreeOf.{u}) (And.intro
    @TREES_4.finSeqOf_subset.{u} (And.intro @TREES_4.finSeqOf_subset_isDTreeYielding.{u}
    @TREES_4.substDTree_isDecoratedTreeOf.{u}))) (And.intro (And.intro @TREES_4.th23.{u}
    @TREES_4.th25.{u}) (And.intro @TREES_4.th26.{u} (And.intro @TREES_4.th31.{u}
    @TREES_4.th32.{u})))))

/-- Conjunction of the 12 frontier theorems of CARD_FIL. -/
theorem article_CARD_FIL : ((((type_of% @CARD_FIL.sch_ElemProp.{u}) ∧ ((type_of% @CARD_FIL.th3.{u})
    ∧ (type_of% @CARD_FIL.th4.{u}))) ∧ ((type_of% @CARD_FIL.exists_non_principal_ultrafilter.{u}) ∧
    ((type_of% @CARD_FIL.th25.{u}) ∧ (type_of% @CARD_FIL.th29.{u})))) ∧
    (((type_of% @CARD_FIL.th30.{u}) ∧ ((type_of% @CARD_FIL.th31.{u}) ∧
    (type_of% @CARD_FIL.nextcard_non_limit.{u}))) ∧
    ((type_of% @CARD_FIL.non_limit_aleph_isRegular.{u}) ∧ ((type_of% @CARD_FIL.th39.{u}) ∧
    (type_of% @CARD_FIL.th41.{u}))))) :=
  (And.intro (And.intro (And.intro @CARD_FIL.sch_ElemProp.{u} (And.intro @CARD_FIL.th3.{u}
    @CARD_FIL.th4.{u})) (And.intro @CARD_FIL.exists_non_principal_ultrafilter.{u} (And.intro
    @CARD_FIL.th25.{u} @CARD_FIL.th29.{u}))) (And.intro (And.intro @CARD_FIL.th30.{u} (And.intro
    @CARD_FIL.th31.{u} @CARD_FIL.nextcard_non_limit.{u})) (And.intro
    @CARD_FIL.non_limit_aleph_isRegular.{u} (And.intro @CARD_FIL.th39.{u} @CARD_FIL.th41.{u}))))

/-- Conjunction of the 14 frontier theorems of BINARITH. -/
theorem article_BINARITH : ((((type_of% @BINARITH.th3.{u}) ∧ ((type_of% @BINARITH.th4.{u}) ∧
    (type_of% @BINARITH.th5.{u}))) ∧ (((type_of% @BINARITH.th6.{u}) ∧ (type_of% @BINARITH.th7.{u}))
    ∧ ((type_of% @BINARITH.th8.{u}) ∧ (type_of% @BINARITH.th9.{u})))) ∧
    (((type_of% @BINARITH.th10.{u}) ∧ ((type_of% @BINARITH.th11.{u}) ∧
    (type_of% @BINARITH.th12.{u}))) ∧ (((type_of% @BINARITH.th13.{u}) ∧
    (type_of% @BINARITH.def1.{u})) ∧ ((type_of% @BINARITH.carry_unique.{u}) ∧
    (type_of% @BINARITH.th22.{u}))))) :=
  (And.intro (And.intro (And.intro @BINARITH.th3.{u} (And.intro @BINARITH.th4.{u}
    @BINARITH.th5.{u})) (And.intro (And.intro @BINARITH.th6.{u} @BINARITH.th7.{u}) (And.intro
    @BINARITH.th8.{u} @BINARITH.th9.{u}))) (And.intro (And.intro @BINARITH.th10.{u} (And.intro
    @BINARITH.th11.{u} @BINARITH.th12.{u})) (And.intro (And.intro @BINARITH.th13.{u}
    @BINARITH.def1.{u}) (And.intro @BINARITH.carry_unique.{u} @BINARITH.th22.{u}))))

/-- Conjunction of the 19 frontier theorems of PRE_CIRC. -/
theorem article_PRE_CIRC : (((((type_of% @PRE_CIRC.sch_FraenkelFinIm.{u}) ∧
    (type_of% @PRE_CIRC.th1.{u})) ∧ ((type_of% @PRE_CIRC.th2.{u}) ∧
    (type_of% @PRE_CIRC.sch_MSSLambda2Part.{u}))) ∧
    (((type_of% @PRE_CIRC.exists_nonempty_finiteYielding_MSS.{u}) ∧
    (type_of% @PRE_CIRC.restrict_isManySortedSet.{u})) ∧
    ((type_of% @PRE_CIRC.restrict_isNonEmptyYielding.{u}) ∧ ((type_of% @PRE_CIRC.th5.{u}) ∧
    (type_of% @PRE_CIRC.sch_LambdaRecCorrD.{u}))))) ∧ ((((type_of% @PRE_CIRC.sch_LambdaMSFD.{u}) ∧
    (type_of% @PRE_CIRC.th6.{u})) ∧ ((type_of% @PRE_CIRC.th8.{u}) ∧
    ((type_of% @PRE_CIRC.FinTreesOf_mem_isFinite.{u}) ∧
    (type_of% @PRE_CIRC.withReplacement_dtree_isFinite.{u})))) ∧ (((type_of% @PRE_CIRC.th11.{u}) ∧
    (type_of% @PRE_CIRC.th20.{u})) ∧ ((type_of% @PRE_CIRC.th21.{u}) ∧ ((type_of% @PRE_CIRC.th22.{u})
    ∧ (type_of% @PRE_CIRC.th23.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @PRE_CIRC.sch_FraenkelFinIm.{u} @PRE_CIRC.th1.{u})
    (And.intro @PRE_CIRC.th2.{u} @PRE_CIRC.sch_MSSLambda2Part.{u})) (And.intro (And.intro
    @PRE_CIRC.exists_nonempty_finiteYielding_MSS.{u} @PRE_CIRC.restrict_isManySortedSet.{u})
    (And.intro @PRE_CIRC.restrict_isNonEmptyYielding.{u} (And.intro @PRE_CIRC.th5.{u}
    @PRE_CIRC.sch_LambdaRecCorrD.{u})))) (And.intro (And.intro (And.intro
    @PRE_CIRC.sch_LambdaMSFD.{u} @PRE_CIRC.th6.{u}) (And.intro @PRE_CIRC.th8.{u} (And.intro
    @PRE_CIRC.FinTreesOf_mem_isFinite.{u} @PRE_CIRC.withReplacement_dtree_isFinite.{u}))) (And.intro
    (And.intro @PRE_CIRC.th11.{u} @PRE_CIRC.th20.{u}) (And.intro @PRE_CIRC.th21.{u} (And.intro
    @PRE_CIRC.th22.{u} @PRE_CIRC.th23.{u})))))

/-- Conjunction of the 48 frontier theorems of FINSEQ_6. -/
theorem article_FINSEQ_6 : ((((((type_of% @FINSEQ_6.tripleSeq_nonTrivial.{u}) ∧
    ((type_of% @FINSEQ_6.restrict_Seg_isFinSequence.{u}) ∧ (type_of% @FINSEQ_6.th1.{u}))) ∧
    ((type_of% @FINSEQ_6.th13.{u}) ∧ ((type_of% @FINSEQ_6.th17.{u}) ∧
    (type_of% @FINSEQ_6.th26.{u})))) ∧ (((type_of% @FINSEQ_6.th27.{u}) ∧
    ((type_of% @FINSEQ_6.th28.{u}) ∧ (type_of% @FINSEQ_6.th29.{u}))) ∧
    ((type_of% @FINSEQ_6.th31.{u}) ∧ ((type_of% @FINSEQ_6.th32.{u}) ∧
    (type_of% @FINSEQ_6.th35.{u}))))) ∧ ((((type_of% @FINSEQ_6.th36.{u}) ∧
    ((type_of% @FINSEQ_6.th48.{u}) ∧ (type_of% @FINSEQ_6.th52.{u}))) ∧
    ((type_of% @FINSEQ_6.th68.{u}) ∧ ((type_of% @FINSEQ_6.th74.{u}) ∧
    (type_of% @FINSEQ_6.th79.{u})))) ∧ (((type_of% @FINSEQ_6.th80.{u}) ∧
    ((type_of% @FINSEQ_6.th85.{u}) ∧ (type_of% @FINSEQ_6.Rotate_isFinSequenceOf.{u}))) ∧
    ((type_of% @FINSEQ_6.Rotate_nonEmpty.{u}) ∧ ((type_of% @FINSEQ_6.exists_circular_singleton.{u})
    ∧ (type_of% @FINSEQ_6.exists_circular_nonTrivial.{u})))))) ∧
    (((((type_of% @FINSEQ_6.Rotate_isCircular.{u}) ∧ ((type_of% @FINSEQ_6.th90.{u}) ∧
    (type_of% @FINSEQ_6.th91.{u}))) ∧ ((type_of% @FINSEQ_6.th96.{u}) ∧
    ((type_of% @FINSEQ_6.th98.{u}) ∧ (type_of% @FINSEQ_6.th99.{u})))) ∧
    (((type_of% @FINSEQ_6.th101.{u}) ∧ ((type_of% @FINSEQ_6.th105.{u}) ∧
    (type_of% @FINSEQ_6.th106.{u}))) ∧ ((type_of% @FINSEQ_6.th107.{u}) ∧
    ((type_of% @FINSEQ_6.th108.{u}) ∧ (type_of% @FINSEQ_6.th109.{u}))))) ∧
    ((((type_of% @FINSEQ_6.th110.{u}) ∧ ((type_of% @FINSEQ_6.th111.{u}) ∧
    (type_of% @FINSEQ_6.th112.{u}))) ∧ ((type_of% @FINSEQ_6.mid_isFinSequenceOf.{u}) ∧
    ((type_of% @FINSEQ_6.th115.{u}) ∧ (type_of% @FINSEQ_6.th113.{u})))) ∧
    (((type_of% @FINSEQ_6.th117.{u}) ∧ ((type_of% @FINSEQ_6.th121.{u}) ∧
    (type_of% @FINSEQ_6.th122.{u}))) ∧ ((type_of% @FINSEQ_6.th123.{u}) ∧
    ((type_of% @FINSEQ_6.th124.{u}) ∧ (type_of% @FINSEQ_6.th126.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FINSEQ_6.tripleSeq_nonTrivial.{u}
    (And.intro @FINSEQ_6.restrict_Seg_isFinSequence.{u} @FINSEQ_6.th1.{u})) (And.intro
    @FINSEQ_6.th13.{u} (And.intro @FINSEQ_6.th17.{u} @FINSEQ_6.th26.{u}))) (And.intro (And.intro
    @FINSEQ_6.th27.{u} (And.intro @FINSEQ_6.th28.{u} @FINSEQ_6.th29.{u})) (And.intro
    @FINSEQ_6.th31.{u} (And.intro @FINSEQ_6.th32.{u} @FINSEQ_6.th35.{u})))) (And.intro (And.intro
    (And.intro @FINSEQ_6.th36.{u} (And.intro @FINSEQ_6.th48.{u} @FINSEQ_6.th52.{u})) (And.intro
    @FINSEQ_6.th68.{u} (And.intro @FINSEQ_6.th74.{u} @FINSEQ_6.th79.{u}))) (And.intro (And.intro
    @FINSEQ_6.th80.{u} (And.intro @FINSEQ_6.th85.{u} @FINSEQ_6.Rotate_isFinSequenceOf.{u}))
    (And.intro @FINSEQ_6.Rotate_nonEmpty.{u} (And.intro @FINSEQ_6.exists_circular_singleton.{u}
    @FINSEQ_6.exists_circular_nonTrivial.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @FINSEQ_6.Rotate_isCircular.{u} (And.intro @FINSEQ_6.th90.{u} @FINSEQ_6.th91.{u})) (And.intro
    @FINSEQ_6.th96.{u} (And.intro @FINSEQ_6.th98.{u} @FINSEQ_6.th99.{u}))) (And.intro (And.intro
    @FINSEQ_6.th101.{u} (And.intro @FINSEQ_6.th105.{u} @FINSEQ_6.th106.{u})) (And.intro
    @FINSEQ_6.th107.{u} (And.intro @FINSEQ_6.th108.{u} @FINSEQ_6.th109.{u})))) (And.intro (And.intro
    (And.intro @FINSEQ_6.th110.{u} (And.intro @FINSEQ_6.th111.{u} @FINSEQ_6.th112.{u})) (And.intro
    @FINSEQ_6.mid_isFinSequenceOf.{u} (And.intro @FINSEQ_6.th115.{u} @FINSEQ_6.th113.{u})))
    (And.intro (And.intro @FINSEQ_6.th117.{u} (And.intro @FINSEQ_6.th121.{u} @FINSEQ_6.th122.{u}))
    (And.intro @FINSEQ_6.th123.{u} (And.intro @FINSEQ_6.th124.{u} @FINSEQ_6.th126.{u}))))))

/-- Conjunction of the 35 frontier theorems of MBOOLEAN. -/
theorem article_MBOOLEAN : ((((((type_of% @MBOOLEAN.def1_uniq.{u}) ∧
    (type_of% @MBOOLEAN.msBool_isNonEmpty.{u})) ∧ ((type_of% @MBOOLEAN.th2.{u}) ∧
    (type_of% @MBOOLEAN.th3.{u}))) ∧ (((type_of% @MBOOLEAN.th4.{u}) ∧ (type_of% @MBOOLEAN.th6.{u}))
    ∧ ((type_of% @MBOOLEAN.th7.{u}) ∧ (type_of% @MBOOLEAN.th8.{u})))) ∧
    ((((type_of% @MBOOLEAN.th9.{u}) ∧ (type_of% @MBOOLEAN.th10.{u})) ∧
    ((type_of% @MBOOLEAN.th11.{u}) ∧ (type_of% @MBOOLEAN.th12.{u}))) ∧
    (((type_of% @MBOOLEAN.th13.{u}) ∧ (type_of% @MBOOLEAN.th14.{u})) ∧
    ((type_of% @MBOOLEAN.th15.{u}) ∧ ((type_of% @MBOOLEAN.th16.{u}) ∧
    (type_of% @MBOOLEAN.th17.{u})))))) ∧ (((((type_of% @MBOOLEAN.th19.{u}) ∧
    (type_of% @MBOOLEAN.def2_uniq.{u})) ∧ ((type_of% @MBOOLEAN.msUnion_msEmpty_isEmptyYielding.{u})
    ∧ (type_of% @MBOOLEAN.th20.{u}))) ∧ (((type_of% @MBOOLEAN.th21.{u}) ∧
    (type_of% @MBOOLEAN.th22.{u})) ∧ ((type_of% @MBOOLEAN.th23.{u}) ∧ ((type_of% @MBOOLEAN.th24.{u})
    ∧ (type_of% @MBOOLEAN.th26.{u}))))) ∧ ((((type_of% @MBOOLEAN.th27.{u}) ∧
    (type_of% @MBOOLEAN.th29.{u})) ∧ ((type_of% @MBOOLEAN.th30.{u}) ∧
    (type_of% @MBOOLEAN.th31.{u}))) ∧ (((type_of% @MBOOLEAN.th32.{u}) ∧
    (type_of% @MBOOLEAN.th33.{u})) ∧ ((type_of% @MBOOLEAN.th34.{u}) ∧ ((type_of% @MBOOLEAN.th35.{u})
    ∧ (type_of% @MBOOLEAN.th36.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @MBOOLEAN.def1_uniq.{u}
    @MBOOLEAN.msBool_isNonEmpty.{u}) (And.intro @MBOOLEAN.th2.{u} @MBOOLEAN.th3.{u})) (And.intro
    (And.intro @MBOOLEAN.th4.{u} @MBOOLEAN.th6.{u}) (And.intro @MBOOLEAN.th7.{u}
    @MBOOLEAN.th8.{u}))) (And.intro (And.intro (And.intro @MBOOLEAN.th9.{u} @MBOOLEAN.th10.{u})
    (And.intro @MBOOLEAN.th11.{u} @MBOOLEAN.th12.{u})) (And.intro (And.intro @MBOOLEAN.th13.{u}
    @MBOOLEAN.th14.{u}) (And.intro @MBOOLEAN.th15.{u} (And.intro @MBOOLEAN.th16.{u}
    @MBOOLEAN.th17.{u}))))) (And.intro (And.intro (And.intro (And.intro @MBOOLEAN.th19.{u}
    @MBOOLEAN.def2_uniq.{u}) (And.intro @MBOOLEAN.msUnion_msEmpty_isEmptyYielding.{u}
    @MBOOLEAN.th20.{u})) (And.intro (And.intro @MBOOLEAN.th21.{u} @MBOOLEAN.th22.{u}) (And.intro
    @MBOOLEAN.th23.{u} (And.intro @MBOOLEAN.th24.{u} @MBOOLEAN.th26.{u})))) (And.intro (And.intro
    (And.intro @MBOOLEAN.th27.{u} @MBOOLEAN.th29.{u}) (And.intro @MBOOLEAN.th30.{u}
    @MBOOLEAN.th31.{u})) (And.intro (And.intro @MBOOLEAN.th32.{u} @MBOOLEAN.th33.{u}) (And.intro
    @MBOOLEAN.th34.{u} (And.intro @MBOOLEAN.th35.{u} @MBOOLEAN.th36.{u}))))))

/-- Conjunction of the 18 frontier theorems of WSIERP_1. -/
theorem article_WSIERP_1 : (((((type_of% @WSIERP_1.th13.{u}) ∧ (type_of% @WSIERP_1.th18.{u})) ∧
    ((type_of% @WSIERP_1.Product_int_isInteger.{u}) ∧ (type_of% @WSIERP_1.Sum_nat_isNatural.{u}))) ∧
    (((type_of% @WSIERP_1.th39.{u}) ∧ (type_of% @WSIERP_1.Del_isFinSequenceOf.{u})) ∧
    ((type_of% @WSIERP_1.Del_isFinSequenceOf_sub.{u}) ∧ ((type_of% @WSIERP_1.th19.{u}) ∧
    (type_of% @WSIERP_1.th20.{u}))))) ∧ ((((type_of% @WSIERP_1.th23.{u}) ∧
    (type_of% @WSIERP_1.th26.{u})) ∧ ((type_of% @WSIERP_1.th32.{u}) ∧
    (type_of% @WSIERP_1.th34.{u}))) ∧ (((type_of% @WSIERP_1.th35.{u}) ∧
    (type_of% @WSIERP_1.th37.{u})) ∧ ((type_of% @WSIERP_1.th38.{u}) ∧ ((type_of% @WSIERP_1.th41.{u})
    ∧ (type_of% @WSIERP_1.th42.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WSIERP_1.th13.{u} @WSIERP_1.th18.{u}) (And.intro
    @WSIERP_1.Product_int_isInteger.{u} @WSIERP_1.Sum_nat_isNatural.{u})) (And.intro (And.intro
    @WSIERP_1.th39.{u} @WSIERP_1.Del_isFinSequenceOf.{u}) (And.intro
    @WSIERP_1.Del_isFinSequenceOf_sub.{u} (And.intro @WSIERP_1.th19.{u} @WSIERP_1.th20.{u}))))
    (And.intro (And.intro (And.intro @WSIERP_1.th23.{u} @WSIERP_1.th26.{u}) (And.intro
    @WSIERP_1.th32.{u} @WSIERP_1.th34.{u})) (And.intro (And.intro @WSIERP_1.th35.{u}
    @WSIERP_1.th37.{u}) (And.intro @WSIERP_1.th38.{u} (And.intro @WSIERP_1.th41.{u}
    @WSIERP_1.th42.{u})))))

/-- Conjunction of the 78 frontier theorems of PZFMISC1. -/
theorem article_PZFMISC1 : (((((((type_of% @PZFMISC1.th2.{u}) ∧ (type_of% @PZFMISC1.th3.{u})) ∧
    ((type_of% @PZFMISC1.def1_uniq.{u}) ∧ (type_of% @PZFMISC1.msSingleton_isNonEmpty.{u}))) ∧
    (((type_of% @PZFMISC1.msSingleton_isFiniteYielding.{u}) ∧ (type_of% @PZFMISC1.def2_uniq.{u})) ∧
    ((type_of% @PZFMISC1.msPair_comm.{u}) ∧ ((type_of% @PZFMISC1.msPair_isNonEmpty.{u}) ∧
    (type_of% @PZFMISC1.msPair_isFiniteYielding.{u}))))) ∧ ((((type_of% @PZFMISC1.th4.{u}) ∧
    (type_of% @PZFMISC1.th5.{u})) ∧ ((type_of% @PZFMISC1.th7.{u}) ∧ ((type_of% @PZFMISC1.th8.{u}) ∧
    (type_of% @PZFMISC1.th9.{u})))) ∧ (((type_of% @PZFMISC1.th11.{u}) ∧
    (type_of% @PZFMISC1.th12.{u})) ∧ ((type_of% @PZFMISC1.th13.{u}) ∧ ((type_of% @PZFMISC1.th15.{u})
    ∧ (type_of% @PZFMISC1.th17.{u})))))) ∧ (((((type_of% @PZFMISC1.th18.{u}) ∧
    (type_of% @PZFMISC1.th19.{u})) ∧ ((type_of% @PZFMISC1.th20.{u}) ∧ ((type_of% @PZFMISC1.th21.{u})
    ∧ (type_of% @PZFMISC1.th22.{u})))) ∧ (((type_of% @PZFMISC1.th23.{u}) ∧
    (type_of% @PZFMISC1.th24.{u})) ∧ ((type_of% @PZFMISC1.th25.{u}) ∧ ((type_of% @PZFMISC1.th26.{u})
    ∧ (type_of% @PZFMISC1.th27.{u}))))) ∧ ((((type_of% @PZFMISC1.th28.{u}) ∧
    (type_of% @PZFMISC1.th29.{u})) ∧ ((type_of% @PZFMISC1.th30.{u}) ∧ ((type_of% @PZFMISC1.th31.{u})
    ∧ (type_of% @PZFMISC1.th32.{u})))) ∧ (((type_of% @PZFMISC1.th33.{u}) ∧
    (type_of% @PZFMISC1.th34.{u})) ∧ ((type_of% @PZFMISC1.th35.{u}) ∧ ((type_of% @PZFMISC1.th36.{u})
    ∧ (type_of% @PZFMISC1.th37.{u}))))))) ∧ ((((((type_of% @PZFMISC1.th38.{u}) ∧
    (type_of% @PZFMISC1.th39.{u})) ∧ ((type_of% @PZFMISC1.th40.{u}) ∧
    (type_of% @PZFMISC1.th41.{u}))) ∧ (((type_of% @PZFMISC1.th42.{u}) ∧
    (type_of% @PZFMISC1.th43.{u})) ∧ ((type_of% @PZFMISC1.th44.{u}) ∧ ((type_of% @PZFMISC1.th45.{u})
    ∧ (type_of% @PZFMISC1.th46.{u}))))) ∧ ((((type_of% @PZFMISC1.th47.{u}) ∧
    (type_of% @PZFMISC1.th48.{u})) ∧ ((type_of% @PZFMISC1.th49.{u}) ∧ ((type_of% @PZFMISC1.th50.{u})
    ∧ (type_of% @PZFMISC1.th51.{u})))) ∧ (((type_of% @PZFMISC1.th52.{u}) ∧
    (type_of% @PZFMISC1.th53.{u})) ∧ ((type_of% @PZFMISC1.th54.{u}) ∧ ((type_of% @PZFMISC1.th55.{u})
    ∧ (type_of% @PZFMISC1.th56.{u})))))) ∧ (((((type_of% @PZFMISC1.th57.{u}) ∧
    (type_of% @PZFMISC1.th58.{u})) ∧ ((type_of% @PZFMISC1.th59.{u}) ∧ ((type_of% @PZFMISC1.th60.{u})
    ∧ (type_of% @PZFMISC1.th61.{u})))) ∧ (((type_of% @PZFMISC1.th64.{u}) ∧
    (type_of% @PZFMISC1.th65.{u})) ∧ ((type_of% @PZFMISC1.th67.{u}) ∧ ((type_of% @PZFMISC1.th68.{u})
    ∧ (type_of% @PZFMISC1.th69.{u}))))) ∧ ((((type_of% @PZFMISC1.th71.{u}) ∧
    (type_of% @PZFMISC1.th72.{u})) ∧ ((type_of% @PZFMISC1.th73.{u}) ∧ ((type_of% @PZFMISC1.th74.{u})
    ∧ (type_of% @PZFMISC1.th75.{u})))) ∧ (((type_of% @PZFMISC1.th76.{u}) ∧
    (type_of% @PZFMISC1.th77.{u})) ∧ ((type_of% @PZFMISC1.th78.{u}) ∧ ((type_of% @PZFMISC1.th79.{u})
    ∧ (type_of% @PZFMISC1.th80.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @PZFMISC1.th2.{u}
    @PZFMISC1.th3.{u}) (And.intro @PZFMISC1.def1_uniq.{u} @PZFMISC1.msSingleton_isNonEmpty.{u}))
    (And.intro (And.intro @PZFMISC1.msSingleton_isFiniteYielding.{u} @PZFMISC1.def2_uniq.{u})
    (And.intro @PZFMISC1.msPair_comm.{u} (And.intro @PZFMISC1.msPair_isNonEmpty.{u}
    @PZFMISC1.msPair_isFiniteYielding.{u})))) (And.intro (And.intro (And.intro @PZFMISC1.th4.{u}
    @PZFMISC1.th5.{u}) (And.intro @PZFMISC1.th7.{u} (And.intro @PZFMISC1.th8.{u}
    @PZFMISC1.th9.{u}))) (And.intro (And.intro @PZFMISC1.th11.{u} @PZFMISC1.th12.{u}) (And.intro
    @PZFMISC1.th13.{u} (And.intro @PZFMISC1.th15.{u} @PZFMISC1.th17.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @PZFMISC1.th18.{u} @PZFMISC1.th19.{u}) (And.intro @PZFMISC1.th20.{u}
    (And.intro @PZFMISC1.th21.{u} @PZFMISC1.th22.{u}))) (And.intro (And.intro @PZFMISC1.th23.{u}
    @PZFMISC1.th24.{u}) (And.intro @PZFMISC1.th25.{u} (And.intro @PZFMISC1.th26.{u}
    @PZFMISC1.th27.{u})))) (And.intro (And.intro (And.intro @PZFMISC1.th28.{u} @PZFMISC1.th29.{u})
    (And.intro @PZFMISC1.th30.{u} (And.intro @PZFMISC1.th31.{u} @PZFMISC1.th32.{u}))) (And.intro
    (And.intro @PZFMISC1.th33.{u} @PZFMISC1.th34.{u}) (And.intro @PZFMISC1.th35.{u} (And.intro
    @PZFMISC1.th36.{u} @PZFMISC1.th37.{u})))))) (And.intro (And.intro (And.intro (And.intro
    (And.intro @PZFMISC1.th38.{u} @PZFMISC1.th39.{u}) (And.intro @PZFMISC1.th40.{u}
    @PZFMISC1.th41.{u})) (And.intro (And.intro @PZFMISC1.th42.{u} @PZFMISC1.th43.{u}) (And.intro
    @PZFMISC1.th44.{u} (And.intro @PZFMISC1.th45.{u} @PZFMISC1.th46.{u})))) (And.intro (And.intro
    (And.intro @PZFMISC1.th47.{u} @PZFMISC1.th48.{u}) (And.intro @PZFMISC1.th49.{u} (And.intro
    @PZFMISC1.th50.{u} @PZFMISC1.th51.{u}))) (And.intro (And.intro @PZFMISC1.th52.{u}
    @PZFMISC1.th53.{u}) (And.intro @PZFMISC1.th54.{u} (And.intro @PZFMISC1.th55.{u}
    @PZFMISC1.th56.{u}))))) (And.intro (And.intro (And.intro (And.intro @PZFMISC1.th57.{u}
    @PZFMISC1.th58.{u}) (And.intro @PZFMISC1.th59.{u} (And.intro @PZFMISC1.th60.{u}
    @PZFMISC1.th61.{u}))) (And.intro (And.intro @PZFMISC1.th64.{u} @PZFMISC1.th65.{u}) (And.intro
    @PZFMISC1.th67.{u} (And.intro @PZFMISC1.th68.{u} @PZFMISC1.th69.{u})))) (And.intro (And.intro
    (And.intro @PZFMISC1.th71.{u} @PZFMISC1.th72.{u}) (And.intro @PZFMISC1.th73.{u} (And.intro
    @PZFMISC1.th74.{u} @PZFMISC1.th75.{u}))) (And.intro (And.intro @PZFMISC1.th76.{u}
    @PZFMISC1.th77.{u}) (And.intro @PZFMISC1.th78.{u} (And.intro @PZFMISC1.th79.{u}
    @PZFMISC1.th80.{u})))))))

/-- Conjunction of the 34 frontier theorems of TREES_9. -/
theorem article_TREES_9 : ((((((type_of% @TREES_9.th6.{u}) ∧
    (type_of% @TREES_9.exists_root_dtree.{u})) ∧
    ((type_of% @TREES_9.exists_finite_nonRoot_dtree.{u}) ∧ (type_of% @TREES_9.def5_uniq.{u}))) ∧
    (((type_of% @TREES_9.Subtrees_nonempty.{u}) ∧ (type_of% @TREES_9.mem_Subtrees_isFinite.{u})) ∧
    ((type_of% @TREES_9.th12.{u}) ∧ (type_of% @TREES_9.FixedSubtrees_subset.{u})))) ∧
    ((((type_of% @TREES_9.FixedSubtrees_nonempty.{u}) ∧ (type_of% @TREES_9.th16.{u})) ∧
    ((type_of% @TREES_9.def10_uniq.{u}) ∧ (type_of% @TREES_9.SubtreesSet_nonempty.{u}))) ∧
    (((type_of% @TREES_9.SubtreesSet_subset_TreesOf.{u}) ∧
    (type_of% @TREES_9.SubtreesSet_subset_FinTreesOf.{u})) ∧ ((type_of% @TREES_9.th20.{u}) ∧
    ((type_of% @TREES_9.th21.{u}) ∧ (type_of% @TREES_9.th22.{u})))))) ∧
    (((((type_of% @TREES_9.th23.{u}) ∧ (type_of% @TREES_9.CSubtreesSet_subset.{u})) ∧
    ((type_of% @TREES_9.th25.{u}) ∧ (type_of% @TREES_9.th26.{u}))) ∧ (((type_of% @TREES_9.th27.{u})
    ∧ (type_of% @TREES_9.def13_uniq.{u})) ∧ ((type_of% @TREES_9.exists_empty_mem_tree.{u}) ∧
    (type_of% @TREES_9.th32.{u})))) ∧ ((((type_of% @TREES_9.th34.{u}) ∧
    (type_of% @TREES_9.th35.{u})) ∧ ((type_of% @TREES_9.th36.{u}) ∧ (type_of% @TREES_9.th37.{u}))) ∧
    (((type_of% @TREES_9.th41.{u}) ∧ (type_of% @TREES_9.th42.{u})) ∧ ((type_of% @TREES_9.th49.{u}) ∧
    ((type_of% @TREES_9.th51.{u}) ∧ (type_of% @TREES_9.th52.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TREES_9.th6.{u}
    @TREES_9.exists_root_dtree.{u}) (And.intro @TREES_9.exists_finite_nonRoot_dtree.{u}
    @TREES_9.def5_uniq.{u})) (And.intro (And.intro @TREES_9.Subtrees_nonempty.{u}
    @TREES_9.mem_Subtrees_isFinite.{u}) (And.intro @TREES_9.th12.{u}
    @TREES_9.FixedSubtrees_subset.{u}))) (And.intro (And.intro (And.intro
    @TREES_9.FixedSubtrees_nonempty.{u} @TREES_9.th16.{u}) (And.intro @TREES_9.def10_uniq.{u}
    @TREES_9.SubtreesSet_nonempty.{u})) (And.intro (And.intro
    @TREES_9.SubtreesSet_subset_TreesOf.{u} @TREES_9.SubtreesSet_subset_FinTreesOf.{u}) (And.intro
    @TREES_9.th20.{u} (And.intro @TREES_9.th21.{u} @TREES_9.th22.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @TREES_9.th23.{u} @TREES_9.CSubtreesSet_subset.{u}) (And.intro
    @TREES_9.th25.{u} @TREES_9.th26.{u})) (And.intro (And.intro @TREES_9.th27.{u}
    @TREES_9.def13_uniq.{u}) (And.intro @TREES_9.exists_empty_mem_tree.{u} @TREES_9.th32.{u})))
    (And.intro (And.intro (And.intro @TREES_9.th34.{u} @TREES_9.th35.{u}) (And.intro
    @TREES_9.th36.{u} @TREES_9.th37.{u})) (And.intro (And.intro @TREES_9.th41.{u} @TREES_9.th42.{u})
    (And.intro @TREES_9.th49.{u} (And.intro @TREES_9.th51.{u} @TREES_9.th52.{u}))))))

/-- Conjunction of the 41 frontier theorems of MSSUBFAM. -/
theorem article_MSSUBFAM : ((((((type_of% @MSSUBFAM.sch_MSFExFunc.{u}) ∧
    (type_of% @MSSUBFAM.th6.{u})) ∧ ((type_of% @MSSUBFAM.th11.{u}) ∧ ((type_of% @MSSUBFAM.th12.{u})
    ∧ (type_of% @MSSUBFAM.th15.{u})))) ∧ (((type_of% @MSSUBFAM.th16.{u}) ∧
    (type_of% @MSSUBFAM.th17.{u})) ∧ ((type_of% @MSSUBFAM.msSubset_isFiniteYielding.{u}) ∧
    ((type_of% @MSSUBFAM.msInter_right_isFiniteYielding.{u}) ∧
    (type_of% @MSSUBFAM.msInter_left_isFiniteYielding.{u}))))) ∧
    ((((type_of% @MSSUBFAM.msImage_isFiniteYielding.{u}) ∧
    (type_of% @MSSUBFAM.msProd_isFiniteYielding.{u})) ∧ ((type_of% @MSSUBFAM.th19.{u}) ∧
    ((type_of% @MSSUBFAM.th20.{u}) ∧ (type_of% @MSSUBFAM.th22.{u})))) ∧
    (((type_of% @MSSUBFAM.th23.{u}) ∧ (type_of% @MSSUBFAM.th24.{u})) ∧
    ((type_of% @MSSUBFAM.th25.{u}) ∧ ((type_of% @MSSUBFAM.msFuncs_isFiniteYielding.{u}) ∧
    (type_of% @MSSUBFAM.msSymDiff_isFiniteYielding.{u})))))) ∧ (((((type_of% @MSSUBFAM.th26.{u}) ∧
    (type_of% @MSSUBFAM.th27.{u})) ∧ ((type_of% @MSSUBFAM.th28.{u}) ∧ ((type_of% @MSSUBFAM.th29.{u})
    ∧ (type_of% @MSSUBFAM.th30.{u})))) ∧ (((type_of% @MSSUBFAM.exists_nonempty_msSubsetFamily.{u}) ∧
    (type_of% @MSSUBFAM.exists_empty_finite_msSubsetFamily.{u})) ∧
    ((type_of% @MSSUBFAM.exists_nonempty_finite_msSubsetFamily.{u}) ∧ ((type_of% @MSSUBFAM.th35.{u})
    ∧ (type_of% @MSSUBFAM.th37.{u}))))) ∧ ((((type_of% @MSSUBFAM.th42.{u}) ∧
    (type_of% @MSSUBFAM.th44.{u})) ∧ ((type_of% @MSSUBFAM.th45.{u}) ∧ ((type_of% @MSSUBFAM.th47.{u})
    ∧ (type_of% @MSSUBFAM.th48.{u})))) ∧ (((type_of% @MSSUBFAM.th49.{u}) ∧
    ((type_of% @MSSUBFAM.th50.{u}) ∧ (type_of% @MSSUBFAM.th52.{u}))) ∧
    ((type_of% @MSSUBFAM.th53.{u}) ∧ ((type_of% @MSSUBFAM.properlyUpperBound_isNonEmpty.{u}) ∧
    (type_of% @MSSUBFAM.properlyLowerBound_isNonEmpty.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @MSSUBFAM.sch_MSFExFunc.{u}
    @MSSUBFAM.th6.{u}) (And.intro @MSSUBFAM.th11.{u} (And.intro @MSSUBFAM.th12.{u}
    @MSSUBFAM.th15.{u}))) (And.intro (And.intro @MSSUBFAM.th16.{u} @MSSUBFAM.th17.{u}) (And.intro
    @MSSUBFAM.msSubset_isFiniteYielding.{u} (And.intro @MSSUBFAM.msInter_right_isFiniteYielding.{u}
    @MSSUBFAM.msInter_left_isFiniteYielding.{u})))) (And.intro (And.intro (And.intro
    @MSSUBFAM.msImage_isFiniteYielding.{u} @MSSUBFAM.msProd_isFiniteYielding.{u}) (And.intro
    @MSSUBFAM.th19.{u} (And.intro @MSSUBFAM.th20.{u} @MSSUBFAM.th22.{u}))) (And.intro (And.intro
    @MSSUBFAM.th23.{u} @MSSUBFAM.th24.{u}) (And.intro @MSSUBFAM.th25.{u} (And.intro
    @MSSUBFAM.msFuncs_isFiniteYielding.{u} @MSSUBFAM.msSymDiff_isFiniteYielding.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @MSSUBFAM.th26.{u} @MSSUBFAM.th27.{u}) (And.intro
    @MSSUBFAM.th28.{u} (And.intro @MSSUBFAM.th29.{u} @MSSUBFAM.th30.{u}))) (And.intro (And.intro
    @MSSUBFAM.exists_nonempty_msSubsetFamily.{u} @MSSUBFAM.exists_empty_finite_msSubsetFamily.{u})
    (And.intro @MSSUBFAM.exists_nonempty_finite_msSubsetFamily.{u} (And.intro @MSSUBFAM.th35.{u}
    @MSSUBFAM.th37.{u})))) (And.intro (And.intro (And.intro @MSSUBFAM.th42.{u} @MSSUBFAM.th44.{u})
    (And.intro @MSSUBFAM.th45.{u} (And.intro @MSSUBFAM.th47.{u} @MSSUBFAM.th48.{u}))) (And.intro
    (And.intro @MSSUBFAM.th49.{u} (And.intro @MSSUBFAM.th50.{u} @MSSUBFAM.th52.{u})) (And.intro
    @MSSUBFAM.th53.{u} (And.intro @MSSUBFAM.properlyUpperBound_isNonEmpty.{u}
    @MSSUBFAM.properlyLowerBound_isNonEmpty.{u}))))))

/-- Conjunction of the 14 frontier theorems of PROB_1. -/
theorem article_PROB_1 : ((((type_of% @PROB_1.th9.{u}) ∧ ((type_of% @PROB_1.th7.{u}) ∧
    (type_of% @PROB_1.th8.{u}))) ∧ (((type_of% @PROB_1.th10.{u}) ∧ (type_of% @PROB_1.th11.{u})) ∧
    ((type_of% @PROB_1.th41.{u}) ∧ (type_of% @PROB_1.th15.{u})))) ∧
    (((type_of% @PROB_1.exists_setSequenceOf.{u}) ∧ ((type_of% @PROB_1.th18.{u}) ∧
    (type_of% @PROB_1.th26.{u}))) ∧ (((type_of% @PROB_1.exists_probability.{u}) ∧
    (type_of% @PROB_1.th30.{u})) ∧ ((type_of% @PROB_1.th39.{u}) ∧
    (type_of% @PROB_1.Borel_Sets_isSigmaField.{u}))))) :=
  (And.intro (And.intro (And.intro @PROB_1.th9.{u} (And.intro @PROB_1.th7.{u} @PROB_1.th8.{u}))
    (And.intro (And.intro @PROB_1.th10.{u} @PROB_1.th11.{u}) (And.intro @PROB_1.th41.{u}
    @PROB_1.th15.{u}))) (And.intro (And.intro @PROB_1.exists_setSequenceOf.{u} (And.intro
    @PROB_1.th18.{u} @PROB_1.th26.{u})) (And.intro (And.intro @PROB_1.exists_probability.{u}
    @PROB_1.th30.{u}) (And.intro @PROB_1.th39.{u} @PROB_1.Borel_Sets_isSigmaField.{u}))))

/-- Conjunction of the 21 frontier theorems of PROB_2. -/
theorem article_PROB_2 : (((((type_of% @PROB_2.th1.{u}) ∧ (type_of% @PROB_2.th6.{u})) ∧
    ((type_of% @PROB_2.th7.{u}) ∧ ((type_of% @PROB_2.th9.{u}) ∧ (type_of% @PROB_2.th10.{u})))) ∧
    (((type_of% @PROB_2.th11.{u}) ∧ (type_of% @PROB_2.th12.{u})) ∧ ((type_of% @PROB_2.th16.{u}) ∧
    ((type_of% @PROB_2.th18.{u}) ∧ (type_of% @PROB_2.th20.{u}))))) ∧ ((((type_of% @PROB_2.th21.{u})
    ∧ (type_of% @PROB_2.th22.{u})) ∧ ((type_of% @PROB_2.th23.{u}) ∧ ((type_of% @PROB_2.th24.{u}) ∧
    (type_of% @PROB_2.th27.{u})))) ∧ (((type_of% @PROB_2.th28.{u}) ∧ ((type_of% @PROB_2.th30.{u}) ∧
    (type_of% @PROB_2.th34.{u}))) ∧ ((type_of% @PROB_2.th37.{u}) ∧ ((type_of% @PROB_2.th38.{u}) ∧
    (type_of% @PROB_2.th39.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @PROB_2.th1.{u} @PROB_2.th6.{u}) (And.intro
    @PROB_2.th7.{u} (And.intro @PROB_2.th9.{u} @PROB_2.th10.{u}))) (And.intro (And.intro
    @PROB_2.th11.{u} @PROB_2.th12.{u}) (And.intro @PROB_2.th16.{u} (And.intro @PROB_2.th18.{u}
    @PROB_2.th20.{u})))) (And.intro (And.intro (And.intro @PROB_2.th21.{u} @PROB_2.th22.{u})
    (And.intro @PROB_2.th23.{u} (And.intro @PROB_2.th24.{u} @PROB_2.th27.{u}))) (And.intro
    (And.intro @PROB_2.th28.{u} (And.intro @PROB_2.th30.{u} @PROB_2.th34.{u})) (And.intro
    @PROB_2.th37.{u} (And.intro @PROB_2.th38.{u} @PROB_2.th39.{u})))))

/-- Conjunction of the 61 frontier theorems of LIMFUNC1. -/
theorem article_LIMFUNC1 : ((((((type_of% @LIMFUNC1.th1.{u}) ∧ ((type_of% @LIMFUNC1.th4.{u}) ∧
    (type_of% @LIMFUNC1.th6.{u}))) ∧ (((type_of% @LIMFUNC1.th16.{u}) ∧
    (type_of% @LIMFUNC1.th17.{u})) ∧ ((type_of% @LIMFUNC1.th18.{u}) ∧
    (type_of% @LIMFUNC1.th19.{u})))) ∧ ((((type_of% @LIMFUNC1.th23.{u}) ∧
    (type_of% @LIMFUNC1.th26.{u})) ∧ ((type_of% @LIMFUNC1.th27.{u}) ∧
    (type_of% @LIMFUNC1.th28.{u}))) ∧ (((type_of% @LIMFUNC1.th31.{u}) ∧
    (type_of% @LIMFUNC1.th32.{u})) ∧ ((type_of% @LIMFUNC1.th33.{u}) ∧
    (type_of% @LIMFUNC1.th39.{u}))))) ∧ ((((type_of% @LIMFUNC1.th40.{u}) ∧
    ((type_of% @LIMFUNC1.th41.{u}) ∧ (type_of% @LIMFUNC1.th50.{u}))) ∧
    (((type_of% @LIMFUNC1.th51.{u}) ∧ (type_of% @LIMFUNC1.th52.{u})) ∧
    ((type_of% @LIMFUNC1.th53.{u}) ∧ (type_of% @LIMFUNC1.th54.{u})))) ∧
    ((((type_of% @LIMFUNC1.th55.{u}) ∧ (type_of% @LIMFUNC1.th56.{u})) ∧
    ((type_of% @LIMFUNC1.th57.{u}) ∧ (type_of% @LIMFUNC1.th58.{u}))) ∧
    (((type_of% @LIMFUNC1.th59.{u}) ∧ (type_of% @LIMFUNC1.th60.{u})) ∧
    ((type_of% @LIMFUNC1.th61.{u}) ∧ (type_of% @LIMFUNC1.th63.{u})))))) ∧
    (((((type_of% @LIMFUNC1.th65.{u}) ∧ ((type_of% @LIMFUNC1.th67.{u}) ∧
    (type_of% @LIMFUNC1.th69.{u}))) ∧ (((type_of% @LIMFUNC1.th74.{u}) ∧
    (type_of% @LIMFUNC1.th75.{u})) ∧ ((type_of% @LIMFUNC1.th76.{u}) ∧
    (type_of% @LIMFUNC1.th77.{u})))) ∧ ((((type_of% @LIMFUNC1.th81.{u}) ∧
    (type_of% @LIMFUNC1.th82.{u})) ∧ ((type_of% @LIMFUNC1.th83.{u}) ∧
    (type_of% @LIMFUNC1.th84.{u}))) ∧ (((type_of% @LIMFUNC1.th85.{u}) ∧
    (type_of% @LIMFUNC1.th88.{u})) ∧ ((type_of% @LIMFUNC1.th90.{u}) ∧
    (type_of% @LIMFUNC1.th91.{u}))))) ∧ (((((type_of% @LIMFUNC1.th92.{u}) ∧
    (type_of% @LIMFUNC1.th93.{u})) ∧ ((type_of% @LIMFUNC1.th94.{u}) ∧
    (type_of% @LIMFUNC1.th97.{u}))) ∧ (((type_of% @LIMFUNC1.th98.{u}) ∧
    (type_of% @LIMFUNC1.th99.{u})) ∧ ((type_of% @LIMFUNC1.th101.{u}) ∧
    (type_of% @LIMFUNC1.th103.{u})))) ∧ ((((type_of% @LIMFUNC1.th104.{u}) ∧
    (type_of% @LIMFUNC1.th105.{u})) ∧ ((type_of% @LIMFUNC1.th106.{u}) ∧
    (type_of% @LIMFUNC1.th107.{u}))) ∧ (((type_of% @LIMFUNC1.th112.{u}) ∧
    (type_of% @LIMFUNC1.th113.{u})) ∧ ((type_of% @LIMFUNC1.th114.{u}) ∧
    (type_of% @LIMFUNC1.th115.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @LIMFUNC1.th1.{u} (And.intro
    @LIMFUNC1.th4.{u} @LIMFUNC1.th6.{u})) (And.intro (And.intro @LIMFUNC1.th16.{u}
    @LIMFUNC1.th17.{u}) (And.intro @LIMFUNC1.th18.{u} @LIMFUNC1.th19.{u}))) (And.intro (And.intro
    (And.intro @LIMFUNC1.th23.{u} @LIMFUNC1.th26.{u}) (And.intro @LIMFUNC1.th27.{u}
    @LIMFUNC1.th28.{u})) (And.intro (And.intro @LIMFUNC1.th31.{u} @LIMFUNC1.th32.{u}) (And.intro
    @LIMFUNC1.th33.{u} @LIMFUNC1.th39.{u})))) (And.intro (And.intro (And.intro @LIMFUNC1.th40.{u}
    (And.intro @LIMFUNC1.th41.{u} @LIMFUNC1.th50.{u})) (And.intro (And.intro @LIMFUNC1.th51.{u}
    @LIMFUNC1.th52.{u}) (And.intro @LIMFUNC1.th53.{u} @LIMFUNC1.th54.{u}))) (And.intro (And.intro
    (And.intro @LIMFUNC1.th55.{u} @LIMFUNC1.th56.{u}) (And.intro @LIMFUNC1.th57.{u}
    @LIMFUNC1.th58.{u})) (And.intro (And.intro @LIMFUNC1.th59.{u} @LIMFUNC1.th60.{u}) (And.intro
    @LIMFUNC1.th61.{u} @LIMFUNC1.th63.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @LIMFUNC1.th65.{u} (And.intro @LIMFUNC1.th67.{u} @LIMFUNC1.th69.{u})) (And.intro (And.intro
    @LIMFUNC1.th74.{u} @LIMFUNC1.th75.{u}) (And.intro @LIMFUNC1.th76.{u} @LIMFUNC1.th77.{u})))
    (And.intro (And.intro (And.intro @LIMFUNC1.th81.{u} @LIMFUNC1.th82.{u}) (And.intro
    @LIMFUNC1.th83.{u} @LIMFUNC1.th84.{u})) (And.intro (And.intro @LIMFUNC1.th85.{u}
    @LIMFUNC1.th88.{u}) (And.intro @LIMFUNC1.th90.{u} @LIMFUNC1.th91.{u})))) (And.intro (And.intro
    (And.intro (And.intro @LIMFUNC1.th92.{u} @LIMFUNC1.th93.{u}) (And.intro @LIMFUNC1.th94.{u}
    @LIMFUNC1.th97.{u})) (And.intro (And.intro @LIMFUNC1.th98.{u} @LIMFUNC1.th99.{u}) (And.intro
    @LIMFUNC1.th101.{u} @LIMFUNC1.th103.{u}))) (And.intro (And.intro (And.intro @LIMFUNC1.th104.{u}
    @LIMFUNC1.th105.{u}) (And.intro @LIMFUNC1.th106.{u} @LIMFUNC1.th107.{u})) (And.intro (And.intro
    @LIMFUNC1.th112.{u} @LIMFUNC1.th113.{u}) (And.intro @LIMFUNC1.th114.{u}
    @LIMFUNC1.th115.{u}))))))

/-- Conjunction of the 29 frontier theorems of MEASURE1. -/
theorem article_MEASURE1 : (((((type_of% @MEASURE1.sch_DomsetFamEx.{u}) ∧
    ((type_of% @MEASURE1.th5.{u}) ∧ (type_of% @MEASURE1.th7.{u}))) ∧ (((type_of% @MEASURE1.def3.{u})
    ∧ (type_of% @MEASURE1.reg_measure_exists.{u})) ∧
    ((type_of% @MEASURE1.reg_complClosed_capClosed_exists.{u}) ∧
    (type_of% @MEASURE1.redef_cup_elem.{u})))) ∧ (((type_of% @MEASURE1.redef_diff_elem.{u}) ∧
    ((type_of% @MEASURE1.def4.{u}) ∧ (type_of% @MEASURE1.measureZero_exists.{u}))) ∧
    (((type_of% @MEASURE1.th15.{u}) ∧ (type_of% @MEASURE1.th16.{u})) ∧
    ((type_of% @MEASURE1.reg_nSubSetFam_exists.{u}) ∧ (type_of% @MEASURE1.th18.{u}))))) ∧
    ((((type_of% @MEASURE1.def5.{u}) ∧
    ((type_of% @MEASURE1.reg_complClosed_sigmaAdditiveFam_exists.{u}) ∧
    (type_of% @MEASURE1.reg_sigmaField_nonempty.{u}))) ∧
    (((type_of% @MEASURE1.reg_sepSequence_exists.{u}) ∧ (type_of% @MEASURE1.th27.{u})) ∧
    ((type_of% @MEASURE1.def6.{u}) ∧ (type_of% @MEASURE1.reg_sigmaMeasure_exists.{u})))) ∧
    ((((type_of% @MEASURE1.th32.{u}) ∧ (type_of% @MEASURE1.th33.{u})) ∧
    ((type_of% @MEASURE1.th34.{u}) ∧ (type_of% @MEASURE1.th35.{u}))) ∧
    (((type_of% @MEASURE1.def7.{u}) ∧ (type_of% @MEASURE1.sigmaMeasureZero_exists.{u})) ∧
    ((type_of% @MEASURE1.th37.{u}) ∧ (type_of% @MEASURE1.th38.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MEASURE1.sch_DomsetFamEx.{u} (And.intro
    @MEASURE1.th5.{u} @MEASURE1.th7.{u})) (And.intro (And.intro @MEASURE1.def3.{u}
    @MEASURE1.reg_measure_exists.{u}) (And.intro @MEASURE1.reg_complClosed_capClosed_exists.{u}
    @MEASURE1.redef_cup_elem.{u}))) (And.intro (And.intro @MEASURE1.redef_diff_elem.{u} (And.intro
    @MEASURE1.def4.{u} @MEASURE1.measureZero_exists.{u})) (And.intro (And.intro @MEASURE1.th15.{u}
    @MEASURE1.th16.{u}) (And.intro @MEASURE1.reg_nSubSetFam_exists.{u} @MEASURE1.th18.{u}))))
    (And.intro (And.intro (And.intro @MEASURE1.def5.{u} (And.intro
    @MEASURE1.reg_complClosed_sigmaAdditiveFam_exists.{u} @MEASURE1.reg_sigmaField_nonempty.{u}))
    (And.intro (And.intro @MEASURE1.reg_sepSequence_exists.{u} @MEASURE1.th27.{u}) (And.intro
    @MEASURE1.def6.{u} @MEASURE1.reg_sigmaMeasure_exists.{u}))) (And.intro (And.intro (And.intro
    @MEASURE1.th32.{u} @MEASURE1.th33.{u}) (And.intro @MEASURE1.th34.{u} @MEASURE1.th35.{u}))
    (And.intro (And.intro @MEASURE1.def7.{u} @MEASURE1.sigmaMeasureZero_exists.{u}) (And.intro
    @MEASURE1.th37.{u} @MEASURE1.th38.{u})))))

/-- Conjunction of the 15 frontier theorems of MEASURE2. -/
theorem article_MEASURE2 : ((((type_of% @MEASURE2.def1.{u}) ∧
    ((type_of% @MEASURE2.reg_nMeasureFam_exists.{u}) ∧ (type_of% @MEASURE2.redef_meet_elem.{u}))) ∧
    (((type_of% @MEASURE2.redef_union_elem.{u}) ∧ (type_of% @MEASURE2.th6.{u})) ∧
    ((type_of% @MEASURE2.th9.{u}) ∧ (type_of% @MEASURE2.th14.{u})))) ∧
    ((((type_of% @MEASURE2.th16.{u}) ∧ (type_of% @MEASURE2.def2.{u})) ∧
    ((type_of% @MEASURE2.reg_nonDecreasing_exists.{u}) ∧ (type_of% @MEASURE2.def3.{u}))) ∧
    (((type_of% @MEASURE2.reg_nonIncreasing_exists.{u}) ∧ (type_of% @MEASURE2.th17.{u})) ∧
    ((type_of% @MEASURE2.th22.{u}) ∧ (type_of% @MEASURE2.th23.{u}))))) :=
  (And.intro (And.intro (And.intro @MEASURE2.def1.{u} (And.intro
    @MEASURE2.reg_nMeasureFam_exists.{u} @MEASURE2.redef_meet_elem.{u})) (And.intro (And.intro
    @MEASURE2.redef_union_elem.{u} @MEASURE2.th6.{u}) (And.intro @MEASURE2.th9.{u}
    @MEASURE2.th14.{u}))) (And.intro (And.intro (And.intro @MEASURE2.th16.{u} @MEASURE2.def2.{u})
    (And.intro @MEASURE2.reg_nonDecreasing_exists.{u} @MEASURE2.def3.{u})) (And.intro (And.intro
    @MEASURE2.reg_nonIncreasing_exists.{u} @MEASURE2.th17.{u}) (And.intro @MEASURE2.th22.{u}
    @MEASURE2.th23.{u}))))

/-- Conjunction of the 44 frontier theorems of RFUNCT_3. -/
theorem article_RFUNCT_3 : ((((((type_of% @RFUNCT_3.th7.{u}) ∧ (type_of% @RFUNCT_3.th12.{u})) ∧
    ((type_of% @RFUNCT_3.th13.{u}) ∧ ((type_of% @RFUNCT_3.def3.{u}) ∧
    (type_of% @RFUNCT_3.reg_partFuncSet_nonempty_exists.{u})))) ∧
    (((type_of% @RFUNCT_3.redef_PFuncs_isPartFuncSet.{u}) ∧
    ((type_of% @RFUNCT_3.redef_fabs_mem_PFuncs.{u}) ∧ (type_of% @RFUNCT_3.th17.{u}))) ∧
    ((type_of% @RFUNCT_3.th21.{u}) ∧ ((type_of% @RFUNCT_3.th22.{u}) ∧
    (type_of% @RFUNCT_3.th23.{u}))))) ∧ ((((type_of% @RFUNCT_3.th24.{u}) ∧
    (type_of% @RFUNCT_3.th25.{u})) ∧ ((type_of% @RFUNCT_3.def9.{u}) ∧ ((type_of% @RFUNCT_3.th26.{u})
    ∧ (type_of% @RFUNCT_3.th27.{u})))) ∧ (((type_of% @RFUNCT_3.th29.{u}) ∧
    ((type_of% @RFUNCT_3.th32.{u}) ∧ (type_of% @RFUNCT_3.th33.{u}))) ∧
    ((type_of% @RFUNCT_3.th34.{u}) ∧ ((type_of% @RFUNCT_3.th41.{u}) ∧
    (type_of% @RFUNCT_3.th42.{u})))))) ∧ (((((type_of% @RFUNCT_3.reg_maxPosF_finite.{u}) ∧
    (type_of% @RFUNCT_3.th43.{u})) ∧ ((type_of% @RFUNCT_3.th45.{u}) ∧ ((type_of% @RFUNCT_3.th47.{u})
    ∧ (type_of% @RFUNCT_3.def12.{u})))) ∧ (((type_of% @RFUNCT_3.th53.{u}) ∧
    ((type_of% @RFUNCT_3.th54.{u}) ∧ (type_of% @RFUNCT_3.th56.{u}))) ∧
    ((type_of% @RFUNCT_3.th57.{u}) ∧ ((type_of% @RFUNCT_3.th58.{u}) ∧
    (type_of% @RFUNCT_3.th60.{u}))))) ∧ ((((type_of% @RFUNCT_3.th62.{u}) ∧
    (type_of% @RFUNCT_3.th64.{u})) ∧ ((type_of% @RFUNCT_3.th65.{u}) ∧ ((type_of% @RFUNCT_3.th70.{u})
    ∧ (type_of% @RFUNCT_3.th71.{u})))) ∧ (((type_of% @RFUNCT_3.th72.{u}) ∧
    ((type_of% @RFUNCT_3.th74.{u}) ∧ (type_of% @RFUNCT_3.def14.{u}))) ∧
    ((type_of% @RFUNCT_3.th84.{u}) ∧ ((type_of% @RFUNCT_3.th79.{u}) ∧
    (type_of% @RFUNCT_3.th80.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RFUNCT_3.th7.{u} @RFUNCT_3.th12.{u})
    (And.intro @RFUNCT_3.th13.{u} (And.intro @RFUNCT_3.def3.{u}
    @RFUNCT_3.reg_partFuncSet_nonempty_exists.{u}))) (And.intro (And.intro
    @RFUNCT_3.redef_PFuncs_isPartFuncSet.{u} (And.intro @RFUNCT_3.redef_fabs_mem_PFuncs.{u}
    @RFUNCT_3.th17.{u})) (And.intro @RFUNCT_3.th21.{u} (And.intro @RFUNCT_3.th22.{u}
    @RFUNCT_3.th23.{u})))) (And.intro (And.intro (And.intro @RFUNCT_3.th24.{u} @RFUNCT_3.th25.{u})
    (And.intro @RFUNCT_3.def9.{u} (And.intro @RFUNCT_3.th26.{u} @RFUNCT_3.th27.{u}))) (And.intro
    (And.intro @RFUNCT_3.th29.{u} (And.intro @RFUNCT_3.th32.{u} @RFUNCT_3.th33.{u})) (And.intro
    @RFUNCT_3.th34.{u} (And.intro @RFUNCT_3.th41.{u} @RFUNCT_3.th42.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @RFUNCT_3.reg_maxPosF_finite.{u} @RFUNCT_3.th43.{u}) (And.intro
    @RFUNCT_3.th45.{u} (And.intro @RFUNCT_3.th47.{u} @RFUNCT_3.def12.{u}))) (And.intro (And.intro
    @RFUNCT_3.th53.{u} (And.intro @RFUNCT_3.th54.{u} @RFUNCT_3.th56.{u})) (And.intro
    @RFUNCT_3.th57.{u} (And.intro @RFUNCT_3.th58.{u} @RFUNCT_3.th60.{u})))) (And.intro (And.intro
    (And.intro @RFUNCT_3.th62.{u} @RFUNCT_3.th64.{u}) (And.intro @RFUNCT_3.th65.{u} (And.intro
    @RFUNCT_3.th70.{u} @RFUNCT_3.th71.{u}))) (And.intro (And.intro @RFUNCT_3.th72.{u} (And.intro
    @RFUNCT_3.th74.{u} @RFUNCT_3.def14.{u})) (And.intro @RFUNCT_3.th84.{u} (And.intro
    @RFUNCT_3.th79.{u} @RFUNCT_3.th80.{u}))))))

/-- Conjunction of the 23 frontier theorems of NAT_2. -/
theorem article_NAT_2 : (((((type_of% @NAT_2.sch_NonUniqPiFinRecExD.{u}) ∧
    (type_of% @NAT_2.th1.{u})) ∧ ((type_of% @NAT_2.th3.{u}) ∧ ((type_of% @NAT_2.th4.{u}) ∧
    (type_of% @NAT_2.th5.{u})))) ∧ (((type_of% @NAT_2.th6.{u}) ∧ ((type_of% @NAT_2.th7.{u}) ∧
    (type_of% @NAT_2.th11.{u}))) ∧ ((type_of% @NAT_2.th14.{u}) ∧ ((type_of% @NAT_2.th15.{u}) ∧
    (type_of% @NAT_2.th16.{u}))))) ∧ ((((type_of% @NAT_2.th17.{u}) ∧ ((type_of% @NAT_2.th18.{u}) ∧
    (type_of% @NAT_2.th20.{u}))) ∧ ((type_of% @NAT_2.th22.{u}) ∧ ((type_of% @NAT_2.th23.{u}) ∧
    (type_of% @NAT_2.th25.{u})))) ∧ (((type_of% @NAT_2.th26.{u}) ∧ ((type_of% @NAT_2.th27.{u}) ∧
    (type_of% @NAT_2.reg_nat_nonTrivial.{u}))) ∧ ((type_of% @NAT_2.th29.{u}) ∧
    ((type_of% @NAT_2.sch_Indfrom2.{u}) ∧ (type_of% @NAT_2.th30.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @NAT_2.sch_NonUniqPiFinRecExD.{u} @NAT_2.th1.{u})
    (And.intro @NAT_2.th3.{u} (And.intro @NAT_2.th4.{u} @NAT_2.th5.{u}))) (And.intro (And.intro
    @NAT_2.th6.{u} (And.intro @NAT_2.th7.{u} @NAT_2.th11.{u})) (And.intro @NAT_2.th14.{u} (And.intro
    @NAT_2.th15.{u} @NAT_2.th16.{u})))) (And.intro (And.intro (And.intro @NAT_2.th17.{u} (And.intro
    @NAT_2.th18.{u} @NAT_2.th20.{u})) (And.intro @NAT_2.th22.{u} (And.intro @NAT_2.th23.{u}
    @NAT_2.th25.{u}))) (And.intro (And.intro @NAT_2.th26.{u} (And.intro @NAT_2.th27.{u}
    @NAT_2.reg_nat_nonTrivial.{u})) (And.intro @NAT_2.th29.{u} (And.intro @NAT_2.sch_Indfrom2.{u}
    @NAT_2.th30.{u})))))

/-- Conjunction of the 5 frontier theorems of ARROW. -/
theorem article_ARROW : (((type_of% @ARROW.redef_apply_subset.{u}) ∧
    (type_of% @ARROW.reg_LinOrders_relLike.{u})) ∧ ((type_of% @ARROW.def4.{u}) ∧
    ((type_of% @ARROW.th12.{u}) ∧ (type_of% @ARROW.th15.{u})))) :=
  (And.intro (And.intro @ARROW.redef_apply_subset.{u} @ARROW.reg_LinOrders_relLike.{u}) (And.intro
    @ARROW.def4.{u} (And.intro @ARROW.th12.{u} @ARROW.th15.{u})))

/-- Conjunction of the 53 frontier theorems of PRE_POLY. -/
theorem article_PRE_POLY : ((((((type_of% @PRE_POLY.reg_finSeqs_empty.{u}) ∧
    ((type_of% @PRE_POLY.redef_singletonSeq_finSeqs.{u}) ∧ (type_of% @PRE_POLY.def1.{u}))) ∧
    ((type_of% @PRE_POLY.def1_unique.{u}) ∧ ((type_of% @PRE_POLY.th4.{u}) ∧
    (type_of% @PRE_POLY.th5.{u})))) ∧ (((type_of% @PRE_POLY.th6.{u}) ∧
    ((type_of% @PRE_POLY.sch_Regr1.{u}) ∧ (type_of% @PRE_POLY.reg_Seg_succ_nonEmpty.{u}))) ∧
    (((type_of% @PRE_POLY.th7.{u}) ∧ (type_of% @PRE_POLY.reg_Fin_nonEmpty_subset.{u})) ∧
    ((type_of% @PRE_POLY.reg_Fin_withNonEmptyElements.{u}) ∧
    (type_of% @PRE_POLY.redef_restrict2_order.{u}))))) ∧ ((((type_of% @PRE_POLY.th9.{u}) ∧
    ((type_of% @PRE_POLY.reg_isFinSeqYielding_exists.{u}) ∧ (type_of% @PRE_POLY.th14.{u}))) ∧
    ((type_of% @PRE_POLY.th15.{u}) ∧ ((type_of% @PRE_POLY.th17.{u}) ∧
    (type_of% @PRE_POLY.reg_isFinSeqYielding_isFunctionYielding.{u})))) ∧
    (((type_of% @PRE_POLY.th18.{u}) ∧ ((type_of% @PRE_POLY.th19.{u}) ∧
    (type_of% @PRE_POLY.th22.{u}))) ∧ (((type_of% @PRE_POLY.th23.{u}) ∧
    (type_of% @PRE_POLY.th26.{u})) ∧ ((type_of% @PRE_POLY.th28.{u}) ∧
    (type_of% @PRE_POLY.th32.{u})))))) ∧ (((((type_of% @PRE_POLY.reg_update_isRealValued.{u}) ∧
    ((type_of% @PRE_POLY.th36.{u}) ∧ (type_of% @PRE_POLY.def8.{u}))) ∧
    ((type_of% @PRE_POLY.reg_finite_isFiniteSupport.{u}) ∧
    ((type_of% @PRE_POLY.reg_natVal_finSupp_nonempty.{u}) ∧
    (type_of% @PRE_POLY.reg_support_isFinite.{u})))) ∧
    (((type_of% @PRE_POLY.reg_update_isFiniteSupport.{u}) ∧
    ((type_of% @PRE_POLY.reg_natVal_finSupp_MSS.{u}) ∧
    (type_of% @PRE_POLY.reg_finite_dom_isFiniteSupport.{u}))) ∧ (((type_of% @PRE_POLY.def9.{u}) ∧
    (type_of% @PRE_POLY.def10.{u})) ∧ ((type_of% @PRE_POLY.th43.{u}) ∧
    (type_of% @PRE_POLY.th44.{u}))))) ∧ ((((type_of% @PRE_POLY.def11.{u}) ∧
    ((type_of% @PRE_POLY.bagDivides_refl.{u}) ∧ (type_of% @PRE_POLY.reg_Bags_nonempty.{u}))) ∧
    (((type_of% @PRE_POLY.reg_Bags_subset_functional.{u}) ∧
    (type_of% @PRE_POLY.reg_Bags_element_isBag.{u})) ∧ ((type_of% @PRE_POLY.EmptyBag_mem.{u}) ∧
    (type_of% @PRE_POLY.th53.{u})))) ∧ (((type_of% @PRE_POLY.BagOrder_isOrder.{u}) ∧
    ((type_of% @PRE_POLY.th72.{u}) ∧ (type_of% @PRE_POLY.th73.{u}))) ∧
    (((type_of% @PRE_POLY.th74.{u}) ∧ (type_of% @PRE_POLY.th75.{u})) ∧
    ((type_of% @PRE_POLY.reg_finSeqOf_tuplesOn_isFinSeqYielding.{u}) ∧
    (type_of% @PRE_POLY.reg_finSeqOf_tuplesOn_apply.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @PRE_POLY.reg_finSeqs_empty.{u} (And.intro
    @PRE_POLY.redef_singletonSeq_finSeqs.{u} @PRE_POLY.def1.{u})) (And.intro
    @PRE_POLY.def1_unique.{u} (And.intro @PRE_POLY.th4.{u} @PRE_POLY.th5.{u}))) (And.intro
    (And.intro @PRE_POLY.th6.{u} (And.intro @PRE_POLY.sch_Regr1.{u}
    @PRE_POLY.reg_Seg_succ_nonEmpty.{u})) (And.intro (And.intro @PRE_POLY.th7.{u}
    @PRE_POLY.reg_Fin_nonEmpty_subset.{u}) (And.intro @PRE_POLY.reg_Fin_withNonEmptyElements.{u}
    @PRE_POLY.redef_restrict2_order.{u})))) (And.intro (And.intro (And.intro @PRE_POLY.th9.{u}
    (And.intro @PRE_POLY.reg_isFinSeqYielding_exists.{u} @PRE_POLY.th14.{u})) (And.intro
    @PRE_POLY.th15.{u} (And.intro @PRE_POLY.th17.{u}
    @PRE_POLY.reg_isFinSeqYielding_isFunctionYielding.{u}))) (And.intro (And.intro
    @PRE_POLY.th18.{u} (And.intro @PRE_POLY.th19.{u} @PRE_POLY.th22.{u})) (And.intro (And.intro
    @PRE_POLY.th23.{u} @PRE_POLY.th26.{u}) (And.intro @PRE_POLY.th28.{u} @PRE_POLY.th32.{u})))))
    (And.intro (And.intro (And.intro (And.intro @PRE_POLY.reg_update_isRealValued.{u} (And.intro
    @PRE_POLY.th36.{u} @PRE_POLY.def8.{u})) (And.intro @PRE_POLY.reg_finite_isFiniteSupport.{u}
    (And.intro @PRE_POLY.reg_natVal_finSupp_nonempty.{u} @PRE_POLY.reg_support_isFinite.{u})))
    (And.intro (And.intro @PRE_POLY.reg_update_isFiniteSupport.{u} (And.intro
    @PRE_POLY.reg_natVal_finSupp_MSS.{u} @PRE_POLY.reg_finite_dom_isFiniteSupport.{u})) (And.intro
    (And.intro @PRE_POLY.def9.{u} @PRE_POLY.def10.{u}) (And.intro @PRE_POLY.th43.{u}
    @PRE_POLY.th44.{u})))) (And.intro (And.intro (And.intro @PRE_POLY.def11.{u} (And.intro
    @PRE_POLY.bagDivides_refl.{u} @PRE_POLY.reg_Bags_nonempty.{u})) (And.intro (And.intro
    @PRE_POLY.reg_Bags_subset_functional.{u} @PRE_POLY.reg_Bags_element_isBag.{u}) (And.intro
    @PRE_POLY.EmptyBag_mem.{u} @PRE_POLY.th53.{u}))) (And.intro (And.intro
    @PRE_POLY.BagOrder_isOrder.{u} (And.intro @PRE_POLY.th72.{u} @PRE_POLY.th73.{u})) (And.intro
    (And.intro @PRE_POLY.th74.{u} @PRE_POLY.th75.{u}) (And.intro
    @PRE_POLY.reg_finSeqOf_tuplesOn_isFinSeqYielding.{u}
    @PRE_POLY.reg_finSeqOf_tuplesOn_apply.{u}))))))

/-- Conjunction of the 13 frontier theorems of CARD_LAR. -/
theorem article_CARD_LAR : ((((type_of% @CARD_LAR.reg_non_limit_cardinal_uncountable.{u}) ∧
    ((type_of% @CARD_LAR.reg_regular_uncountable_aleph_exists.{u}) ∧ (type_of% @CARD_LAR.th7.{u})))
    ∧ ((type_of% @CARD_LAR.redef_element_subset_family.{u}) ∧ ((type_of% @CARD_LAR.th15.{u}) ∧
    (type_of% @CARD_LAR.th17.{u})))) ∧
    (((type_of% @CARD_LAR.reg_uncountable_aleph_has_infinite_cardinal.{u}) ∧
    ((type_of% @CARD_LAR.th23.{u}) ∧ (type_of% @CARD_LAR.th25.{u}))) ∧
    (((type_of% @CARD_LAR.th29.{u}) ∧ (type_of% @CARD_LAR.th31.{u})) ∧
    ((type_of% @CARD_LAR.th32.{u}) ∧ (type_of% @CARD_LAR.reg_Rank_nonempty.{u}))))) :=
  (And.intro (And.intro (And.intro @CARD_LAR.reg_non_limit_cardinal_uncountable.{u} (And.intro
    @CARD_LAR.reg_regular_uncountable_aleph_exists.{u} @CARD_LAR.th7.{u})) (And.intro
    @CARD_LAR.redef_element_subset_family.{u} (And.intro @CARD_LAR.th15.{u} @CARD_LAR.th17.{u})))
    (And.intro (And.intro @CARD_LAR.reg_uncountable_aleph_has_infinite_cardinal.{u} (And.intro
    @CARD_LAR.th23.{u} @CARD_LAR.th25.{u})) (And.intro (And.intro @CARD_LAR.th29.{u}
    @CARD_LAR.th31.{u}) (And.intro @CARD_LAR.th32.{u} @CARD_LAR.reg_Rank_nonempty.{u}))))

/-- Conjunction of the 28 frontier theorems of ZF_LANG. -/
theorem article_ZF_LANG : (((((type_of% @ZF_LANG.VAR_subset_NAT.{u}) ∧
    ((type_of% @ZF_LANG.reg_VAR_nonempty.{u}) ∧ (type_of% @ZF_LANG.WFF_nonempty.{u}))) ∧
    (((type_of% @ZF_LANG.reg_zfFormula_exists.{u}) ∧ (type_of% @ZF_LANG.th5.{u})) ∧
    ((type_of% @ZF_LANG.th6.{u}) ∧ (type_of% @ZF_LANG.th7.{u})))) ∧ (((type_of% @ZF_LANG.th8.{u}) ∧
    ((type_of% @ZF_LANG.th14.{u}) ∧ (type_of% @ZF_LANG.th29.{u}))) ∧ (((type_of% @ZF_LANG.th35.{u})
    ∧ (type_of% @ZF_LANG.th39.{u})) ∧ ((type_of% @ZF_LANG.th40.{u}) ∧
    (type_of% @ZF_LANG.th41.{u}))))) ∧ ((((type_of% @ZF_LANG.th43.{u}) ∧
    ((type_of% @ZF_LANG.th44.{u}) ∧ (type_of% @ZF_LANG.th45.{u}))) ∧ (((type_of% @ZF_LANG.th47.{u})
    ∧ (type_of% @ZF_LANG.th49.{u})) ∧ ((type_of% @ZF_LANG.th55.{u}) ∧
    (type_of% @ZF_LANG.th72.{u})))) ∧ (((type_of% @ZF_LANG.th85.{u}) ∧ ((type_of% @ZF_LANG.th86.{u})
    ∧ (type_of% @ZF_LANG.th87.{u}))) ∧ (((type_of% @ZF_LANG.th88.{u}) ∧
    (type_of% @ZF_LANG.th89.{u})) ∧ ((type_of% @ZF_LANG.sch_ZFInd.{u}) ∧
    (type_of% @ZF_LANG.sch_ZFCompInd.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ZF_LANG.VAR_subset_NAT.{u} (And.intro
    @ZF_LANG.reg_VAR_nonempty.{u} @ZF_LANG.WFF_nonempty.{u})) (And.intro (And.intro
    @ZF_LANG.reg_zfFormula_exists.{u} @ZF_LANG.th5.{u}) (And.intro @ZF_LANG.th6.{u}
    @ZF_LANG.th7.{u}))) (And.intro (And.intro @ZF_LANG.th8.{u} (And.intro @ZF_LANG.th14.{u}
    @ZF_LANG.th29.{u})) (And.intro (And.intro @ZF_LANG.th35.{u} @ZF_LANG.th39.{u}) (And.intro
    @ZF_LANG.th40.{u} @ZF_LANG.th41.{u})))) (And.intro (And.intro (And.intro @ZF_LANG.th43.{u}
    (And.intro @ZF_LANG.th44.{u} @ZF_LANG.th45.{u})) (And.intro (And.intro @ZF_LANG.th47.{u}
    @ZF_LANG.th49.{u}) (And.intro @ZF_LANG.th55.{u} @ZF_LANG.th72.{u}))) (And.intro (And.intro
    @ZF_LANG.th85.{u} (And.intro @ZF_LANG.th86.{u} @ZF_LANG.th87.{u})) (And.intro (And.intro
    @ZF_LANG.th88.{u} @ZF_LANG.th89.{u}) (And.intro @ZF_LANG.sch_ZFInd.{u}
    @ZF_LANG.sch_ZFCompInd.{u})))))

/-- Conjunction of the 8 frontier theorems of ZF_MODEL. -/
theorem article_ZF_MODEL : ((((type_of% @ZF_MODEL.St_subset_VAL.{u}) ∧
    (type_of% @ZF_MODEL.th11.{u})) ∧ ((type_of% @ZF_MODEL.theAxiomOfExtensionality_isZFFormula.{u})
    ∧ (type_of% @ZF_MODEL.theAxiomOfPairs_isZFFormula.{u}))) ∧
    (((type_of% @ZF_MODEL.theAxiomOfUnions_isZFFormula.{u}) ∧
    (type_of% @ZF_MODEL.theAxiomOfInfinity_isZFFormula.{u})) ∧
    ((type_of% @ZF_MODEL.theAxiomOfPowerSets_isZFFormula.{u}) ∧
    (type_of% @ZF_MODEL.theAxiomOfSubstitutionFor_isZFFormula.{u})))) :=
  (And.intro (And.intro (And.intro @ZF_MODEL.St_subset_VAL.{u} @ZF_MODEL.th11.{u}) (And.intro
    @ZF_MODEL.theAxiomOfExtensionality_isZFFormula.{u} @ZF_MODEL.theAxiomOfPairs_isZFFormula.{u}))
    (And.intro (And.intro @ZF_MODEL.theAxiomOfUnions_isZFFormula.{u}
    @ZF_MODEL.theAxiomOfInfinity_isZFFormula.{u}) (And.intro
    @ZF_MODEL.theAxiomOfPowerSets_isZFFormula.{u}
    @ZF_MODEL.theAxiomOfSubstitutionFor_isZFFormula.{u})))

/-- Conjunction of the 12 frontier theorems of ZFMODEL1. -/
theorem article_ZFMODEL1 : ((((type_of% @ZFMODEL1.th12.{u}) ∧ ((type_of% @ZFMODEL1.th1.{u}) ∧
    (type_of% @ZFMODEL1.th3.{u}))) ∧ ((type_of% @ZFMODEL1.th5.{u}) ∧ ((type_of% @ZFMODEL1.th7.{u}) ∧
    (type_of% @ZFMODEL1.th9.{u})))) ∧ (((type_of% @ZFMODEL1.def1_uniq.{u}) ∧
    ((type_of% @ZFMODEL1.def2.{u}) ∧ (type_of% @ZFMODEL1.th14.{u}))) ∧
    ((type_of% @ZFMODEL1.th16.{u}) ∧ ((type_of% @ZFMODEL1.th17.{u}) ∧
    (type_of% @ZFMODEL1.th18.{u}))))) :=
  (And.intro (And.intro (And.intro @ZFMODEL1.th12.{u} (And.intro @ZFMODEL1.th1.{u}
    @ZFMODEL1.th3.{u})) (And.intro @ZFMODEL1.th5.{u} (And.intro @ZFMODEL1.th7.{u}
    @ZFMODEL1.th9.{u}))) (And.intro (And.intro @ZFMODEL1.def1_uniq.{u} (And.intro @ZFMODEL1.def2.{u}
    @ZFMODEL1.th14.{u})) (And.intro @ZFMODEL1.th16.{u} (And.intro @ZFMODEL1.th17.{u}
    @ZFMODEL1.th18.{u}))))

/-- Conjunction of the 110 frontier theorems of ZF_LANG1. -/
theorem article_ZF_LANG1 : (((((((type_of% @ZF_LANG1.th10.{u}) ∧ ((type_of% @ZF_LANG1.th11.{u}) ∧
    (type_of% @ZF_LANG1.th12.{u}))) ∧ ((type_of% @ZF_LANG1.th13.{u}) ∧
    ((type_of% @ZF_LANG1.th15.{u}) ∧ (type_of% @ZF_LANG1.th16.{u})))) ∧
    (((type_of% @ZF_LANG1.th18.{u}) ∧ ((type_of% @ZF_LANG1.th19.{u}) ∧
    (type_of% @ZF_LANG1.th20.{u}))) ∧ (((type_of% @ZF_LANG1.th21.{u}) ∧
    (type_of% @ZF_LANG1.th22.{u})) ∧ ((type_of% @ZF_LANG1.th23.{u}) ∧
    (type_of% @ZF_LANG1.th24.{u}))))) ∧ ((((type_of% @ZF_LANG1.th25.{u}) ∧
    ((type_of% @ZF_LANG1.th26.{u}) ∧ (type_of% @ZF_LANG1.th27.{u}))) ∧
    (((type_of% @ZF_LANG1.th28.{u}) ∧ (type_of% @ZF_LANG1.th29.{u})) ∧
    ((type_of% @ZF_LANG1.th36.{u}) ∧ (type_of% @ZF_LANG1.th38.{u})))) ∧
    (((type_of% @ZF_LANG1.th39.{u}) ∧ ((type_of% @ZF_LANG1.th41.{u}) ∧
    (type_of% @ZF_LANG1.th43.{u}))) ∧ (((type_of% @ZF_LANG1.th45.{u}) ∧
    (type_of% @ZF_LANG1.th50.{u})) ∧ ((type_of% @ZF_LANG1.th51.{u}) ∧
    (type_of% @ZF_LANG1.th52.{u})))))) ∧ (((((type_of% @ZF_LANG1.th53.{u}) ∧
    ((type_of% @ZF_LANG1.th54.{u}) ∧ (type_of% @ZF_LANG1.th56.{u}))) ∧
    (((type_of% @ZF_LANG1.th57.{u}) ∧ (type_of% @ZF_LANG1.th63.{u})) ∧
    ((type_of% @ZF_LANG1.th65.{u}) ∧ (type_of% @ZF_LANG1.th68.{u})))) ∧
    (((type_of% @ZF_LANG1.th70.{u}) ∧ ((type_of% @ZF_LANG1.th72.{u}) ∧
    (type_of% @ZF_LANG1.th74.{u}))) ∧ (((type_of% @ZF_LANG1.th76.{u}) ∧
    (type_of% @ZF_LANG1.th77.{u})) ∧ ((type_of% @ZF_LANG1.th82.{u}) ∧
    (type_of% @ZF_LANG1.th83.{u}))))) ∧ ((((type_of% @ZF_LANG1.th84.{u}) ∧
    ((type_of% @ZF_LANG1.th85.{u}) ∧ (type_of% @ZF_LANG1.th86.{u}))) ∧
    (((type_of% @ZF_LANG1.th87.{u}) ∧ (type_of% @ZF_LANG1.th88.{u})) ∧
    ((type_of% @ZF_LANG1.th89.{u}) ∧ (type_of% @ZF_LANG1.th90.{u})))) ∧
    (((type_of% @ZF_LANG1.th91.{u}) ∧ ((type_of% @ZF_LANG1.th92.{u}) ∧
    (type_of% @ZF_LANG1.th97.{u}))) ∧ (((type_of% @ZF_LANG1.th98.{u}) ∧
    (type_of% @ZF_LANG1.th99.{u})) ∧ ((type_of% @ZF_LANG1.th100.{u}) ∧
    (type_of% @ZF_LANG1.th101.{u}))))))) ∧ ((((((type_of% @ZF_LANG1.th104.{u}) ∧
    ((type_of% @ZF_LANG1.th105.{u}) ∧ (type_of% @ZF_LANG1.th106.{u}))) ∧
    ((type_of% @ZF_LANG1.th107.{u}) ∧ ((type_of% @ZF_LANG1.th108.{u}) ∧
    (type_of% @ZF_LANG1.th109.{u})))) ∧ (((type_of% @ZF_LANG1.th110.{u}) ∧
    ((type_of% @ZF_LANG1.th111.{u}) ∧ (type_of% @ZF_LANG1.th113.{u}))) ∧
    (((type_of% @ZF_LANG1.th114.{u}) ∧ (type_of% @ZF_LANG1.th115.{u})) ∧
    ((type_of% @ZF_LANG1.th116.{u}) ∧ (type_of% @ZF_LANG1.th117.{u}))))) ∧
    ((((type_of% @ZF_LANG1.th118.{u}) ∧ ((type_of% @ZF_LANG1.th119.{u}) ∧
    (type_of% @ZF_LANG1.th120.{u}))) ∧ (((type_of% @ZF_LANG1.th122.{u}) ∧
    (type_of% @ZF_LANG1.th123.{u})) ∧ ((type_of% @ZF_LANG1.th124.{u}) ∧
    (type_of% @ZF_LANG1.th125.{u})))) ∧ (((type_of% @ZF_LANG1.th129.{u}) ∧
    ((type_of% @ZF_LANG1.th131.{u}) ∧ (type_of% @ZF_LANG1.th132.{u}))) ∧
    (((type_of% @ZF_LANG1.th133.{u}) ∧ (type_of% @ZF_LANG1.th134.{u})) ∧
    ((type_of% @ZF_LANG1.th137.{u}) ∧ (type_of% @ZF_LANG1.th143.{u})))))) ∧
    (((((type_of% @ZF_LANG1.th145.{u}) ∧ ((type_of% @ZF_LANG1.th149.{u}) ∧
    (type_of% @ZF_LANG1.th150.{u}))) ∧ (((type_of% @ZF_LANG1.th151.{u}) ∧
    (type_of% @ZF_LANG1.redef_variablesIn.{u})) ∧ ((type_of% @ZF_LANG1.th152.{u}) ∧
    (type_of% @ZF_LANG1.th154.{u})))) ∧ (((type_of% @ZF_LANG1.th156.{u}) ∧
    ((type_of% @ZF_LANG1.th158.{u}) ∧ (type_of% @ZF_LANG1.th159.{u}))) ∧
    (((type_of% @ZF_LANG1.th160.{u}) ∧ (type_of% @ZF_LANG1.th166.{u})) ∧
    ((type_of% @ZF_LANG1.th167.{u}) ∧ (type_of% @ZF_LANG1.th171.{u}))))) ∧
    ((((type_of% @ZF_LANG1.th172.{u}) ∧ ((type_of% @ZF_LANG1.th173.{u}) ∧
    (type_of% @ZF_LANG1.th174.{u}))) ∧ (((type_of% @ZF_LANG1.th175.{u}) ∧
    (type_of% @ZF_LANG1.th176.{u})) ∧ ((type_of% @ZF_LANG1.th177.{u}) ∧
    (type_of% @ZF_LANG1.th178.{u})))) ∧ (((type_of% @ZF_LANG1.th179.{u}) ∧
    ((type_of% @ZF_LANG1.th180.{u}) ∧ (type_of% @ZF_LANG1.th181.{u}))) ∧
    (((type_of% @ZF_LANG1.th183.{u}) ∧ (type_of% @ZF_LANG1.th185.{u})) ∧
    ((type_of% @ZF_LANG1.th186.{u}) ∧ (type_of% @ZF_LANG1.th187.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @ZF_LANG1.th10.{u} (And.intro
    @ZF_LANG1.th11.{u} @ZF_LANG1.th12.{u})) (And.intro @ZF_LANG1.th13.{u} (And.intro
    @ZF_LANG1.th15.{u} @ZF_LANG1.th16.{u}))) (And.intro (And.intro @ZF_LANG1.th18.{u} (And.intro
    @ZF_LANG1.th19.{u} @ZF_LANG1.th20.{u})) (And.intro (And.intro @ZF_LANG1.th21.{u}
    @ZF_LANG1.th22.{u}) (And.intro @ZF_LANG1.th23.{u} @ZF_LANG1.th24.{u})))) (And.intro (And.intro
    (And.intro @ZF_LANG1.th25.{u} (And.intro @ZF_LANG1.th26.{u} @ZF_LANG1.th27.{u})) (And.intro
    (And.intro @ZF_LANG1.th28.{u} @ZF_LANG1.th29.{u}) (And.intro @ZF_LANG1.th36.{u}
    @ZF_LANG1.th38.{u}))) (And.intro (And.intro @ZF_LANG1.th39.{u} (And.intro @ZF_LANG1.th41.{u}
    @ZF_LANG1.th43.{u})) (And.intro (And.intro @ZF_LANG1.th45.{u} @ZF_LANG1.th50.{u}) (And.intro
    @ZF_LANG1.th51.{u} @ZF_LANG1.th52.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @ZF_LANG1.th53.{u} (And.intro @ZF_LANG1.th54.{u} @ZF_LANG1.th56.{u})) (And.intro (And.intro
    @ZF_LANG1.th57.{u} @ZF_LANG1.th63.{u}) (And.intro @ZF_LANG1.th65.{u} @ZF_LANG1.th68.{u})))
    (And.intro (And.intro @ZF_LANG1.th70.{u} (And.intro @ZF_LANG1.th72.{u} @ZF_LANG1.th74.{u}))
    (And.intro (And.intro @ZF_LANG1.th76.{u} @ZF_LANG1.th77.{u}) (And.intro @ZF_LANG1.th82.{u}
    @ZF_LANG1.th83.{u})))) (And.intro (And.intro (And.intro @ZF_LANG1.th84.{u} (And.intro
    @ZF_LANG1.th85.{u} @ZF_LANG1.th86.{u})) (And.intro (And.intro @ZF_LANG1.th87.{u}
    @ZF_LANG1.th88.{u}) (And.intro @ZF_LANG1.th89.{u} @ZF_LANG1.th90.{u}))) (And.intro (And.intro
    @ZF_LANG1.th91.{u} (And.intro @ZF_LANG1.th92.{u} @ZF_LANG1.th97.{u})) (And.intro (And.intro
    @ZF_LANG1.th98.{u} @ZF_LANG1.th99.{u}) (And.intro @ZF_LANG1.th100.{u} @ZF_LANG1.th101.{u}))))))
    (And.intro (And.intro (And.intro (And.intro (And.intro @ZF_LANG1.th104.{u} (And.intro
    @ZF_LANG1.th105.{u} @ZF_LANG1.th106.{u})) (And.intro @ZF_LANG1.th107.{u} (And.intro
    @ZF_LANG1.th108.{u} @ZF_LANG1.th109.{u}))) (And.intro (And.intro @ZF_LANG1.th110.{u} (And.intro
    @ZF_LANG1.th111.{u} @ZF_LANG1.th113.{u})) (And.intro (And.intro @ZF_LANG1.th114.{u}
    @ZF_LANG1.th115.{u}) (And.intro @ZF_LANG1.th116.{u} @ZF_LANG1.th117.{u})))) (And.intro
    (And.intro (And.intro @ZF_LANG1.th118.{u} (And.intro @ZF_LANG1.th119.{u} @ZF_LANG1.th120.{u}))
    (And.intro (And.intro @ZF_LANG1.th122.{u} @ZF_LANG1.th123.{u}) (And.intro @ZF_LANG1.th124.{u}
    @ZF_LANG1.th125.{u}))) (And.intro (And.intro @ZF_LANG1.th129.{u} (And.intro @ZF_LANG1.th131.{u}
    @ZF_LANG1.th132.{u})) (And.intro (And.intro @ZF_LANG1.th133.{u} @ZF_LANG1.th134.{u}) (And.intro
    @ZF_LANG1.th137.{u} @ZF_LANG1.th143.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @ZF_LANG1.th145.{u} (And.intro @ZF_LANG1.th149.{u} @ZF_LANG1.th150.{u})) (And.intro (And.intro
    @ZF_LANG1.th151.{u} @ZF_LANG1.redef_variablesIn.{u}) (And.intro @ZF_LANG1.th152.{u}
    @ZF_LANG1.th154.{u}))) (And.intro (And.intro @ZF_LANG1.th156.{u} (And.intro @ZF_LANG1.th158.{u}
    @ZF_LANG1.th159.{u})) (And.intro (And.intro @ZF_LANG1.th160.{u} @ZF_LANG1.th166.{u}) (And.intro
    @ZF_LANG1.th167.{u} @ZF_LANG1.th171.{u})))) (And.intro (And.intro (And.intro @ZF_LANG1.th172.{u}
    (And.intro @ZF_LANG1.th173.{u} @ZF_LANG1.th174.{u})) (And.intro (And.intro @ZF_LANG1.th175.{u}
    @ZF_LANG1.th176.{u}) (And.intro @ZF_LANG1.th177.{u} @ZF_LANG1.th178.{u}))) (And.intro (And.intro
    @ZF_LANG1.th179.{u} (And.intro @ZF_LANG1.th180.{u} @ZF_LANG1.th181.{u})) (And.intro (And.intro
    @ZF_LANG1.th183.{u} @ZF_LANG1.th185.{u}) (And.intro @ZF_LANG1.th186.{u}
    @ZF_LANG1.th187.{u})))))))

/-- Conjunction of the 6 frontier theorems of ZF_REFLE. -/
theorem article_ZF_REFLE : (((type_of% @ZF_REFLE.th7.{u}) ∧ ((type_of% @ZF_REFLE.th10.{u}) ∧
    (type_of% @ZF_REFLE.th12.{u}))) ∧ ((type_of% @ZF_REFLE.exists_DOMAINSequence.{u}) ∧
    ((type_of% @ZF_REFLE.th20.{u}) ∧ (type_of% @ZF_REFLE.th21.{u})))) :=
  (And.intro (And.intro @ZF_REFLE.th7.{u} (And.intro @ZF_REFLE.th10.{u} @ZF_REFLE.th12.{u}))
    (And.intro @ZF_REFLE.exists_DOMAINSequence.{u} (And.intro @ZF_REFLE.th20.{u}
    @ZF_REFLE.th21.{u})))

/-- Conjunction of the 17 frontier theorems of QC_LANG1. -/
theorem article_QC_LANG1 : (((((type_of% @QC_LANG1.th1.{u}) ∧ (type_of% @QC_LANG1.th2.{u})) ∧
    ((type_of% @QC_LANG1.exists_QCAlphabet.{u}) ∧ (type_of% @QC_LANG1.fixedQCVariables_subset.{u})))
    ∧ (((type_of% @QC_LANG1.freeQCVariables_subset.{u}) ∧
    (type_of% @QC_LANG1.fixedQCVariables_nonempty.{u})) ∧
    ((type_of% @QC_LANG1.freeQCVariables_nonempty.{u}) ∧
    (type_of% @QC_LANG1.QCPredSymbols_nonempty.{u})))) ∧ ((((type_of% @QC_LANG1.th5.{u}) ∧
    (type_of% @QC_LANG1.karyQCPredSymbols_nonempty.{u})) ∧
    ((type_of% @QC_LANG1.exists_QCVariableList.{u}) ∧ (type_of% @QC_LANG1.def12_mem.{u}))) ∧
    (((type_of% @QC_LANG1.th8.{u}) ∧ (type_of% @QC_LANG1.th25.{u})) ∧ ((type_of% @QC_LANG1.th26.{u})
    ∧ ((type_of% @QC_LANG1.def35_uniq.{u}) ∧ (type_of% @QC_LANG1.def41.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @QC_LANG1.th1.{u} @QC_LANG1.th2.{u}) (And.intro
    @QC_LANG1.exists_QCAlphabet.{u} @QC_LANG1.fixedQCVariables_subset.{u})) (And.intro (And.intro
    @QC_LANG1.freeQCVariables_subset.{u} @QC_LANG1.fixedQCVariables_nonempty.{u}) (And.intro
    @QC_LANG1.freeQCVariables_nonempty.{u} @QC_LANG1.QCPredSymbols_nonempty.{u}))) (And.intro
    (And.intro (And.intro @QC_LANG1.th5.{u} @QC_LANG1.karyQCPredSymbols_nonempty.{u}) (And.intro
    @QC_LANG1.exists_QCVariableList.{u} @QC_LANG1.def12_mem.{u})) (And.intro (And.intro
    @QC_LANG1.th8.{u} @QC_LANG1.th25.{u}) (And.intro @QC_LANG1.th26.{u} (And.intro
    @QC_LANG1.def35_uniq.{u} @QC_LANG1.def41.{u})))))

/-- Conjunction of the 49 frontier theorems of QC_LANG2. -/
theorem article_QC_LANG2 : ((((((type_of% @QC_LANG2.th3.{u}) ∧ ((type_of% @QC_LANG2.th6.{u}) ∧
    (type_of% @QC_LANG2.iffForm_mem.{u}))) ∧ ((type_of% @QC_LANG2.th8.{u}) ∧
    ((type_of% @QC_LANG2.th9.{u}) ∧ (type_of% @QC_LANG2.th10.{u})))) ∧
    (((type_of% @QC_LANG2.th12.{u}) ∧ ((type_of% @QC_LANG2.th14.{u}) ∧
    (type_of% @QC_LANG2.th16.{u}))) ∧ ((type_of% @QC_LANG2.th18.{u}) ∧
    ((type_of% @QC_LANG2.th19.{u}) ∧ (type_of% @QC_LANG2.allForm3_mem.{u}))))) ∧
    ((((type_of% @QC_LANG2.exForm3_mem.{u}) ∧ ((type_of% @QC_LANG2.th20.{u}) ∧
    (type_of% @QC_LANG2.th21.{u}))) ∧ ((type_of% @QC_LANG2.th22.{u}) ∧
    ((type_of% @QC_LANG2.th23.{u}) ∧ (type_of% @QC_LANG2.th24.{u})))) ∧
    (((type_of% @QC_LANG2.th25.{u}) ∧ ((type_of% @QC_LANG2.th26.{u}) ∧
    (type_of% @QC_LANG2.th27.{u}))) ∧ ((type_of% @QC_LANG2.th28.{u}) ∧
    ((type_of% @QC_LANG2.th33.{u}) ∧ (type_of% @QC_LANG2.th34.{u})))))) ∧
    (((((type_of% @QC_LANG2.th35.{u}) ∧ ((type_of% @QC_LANG2.th36.{u}) ∧
    (type_of% @QC_LANG2.th37.{u}))) ∧ ((type_of% @QC_LANG2.th38.{u}) ∧
    ((type_of% @QC_LANG2.th39.{u}) ∧ (type_of% @QC_LANG2.th40.{u})))) ∧
    (((type_of% @QC_LANG2.th47.{u}) ∧ ((type_of% @QC_LANG2.th60.{u}) ∧
    (type_of% @QC_LANG2.th67.{u}))) ∧ ((type_of% @QC_LANG2.th70.{u}) ∧
    ((type_of% @QC_LANG2.th72.{u}) ∧ (type_of% @QC_LANG2.th74.{u}))))) ∧
    ((((type_of% @QC_LANG2.th75.{u}) ∧ ((type_of% @QC_LANG2.th76.{u}) ∧
    (type_of% @QC_LANG2.th77.{u}))) ∧ ((type_of% @QC_LANG2.th78.{u}) ∧
    ((type_of% @QC_LANG2.th84.{u}) ∧ (type_of% @QC_LANG2.th87.{u})))) ∧
    (((type_of% @QC_LANG2.th92.{u}) ∧ ((type_of% @QC_LANG2.th93.{u}) ∧
    (type_of% @QC_LANG2.th94.{u}))) ∧ (((type_of% @QC_LANG2.th95.{u}) ∧
    (type_of% @QC_LANG2.th96.{u})) ∧ ((type_of% @QC_LANG2.th97.{u}) ∧
    (type_of% @QC_LANG2.th98.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @QC_LANG2.th3.{u} (And.intro
    @QC_LANG2.th6.{u} @QC_LANG2.iffForm_mem.{u})) (And.intro @QC_LANG2.th8.{u} (And.intro
    @QC_LANG2.th9.{u} @QC_LANG2.th10.{u}))) (And.intro (And.intro @QC_LANG2.th12.{u} (And.intro
    @QC_LANG2.th14.{u} @QC_LANG2.th16.{u})) (And.intro @QC_LANG2.th18.{u} (And.intro
    @QC_LANG2.th19.{u} @QC_LANG2.allForm3_mem.{u})))) (And.intro (And.intro (And.intro
    @QC_LANG2.exForm3_mem.{u} (And.intro @QC_LANG2.th20.{u} @QC_LANG2.th21.{u})) (And.intro
    @QC_LANG2.th22.{u} (And.intro @QC_LANG2.th23.{u} @QC_LANG2.th24.{u}))) (And.intro (And.intro
    @QC_LANG2.th25.{u} (And.intro @QC_LANG2.th26.{u} @QC_LANG2.th27.{u})) (And.intro
    @QC_LANG2.th28.{u} (And.intro @QC_LANG2.th33.{u} @QC_LANG2.th34.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @QC_LANG2.th35.{u} (And.intro @QC_LANG2.th36.{u} @QC_LANG2.th37.{u}))
    (And.intro @QC_LANG2.th38.{u} (And.intro @QC_LANG2.th39.{u} @QC_LANG2.th40.{u}))) (And.intro
    (And.intro @QC_LANG2.th47.{u} (And.intro @QC_LANG2.th60.{u} @QC_LANG2.th67.{u})) (And.intro
    @QC_LANG2.th70.{u} (And.intro @QC_LANG2.th72.{u} @QC_LANG2.th74.{u})))) (And.intro (And.intro
    (And.intro @QC_LANG2.th75.{u} (And.intro @QC_LANG2.th76.{u} @QC_LANG2.th77.{u})) (And.intro
    @QC_LANG2.th78.{u} (And.intro @QC_LANG2.th84.{u} @QC_LANG2.th87.{u}))) (And.intro (And.intro
    @QC_LANG2.th92.{u} (And.intro @QC_LANG2.th93.{u} @QC_LANG2.th94.{u})) (And.intro (And.intro
    @QC_LANG2.th95.{u} @QC_LANG2.th96.{u}) (And.intro @QC_LANG2.th97.{u} @QC_LANG2.th98.{u}))))))

/-- Conjunction of the 29 frontier theorems of QC_LANG3. -/
theorem article_QC_LANG3 : (((((type_of% @QC_LANG3.sch_QCDResult9VERUM.{u}) ∧
    ((type_of% @QC_LANG3.sch_QCDResult9atomic.{u}) ∧
    (type_of% @QC_LANG3.sch_QCDResult9negative.{u}))) ∧
    (((type_of% @QC_LANG3.sch_QCDResult9conjunctive.{u}) ∧
    (type_of% @QC_LANG3.sch_QCDResult9universal.{u})) ∧ ((type_of% @QC_LANG3.th1.{u}) ∧
    (type_of% @QC_LANG3.th2.{u})))) ∧ (((type_of% @QC_LANG3.th20.{u}) ∧
    ((type_of% @QC_LANG3.th21.{u}) ∧ (type_of% @QC_LANG3.th22.{u}))) ∧
    (((type_of% @QC_LANG3.th24.{u}) ∧ (type_of% @QC_LANG3.th25.{u})) ∧
    ((type_of% @QC_LANG3.th26.{u}) ∧ (type_of% @QC_LANG3.th27.{u}))))) ∧
    ((((type_of% @QC_LANG3.th29.{u}) ∧ ((type_of% @QC_LANG3.th31.{u}) ∧
    (type_of% @QC_LANG3.th51.{u}))) ∧ (((type_of% @QC_LANG3.Free_subset.{u}) ∧
    (type_of% @QC_LANG3.th56.{u})) ∧ ((type_of% @QC_LANG3.th59.{u}) ∧
    (type_of% @QC_LANG3.th60.{u})))) ∧ ((((type_of% @QC_LANG3.th61.{u}) ∧
    (type_of% @QC_LANG3.th62.{u})) ∧ ((type_of% @QC_LANG3.Fixed_subset.{u}) ∧
    (type_of% @QC_LANG3.th66.{u}))) ∧ (((type_of% @QC_LANG3.th69.{u}) ∧
    (type_of% @QC_LANG3.th70.{u})) ∧ ((type_of% @QC_LANG3.th71.{u}) ∧
    (type_of% @QC_LANG3.th72.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @QC_LANG3.sch_QCDResult9VERUM.{u} (And.intro
    @QC_LANG3.sch_QCDResult9atomic.{u} @QC_LANG3.sch_QCDResult9negative.{u})) (And.intro (And.intro
    @QC_LANG3.sch_QCDResult9conjunctive.{u} @QC_LANG3.sch_QCDResult9universal.{u}) (And.intro
    @QC_LANG3.th1.{u} @QC_LANG3.th2.{u}))) (And.intro (And.intro @QC_LANG3.th20.{u} (And.intro
    @QC_LANG3.th21.{u} @QC_LANG3.th22.{u})) (And.intro (And.intro @QC_LANG3.th24.{u}
    @QC_LANG3.th25.{u}) (And.intro @QC_LANG3.th26.{u} @QC_LANG3.th27.{u})))) (And.intro (And.intro
    (And.intro @QC_LANG3.th29.{u} (And.intro @QC_LANG3.th31.{u} @QC_LANG3.th51.{u})) (And.intro
    (And.intro @QC_LANG3.Free_subset.{u} @QC_LANG3.th56.{u}) (And.intro @QC_LANG3.th59.{u}
    @QC_LANG3.th60.{u}))) (And.intro (And.intro (And.intro @QC_LANG3.th61.{u} @QC_LANG3.th62.{u})
    (And.intro @QC_LANG3.Fixed_subset.{u} @QC_LANG3.th66.{u})) (And.intro (And.intro
    @QC_LANG3.th69.{u} @QC_LANG3.th70.{u}) (And.intro @QC_LANG3.th71.{u} @QC_LANG3.th72.{u})))))

/-- Conjunction of the 15 frontier theorems of CQC_LANG. -/
theorem article_CQC_LANG : ((((type_of% @CQC_LANG.exists_CQCVariableList.{u}) ∧
    ((type_of% @CQC_LANG.th11.{u}) ∧ (type_of% @CQC_LANG.th12.{u}))) ∧
    (((type_of% @CQC_LANG.th14.{u}) ∧ (type_of% @CQC_LANG.sch_CQCDefVERUM.{u})) ∧
    ((type_of% @CQC_LANG.sch_CQCDefatomic.{u}) ∧ (type_of% @CQC_LANG.sch_CQCDefnegative.{u})))) ∧
    ((((type_of% @CQC_LANG.sch_QCDefconjunctive.{u}) ∧ (type_of% @CQC_LANG.sch_QCDefuniversal.{u}))
    ∧ ((type_of% @CQC_LANG.th28.{u}) ∧ (type_of% @CQC_LANG.th29.{u}))) ∧
    (((type_of% @CQC_LANG.th30.{u}) ∧ (type_of% @CQC_LANG.th31.{u})) ∧
    ((type_of% @CQC_LANG.th32.{u}) ∧ (type_of% @CQC_LANG.th33.{u}))))) :=
  (And.intro (And.intro (And.intro @CQC_LANG.exists_CQCVariableList.{u} (And.intro
    @CQC_LANG.th11.{u} @CQC_LANG.th12.{u})) (And.intro (And.intro @CQC_LANG.th14.{u}
    @CQC_LANG.sch_CQCDefVERUM.{u}) (And.intro @CQC_LANG.sch_CQCDefatomic.{u}
    @CQC_LANG.sch_CQCDefnegative.{u}))) (And.intro (And.intro (And.intro
    @CQC_LANG.sch_QCDefconjunctive.{u} @CQC_LANG.sch_QCDefuniversal.{u}) (And.intro
    @CQC_LANG.th28.{u} @CQC_LANG.th29.{u})) (And.intro (And.intro @CQC_LANG.th30.{u}
    @CQC_LANG.th31.{u}) (And.intro @CQC_LANG.th32.{u} @CQC_LANG.th33.{u}))))

/-- Conjunction of the 34 frontier theorems of CQC_THE1. -/
theorem article_CQC_THE1 : ((((((type_of% @CQC_THE1.th3.{u}) ∧ (type_of% @CQC_THE1.th5.{u})) ∧
    ((type_of% @CQC_THE1.CQCWFF_isBeingATheory.{u}) ∧ (type_of% @CQC_THE1.th18.{u}))) ∧
    (((type_of% @CQC_THE1.th19.{u}) ∧ (type_of% @CQC_THE1.th20.{u})) ∧
    ((type_of% @CQC_THE1.ProofStepKinds_nonempty.{u}) ∧ (type_of% @CQC_THE1.th24.{u})))) ∧
    ((((type_of% @CQC_THE1.th26.{u}) ∧ (type_of% @CQC_THE1.th30.{u})) ∧
    ((type_of% @CQC_THE1.Effect_mem_CQCWFF.{u}) ∧ (type_of% @CQC_THE1.th37.{u}))) ∧
    (((type_of% @CQC_THE1.TAUT_subset.{u}) ∧ (type_of% @CQC_THE1.th40.{u})) ∧
    ((type_of% @CQC_THE1.th49.{u}) ∧ ((type_of% @CQC_THE1.th50.{u}) ∧
    (type_of% @CQC_THE1.th51.{u})))))) ∧ (((((type_of% @CQC_THE1.th52.{u}) ∧
    (type_of% @CQC_THE1.th53.{u})) ∧ ((type_of% @CQC_THE1.th54.{u}) ∧
    (type_of% @CQC_THE1.th55.{u}))) ∧ (((type_of% @CQC_THE1.th56.{u}) ∧
    (type_of% @CQC_THE1.th57.{u})) ∧ ((type_of% @CQC_THE1.isValid_iff_mem_TAUT.{u}) ∧
    (type_of% @CQC_THE1.th59.{u})))) ∧ ((((type_of% @CQC_THE1.th60.{u}) ∧
    (type_of% @CQC_THE1.th61.{u})) ∧ ((type_of% @CQC_THE1.th62.{u}) ∧
    (type_of% @CQC_THE1.th63.{u}))) ∧ (((type_of% @CQC_THE1.th64.{u}) ∧
    (type_of% @CQC_THE1.th65.{u})) ∧ ((type_of% @CQC_THE1.th66.{u}) ∧ ((type_of% @CQC_THE1.th67.{u})
    ∧ (type_of% @CQC_THE1.th68.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CQC_THE1.th3.{u} @CQC_THE1.th5.{u})
    (And.intro @CQC_THE1.CQCWFF_isBeingATheory.{u} @CQC_THE1.th18.{u})) (And.intro (And.intro
    @CQC_THE1.th19.{u} @CQC_THE1.th20.{u}) (And.intro @CQC_THE1.ProofStepKinds_nonempty.{u}
    @CQC_THE1.th24.{u}))) (And.intro (And.intro (And.intro @CQC_THE1.th26.{u} @CQC_THE1.th30.{u})
    (And.intro @CQC_THE1.Effect_mem_CQCWFF.{u} @CQC_THE1.th37.{u})) (And.intro (And.intro
    @CQC_THE1.TAUT_subset.{u} @CQC_THE1.th40.{u}) (And.intro @CQC_THE1.th49.{u} (And.intro
    @CQC_THE1.th50.{u} @CQC_THE1.th51.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @CQC_THE1.th52.{u} @CQC_THE1.th53.{u}) (And.intro @CQC_THE1.th54.{u} @CQC_THE1.th55.{u}))
    (And.intro (And.intro @CQC_THE1.th56.{u} @CQC_THE1.th57.{u}) (And.intro
    @CQC_THE1.isValid_iff_mem_TAUT.{u} @CQC_THE1.th59.{u}))) (And.intro (And.intro (And.intro
    @CQC_THE1.th60.{u} @CQC_THE1.th61.{u}) (And.intro @CQC_THE1.th62.{u} @CQC_THE1.th63.{u}))
    (And.intro (And.intro @CQC_THE1.th64.{u} @CQC_THE1.th65.{u}) (And.intro @CQC_THE1.th66.{u}
    (And.intro @CQC_THE1.th67.{u} @CQC_THE1.th68.{u}))))))

/-- Conjunction of the 18 frontier theorems of VALUAT_1. -/
theorem article_VALUAT_1 : (((((type_of% @VALUAT_1.ValuationsIn_isFunctionDomain.{u}) ∧
    (type_of% @VALUAT_1.FOR_ALL_unique.{u})) ∧ ((type_of% @VALUAT_1.exists_interpretation.{u}) ∧
    (type_of% @VALUAT_1.th7.{u}))) ∧ (((type_of% @VALUAT_1.th8.{u}) ∧ (type_of% @VALUAT_1.th15.{u}))
    ∧ ((type_of% @VALUAT_1.th16.{u}) ∧ ((type_of% @VALUAT_1.th21.{u}) ∧
    (type_of% @VALUAT_1.th22.{u}))))) ∧ ((((type_of% @VALUAT_1.th39.{u}) ∧
    (type_of% @VALUAT_1.th40.{u})) ∧ ((type_of% @VALUAT_1.th41.{u}) ∧
    (type_of% @VALUAT_1.th42.{u}))) ∧ (((type_of% @VALUAT_1.th43.{u}) ∧
    (type_of% @VALUAT_1.th44.{u})) ∧ ((type_of% @VALUAT_1.th45.{u}) ∧ ((type_of% @VALUAT_1.th46.{u})
    ∧ (type_of% @VALUAT_1.th47.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @VALUAT_1.ValuationsIn_isFunctionDomain.{u}
    @VALUAT_1.FOR_ALL_unique.{u}) (And.intro @VALUAT_1.exists_interpretation.{u} @VALUAT_1.th7.{u}))
    (And.intro (And.intro @VALUAT_1.th8.{u} @VALUAT_1.th15.{u}) (And.intro @VALUAT_1.th16.{u}
    (And.intro @VALUAT_1.th21.{u} @VALUAT_1.th22.{u})))) (And.intro (And.intro (And.intro
    @VALUAT_1.th39.{u} @VALUAT_1.th40.{u}) (And.intro @VALUAT_1.th41.{u} @VALUAT_1.th42.{u}))
    (And.intro (And.intro @VALUAT_1.th43.{u} @VALUAT_1.th44.{u}) (And.intro @VALUAT_1.th45.{u}
    (And.intro @VALUAT_1.th46.{u} @VALUAT_1.th47.{u})))))

/-- Conjunction of the 10 frontier theorems of ZF_FUND1. -/
theorem article_ZF_FUND1 : ((((type_of% @ZF_FUND1.exists_rel_elem_of_universe.{u}) ∧
    (type_of% @ZF_FUND1.comp_mem_universe.{u})) ∧ ((type_of% @ZF_FUND1.decode_isFunctionOf.{u}) ∧
    ((type_of% @ZF_FUND1.varCode_isNat.{u}) ∧ (type_of% @ZF_FUND1.th1.{u})))) ∧
    (((type_of% @ZF_FUND1.th16.{u}) ∧ (type_of% @ZF_FUND1.th28.{u})) ∧
    ((type_of% @ZF_FUND1.th30.{u}) ∧ ((type_of% @ZF_FUND1.th29.{u}) ∧
    (type_of% @ZF_FUND1.th22.{u}))))) :=
  (And.intro (And.intro (And.intro @ZF_FUND1.exists_rel_elem_of_universe.{u}
    @ZF_FUND1.comp_mem_universe.{u}) (And.intro @ZF_FUND1.decode_isFunctionOf.{u} (And.intro
    @ZF_FUND1.varCode_isNat.{u} @ZF_FUND1.th1.{u}))) (And.intro (And.intro @ZF_FUND1.th16.{u}
    @ZF_FUND1.th28.{u}) (And.intro @ZF_FUND1.th30.{u} (And.intro @ZF_FUND1.th29.{u}
    @ZF_FUND1.th22.{u}))))

/-- Conjunction of the 25 frontier theorems of CQC_SIM1. -/
theorem article_CQC_SIM1 : (((((type_of% @CQC_SIM1.def1_uniq.{u}) ∧ ((type_of% @CQC_SIM1.th1.{u}) ∧
    (type_of% @CQC_SIM1.sch_CQCF2FUniq.{u}))) ∧ ((type_of% @CQC_SIM1.th13.{u}) ∧
    ((type_of% @CQC_SIM1.def6.{u}) ∧ (type_of% @CQC_SIM1.th14.{u})))) ∧
    (((type_of% @CQC_SIM1.th15.{u}) ∧ ((type_of% @CQC_SIM1.th16.{u}) ∧
    (type_of% @CQC_SIM1.th17.{u}))) ∧ ((type_of% @CQC_SIM1.th18.{u}) ∧
    ((type_of% @CQC_SIM1.th24.{u}) ∧ (type_of% @CQC_SIM1.SepVar_mem.{u}))))) ∧
    ((((type_of% @CQC_SIM1.th25.{u}) ∧ ((type_of% @CQC_SIM1.sch_CQCInd.{u}) ∧
    (type_of% @CQC_SIM1.th27.{u}))) ∧ ((type_of% @CQC_SIM1.th29.{u}) ∧
    ((type_of% @CQC_SIM1.th34.{u}) ∧ (type_of% @CQC_SIM1.th35.{u})))) ∧
    (((type_of% @CQC_SIM1.th36.{u}) ∧ ((type_of% @CQC_SIM1.th37.{u}) ∧
    (type_of% @CQC_SIM1.th40.{u}))) ∧ (((type_of% @CQC_SIM1.th45.{u}) ∧
    (type_of% @CQC_SIM1.areSimilar_refl.{u})) ∧ ((type_of% @CQC_SIM1.areSimilar_symm.{u}) ∧
    (type_of% @CQC_SIM1.th46.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @CQC_SIM1.def1_uniq.{u} (And.intro @CQC_SIM1.th1.{u}
    @CQC_SIM1.sch_CQCF2FUniq.{u})) (And.intro @CQC_SIM1.th13.{u} (And.intro @CQC_SIM1.def6.{u}
    @CQC_SIM1.th14.{u}))) (And.intro (And.intro @CQC_SIM1.th15.{u} (And.intro @CQC_SIM1.th16.{u}
    @CQC_SIM1.th17.{u})) (And.intro @CQC_SIM1.th18.{u} (And.intro @CQC_SIM1.th24.{u}
    @CQC_SIM1.SepVar_mem.{u})))) (And.intro (And.intro (And.intro @CQC_SIM1.th25.{u} (And.intro
    @CQC_SIM1.sch_CQCInd.{u} @CQC_SIM1.th27.{u})) (And.intro @CQC_SIM1.th29.{u} (And.intro
    @CQC_SIM1.th34.{u} @CQC_SIM1.th35.{u}))) (And.intro (And.intro @CQC_SIM1.th36.{u} (And.intro
    @CQC_SIM1.th37.{u} @CQC_SIM1.th40.{u})) (And.intro (And.intro @CQC_SIM1.th45.{u}
    @CQC_SIM1.areSimilar_refl.{u}) (And.intro @CQC_SIM1.areSimilar_symm.{u} @CQC_SIM1.th46.{u})))))

/-- Conjunction of the 56 frontier theorems of STRUCT_0. -/
theorem article_STRUCT_0 : ((((((type_of% @STRUCT_0.exists_empty_OneSorted.{u}) ∧
    ((type_of% @STRUCT_0.exists_nonEmpty_OneSorted.{u}) ∧
    (type_of% @STRUCT_0.carrier_empty_of_isEmpty.{u}))) ∧
    (((type_of% @STRUCT_0.carrier_nonEmpty_of_isNonEmpty.{u}) ∧
    (type_of% @STRUCT_0.emptySubset_isSubset.{u})) ∧ ((type_of% @STRUCT_0.emptySubset_empty.{u}) ∧
    (type_of% @STRUCT_0.wholeSubset_empty.{u})))) ∧ (((type_of% @STRUCT_0.wholeSubset_nonEmpty.{u})
    ∧ ((type_of% @STRUCT_0.exists_nonEmpty_subset.{u}) ∧
    (type_of% @STRUCT_0.idStruct_isFunction.{u}))) ∧
    (((type_of% @STRUCT_0.exists_nonEmpty_ZeroStr.{u}) ∧
    (type_of% @STRUCT_0.exists_trivial_nonEmpty_OneSorted.{u})) ∧
    ((type_of% @STRUCT_0.exists_nonTrivial_OneSorted.{u}) ∧
    (type_of% @STRUCT_0.carrier_not_isTrivial.{u}))))) ∧
    ((((type_of% @STRUCT_0.carrier_isTrivial.{u}) ∧
    ((type_of% @STRUCT_0.exists_finite_nonEmpty_OneSorted.{u}) ∧
    (type_of% @STRUCT_0.carrier_isFinite.{u}))) ∧
    (((type_of% @STRUCT_0.exists_infinite_OneSorted.{u}) ∧
    (type_of% @STRUCT_0.carrier_isInfinite.{u})) ∧
    ((type_of% @STRUCT_0.isNonEmpty_of_isInfinite.{u}) ∧
    (type_of% @STRUCT_0.not_isTrivial_of_isInfinite.{u})))) ∧ (((type_of% @STRUCT_0.zero_isZero.{u})
    ∧ ((type_of% @STRUCT_0.exists_nonDegenerated_ZeroOneStr.{u}) ∧
    (type_of% @STRUCT_0.wholeSubset_not_isProper.{u}))) ∧
    (((type_of% @STRUCT_0.exists_empty_void_TwoSorted.{u}) ∧
    (type_of% @STRUCT_0.carrier'_empty_of_isVoid.{u})) ∧
    ((type_of% @STRUCT_0.exists_nonEmpty_nonVoid_TwoSorted.{u}) ∧
    (type_of% @STRUCT_0.carrier'_nonEmpty_of_isNonVoid.{u})))))) ∧
    (((((type_of% @STRUCT_0.constFunc_isFunction.{u}) ∧
    ((type_of% @STRUCT_0.exists_zero_element.{u}) ∧
    (type_of% @STRUCT_0.exists_nonTrivial_ZeroStr.{u}))) ∧
    (((type_of% @STRUCT_0.NonZero_isSubset.{u}) ∧
    (type_of% @STRUCT_0.NonZero_nonEmpty_of_not_isTrivial.{u})) ∧
    ((type_of% @STRUCT_0.exists_trivial_nonEmpty_ZeroStr.{u}) ∧
    (type_of% @STRUCT_0.NonZero_empty_of_isTrivial.{u})))) ∧
    (((type_of% @STRUCT_0.exists_nonEmpty_trivial_subset.{u}) ∧ ((type_of% @STRUCT_0.th2.{u}) ∧
    (type_of% @STRUCT_0.card_isNatural_of_isFinite.{u}))) ∧
    (((type_of% @STRUCT_0.card_nonZero_of_isFinite_nonEmpty.{u}) ∧
    (type_of% @STRUCT_0.exists_nonTrivial_subset.{u})) ∧ ((type_of% @STRUCT_0.th3.{u}) ∧
    (type_of% @STRUCT_0.th4.{u}))))) ∧ ((((type_of% @STRUCT_0.exists_CElement_OneSorted.{u}) ∧
    ((type_of% @STRUCT_0.carrier_isCElement.{u}) ∧
    (type_of% @STRUCT_0.isZeroElement_of_isEmpty.{u}))) ∧
    (((type_of% @STRUCT_0.isEmpty_of_isZeroElement.{u}) ∧
    (type_of% @STRUCT_0.isOneElement_of_nonEmpty_trivial.{u})) ∧
    ((type_of% @STRUCT_0.isFeasible_of_isNonEmpty.{u}) ∧
    (type_of% @STRUCT_0.isFeasible_of_isVoid.{u})))) ∧
    (((type_of% @STRUCT_0.isVoid_of_isEmpty_feasible.{u}) ∧
    ((type_of% @STRUCT_0.isNonEmpty_of_isNonVoid_feasible.{u}) ∧
    (type_of% @STRUCT_0.exists_nonEmpty_nonVoid_trivial_trivial'_TwoSorted.{u}))) ∧
    (((type_of% @STRUCT_0.carrier'_isTrivial_of_isTrivial'.{u}) ∧
    (type_of% @STRUCT_0.exists_nonTrivial'_TwoSorted.{u})) ∧
    ((type_of% @STRUCT_0.carrier'_not_isTrivial_of_not_isTrivial'.{u}) ∧
    (type_of% @STRUCT_0.isTrivial'_of_isVoid.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @STRUCT_0.exists_empty_OneSorted.{u}
    (And.intro @STRUCT_0.exists_nonEmpty_OneSorted.{u} @STRUCT_0.carrier_empty_of_isEmpty.{u}))
    (And.intro (And.intro @STRUCT_0.carrier_nonEmpty_of_isNonEmpty.{u}
    @STRUCT_0.emptySubset_isSubset.{u}) (And.intro @STRUCT_0.emptySubset_empty.{u}
    @STRUCT_0.wholeSubset_empty.{u}))) (And.intro (And.intro @STRUCT_0.wholeSubset_nonEmpty.{u}
    (And.intro @STRUCT_0.exists_nonEmpty_subset.{u} @STRUCT_0.idStruct_isFunction.{u})) (And.intro
    (And.intro @STRUCT_0.exists_nonEmpty_ZeroStr.{u}
    @STRUCT_0.exists_trivial_nonEmpty_OneSorted.{u}) (And.intro
    @STRUCT_0.exists_nonTrivial_OneSorted.{u} @STRUCT_0.carrier_not_isTrivial.{u})))) (And.intro
    (And.intro (And.intro @STRUCT_0.carrier_isTrivial.{u} (And.intro
    @STRUCT_0.exists_finite_nonEmpty_OneSorted.{u} @STRUCT_0.carrier_isFinite.{u})) (And.intro
    (And.intro @STRUCT_0.exists_infinite_OneSorted.{u} @STRUCT_0.carrier_isInfinite.{u}) (And.intro
    @STRUCT_0.isNonEmpty_of_isInfinite.{u} @STRUCT_0.not_isTrivial_of_isInfinite.{u}))) (And.intro
    (And.intro @STRUCT_0.zero_isZero.{u} (And.intro @STRUCT_0.exists_nonDegenerated_ZeroOneStr.{u}
    @STRUCT_0.wholeSubset_not_isProper.{u})) (And.intro (And.intro
    @STRUCT_0.exists_empty_void_TwoSorted.{u} @STRUCT_0.carrier'_empty_of_isVoid.{u}) (And.intro
    @STRUCT_0.exists_nonEmpty_nonVoid_TwoSorted.{u}
    @STRUCT_0.carrier'_nonEmpty_of_isNonVoid.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @STRUCT_0.constFunc_isFunction.{u} (And.intro @STRUCT_0.exists_zero_element.{u}
    @STRUCT_0.exists_nonTrivial_ZeroStr.{u})) (And.intro (And.intro @STRUCT_0.NonZero_isSubset.{u}
    @STRUCT_0.NonZero_nonEmpty_of_not_isTrivial.{u}) (And.intro
    @STRUCT_0.exists_trivial_nonEmpty_ZeroStr.{u} @STRUCT_0.NonZero_empty_of_isTrivial.{u})))
    (And.intro (And.intro @STRUCT_0.exists_nonEmpty_trivial_subset.{u} (And.intro @STRUCT_0.th2.{u}
    @STRUCT_0.card_isNatural_of_isFinite.{u})) (And.intro (And.intro
    @STRUCT_0.card_nonZero_of_isFinite_nonEmpty.{u} @STRUCT_0.exists_nonTrivial_subset.{u})
    (And.intro @STRUCT_0.th3.{u} @STRUCT_0.th4.{u})))) (And.intro (And.intro (And.intro
    @STRUCT_0.exists_CElement_OneSorted.{u} (And.intro @STRUCT_0.carrier_isCElement.{u}
    @STRUCT_0.isZeroElement_of_isEmpty.{u})) (And.intro (And.intro
    @STRUCT_0.isEmpty_of_isZeroElement.{u} @STRUCT_0.isOneElement_of_nonEmpty_trivial.{u})
    (And.intro @STRUCT_0.isFeasible_of_isNonEmpty.{u} @STRUCT_0.isFeasible_of_isVoid.{u})))
    (And.intro (And.intro @STRUCT_0.isVoid_of_isEmpty_feasible.{u} (And.intro
    @STRUCT_0.isNonEmpty_of_isNonVoid_feasible.{u}
    @STRUCT_0.exists_nonEmpty_nonVoid_trivial_trivial'_TwoSorted.{u})) (And.intro (And.intro
    @STRUCT_0.carrier'_isTrivial_of_isTrivial'.{u} @STRUCT_0.exists_nonTrivial'_TwoSorted.{u})
    (And.intro @STRUCT_0.carrier'_not_isTrivial_of_not_isTrivial'.{u}
    @STRUCT_0.isTrivial'_of_isVoid.{u}))))))

/-- Conjunction of the 15 frontier theorems of ALGSTR_0. -/
theorem article_ALGSTR_0 : ((((type_of% @ALGSTR_0.exists_oneElement_AddMagma.{u}) ∧
    ((type_of% @ALGSTR_0.exists_addCancelable_oneElement_AddMagma.{u}) ∧
    (type_of% @ALGSTR_0.exists_oneElement_AddLoopStr.{u}))) ∧ (((type_of% @ALGSTR_0.neg_unique.{u})
    ∧ (type_of% @ALGSTR_0.exists_complementable_addCancelable_oneElement_AddLoopStr.{u})) ∧
    ((type_of% @ALGSTR_0.exists_oneElement_MultMagma.{u}) ∧
    (type_of% @ALGSTR_0.exists_multCancelable_oneElement_MultMagma.{u})))) ∧
    ((((type_of% @ALGSTR_0.exists_oneElement_MultLoopStr.{u}) ∧ (type_of% @ALGSTR_0.inv_unique.{u}))
    ∧ ((type_of% @ALGSTR_0.exists_invertible_multCancelable_oneElement_MultLoopStr.{u}) ∧
    (type_of% @ALGSTR_0.exists_oneElement_MultLoopStr0.{u}))) ∧
    (((type_of% @ALGSTR_0.inv0_spec_of_not_inv.{u}) ∧
    (type_of% @ALGSTR_0.exists_almostCancelable_oneElement_MultLoopStr0.{u})) ∧
    ((type_of% @ALGSTR_0.exists_almostInvertible_almostCancelable_oneElement_MultLoopStr0.{u}) ∧
    (type_of% @ALGSTR_0.exists_oneElement_DoubleLoopStr.{u}))))) :=
  (And.intro (And.intro (And.intro @ALGSTR_0.exists_oneElement_AddMagma.{u} (And.intro
    @ALGSTR_0.exists_addCancelable_oneElement_AddMagma.{u}
    @ALGSTR_0.exists_oneElement_AddLoopStr.{u})) (And.intro (And.intro @ALGSTR_0.neg_unique.{u}
    @ALGSTR_0.exists_complementable_addCancelable_oneElement_AddLoopStr.{u}) (And.intro
    @ALGSTR_0.exists_oneElement_MultMagma.{u}
    @ALGSTR_0.exists_multCancelable_oneElement_MultMagma.{u}))) (And.intro (And.intro (And.intro
    @ALGSTR_0.exists_oneElement_MultLoopStr.{u} @ALGSTR_0.inv_unique.{u}) (And.intro
    @ALGSTR_0.exists_invertible_multCancelable_oneElement_MultLoopStr.{u}
    @ALGSTR_0.exists_oneElement_MultLoopStr0.{u})) (And.intro (And.intro
    @ALGSTR_0.inv0_spec_of_not_inv.{u}
    @ALGSTR_0.exists_almostCancelable_oneElement_MultLoopStr0.{u}) (And.intro
    @ALGSTR_0.exists_almostInvertible_almostCancelable_oneElement_MultLoopStr0.{u}
    @ALGSTR_0.exists_oneElement_DoubleLoopStr.{u}))))

/-- Conjunction of the 24 frontier theorems of PRE_TOPC. -/
theorem article_PRE_TOPC : (((((type_of% @PRE_TOPC.exists_nonEmpty_TopSpace.{u}) ∧
    ((type_of% @PRE_TOPC.topology_nonEmpty.{u}) ∧ (type_of% @PRE_TOPC.th2.{u}))) ∧
    ((type_of% @PRE_TOPC.th5.{u}) ∧ ((type_of% @PRE_TOPC.th8.{u}) ∧ (type_of% @PRE_TOPC.th9.{u}))))
    ∧ (((type_of% @PRE_TOPC.th10.{u}) ∧ ((type_of% @PRE_TOPC.th12.{u}) ∧
    (type_of% @PRE_TOPC.th25.{u}))) ∧ ((type_of% @PRE_TOPC.th27.{u}) ∧
    ((type_of% @PRE_TOPC.constFunc_isContinuous.{u}) ∧ (type_of% @PRE_TOPC.isT0_of_isT1.{u}))))) ∧
    ((((type_of% @PRE_TOPC.exists_T1_nonEmpty_TopSpace.{u}) ∧
    ((type_of% @PRE_TOPC.isT0_of_isEmpty.{u}) ∧ (type_of% @PRE_TOPC.exists_empty_TopSpace.{u}))) ∧
    ((type_of% @PRE_TOPC.th28.{u}) ∧ ((type_of% @PRE_TOPC.th29.{u}) ∧
    (type_of% @PRE_TOPC.th30.{u})))) ∧ (((type_of% @PRE_TOPC.th31.{u}) ∧
    ((type_of% @PRE_TOPC.th32.{u}) ∧ (type_of% @PRE_TOPC.th33.{u}))) ∧
    ((type_of% @PRE_TOPC.th34.{u}) ∧ ((type_of% @PRE_TOPC.th35.{u}) ∧
    (type_of% @PRE_TOPC.th36.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @PRE_TOPC.exists_nonEmpty_TopSpace.{u} (And.intro
    @PRE_TOPC.topology_nonEmpty.{u} @PRE_TOPC.th2.{u})) (And.intro @PRE_TOPC.th5.{u} (And.intro
    @PRE_TOPC.th8.{u} @PRE_TOPC.th9.{u}))) (And.intro (And.intro @PRE_TOPC.th10.{u} (And.intro
    @PRE_TOPC.th12.{u} @PRE_TOPC.th25.{u})) (And.intro @PRE_TOPC.th27.{u} (And.intro
    @PRE_TOPC.constFunc_isContinuous.{u} @PRE_TOPC.isT0_of_isT1.{u})))) (And.intro (And.intro
    (And.intro @PRE_TOPC.exists_T1_nonEmpty_TopSpace.{u} (And.intro @PRE_TOPC.isT0_of_isEmpty.{u}
    @PRE_TOPC.exists_empty_TopSpace.{u})) (And.intro @PRE_TOPC.th28.{u} (And.intro
    @PRE_TOPC.th29.{u} @PRE_TOPC.th30.{u}))) (And.intro (And.intro @PRE_TOPC.th31.{u} (And.intro
    @PRE_TOPC.th32.{u} @PRE_TOPC.th33.{u})) (And.intro @PRE_TOPC.th34.{u} (And.intro
    @PRE_TOPC.th35.{u} @PRE_TOPC.th36.{u})))))

/-- Conjunction of the 28 frontier theorems of ORDERS_2. -/
theorem article_ORDERS_2 : (((((type_of% @ORDERS_2.empty_isChain.{u}) ∧
    ((type_of% @ORDERS_2.th10.{u}) ∧ (type_of% @ORDERS_2.th12.{u}))) ∧
    (((type_of% @ORDERS_2.th13.{u}) ∧ (type_of% @ORDERS_2.LowerCone_isSubset.{u})) ∧
    ((type_of% @ORDERS_2.th15.{u}) ∧ (type_of% @ORDERS_2.th16.{u})))) ∧
    (((type_of% @ORDERS_2.th17.{u}) ∧ ((type_of% @ORDERS_2.th19.{u}) ∧
    (type_of% @ORDERS_2.th21.{u}))) ∧ (((type_of% @ORDERS_2.th22.{u}) ∧
    (type_of% @ORDERS_2.th25.{u})) ∧ ((type_of% @ORDERS_2.th27.{u}) ∧
    (type_of% @ORDERS_2.th28.{u}))))) ∧ ((((type_of% @ORDERS_2.th34.{u}) ∧
    ((type_of% @ORDERS_2.th39.{u}) ∧ (type_of% @ORDERS_2.th40.{u}))) ∧
    (((type_of% @ORDERS_2.th41.{u}) ∧ (type_of% @ORDERS_2.th42.{u})) ∧
    ((type_of% @ORDERS_2.th47.{u}) ∧ (type_of% @ORDERS_2.th48.{u})))) ∧
    (((type_of% @ORDERS_2.th49.{u}) ∧ ((type_of% @ORDERS_2.th50.{u}) ∧
    (type_of% @ORDERS_2.th51.{u}))) ∧ (((type_of% @ORDERS_2.th52.{u}) ∧
    (type_of% @ORDERS_2.th53.{u})) ∧ ((type_of% @ORDERS_2.th54.{u}) ∧
    (type_of% @ORDERS_2.th56.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ORDERS_2.empty_isChain.{u} (And.intro
    @ORDERS_2.th10.{u} @ORDERS_2.th12.{u})) (And.intro (And.intro @ORDERS_2.th13.{u}
    @ORDERS_2.LowerCone_isSubset.{u}) (And.intro @ORDERS_2.th15.{u} @ORDERS_2.th16.{u}))) (And.intro
    (And.intro @ORDERS_2.th17.{u} (And.intro @ORDERS_2.th19.{u} @ORDERS_2.th21.{u})) (And.intro
    (And.intro @ORDERS_2.th22.{u} @ORDERS_2.th25.{u}) (And.intro @ORDERS_2.th27.{u}
    @ORDERS_2.th28.{u})))) (And.intro (And.intro (And.intro @ORDERS_2.th34.{u} (And.intro
    @ORDERS_2.th39.{u} @ORDERS_2.th40.{u})) (And.intro (And.intro @ORDERS_2.th41.{u}
    @ORDERS_2.th42.{u}) (And.intro @ORDERS_2.th47.{u} @ORDERS_2.th48.{u}))) (And.intro (And.intro
    @ORDERS_2.th49.{u} (And.intro @ORDERS_2.th50.{u} @ORDERS_2.th51.{u})) (And.intro (And.intro
    @ORDERS_2.th52.{u} @ORDERS_2.th53.{u}) (And.intro @ORDERS_2.th54.{u} @ORDERS_2.th56.{u})))))

/-- Conjunction of the 19 frontier theorems of GRAPH_1. -/
theorem article_GRAPH_1 : (((((type_of% @GRAPH_1.exists_nonEmpty_nonVoid_MultiGraphStruct.{u}) ∧
    (type_of% @GRAPH_1.th1.{u})) ∧ ((type_of% @GRAPH_1.th2.{u}) ∧
    (type_of% @GRAPH_1.sch_GraphSeparation.{u}))) ∧ (((type_of% @GRAPH_1.th10.{u}) ∧
    (type_of% @GRAPH_1.th11.{u})) ∧ ((type_of% @GRAPH_1.th12.{u}) ∧ ((type_of% @GRAPH_1.th13.{u}) ∧
    (type_of% @GRAPH_1.th18.{u}))))) ∧ ((((type_of% @GRAPH_1.th20.{u}) ∧
    (type_of% @GRAPH_1.th23.{u})) ∧ ((type_of% @GRAPH_1.th24.{u}) ∧ ((type_of% @GRAPH_1.th25.{u}) ∧
    (type_of% @GRAPH_1.th26.{u})))) ∧ (((type_of% @GRAPH_1.th27.{u}) ∧ (type_of% @GRAPH_1.th31.{u}))
    ∧ ((type_of% @GRAPH_1.th32.{u}) ∧ ((type_of% @GRAPH_1.th33.{u}) ∧
    (type_of% @GRAPH_1.th34.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @GRAPH_1.exists_nonEmpty_nonVoid_MultiGraphStruct.{u}
    @GRAPH_1.th1.{u}) (And.intro @GRAPH_1.th2.{u} @GRAPH_1.sch_GraphSeparation.{u})) (And.intro
    (And.intro @GRAPH_1.th10.{u} @GRAPH_1.th11.{u}) (And.intro @GRAPH_1.th12.{u} (And.intro
    @GRAPH_1.th13.{u} @GRAPH_1.th18.{u})))) (And.intro (And.intro (And.intro @GRAPH_1.th20.{u}
    @GRAPH_1.th23.{u}) (And.intro @GRAPH_1.th24.{u} (And.intro @GRAPH_1.th25.{u}
    @GRAPH_1.th26.{u}))) (And.intro (And.intro @GRAPH_1.th27.{u} @GRAPH_1.th31.{u}) (And.intro
    @GRAPH_1.th32.{u} (And.intro @GRAPH_1.th33.{u} @GRAPH_1.th34.{u})))))

/-- Conjunction of the 37 frontier theorems of CAT_1. -/
theorem article_CAT_1 : ((((((type_of% @CAT_1.th2.{u}) ∧ (type_of% @CAT_1.th4.{u})) ∧
    ((type_of% @CAT_1.th6.{u}) ∧ (type_of% @CAT_1.th9.{u}))) ∧
    (((type_of% @CAT_1.exists_isCategory.{u}) ∧ (type_of% @CAT_1.Hom_self_nonempty.{u})) ∧
    ((type_of% @CAT_1.th12.{u}) ∧ ((type_of% @CAT_1.th13.{u}) ∧ (type_of% @CAT_1.th14.{u}))))) ∧
    ((((type_of% @CAT_1.th31.{u}) ∧ (type_of% @CAT_1.th32.{u})) ∧ ((type_of% @CAT_1.th33.{u}) ∧
    (type_of% @CAT_1.th35.{u}))) ∧ (((type_of% @CAT_1.th36.{u}) ∧ (type_of% @CAT_1.th37.{u})) ∧
    ((type_of% @CAT_1.th38.{u}) ∧ ((type_of% @CAT_1.th40.{u}) ∧ (type_of% @CAT_1.th41.{u})))))) ∧
    (((((type_of% @CAT_1.th47.{u}) ∧ (type_of% @CAT_1.areIsomorphic_refl.{u})) ∧
    ((type_of% @CAT_1.th49.{u}) ∧ (type_of% @CAT_1.th51.{u}))) ∧ (((type_of% @CAT_1.th52.{u}) ∧
    (type_of% @CAT_1.th53.{u})) ∧ ((type_of% @CAT_1.th55.{u}) ∧ ((type_of% @CAT_1.th56.{u}) ∧
    (type_of% @CAT_1.th57.{u}))))) ∧ ((((type_of% @CAT_1.th60.{u}) ∧ (type_of% @CAT_1.th65.{u})) ∧
    ((type_of% @CAT_1.Obj_unique.{u}) ∧ ((type_of% @CAT_1.th70.{u}) ∧ (type_of% @CAT_1.th82.{u}))))
    ∧ (((type_of% @CAT_1.th85.{u}) ∧ (type_of% @CAT_1.th86.{u})) ∧ ((type_of% @CAT_1.th87.{u}) ∧
    ((type_of% @CAT_1.th89.{u}) ∧ (type_of% @CAT_1.th90.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CAT_1.th2.{u} @CAT_1.th4.{u}) (And.intro
    @CAT_1.th6.{u} @CAT_1.th9.{u})) (And.intro (And.intro @CAT_1.exists_isCategory.{u}
    @CAT_1.Hom_self_nonempty.{u}) (And.intro @CAT_1.th12.{u} (And.intro @CAT_1.th13.{u}
    @CAT_1.th14.{u})))) (And.intro (And.intro (And.intro @CAT_1.th31.{u} @CAT_1.th32.{u}) (And.intro
    @CAT_1.th33.{u} @CAT_1.th35.{u})) (And.intro (And.intro @CAT_1.th36.{u} @CAT_1.th37.{u})
    (And.intro @CAT_1.th38.{u} (And.intro @CAT_1.th40.{u} @CAT_1.th41.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @CAT_1.th47.{u} @CAT_1.areIsomorphic_refl.{u}) (And.intro @CAT_1.th49.{u}
    @CAT_1.th51.{u})) (And.intro (And.intro @CAT_1.th52.{u} @CAT_1.th53.{u}) (And.intro
    @CAT_1.th55.{u} (And.intro @CAT_1.th56.{u} @CAT_1.th57.{u})))) (And.intro (And.intro (And.intro
    @CAT_1.th60.{u} @CAT_1.th65.{u}) (And.intro @CAT_1.Obj_unique.{u} (And.intro @CAT_1.th70.{u}
    @CAT_1.th82.{u}))) (And.intro (And.intro @CAT_1.th85.{u} @CAT_1.th86.{u}) (And.intro
    @CAT_1.th87.{u} (And.intro @CAT_1.th89.{u} @CAT_1.th90.{u}))))))

/-- Conjunction of the 10 frontier theorems of LATTICES. -/
theorem article_LATTICES : ((((type_of% @LATTICES.exists_oneElem_JoinSemiLattStr.{u}) ∧
    (type_of% @LATTICES.exists_oneElem_MeetSemiLattStr.{u})) ∧
    ((type_of% @LATTICES.exists_Boolean_Lattice.{u}) ∧ ((type_of% @LATTICES.th10.{u}) ∧
    (type_of% @LATTICES.th13.{u})))) ∧ (((type_of% @LATTICES.carrier_isInitial.{u}) ∧
    (type_of% @LATTICES.carrier_isFinal.{u})) ∧ ((type_of% @LATTICES.empty_isInitial.{u}) ∧
    ((type_of% @LATTICES.empty_isFinal.{u}) ∧ (type_of% @LATTICES.th27.{u}))))) :=
  (And.intro (And.intro (And.intro @LATTICES.exists_oneElem_JoinSemiLattStr.{u}
    @LATTICES.exists_oneElem_MeetSemiLattStr.{u}) (And.intro @LATTICES.exists_Boolean_Lattice.{u}
    (And.intro @LATTICES.th10.{u} @LATTICES.th13.{u}))) (And.intro (And.intro
    @LATTICES.carrier_isInitial.{u} @LATTICES.carrier_isFinal.{u}) (And.intro
    @LATTICES.empty_isInitial.{u} (And.intro @LATTICES.empty_isFinal.{u} @LATTICES.th27.{u}))))

/-- Conjunction of the 25 frontier theorems of TOPS_1. -/
theorem article_TOPS_1 : (((((type_of% @TOPS_1.th1.{u}) ∧ ((type_of% @TOPS_1.th6.{u}) ∧
    (type_of% @TOPS_1.th7.{u}))) ∧ ((type_of% @TOPS_1.th10.{u}) ∧ ((type_of% @TOPS_1.th12.{u}) ∧
    (type_of% @TOPS_1.th18.{u})))) ∧ (((type_of% @TOPS_1.th21.{u}) ∧ ((type_of% @TOPS_1.th27.{u}) ∧
    (type_of% @TOPS_1.th28.{u}))) ∧ ((type_of% @TOPS_1.th30.{u}) ∧ ((type_of% @TOPS_1.th36.{u}) ∧
    (type_of% @TOPS_1.th41.{u}))))) ∧ ((((type_of% @TOPS_1.th43.{u}) ∧ ((type_of% @TOPS_1.th51.{u})
    ∧ (type_of% @TOPS_1.th53.{u}))) ∧ ((type_of% @TOPS_1.th57.{u}) ∧ ((type_of% @TOPS_1.th59.{u}) ∧
    (type_of% @TOPS_1.th60.{u})))) ∧ (((type_of% @TOPS_1.th62.{u}) ∧ ((type_of% @TOPS_1.th63.{u}) ∧
    (type_of% @TOPS_1.th64.{u}))) ∧ (((type_of% @TOPS_1.th65.{u}) ∧ (type_of% @TOPS_1.th69.{u})) ∧
    ((type_of% @TOPS_1.th70.{u}) ∧ (type_of% @TOPS_1.th71.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TOPS_1.th1.{u} (And.intro @TOPS_1.th6.{u}
    @TOPS_1.th7.{u})) (And.intro @TOPS_1.th10.{u} (And.intro @TOPS_1.th12.{u} @TOPS_1.th18.{u})))
    (And.intro (And.intro @TOPS_1.th21.{u} (And.intro @TOPS_1.th27.{u} @TOPS_1.th28.{u})) (And.intro
    @TOPS_1.th30.{u} (And.intro @TOPS_1.th36.{u} @TOPS_1.th41.{u})))) (And.intro (And.intro
    (And.intro @TOPS_1.th43.{u} (And.intro @TOPS_1.th51.{u} @TOPS_1.th53.{u})) (And.intro
    @TOPS_1.th57.{u} (And.intro @TOPS_1.th59.{u} @TOPS_1.th60.{u}))) (And.intro (And.intro
    @TOPS_1.th62.{u} (And.intro @TOPS_1.th63.{u} @TOPS_1.th64.{u})) (And.intro (And.intro
    @TOPS_1.th65.{u} @TOPS_1.th69.{u}) (And.intro @TOPS_1.th70.{u} @TOPS_1.th71.{u})))))

/-- Conjunction of the 15 frontier theorems of CONNSP_1. -/
theorem article_CONNSP_1 : ((((type_of% @CONNSP_1.th9.{u}) ∧ ((type_of% @CONNSP_1.th12.{u}) ∧
    (type_of% @CONNSP_1.th13.{u}))) ∧ (((type_of% @CONNSP_1.th21.{u}) ∧
    (type_of% @CONNSP_1.th22.{u})) ∧ ((type_of% @CONNSP_1.th24.{u}) ∧
    (type_of% @CONNSP_1.th33.{u})))) ∧ ((((type_of% @CONNSP_1.th35.{u}) ∧
    (type_of% @CONNSP_1.th37.{u})) ∧ ((type_of% @CONNSP_1.th40.{u}) ∧
    (type_of% @CONNSP_1.th42.{u}))) ∧ (((type_of% @CONNSP_1.th43.{u}) ∧
    (type_of% @CONNSP_1.th44.{u})) ∧ ((type_of% @CONNSP_1.th45.{u}) ∧
    (type_of% @CONNSP_1.th46.{u}))))) :=
  (And.intro (And.intro (And.intro @CONNSP_1.th9.{u} (And.intro @CONNSP_1.th12.{u}
    @CONNSP_1.th13.{u})) (And.intro (And.intro @CONNSP_1.th21.{u} @CONNSP_1.th22.{u}) (And.intro
    @CONNSP_1.th24.{u} @CONNSP_1.th33.{u}))) (And.intro (And.intro (And.intro @CONNSP_1.th35.{u}
    @CONNSP_1.th37.{u}) (And.intro @CONNSP_1.th40.{u} @CONNSP_1.th42.{u})) (And.intro (And.intro
    @CONNSP_1.th43.{u} @CONNSP_1.th44.{u}) (And.intro @CONNSP_1.th45.{u} @CONNSP_1.th46.{u}))))

/-- Conjunction of the 39 frontier theorems of TOPS_2. -/
theorem article_TOPS_2 : ((((((type_of% @TOPS_2.th1.{u}) ∧ (type_of% @TOPS_2.th2.{u})) ∧
    ((type_of% @TOPS_2.th3.{u}) ∧ (type_of% @TOPS_2.th4.{u}))) ∧ (((type_of% @TOPS_2.th10.{u}) ∧
    (type_of% @TOPS_2.th11.{u})) ∧ ((type_of% @TOPS_2.th12.{u}) ∧ ((type_of% @TOPS_2.th13.{u}) ∧
    (type_of% @TOPS_2.th14.{u}))))) ∧ ((((type_of% @TOPS_2.th15.{u}) ∧ (type_of% @TOPS_2.th16.{u}))
    ∧ ((type_of% @TOPS_2.th17.{u}) ∧ ((type_of% @TOPS_2.th18.{u}) ∧ (type_of% @TOPS_2.th19.{u})))) ∧
    (((type_of% @TOPS_2.th23.{u}) ∧ (type_of% @TOPS_2.th27.{u})) ∧ ((type_of% @TOPS_2.th28.{u}) ∧
    ((type_of% @TOPS_2.restrictFamily_isSubsetFamily.{u}) ∧ (type_of% @TOPS_2.th30.{u})))))) ∧
    (((((type_of% @TOPS_2.th33.{u}) ∧ (type_of% @TOPS_2.th35.{u})) ∧ ((type_of% @TOPS_2.th36.{u}) ∧
    ((type_of% @TOPS_2.th37.{u}) ∧ (type_of% @TOPS_2.th38.{u})))) ∧ (((type_of% @TOPS_2.th39.{u}) ∧
    (type_of% @TOPS_2.th40.{u})) ∧ ((type_of% @TOPS_2.th41.{u}) ∧ ((type_of% @TOPS_2.th47.{u}) ∧
    (type_of% @TOPS_2.th48.{u}))))) ∧ ((((type_of% @TOPS_2.th49.{u}) ∧ (type_of% @TOPS_2.th50.{u}))
    ∧ ((type_of% @TOPS_2.th51.{u}) ∧ ((type_of% @TOPS_2.th52.{u}) ∧ (type_of% @TOPS_2.th53.{u})))) ∧
    (((type_of% @TOPS_2.th59.{u}) ∧ (type_of% @TOPS_2.th60.{u})) ∧ ((type_of% @TOPS_2.th62.{u}) ∧
    ((type_of% @TOPS_2.th63.{u}) ∧ (type_of% @TOPS_2.th65.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TOPS_2.th1.{u} @TOPS_2.th2.{u}) (And.intro
    @TOPS_2.th3.{u} @TOPS_2.th4.{u})) (And.intro (And.intro @TOPS_2.th10.{u} @TOPS_2.th11.{u})
    (And.intro @TOPS_2.th12.{u} (And.intro @TOPS_2.th13.{u} @TOPS_2.th14.{u})))) (And.intro
    (And.intro (And.intro @TOPS_2.th15.{u} @TOPS_2.th16.{u}) (And.intro @TOPS_2.th17.{u} (And.intro
    @TOPS_2.th18.{u} @TOPS_2.th19.{u}))) (And.intro (And.intro @TOPS_2.th23.{u} @TOPS_2.th27.{u})
    (And.intro @TOPS_2.th28.{u} (And.intro @TOPS_2.restrictFamily_isSubsetFamily.{u}
    @TOPS_2.th30.{u}))))) (And.intro (And.intro (And.intro (And.intro @TOPS_2.th33.{u}
    @TOPS_2.th35.{u}) (And.intro @TOPS_2.th36.{u} (And.intro @TOPS_2.th37.{u} @TOPS_2.th38.{u})))
    (And.intro (And.intro @TOPS_2.th39.{u} @TOPS_2.th40.{u}) (And.intro @TOPS_2.th41.{u} (And.intro
    @TOPS_2.th47.{u} @TOPS_2.th48.{u})))) (And.intro (And.intro (And.intro @TOPS_2.th49.{u}
    @TOPS_2.th50.{u}) (And.intro @TOPS_2.th51.{u} (And.intro @TOPS_2.th52.{u} @TOPS_2.th53.{u})))
    (And.intro (And.intro @TOPS_2.th59.{u} @TOPS_2.th60.{u}) (And.intro @TOPS_2.th62.{u} (And.intro
    @TOPS_2.th63.{u} @TOPS_2.th65.{u}))))))

/-- Conjunction of the 34 frontier theorems of RLVECT_1. -/
theorem article_RLVECT_1 : ((((((type_of% @RLVECT_1.th2.{u}) ∧ (type_of% @RLVECT_1.th20.{u})) ∧
    ((type_of% @RLVECT_1.th22.{u}) ∧ (type_of% @RLVECT_1.th23.{u}))) ∧
    (((type_of% @RLVECT_1.th26.{u}) ∧ (type_of% @RLVECT_1.th32.{u})) ∧
    ((type_of% @RLVECT_1.th37.{u}) ∧ (type_of% @RLVECT_1.th39.{u})))) ∧
    ((((type_of% @RLVECT_1.th40.{u}) ∧ (type_of% @RLVECT_1.th42.{u})) ∧
    ((type_of% @RLVECT_1.th47.{u}) ∧ (type_of% @RLVECT_1.th48.{u}))) ∧
    (((type_of% @RLVECT_1.th49.{u}) ∧ (type_of% @RLVECT_1.th51.{u})) ∧
    ((type_of% @RLVECT_1.th55.{u}) ∧ ((type_of% @RLVECT_1.th56.{u}) ∧
    (type_of% @RLVECT_1.th61.{u})))))) ∧ (((((type_of% @RLVECT_1.th62.{u}) ∧
    (type_of% @RLVECT_1.th66.{u})) ∧ ((type_of% @RLVECT_1.th69.{u}) ∧
    (type_of% @RLVECT_1.th70.{u}))) ∧ (((type_of% @RLVECT_1.th71.{u}) ∧
    (type_of% @RLVECT_1.th72.{u})) ∧ ((type_of% @RLVECT_1.th73.{u}) ∧
    (type_of% @RLVECT_1.th74.{u})))) ∧ ((((type_of% @RLVECT_1.th75.{u}) ∧
    (type_of% @RLVECT_1.th76.{u})) ∧ ((type_of% @RLVECT_1.th77.{u}) ∧
    (type_of% @RLVECT_1.th78.{u}))) ∧ (((type_of% @RLVECT_1.th79.{u}) ∧
    (type_of% @RLVECT_1.th80.{u})) ∧ ((type_of% @RLVECT_1.th81.{u}) ∧ ((type_of% @RLVECT_1.th82.{u})
    ∧ (type_of% @RLVECT_1.th83.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RLVECT_1.th2.{u} @RLVECT_1.th20.{u})
    (And.intro @RLVECT_1.th22.{u} @RLVECT_1.th23.{u})) (And.intro (And.intro @RLVECT_1.th26.{u}
    @RLVECT_1.th32.{u}) (And.intro @RLVECT_1.th37.{u} @RLVECT_1.th39.{u}))) (And.intro (And.intro
    (And.intro @RLVECT_1.th40.{u} @RLVECT_1.th42.{u}) (And.intro @RLVECT_1.th47.{u}
    @RLVECT_1.th48.{u})) (And.intro (And.intro @RLVECT_1.th49.{u} @RLVECT_1.th51.{u}) (And.intro
    @RLVECT_1.th55.{u} (And.intro @RLVECT_1.th56.{u} @RLVECT_1.th61.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @RLVECT_1.th62.{u} @RLVECT_1.th66.{u}) (And.intro @RLVECT_1.th69.{u}
    @RLVECT_1.th70.{u})) (And.intro (And.intro @RLVECT_1.th71.{u} @RLVECT_1.th72.{u}) (And.intro
    @RLVECT_1.th73.{u} @RLVECT_1.th74.{u}))) (And.intro (And.intro (And.intro @RLVECT_1.th75.{u}
    @RLVECT_1.th76.{u}) (And.intro @RLVECT_1.th77.{u} @RLVECT_1.th78.{u})) (And.intro (And.intro
    @RLVECT_1.th79.{u} @RLVECT_1.th80.{u}) (And.intro @RLVECT_1.th81.{u} (And.intro
    @RLVECT_1.th82.{u} @RLVECT_1.th83.{u}))))))

/-- Conjunction of the 26 frontier theorems of RLSUB_1. -/
theorem article_RLSUB_1 : (((((type_of% @RLSUB_1.th3.{u}) ∧ ((type_of% @RLSUB_1.th5.{u}) ∧
    (type_of% @RLSUB_1.th6.{u}))) ∧ ((type_of% @RLSUB_1.th7.{u}) ∧ ((type_of% @RLSUB_1.th8.{u}) ∧
    (type_of% @RLSUB_1.th18.{u})))) ∧ (((type_of% @RLSUB_1.th19.{u}) ∧ ((type_of% @RLSUB_1.th29.{u})
    ∧ (type_of% @RLSUB_1.th38.{u}))) ∧ (((type_of% @RLSUB_1.th39.{u}) ∧
    (type_of% @RLSUB_1.th40.{u})) ∧ ((type_of% @RLSUB_1.th41.{u}) ∧ (type_of% @RLSUB_1.th57.{u})))))
    ∧ ((((type_of% @RLSUB_1.th60.{u}) ∧ ((type_of% @RLSUB_1.th62.{u}) ∧
    (type_of% @RLSUB_1.th70.{u}))) ∧ ((type_of% @RLSUB_1.th71.{u}) ∧ ((type_of% @RLSUB_1.th72.{u}) ∧
    (type_of% @RLSUB_1.th73.{u})))) ∧ (((type_of% @RLSUB_1.th75.{u}) ∧ ((type_of% @RLSUB_1.th76.{u})
    ∧ (type_of% @RLSUB_1.th77.{u}))) ∧ (((type_of% @RLSUB_1.th79.{u}) ∧
    (type_of% @RLSUB_1.th80.{u})) ∧ ((type_of% @RLSUB_1.th81.{u}) ∧
    (type_of% @RLSUB_1.th82.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @RLSUB_1.th3.{u} (And.intro @RLSUB_1.th5.{u}
    @RLSUB_1.th6.{u})) (And.intro @RLSUB_1.th7.{u} (And.intro @RLSUB_1.th8.{u} @RLSUB_1.th18.{u})))
    (And.intro (And.intro @RLSUB_1.th19.{u} (And.intro @RLSUB_1.th29.{u} @RLSUB_1.th38.{u}))
    (And.intro (And.intro @RLSUB_1.th39.{u} @RLSUB_1.th40.{u}) (And.intro @RLSUB_1.th41.{u}
    @RLSUB_1.th57.{u})))) (And.intro (And.intro (And.intro @RLSUB_1.th60.{u} (And.intro
    @RLSUB_1.th62.{u} @RLSUB_1.th70.{u})) (And.intro @RLSUB_1.th71.{u} (And.intro @RLSUB_1.th72.{u}
    @RLSUB_1.th73.{u}))) (And.intro (And.intro @RLSUB_1.th75.{u} (And.intro @RLSUB_1.th76.{u}
    @RLSUB_1.th77.{u})) (And.intro (And.intro @RLSUB_1.th79.{u} @RLSUB_1.th80.{u}) (And.intro
    @RLSUB_1.th81.{u} @RLSUB_1.th82.{u})))))

/-- Conjunction of the 23 frontier theorems of GROUP_1. -/
theorem article_GROUP_1 : (((((type_of% @GROUP_1.th1.{u}) ∧ (type_of% @GROUP_1.th2.{u})) ∧
    ((type_of% @GROUP_1.th7.{u}) ∧ ((type_of% @GROUP_1.th10.{u}) ∧ (type_of% @GROUP_1.th14.{u})))) ∧
    (((type_of% @GROUP_1.th15.{u}) ∧ ((type_of% @GROUP_1.th23.{u}) ∧
    (type_of% @GROUP_1.power_isFunctionOf.{u}))) ∧ ((type_of% @GROUP_1.th27.{u}) ∧
    ((type_of% @GROUP_1.th28.{u}) ∧ (type_of% @GROUP_1.th33.{u}))))) ∧
    ((((type_of% @GROUP_1.th36.{u}) ∧ ((type_of% @GROUP_1.th41.{u}) ∧ (type_of% @GROUP_1.th42.{u})))
    ∧ ((type_of% @GROUP_1.th43.{u}) ∧ ((type_of% @GROUP_1.th44.{u}) ∧
    (type_of% @GROUP_1.th45.{u})))) ∧ (((type_of% @GROUP_1.th46.{u}) ∧ ((type_of% @GROUP_1.th47.{u})
    ∧ (type_of% @GROUP_1.th48.{u}))) ∧ ((type_of% @GROUP_1.th49.{u}) ∧ ((type_of% @GROUP_1.th50.{u})
    ∧ (type_of% @GROUP_1.th51.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @GROUP_1.th1.{u} @GROUP_1.th2.{u}) (And.intro
    @GROUP_1.th7.{u} (And.intro @GROUP_1.th10.{u} @GROUP_1.th14.{u}))) (And.intro (And.intro
    @GROUP_1.th15.{u} (And.intro @GROUP_1.th23.{u} @GROUP_1.power_isFunctionOf.{u})) (And.intro
    @GROUP_1.th27.{u} (And.intro @GROUP_1.th28.{u} @GROUP_1.th33.{u})))) (And.intro (And.intro
    (And.intro @GROUP_1.th36.{u} (And.intro @GROUP_1.th41.{u} @GROUP_1.th42.{u})) (And.intro
    @GROUP_1.th43.{u} (And.intro @GROUP_1.th44.{u} @GROUP_1.th45.{u}))) (And.intro (And.intro
    @GROUP_1.th46.{u} (And.intro @GROUP_1.th47.{u} @GROUP_1.th48.{u})) (And.intro @GROUP_1.th49.{u}
    (And.intro @GROUP_1.th50.{u} @GROUP_1.th51.{u})))))

/-- Conjunction of the 29 frontier theorems of VECTSP_1. -/
theorem article_VECTSP_1 : (((((type_of% @VECTSP_1.G_Real_nonempty.{u}) ∧
    ((type_of% @VECTSP_1.G_Real_neg.{u}) ∧ (type_of% @VECTSP_1.th1.{u}))) ∧
    (((type_of% @VECTSP_1.isWellUnital_iff.{u}) ∧ (type_of% @VECTSP_1.def9.{u})) ∧
    ((type_of% @VECTSP_1.th2.{u}) ∧ (type_of% @VECTSP_1.th3.{u})))) ∧ (((type_of% @VECTSP_1.th4.{u})
    ∧ ((type_of% @VECTSP_1.divF_isElement.{u}) ∧ (type_of% @VECTSP_1.th10.{u}))) ∧
    (((type_of% @VECTSP_1.th17.{u}) ∧ (type_of% @VECTSP_1.th18.{u})) ∧
    ((type_of% @VECTSP_1.th20.{u}) ∧ (type_of% @VECTSP_1.th21.{u}))))) ∧
    ((((type_of% @VECTSP_1.th23.{u}) ∧ ((type_of% @VECTSP_1.th24.{u}) ∧
    (type_of% @VECTSP_1.th25.{u}))) ∧ (((type_of% @VECTSP_1.th26.{u}) ∧
    (type_of% @VECTSP_1.def19.{u})) ∧ ((type_of% @VECTSP_1.th28.{u}) ∧
    (type_of% @VECTSP_1.th29.{u})))) ∧ ((((type_of% @VECTSP_1.th30.{u}) ∧
    (type_of% @VECTSP_1.th31.{u})) ∧ ((type_of% @VECTSP_1.th32.{u}) ∧
    (type_of% @VECTSP_1.th33.{u}))) ∧ (((type_of% @VECTSP_1.th34.{u}) ∧
    (type_of% @VECTSP_1.th35.{u})) ∧ ((type_of% @VECTSP_1.th36.{u}) ∧
    (type_of% @VECTSP_1.th37.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @VECTSP_1.G_Real_nonempty.{u} (And.intro
    @VECTSP_1.G_Real_neg.{u} @VECTSP_1.th1.{u})) (And.intro (And.intro
    @VECTSP_1.isWellUnital_iff.{u} @VECTSP_1.def9.{u}) (And.intro @VECTSP_1.th2.{u}
    @VECTSP_1.th3.{u}))) (And.intro (And.intro @VECTSP_1.th4.{u} (And.intro
    @VECTSP_1.divF_isElement.{u} @VECTSP_1.th10.{u})) (And.intro (And.intro @VECTSP_1.th17.{u}
    @VECTSP_1.th18.{u}) (And.intro @VECTSP_1.th20.{u} @VECTSP_1.th21.{u})))) (And.intro (And.intro
    (And.intro @VECTSP_1.th23.{u} (And.intro @VECTSP_1.th24.{u} @VECTSP_1.th25.{u})) (And.intro
    (And.intro @VECTSP_1.th26.{u} @VECTSP_1.def19.{u}) (And.intro @VECTSP_1.th28.{u}
    @VECTSP_1.th29.{u}))) (And.intro (And.intro (And.intro @VECTSP_1.th30.{u} @VECTSP_1.th31.{u})
    (And.intro @VECTSP_1.th32.{u} @VECTSP_1.th33.{u})) (And.intro (And.intro @VECTSP_1.th34.{u}
    @VECTSP_1.th35.{u}) (And.intro @VECTSP_1.th36.{u} @VECTSP_1.th37.{u})))))

/-- Conjunction of the 13 frontier theorems of ALGSTR_1. -/
theorem article_ALGSTR_1 : ((((type_of% @ALGSTR_1.th2.{u}) ∧ ((type_of% @ALGSTR_1.th3.{u}) ∧
    (type_of% @ALGSTR_1.Extract_isElement.{u}))) ∧ ((type_of% @ALGSTR_1.th5.{u}) ∧
    ((type_of% @ALGSTR_1.th6.{u}) ∧ (type_of% @ALGSTR_1.th7.{u})))) ∧ (((type_of% @ALGSTR_1.th8.{u})
    ∧ ((type_of% @ALGSTR_1.th10.{u}) ∧ (type_of% @ALGSTR_1.th12.{u}))) ∧
    (((type_of% @ALGSTR_1.th13.{u}) ∧ (type_of% @ALGSTR_1.th15.{u})) ∧
    ((type_of% @ALGSTR_1.th16.{u}) ∧ (type_of% @ALGSTR_1.th17.{u}))))) :=
  (And.intro (And.intro (And.intro @ALGSTR_1.th2.{u} (And.intro @ALGSTR_1.th3.{u}
    @ALGSTR_1.Extract_isElement.{u})) (And.intro @ALGSTR_1.th5.{u} (And.intro @ALGSTR_1.th6.{u}
    @ALGSTR_1.th7.{u}))) (And.intro (And.intro @ALGSTR_1.th8.{u} (And.intro @ALGSTR_1.th10.{u}
    @ALGSTR_1.th12.{u})) (And.intro (And.intro @ALGSTR_1.th13.{u} @ALGSTR_1.th15.{u}) (And.intro
    @ALGSTR_1.th16.{u} @ALGSTR_1.th17.{u}))))

/-- Conjunction of the 5 frontier theorems of COMPTS_1. -/
theorem article_COMPTS_1 : (((type_of% @COMPTS_1.th5.{u}) ∧ (type_of% @COMPTS_1.th11.{u})) ∧
    ((type_of% @COMPTS_1.th21.{u}) ∧ ((type_of% @COMPTS_1.th22.{u}) ∧
    (type_of% @COMPTS_1.th23.{u})))) :=
  (And.intro (And.intro @COMPTS_1.th5.{u} @COMPTS_1.th11.{u}) (And.intro @COMPTS_1.th21.{u}
    (And.intro @COMPTS_1.th22.{u} @COMPTS_1.th23.{u})))

/-- Conjunction of the 11 frontier theorems of RLSUB_2. -/
theorem article_RLSUB_2 : ((((type_of% @RLSUB_2.subAdd_carrier.{u}) ∧ (type_of% @RLSUB_2.th12.{u}))
    ∧ ((type_of% @RLSUB_2.th21.{u}) ∧ ((type_of% @RLSUB_2.th30.{u}) ∧
    (type_of% @RLSUB_2.th40.{u})))) ∧ (((type_of% @RLSUB_2.th41.{u}) ∧ ((type_of% @RLSUB_2.th61.{u})
    ∧ (type_of% @RLSUB_2.th62.{u}))) ∧ ((type_of% @RLSUB_2.th63.{u}) ∧ ((type_of% @RLSUB_2.th64.{u})
    ∧ (type_of% @RLSUB_2.th65.{u}))))) :=
  (And.intro (And.intro (And.intro @RLSUB_2.subAdd_carrier.{u} @RLSUB_2.th12.{u}) (And.intro
    @RLSUB_2.th21.{u} (And.intro @RLSUB_2.th30.{u} @RLSUB_2.th40.{u}))) (And.intro (And.intro
    @RLSUB_2.th41.{u} (And.intro @RLSUB_2.th61.{u} @RLSUB_2.th62.{u})) (And.intro @RLSUB_2.th63.{u}
    (And.intro @RLSUB_2.th64.{u} @RLSUB_2.th65.{u}))))

/-- Conjunction of the 11 frontier theorems of MIDSP_1. -/
theorem article_MIDSP_1 : ((((type_of% @MIDSP_1.th1.{u}) ∧ (type_of% @MIDSP_1.th2.{u})) ∧
    ((type_of% @MIDSP_1.th3.{u}) ∧ ((type_of% @MIDSP_1.th31.{u}) ∧
    (type_of% @MIDSP_1.vecNeg_unique.{u})))) ∧ (((type_of% @MIDSP_1.th52.{u}) ∧
    ((type_of% @MIDSP_1.complvect_isUnOp.{u}) ∧ (type_of% @MIDSP_1.complvect_apply.{u}))) ∧
    ((type_of% @MIDSP_1.th53.{u}) ∧ ((type_of% @MIDSP_1.th54.{u}) ∧ (type_of% @MIDSP_1.th55.{u})))))
    :=
  (And.intro (And.intro (And.intro @MIDSP_1.th1.{u} @MIDSP_1.th2.{u}) (And.intro @MIDSP_1.th3.{u}
    (And.intro @MIDSP_1.th31.{u} @MIDSP_1.vecNeg_unique.{u}))) (And.intro (And.intro
    @MIDSP_1.th52.{u} (And.intro @MIDSP_1.complvect_isUnOp.{u} @MIDSP_1.complvect_apply.{u}))
    (And.intro @MIDSP_1.th53.{u} (And.intro @MIDSP_1.th54.{u} @MIDSP_1.th55.{u}))))

/-- Conjunction of the 10 frontier theorems of FUNCSDOM. -/
theorem article_FUNCSDOM : ((((type_of% @FUNCSDOM.th1.{u}) ∧ (type_of% @FUNCSDOM.th2.{u})) ∧
    ((type_of% @FUNCSDOM.th3.{u}) ∧ ((type_of% @FUNCSDOM.th4.{u}) ∧ (type_of% @FUNCSDOM.th19.{u}))))
    ∧ (((type_of% @FUNCSDOM.th21.{u}) ∧ (type_of% @FUNCSDOM.th23.{u})) ∧
    ((type_of% @FUNCSDOM.th24.{u}) ∧ ((type_of% @FUNCSDOM.th27.{u}) ∧
    (type_of% @FUNCSDOM.RAlgebra_isAlgebra.{u}))))) :=
  (And.intro (And.intro (And.intro @FUNCSDOM.th1.{u} @FUNCSDOM.th2.{u}) (And.intro @FUNCSDOM.th3.{u}
    (And.intro @FUNCSDOM.th4.{u} @FUNCSDOM.th19.{u}))) (And.intro (And.intro @FUNCSDOM.th21.{u}
    @FUNCSDOM.th23.{u}) (And.intro @FUNCSDOM.th24.{u} (And.intro @FUNCSDOM.th27.{u}
    @FUNCSDOM.RAlgebra_isAlgebra.{u}))))

/-- Conjunction of the 21 frontier theorems of VECTSP_2. -/
theorem article_VECTSP_2 : (((((type_of% @VECTSP_2.th1.{u}) ∧ (type_of% @VECTSP_2.th4.{u})) ∧
    ((type_of% @VECTSP_2.div_isElement.{u}) ∧ ((type_of% @VECTSP_2.th12.{u}) ∧
    (type_of% @VECTSP_2.th16.{u})))) ∧ (((type_of% @VECTSP_2.th17.{u}) ∧
    (type_of% @VECTSP_2.th18.{u})) ∧ ((type_of% @VECTSP_2.th20.{u}) ∧ ((type_of% @VECTSP_2.th21.{u})
    ∧ (type_of% @VECTSP_2.th22.{u}))))) ∧ ((((type_of% @VECTSP_2.th23.{u}) ∧
    (type_of% @VECTSP_2.LeftModule_isLeftMod.{u})) ∧
    ((type_of% @VECTSP_2.RightModule_isRightMod.{u}) ∧ ((type_of% @VECTSP_2.th25.{u}) ∧
    (type_of% @VECTSP_2.th26.{u})))) ∧ (((type_of% @VECTSP_2.th28.{u}) ∧
    ((type_of% @VECTSP_2.th29.{u}) ∧ (type_of% @VECTSP_2.th30.{u}))) ∧
    ((type_of% @VECTSP_2.th33.{u}) ∧ ((type_of% @VECTSP_2.th35.{u}) ∧
    (type_of% @VECTSP_2.th36.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @VECTSP_2.th1.{u} @VECTSP_2.th4.{u}) (And.intro
    @VECTSP_2.div_isElement.{u} (And.intro @VECTSP_2.th12.{u} @VECTSP_2.th16.{u}))) (And.intro
    (And.intro @VECTSP_2.th17.{u} @VECTSP_2.th18.{u}) (And.intro @VECTSP_2.th20.{u} (And.intro
    @VECTSP_2.th21.{u} @VECTSP_2.th22.{u})))) (And.intro (And.intro (And.intro @VECTSP_2.th23.{u}
    @VECTSP_2.LeftModule_isLeftMod.{u}) (And.intro @VECTSP_2.RightModule_isRightMod.{u} (And.intro
    @VECTSP_2.th25.{u} @VECTSP_2.th26.{u}))) (And.intro (And.intro @VECTSP_2.th28.{u} (And.intro
    @VECTSP_2.th29.{u} @VECTSP_2.th30.{u})) (And.intro @VECTSP_2.th33.{u} (And.intro
    @VECTSP_2.th35.{u} @VECTSP_2.th36.{u})))))

/-- Conjunction of the 20 frontier theorems of FILTER_0. -/
theorem article_FILTER_0 : (((((type_of% @FILTER_0.th1.{u}) ∧ (type_of% @FILTER_0.th2.{u})) ∧
    ((type_of% @FILTER_0.th3.{u}) ∧ ((type_of% @FILTER_0.th12.{u}) ∧
    (type_of% @FILTER_0.th13.{u})))) ∧ (((type_of% @FILTER_0.th31.{u}) ∧
    (type_of% @FILTER_0.th32.{u})) ∧ ((type_of% @FILTER_0.th39.{u}) ∧ ((type_of% @FILTER_0.th45.{u})
    ∧ (type_of% @FILTER_0.th47.{u}))))) ∧ ((((type_of% @FILTER_0.th48.{u}) ∧
    (type_of% @FILTER_0.th53.{u})) ∧ ((type_of% @FILTER_0.th55.{u}) ∧ ((type_of% @FILTER_0.th60.{u})
    ∧ (type_of% @FILTER_0.th69.{u})))) ∧ (((type_of% @FILTER_0.th70.{u}) ∧
    (type_of% @FILTER_0.th71.{u})) ∧ ((type_of% @FILTER_0.th72.{u}) ∧ ((type_of% @FILTER_0.th73.{u})
    ∧ (type_of% @FILTER_0.th74.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @FILTER_0.th1.{u} @FILTER_0.th2.{u}) (And.intro
    @FILTER_0.th3.{u} (And.intro @FILTER_0.th12.{u} @FILTER_0.th13.{u}))) (And.intro (And.intro
    @FILTER_0.th31.{u} @FILTER_0.th32.{u}) (And.intro @FILTER_0.th39.{u} (And.intro
    @FILTER_0.th45.{u} @FILTER_0.th47.{u})))) (And.intro (And.intro (And.intro @FILTER_0.th48.{u}
    @FILTER_0.th53.{u}) (And.intro @FILTER_0.th55.{u} (And.intro @FILTER_0.th60.{u}
    @FILTER_0.th69.{u}))) (And.intro (And.intro @FILTER_0.th70.{u} @FILTER_0.th71.{u}) (And.intro
    @FILTER_0.th72.{u} (And.intro @FILTER_0.th73.{u} @FILTER_0.th74.{u})))))

/-- Conjunction of the 33 frontier theorems of LATTICE2. -/
theorem article_LATTICE2 : ((((((type_of% @LATTICE2.th3.{u}) ∧ (type_of% @LATTICE2.th8.{u})) ∧
    ((type_of% @LATTICE2.th9.{u}) ∧ (type_of% @LATTICE2.th10.{u}))) ∧
    (((type_of% @LATTICE2.th12.{u}) ∧ (type_of% @LATTICE2.th21.{u})) ∧
    ((type_of% @LATTICE2.th24.{u}) ∧ (type_of% @LATTICE2.th25.{u})))) ∧
    ((((type_of% @LATTICE2.th31.{u}) ∧ (type_of% @LATTICE2.th33.{u})) ∧
    ((type_of% @LATTICE2.th36.{u}) ∧ (type_of% @LATTICE2.th37.{u}))) ∧
    (((type_of% @LATTICE2.th42.{u}) ∧ (type_of% @LATTICE2.th43.{u})) ∧
    ((type_of% @LATTICE2.th44.{u}) ∧ (type_of% @LATTICE2.th45.{u}))))) ∧
    (((((type_of% @LATTICE2.th47.{u}) ∧ (type_of% @LATTICE2.th48.{u})) ∧
    ((type_of% @LATTICE2.th49.{u}) ∧ (type_of% @LATTICE2.th50.{u}))) ∧
    (((type_of% @LATTICE2.th55.{u}) ∧ (type_of% @LATTICE2.th57.{u})) ∧
    ((type_of% @LATTICE2.th58.{u}) ∧ (type_of% @LATTICE2.th60.{u})))) ∧
    ((((type_of% @LATTICE2.th61.{u}) ∧ (type_of% @LATTICE2.th62.{u})) ∧
    ((type_of% @LATTICE2.th63.{u}) ∧ (type_of% @LATTICE2.th65.{u}))) ∧
    (((type_of% @LATTICE2.th66.{u}) ∧ (type_of% @LATTICE2.th67.{u})) ∧
    ((type_of% @LATTICE2.th68.{u}) ∧ ((type_of% @LATTICE2.finite_isBounded.{u}) ∧
    (type_of% @LATTICE2.distributive_finite_isHeyting.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @LATTICE2.th3.{u} @LATTICE2.th8.{u})
    (And.intro @LATTICE2.th9.{u} @LATTICE2.th10.{u})) (And.intro (And.intro @LATTICE2.th12.{u}
    @LATTICE2.th21.{u}) (And.intro @LATTICE2.th24.{u} @LATTICE2.th25.{u}))) (And.intro (And.intro
    (And.intro @LATTICE2.th31.{u} @LATTICE2.th33.{u}) (And.intro @LATTICE2.th36.{u}
    @LATTICE2.th37.{u})) (And.intro (And.intro @LATTICE2.th42.{u} @LATTICE2.th43.{u}) (And.intro
    @LATTICE2.th44.{u} @LATTICE2.th45.{u})))) (And.intro (And.intro (And.intro (And.intro
    @LATTICE2.th47.{u} @LATTICE2.th48.{u}) (And.intro @LATTICE2.th49.{u} @LATTICE2.th50.{u}))
    (And.intro (And.intro @LATTICE2.th55.{u} @LATTICE2.th57.{u}) (And.intro @LATTICE2.th58.{u}
    @LATTICE2.th60.{u}))) (And.intro (And.intro (And.intro @LATTICE2.th61.{u} @LATTICE2.th62.{u})
    (And.intro @LATTICE2.th63.{u} @LATTICE2.th65.{u})) (And.intro (And.intro @LATTICE2.th66.{u}
    @LATTICE2.th67.{u}) (And.intro @LATTICE2.th68.{u} (And.intro @LATTICE2.finite_isBounded.{u}
    @LATTICE2.distributive_finite_isHeyting.{u}))))))

/-- Conjunction of the 30 frontier theorems of RLVECT_2. -/
theorem article_RLVECT_2 : (((((type_of% @RLVECT_2.th1.{u}) ∧ ((type_of% @RLVECT_2.th3.{u}) ∧
    (type_of% @RLVECT_2.SumSet_def2.{u}))) ∧ (((type_of% @RLVECT_2.th8.{u}) ∧
    (type_of% @RLVECT_2.th11.{u})) ∧ ((type_of% @RLVECT_2.th14.{u}) ∧
    (type_of% @RLVECT_2.th15.{u})))) ∧ ((((type_of% @RLVECT_2.th18.{u}) ∧
    (type_of% @RLVECT_2.th17.{u})) ∧ ((type_of% @RLVECT_2.th24.{u}) ∧
    (type_of% @RLVECT_2.th25.{u}))) ∧ (((type_of% @RLVECT_2.th26.{u}) ∧
    (type_of% @RLVECT_2.th27.{u})) ∧ ((type_of% @RLVECT_2.th28.{u}) ∧
    (type_of% @RLVECT_2.th34.{u}))))) ∧ ((((type_of% @RLVECT_2.th50.{u}) ∧
    ((type_of% @RLVECT_2.th53.{u}) ∧ (type_of% @RLVECT_2.th56.{u}))) ∧
    (((type_of% @RLVECT_2.th58.{u}) ∧ (type_of% @RLVECT_2.th59.{u})) ∧
    ((type_of% @RLVECT_2.th60.{u}) ∧ (type_of% @RLVECT_2.th61.{u})))) ∧
    ((((type_of% @RLVECT_2.th65.{u}) ∧ (type_of% @RLVECT_2.LC_RLSpace_sub_isSubspace.{u})) ∧
    ((type_of% @RLVECT_2.mem_LC_RLSpace_sub_iff.{u}) ∧ (type_of% @RLVECT_2.th67.{u}))) ∧
    (((type_of% @RLVECT_2.th68.{u}) ∧ (type_of% @RLVECT_2.th69.{u})) ∧
    ((type_of% @RLVECT_2.th70.{u}) ∧ (type_of% @RLVECT_2.th71.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @RLVECT_2.th1.{u} (And.intro @RLVECT_2.th3.{u}
    @RLVECT_2.SumSet_def2.{u})) (And.intro (And.intro @RLVECT_2.th8.{u} @RLVECT_2.th11.{u})
    (And.intro @RLVECT_2.th14.{u} @RLVECT_2.th15.{u}))) (And.intro (And.intro (And.intro
    @RLVECT_2.th18.{u} @RLVECT_2.th17.{u}) (And.intro @RLVECT_2.th24.{u} @RLVECT_2.th25.{u}))
    (And.intro (And.intro @RLVECT_2.th26.{u} @RLVECT_2.th27.{u}) (And.intro @RLVECT_2.th28.{u}
    @RLVECT_2.th34.{u})))) (And.intro (And.intro (And.intro @RLVECT_2.th50.{u} (And.intro
    @RLVECT_2.th53.{u} @RLVECT_2.th56.{u})) (And.intro (And.intro @RLVECT_2.th58.{u}
    @RLVECT_2.th59.{u}) (And.intro @RLVECT_2.th60.{u} @RLVECT_2.th61.{u}))) (And.intro (And.intro
    (And.intro @RLVECT_2.th65.{u} @RLVECT_2.LC_RLSpace_sub_isSubspace.{u}) (And.intro
    @RLVECT_2.mem_LC_RLSpace_sub_iff.{u} @RLVECT_2.th67.{u})) (And.intro (And.intro
    @RLVECT_2.th68.{u} @RLVECT_2.th69.{u}) (And.intro @RLVECT_2.th70.{u} @RLVECT_2.th71.{u})))))

/-- Conjunction of the 24 frontier theorems of METRIC_1. -/
theorem article_METRIC_1 : (((((type_of% @METRIC_1.th3.{u}) ∧
    ((type_of% @METRIC_1.DiscreteSpace_isMetrSpace.{u}) ∧ (type_of% @METRIC_1.cl_Ball_sub.{u}))) ∧
    ((type_of% @METRIC_1.Sphere_sub.{u}) ∧ ((type_of% @METRIC_1.th12.{u}) ∧
    (type_of% @METRIC_1.th13.{u})))) ∧ (((type_of% @METRIC_1.th16.{u}) ∧
    ((type_of% @METRIC_1.th17.{u}) ∧ (type_of% @METRIC_1.th18.{u}))) ∧
    ((type_of% @METRIC_1.th19.{u}) ∧ ((type_of% @METRIC_1.th20.{u}) ∧
    (type_of% @METRIC_1.th21.{u}))))) ∧ ((((type_of% @METRIC_1.th22.{u}) ∧
    ((type_of% @METRIC_1.th23.{u}) ∧ (type_of% @METRIC_1.th25.{u}))) ∧
    ((type_of% @METRIC_1.trivialMetrSpace_isUltra.{u}) ∧
    ((type_of% @METRIC_1.metrSpace_isStrongDiscerning.{u}) ∧
    (type_of% @METRIC_1.ultraMetricSpace_isMetrSpace.{u})))) ∧
    (((type_of% @METRIC_1.ZeroSpace_isPseudoMetricSpace.{u}) ∧ ((type_of% @METRIC_1.th30.{u}) ∧
    (type_of% @METRIC_1.th31.{u}))) ∧ ((type_of% @METRIC_1.th32.{u}) ∧
    ((type_of% @METRIC_1.close_dist_Segment_sub.{u}) ∧ (type_of% @METRIC_1.th34.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @METRIC_1.th3.{u} (And.intro
    @METRIC_1.DiscreteSpace_isMetrSpace.{u} @METRIC_1.cl_Ball_sub.{u})) (And.intro
    @METRIC_1.Sphere_sub.{u} (And.intro @METRIC_1.th12.{u} @METRIC_1.th13.{u}))) (And.intro
    (And.intro @METRIC_1.th16.{u} (And.intro @METRIC_1.th17.{u} @METRIC_1.th18.{u})) (And.intro
    @METRIC_1.th19.{u} (And.intro @METRIC_1.th20.{u} @METRIC_1.th21.{u})))) (And.intro (And.intro
    (And.intro @METRIC_1.th22.{u} (And.intro @METRIC_1.th23.{u} @METRIC_1.th25.{u})) (And.intro
    @METRIC_1.trivialMetrSpace_isUltra.{u} (And.intro @METRIC_1.metrSpace_isStrongDiscerning.{u}
    @METRIC_1.ultraMetricSpace_isMetrSpace.{u}))) (And.intro (And.intro
    @METRIC_1.ZeroSpace_isPseudoMetricSpace.{u} (And.intro @METRIC_1.th30.{u} @METRIC_1.th31.{u}))
    (And.intro @METRIC_1.th32.{u} (And.intro @METRIC_1.close_dist_Segment_sub.{u}
    @METRIC_1.th34.{u})))))

/-- Conjunction of the 9 frontier theorems of REAL_LAT. -/
theorem article_REAL_LAT : ((((type_of% @REAL_LAT.Real_Lattice_isDistributiveLattice.{u}) ∧
    (type_of% @REAL_LAT.th21.{u})) ∧ ((type_of% @REAL_LAT.th22.{u}) ∧
    (type_of% @REAL_LAT.th23.{u}))) ∧ (((type_of% @REAL_LAT.th24.{u}) ∧
    (type_of% @REAL_LAT.th25.{u})) ∧ ((type_of% @REAL_LAT.th26.{u}) ∧ ((type_of% @REAL_LAT.th27.{u})
    ∧ (type_of% @REAL_LAT.th28.{u}))))) :=
  (And.intro (And.intro (And.intro @REAL_LAT.Real_Lattice_isDistributiveLattice.{u}
    @REAL_LAT.th21.{u}) (And.intro @REAL_LAT.th22.{u} @REAL_LAT.th23.{u})) (And.intro (And.intro
    @REAL_LAT.th24.{u} @REAL_LAT.th25.{u}) (And.intro @REAL_LAT.th26.{u} (And.intro
    @REAL_LAT.th27.{u} @REAL_LAT.th28.{u}))))

/-- Conjunction of the 18 frontier theorems of CAT_2. -/
theorem article_CAT_2 : (((((type_of% @CAT_2.th5.{u}) ∧ (type_of% @CAT_2.Funct_isFunctorDomain.{u}))
    ∧ ((type_of% @CAT_2.th10.{u}) ∧ (type_of% @CAT_2.th12.{u}))) ∧ (((type_of% @CAT_2.th16.{u}) ∧
    (type_of% @CAT_2.th18.{u})) ∧ ((type_of% @CAT_2.th22.{u}) ∧ ((type_of% @CAT_2.th23.{u}) ∧
    (type_of% @CAT_2.th30.{u}))))) ∧ ((((type_of% @CAT_2.th33.{u}) ∧ (type_of% @CAT_2.th37.{u})) ∧
    ((type_of% @CAT_2.th39.{u}) ∧ (type_of% @CAT_2.th40.{u}))) ∧ (((type_of% @CAT_2.th41.{u}) ∧
    (type_of% @CAT_2.th44.{u})) ∧ ((type_of% @CAT_2.th45.{u}) ∧ ((type_of% @CAT_2.th47.{u}) ∧
    (type_of% @CAT_2.th50.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @CAT_2.th5.{u} @CAT_2.Funct_isFunctorDomain.{u})
    (And.intro @CAT_2.th10.{u} @CAT_2.th12.{u})) (And.intro (And.intro @CAT_2.th16.{u}
    @CAT_2.th18.{u}) (And.intro @CAT_2.th22.{u} (And.intro @CAT_2.th23.{u} @CAT_2.th30.{u}))))
    (And.intro (And.intro (And.intro @CAT_2.th33.{u} @CAT_2.th37.{u}) (And.intro @CAT_2.th39.{u}
    @CAT_2.th40.{u})) (And.intro (And.intro @CAT_2.th41.{u} @CAT_2.th44.{u}) (And.intro
    @CAT_2.th45.{u} (And.intro @CAT_2.th47.{u} @CAT_2.th50.{u})))))

/-- Conjunction of the 8 frontier theorems of RLVECT_3. -/
theorem article_RLVECT_3 : ((((type_of% @RLVECT_3.th9.{u}) ∧ (type_of% @RLVECT_3.th11.{u})) ∧
    ((type_of% @RLVECT_3.th12.{u}) ∧ (type_of% @RLVECT_3.th19.{u}))) ∧
    (((type_of% @RLVECT_3.th27.{u}) ∧ (type_of% @RLVECT_3.th28.{u})) ∧
    ((type_of% @RLVECT_3.th29.{u}) ∧ (type_of% @RLVECT_3.th34.{u})))) :=
  (And.intro (And.intro (And.intro @RLVECT_3.th9.{u} @RLVECT_3.th11.{u}) (And.intro
    @RLVECT_3.th12.{u} @RLVECT_3.th19.{u})) (And.intro (And.intro @RLVECT_3.th27.{u}
    @RLVECT_3.th28.{u}) (And.intro @RLVECT_3.th29.{u} @RLVECT_3.th34.{u})))

/-- Conjunction of the 68 frontier theorems of GROUP_2. -/
theorem article_GROUP_2 : (((((((type_of% @GROUP_2.th1.{u}) ∧ (type_of% @GROUP_2.th4.{u})) ∧
    ((type_of% @GROUP_2.th6.{u}) ∧ (type_of% @GROUP_2.th7.{u}))) ∧ (((type_of% @GROUP_2.th14.{u}) ∧
    (type_of% @GROUP_2.th15.{u})) ∧ ((type_of% @GROUP_2.th20.{u}) ∧ (type_of% @GROUP_2.th21.{u}))))
    ∧ ((((type_of% @GROUP_2.th26.{u}) ∧ (type_of% @GROUP_2.th29.{u})) ∧
    ((type_of% @GROUP_2.th30.{u}) ∧ (type_of% @GROUP_2.th31.{u}))) ∧ (((type_of% @GROUP_2.th35.{u})
    ∧ (type_of% @GROUP_2.th40.{u})) ∧ ((type_of% @GROUP_2.th42.{u}) ∧ ((type_of% @GROUP_2.th47.{u})
    ∧ (type_of% @GROUP_2.th49.{u})))))) ∧ (((((type_of% @GROUP_2.th53.{u}) ∧
    (type_of% @GROUP_2.th58.{u})) ∧ ((type_of% @GROUP_2.th60.{u}) ∧ (type_of% @GROUP_2.th62.{u}))) ∧
    (((type_of% @GROUP_2.th64.{u}) ∧ (type_of% @GROUP_2.th66.{u})) ∧ ((type_of% @GROUP_2.th67.{u}) ∧
    (type_of% @GROUP_2.th68.{u})))) ∧ ((((type_of% @GROUP_2.th71.{u}) ∧
    (type_of% @GROUP_2.th72.{u})) ∧ ((type_of% @GROUP_2.th73.{u}) ∧ (type_of% @GROUP_2.th74.{u}))) ∧
    (((type_of% @GROUP_2.th75.{u}) ∧ (type_of% @GROUP_2.th79.{u})) ∧ ((type_of% @GROUP_2.th80.{u}) ∧
    ((type_of% @GROUP_2.th81.{u}) ∧ (type_of% @GROUP_2.th82.{u}))))))) ∧
    ((((((type_of% @GROUP_2.th86.{u}) ∧ (type_of% @GROUP_2.th87.{u})) ∧
    ((type_of% @GROUP_2.th89.{u}) ∧ (type_of% @GROUP_2.th92.{u}))) ∧ (((type_of% @GROUP_2.th93.{u})
    ∧ (type_of% @GROUP_2.th94.{u})) ∧ ((type_of% @GROUP_2.th95.{u}) ∧
    (type_of% @GROUP_2.th96.{u})))) ∧ ((((type_of% @GROUP_2.th97.{u}) ∧
    (type_of% @GROUP_2.th98.{u})) ∧ ((type_of% @GROUP_2.th99.{u}) ∧ (type_of% @GROUP_2.th100.{u})))
    ∧ (((type_of% @GROUP_2.th101.{u}) ∧ (type_of% @GROUP_2.th102.{u})) ∧
    ((type_of% @GROUP_2.th106.{u}) ∧ ((type_of% @GROUP_2.th112.{u}) ∧
    (type_of% @GROUP_2.th117.{u})))))) ∧ (((((type_of% @GROUP_2.th118.{u}) ∧
    (type_of% @GROUP_2.th121.{u})) ∧ ((type_of% @GROUP_2.th123.{u}) ∧
    (type_of% @GROUP_2.th124.{u}))) ∧ (((type_of% @GROUP_2.th125.{u}) ∧
    (type_of% @GROUP_2.th126.{u})) ∧ ((type_of% @GROUP_2.th127.{u}) ∧
    (type_of% @GROUP_2.th130.{u})))) ∧ ((((type_of% @GROUP_2.th140.{u}) ∧
    (type_of% @GROUP_2.th141.{u})) ∧ ((type_of% @GROUP_2.th143.{u}) ∧
    (type_of% @GROUP_2.th144.{u}))) ∧ (((type_of% @GROUP_2.th149.{u}) ∧
    (type_of% @GROUP_2.th150.{u})) ∧ ((type_of% @GROUP_2.th151.{u}) ∧ ((type_of% @GROUP_2.th153.{u})
    ∧ (type_of% @GROUP_2.th155.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @GROUP_2.th1.{u}
    @GROUP_2.th4.{u}) (And.intro @GROUP_2.th6.{u} @GROUP_2.th7.{u})) (And.intro (And.intro
    @GROUP_2.th14.{u} @GROUP_2.th15.{u}) (And.intro @GROUP_2.th20.{u} @GROUP_2.th21.{u})))
    (And.intro (And.intro (And.intro @GROUP_2.th26.{u} @GROUP_2.th29.{u}) (And.intro
    @GROUP_2.th30.{u} @GROUP_2.th31.{u})) (And.intro (And.intro @GROUP_2.th35.{u} @GROUP_2.th40.{u})
    (And.intro @GROUP_2.th42.{u} (And.intro @GROUP_2.th47.{u} @GROUP_2.th49.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @GROUP_2.th53.{u} @GROUP_2.th58.{u}) (And.intro
    @GROUP_2.th60.{u} @GROUP_2.th62.{u})) (And.intro (And.intro @GROUP_2.th64.{u} @GROUP_2.th66.{u})
    (And.intro @GROUP_2.th67.{u} @GROUP_2.th68.{u}))) (And.intro (And.intro (And.intro
    @GROUP_2.th71.{u} @GROUP_2.th72.{u}) (And.intro @GROUP_2.th73.{u} @GROUP_2.th74.{u})) (And.intro
    (And.intro @GROUP_2.th75.{u} @GROUP_2.th79.{u}) (And.intro @GROUP_2.th80.{u} (And.intro
    @GROUP_2.th81.{u} @GROUP_2.th82.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @GROUP_2.th86.{u} @GROUP_2.th87.{u}) (And.intro @GROUP_2.th89.{u} @GROUP_2.th92.{u})) (And.intro
    (And.intro @GROUP_2.th93.{u} @GROUP_2.th94.{u}) (And.intro @GROUP_2.th95.{u}
    @GROUP_2.th96.{u}))) (And.intro (And.intro (And.intro @GROUP_2.th97.{u} @GROUP_2.th98.{u})
    (And.intro @GROUP_2.th99.{u} @GROUP_2.th100.{u})) (And.intro (And.intro @GROUP_2.th101.{u}
    @GROUP_2.th102.{u}) (And.intro @GROUP_2.th106.{u} (And.intro @GROUP_2.th112.{u}
    @GROUP_2.th117.{u}))))) (And.intro (And.intro (And.intro (And.intro @GROUP_2.th118.{u}
    @GROUP_2.th121.{u}) (And.intro @GROUP_2.th123.{u} @GROUP_2.th124.{u})) (And.intro (And.intro
    @GROUP_2.th125.{u} @GROUP_2.th126.{u}) (And.intro @GROUP_2.th127.{u} @GROUP_2.th130.{u})))
    (And.intro (And.intro (And.intro @GROUP_2.th140.{u} @GROUP_2.th141.{u}) (And.intro
    @GROUP_2.th143.{u} @GROUP_2.th144.{u})) (And.intro (And.intro @GROUP_2.th149.{u}
    @GROUP_2.th150.{u}) (And.intro @GROUP_2.th151.{u} (And.intro @GROUP_2.th153.{u}
    @GROUP_2.th155.{u})))))))

/-- Conjunction of the 36 frontier theorems of VECTSP_4. -/
theorem article_VECTSP_4 : ((((((type_of% @VECTSP_4.th3.{u}) ∧ (type_of% @VECTSP_4.th5.{u})) ∧
    ((type_of% @VECTSP_4.th6.{u}) ∧ (type_of% @VECTSP_4.th8.{u}))) ∧ (((type_of% @VECTSP_4.th9.{u})
    ∧ (type_of% @VECTSP_4.th10.{u})) ∧ ((type_of% @VECTSP_4.th11.{u}) ∧
    ((type_of% @VECTSP_4.th16.{u}) ∧ (type_of% @VECTSP_4.th18.{u}))))) ∧
    ((((type_of% @VECTSP_4.th19.{u}) ∧ (type_of% @VECTSP_4.th28.{u})) ∧
    ((type_of% @VECTSP_4.th37.{u}) ∧ (type_of% @VECTSP_4.th38.{u}))) ∧
    (((type_of% @VECTSP_4.th40.{u}) ∧ (type_of% @VECTSP_4.th41.{u})) ∧
    ((type_of% @VECTSP_4.th50.{u}) ∧ ((type_of% @VECTSP_4.th52.{u}) ∧
    (type_of% @VECTSP_4.th54.{u})))))) ∧ (((((type_of% @VECTSP_4.th56.{u}) ∧
    (type_of% @VECTSP_4.th57.{u})) ∧ ((type_of% @VECTSP_4.th58.{u}) ∧
    (type_of% @VECTSP_4.th59.{u}))) ∧ (((type_of% @VECTSP_4.th61.{u}) ∧
    (type_of% @VECTSP_4.th68.{u})) ∧ ((type_of% @VECTSP_4.th69.{u}) ∧ ((type_of% @VECTSP_4.th70.{u})
    ∧ (type_of% @VECTSP_4.th71.{u}))))) ∧ ((((type_of% @VECTSP_4.th72.{u}) ∧
    (type_of% @VECTSP_4.th73.{u})) ∧ ((type_of% @VECTSP_4.th74.{u}) ∧
    (type_of% @VECTSP_4.th75.{u}))) ∧ (((type_of% @VECTSP_4.th76.{u}) ∧
    (type_of% @VECTSP_4.th78.{u})) ∧ ((type_of% @VECTSP_4.th79.{u}) ∧ ((type_of% @VECTSP_4.th80.{u})
    ∧ (type_of% @VECTSP_4.th81.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @VECTSP_4.th3.{u} @VECTSP_4.th5.{u})
    (And.intro @VECTSP_4.th6.{u} @VECTSP_4.th8.{u})) (And.intro (And.intro @VECTSP_4.th9.{u}
    @VECTSP_4.th10.{u}) (And.intro @VECTSP_4.th11.{u} (And.intro @VECTSP_4.th16.{u}
    @VECTSP_4.th18.{u})))) (And.intro (And.intro (And.intro @VECTSP_4.th19.{u} @VECTSP_4.th28.{u})
    (And.intro @VECTSP_4.th37.{u} @VECTSP_4.th38.{u})) (And.intro (And.intro @VECTSP_4.th40.{u}
    @VECTSP_4.th41.{u}) (And.intro @VECTSP_4.th50.{u} (And.intro @VECTSP_4.th52.{u}
    @VECTSP_4.th54.{u}))))) (And.intro (And.intro (And.intro (And.intro @VECTSP_4.th56.{u}
    @VECTSP_4.th57.{u}) (And.intro @VECTSP_4.th58.{u} @VECTSP_4.th59.{u})) (And.intro (And.intro
    @VECTSP_4.th61.{u} @VECTSP_4.th68.{u}) (And.intro @VECTSP_4.th69.{u} (And.intro
    @VECTSP_4.th70.{u} @VECTSP_4.th71.{u})))) (And.intro (And.intro (And.intro @VECTSP_4.th72.{u}
    @VECTSP_4.th73.{u}) (And.intro @VECTSP_4.th74.{u} @VECTSP_4.th75.{u})) (And.intro (And.intro
    @VECTSP_4.th76.{u} @VECTSP_4.th78.{u}) (And.intro @VECTSP_4.th79.{u} (And.intro
    @VECTSP_4.th80.{u} @VECTSP_4.th81.{u}))))))

/-- Conjunction of the 27 frontier theorems of VECTSP_5. -/
theorem article_VECTSP_5 : (((((type_of% @VECTSP_5.subAdd_carrier.{u}) ∧
    ((type_of% @VECTSP_5.th4.{u}) ∧ (type_of% @VECTSP_5.th12.{u}))) ∧ ((type_of% @VECTSP_5.th13.{u})
    ∧ ((type_of% @VECTSP_5.th17.{u}) ∧ (type_of% @VECTSP_5.th18.{u})))) ∧
    (((type_of% @VECTSP_5.th19.{u}) ∧ ((type_of% @VECTSP_5.th22.{u}) ∧
    (type_of% @VECTSP_5.th23.{u}))) ∧ (((type_of% @VECTSP_5.th29.{u}) ∧
    (type_of% @VECTSP_5.th31.{u})) ∧ ((type_of% @VECTSP_5.th32.{u}) ∧
    (type_of% @VECTSP_5.th33.{u}))))) ∧ ((((type_of% @VECTSP_5.th34.{u}) ∧
    ((type_of% @VECTSP_5.th35.{u}) ∧ (type_of% @VECTSP_5.th43.{u}))) ∧
    (((type_of% @VECTSP_5.th44.{u}) ∧ (type_of% @VECTSP_5.th45.{u})) ∧
    ((type_of% @VECTSP_5.th46.{u}) ∧ (type_of% @VECTSP_5.th49.{u})))) ∧
    (((type_of% @VECTSP_5.th52.{u}) ∧ ((type_of% @VECTSP_5.th53.{u}) ∧
    (type_of% @VECTSP_5.th54.{u}))) ∧ (((type_of% @VECTSP_5.th55.{u}) ∧
    (type_of% @VECTSP_5.th56.{u})) ∧ ((type_of% @VECTSP_5.th61.{u}) ∧
    (type_of% @VECTSP_5.th62.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @VECTSP_5.subAdd_carrier.{u} (And.intro
    @VECTSP_5.th4.{u} @VECTSP_5.th12.{u})) (And.intro @VECTSP_5.th13.{u} (And.intro
    @VECTSP_5.th17.{u} @VECTSP_5.th18.{u}))) (And.intro (And.intro @VECTSP_5.th19.{u} (And.intro
    @VECTSP_5.th22.{u} @VECTSP_5.th23.{u})) (And.intro (And.intro @VECTSP_5.th29.{u}
    @VECTSP_5.th31.{u}) (And.intro @VECTSP_5.th32.{u} @VECTSP_5.th33.{u})))) (And.intro (And.intro
    (And.intro @VECTSP_5.th34.{u} (And.intro @VECTSP_5.th35.{u} @VECTSP_5.th43.{u})) (And.intro
    (And.intro @VECTSP_5.th44.{u} @VECTSP_5.th45.{u}) (And.intro @VECTSP_5.th46.{u}
    @VECTSP_5.th49.{u}))) (And.intro (And.intro @VECTSP_5.th52.{u} (And.intro @VECTSP_5.th53.{u}
    @VECTSP_5.th54.{u})) (And.intro (And.intro @VECTSP_5.th55.{u} @VECTSP_5.th56.{u}) (And.intro
    @VECTSP_5.th61.{u} @VECTSP_5.th62.{u})))))

/-- Conjunction of the 5 frontier theorems of NORMSP_0. -/
theorem article_NORMSP_0 : (((type_of% @NORMSP_0.normFun_partFunc_iff.{u}) ∧
    (type_of% @NORMSP_0.normFun_realSequence_iff.{u})) ∧
    ((type_of% @NORMSP_0.exists_nonempty_NZeroStr.{u}) ∧
    ((type_of% @NORMSP_0.exists_reflexive_discerning_NZeroStr.{u}) ∧
    (type_of% @NORMSP_0.norm_zero_eq_zero.{u})))) :=
  (And.intro (And.intro @NORMSP_0.normFun_partFunc_iff.{u} @NORMSP_0.normFun_realSequence_iff.{u})
    (And.intro @NORMSP_0.exists_nonempty_NZeroStr.{u} (And.intro
    @NORMSP_0.exists_reflexive_discerning_NZeroStr.{u} @NORMSP_0.norm_zero_eq_zero.{u})))

/-- Conjunction of the 14 frontier theorems of NORMSP_1. -/
theorem article_NORMSP_1 : ((((type_of% @NORMSP_1.exists_RealNormSpace.{u}) ∧
    ((type_of% @NORMSP_1.th5.{u}) ∧ (type_of% @NORMSP_1.th13.{u}))) ∧
    (((type_of% @NORMSP_1.th14.{u}) ∧ (type_of% @NORMSP_1.th15.{u})) ∧
    ((type_of% @NORMSP_1.th16.{u}) ∧ (type_of% @NORMSP_1.th17.{u})))) ∧
    (((type_of% @NORMSP_1.th18.{u}) ∧ ((type_of% @NORMSP_1.th23.{u}) ∧
    (type_of% @NORMSP_1.th24.{u}))) ∧ (((type_of% @NORMSP_1.th25.{u}) ∧
    (type_of% @NORMSP_1.th26.{u})) ∧ ((type_of% @NORMSP_1.th27.{u}) ∧
    (type_of% @NORMSP_1.th28.{u}))))) :=
  (And.intro (And.intro (And.intro @NORMSP_1.exists_RealNormSpace.{u} (And.intro @NORMSP_1.th5.{u}
    @NORMSP_1.th13.{u})) (And.intro (And.intro @NORMSP_1.th14.{u} @NORMSP_1.th15.{u}) (And.intro
    @NORMSP_1.th16.{u} @NORMSP_1.th17.{u}))) (And.intro (And.intro @NORMSP_1.th18.{u} (And.intro
    @NORMSP_1.th23.{u} @NORMSP_1.th24.{u})) (And.intro (And.intro @NORMSP_1.th25.{u}
    @NORMSP_1.th26.{u}) (And.intro @NORMSP_1.th27.{u} @NORMSP_1.th28.{u}))))

end MizarCCL.Capstone
