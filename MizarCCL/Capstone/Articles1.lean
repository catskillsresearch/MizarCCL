module

public import MizarCCL.HIDDEN
public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ENUMSET1
public import MizarCCL.XTUPLE_0
public import MizarCCL.XREGULAR
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.SETFAM_1
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.GRFUNC_1
public import MizarCCL.RELAT_2
public import MizarCCL.ORDINAL1
public import MizarCCL.WELLORD1
public import MizarCCL.RELSET_1
public import MizarCCL.PARTFUN1
public import MizarCCL.MCART_1
public import MizarCCL.WELLORD2
public import MizarCCL.FUNCT_2
public import MizarCCL.BINOP_1
public import MizarCCL.DOMAIN_1
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_4
public import MizarCCL.ORDINAL2
public import MizarCCL.ORDINAL3
public import MizarCCL.WELLSET1
public import MizarCCL.MULTOP_1
public import MizarCCL.SYSREL
public import MizarCCL.FINSET_1
public import MizarCCL.FINSUB_1
public import MizarCCL.ORDERS_1
public import MizarCCL.SETWISEO
public import MizarCCL.FRAENKEL
public import MizarCCL.CARD_1
public import MizarCCL.FUNCT_5
public import MizarCCL.PARTFUN2
public import MizarCCL.CLASSES1
public import MizarCCL.PBOOLE
public import MizarCCL.CARD_3
public import MizarCCL.FUNCT_6
public import MizarCCL.ARYTM_3
public import MizarCCL.ARYTM_2
public import MizarCCL.ARYTM_1
public import MizarCCL.NUMBERS
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XXREAL_0
public import MizarCCL.XREAL_0
public import MizarCCL.XCMPLX_1
public import MizarCCL.XREAL_1
public import MizarCCL.AXIOMS
public import MizarCCL.REAL_1
public import MizarCCL.SQUARE_1
public import MizarCCL.NAT_1
public import MizarCCL.INT_1
public import MizarCCL.RAT_1
public import MizarCCL.MEMBERED
public import MizarCCL.VALUED_0
public import MizarCCL.COMPLEX1
public import MizarCCL.ABSVALUE
public import MizarCCL.INT_2
public import MizarCCL.NAT_D
public import MizarCCL.BINOP_2
public import MizarCCL.XXREAL_1
public import MizarCCL.CARD_2
public import MizarCCL.XXREAL_2
public import MizarCCL.XXREAL_3
public import MizarCCL.MEMBER_1
public import MizarCCL.SUPINF_1
public import MizarCCL.QUIN_1
public import MizarCCL.REALSET1
public import MizarCCL.CLASSES2
public import MizarCCL.ORDINAL4
public import MizarCCL.FINSEQ_1
public import MizarCCL.RECDEF_1
public import MizarCCL.VALUED_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.SEQ_1
public import MizarCCL.COMSEQ_1
public import MizarCCL.XBOOLEAN
public import MizarCCL.EQREL_1
public import MizarCCL.COMSEQ_2
public import MizarCCL.SEQ_2
public import MizarCCL.FINSEQOP
public import MizarCCL.FINSEQ_3
public import MizarCCL.MARGREL1
public import MizarCCL.TOLER_1
public import MizarCCL.TREES_1
public import MizarCCL.FINSEQ_4

@[expose] public section

/-!
# Article capstones, part 1

Level 1 of the MizarCCL capstone pyramid.
-/

namespace MizarCCL.Capstone

universe u v w x y

/-- Conjunction of the 3 frontier theorems of HIDDEN. -/
theorem article_HIDDEN : ((type_of% @PreSet.equiv_iff.{u}) ∧
    ((type_of% @PreSet.mem_iff_of_equiv_left.{u}) ∧ (type_of% @TarskiSet.mem_eq.{u}))) :=
  (And.intro @PreSet.equiv_iff.{u} (And.intro @PreSet.mem_iff_of_equiv_left.{u}
    @TarskiSet.mem_eq.{u}))

/-- Conjunction of the 5 frontier theorems of TARSKI. -/
theorem article_TARSKI : (((type_of% @TARSKI.def3.{u}) ∧ (type_of% @TARSKI.def6.{u})) ∧
    ((type_of% @TARSKI.ulift_eq_iff.{u}) ∧ ((type_of% @TARSKI.ulift_mem_iff.{u}) ∧
    (type_of% @TARSKI.th3.{u})))) :=
  (And.intro (And.intro @TARSKI.def3.{u} @TARSKI.def6.{u}) (And.intro @TARSKI.ulift_eq_iff.{u}
    (And.intro @TARSKI.ulift_mem_iff.{u} @TARSKI.th3.{u})))

/-- Conjunction of the 10 frontier theorems of XBOOLE_0. -/
theorem article_XBOOLE_0 : ((((type_of% @XBOOLE_0.unionSet_unique.{u}) ∧
    (type_of% @XBOOLE_0.symmdiff_comm.{u})) ∧ ((type_of% @XBOOLE_0.ssubset_irrefl.{u}) ∧
    ((type_of% @XBOOLE_0.are_ccomparable_symm.{u}) ∧ (type_of% @XBOOLE_0.th2.{u})))) ∧
    (((type_of% @XBOOLE_0.nonempty_exists.{u}) ∧ (type_of% @XBOOLE_0.union_nonempty_right.{u})) ∧
    ((type_of% @XBOOLE_0.th4.{u}) ∧ ((type_of% @XBOOLE_0.sch_setEq.{u}) ∧
    (type_of% @XBOOLE_0.th6.{u}))))) :=
  (And.intro (And.intro (And.intro @XBOOLE_0.unionSet_unique.{u} @XBOOLE_0.symmdiff_comm.{u})
    (And.intro @XBOOLE_0.ssubset_irrefl.{u} (And.intro @XBOOLE_0.are_ccomparable_symm.{u}
    @XBOOLE_0.th2.{u}))) (And.intro (And.intro @XBOOLE_0.nonempty_exists.{u}
    @XBOOLE_0.union_nonempty_right.{u}) (And.intro @XBOOLE_0.th4.{u} (And.intro
    @XBOOLE_0.sch_setEq.{u} @XBOOLE_0.th6.{u}))))

/-- Conjunction of the 43 frontier theorems of XBOOLE_1. -/
theorem article_XBOOLE_1 : ((((((type_of% @XBOOLE_1.th5.{u}) ∧ (type_of% @XBOOLE_1.th10.{u})) ∧
    ((type_of% @XBOOLE_1.th11.{u}) ∧ ((type_of% @XBOOLE_1.th14.{u}) ∧
    (type_of% @XBOOLE_1.th20.{u})))) ∧ (((type_of% @XBOOLE_1.th22.{u}) ∧
    (type_of% @XBOOLE_1.th29.{u})) ∧ ((type_of% @XBOOLE_1.th31.{u}) ∧ ((type_of% @XBOOLE_1.th32.{u})
    ∧ (type_of% @XBOOLE_1.th35.{u}))))) ∧ ((((type_of% @XBOOLE_1.th46.{u}) ∧
    (type_of% @XBOOLE_1.th57.{u})) ∧ ((type_of% @XBOOLE_1.th59.{u}) ∧ ((type_of% @XBOOLE_1.th61.{u})
    ∧ (type_of% @XBOOLE_1.th64.{u})))) ∧ (((type_of% @XBOOLE_1.th66.{u}) ∧
    ((type_of% @XBOOLE_1.th69.{u}) ∧ (type_of% @XBOOLE_1.th71.{u}))) ∧
    ((type_of% @XBOOLE_1.th72.{u}) ∧ ((type_of% @XBOOLE_1.th74.{u}) ∧
    (type_of% @XBOOLE_1.th75.{u})))))) ∧ (((((type_of% @XBOOLE_1.th76.{u}) ∧
    (type_of% @XBOOLE_1.th77.{u})) ∧ ((type_of% @XBOOLE_1.th78.{u}) ∧ ((type_of% @XBOOLE_1.th80.{u})
    ∧ (type_of% @XBOOLE_1.th81.{u})))) ∧ (((type_of% @XBOOLE_1.th84.{u}) ∧
    ((type_of% @XBOOLE_1.th85.{u}) ∧ (type_of% @XBOOLE_1.th90.{u}))) ∧
    ((type_of% @XBOOLE_1.th92.{u}) ∧ ((type_of% @XBOOLE_1.th96.{u}) ∧
    (type_of% @XBOOLE_1.th97.{u}))))) ∧ ((((type_of% @XBOOLE_1.th99.{u}) ∧
    (type_of% @XBOOLE_1.th104.{u})) ∧ ((type_of% @XBOOLE_1.th107.{u}) ∧
    ((type_of% @XBOOLE_1.th108.{u}) ∧ (type_of% @XBOOLE_1.th110.{u})))) ∧
    (((type_of% @XBOOLE_1.th112.{u}) ∧ ((type_of% @XBOOLE_1.th113.{u}) ∧
    (type_of% @XBOOLE_1.th114.{u}))) ∧ ((type_of% @XBOOLE_1.th115.{u}) ∧
    ((type_of% @XBOOLE_1.th116.{u}) ∧ (type_of% @XBOOLE_1.th117.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @XBOOLE_1.th5.{u} @XBOOLE_1.th10.{u})
    (And.intro @XBOOLE_1.th11.{u} (And.intro @XBOOLE_1.th14.{u} @XBOOLE_1.th20.{u}))) (And.intro
    (And.intro @XBOOLE_1.th22.{u} @XBOOLE_1.th29.{u}) (And.intro @XBOOLE_1.th31.{u} (And.intro
    @XBOOLE_1.th32.{u} @XBOOLE_1.th35.{u})))) (And.intro (And.intro (And.intro @XBOOLE_1.th46.{u}
    @XBOOLE_1.th57.{u}) (And.intro @XBOOLE_1.th59.{u} (And.intro @XBOOLE_1.th61.{u}
    @XBOOLE_1.th64.{u}))) (And.intro (And.intro @XBOOLE_1.th66.{u} (And.intro @XBOOLE_1.th69.{u}
    @XBOOLE_1.th71.{u})) (And.intro @XBOOLE_1.th72.{u} (And.intro @XBOOLE_1.th74.{u}
    @XBOOLE_1.th75.{u}))))) (And.intro (And.intro (And.intro (And.intro @XBOOLE_1.th76.{u}
    @XBOOLE_1.th77.{u}) (And.intro @XBOOLE_1.th78.{u} (And.intro @XBOOLE_1.th80.{u}
    @XBOOLE_1.th81.{u}))) (And.intro (And.intro @XBOOLE_1.th84.{u} (And.intro @XBOOLE_1.th85.{u}
    @XBOOLE_1.th90.{u})) (And.intro @XBOOLE_1.th92.{u} (And.intro @XBOOLE_1.th96.{u}
    @XBOOLE_1.th97.{u})))) (And.intro (And.intro (And.intro @XBOOLE_1.th99.{u} @XBOOLE_1.th104.{u})
    (And.intro @XBOOLE_1.th107.{u} (And.intro @XBOOLE_1.th108.{u} @XBOOLE_1.th110.{u}))) (And.intro
    (And.intro @XBOOLE_1.th112.{u} (And.intro @XBOOLE_1.th113.{u} @XBOOLE_1.th114.{u})) (And.intro
    @XBOOLE_1.th115.{u} (And.intro @XBOOLE_1.th116.{u} @XBOOLE_1.th117.{u}))))))

/-- Conjunction of the 53 frontier theorems of ENUMSET1. -/
theorem article_ENUMSET1 : ((((((type_of% @ENUMSET1.th4.{u}) ∧ ((type_of% @ENUMSET1.th7.{u}) ∧
    (type_of% @ENUMSET1.th8.{u}))) ∧ ((type_of% @ENUMSET1.th9.{u}) ∧ ((type_of% @ENUMSET1.th11.{u})
    ∧ (type_of% @ENUMSET1.th12.{u})))) ∧ (((type_of% @ENUMSET1.th13.{u}) ∧
    ((type_of% @ENUMSET1.th14.{u}) ∧ (type_of% @ENUMSET1.th16.{u}))) ∧
    (((type_of% @ENUMSET1.th17.{u}) ∧ (type_of% @ENUMSET1.th18.{u})) ∧
    ((type_of% @ENUMSET1.th19.{u}) ∧ (type_of% @ENUMSET1.th20.{u}))))) ∧
    ((((type_of% @ENUMSET1.th22.{u}) ∧ ((type_of% @ENUMSET1.th23.{u}) ∧
    (type_of% @ENUMSET1.th24.{u}))) ∧ ((type_of% @ENUMSET1.th26.{u}) ∧
    ((type_of% @ENUMSET1.th27.{u}) ∧ (type_of% @ENUMSET1.th36.{u})))) ∧
    (((type_of% @ENUMSET1.th42.{u}) ∧ ((type_of% @ENUMSET1.th47.{u}) ∧
    (type_of% @ENUMSET1.th51.{u}))) ∧ (((type_of% @ENUMSET1.th54.{u}) ∧
    (type_of% @ENUMSET1.th56.{u})) ∧ ((type_of% @ENUMSET1.th57.{u}) ∧
    (type_of% @ENUMSET1.th58.{u})))))) ∧ (((((type_of% @ENUMSET1.th59.{u}) ∧
    ((type_of% @ENUMSET1.th60.{u}) ∧ (type_of% @ENUMSET1.th61.{u}))) ∧
    ((type_of% @ENUMSET1.th63.{u}) ∧ ((type_of% @ENUMSET1.th64.{u}) ∧
    (type_of% @ENUMSET1.th65.{u})))) ∧ (((type_of% @ENUMSET1.th66.{u}) ∧
    ((type_of% @ENUMSET1.th67.{u}) ∧ (type_of% @ENUMSET1.th68.{u}))) ∧
    (((type_of% @ENUMSET1.th70.{u}) ∧ (type_of% @ENUMSET1.th71.{u})) ∧
    ((type_of% @ENUMSET1.th72.{u}) ∧ (type_of% @ENUMSET1.th73.{u}))))) ∧
    ((((type_of% @ENUMSET1.th74.{u}) ∧ ((type_of% @ENUMSET1.th75.{u}) ∧
    (type_of% @ENUMSET1.th76.{u}))) ∧ (((type_of% @ENUMSET1.th77.{u}) ∧
    (type_of% @ENUMSET1.th78.{u})) ∧ ((type_of% @ENUMSET1.th79.{u}) ∧
    (type_of% @ENUMSET1.th80.{u})))) ∧ (((type_of% @ENUMSET1.th81.{u}) ∧
    ((type_of% @ENUMSET1.th82.{u}) ∧ (type_of% @ENUMSET1.th83.{u}))) ∧
    (((type_of% @ENUMSET1.th84.{u}) ∧ (type_of% @ENUMSET1.th85.{u})) ∧
    ((type_of% @ENUMSET1.th86.{u}) ∧ (type_of% @ENUMSET1.th87.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @ENUMSET1.th4.{u} (And.intro
    @ENUMSET1.th7.{u} @ENUMSET1.th8.{u})) (And.intro @ENUMSET1.th9.{u} (And.intro @ENUMSET1.th11.{u}
    @ENUMSET1.th12.{u}))) (And.intro (And.intro @ENUMSET1.th13.{u} (And.intro @ENUMSET1.th14.{u}
    @ENUMSET1.th16.{u})) (And.intro (And.intro @ENUMSET1.th17.{u} @ENUMSET1.th18.{u}) (And.intro
    @ENUMSET1.th19.{u} @ENUMSET1.th20.{u})))) (And.intro (And.intro (And.intro @ENUMSET1.th22.{u}
    (And.intro @ENUMSET1.th23.{u} @ENUMSET1.th24.{u})) (And.intro @ENUMSET1.th26.{u} (And.intro
    @ENUMSET1.th27.{u} @ENUMSET1.th36.{u}))) (And.intro (And.intro @ENUMSET1.th42.{u} (And.intro
    @ENUMSET1.th47.{u} @ENUMSET1.th51.{u})) (And.intro (And.intro @ENUMSET1.th54.{u}
    @ENUMSET1.th56.{u}) (And.intro @ENUMSET1.th57.{u} @ENUMSET1.th58.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @ENUMSET1.th59.{u} (And.intro @ENUMSET1.th60.{u} @ENUMSET1.th61.{u}))
    (And.intro @ENUMSET1.th63.{u} (And.intro @ENUMSET1.th64.{u} @ENUMSET1.th65.{u}))) (And.intro
    (And.intro @ENUMSET1.th66.{u} (And.intro @ENUMSET1.th67.{u} @ENUMSET1.th68.{u})) (And.intro
    (And.intro @ENUMSET1.th70.{u} @ENUMSET1.th71.{u}) (And.intro @ENUMSET1.th72.{u}
    @ENUMSET1.th73.{u})))) (And.intro (And.intro (And.intro @ENUMSET1.th74.{u} (And.intro
    @ENUMSET1.th75.{u} @ENUMSET1.th76.{u})) (And.intro (And.intro @ENUMSET1.th77.{u}
    @ENUMSET1.th78.{u}) (And.intro @ENUMSET1.th79.{u} @ENUMSET1.th80.{u}))) (And.intro (And.intro
    @ENUMSET1.th81.{u} (And.intro @ENUMSET1.th82.{u} @ENUMSET1.th83.{u})) (And.intro (And.intro
    @ENUMSET1.th84.{u} @ENUMSET1.th85.{u}) (And.intro @ENUMSET1.th86.{u} @ENUMSET1.th87.{u}))))))

/-- Conjunction of the 21 frontier theorems of XTUPLE_0. -/
theorem article_XTUPLE_0 : (((((type_of% @XTUPLE_0.pair_exists.{u}) ∧ (type_of% @XTUPLE_0.th2.{u}))
    ∧ ((type_of% @XTUPLE_0.triple_exists.{u}) ∧ ((type_of% @XTUPLE_0.triple_isPair.{u}) ∧
    (type_of% @XTUPLE_0.th4.{u})))) ∧ (((type_of% @XTUPLE_0.quadruple_exists.{u}) ∧
    (type_of% @XTUPLE_0.quadruple_isTriple.{u})) ∧ ((type_of% @XTUPLE_0.th21.{u}) ∧
    ((type_of% @XTUPLE_0.proj2_3_empty.{u}) ∧ (type_of% @XTUPLE_0.proj1_4_empty.{u}))))) ∧
    ((((type_of% @XTUPLE_0.proj2_4_empty.{u}) ∧ (type_of% @XTUPLE_0.th25.{u})) ∧
    ((type_of% @XTUPLE_0.th29.{u}) ∧ ((type_of% @XTUPLE_0.th31.{u}) ∧
    (type_of% @XTUPLE_0.th33.{u})))) ∧ (((type_of% @XTUPLE_0.th35.{u}) ∧
    ((type_of% @XTUPLE_0.th37.{u}) ∧ (type_of% @XTUPLE_0.th39.{u}))) ∧
    ((type_of% @XTUPLE_0.th41.{u}) ∧ ((type_of% @XTUPLE_0.th43.{u}) ∧
    (type_of% @XTUPLE_0.th45.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @XTUPLE_0.pair_exists.{u} @XTUPLE_0.th2.{u})
    (And.intro @XTUPLE_0.triple_exists.{u} (And.intro @XTUPLE_0.triple_isPair.{u}
    @XTUPLE_0.th4.{u}))) (And.intro (And.intro @XTUPLE_0.quadruple_exists.{u}
    @XTUPLE_0.quadruple_isTriple.{u}) (And.intro @XTUPLE_0.th21.{u} (And.intro
    @XTUPLE_0.proj2_3_empty.{u} @XTUPLE_0.proj1_4_empty.{u})))) (And.intro (And.intro (And.intro
    @XTUPLE_0.proj2_4_empty.{u} @XTUPLE_0.th25.{u}) (And.intro @XTUPLE_0.th29.{u} (And.intro
    @XTUPLE_0.th31.{u} @XTUPLE_0.th33.{u}))) (And.intro (And.intro @XTUPLE_0.th35.{u} (And.intro
    @XTUPLE_0.th37.{u} @XTUPLE_0.th39.{u})) (And.intro @XTUPLE_0.th41.{u} (And.intro
    @XTUPLE_0.th43.{u} @XTUPLE_0.th45.{u})))))

/-- Conjunction of the 3 frontier theorems of XREGULAR. -/
theorem article_XREGULAR : ((type_of% @XREGULAR.th3.{u}) ∧ ((type_of% @XREGULAR.th5.{u}) ∧
    (type_of% @XREGULAR.th9.{u}))) :=
  (And.intro @XREGULAR.th3.{u} (And.intro @XREGULAR.th5.{u} @XREGULAR.th9.{u}))

/-- Conjunction of the 45 frontier theorems of ZFMISC_1. -/
theorem article_ZFMISC_1 : ((((((type_of% @ZFMISC_1.th6.{u}) ∧ (type_of% @ZFMISC_1.th10.{u})) ∧
    ((type_of% @ZFMISC_1.th17.{u}) ∧ ((type_of% @ZFMISC_1.th18.{u}) ∧
    (type_of% @ZFMISC_1.th19.{u})))) ∧ (((type_of% @ZFMISC_1.th22.{u}) ∧
    ((type_of% @ZFMISC_1.th23.{u}) ∧ (type_of% @ZFMISC_1.th28.{u}))) ∧
    ((type_of% @ZFMISC_1.th36.{u}) ∧ ((type_of% @ZFMISC_1.th38.{u}) ∧
    (type_of% @ZFMISC_1.th52.{u}))))) ∧ ((((type_of% @ZFMISC_1.th53.{u}) ∧
    (type_of% @ZFMISC_1.th54.{u})) ∧ ((type_of% @ZFMISC_1.th58.{u}) ∧ ((type_of% @ZFMISC_1.th61.{u})
    ∧ (type_of% @ZFMISC_1.th65.{u})))) ∧ (((type_of% @ZFMISC_1.th66.{u}) ∧
    ((type_of% @ZFMISC_1.th69.{u}) ∧ (type_of% @ZFMISC_1.th70.{u}))) ∧
    ((type_of% @ZFMISC_1.th71.{u}) ∧ ((type_of% @ZFMISC_1.th72.{u}) ∧
    (type_of% @ZFMISC_1.th73.{u})))))) ∧ (((((type_of% @ZFMISC_1.th83.{u}) ∧
    (type_of% @ZFMISC_1.th89.{u})) ∧ ((type_of% @ZFMISC_1.lm18.{u}) ∧ ((type_of% @ZFMISC_1.lm19.{u})
    ∧ (type_of% @ZFMISC_1.th93.{u})))) ∧ (((type_of% @ZFMISC_1.th105.{u}) ∧
    ((type_of% @ZFMISC_1.th108.{u}) ∧ (type_of% @ZFMISC_1.th113.{u}))) ∧
    ((type_of% @ZFMISC_1.th117.{u}) ∧ ((type_of% @ZFMISC_1.th119.{u}) ∧
    (type_of% @ZFMISC_1.th121.{u}))))) ∧ ((((type_of% @ZFMISC_1.def10.{u}) ∧
    ((type_of% @ZFMISC_1.th122.{u}) ∧ (type_of% @ZFMISC_1.th124.{u}))) ∧
    ((type_of% @ZFMISC_1.th125.{u}) ∧ ((type_of% @ZFMISC_1.th126.{u}) ∧
    (type_of% @ZFMISC_1.th127.{u})))) ∧ (((type_of% @ZFMISC_1.th128.{u}) ∧
    ((type_of% @ZFMISC_1.th133.{u}) ∧ (type_of% @ZFMISC_1.th137.{u}))) ∧
    ((type_of% @ZFMISC_1.th138.{u}) ∧ ((type_of% @ZFMISC_1.th118.{u}) ∧
    (type_of% @ZFMISC_1.th112.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @ZFMISC_1.th6.{u} @ZFMISC_1.th10.{u})
    (And.intro @ZFMISC_1.th17.{u} (And.intro @ZFMISC_1.th18.{u} @ZFMISC_1.th19.{u}))) (And.intro
    (And.intro @ZFMISC_1.th22.{u} (And.intro @ZFMISC_1.th23.{u} @ZFMISC_1.th28.{u})) (And.intro
    @ZFMISC_1.th36.{u} (And.intro @ZFMISC_1.th38.{u} @ZFMISC_1.th52.{u})))) (And.intro (And.intro
    (And.intro @ZFMISC_1.th53.{u} @ZFMISC_1.th54.{u}) (And.intro @ZFMISC_1.th58.{u} (And.intro
    @ZFMISC_1.th61.{u} @ZFMISC_1.th65.{u}))) (And.intro (And.intro @ZFMISC_1.th66.{u} (And.intro
    @ZFMISC_1.th69.{u} @ZFMISC_1.th70.{u})) (And.intro @ZFMISC_1.th71.{u} (And.intro
    @ZFMISC_1.th72.{u} @ZFMISC_1.th73.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @ZFMISC_1.th83.{u} @ZFMISC_1.th89.{u}) (And.intro @ZFMISC_1.lm18.{u} (And.intro
    @ZFMISC_1.lm19.{u} @ZFMISC_1.th93.{u}))) (And.intro (And.intro @ZFMISC_1.th105.{u} (And.intro
    @ZFMISC_1.th108.{u} @ZFMISC_1.th113.{u})) (And.intro @ZFMISC_1.th117.{u} (And.intro
    @ZFMISC_1.th119.{u} @ZFMISC_1.th121.{u})))) (And.intro (And.intro (And.intro @ZFMISC_1.def10.{u}
    (And.intro @ZFMISC_1.th122.{u} @ZFMISC_1.th124.{u})) (And.intro @ZFMISC_1.th125.{u} (And.intro
    @ZFMISC_1.th126.{u} @ZFMISC_1.th127.{u}))) (And.intro (And.intro @ZFMISC_1.th128.{u} (And.intro
    @ZFMISC_1.th133.{u} @ZFMISC_1.th137.{u})) (And.intro @ZFMISC_1.th138.{u} (And.intro
    @ZFMISC_1.th118.{u} @ZFMISC_1.th112.{u}))))))

/-- Conjunction of the 55 frontier theorems of SUBSET_1. -/
theorem article_SUBSET_1 : ((((((type_of% @SUBSET_1.enumset3_nonempty.{u}) ∧
    ((type_of% @SUBSET_1.enumset4_nonempty.{u}) ∧ (type_of% @SUBSET_1.enumset5_nonempty.{u}))) ∧
    ((type_of% @SUBSET_1.enumset6_nonempty.{u}) ∧ ((type_of% @SUBSET_1.enumset7_nonempty.{u}) ∧
    (type_of% @SUBSET_1.enumset8_nonempty.{u})))) ∧ (((type_of% @SUBSET_1.enumset9_nonempty.{u}) ∧
    ((type_of% @SUBSET_1.enumset10_nonempty.{u}) ∧ (type_of% @SUBSET_1.isSubset_iff_element.{u}))) ∧
    (((type_of% @SUBSET_1.nonempty_subset_exists.{u}) ∧ (type_of% @SUBSET_1.element_of_subset.{u}))
    ∧ ((type_of% @SUBSET_1.empty_subset_exists.{u}) ∧ (type_of% @SUBSET_1.emptyOf_empty.{u}))))) ∧
    ((((type_of% @SUBSET_1.th1.{u}) ∧ ((type_of% @SUBSET_1.diff_isSubset_of.{u}) ∧
    (type_of% @SUBSET_1.inter_isSubset'.{u}))) ∧ (((type_of% @SUBSET_1.th5.{u}) ∧
    (type_of% @SUBSET_1.th6.{u})) ∧ ((type_of% @SUBSET_1.th7.{u}) ∧ (type_of% @SUBSET_1.th8.{u}))))
    ∧ (((type_of% @SUBSET_1.th9.{u}) ∧ ((type_of% @SUBSET_1.th11.{u}) ∧
    (type_of% @SUBSET_1.th13.{u}))) ∧ (((type_of% @SUBSET_1.th14.{u}) ∧
    (type_of% @SUBSET_1.th15.{u})) ∧ ((type_of% @SUBSET_1.th16.{u}) ∧
    (type_of% @SUBSET_1.th17.{u})))))) ∧ (((((type_of% @SUBSET_1.th18.{u}) ∧
    ((type_of% @SUBSET_1.th19.{u}) ∧ (type_of% @SUBSET_1.th20.{u}))) ∧
    (((type_of% @SUBSET_1.th21.{u}) ∧ (type_of% @SUBSET_1.th22.{u})) ∧
    ((type_of% @SUBSET_1.th24.{u}) ∧ (type_of% @SUBSET_1.th26.{u})))) ∧
    (((type_of% @SUBSET_1.th27.{u}) ∧ ((type_of% @SUBSET_1.th31.{u}) ∧
    (type_of% @SUBSET_1.th32.{u}))) ∧ (((type_of% @SUBSET_1.sch_SubsetEq.{u}) ∧
    (type_of% @SUBSET_1.meets_refl.{u})) ∧ ((type_of% @SUBSET_1.lm2.{u}) ∧
    (type_of% @SUBSET_1.sch_SubsetEx2.{u}))))) ∧ ((((type_of% @SUBSET_1.sch_SubComp.{u}) ∧
    ((type_of% @SUBSET_1.th42.{u}) ∧ (type_of% @SUBSET_1.nonproper_exists.{u}))) ∧
    (((type_of% @SUBSET_1.nonproper_nonempty.{u}) ∧ (type_of% @SUBSET_1.proper_exists.{u})) ∧
    ((type_of% @SUBSET_1.subset_of_empty_not_proper.{u}) ∧ (type_of% @SUBSET_1.th43.{u})))) ∧
    (((type_of% @SUBSET_1.th44.{u}) ∧ ((type_of% @SUBSET_1.isTrivial_elements.{u}) ∧
    (type_of% @SUBSET_1.trivial_subset_exists.{u}))) ∧ (((type_of% @SUBSET_1.subset_of_trivial.{u})
    ∧ (type_of% @SUBSET_1.nontrivial_subset_exists.{u})) ∧ ((type_of% @SUBSET_1.th47.{u}) ∧
    (type_of% @SUBSET_1.th48.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @SUBSET_1.enumset3_nonempty.{u} (And.intro
    @SUBSET_1.enumset4_nonempty.{u} @SUBSET_1.enumset5_nonempty.{u})) (And.intro
    @SUBSET_1.enumset6_nonempty.{u} (And.intro @SUBSET_1.enumset7_nonempty.{u}
    @SUBSET_1.enumset8_nonempty.{u}))) (And.intro (And.intro @SUBSET_1.enumset9_nonempty.{u}
    (And.intro @SUBSET_1.enumset10_nonempty.{u} @SUBSET_1.isSubset_iff_element.{u})) (And.intro
    (And.intro @SUBSET_1.nonempty_subset_exists.{u} @SUBSET_1.element_of_subset.{u}) (And.intro
    @SUBSET_1.empty_subset_exists.{u} @SUBSET_1.emptyOf_empty.{u})))) (And.intro (And.intro
    (And.intro @SUBSET_1.th1.{u} (And.intro @SUBSET_1.diff_isSubset_of.{u}
    @SUBSET_1.inter_isSubset'.{u})) (And.intro (And.intro @SUBSET_1.th5.{u} @SUBSET_1.th6.{u})
    (And.intro @SUBSET_1.th7.{u} @SUBSET_1.th8.{u}))) (And.intro (And.intro @SUBSET_1.th9.{u}
    (And.intro @SUBSET_1.th11.{u} @SUBSET_1.th13.{u})) (And.intro (And.intro @SUBSET_1.th14.{u}
    @SUBSET_1.th15.{u}) (And.intro @SUBSET_1.th16.{u} @SUBSET_1.th17.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @SUBSET_1.th18.{u} (And.intro @SUBSET_1.th19.{u} @SUBSET_1.th20.{u}))
    (And.intro (And.intro @SUBSET_1.th21.{u} @SUBSET_1.th22.{u}) (And.intro @SUBSET_1.th24.{u}
    @SUBSET_1.th26.{u}))) (And.intro (And.intro @SUBSET_1.th27.{u} (And.intro @SUBSET_1.th31.{u}
    @SUBSET_1.th32.{u})) (And.intro (And.intro @SUBSET_1.sch_SubsetEq.{u} @SUBSET_1.meets_refl.{u})
    (And.intro @SUBSET_1.lm2.{u} @SUBSET_1.sch_SubsetEx2.{u})))) (And.intro (And.intro (And.intro
    @SUBSET_1.sch_SubComp.{u} (And.intro @SUBSET_1.th42.{u} @SUBSET_1.nonproper_exists.{u}))
    (And.intro (And.intro @SUBSET_1.nonproper_nonempty.{u} @SUBSET_1.proper_exists.{u}) (And.intro
    @SUBSET_1.subset_of_empty_not_proper.{u} @SUBSET_1.th43.{u}))) (And.intro (And.intro
    @SUBSET_1.th44.{u} (And.intro @SUBSET_1.isTrivial_elements.{u}
    @SUBSET_1.trivial_subset_exists.{u})) (And.intro (And.intro @SUBSET_1.subset_of_trivial.{u}
    @SUBSET_1.nontrivial_subset_exists.{u}) (And.intro @SUBSET_1.th47.{u} @SUBSET_1.th48.{u}))))))

/-- Conjunction of the 43 frontier theorems of SETFAM_1. -/
theorem article_SETFAM_1 : ((((((type_of% @SETFAM_1.th7.{u}) ∧ (type_of% @SETFAM_1.th8.{u})) ∧
    ((type_of% @SETFAM_1.isFiner_refl.{u}) ∧ ((type_of% @SETFAM_1.isCoarser_refl.{u}) ∧
    (type_of% @SETFAM_1.th12.{u})))) ∧ (((type_of% @SETFAM_1.th14.{u}) ∧
    (type_of% @SETFAM_1.th15.{u})) ∧ ((type_of% @SETFAM_1.th16.{u}) ∧ ((type_of% @SETFAM_1.th17.{u})
    ∧ (type_of% @SETFAM_1.th18.{u}))))) ∧ ((((type_of% @SETFAM_1.th19.{u}) ∧
    (type_of% @SETFAM_1.familyUnion_comm.{u})) ∧ ((type_of% @SETFAM_1.familyIntersection_comm.{u}) ∧
    ((type_of% @SETFAM_1.th20.{u}) ∧ (type_of% @SETFAM_1.th21.{u})))) ∧
    (((type_of% @SETFAM_1.th22.{u}) ∧ ((type_of% @SETFAM_1.th23.{u}) ∧
    (type_of% @SETFAM_1.th24.{u}))) ∧ ((type_of% @SETFAM_1.th25.{u}) ∧
    ((type_of% @SETFAM_1.th26.{u}) ∧ (type_of% @SETFAM_1.th27.{u})))))) ∧
    (((((type_of% @SETFAM_1.th28.{u}) ∧ (type_of% @SETFAM_1.th29.{u})) ∧
    ((type_of% @SETFAM_1.th30.{u}) ∧ ((type_of% @SETFAM_1.th33.{u}) ∧
    (type_of% @SETFAM_1.th34.{u})))) ∧ (((type_of% @SETFAM_1.th35.{u}) ∧
    ((type_of% @SETFAM_1.th37.{u}) ∧ (type_of% @SETFAM_1.th38.{u}))) ∧
    ((type_of% @SETFAM_1.complement_empty.{u}) ∧ ((type_of% @SETFAM_1.def8.{u}) ∧
    (type_of% @SETFAM_1.singleton_withNonempty.{u}))))) ∧
    ((((type_of% @SETFAM_1.union_withNonempty.{u}) ∧ (type_of% @SETFAM_1.th41.{u})) ∧
    ((type_of% @SETFAM_1.th42.{u}) ∧ ((type_of% @SETFAM_1.def10.{u}) ∧
    (type_of% @SETFAM_1.th45.{u})))) ∧ (((type_of% @SETFAM_1.th46.{u}) ∧
    ((type_of% @SETFAM_1.def12.{u}) ∧ (type_of% @SETFAM_1.th47.{u}))) ∧
    ((type_of% @SETFAM_1.th48.{u}) ∧ ((type_of% @SETFAM_1.bool_isSubsetFamily.{u}) ∧
    (type_of% @SETFAM_1.th49.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @SETFAM_1.th7.{u} @SETFAM_1.th8.{u})
    (And.intro @SETFAM_1.isFiner_refl.{u} (And.intro @SETFAM_1.isCoarser_refl.{u}
    @SETFAM_1.th12.{u}))) (And.intro (And.intro @SETFAM_1.th14.{u} @SETFAM_1.th15.{u}) (And.intro
    @SETFAM_1.th16.{u} (And.intro @SETFAM_1.th17.{u} @SETFAM_1.th18.{u})))) (And.intro (And.intro
    (And.intro @SETFAM_1.th19.{u} @SETFAM_1.familyUnion_comm.{u}) (And.intro
    @SETFAM_1.familyIntersection_comm.{u} (And.intro @SETFAM_1.th20.{u} @SETFAM_1.th21.{u})))
    (And.intro (And.intro @SETFAM_1.th22.{u} (And.intro @SETFAM_1.th23.{u} @SETFAM_1.th24.{u}))
    (And.intro @SETFAM_1.th25.{u} (And.intro @SETFAM_1.th26.{u} @SETFAM_1.th27.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @SETFAM_1.th28.{u} @SETFAM_1.th29.{u}) (And.intro
    @SETFAM_1.th30.{u} (And.intro @SETFAM_1.th33.{u} @SETFAM_1.th34.{u}))) (And.intro (And.intro
    @SETFAM_1.th35.{u} (And.intro @SETFAM_1.th37.{u} @SETFAM_1.th38.{u})) (And.intro
    @SETFAM_1.complement_empty.{u} (And.intro @SETFAM_1.def8.{u}
    @SETFAM_1.singleton_withNonempty.{u})))) (And.intro (And.intro (And.intro
    @SETFAM_1.union_withNonempty.{u} @SETFAM_1.th41.{u}) (And.intro @SETFAM_1.th42.{u} (And.intro
    @SETFAM_1.def10.{u} @SETFAM_1.th45.{u}))) (And.intro (And.intro @SETFAM_1.th46.{u} (And.intro
    @SETFAM_1.def12.{u} @SETFAM_1.th47.{u})) (And.intro @SETFAM_1.th48.{u} (And.intro
    @SETFAM_1.bool_isSubsetFamily.{u} @SETFAM_1.th49.{u}))))))

/-- Conjunction of the 57 frontier theorems of RELAT_1. -/
theorem article_RELAT_1 : ((((((type_of% @RELAT_1.th8.{u}) ∧ ((type_of% @RELAT_1.def9.{u}) ∧
    (type_of% @RELAT_1.def18.{u}))) ∧ (((type_of% @RELAT_1.def19.{u}) ∧ (type_of% @RELAT_1.lm1.{u}))
    ∧ ((type_of% @RELAT_1.th22.{u}) ∧ (type_of% @RELAT_1.th24.{u})))) ∧
    (((type_of% @RELAT_1.th31.{u}) ∧ ((type_of% @RELAT_1.th33.{u}) ∧ (type_of% @RELAT_1.th34.{u})))
    ∧ (((type_of% @RELAT_1.th63.{u}) ∧ (type_of% @RELAT_1.th64.{u})) ∧ ((type_of% @RELAT_1.th72.{u})
    ∧ (type_of% @RELAT_1.th79.{u}))))) ∧ ((((type_of% @RELAT_1.th87.{u}) ∧
    ((type_of% @RELAT_1.th89.{u}) ∧ (type_of% @RELAT_1.th90.{u}))) ∧ (((type_of% @RELAT_1.th91.{u})
    ∧ (type_of% @RELAT_1.th97.{u})) ∧ ((type_of% @RELAT_1.th102.{u}) ∧
    (type_of% @RELAT_1.th103.{u})))) ∧ (((type_of% @RELAT_1.th104.{u}) ∧
    ((type_of% @RELAT_1.th105.{u}) ∧ (type_of% @RELAT_1.th106.{u}))) ∧
    (((type_of% @RELAT_1.th107.{u}) ∧ (type_of% @RELAT_1.th108.{u})) ∧
    ((type_of% @RELAT_1.th125.{u}) ∧ (type_of% @RELAT_1.th130.{u})))))) ∧
    (((((type_of% @RELAT_1.th135.{u}) ∧ ((type_of% @RELAT_1.th141.{u}) ∧
    (type_of% @RELAT_1.th142.{u}))) ∧ (((type_of% @RELAT_1.th145.{u}) ∧
    (type_of% @RELAT_1.th148.{u})) ∧ ((type_of% @RELAT_1.sch_ExtensionalityR.{u}) ∧
    (type_of% @RELAT_1.th151.{u})))) ∧ (((type_of% @RELAT_1.th153.{u}) ∧
    ((type_of% @RELAT_1.th154.{u}) ∧ (type_of% @RELAT_1.th155.{u}))) ∧
    (((type_of% @RELAT_1.th156.{u}) ∧ (type_of% @RELAT_1.th157.{u})) ∧
    ((type_of% @RELAT_1.th161.{u}) ∧ (type_of% @RELAT_1.th162.{u}))))) ∧
    ((((type_of% @RELAT_1.th164.{u}) ∧ ((type_of% @RELAT_1.th165.{u}) ∧
    (type_of% @RELAT_1.th166.{u}))) ∧ (((type_of% @RELAT_1.th167.{u}) ∧
    (type_of% @RELAT_1.th168.{u})) ∧ ((type_of% @RELAT_1.th170.{u}) ∧
    (type_of% @RELAT_1.th172.{u})))) ∧ ((((type_of% @RELAT_1.th175.{u}) ∧
    (type_of% @RELAT_1.th178.{u})) ∧ ((type_of% @RELAT_1.th180.{u}) ∧
    (type_of% @RELAT_1.th181.{u}))) ∧ (((type_of% @RELAT_1.th182.{u}) ∧
    (type_of% @RELAT_1.th183.{u})) ∧ ((type_of% @RELAT_1.th185.{u}) ∧
    (type_of% @RELAT_1.th186.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RELAT_1.th8.{u} (And.intro
    @RELAT_1.def9.{u} @RELAT_1.def18.{u})) (And.intro (And.intro @RELAT_1.def19.{u}
    @RELAT_1.lm1.{u}) (And.intro @RELAT_1.th22.{u} @RELAT_1.th24.{u}))) (And.intro (And.intro
    @RELAT_1.th31.{u} (And.intro @RELAT_1.th33.{u} @RELAT_1.th34.{u})) (And.intro (And.intro
    @RELAT_1.th63.{u} @RELAT_1.th64.{u}) (And.intro @RELAT_1.th72.{u} @RELAT_1.th79.{u}))))
    (And.intro (And.intro (And.intro @RELAT_1.th87.{u} (And.intro @RELAT_1.th89.{u}
    @RELAT_1.th90.{u})) (And.intro (And.intro @RELAT_1.th91.{u} @RELAT_1.th97.{u}) (And.intro
    @RELAT_1.th102.{u} @RELAT_1.th103.{u}))) (And.intro (And.intro @RELAT_1.th104.{u} (And.intro
    @RELAT_1.th105.{u} @RELAT_1.th106.{u})) (And.intro (And.intro @RELAT_1.th107.{u}
    @RELAT_1.th108.{u}) (And.intro @RELAT_1.th125.{u} @RELAT_1.th130.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @RELAT_1.th135.{u} (And.intro @RELAT_1.th141.{u} @RELAT_1.th142.{u}))
    (And.intro (And.intro @RELAT_1.th145.{u} @RELAT_1.th148.{u}) (And.intro
    @RELAT_1.sch_ExtensionalityR.{u} @RELAT_1.th151.{u}))) (And.intro (And.intro @RELAT_1.th153.{u}
    (And.intro @RELAT_1.th154.{u} @RELAT_1.th155.{u})) (And.intro (And.intro @RELAT_1.th156.{u}
    @RELAT_1.th157.{u}) (And.intro @RELAT_1.th161.{u} @RELAT_1.th162.{u})))) (And.intro (And.intro
    (And.intro @RELAT_1.th164.{u} (And.intro @RELAT_1.th165.{u} @RELAT_1.th166.{u})) (And.intro
    (And.intro @RELAT_1.th167.{u} @RELAT_1.th168.{u}) (And.intro @RELAT_1.th170.{u}
    @RELAT_1.th172.{u}))) (And.intro (And.intro (And.intro @RELAT_1.th175.{u} @RELAT_1.th178.{u})
    (And.intro @RELAT_1.th180.{u} @RELAT_1.th181.{u})) (And.intro (And.intro @RELAT_1.th182.{u}
    @RELAT_1.th183.{u}) (And.intro @RELAT_1.th185.{u} @RELAT_1.th186.{u}))))))

/-- Conjunction of the 40 frontier theorems of FUNCT_1. -/
theorem article_FUNCT_1 : ((((((type_of% @FUNCT_1.def1.{u}) ∧ (type_of% @FUNCT_1.th5.{u})) ∧
    ((type_of% @FUNCT_1.th6.{u}) ∧ ((type_of% @FUNCT_1.th9.{u}) ∧ (type_of% @FUNCT_1.th14.{u})))) ∧
    (((type_of% @FUNCT_1.th21.{u}) ∧ (type_of% @FUNCT_1.th36.{u})) ∧ ((type_of% @FUNCT_1.th37.{u}) ∧
    ((type_of% @FUNCT_1.th42.{u}) ∧ (type_of% @FUNCT_1.th57.{u}))))) ∧
    ((((type_of% @FUNCT_1.th61.{u}) ∧ (type_of% @FUNCT_1.th63.{u})) ∧ ((type_of% @FUNCT_1.th64.{u})
    ∧ ((type_of% @FUNCT_1.th65.{u}) ∧ (type_of% @FUNCT_1.th66.{u})))) ∧
    (((type_of% @FUNCT_1.th67.{u}) ∧ (type_of% @FUNCT_1.th69.{u})) ∧ ((type_of% @FUNCT_1.th71.{u}) ∧
    ((type_of% @FUNCT_1.th78.{u}) ∧ (type_of% @FUNCT_1.th80.{u})))))) ∧
    (((((type_of% @FUNCT_1.th81.{u}) ∧ (type_of% @FUNCT_1.th83.{u})) ∧ ((type_of% @FUNCT_1.th87.{u})
    ∧ ((type_of% @FUNCT_1.th89.{u}) ∧ (type_of% @FUNCT_1.th91.{u})))) ∧
    (((type_of% @FUNCT_1.sch_LambdaB.{u}) ∧ (type_of% @FUNCT_1.th93.{u})) ∧
    ((type_of% @FUNCT_1.th95.{u}) ∧ ((type_of% @FUNCT_1.th96.{u}) ∧ (type_of% @FUNCT_1.th98.{u})))))
    ∧ ((((type_of% @FUNCT_1.th99.{u}) ∧ (type_of% @FUNCT_1.th100.{u})) ∧
    ((type_of% @FUNCT_1.th101.{u}) ∧ ((type_of% @FUNCT_1.def13_functional.{u}) ∧
    (type_of% @FUNCT_1.th103.{u})))) ∧ (((type_of% @FUNCT_1.th105.{u}) ∧
    (type_of% @FUNCT_1.th106.{u})) ∧ ((type_of% @FUNCT_1.th107.{u}) ∧ ((type_of% @FUNCT_1.th109.{u})
    ∧ (type_of% @FUNCT_1.th110.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FUNCT_1.def1.{u} @FUNCT_1.th5.{u})
    (And.intro @FUNCT_1.th6.{u} (And.intro @FUNCT_1.th9.{u} @FUNCT_1.th14.{u}))) (And.intro
    (And.intro @FUNCT_1.th21.{u} @FUNCT_1.th36.{u}) (And.intro @FUNCT_1.th37.{u} (And.intro
    @FUNCT_1.th42.{u} @FUNCT_1.th57.{u})))) (And.intro (And.intro (And.intro @FUNCT_1.th61.{u}
    @FUNCT_1.th63.{u}) (And.intro @FUNCT_1.th64.{u} (And.intro @FUNCT_1.th65.{u}
    @FUNCT_1.th66.{u}))) (And.intro (And.intro @FUNCT_1.th67.{u} @FUNCT_1.th69.{u}) (And.intro
    @FUNCT_1.th71.{u} (And.intro @FUNCT_1.th78.{u} @FUNCT_1.th80.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @FUNCT_1.th81.{u} @FUNCT_1.th83.{u}) (And.intro @FUNCT_1.th87.{u}
    (And.intro @FUNCT_1.th89.{u} @FUNCT_1.th91.{u}))) (And.intro (And.intro @FUNCT_1.sch_LambdaB.{u}
    @FUNCT_1.th93.{u}) (And.intro @FUNCT_1.th95.{u} (And.intro @FUNCT_1.th96.{u}
    @FUNCT_1.th98.{u})))) (And.intro (And.intro (And.intro @FUNCT_1.th99.{u} @FUNCT_1.th100.{u})
    (And.intro @FUNCT_1.th101.{u} (And.intro @FUNCT_1.def13_functional.{u} @FUNCT_1.th103.{u})))
    (And.intro (And.intro @FUNCT_1.th105.{u} @FUNCT_1.th106.{u}) (And.intro @FUNCT_1.th107.{u}
    (And.intro @FUNCT_1.th109.{u} @FUNCT_1.th110.{u}))))))

/-- Conjunction of the 14 frontier theorems of GRFUNC_1. -/
theorem article_GRFUNC_1 : ((((type_of% @GRFUNC_1.th5.{u}) ∧ ((type_of% @GRFUNC_1.th8.{u}) ∧
    (type_of% @GRFUNC_1.th12.{u}))) ∧ (((type_of% @GRFUNC_1.th14.{u}) ∧
    (type_of% @GRFUNC_1.th17.{u})) ∧ ((type_of% @GRFUNC_1.th20.{u}) ∧
    (type_of% @GRFUNC_1.th21.{u})))) ∧ (((type_of% @GRFUNC_1.th25.{u}) ∧
    ((type_of% @GRFUNC_1.th31.{u}) ∧ (type_of% @GRFUNC_1.th33.{u}))) ∧
    (((type_of% @GRFUNC_1.th34.{u}) ∧ (type_of% @GRFUNC_1.compatible_of_subset.{u})) ∧
    ((type_of% @GRFUNC_1.compatible_subset.{u}) ∧ (type_of% @GRFUNC_1.th35.{u}))))) :=
  (And.intro (And.intro (And.intro @GRFUNC_1.th5.{u} (And.intro @GRFUNC_1.th8.{u}
    @GRFUNC_1.th12.{u})) (And.intro (And.intro @GRFUNC_1.th14.{u} @GRFUNC_1.th17.{u}) (And.intro
    @GRFUNC_1.th20.{u} @GRFUNC_1.th21.{u}))) (And.intro (And.intro @GRFUNC_1.th25.{u} (And.intro
    @GRFUNC_1.th31.{u} @GRFUNC_1.th33.{u})) (And.intro (And.intro @GRFUNC_1.th34.{u}
    @GRFUNC_1.compatible_of_subset.{u}) (And.intro @GRFUNC_1.compatible_subset.{u}
    @GRFUNC_1.th35.{u}))))

/-- Conjunction of the 48 frontier theorems of RELAT_2. -/
theorem article_RELAT_2 : ((((((type_of% @RELAT_2.def2.{u}) ∧ ((type_of% @RELAT_2.def3.{u}) ∧
    (type_of% @RELAT_2.def5.{u}))) ∧ ((type_of% @RELAT_2.def7.{u}) ∧ ((type_of% @RELAT_2.def10.{u})
    ∧ (type_of% @RELAT_2.def13.{u})))) ∧ (((type_of% @RELAT_2.def15.{u}) ∧
    ((type_of% @RELAT_2.empty_isReflexive.{u}) ∧ (type_of% @RELAT_2.empty_isIrreflexive.{u}))) ∧
    ((type_of% @RELAT_2.empty_isSymmetric.{u}) ∧ ((type_of% @RELAT_2.empty_isAntisymmetric.{u}) ∧
    (type_of% @RELAT_2.empty_isAsymmetric.{u}))))) ∧ ((((type_of% @RELAT_2.empty_isConnected.{u}) ∧
    ((type_of% @RELAT_2.empty_isStronglyConnected.{u}) ∧
    (type_of% @RELAT_2.empty_isTransitive.{u}))) ∧ ((type_of% @RELAT_2.th1.{u}) ∧
    ((type_of% @RELAT_2.th2.{u}) ∧ (type_of% @RELAT_2.th3.{u})))) ∧ (((type_of% @RELAT_2.th4.{u}) ∧
    ((type_of% @RELAT_2.symmetric_transitive_isReflexive.{u}) ∧
    (type_of% @RELAT_2.irreflexive_transitive_isAsymmetric.{u}))) ∧
    ((type_of% @RELAT_2.asymmetric_isIrreflexive.{u}) ∧
    ((type_of% @RELAT_2.asymmetric_isAntisymmetric.{u}) ∧
    (type_of% @RELAT_2.converse_isIrreflexive.{u})))))) ∧ (((((type_of% @RELAT_2.th12.{u}) ∧
    ((type_of% @RELAT_2.union_isReflexive.{u}) ∧ (type_of% @RELAT_2.inter_isReflexive.{u}))) ∧
    ((type_of% @RELAT_2.pair_not_mem_of_not_field.{u}) ∧
    ((type_of% @RELAT_2.union_isIrreflexive.{u}) ∧ (type_of% @RELAT_2.inter_isIrreflexive.{u})))) ∧
    (((type_of% @RELAT_2.diff_isIrreflexive.{u}) ∧ ((type_of% @RELAT_2.converse_isSymmetric.{u}) ∧
    (type_of% @RELAT_2.union_isSymmetric.{u}))) ∧ ((type_of% @RELAT_2.inter_isSymmetric.{u}) ∧
    ((type_of% @RELAT_2.diff_isSymmetric.{u}) ∧ (type_of% @RELAT_2.converse_isAsymmetric.{u}))))) ∧
    ((((type_of% @RELAT_2.inter_isAsymmetric.{u}) ∧ ((type_of% @RELAT_2.diff_isAsymmetric.{u}) ∧
    (type_of% @RELAT_2.th22.{u}))) ∧ ((type_of% @RELAT_2.inter_isAntisymmetric.{u}) ∧
    ((type_of% @RELAT_2.diff_isAntisymmetric.{u}) ∧ (type_of% @RELAT_2.inter_isTransitive.{u})))) ∧
    (((type_of% @RELAT_2.th27.{u}) ∧ ((type_of% @RELAT_2.th28.{u}) ∧
    (type_of% @RELAT_2.strongly_connected_isConnected.{u}))) ∧
    ((type_of% @RELAT_2.strongly_connected_isReflexive.{u}) ∧ ((type_of% @RELAT_2.th30.{u}) ∧
    (type_of% @RELAT_2.th31.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RELAT_2.def2.{u} (And.intro
    @RELAT_2.def3.{u} @RELAT_2.def5.{u})) (And.intro @RELAT_2.def7.{u} (And.intro @RELAT_2.def10.{u}
    @RELAT_2.def13.{u}))) (And.intro (And.intro @RELAT_2.def15.{u} (And.intro
    @RELAT_2.empty_isReflexive.{u} @RELAT_2.empty_isIrreflexive.{u})) (And.intro
    @RELAT_2.empty_isSymmetric.{u} (And.intro @RELAT_2.empty_isAntisymmetric.{u}
    @RELAT_2.empty_isAsymmetric.{u})))) (And.intro (And.intro (And.intro
    @RELAT_2.empty_isConnected.{u} (And.intro @RELAT_2.empty_isStronglyConnected.{u}
    @RELAT_2.empty_isTransitive.{u})) (And.intro @RELAT_2.th1.{u} (And.intro @RELAT_2.th2.{u}
    @RELAT_2.th3.{u}))) (And.intro (And.intro @RELAT_2.th4.{u} (And.intro
    @RELAT_2.symmetric_transitive_isReflexive.{u} @RELAT_2.irreflexive_transitive_isAsymmetric.{u}))
    (And.intro @RELAT_2.asymmetric_isIrreflexive.{u} (And.intro
    @RELAT_2.asymmetric_isAntisymmetric.{u} @RELAT_2.converse_isIrreflexive.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @RELAT_2.th12.{u} (And.intro @RELAT_2.union_isReflexive.{u}
    @RELAT_2.inter_isReflexive.{u})) (And.intro @RELAT_2.pair_not_mem_of_not_field.{u} (And.intro
    @RELAT_2.union_isIrreflexive.{u} @RELAT_2.inter_isIrreflexive.{u}))) (And.intro (And.intro
    @RELAT_2.diff_isIrreflexive.{u} (And.intro @RELAT_2.converse_isSymmetric.{u}
    @RELAT_2.union_isSymmetric.{u})) (And.intro @RELAT_2.inter_isSymmetric.{u} (And.intro
    @RELAT_2.diff_isSymmetric.{u} @RELAT_2.converse_isAsymmetric.{u})))) (And.intro (And.intro
    (And.intro @RELAT_2.inter_isAsymmetric.{u} (And.intro @RELAT_2.diff_isAsymmetric.{u}
    @RELAT_2.th22.{u})) (And.intro @RELAT_2.inter_isAntisymmetric.{u} (And.intro
    @RELAT_2.diff_isAntisymmetric.{u} @RELAT_2.inter_isTransitive.{u}))) (And.intro (And.intro
    @RELAT_2.th27.{u} (And.intro @RELAT_2.th28.{u} @RELAT_2.strongly_connected_isConnected.{u}))
    (And.intro @RELAT_2.strongly_connected_isReflexive.{u} (And.intro @RELAT_2.th30.{u}
    @RELAT_2.th31.{u}))))))

/-- Conjunction of the 16 frontier theorems of ORDINAL1. -/
theorem article_ORDINAL1 : (((((type_of% @ORDINAL1.def3.{u}) ∧ (type_of% @ORDINAL1.def4.{u})) ∧
    ((type_of% @ORDINAL1.def5.{u}) ∧ (type_of% @ORDINAL1.th27.{u}))) ∧
    (((type_of% @ORDINAL1.th30.{u}) ∧ (type_of% @ORDINAL1.th31.{u})) ∧
    ((type_of% @ORDINAL1.th32.{u}) ∧ (type_of% @ORDINAL1.th33.{u})))) ∧
    ((((type_of% @ORDINAL1.def8.{u}) ∧ (type_of% @ORDINAL1.th34.{u})) ∧
    ((type_of% @ORDINAL1.sch_FuncTS.{u}) ∧ (type_of% @ORDINAL1.th35.{u}))) ∧
    (((type_of% @ORDINAL1.sch_ALFA.{u}) ∧ (type_of% @ORDINAL1.th37.{u})) ∧
    ((type_of% @ORDINAL1.empty_isCLinear.{u}) ∧ (type_of% @ORDINAL1.subset_isCLinear.{u}))))) :=
  (And.intro (And.intro (And.intro (And.intro @ORDINAL1.def3.{u} @ORDINAL1.def4.{u}) (And.intro
    @ORDINAL1.def5.{u} @ORDINAL1.th27.{u})) (And.intro (And.intro @ORDINAL1.th30.{u}
    @ORDINAL1.th31.{u}) (And.intro @ORDINAL1.th32.{u} @ORDINAL1.th33.{u}))) (And.intro (And.intro
    (And.intro @ORDINAL1.def8.{u} @ORDINAL1.th34.{u}) (And.intro @ORDINAL1.sch_FuncTS.{u}
    @ORDINAL1.th35.{u})) (And.intro (And.intro @ORDINAL1.sch_ALFA.{u} @ORDINAL1.th37.{u}) (And.intro
    @ORDINAL1.empty_isCLinear.{u} @ORDINAL1.subset_isCLinear.{u}))))

/-- Conjunction of the 13 frontier theorems of WELLORD1. -/
theorem article_WELLORD1 : ((((type_of% @WELLORD1.def4.{u}) ∧ ((type_of% @WELLORD1.def5.{u}) ∧
    (type_of% @WELLORD1.th7.{u}))) ∧ ((type_of% @WELLORD1.th8.{u}) ∧ ((type_of% @WELLORD1.th11.{u})
    ∧ (type_of% @WELLORD1.lm5.{u})))) ∧ (((type_of% @WELLORD1.th20.{u}) ∧
    ((type_of% @WELLORD1.th21.{u}) ∧ (type_of% @WELLORD1.th23.{u}))) ∧
    (((type_of% @WELLORD1.def7.{u}) ∧ (type_of% @WELLORD1.def8.{u})) ∧
    ((type_of% @WELLORD1.th45.{u}) ∧ (type_of% @WELLORD1.th54.{u}))))) :=
  (And.intro (And.intro (And.intro @WELLORD1.def4.{u} (And.intro @WELLORD1.def5.{u}
    @WELLORD1.th7.{u})) (And.intro @WELLORD1.th8.{u} (And.intro @WELLORD1.th11.{u}
    @WELLORD1.lm5.{u}))) (And.intro (And.intro @WELLORD1.th20.{u} (And.intro @WELLORD1.th21.{u}
    @WELLORD1.th23.{u})) (And.intro (And.intro @WELLORD1.def7.{u} @WELLORD1.def8.{u}) (And.intro
    @WELLORD1.th45.{u} @WELLORD1.th54.{u}))))

/-- Conjunction of the 26 frontier theorems of RELSET_1. -/
theorem article_RELSET_1 : (((((type_of% @RELSET_1.th2.{u}) ∧ ((type_of% @RELSET_1.th5.{u}) ∧
    (type_of% @RELSET_1.th6.{u}))) ∧ ((type_of% @RELSET_1.th7.{u}) ∧ ((type_of% @RELSET_1.th8.{u}) ∧
    (type_of% @RELSET_1.converse_isRelationOf.{u})))) ∧ (((type_of% @RELSET_1.th11.{u}) ∧
    ((type_of% @RELSET_1.th16.{u}) ∧ (type_of% @RELSET_1.th17.{u}))) ∧
    (((type_of% @RELSET_1.restrict_isRelationOf.{u}) ∧
    (type_of% @RELSET_1.restrictRng_isRelationOf.{u})) ∧ ((type_of% @RELSET_1.th18.{u}) ∧
    (type_of% @RELSET_1.th20.{u}))))) ∧ ((((type_of% @RELSET_1.th21.{u}) ∧
    ((type_of% @RELSET_1.th23.{u}) ∧ (type_of% @RELSET_1.th24.{u}))) ∧
    ((type_of% @RELSET_1.th25.{u}) ∧ ((type_of% @RELSET_1.th26.{u}) ∧
    (type_of% @RELSET_1.th27.{u})))) ∧ (((type_of% @RELSET_1.th28.{u}) ∧
    ((type_of% @RELSET_1.th29.{u}) ∧ (type_of% @RELSET_1.th30.{u}))) ∧
    (((type_of% @RELSET_1.sch_RelOnDomEx.{u}) ∧ (type_of% @RELSET_1.th31.{u})) ∧
    ((type_of% @RELSET_1.sch_RelEq.{u}) ∧ (type_of% @RELSET_1.th32.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @RELSET_1.th2.{u} (And.intro @RELSET_1.th5.{u}
    @RELSET_1.th6.{u})) (And.intro @RELSET_1.th7.{u} (And.intro @RELSET_1.th8.{u}
    @RELSET_1.converse_isRelationOf.{u}))) (And.intro (And.intro @RELSET_1.th11.{u} (And.intro
    @RELSET_1.th16.{u} @RELSET_1.th17.{u})) (And.intro (And.intro
    @RELSET_1.restrict_isRelationOf.{u} @RELSET_1.restrictRng_isRelationOf.{u}) (And.intro
    @RELSET_1.th18.{u} @RELSET_1.th20.{u})))) (And.intro (And.intro (And.intro @RELSET_1.th21.{u}
    (And.intro @RELSET_1.th23.{u} @RELSET_1.th24.{u})) (And.intro @RELSET_1.th25.{u} (And.intro
    @RELSET_1.th26.{u} @RELSET_1.th27.{u}))) (And.intro (And.intro @RELSET_1.th28.{u} (And.intro
    @RELSET_1.th29.{u} @RELSET_1.th30.{u})) (And.intro (And.intro @RELSET_1.sch_RelOnDomEx.{u}
    @RELSET_1.th31.{u}) (And.intro @RELSET_1.sch_RelEq.{u} @RELSET_1.th32.{u})))))

/-- Conjunction of the 46 frontier theorems of PARTFUN1. -/
theorem article_PARTFUN1 : ((((((type_of% @PARTFUN1.lm1.{u}) ∧ (type_of% @PARTFUN1.th3.{u})) ∧
    ((type_of% @PARTFUN1.th5.{u}) ∧ ((type_of% @PARTFUN1.sch_LambdaR.{u}) ∧
    (type_of% @PARTFUN1.th6.{u})))) ∧ (((type_of% @PARTFUN1.th7.{u}) ∧ ((type_of% @PARTFUN1.th8.{u})
    ∧ (type_of% @PARTFUN1.th10.{u}))) ∧ ((type_of% @PARTFUN1.th12.{u}) ∧
    ((type_of% @PARTFUN1.th15.{u}) ∧ (type_of% @PARTFUN1.th17.{u}))))) ∧
    ((((type_of% @PARTFUN1.th18.{u}) ∧ ((type_of% @PARTFUN1.th19.{u}) ∧
    (type_of% @PARTFUN1.th21.{u}))) ∧ ((type_of% @PARTFUN1.th27.{u}) ∧
    ((type_of% @PARTFUN1.th30.{u}) ∧ (type_of% @PARTFUN1.th32.{u})))) ∧
    (((type_of% @PARTFUN1.th33.{u}) ∧ ((type_of% @PARTFUN1.def2.{u}) ∧
    (type_of% @PARTFUN1.th40.{u}))) ∧ ((type_of% @PARTFUN1.th36.{u}) ∧
    ((type_of% @PARTFUN1.th38.{u}) ∧ (type_of% @PARTFUN1.th39.{u})))))) ∧
    (((((type_of% @PARTFUN1.th41.{u}) ∧ (type_of% @PARTFUN1.th42.{u})) ∧
    ((type_of% @PARTFUN1.th43.{u}) ∧ ((type_of% @PARTFUN1.th44.{u}) ∧
    (type_of% @PARTFUN1.th48.{u})))) ∧ (((type_of% @PARTFUN1.th49.{u}) ∧
    ((type_of% @PARTFUN1.th50.{u}) ∧ (type_of% @PARTFUN1.th57.{u}))) ∧
    ((type_of% @PARTFUN1.th60.{u}) ∧ ((type_of% @PARTFUN1.th62.{u}) ∧
    (type_of% @PARTFUN1.th63.{u}))))) ∧ ((((type_of% @PARTFUN1.th65.{u}) ∧
    ((type_of% @PARTFUN1.th74.{u}) ∧ (type_of% @PARTFUN1.th75.{u}))) ∧
    ((type_of% @PARTFUN1.th76.{u}) ∧ ((type_of% @PARTFUN1.lm3.{u}) ∧
    (type_of% @PARTFUN1.id_isTotalRelation.{u})))) ∧ (((type_of% @PARTFUN1.sch_LambdaC9.{u}) ∧
    ((type_of% @PARTFUN1.th78.{u}) ∧ (type_of% @PARTFUN1.nonempty_partFunc.{u}))) ∧
    ((type_of% @PARTFUN1.PFuncs_isFunctional.{u}) ∧ ((type_of% @PARTFUN1.th79.{u}) ∧
    (type_of% @PARTFUN1.th80.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @PARTFUN1.lm1.{u} @PARTFUN1.th3.{u})
    (And.intro @PARTFUN1.th5.{u} (And.intro @PARTFUN1.sch_LambdaR.{u} @PARTFUN1.th6.{u})))
    (And.intro (And.intro @PARTFUN1.th7.{u} (And.intro @PARTFUN1.th8.{u} @PARTFUN1.th10.{u}))
    (And.intro @PARTFUN1.th12.{u} (And.intro @PARTFUN1.th15.{u} @PARTFUN1.th17.{u})))) (And.intro
    (And.intro (And.intro @PARTFUN1.th18.{u} (And.intro @PARTFUN1.th19.{u} @PARTFUN1.th21.{u}))
    (And.intro @PARTFUN1.th27.{u} (And.intro @PARTFUN1.th30.{u} @PARTFUN1.th32.{u}))) (And.intro
    (And.intro @PARTFUN1.th33.{u} (And.intro @PARTFUN1.def2.{u} @PARTFUN1.th40.{u})) (And.intro
    @PARTFUN1.th36.{u} (And.intro @PARTFUN1.th38.{u} @PARTFUN1.th39.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @PARTFUN1.th41.{u} @PARTFUN1.th42.{u}) (And.intro @PARTFUN1.th43.{u}
    (And.intro @PARTFUN1.th44.{u} @PARTFUN1.th48.{u}))) (And.intro (And.intro @PARTFUN1.th49.{u}
    (And.intro @PARTFUN1.th50.{u} @PARTFUN1.th57.{u})) (And.intro @PARTFUN1.th60.{u} (And.intro
    @PARTFUN1.th62.{u} @PARTFUN1.th63.{u})))) (And.intro (And.intro (And.intro @PARTFUN1.th65.{u}
    (And.intro @PARTFUN1.th74.{u} @PARTFUN1.th75.{u})) (And.intro @PARTFUN1.th76.{u} (And.intro
    @PARTFUN1.lm3.{u} @PARTFUN1.id_isTotalRelation.{u}))) (And.intro (And.intro
    @PARTFUN1.sch_LambdaC9.{u} (And.intro @PARTFUN1.th78.{u} @PARTFUN1.nonempty_partFunc.{u}))
    (And.intro @PARTFUN1.PFuncs_isFunctional.{u} (And.intro @PARTFUN1.th79.{u}
    @PARTFUN1.th80.{u}))))))

/-- Conjunction of the 39 frontier theorems of MCART_1. -/
theorem article_MCART_1 : ((((((type_of% @MCART_1.th9.{u}) ∧ (type_of% @MCART_1.th11.{u})) ∧
    ((type_of% @MCART_1.th12.{u}) ∧ (type_of% @MCART_1.th13.{u}))) ∧ (((type_of% @MCART_1.th14.{u})
    ∧ (type_of% @MCART_1.th15.{u})) ∧ ((type_of% @MCART_1.th16.{u}) ∧ ((type_of% @MCART_1.th17.{u})
    ∧ (type_of% @MCART_1.th18.{u}))))) ∧ ((((type_of% @MCART_1.th19.{u}) ∧
    (type_of% @MCART_1.th33.{u})) ∧ ((type_of% @MCART_1.th34.{u}) ∧ ((type_of% @MCART_1.th36.{u}) ∧
    (type_of% @MCART_1.th37.{u})))) ∧ (((type_of% @MCART_1.th38.{u}) ∧ (type_of% @MCART_1.th39.{u}))
    ∧ ((type_of% @MCART_1.th40.{u}) ∧ ((type_of% @MCART_1.th41.{u}) ∧
    (type_of% @MCART_1.th42.{u})))))) ∧ (((((type_of% @MCART_1.th49.{u}) ∧
    (type_of% @MCART_1.th50.{u})) ∧ ((type_of% @MCART_1.th53.{u}) ∧ ((type_of% @MCART_1.th54.{u}) ∧
    (type_of% @MCART_1.th56.{u})))) ∧ (((type_of% @MCART_1.th57.{u}) ∧ (type_of% @MCART_1.th58.{u}))
    ∧ ((type_of% @MCART_1.th59.{u}) ∧ ((type_of% @MCART_1.th63.{u}) ∧
    (type_of% @MCART_1.th64.{u}))))) ∧ ((((type_of% @MCART_1.th70.{u}) ∧
    (type_of% @MCART_1.th74.{u})) ∧ ((type_of% @MCART_1.th81.{u}) ∧ ((type_of% @MCART_1.th86.{u}) ∧
    (type_of% @MCART_1.th87.{u})))) ∧ (((type_of% @MCART_1.th88.{u}) ∧ (type_of% @MCART_1.th90.{u}))
    ∧ ((type_of% @MCART_1.th91.{u}) ∧ ((type_of% @MCART_1.th92.{u}) ∧
    (type_of% @MCART_1.sch_BiFuncEx.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @MCART_1.th9.{u} @MCART_1.th11.{u})
    (And.intro @MCART_1.th12.{u} @MCART_1.th13.{u})) (And.intro (And.intro @MCART_1.th14.{u}
    @MCART_1.th15.{u}) (And.intro @MCART_1.th16.{u} (And.intro @MCART_1.th17.{u}
    @MCART_1.th18.{u})))) (And.intro (And.intro (And.intro @MCART_1.th19.{u} @MCART_1.th33.{u})
    (And.intro @MCART_1.th34.{u} (And.intro @MCART_1.th36.{u} @MCART_1.th37.{u}))) (And.intro
    (And.intro @MCART_1.th38.{u} @MCART_1.th39.{u}) (And.intro @MCART_1.th40.{u} (And.intro
    @MCART_1.th41.{u} @MCART_1.th42.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @MCART_1.th49.{u} @MCART_1.th50.{u}) (And.intro @MCART_1.th53.{u} (And.intro @MCART_1.th54.{u}
    @MCART_1.th56.{u}))) (And.intro (And.intro @MCART_1.th57.{u} @MCART_1.th58.{u}) (And.intro
    @MCART_1.th59.{u} (And.intro @MCART_1.th63.{u} @MCART_1.th64.{u})))) (And.intro (And.intro
    (And.intro @MCART_1.th70.{u} @MCART_1.th74.{u}) (And.intro @MCART_1.th81.{u} (And.intro
    @MCART_1.th86.{u} @MCART_1.th87.{u}))) (And.intro (And.intro @MCART_1.th88.{u}
    @MCART_1.th90.{u}) (And.intro @MCART_1.th91.{u} (And.intro @MCART_1.th92.{u}
    @MCART_1.sch_BiFuncEx.{u}))))))

/-- Conjunction of the 7 frontier theorems of WELLORD2. -/
theorem article_WELLORD2 : (((type_of% @WELLORD2.RelIncl_reflexive_in.{u}) ∧
    ((type_of% @WELLORD2.RelIncl_transitive_in.{u}) ∧
    (type_of% @WELLORD2.RelIncl_antisymmetric_in.{u}))) ∧ (((type_of% @WELLORD2.RelIncl_empty.{u}) ∧
    (type_of% @WELLORD2.RelIncl_ne_empty.{u})) ∧ ((type_of% @WELLORD2.RelIncl_singleton.{u}) ∧
    (type_of% @WELLORD2.RelIncl_subset_product.{u})))) :=
  (And.intro (And.intro @WELLORD2.RelIncl_reflexive_in.{u} (And.intro
    @WELLORD2.RelIncl_transitive_in.{u} @WELLORD2.RelIncl_antisymmetric_in.{u})) (And.intro
    (And.intro @WELLORD2.RelIncl_empty.{u} @WELLORD2.RelIncl_ne_empty.{u}) (And.intro
    @WELLORD2.RelIncl_singleton.{u} @WELLORD2.RelIncl_subset_product.{u})))

/-- Conjunction of the 91 frontier theorems of FUNCT_2. -/
theorem article_FUNCT_2 : (((((((type_of% @FUNCT_2.exists_quasiTotal_partFunc.{u}) ∧
    (type_of% @FUNCT_2.quasiTotal_total_of_ne_cod.{u})) ∧
    ((type_of% @FUNCT_2.quasiTotal_total_diag.{u}) ∧ ((type_of% @FUNCT_2.th1.{u}) ∧
    (type_of% @FUNCT_2.Funcs_empty_cod_empty.{u})))) ∧ (((type_of% @FUNCT_2.th10.{u}) ∧
    ((type_of% @FUNCT_2.th14.{u}) ∧ (type_of% @FUNCT_2.th16.{u}))) ∧ ((type_of% @FUNCT_2.th18.{u}) ∧
    ((type_of% @FUNCT_2.th20.{u}) ∧ (type_of% @FUNCT_2.th21.{u}))))) ∧
    ((((type_of% @FUNCT_2.th22.{u}) ∧ (type_of% @FUNCT_2.def3.{u})) ∧ ((type_of% @FUNCT_2.th23.{u})
    ∧ ((type_of% @FUNCT_2.th24.{u}) ∧ (type_of% @FUNCT_2.th28.{u})))) ∧
    (((type_of% @FUNCT_2.th29.{u}) ∧ ((type_of% @FUNCT_2.th30.{u}) ∧ (type_of% @FUNCT_2.th31.{u})))
    ∧ ((type_of% @FUNCT_2.th33.{u}) ∧ ((type_of% @FUNCT_2.th34.{u}) ∧
    (type_of% @FUNCT_2.th36.{u})))))) ∧ (((((type_of% @FUNCT_2.th41.{u}) ∧
    (type_of% @FUNCT_2.th43.{u})) ∧ ((type_of% @FUNCT_2.th44.{u}) ∧ ((type_of% @FUNCT_2.th45.{u}) ∧
    (type_of% @FUNCT_2.th46.{u})))) ∧ (((type_of% @FUNCT_2.th47.{u}) ∧ ((type_of% @FUNCT_2.th49.{u})
    ∧ (type_of% @FUNCT_2.comp_quasiTotal_diag_right.{u}))) ∧
    ((type_of% @FUNCT_2.comp_quasiTotal_diag_left.{u}) ∧ ((type_of% @FUNCT_2.th54.{u}) ∧
    (type_of% @FUNCT_2.th55.{u}))))) ∧ ((((type_of% @FUNCT_2.th58.{u}) ∧
    ((type_of% @FUNCT_2.comp_onto_diag.{u}) ∧ (type_of% @FUNCT_2.comp_bijective_diag.{u}))) ∧
    ((type_of% @FUNCT_2.th59.{u}) ∧ ((type_of% @FUNCT_2.th60.{u}) ∧
    (type_of% @FUNCT_2.comp_quasiTotal_ne_mid.{u})))) ∧ (((type_of% @FUNCT_2.th69.{u}) ∧
    ((type_of% @FUNCT_2.clip_diag_total.{u}) ∧ (type_of% @FUNCT_2.th72.{u}))) ∧
    ((type_of% @FUNCT_2.th74.{u}) ∧ ((type_of% @FUNCT_2.th76.{u}) ∧
    (type_of% @FUNCT_2.th78.{u}))))))) ∧ ((((((type_of% @FUNCT_2.th79.{u}) ∧
    (type_of% @FUNCT_2.th81.{u})) ∧ ((type_of% @FUNCT_2.th84.{u}) ∧ ((type_of% @FUNCT_2.th86.{u}) ∧
    (type_of% @FUNCT_2.th87.{u})))) ∧ (((type_of% @FUNCT_2.th88.{u}) ∧ ((type_of% @FUNCT_2.th91.{u})
    ∧ (type_of% @FUNCT_2.functionOf_ne_as_set.{u}))) ∧ ((type_of% @FUNCT_2.sch_LambdaSep1.{u}) ∧
    ((type_of% @FUNCT_2.sch_LambdaSep2.{u}) ∧ (type_of% @FUNCT_2.sch_KappaMD.{u}))))) ∧
    ((((type_of% @FUNCT_2.functionOf_eq_of_dom_vals.{u}) ∧ ((type_of% @FUNCT_2.th93.{u}) ∧
    (type_of% @FUNCT_2.th95.{u}))) ∧ ((type_of% @FUNCT_2.th96.{u}) ∧ ((type_of% @FUNCT_2.th97.{u}) ∧
    (type_of% @FUNCT_2.th98.{u})))) ∧ (((type_of% @FUNCT_2.sch_MChoice.{u}) ∧
    ((type_of% @FUNCT_2.th99.{u}) ∧ (type_of% @FUNCT_2.th100.{u}))) ∧
    ((type_of% @FUNCT_2.invimageFamily_isSubsetFamily.{u}) ∧ ((type_of% @FUNCT_2.th102.{u}) ∧
    (type_of% @FUNCT_2.imageFamily_isSubsetFamily.{u})))))) ∧ (((((type_of% @FUNCT_2.th103.{u}) ∧
    (type_of% @FUNCT_2.th104.{u})) ∧ ((type_of% @FUNCT_2.th105.{u}) ∧ ((type_of% @FUNCT_2.th106.{u})
    ∧ (type_of% @FUNCT_2.th107.{u})))) ∧ (((type_of% @FUNCT_2.th110.{u}) ∧
    ((type_of% @FUNCT_2.th112.{u}) ∧ (type_of% @FUNCT_2.th114.{u}))) ∧
    ((type_of% @FUNCT_2.th115.{u}) ∧ ((type_of% @FUNCT_2.th116.{u}) ∧
    (type_of% @FUNCT_2.th118.{u}))))) ∧ ((((type_of% @FUNCT_2.th119.{u}) ∧
    ((type_of% @FUNCT_2.th120.{u}) ∧ (type_of% @FUNCT_2.Funcs_isFunctional.{u}))) ∧
    ((type_of% @FUNCT_2.def12.{u}) ∧ ((type_of% @FUNCT_2.functionDomain_isFunctional.{u}) ∧
    (type_of% @FUNCT_2.th121.{u})))) ∧ (((type_of% @FUNCT_2.th122.{u}) ∧
    ((type_of% @FUNCT_2.id_isTotal.{u}) ∧ (type_of% @FUNCT_2.apply_at_eq_apply.{u}))) ∧
    ((type_of% @FUNCT_2.th123.{u}) ∧ ((type_of% @FUNCT_2.th124.{u}) ∧
    (type_of% @FUNCT_2.th125.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    @FUNCT_2.exists_quasiTotal_partFunc.{u} @FUNCT_2.quasiTotal_total_of_ne_cod.{u}) (And.intro
    @FUNCT_2.quasiTotal_total_diag.{u} (And.intro @FUNCT_2.th1.{u}
    @FUNCT_2.Funcs_empty_cod_empty.{u}))) (And.intro (And.intro @FUNCT_2.th10.{u} (And.intro
    @FUNCT_2.th14.{u} @FUNCT_2.th16.{u})) (And.intro @FUNCT_2.th18.{u} (And.intro @FUNCT_2.th20.{u}
    @FUNCT_2.th21.{u})))) (And.intro (And.intro (And.intro @FUNCT_2.th22.{u} @FUNCT_2.def3.{u})
    (And.intro @FUNCT_2.th23.{u} (And.intro @FUNCT_2.th24.{u} @FUNCT_2.th28.{u}))) (And.intro
    (And.intro @FUNCT_2.th29.{u} (And.intro @FUNCT_2.th30.{u} @FUNCT_2.th31.{u})) (And.intro
    @FUNCT_2.th33.{u} (And.intro @FUNCT_2.th34.{u} @FUNCT_2.th36.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @FUNCT_2.th41.{u} @FUNCT_2.th43.{u}) (And.intro @FUNCT_2.th44.{u}
    (And.intro @FUNCT_2.th45.{u} @FUNCT_2.th46.{u}))) (And.intro (And.intro @FUNCT_2.th47.{u}
    (And.intro @FUNCT_2.th49.{u} @FUNCT_2.comp_quasiTotal_diag_right.{u})) (And.intro
    @FUNCT_2.comp_quasiTotal_diag_left.{u} (And.intro @FUNCT_2.th54.{u} @FUNCT_2.th55.{u}))))
    (And.intro (And.intro (And.intro @FUNCT_2.th58.{u} (And.intro @FUNCT_2.comp_onto_diag.{u}
    @FUNCT_2.comp_bijective_diag.{u})) (And.intro @FUNCT_2.th59.{u} (And.intro @FUNCT_2.th60.{u}
    @FUNCT_2.comp_quasiTotal_ne_mid.{u}))) (And.intro (And.intro @FUNCT_2.th69.{u} (And.intro
    @FUNCT_2.clip_diag_total.{u} @FUNCT_2.th72.{u})) (And.intro @FUNCT_2.th74.{u} (And.intro
    @FUNCT_2.th76.{u} @FUNCT_2.th78.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @FUNCT_2.th79.{u} @FUNCT_2.th81.{u}) (And.intro @FUNCT_2.th84.{u} (And.intro @FUNCT_2.th86.{u}
    @FUNCT_2.th87.{u}))) (And.intro (And.intro @FUNCT_2.th88.{u} (And.intro @FUNCT_2.th91.{u}
    @FUNCT_2.functionOf_ne_as_set.{u})) (And.intro @FUNCT_2.sch_LambdaSep1.{u} (And.intro
    @FUNCT_2.sch_LambdaSep2.{u} @FUNCT_2.sch_KappaMD.{u})))) (And.intro (And.intro (And.intro
    @FUNCT_2.functionOf_eq_of_dom_vals.{u} (And.intro @FUNCT_2.th93.{u} @FUNCT_2.th95.{u}))
    (And.intro @FUNCT_2.th96.{u} (And.intro @FUNCT_2.th97.{u} @FUNCT_2.th98.{u}))) (And.intro
    (And.intro @FUNCT_2.sch_MChoice.{u} (And.intro @FUNCT_2.th99.{u} @FUNCT_2.th100.{u})) (And.intro
    @FUNCT_2.invimageFamily_isSubsetFamily.{u} (And.intro @FUNCT_2.th102.{u}
    @FUNCT_2.imageFamily_isSubsetFamily.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @FUNCT_2.th103.{u} @FUNCT_2.th104.{u}) (And.intro @FUNCT_2.th105.{u} (And.intro
    @FUNCT_2.th106.{u} @FUNCT_2.th107.{u}))) (And.intro (And.intro @FUNCT_2.th110.{u} (And.intro
    @FUNCT_2.th112.{u} @FUNCT_2.th114.{u})) (And.intro @FUNCT_2.th115.{u} (And.intro
    @FUNCT_2.th116.{u} @FUNCT_2.th118.{u})))) (And.intro (And.intro (And.intro @FUNCT_2.th119.{u}
    (And.intro @FUNCT_2.th120.{u} @FUNCT_2.Funcs_isFunctional.{u})) (And.intro @FUNCT_2.def12.{u}
    (And.intro @FUNCT_2.functionDomain_isFunctional.{u} @FUNCT_2.th121.{u}))) (And.intro (And.intro
    @FUNCT_2.th122.{u} (And.intro @FUNCT_2.id_isTotal.{u} @FUNCT_2.apply_at_eq_apply.{u}))
    (And.intro @FUNCT_2.th123.{u} (And.intro @FUNCT_2.th124.{u} @FUNCT_2.th125.{u})))))))

/-- Conjunction of the 21 frontier theorems of BINOP_1. -/
theorem article_BINOP_1 : (((((type_of% @BINOP_1.def1.{u}) ∧ (type_of% @BINOP_1.sch_FuncEx2D.{u})) ∧
    ((type_of% @BINOP_1.def2.{u}) ∧ ((type_of% @BINOP_1.def3.{u}) ∧ (type_of% @BINOP_1.def4.{u}))))
    ∧ (((type_of% @BINOP_1.empty_binop_cluster.{u}) ∧ (type_of% @BINOP_1.def5.{u})) ∧
    ((type_of% @BINOP_1.def6.{u}) ∧ ((type_of% @BINOP_1.def7.{u}) ∧ (type_of% @BINOP_1.th8.{u})))))
    ∧ ((((type_of% @BINOP_1.def9.{u}) ∧ (type_of% @BINOP_1.def10.{u})) ∧
    ((type_of% @BINOP_1.def11.{u}) ∧ ((type_of% @BINOP_1.th16.{u}) ∧
    (type_of% @BINOP_1.def12.{u})))) ∧ (((type_of% @BINOP_1.th17.{u}) ∧
    ((type_of% @BINOP_1.th18.{u}) ∧ (type_of% @BINOP_1.th19.{u}))) ∧ ((type_of% @BINOP_1.th20.{u}) ∧
    ((type_of% @BINOP_1.sch_PartLambda2D.{u}) ∧ (type_of% @BINOP_1.eq_iff_apply2.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @BINOP_1.def1.{u} @BINOP_1.sch_FuncEx2D.{u})
    (And.intro @BINOP_1.def2.{u} (And.intro @BINOP_1.def3.{u} @BINOP_1.def4.{u}))) (And.intro
    (And.intro @BINOP_1.empty_binop_cluster.{u} @BINOP_1.def5.{u}) (And.intro @BINOP_1.def6.{u}
    (And.intro @BINOP_1.def7.{u} @BINOP_1.th8.{u})))) (And.intro (And.intro (And.intro
    @BINOP_1.def9.{u} @BINOP_1.def10.{u}) (And.intro @BINOP_1.def11.{u} (And.intro @BINOP_1.th16.{u}
    @BINOP_1.def12.{u}))) (And.intro (And.intro @BINOP_1.th17.{u} (And.intro @BINOP_1.th18.{u}
    @BINOP_1.th19.{u})) (And.intro @BINOP_1.th20.{u} (And.intro @BINOP_1.sch_PartLambda2D.{u}
    @BINOP_1.eq_iff_apply2.{u})))))

/-- Conjunction of the 48 frontier theorems of DOMAIN_1. -/
theorem article_DOMAIN_1 : ((((((type_of% @DOMAIN_1.th2.{u}) ∧
    ((type_of% @DOMAIN_1.pair_isElement.{u}) ∧ (type_of% @DOMAIN_1.fst_isElement.{u}))) ∧
    ((type_of% @DOMAIN_1.snd_isElement.{u}) ∧ ((type_of% @DOMAIN_1.th5.{u}) ∧
    (type_of% @DOMAIN_1.triple_isElement.{u})))) ∧ (((type_of% @DOMAIN_1.th6.{u}) ∧
    ((type_of% @DOMAIN_1.th7.{u}) ∧ (type_of% @DOMAIN_1.th8.{u}))) ∧ ((type_of% @DOMAIN_1.th9.{u}) ∧
    ((type_of% @DOMAIN_1.th12.{u}) ∧ (type_of% @DOMAIN_1.quadruple_isElement.{u}))))) ∧
    ((((type_of% @DOMAIN_1.th13.{u}) ∧ ((type_of% @DOMAIN_1.th14.{u}) ∧
    (type_of% @DOMAIN_1.th15.{u}))) ∧ ((type_of% @DOMAIN_1.th16.{u}) ∧
    ((type_of% @DOMAIN_1.th17.{u}) ∧ (type_of% @DOMAIN_1.th18.{u})))) ∧
    (((type_of% @DOMAIN_1.th19.{u}) ∧ ((type_of% @DOMAIN_1.th20.{u}) ∧
    (type_of% @DOMAIN_1.th21.{u}))) ∧ ((type_of% @DOMAIN_1.th22.{u}) ∧
    ((type_of% @DOMAIN_1.th23.{u}) ∧ (type_of% @DOMAIN_1.th24.{u})))))) ∧
    (((((type_of% @DOMAIN_1.th25.{u}) ∧ ((type_of% @DOMAIN_1.th26.{u}) ∧
    (type_of% @DOMAIN_1.th27.{u}))) ∧ ((type_of% @DOMAIN_1.th28.{u}) ∧
    ((type_of% @DOMAIN_1.th29.{u}) ∧ (type_of% @DOMAIN_1.th30.{u})))) ∧
    (((type_of% @DOMAIN_1.th33.{u}) ∧ ((type_of% @DOMAIN_1.th34.{u}) ∧
    (type_of% @DOMAIN_1.singleton_isSubset.{u}))) ∧ ((type_of% @DOMAIN_1.upair_isSubset.{u}) ∧
    ((type_of% @DOMAIN_1.enumset3_isSubset.{u}) ∧ (type_of% @DOMAIN_1.enumset4_isSubset.{u}))))) ∧
    ((((type_of% @DOMAIN_1.enumset5_isSubset.{u}) ∧ ((type_of% @DOMAIN_1.enumset6_isSubset.{u}) ∧
    (type_of% @DOMAIN_1.enumset7_isSubset.{u}))) ∧ ((type_of% @DOMAIN_1.enumset8_isSubset.{u}) ∧
    ((type_of% @DOMAIN_1.sch_SubsetFD.{u}) ∧ (type_of% @DOMAIN_1.sch_SubsetFD2.{u})))) ∧
    (((type_of% @DOMAIN_1.fst11_isElement.{u}) ∧ ((type_of% @DOMAIN_1.fst12_isElement.{u}) ∧
    (type_of% @DOMAIN_1.snd21_isElement.{u}))) ∧ ((type_of% @DOMAIN_1.snd22_isElement.{u}) ∧
    ((type_of% @DOMAIN_1.sch_AndScheme.{u}) ∧
    (type_of% @DOMAIN_1.exists_cLinear_nonempty_subset.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @DOMAIN_1.th2.{u} (And.intro
    @DOMAIN_1.pair_isElement.{u} @DOMAIN_1.fst_isElement.{u})) (And.intro
    @DOMAIN_1.snd_isElement.{u} (And.intro @DOMAIN_1.th5.{u} @DOMAIN_1.triple_isElement.{u})))
    (And.intro (And.intro @DOMAIN_1.th6.{u} (And.intro @DOMAIN_1.th7.{u} @DOMAIN_1.th8.{u}))
    (And.intro @DOMAIN_1.th9.{u} (And.intro @DOMAIN_1.th12.{u} @DOMAIN_1.quadruple_isElement.{u}))))
    (And.intro (And.intro (And.intro @DOMAIN_1.th13.{u} (And.intro @DOMAIN_1.th14.{u}
    @DOMAIN_1.th15.{u})) (And.intro @DOMAIN_1.th16.{u} (And.intro @DOMAIN_1.th17.{u}
    @DOMAIN_1.th18.{u}))) (And.intro (And.intro @DOMAIN_1.th19.{u} (And.intro @DOMAIN_1.th20.{u}
    @DOMAIN_1.th21.{u})) (And.intro @DOMAIN_1.th22.{u} (And.intro @DOMAIN_1.th23.{u}
    @DOMAIN_1.th24.{u}))))) (And.intro (And.intro (And.intro (And.intro @DOMAIN_1.th25.{u}
    (And.intro @DOMAIN_1.th26.{u} @DOMAIN_1.th27.{u})) (And.intro @DOMAIN_1.th28.{u} (And.intro
    @DOMAIN_1.th29.{u} @DOMAIN_1.th30.{u}))) (And.intro (And.intro @DOMAIN_1.th33.{u} (And.intro
    @DOMAIN_1.th34.{u} @DOMAIN_1.singleton_isSubset.{u})) (And.intro @DOMAIN_1.upair_isSubset.{u}
    (And.intro @DOMAIN_1.enumset3_isSubset.{u} @DOMAIN_1.enumset4_isSubset.{u})))) (And.intro
    (And.intro (And.intro @DOMAIN_1.enumset5_isSubset.{u} (And.intro @DOMAIN_1.enumset6_isSubset.{u}
    @DOMAIN_1.enumset7_isSubset.{u})) (And.intro @DOMAIN_1.enumset8_isSubset.{u} (And.intro
    @DOMAIN_1.sch_SubsetFD.{u} @DOMAIN_1.sch_SubsetFD2.{u}))) (And.intro (And.intro
    @DOMAIN_1.fst11_isElement.{u} (And.intro @DOMAIN_1.fst12_isElement.{u}
    @DOMAIN_1.snd21_isElement.{u})) (And.intro @DOMAIN_1.snd22_isElement.{u} (And.intro
    @DOMAIN_1.sch_AndScheme.{u} @DOMAIN_1.exists_cLinear_nonempty_subset.{u}))))))

/-- Conjunction of the 39 frontier theorems of FUNCT_3. -/
theorem article_FUNCT_3 : ((((((type_of% @FUNCT_3.imageFunc_unique.{u}) ∧
    (type_of% @FUNCT_3.th8.{u})) ∧ ((type_of% @FUNCT_3.th10.{u}) ∧ (type_of% @FUNCT_3.th12.{u}))) ∧
    (((type_of% @FUNCT_3.th15.{u}) ∧ (type_of% @FUNCT_3.th17.{u})) ∧ ((type_of% @FUNCT_3.th18.{u}) ∧
    ((type_of% @FUNCT_3.th19.{u}) ∧ (type_of% @FUNCT_3.imageFunc_isFunctionOf.{u}))))) ∧
    ((((type_of% @FUNCT_3.th23.{u}) ∧ (type_of% @FUNCT_3.th24.{u})) ∧ ((type_of% @FUNCT_3.th26.{u})
    ∧ ((type_of% @FUNCT_3.th28.{u}) ∧ (type_of% @FUNCT_3.th30.{u})))) ∧
    (((type_of% @FUNCT_3.th33.{u}) ∧ (type_of% @FUNCT_3.th34.{u})) ∧ ((type_of% @FUNCT_3.th35.{u}) ∧
    ((type_of% @FUNCT_3.th37.{u}) ∧ (type_of% @FUNCT_3.incl_eq_id.{u})))))) ∧
    (((((type_of% @FUNCT_3.incl_isFunctionOf.{u}) ∧ (type_of% @FUNCT_3.th41.{u})) ∧
    ((type_of% @FUNCT_3.th42.{u}) ∧ ((type_of% @FUNCT_3.th44.{u}) ∧ (type_of% @FUNCT_3.th46.{u}))))
    ∧ (((type_of% @FUNCT_3.th56.{u}) ∧ (type_of% @FUNCT_3.th57.{u})) ∧ ((type_of% @FUNCT_3.th59.{u})
    ∧ ((type_of% @FUNCT_3.th62.{u}) ∧ (type_of% @FUNCT_3.th64.{u}))))) ∧
    ((((type_of% @FUNCT_3.th70.{u}) ∧ (type_of% @FUNCT_3.th71.{u})) ∧ ((type_of% @FUNCT_3.th72.{u})
    ∧ ((type_of% @FUNCT_3.th73.{u}) ∧ (type_of% @FUNCT_3.th75.{u})))) ∧
    (((type_of% @FUNCT_3.th77.{u}) ∧ (type_of% @FUNCT_3.th80.{u})) ∧
    ((type_of% @FUNCT_3.productFunc_oneToOne.{u}) ∧ ((type_of% @FUNCT_3.exists_idempotent_binop.{u})
    ∧ (type_of% @FUNCT_3.idempotent_reduce.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FUNCT_3.imageFunc_unique.{u}
    @FUNCT_3.th8.{u}) (And.intro @FUNCT_3.th10.{u} @FUNCT_3.th12.{u})) (And.intro (And.intro
    @FUNCT_3.th15.{u} @FUNCT_3.th17.{u}) (And.intro @FUNCT_3.th18.{u} (And.intro @FUNCT_3.th19.{u}
    @FUNCT_3.imageFunc_isFunctionOf.{u})))) (And.intro (And.intro (And.intro @FUNCT_3.th23.{u}
    @FUNCT_3.th24.{u}) (And.intro @FUNCT_3.th26.{u} (And.intro @FUNCT_3.th28.{u}
    @FUNCT_3.th30.{u}))) (And.intro (And.intro @FUNCT_3.th33.{u} @FUNCT_3.th34.{u}) (And.intro
    @FUNCT_3.th35.{u} (And.intro @FUNCT_3.th37.{u} @FUNCT_3.incl_eq_id.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @FUNCT_3.incl_isFunctionOf.{u} @FUNCT_3.th41.{u}) (And.intro
    @FUNCT_3.th42.{u} (And.intro @FUNCT_3.th44.{u} @FUNCT_3.th46.{u}))) (And.intro (And.intro
    @FUNCT_3.th56.{u} @FUNCT_3.th57.{u}) (And.intro @FUNCT_3.th59.{u} (And.intro @FUNCT_3.th62.{u}
    @FUNCT_3.th64.{u})))) (And.intro (And.intro (And.intro @FUNCT_3.th70.{u} @FUNCT_3.th71.{u})
    (And.intro @FUNCT_3.th72.{u} (And.intro @FUNCT_3.th73.{u} @FUNCT_3.th75.{u}))) (And.intro
    (And.intro @FUNCT_3.th77.{u} @FUNCT_3.th80.{u}) (And.intro @FUNCT_3.productFunc_oneToOne.{u}
    (And.intro @FUNCT_3.exists_idempotent_binop.{u} @FUNCT_3.idempotent_reduce.{u}))))))

/-- Conjunction of the 71 frontier theorems of FUNCOP_1. -/
theorem article_FUNCOP_1 : (((((((type_of% @FUNCOP_1.tilde_tilde.{u}) ∧
    (type_of% @FUNCOP_1.th4.{u})) ∧ ((type_of% @FUNCOP_1.mapsTo_cluster.{u}) ∧
    (type_of% @FUNCOP_1.th15.{u}))) ∧ (((type_of% @FUNCOP_1.th16.{u}) ∧
    (type_of% @FUNCOP_1.th18.{u})) ∧ ((type_of% @FUNCOP_1.th19.{u}) ∧
    (type_of% @FUNCOP_1.th20.{u})))) ∧ ((((type_of% @FUNCOP_1.th21.{u}) ∧
    (type_of% @FUNCOP_1.th28.{u})) ∧ ((type_of% @FUNCOP_1.th30.{u}) ∧
    (type_of% @FUNCOP_1.th33.{u}))) ∧ (((type_of% @FUNCOP_1.th35.{u}) ∧
    (type_of% @FUNCOP_1.th39.{u})) ∧ ((type_of% @FUNCOP_1.th40.{u}) ∧ ((type_of% @FUNCOP_1.th41.{u})
    ∧ (type_of% @FUNCOP_1.th42.{u})))))) ∧ (((((type_of% @FUNCOP_1.th43.{u}) ∧
    (type_of% @FUNCOP_1.th44.{u})) ∧ ((type_of% @FUNCOP_1.th50.{u}) ∧
    (type_of% @FUNCOP_1.th51.{u}))) ∧ (((type_of% @FUNCOP_1.th55.{u}) ∧
    (type_of% @FUNCOP_1.th56.{u})) ∧ ((type_of% @FUNCOP_1.th57.{u}) ∧
    ((type_of% @FUNCOP_1.rng_isRelationOf_product.{u}) ∧
    (type_of% @FUNCOP_1.tilde_isFunctionOf_product.{u}))))) ∧ ((((type_of% @FUNCOP_1.th58.{u}) ∧
    (type_of% @FUNCOP_1.th59.{u})) ∧ ((type_of% @FUNCOP_1.th60.{u}) ∧
    (type_of% @FUNCOP_1.th61.{u}))) ∧ (((type_of% @FUNCOP_1.th62.{u}) ∧
    (type_of% @FUNCOP_1.th63.{u})) ∧ ((type_of% @FUNCOP_1.th64.{u}) ∧ ((type_of% @FUNCOP_1.th65.{u})
    ∧ (type_of% @FUNCOP_1.th66.{u}))))))) ∧ ((((((type_of% @FUNCOP_1.th67.{u}) ∧
    (type_of% @FUNCOP_1.th68.{u})) ∧ ((type_of% @FUNCOP_1.def6.{u}) ∧
    (type_of% @FUNCOP_1.exists_FunctionYielding.{u}))) ∧
    (((type_of% @FUNCOP_1.apply_FunctionYielding_isFunction.{u}) ∧
    (type_of% @FUNCOP_1.comp_FunctionYielding.{u})) ∧
    ((type_of% @FUNCOP_1.mapsTo_isEmptyYielding.{u}) ∧ ((type_of% @FUNCOP_1.th70.{u}) ∧
    (type_of% @FUNCOP_1.IFEQ_isElement.{u}))))) ∧ ((((type_of% @FUNCOP_1.th73.{u}) ∧
    (type_of% @FUNCOP_1.th74.{u})) ∧ ((type_of% @FUNCOP_1.th76.{u}) ∧
    (type_of% @FUNCOP_1.mapsTo2_isFunctionOf_singletons.{u}))) ∧
    (((type_of% @FUNCOP_1.dotArrow_isFunctionOf_singletons.{u}) ∧ (type_of% @FUNCOP_1.th77.{u})) ∧
    ((type_of% @FUNCOP_1.restrict_FunctionYielding.{u}) ∧
    ((type_of% @FUNCOP_1.mapsTo_FunctionYielding.{u}) ∧
    (type_of% @FUNCOP_1.exists_nonempty_constant.{u})))))) ∧
    (((((type_of% @FUNCOP_1.restrict_isConstant.{u}) ∧ (type_of% @FUNCOP_1.th78.{u})) ∧
    ((type_of% @FUNCOP_1.th79.{u}) ∧ (type_of% @FUNCOP_1.th80.{u}))) ∧
    (((type_of% @FUNCOP_1.th81.{u}) ∧ (type_of% @FUNCOP_1.th83.{u})) ∧
    ((type_of% @FUNCOP_1.mapsTo_isTotal.{u}) ∧ ((type_of% @FUNCOP_1.th85.{u}) ∧
    (type_of% @FUNCOP_1.th86.{u}))))) ∧
    ((((type_of% @FUNCOP_1.FunctionYielding_imp_RelationYielding.{u}) ∧
    (type_of% @FUNCOP_1.empty_isFunctionYielding.{u})) ∧ ((type_of% @FUNCOP_1.th87.{u}) ∧
    (type_of% @FUNCOP_1.th89.{u}))) ∧ (((type_of% @FUNCOP_1.mapsTo_isXdefined.{u}) ∧
    (type_of% @FUNCOP_1.mapsTo_isXvalued.{u})) ∧ ((type_of% @FUNCOP_1.dotArrow_isXvalued.{u}) ∧
    ((type_of% @FUNCOP_1.Y_valued_FunctionYielding.{u}) ∧
    (type_of% @FUNCOP_1.exists_total_PartFunc.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @FUNCOP_1.tilde_tilde.{u}
    @FUNCOP_1.th4.{u}) (And.intro @FUNCOP_1.mapsTo_cluster.{u} @FUNCOP_1.th15.{u})) (And.intro
    (And.intro @FUNCOP_1.th16.{u} @FUNCOP_1.th18.{u}) (And.intro @FUNCOP_1.th19.{u}
    @FUNCOP_1.th20.{u}))) (And.intro (And.intro (And.intro @FUNCOP_1.th21.{u} @FUNCOP_1.th28.{u})
    (And.intro @FUNCOP_1.th30.{u} @FUNCOP_1.th33.{u})) (And.intro (And.intro @FUNCOP_1.th35.{u}
    @FUNCOP_1.th39.{u}) (And.intro @FUNCOP_1.th40.{u} (And.intro @FUNCOP_1.th41.{u}
    @FUNCOP_1.th42.{u}))))) (And.intro (And.intro (And.intro (And.intro @FUNCOP_1.th43.{u}
    @FUNCOP_1.th44.{u}) (And.intro @FUNCOP_1.th50.{u} @FUNCOP_1.th51.{u})) (And.intro (And.intro
    @FUNCOP_1.th55.{u} @FUNCOP_1.th56.{u}) (And.intro @FUNCOP_1.th57.{u} (And.intro
    @FUNCOP_1.rng_isRelationOf_product.{u} @FUNCOP_1.tilde_isFunctionOf_product.{u})))) (And.intro
    (And.intro (And.intro @FUNCOP_1.th58.{u} @FUNCOP_1.th59.{u}) (And.intro @FUNCOP_1.th60.{u}
    @FUNCOP_1.th61.{u})) (And.intro (And.intro @FUNCOP_1.th62.{u} @FUNCOP_1.th63.{u}) (And.intro
    @FUNCOP_1.th64.{u} (And.intro @FUNCOP_1.th65.{u} @FUNCOP_1.th66.{u})))))) (And.intro (And.intro
    (And.intro (And.intro (And.intro @FUNCOP_1.th67.{u} @FUNCOP_1.th68.{u}) (And.intro
    @FUNCOP_1.def6.{u} @FUNCOP_1.exists_FunctionYielding.{u})) (And.intro (And.intro
    @FUNCOP_1.apply_FunctionYielding_isFunction.{u} @FUNCOP_1.comp_FunctionYielding.{u}) (And.intro
    @FUNCOP_1.mapsTo_isEmptyYielding.{u} (And.intro @FUNCOP_1.th70.{u}
    @FUNCOP_1.IFEQ_isElement.{u})))) (And.intro (And.intro (And.intro @FUNCOP_1.th73.{u}
    @FUNCOP_1.th74.{u}) (And.intro @FUNCOP_1.th76.{u}
    @FUNCOP_1.mapsTo2_isFunctionOf_singletons.{u})) (And.intro (And.intro
    @FUNCOP_1.dotArrow_isFunctionOf_singletons.{u} @FUNCOP_1.th77.{u}) (And.intro
    @FUNCOP_1.restrict_FunctionYielding.{u} (And.intro @FUNCOP_1.mapsTo_FunctionYielding.{u}
    @FUNCOP_1.exists_nonempty_constant.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @FUNCOP_1.restrict_isConstant.{u} @FUNCOP_1.th78.{u}) (And.intro @FUNCOP_1.th79.{u}
    @FUNCOP_1.th80.{u})) (And.intro (And.intro @FUNCOP_1.th81.{u} @FUNCOP_1.th83.{u}) (And.intro
    @FUNCOP_1.mapsTo_isTotal.{u} (And.intro @FUNCOP_1.th85.{u} @FUNCOP_1.th86.{u})))) (And.intro
    (And.intro (And.intro @FUNCOP_1.FunctionYielding_imp_RelationYielding.{u}
    @FUNCOP_1.empty_isFunctionYielding.{u}) (And.intro @FUNCOP_1.th87.{u} @FUNCOP_1.th89.{u}))
    (And.intro (And.intro @FUNCOP_1.mapsTo_isXdefined.{u} @FUNCOP_1.mapsTo_isXvalued.{u}) (And.intro
    @FUNCOP_1.dotArrow_isXvalued.{u} (And.intro @FUNCOP_1.Y_valued_FunctionYielding.{u}
    @FUNCOP_1.exists_total_PartFunc.{u})))))))

/-- Conjunction of the 68 frontier theorems of FUNCT_4. -/
theorem article_FUNCT_4 : (((((((type_of% @FUNCT_4.th2.{u}) ∧ (type_of% @FUNCT_4.th3.{u})) ∧
    ((type_of% @FUNCT_4.th4.{u}) ∧ (type_of% @FUNCT_4.th6.{u}))) ∧ (((type_of% @FUNCT_4.th7.{u}) ∧
    (type_of% @FUNCT_4.th8.{u})) ∧ ((type_of% @FUNCT_4.th9.{u}) ∧
    (type_of% @FUNCT_4.override_idempotence.{u})))) ∧ ((((type_of% @FUNCT_4.th16.{u}) ∧
    (type_of% @FUNCT_4.th18.{u})) ∧ ((type_of% @FUNCT_4.th22.{u}) ∧ (type_of% @FUNCT_4.th26.{u}))) ∧
    (((type_of% @FUNCT_4.th33.{u}) ∧ (type_of% @FUNCT_4.th36.{u})) ∧ ((type_of% @FUNCT_4.th38.{u}) ∧
    ((type_of% @FUNCT_4.th39.{u}) ∧ (type_of% @FUNCT_4.th40.{u})))))) ∧
    (((((type_of% @FUNCT_4.th44.{u}) ∧ (type_of% @FUNCT_4.th50.{u})) ∧ ((type_of% @FUNCT_4.th53.{u})
    ∧ (type_of% @FUNCT_4.th61.{u}))) ∧ (((type_of% @FUNCT_4.th64.{u}) ∧
    (type_of% @FUNCT_4.th65.{u})) ∧ ((type_of% @FUNCT_4.th66.{u}) ∧ (type_of% @FUNCT_4.th68.{u}))))
    ∧ ((((type_of% @FUNCT_4.th69.{u}) ∧ (type_of% @FUNCT_4.th73.{u})) ∧
    ((type_of% @FUNCT_4.th75.{u}) ∧ (type_of% @FUNCT_4.th76.{u}))) ∧ (((type_of% @FUNCT_4.th77.{u})
    ∧ (type_of% @FUNCT_4.th78.{u})) ∧ ((type_of% @FUNCT_4.th79.{u}) ∧ ((type_of% @FUNCT_4.th80.{u})
    ∧ (type_of% @FUNCT_4.th86.{u}))))))) ∧ ((((((type_of% @FUNCT_4.th89.{u}) ∧
    (type_of% @FUNCT_4.th90.{u})) ∧ ((type_of% @FUNCT_4.th91.{u}) ∧ (type_of% @FUNCT_4.th92.{u}))) ∧
    (((type_of% @FUNCT_4.th94.{u}) ∧ (type_of% @FUNCT_4.th95.{u})) ∧ ((type_of% @FUNCT_4.th101.{u})
    ∧ (type_of% @FUNCT_4.th104.{u})))) ∧ ((((type_of% @FUNCT_4.th107.{u}) ∧
    (type_of% @FUNCT_4.th108.{u})) ∧ ((type_of% @FUNCT_4.override_nonempty_left.{u}) ∧
    (type_of% @FUNCT_4.override_isEmptyYielding.{u}))) ∧
    (((type_of% @FUNCT_4.override_isPartFunc.{u}) ∧ (type_of% @FUNCT_4.th110.{u})) ∧
    ((type_of% @FUNCT_4.override_isFunctionYielding.{u}) ∧
    ((type_of% @FUNCT_4.override_isXdefined.{u}) ∧
    (type_of% @FUNCT_4.override_isTotal_left.{u})))))) ∧
    (((((type_of% @FUNCT_4.override_isTotal_right.{u}) ∧ (type_of% @FUNCT_4.override_isXvalued.{u}))
    ∧ ((type_of% @FUNCT_4.th111.{u}) ∧ (type_of% @FUNCT_4.th112.{u}))) ∧
    (((type_of% @FUNCT_4.th113.{u}) ∧ (type_of% @FUNCT_4.th114.{u})) ∧
    ((type_of% @FUNCT_4.pairMapsTo_isXdefined.{u}) ∧ (type_of% @FUNCT_4.th115.{u})))) ∧
    ((((type_of% @FUNCT_4.th116.{u}) ∧ (type_of% @FUNCT_4.th118.{u})) ∧
    ((type_of% @FUNCT_4.th119.{u}) ∧ (type_of% @FUNCT_4.th120.{u}))) ∧
    (((type_of% @FUNCT_4.th121.{u}) ∧ (type_of% @FUNCT_4.th122.{u})) ∧
    ((type_of% @FUNCT_4.th124.{u}) ∧ ((type_of% @FUNCT_4.dotArrow_isTrivial.{u}) ∧
    (type_of% @FUNCT_4.th125.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @FUNCT_4.th2.{u}
    @FUNCT_4.th3.{u}) (And.intro @FUNCT_4.th4.{u} @FUNCT_4.th6.{u})) (And.intro (And.intro
    @FUNCT_4.th7.{u} @FUNCT_4.th8.{u}) (And.intro @FUNCT_4.th9.{u}
    @FUNCT_4.override_idempotence.{u}))) (And.intro (And.intro (And.intro @FUNCT_4.th16.{u}
    @FUNCT_4.th18.{u}) (And.intro @FUNCT_4.th22.{u} @FUNCT_4.th26.{u})) (And.intro (And.intro
    @FUNCT_4.th33.{u} @FUNCT_4.th36.{u}) (And.intro @FUNCT_4.th38.{u} (And.intro @FUNCT_4.th39.{u}
    @FUNCT_4.th40.{u}))))) (And.intro (And.intro (And.intro (And.intro @FUNCT_4.th44.{u}
    @FUNCT_4.th50.{u}) (And.intro @FUNCT_4.th53.{u} @FUNCT_4.th61.{u})) (And.intro (And.intro
    @FUNCT_4.th64.{u} @FUNCT_4.th65.{u}) (And.intro @FUNCT_4.th66.{u} @FUNCT_4.th68.{u})))
    (And.intro (And.intro (And.intro @FUNCT_4.th69.{u} @FUNCT_4.th73.{u}) (And.intro
    @FUNCT_4.th75.{u} @FUNCT_4.th76.{u})) (And.intro (And.intro @FUNCT_4.th77.{u} @FUNCT_4.th78.{u})
    (And.intro @FUNCT_4.th79.{u} (And.intro @FUNCT_4.th80.{u} @FUNCT_4.th86.{u})))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro @FUNCT_4.th89.{u} @FUNCT_4.th90.{u}) (And.intro
    @FUNCT_4.th91.{u} @FUNCT_4.th92.{u})) (And.intro (And.intro @FUNCT_4.th94.{u} @FUNCT_4.th95.{u})
    (And.intro @FUNCT_4.th101.{u} @FUNCT_4.th104.{u}))) (And.intro (And.intro (And.intro
    @FUNCT_4.th107.{u} @FUNCT_4.th108.{u}) (And.intro @FUNCT_4.override_nonempty_left.{u}
    @FUNCT_4.override_isEmptyYielding.{u})) (And.intro (And.intro @FUNCT_4.override_isPartFunc.{u}
    @FUNCT_4.th110.{u}) (And.intro @FUNCT_4.override_isFunctionYielding.{u} (And.intro
    @FUNCT_4.override_isXdefined.{u} @FUNCT_4.override_isTotal_left.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @FUNCT_4.override_isTotal_right.{u} @FUNCT_4.override_isXvalued.{u})
    (And.intro @FUNCT_4.th111.{u} @FUNCT_4.th112.{u})) (And.intro (And.intro @FUNCT_4.th113.{u}
    @FUNCT_4.th114.{u}) (And.intro @FUNCT_4.pairMapsTo_isXdefined.{u} @FUNCT_4.th115.{u})))
    (And.intro (And.intro (And.intro @FUNCT_4.th116.{u} @FUNCT_4.th118.{u}) (And.intro
    @FUNCT_4.th119.{u} @FUNCT_4.th120.{u})) (And.intro (And.intro @FUNCT_4.th121.{u}
    @FUNCT_4.th122.{u}) (And.intro @FUNCT_4.th124.{u} (And.intro @FUNCT_4.dotArrow_isTrivial.{u}
    @FUNCT_4.th125.{u})))))))

/-- Conjunction of the 35 frontier theorems of ORDINAL2. -/
theorem article_ORDINAL2 : ((((((type_of% @ORDINAL2.th3.{u}) ∧ (type_of% @ORDINAL2.def1.{u})) ∧
    ((type_of% @ORDINAL2.th10.{u}) ∧ (type_of% @ORDINAL2.th11.{u}))) ∧
    (((type_of% @ORDINAL2.th12.{u}) ∧ (type_of% @ORDINAL2.th14.{u})) ∧
    ((type_of% @ORDINAL2.th15.{u}) ∧ (type_of% @ORDINAL2.th16.{u})))) ∧
    ((((type_of% @ORDINAL2.th24.{u}) ∧ (type_of% @ORDINAL2.def4.{u})) ∧
    ((type_of% @ORDINAL2.empty_isOrdinalSequence.{u}) ∧
    (type_of% @ORDINAL2.tsequence_of_ordinal_yielding.{u}))) ∧
    (((type_of% @ORDINAL2.sch_TSResult.{u}) ∧ (type_of% @ORDINAL2.sch_OSResult.{u})) ∧
    ((type_of% @ORDINAL2.sch_OSResult0.{u}) ∧ ((type_of% @ORDINAL2.sch_OSResultS.{u}) ∧
    (type_of% @ORDINAL2.sch_OSResultL.{u})))))) ∧ (((((type_of% @ORDINAL2.def6.{u}) ∧
    (type_of% @ORDINAL2.limSup_isOrdinal.{u})) ∧ ((type_of% @ORDINAL2.limInf_isOrdinal.{u}) ∧
    (type_of% @ORDINAL2.def7.{u}))) ∧ (((type_of% @ORDINAL2.def8.{u}) ∧
    (type_of% @ORDINAL2.def9.{u})) ∧ ((type_of% @ORDINAL2.def11.{u}) ∧
    ((type_of% @ORDINAL2.limAt_isOrdinal.{u}) ∧ (type_of% @ORDINAL2.def12.{u}))))) ∧
    ((((type_of% @ORDINAL2.def13.{u}) ∧ (type_of% @ORDINAL2.exists_limitOrdinal.{u})) ∧
    ((type_of% @ORDINAL2.element_isOrdinal.{u}) ∧ (type_of% @ORDINAL2.th47.{u}))) ∧
    (((type_of% @ORDINAL2.def17.{u}) ∧ (type_of% @ORDINAL2.th50.{u})) ∧
    ((type_of% @ORDINAL2.IFEQ_natural.{u}) ∧ ((type_of% @ORDINAL2.sch_LambdaRecEx.{u}) ∧
    (type_of% @ORDINAL2.sch_LambdaRecUn.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @ORDINAL2.th3.{u} @ORDINAL2.def1.{u})
    (And.intro @ORDINAL2.th10.{u} @ORDINAL2.th11.{u})) (And.intro (And.intro @ORDINAL2.th12.{u}
    @ORDINAL2.th14.{u}) (And.intro @ORDINAL2.th15.{u} @ORDINAL2.th16.{u}))) (And.intro (And.intro
    (And.intro @ORDINAL2.th24.{u} @ORDINAL2.def4.{u}) (And.intro
    @ORDINAL2.empty_isOrdinalSequence.{u} @ORDINAL2.tsequence_of_ordinal_yielding.{u})) (And.intro
    (And.intro @ORDINAL2.sch_TSResult.{u} @ORDINAL2.sch_OSResult.{u}) (And.intro
    @ORDINAL2.sch_OSResult0.{u} (And.intro @ORDINAL2.sch_OSResultS.{u}
    @ORDINAL2.sch_OSResultL.{u}))))) (And.intro (And.intro (And.intro (And.intro @ORDINAL2.def6.{u}
    @ORDINAL2.limSup_isOrdinal.{u}) (And.intro @ORDINAL2.limInf_isOrdinal.{u} @ORDINAL2.def7.{u}))
    (And.intro (And.intro @ORDINAL2.def8.{u} @ORDINAL2.def9.{u}) (And.intro @ORDINAL2.def11.{u}
    (And.intro @ORDINAL2.limAt_isOrdinal.{u} @ORDINAL2.def12.{u})))) (And.intro (And.intro
    (And.intro @ORDINAL2.def13.{u} @ORDINAL2.exists_limitOrdinal.{u}) (And.intro
    @ORDINAL2.element_isOrdinal.{u} @ORDINAL2.th47.{u})) (And.intro (And.intro @ORDINAL2.def17.{u}
    @ORDINAL2.th50.{u}) (And.intro @ORDINAL2.IFEQ_natural.{u} (And.intro
    @ORDINAL2.sch_LambdaRecEx.{u} @ORDINAL2.sch_LambdaRecUn.{u}))))))

/-- Conjunction of the 28 frontier theorems of ORDINAL3. -/
theorem article_ORDINAL3 : (((((type_of% @ORDINAL3.th2.{u}) ∧ ((type_of% @ORDINAL3.th3.{u}) ∧
    (type_of% @ORDINAL3.th9.{u}))) ∧ (((type_of% @ORDINAL3.th10.{u}) ∧
    (type_of% @ORDINAL3.th11.{u})) ∧ ((type_of% @ORDINAL3.union_isOrdinal.{u}) ∧
    (type_of% @ORDINAL3.inter_isOrdinal.{u})))) ∧ (((type_of% @ORDINAL3.th12.{u}) ∧
    ((type_of% @ORDINAL3.th13.{u}) ∧ (type_of% @ORDINAL3.th17.{u}))) ∧
    (((type_of% @ORDINAL3.th25.{u}) ∧ (type_of% @ORDINAL3.th32.{u})) ∧
    ((type_of% @ORDINAL3.def2.{u}) ∧ (type_of% @ORDINAL3.def3.{u}))))) ∧
    ((((type_of% @ORDINAL3.th43.{u}) ∧ ((type_of% @ORDINAL3.th45.{u}) ∧
    (type_of% @ORDINAL3.th51.{u}))) ∧ (((type_of% @ORDINAL3.th55.{u}) ∧
    (type_of% @ORDINAL3.th57.{u})) ∧ ((type_of% @ORDINAL3.th58.{u}) ∧
    (type_of% @ORDINAL3.th59.{u})))) ∧ (((type_of% @ORDINAL3.th60.{u}) ∧
    ((type_of% @ORDINAL3.th61.{u}) ∧ (type_of% @ORDINAL3.th62.{u}))) ∧
    (((type_of% @ORDINAL3.th63.{u}) ∧ (type_of% @ORDINAL3.th67.{u})) ∧
    ((type_of% @ORDINAL3.th69.{u}) ∧ (type_of% @ORDINAL3.th73.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ORDINAL3.th2.{u} (And.intro @ORDINAL3.th3.{u}
    @ORDINAL3.th9.{u})) (And.intro (And.intro @ORDINAL3.th10.{u} @ORDINAL3.th11.{u}) (And.intro
    @ORDINAL3.union_isOrdinal.{u} @ORDINAL3.inter_isOrdinal.{u}))) (And.intro (And.intro
    @ORDINAL3.th12.{u} (And.intro @ORDINAL3.th13.{u} @ORDINAL3.th17.{u})) (And.intro (And.intro
    @ORDINAL3.th25.{u} @ORDINAL3.th32.{u}) (And.intro @ORDINAL3.def2.{u} @ORDINAL3.def3.{u}))))
    (And.intro (And.intro (And.intro @ORDINAL3.th43.{u} (And.intro @ORDINAL3.th45.{u}
    @ORDINAL3.th51.{u})) (And.intro (And.intro @ORDINAL3.th55.{u} @ORDINAL3.th57.{u}) (And.intro
    @ORDINAL3.th58.{u} @ORDINAL3.th59.{u}))) (And.intro (And.intro @ORDINAL3.th60.{u} (And.intro
    @ORDINAL3.th61.{u} @ORDINAL3.th62.{u})) (And.intro (And.intro @ORDINAL3.th63.{u}
    @ORDINAL3.th67.{u}) (And.intro @ORDINAL3.th69.{u} @ORDINAL3.th73.{u})))))

/-- Conjunction of the 4 frontier theorems of WELLSET1. -/
theorem article_WELLSET1 : (((type_of% @WELLSET1.th2.{u}) ∧ (type_of% @WELLSET1.th5.{u})) ∧
    ((type_of% @WELLSET1.lm1.{u}) ∧ (type_of% @WELLSET1.th6.{u}))) :=
  (And.intro (And.intro @WELLSET1.th2.{u} @WELLSET1.th5.{u}) (And.intro @WELLSET1.lm1.{u}
    @WELLSET1.th6.{u}))

/-- Conjunction of the 8 frontier theorems of MULTOP_1. -/
theorem article_MULTOP_1 : ((((type_of% @MULTOP_1.th3.{u}) ∧
    (type_of% @MULTOP_1.apply3_triOp_isElement.{u})) ∧ ((type_of% @MULTOP_1.sch_TriOpEx.{u}) ∧
    (type_of% @MULTOP_1.sch_TriOpLambda.{u}))) ∧ (((type_of% @MULTOP_1.th6.{u}) ∧
    (type_of% @MULTOP_1.apply4_quaOp_isElement.{u})) ∧ ((type_of% @MULTOP_1.sch_QuaOpEx.{u}) ∧
    (type_of% @MULTOP_1.sch_QuaOpLambda.{u})))) :=
  (And.intro (And.intro (And.intro @MULTOP_1.th3.{u} @MULTOP_1.apply3_triOp_isElement.{u})
    (And.intro @MULTOP_1.sch_TriOpEx.{u} @MULTOP_1.sch_TriOpLambda.{u})) (And.intro (And.intro
    @MULTOP_1.th6.{u} @MULTOP_1.apply4_quaOp_isElement.{u}) (And.intro @MULTOP_1.sch_QuaOpEx.{u}
    @MULTOP_1.sch_QuaOpLambda.{u})))

/-- Conjunction of the 21 frontier theorems of SYSREL. -/
theorem article_SYSREL : (((((type_of% @SYSREL.th2.{u}) ∧ (type_of% @SYSREL.th4.{u})) ∧
    ((type_of% @SYSREL.th5.{u}) ∧ ((type_of% @SYSREL.th7.{u}) ∧ (type_of% @SYSREL.th9.{u})))) ∧
    (((type_of% @SYSREL.th10.{u}) ∧ (type_of% @SYSREL.th16.{u})) ∧ ((type_of% @SYSREL.th17.{u}) ∧
    ((type_of% @SYSREL.th18.{u}) ∧ (type_of% @SYSREL.th19.{u}))))) ∧ ((((type_of% @SYSREL.th20.{u})
    ∧ (type_of% @SYSREL.th21.{u})) ∧ ((type_of% @SYSREL.th23.{u}) ∧ ((type_of% @SYSREL.th24.{u}) ∧
    (type_of% @SYSREL.CL_eq.{u})))) ∧ (((type_of% @SYSREL.th30.{u}) ∧ ((type_of% @SYSREL.th31.{u}) ∧
    (type_of% @SYSREL.th33.{u}))) ∧ ((type_of% @SYSREL.th36.{u}) ∧ ((type_of% @SYSREL.th37.{u}) ∧
    (type_of% @SYSREL.th40.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @SYSREL.th2.{u} @SYSREL.th4.{u}) (And.intro
    @SYSREL.th5.{u} (And.intro @SYSREL.th7.{u} @SYSREL.th9.{u}))) (And.intro (And.intro
    @SYSREL.th10.{u} @SYSREL.th16.{u}) (And.intro @SYSREL.th17.{u} (And.intro @SYSREL.th18.{u}
    @SYSREL.th19.{u})))) (And.intro (And.intro (And.intro @SYSREL.th20.{u} @SYSREL.th21.{u})
    (And.intro @SYSREL.th23.{u} (And.intro @SYSREL.th24.{u} @SYSREL.CL_eq.{u}))) (And.intro
    (And.intro @SYSREL.th30.{u} (And.intro @SYSREL.th31.{u} @SYSREL.th33.{u})) (And.intro
    @SYSREL.th36.{u} (And.intro @SYSREL.th37.{u} @SYSREL.th40.{u})))))

/-- Conjunction of the 38 frontier theorems of FINSET_1. -/
theorem article_FINSET_1 : ((((((type_of% @FINSET_1.exists_nonempty_finite.{u}) ∧
    (type_of% @FINSET_1.sch_OLambdaC.{u})) ∧ ((type_of% @FINSET_1.enumset8_isFinite.{u}) ∧
    (type_of% @FINSET_1.product4_isFinite.{u}))) ∧ (((type_of% @FINSET_1.symmDiff_isFinite.{u}) ∧
    (type_of% @FINSET_1.exists_nonempty_finite_subset.{u})) ∧ ((type_of% @FINSET_1.def2.{u}) ∧
    ((type_of% @FINSET_1.def3.{u}) ∧ (type_of% @FINSET_1.def5.{u}))))) ∧
    ((((type_of% @FINSET_1.th15.{u}) ∧ (type_of% @FINSET_1.def6.{u})) ∧
    ((type_of% @FINSET_1.exists_nonempty_finite_function.{u}) ∧
    ((type_of% @FINSET_1.comp_finite.{u}) ∧ (type_of% @FINSET_1.functionOf_finite.{u})))) ∧
    (((type_of% @FINSET_1.singleton_invimage_finite.{u}) ∧ (type_of% @FINSET_1.override_finite.{u}))
    ∧ ((type_of% @FINSET_1.pairMapsTo_finite.{u}) ∧ ((type_of% @FINSET_1.restrictRng_finite.{u}) ∧
    (type_of% @FINSET_1.restrict_finite_relation.{u})))))) ∧
    (((((type_of% @FINSET_1.restrict_finite_domain.{u}) ∧ (type_of% @FINSET_1.field_finite.{u})) ∧
    ((type_of% @FINSET_1.infinite_nontrivial.{u}) ∧
    (type_of% @FINSET_1.exists_finite_nontrivial_subset.{u}))) ∧
    (((type_of% @FINSET_1.empty_finiteMembered.{u}) ∧
    (type_of% @FINSET_1.member_of_finiteMembered.{u})) ∧
    ((type_of% @FINSET_1.exists_nonempty_finite_finiteMembered.{u}) ∧
    ((type_of% @FINSET_1.singleton_finiteMembered.{u}) ∧
    (type_of% @FINSET_1.bool_finiteMembered.{u}))))) ∧
    ((((type_of% @FINSET_1.upair_finiteMembered.{u}) ∧
    (type_of% @FINSET_1.subset_finiteMembered.{u})) ∧ ((type_of% @FINSET_1.union_finiteMembered.{u})
    ∧ ((type_of% @FINSET_1.exists_nonempty_finiteYielding_function.{u}) ∧
    (type_of% @FINSET_1.empty_relation_finiteYielding.{u})))) ∧
    (((type_of% @FINSET_1.apply_finiteYielding.{u}) ∧ (type_of% @FINSET_1.range_finiteMembered.{u}))
    ∧ ((type_of% @FINSET_1.exists_finite_defined_compatible.{u}) ∧
    ((type_of% @FINSET_1.exists_finite_defined_valued.{u}) ∧
    (type_of% @FINSET_1.exists_nonempty_finite_defined_valued.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FINSET_1.exists_nonempty_finite.{u}
    @FINSET_1.sch_OLambdaC.{u}) (And.intro @FINSET_1.enumset8_isFinite.{u}
    @FINSET_1.product4_isFinite.{u})) (And.intro (And.intro @FINSET_1.symmDiff_isFinite.{u}
    @FINSET_1.exists_nonempty_finite_subset.{u}) (And.intro @FINSET_1.def2.{u} (And.intro
    @FINSET_1.def3.{u} @FINSET_1.def5.{u})))) (And.intro (And.intro (And.intro @FINSET_1.th15.{u}
    @FINSET_1.def6.{u}) (And.intro @FINSET_1.exists_nonempty_finite_function.{u} (And.intro
    @FINSET_1.comp_finite.{u} @FINSET_1.functionOf_finite.{u}))) (And.intro (And.intro
    @FINSET_1.singleton_invimage_finite.{u} @FINSET_1.override_finite.{u}) (And.intro
    @FINSET_1.pairMapsTo_finite.{u} (And.intro @FINSET_1.restrictRng_finite.{u}
    @FINSET_1.restrict_finite_relation.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @FINSET_1.restrict_finite_domain.{u} @FINSET_1.field_finite.{u}) (And.intro
    @FINSET_1.infinite_nontrivial.{u} @FINSET_1.exists_finite_nontrivial_subset.{u})) (And.intro
    (And.intro @FINSET_1.empty_finiteMembered.{u} @FINSET_1.member_of_finiteMembered.{u}) (And.intro
    @FINSET_1.exists_nonempty_finite_finiteMembered.{u} (And.intro
    @FINSET_1.singleton_finiteMembered.{u} @FINSET_1.bool_finiteMembered.{u})))) (And.intro
    (And.intro (And.intro @FINSET_1.upair_finiteMembered.{u} @FINSET_1.subset_finiteMembered.{u})
    (And.intro @FINSET_1.union_finiteMembered.{u} (And.intro
    @FINSET_1.exists_nonempty_finiteYielding_function.{u}
    @FINSET_1.empty_relation_finiteYielding.{u}))) (And.intro (And.intro
    @FINSET_1.apply_finiteYielding.{u} @FINSET_1.range_finiteMembered.{u}) (And.intro
    @FINSET_1.exists_finite_defined_compatible.{u} (And.intro
    @FINSET_1.exists_finite_defined_valued.{u}
    @FINSET_1.exists_nonempty_finite_defined_valued.{u}))))))

/-- Conjunction of the 21 frontier theorems of FINSUB_1. -/
theorem article_FINSUB_1 : (((((type_of% @FINSUB_1.def1.{u}) ∧ (type_of% @FINSUB_1.def2.{u})) ∧
    ((type_of% @FINSUB_1.def3.{u}) ∧ ((type_of% @FINSUB_1.def4.{u}) ∧
    (type_of% @FINSUB_1.preBoolean_isCupClosed.{u})))) ∧
    (((type_of% @FINSUB_1.preBoolean_isDiffClosed.{u}) ∧
    (type_of% @FINSUB_1.cupClosed_diffClosed_isPreBoolean.{u})) ∧
    ((type_of% @FINSUB_1.exists_nonempty_closed.{u}) ∧ ((type_of% @FINSUB_1.th4.{u}) ∧
    (type_of% @FINSUB_1.th5.{u}))))) ∧ ((((type_of% @FINSUB_1.th6.{u}) ∧
    (type_of% @FINSUB_1.inter_mem.{u})) ∧ ((type_of% @FINSUB_1.symmDiff_mem.{u}) ∧
    ((type_of% @FINSUB_1.bool_isPreBoolean.{u}) ∧ (type_of% @FINSUB_1.th9.{u})))) ∧
    (((type_of% @FINSUB_1.th11.{u}) ∧ ((type_of% @FINSUB_1.th12.{u}) ∧
    (type_of% @FINSUB_1.th15.{u}))) ∧ ((type_of% @FINSUB_1.th16.{u}) ∧
    ((type_of% @FINSUB_1.th17.{u}) ∧ (type_of% @FINSUB_1.th18.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @FINSUB_1.def1.{u} @FINSUB_1.def2.{u}) (And.intro
    @FINSUB_1.def3.{u} (And.intro @FINSUB_1.def4.{u} @FINSUB_1.preBoolean_isCupClosed.{u})))
    (And.intro (And.intro @FINSUB_1.preBoolean_isDiffClosed.{u}
    @FINSUB_1.cupClosed_diffClosed_isPreBoolean.{u}) (And.intro @FINSUB_1.exists_nonempty_closed.{u}
    (And.intro @FINSUB_1.th4.{u} @FINSUB_1.th5.{u})))) (And.intro (And.intro (And.intro
    @FINSUB_1.th6.{u} @FINSUB_1.inter_mem.{u}) (And.intro @FINSUB_1.symmDiff_mem.{u} (And.intro
    @FINSUB_1.bool_isPreBoolean.{u} @FINSUB_1.th9.{u}))) (And.intro (And.intro @FINSUB_1.th11.{u}
    (And.intro @FINSUB_1.th12.{u} @FINSUB_1.th15.{u})) (And.intro @FINSUB_1.th16.{u} (And.intro
    @FINSUB_1.th17.{u} @FINSUB_1.th18.{u})))))

/-- Conjunction of the 68 frontier theorems of ORDERS_1. -/
theorem article_ORDERS_1 : (((((((type_of% @ORDERS_1.th7.{u}) ∧ (type_of% @ORDERS_1.def1.{u})) ∧
    ((type_of% @ORDERS_1.def2.{u}) ∧ (type_of% @ORDERS_1.def3.{u}))) ∧
    (((type_of% @ORDERS_1.th12.{u}) ∧ (type_of% @ORDERS_1.th11.{u})) ∧
    ((type_of% @ORDERS_1.def4.{u}) ∧ (type_of% @ORDERS_1.def5.{u})))) ∧
    ((((type_of% @ORDERS_1.def6.{u}) ∧ (type_of% @ORDERS_1.def7.{u})) ∧
    ((type_of% @ORDERS_1.def8.{u}) ∧ (type_of% @ORDERS_1.th14.{u}))) ∧
    (((type_of% @ORDERS_1.th16.{u}) ∧ (type_of% @ORDERS_1.th17.{u})) ∧
    ((type_of% @ORDERS_1.th19.{u}) ∧ ((type_of% @ORDERS_1.th20.{u}) ∧
    (type_of% @ORDERS_1.th23.{u})))))) ∧ (((((type_of% @ORDERS_1.th24.{u}) ∧
    (type_of% @ORDERS_1.th25.{u})) ∧ ((type_of% @ORDERS_1.th26.{u}) ∧
    (type_of% @ORDERS_1.th27.{u}))) ∧ (((type_of% @ORDERS_1.th30.{u}) ∧
    (type_of% @ORDERS_1.th32.{u})) ∧ ((type_of% @ORDERS_1.th33.{u}) ∧
    (type_of% @ORDERS_1.th37.{u})))) ∧ ((((type_of% @ORDERS_1.th38.{u}) ∧
    (type_of% @ORDERS_1.th39.{u})) ∧ ((type_of% @ORDERS_1.th40.{u}) ∧
    (type_of% @ORDERS_1.th42.{u}))) ∧ (((type_of% @ORDERS_1.th43.{u}) ∧
    (type_of% @ORDERS_1.th46.{u})) ∧ ((type_of% @ORDERS_1.th47.{u}) ∧ ((type_of% @ORDERS_1.th48.{u})
    ∧ (type_of% @ORDERS_1.def9.{u}))))))) ∧ ((((((type_of% @ORDERS_1.def10.{u}) ∧
    (type_of% @ORDERS_1.def11.{u})) ∧ ((type_of% @ORDERS_1.def12.{u}) ∧
    (type_of% @ORDERS_1.def13.{u}))) ∧ (((type_of% @ORDERS_1.def14.{u}) ∧
    (type_of% @ORDERS_1.th50.{u})) ∧ ((type_of% @ORDERS_1.th53.{u}) ∧
    (type_of% @ORDERS_1.th54.{u})))) ∧ ((((type_of% @ORDERS_1.th55.{u}) ∧
    (type_of% @ORDERS_1.th56.{u})) ∧ ((type_of% @ORDERS_1.th57.{u}) ∧
    (type_of% @ORDERS_1.th58.{u}))) ∧ (((type_of% @ORDERS_1.th60.{u}) ∧
    (type_of% @ORDERS_1.th62.{u})) ∧ ((type_of% @ORDERS_1.th64.{u}) ∧ ((type_of% @ORDERS_1.th68.{u})
    ∧ (type_of% @ORDERS_1.th69.{u})))))) ∧ (((((type_of% @ORDERS_1.sch_ZornMin.{u}) ∧
    (type_of% @ORDERS_1.th70.{u})) ∧ ((type_of% @ORDERS_1.th71.{u}) ∧
    (type_of% @ORDERS_1.th72.{u}))) ∧ (((type_of% @ORDERS_1.th73.{u}) ∧
    (type_of% @ORDERS_1.th74.{u})) ∧ ((type_of% @ORDERS_1.th75.{u}) ∧
    (type_of% @ORDERS_1.th76.{u})))) ∧ ((((type_of% @ORDERS_1.th77.{u}) ∧
    (type_of% @ORDERS_1.th78.{u})) ∧ ((type_of% @ORDERS_1.th79.{u}) ∧
    (type_of% @ORDERS_1.th80.{u}))) ∧ (((type_of% @ORDERS_1.th81.{u}) ∧
    (type_of% @ORDERS_1.th82.{u})) ∧ ((type_of% @ORDERS_1.th84.{u}) ∧ ((type_of% @ORDERS_1.th87.{u})
    ∧ (type_of% @ORDERS_1.th88.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @ORDERS_1.th7.{u}
    @ORDERS_1.def1.{u}) (And.intro @ORDERS_1.def2.{u} @ORDERS_1.def3.{u})) (And.intro (And.intro
    @ORDERS_1.th12.{u} @ORDERS_1.th11.{u}) (And.intro @ORDERS_1.def4.{u} @ORDERS_1.def5.{u})))
    (And.intro (And.intro (And.intro @ORDERS_1.def6.{u} @ORDERS_1.def7.{u}) (And.intro
    @ORDERS_1.def8.{u} @ORDERS_1.th14.{u})) (And.intro (And.intro @ORDERS_1.th16.{u}
    @ORDERS_1.th17.{u}) (And.intro @ORDERS_1.th19.{u} (And.intro @ORDERS_1.th20.{u}
    @ORDERS_1.th23.{u}))))) (And.intro (And.intro (And.intro (And.intro @ORDERS_1.th24.{u}
    @ORDERS_1.th25.{u}) (And.intro @ORDERS_1.th26.{u} @ORDERS_1.th27.{u})) (And.intro (And.intro
    @ORDERS_1.th30.{u} @ORDERS_1.th32.{u}) (And.intro @ORDERS_1.th33.{u} @ORDERS_1.th37.{u})))
    (And.intro (And.intro (And.intro @ORDERS_1.th38.{u} @ORDERS_1.th39.{u}) (And.intro
    @ORDERS_1.th40.{u} @ORDERS_1.th42.{u})) (And.intro (And.intro @ORDERS_1.th43.{u}
    @ORDERS_1.th46.{u}) (And.intro @ORDERS_1.th47.{u} (And.intro @ORDERS_1.th48.{u}
    @ORDERS_1.def9.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @ORDERS_1.def10.{u} @ORDERS_1.def11.{u}) (And.intro @ORDERS_1.def12.{u} @ORDERS_1.def13.{u}))
    (And.intro (And.intro @ORDERS_1.def14.{u} @ORDERS_1.th50.{u}) (And.intro @ORDERS_1.th53.{u}
    @ORDERS_1.th54.{u}))) (And.intro (And.intro (And.intro @ORDERS_1.th55.{u} @ORDERS_1.th56.{u})
    (And.intro @ORDERS_1.th57.{u} @ORDERS_1.th58.{u})) (And.intro (And.intro @ORDERS_1.th60.{u}
    @ORDERS_1.th62.{u}) (And.intro @ORDERS_1.th64.{u} (And.intro @ORDERS_1.th68.{u}
    @ORDERS_1.th69.{u}))))) (And.intro (And.intro (And.intro (And.intro @ORDERS_1.sch_ZornMin.{u}
    @ORDERS_1.th70.{u}) (And.intro @ORDERS_1.th71.{u} @ORDERS_1.th72.{u})) (And.intro (And.intro
    @ORDERS_1.th73.{u} @ORDERS_1.th74.{u}) (And.intro @ORDERS_1.th75.{u} @ORDERS_1.th76.{u})))
    (And.intro (And.intro (And.intro @ORDERS_1.th77.{u} @ORDERS_1.th78.{u}) (And.intro
    @ORDERS_1.th79.{u} @ORDERS_1.th80.{u})) (And.intro (And.intro @ORDERS_1.th81.{u}
    @ORDERS_1.th82.{u}) (And.intro @ORDERS_1.th84.{u} (And.intro @ORDERS_1.th87.{u}
    @ORDERS_1.th88.{u})))))))

/-- Conjunction of the 36 frontier theorems of SETWISEO. -/
theorem article_SETWISEO : ((((((type_of% @SETWISEO.th1.{u}) ∧ (type_of% @SETWISEO.th2.{u})) ∧
    ((type_of% @SETWISEO.th6.{u}) ∧ (type_of% @SETWISEO.th7.{u}))) ∧ (((type_of% @SETWISEO.th8.{u})
    ∧ (type_of% @SETWISEO.th9.{u})) ∧ ((type_of% @SETWISEO.th10.{u}) ∧ ((type_of% @SETWISEO.lm1.{u})
    ∧ (type_of% @SETWISEO.th12.{u}))))) ∧ ((((type_of% @SETWISEO.th13.{u}) ∧
    (type_of% @SETWISEO.def1.{u})) ∧ ((type_of% @SETWISEO.FinSubFuncEx.{u}) ∧
    (type_of% @SETWISEO.def2.{u}))) ∧ (((type_of% @SETWISEO.diff_mem_Fin.{u}) ∧
    (type_of% @SETWISEO.Fin_has_nonempty_element.{u})) ∧ ((type_of% @SETWISEO.th18.{u}) ∧
    ((type_of% @SETWISEO.th19.{u}) ∧ (type_of% @SETWISEO.th20.{u})))))) ∧
    (((((type_of% @SETWISEO.th21.{u}) ∧ (type_of% @SETWISEO.th23.{u})) ∧
    ((type_of% @SETWISEO.th25.{u}) ∧ (type_of% @SETWISEO.th34.{u}))) ∧
    (((type_of% @SETWISEO.th35.{u}) ∧ (type_of% @SETWISEO.th16.{u})) ∧
    ((type_of% @SETWISEO.th42.{u}) ∧ ((type_of% @SETWISEO.th44.{u}) ∧
    (type_of% @SETWISEO.th45.{u}))))) ∧ ((((type_of% @SETWISEO.th46.{u}) ∧
    (type_of% @SETWISEO.th50.{u})) ∧ ((type_of% @SETWISEO.th51.{u}) ∧
    (type_of% @SETWISEO.th52.{u}))) ∧ (((type_of% @SETWISEO.th54.{u}) ∧
    (type_of% @SETWISEO.th56.{u})) ∧ ((type_of% @SETWISEO.lm2.{u}) ∧ ((type_of% @SETWISEO.th58.{u})
    ∧ (type_of% @SETWISEO.th59.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @SETWISEO.th1.{u} @SETWISEO.th2.{u})
    (And.intro @SETWISEO.th6.{u} @SETWISEO.th7.{u})) (And.intro (And.intro @SETWISEO.th8.{u}
    @SETWISEO.th9.{u}) (And.intro @SETWISEO.th10.{u} (And.intro @SETWISEO.lm1.{u}
    @SETWISEO.th12.{u})))) (And.intro (And.intro (And.intro @SETWISEO.th13.{u} @SETWISEO.def1.{u})
    (And.intro @SETWISEO.FinSubFuncEx.{u} @SETWISEO.def2.{u})) (And.intro (And.intro
    @SETWISEO.diff_mem_Fin.{u} @SETWISEO.Fin_has_nonempty_element.{u}) (And.intro @SETWISEO.th18.{u}
    (And.intro @SETWISEO.th19.{u} @SETWISEO.th20.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @SETWISEO.th21.{u} @SETWISEO.th23.{u}) (And.intro @SETWISEO.th25.{u}
    @SETWISEO.th34.{u})) (And.intro (And.intro @SETWISEO.th35.{u} @SETWISEO.th16.{u}) (And.intro
    @SETWISEO.th42.{u} (And.intro @SETWISEO.th44.{u} @SETWISEO.th45.{u})))) (And.intro (And.intro
    (And.intro @SETWISEO.th46.{u} @SETWISEO.th50.{u}) (And.intro @SETWISEO.th51.{u}
    @SETWISEO.th52.{u})) (And.intro (And.intro @SETWISEO.th54.{u} @SETWISEO.th56.{u}) (And.intro
    @SETWISEO.lm2.{u} (And.intro @SETWISEO.th58.{u} @SETWISEO.th59.{u}))))))

/-- Conjunction of the 18 frontier theorems of FRAENKEL. -/
theorem article_FRAENKEL : (((((type_of% @FRAENKEL.sch_FraenkelF9.{u}) ∧
    (type_of% @FRAENKEL.sch_FraenkelF699.{u})) ∧ ((type_of% @FRAENKEL.sch_RelevantArgs.{u}) ∧
    (type_of% @FRAENKEL.sch_Gen199.{u}))) ∧ (((type_of% @FRAENKEL.sch_Gen199A.{u}) ∧
    (type_of% @FRAENKEL.sch_Gen299.{u})) ∧ ((type_of% @FRAENKEL.sch_Gen39.{u}) ∧
    ((type_of% @FRAENKEL.sch_Gen399.{u}) ∧ (type_of% @FRAENKEL.sch_Gen499.{u}))))) ∧
    ((((type_of% @FRAENKEL.sch_FrSet1.{u}) ∧ (type_of% @FRAENKEL.sch_FrSet2.{u})) ∧
    ((type_of% @FRAENKEL.sch_FrEqua2.{u}) ∧ (type_of% @FRAENKEL.sch_CartFin.{u}))) ∧
    (((type_of% @FRAENKEL.sch_Finiteness.{u}) ∧ (type_of% @FRAENKEL.sch_FinIm.{u})) ∧
    ((type_of% @FRAENKEL.sch_ImFin.{u}) ∧ ((type_of% @FRAENKEL.sch_FuncsChoice.{u}) ∧
    (type_of% @FRAENKEL.sch_FraenkelFin9.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @FRAENKEL.sch_FraenkelF9.{u}
    @FRAENKEL.sch_FraenkelF699.{u}) (And.intro @FRAENKEL.sch_RelevantArgs.{u}
    @FRAENKEL.sch_Gen199.{u})) (And.intro (And.intro @FRAENKEL.sch_Gen199A.{u}
    @FRAENKEL.sch_Gen299.{u}) (And.intro @FRAENKEL.sch_Gen39.{u} (And.intro @FRAENKEL.sch_Gen399.{u}
    @FRAENKEL.sch_Gen499.{u})))) (And.intro (And.intro (And.intro @FRAENKEL.sch_FrSet1.{u}
    @FRAENKEL.sch_FrSet2.{u}) (And.intro @FRAENKEL.sch_FrEqua2.{u} @FRAENKEL.sch_CartFin.{u}))
    (And.intro (And.intro @FRAENKEL.sch_Finiteness.{u} @FRAENKEL.sch_FinIm.{u}) (And.intro
    @FRAENKEL.sch_ImFin.{u} (And.intro @FRAENKEL.sch_FuncsChoice.{u}
    @FRAENKEL.sch_FraenkelFin9.{u})))))

/-- Conjunction of the 41 frontier theorems of CARD_1. -/
theorem article_CARD_1 : ((((((type_of% @CARD_1.def1.{u}) ∧ (type_of% @CARD_1.cardinal_exists.{u}))
    ∧ ((type_of% @CARD_1.th4.{u}) ∧ ((type_of% @CARD_1.card_empty_isEmpty.{u}) ∧
    (type_of% @CARD_1.th9.{u})))) ∧ (((type_of% @CARD_1.th17.{u}) ∧ (type_of% @CARD_1.def4.{u})) ∧
    ((type_of% @CARD_1.th22.{u}) ∧ ((type_of% @CARD_1.th23.{u}) ∧ (type_of% @CARD_1.th24.{u}))))) ∧
    ((((type_of% @CARD_1.th25.{u}) ∧ (type_of% @CARD_1.th40.{u})) ∧ ((type_of% @CARD_1.th41.{u}) ∧
    ((type_of% @CARD_1.succ_mem_omega.{u}) ∧ (type_of% @CARD_1.sch_CardinalInd.{u})))) ∧
    (((type_of% @CARD_1.sch_CardinalCompInd.{u}) ∧ (type_of% @CARD_1.finite_cardinal_exists.{u})) ∧
    ((type_of% @CARD_1.th48.{u}) ∧ ((type_of% @CARD_1.th58.{u}) ∧ (type_of% @CARD_1.def6.{u})))))) ∧
    (((((type_of% @CARD_1.segm_subset_omega.{u}) ∧ (type_of% @CARD_1.th60.{u})) ∧
    ((type_of% @CARD_1.natural_isFinite.{u}) ∧ ((type_of% @CARD_1.bool_isInfinite.{u}) ∧
    (type_of% @CARD_1.product_left_isInfinite.{u})))) ∧
    (((type_of% @CARD_1.product_right_isInfinite.{u}) ∧
    (type_of% @CARD_1.infinite_subset_exists.{u})) ∧
    ((type_of% @CARD_1.finite_ordinal_isNatural.{u}) ∧ ((type_of% @CARD_1.relIncl_isFinite.{u}) ∧
    (type_of% @CARD_1.th63.{u}))))) ∧ ((((type_of% @CARD_1.th64.{u}) ∧
    (type_of% @CARD_1.nElement_exists.{u})) ∧ ((type_of% @CARD_1.zeroElement_iff_empty.{u}) ∧
    ((type_of% @CARD_1.singleton_isOneElement.{u}) ∧
    (type_of% @CARD_1.nElement_function_exists.{u})))) ∧ (((type_of% @CARD_1.dom_isNElement.{u}) ∧
    ((type_of% @CARD_1.oneElement_iff_trivial_nonempty.{u}) ∧
    (type_of% @CARD_1.singleton_subset_exists.{u}))) ∧ ((type_of% @CARD_1.th68.{u}) ∧
    ((type_of% @CARD_1.th69.{u}) ∧ (type_of% @CARD_1.th70.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CARD_1.def1.{u}
    @CARD_1.cardinal_exists.{u}) (And.intro @CARD_1.th4.{u} (And.intro
    @CARD_1.card_empty_isEmpty.{u} @CARD_1.th9.{u}))) (And.intro (And.intro @CARD_1.th17.{u}
    @CARD_1.def4.{u}) (And.intro @CARD_1.th22.{u} (And.intro @CARD_1.th23.{u} @CARD_1.th24.{u}))))
    (And.intro (And.intro (And.intro @CARD_1.th25.{u} @CARD_1.th40.{u}) (And.intro @CARD_1.th41.{u}
    (And.intro @CARD_1.succ_mem_omega.{u} @CARD_1.sch_CardinalInd.{u}))) (And.intro (And.intro
    @CARD_1.sch_CardinalCompInd.{u} @CARD_1.finite_cardinal_exists.{u}) (And.intro @CARD_1.th48.{u}
    (And.intro @CARD_1.th58.{u} @CARD_1.def6.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @CARD_1.segm_subset_omega.{u} @CARD_1.th60.{u}) (And.intro @CARD_1.natural_isFinite.{u}
    (And.intro @CARD_1.bool_isInfinite.{u} @CARD_1.product_left_isInfinite.{u}))) (And.intro
    (And.intro @CARD_1.product_right_isInfinite.{u} @CARD_1.infinite_subset_exists.{u}) (And.intro
    @CARD_1.finite_ordinal_isNatural.{u} (And.intro @CARD_1.relIncl_isFinite.{u}
    @CARD_1.th63.{u})))) (And.intro (And.intro (And.intro @CARD_1.th64.{u}
    @CARD_1.nElement_exists.{u}) (And.intro @CARD_1.zeroElement_iff_empty.{u} (And.intro
    @CARD_1.singleton_isOneElement.{u} @CARD_1.nElement_function_exists.{u}))) (And.intro (And.intro
    @CARD_1.dom_isNElement.{u} (And.intro @CARD_1.oneElement_iff_trivial_nonempty.{u}
    @CARD_1.singleton_subset_exists.{u})) (And.intro @CARD_1.th68.{u} (And.intro @CARD_1.th69.{u}
    @CARD_1.th70.{u}))))))

/-- Conjunction of the 21 frontier theorems of FUNCT_5. -/
theorem article_FUNCT_5 : (((((type_of% @FUNCT_5.th10.{u}) ∧ (type_of% @FUNCT_5.th12.{u})) ∧
    ((type_of% @FUNCT_5.th13.{u}) ∧ ((type_of% @FUNCT_5.th16.{u}) ∧ (type_of% @FUNCT_5.th18.{u}))))
    ∧ (((type_of% @FUNCT_5.th36.{u}) ∧ (type_of% @FUNCT_5.th39.{u})) ∧ ((type_of% @FUNCT_5.th45.{u})
    ∧ ((type_of% @FUNCT_5.th54.{u}) ∧ (type_of% @FUNCT_5.th55.{u}))))) ∧
    ((((type_of% @FUNCT_5.th46.{u}) ∧ (type_of% @FUNCT_5.th47.{u})) ∧ ((type_of% @FUNCT_5.th61.{u})
    ∧ ((type_of% @FUNCT_5.op0_mem_one.{u}) ∧ (type_of% @FUNCT_5.def5.{u})))) ∧
    (((type_of% @FUNCT_5.def6.{u}) ∧ ((type_of% @FUNCT_5.th67.{u}) ∧ (type_of% @FUNCT_5.th68.{u})))
    ∧ ((type_of% @FUNCT_5.uncurry_isFunctionOf.{u}) ∧ ((type_of% @FUNCT_5.th71.{u}) ∧
    (type_of% @FUNCT_5.th72.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @FUNCT_5.th10.{u} @FUNCT_5.th12.{u}) (And.intro
    @FUNCT_5.th13.{u} (And.intro @FUNCT_5.th16.{u} @FUNCT_5.th18.{u}))) (And.intro (And.intro
    @FUNCT_5.th36.{u} @FUNCT_5.th39.{u}) (And.intro @FUNCT_5.th45.{u} (And.intro @FUNCT_5.th54.{u}
    @FUNCT_5.th55.{u})))) (And.intro (And.intro (And.intro @FUNCT_5.th46.{u} @FUNCT_5.th47.{u})
    (And.intro @FUNCT_5.th61.{u} (And.intro @FUNCT_5.op0_mem_one.{u} @FUNCT_5.def5.{u}))) (And.intro
    (And.intro @FUNCT_5.def6.{u} (And.intro @FUNCT_5.th67.{u} @FUNCT_5.th68.{u})) (And.intro
    @FUNCT_5.uncurry_isFunctionOf.{u} (And.intro @FUNCT_5.th71.{u} @FUNCT_5.th72.{u})))))

/-- Conjunction of the 55 frontier theorems of PARTFUN2. -/
theorem article_PARTFUN2 : ((((((type_of% @PARTFUN2.inv_isPartFunc.{u}) ∧
    ((type_of% @PARTFUN2.th5.{u}) ∧ (type_of% @PARTFUN2.th6.{u}))) ∧ ((type_of% @PARTFUN2.th7.{u}) ∧
    ((type_of% @PARTFUN2.th8.{u}) ∧ (type_of% @PARTFUN2.th9.{u})))) ∧
    (((type_of% @PARTFUN2.th10.{u}) ∧ ((type_of% @PARTFUN2.th11.{u}) ∧
    (type_of% @PARTFUN2.th12.{u}))) ∧ (((type_of% @PARTFUN2.th13.{u}) ∧
    (type_of% @PARTFUN2.th14.{u})) ∧ ((type_of% @PARTFUN2.th15.{u}) ∧
    (type_of% @PARTFUN2.th17.{u}))))) ∧ ((((type_of% @PARTFUN2.th18.{u}) ∧
    ((type_of% @PARTFUN2.th20.{u}) ∧ (type_of% @PARTFUN2.th21.{u}))) ∧
    (((type_of% @PARTFUN2.th22.{u}) ∧ (type_of% @PARTFUN2.th23.{u})) ∧
    ((type_of% @PARTFUN2.th24.{u}) ∧ (type_of% @PARTFUN2.th25.{u})))) ∧
    (((type_of% @PARTFUN2.th26.{u}) ∧ ((type_of% @PARTFUN2.th27.{u}) ∧
    (type_of% @PARTFUN2.th28.{u}))) ∧ (((type_of% @PARTFUN2.sch_LambdaPFD.{u}) ∧
    (type_of% @PARTFUN2.sch_UnPartFuncD.{u})) ∧ ((type_of% @PARTFUN2.th29.{u}) ∧
    (type_of% @PARTFUN2.th30.{u})))))) ∧ (((((type_of% @PARTFUN2.th31.{u}) ∧
    ((type_of% @PARTFUN2.th32.{u}) ∧ (type_of% @PARTFUN2.th33.{u}))) ∧
    (((type_of% @PARTFUN2.th34.{u}) ∧ (type_of% @PARTFUN2.th37.{u})) ∧
    ((type_of% @PARTFUN2.th38.{u}) ∧ (type_of% @PARTFUN2.th40.{u})))) ∧
    (((type_of% @PARTFUN2.th41.{u}) ∧ ((type_of% @PARTFUN2.th42.{u}) ∧
    (type_of% @PARTFUN2.th43.{u}))) ∧ (((type_of% @PARTFUN2.th44.{u}) ∧
    (type_of% @PARTFUN2.th45.{u})) ∧ ((type_of% @PARTFUN2.th46.{u}) ∧
    (type_of% @PARTFUN2.th47.{u}))))) ∧ ((((type_of% @PARTFUN2.th48.{u}) ∧
    ((type_of% @PARTFUN2.th49.{u}) ∧ (type_of% @PARTFUN2.th50.{u}))) ∧
    (((type_of% @PARTFUN2.th51.{u}) ∧ (type_of% @PARTFUN2.th52.{u})) ∧
    ((type_of% @PARTFUN2.th53.{u}) ∧ (type_of% @PARTFUN2.th54.{u})))) ∧
    (((type_of% @PARTFUN2.th55.{u}) ∧ ((type_of% @PARTFUN2.th56.{u}) ∧
    (type_of% @PARTFUN2.th57.{u}))) ∧ (((type_of% @PARTFUN2.th58.{u}) ∧
    (type_of% @PARTFUN2.th59.{u})) ∧ ((type_of% @PARTFUN2.th60.{u}) ∧
    (type_of% @PARTFUN2.th61.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @PARTFUN2.inv_isPartFunc.{u} (And.intro
    @PARTFUN2.th5.{u} @PARTFUN2.th6.{u})) (And.intro @PARTFUN2.th7.{u} (And.intro @PARTFUN2.th8.{u}
    @PARTFUN2.th9.{u}))) (And.intro (And.intro @PARTFUN2.th10.{u} (And.intro @PARTFUN2.th11.{u}
    @PARTFUN2.th12.{u})) (And.intro (And.intro @PARTFUN2.th13.{u} @PARTFUN2.th14.{u}) (And.intro
    @PARTFUN2.th15.{u} @PARTFUN2.th17.{u})))) (And.intro (And.intro (And.intro @PARTFUN2.th18.{u}
    (And.intro @PARTFUN2.th20.{u} @PARTFUN2.th21.{u})) (And.intro (And.intro @PARTFUN2.th22.{u}
    @PARTFUN2.th23.{u}) (And.intro @PARTFUN2.th24.{u} @PARTFUN2.th25.{u}))) (And.intro (And.intro
    @PARTFUN2.th26.{u} (And.intro @PARTFUN2.th27.{u} @PARTFUN2.th28.{u})) (And.intro (And.intro
    @PARTFUN2.sch_LambdaPFD.{u} @PARTFUN2.sch_UnPartFuncD.{u}) (And.intro @PARTFUN2.th29.{u}
    @PARTFUN2.th30.{u}))))) (And.intro (And.intro (And.intro (And.intro @PARTFUN2.th31.{u}
    (And.intro @PARTFUN2.th32.{u} @PARTFUN2.th33.{u})) (And.intro (And.intro @PARTFUN2.th34.{u}
    @PARTFUN2.th37.{u}) (And.intro @PARTFUN2.th38.{u} @PARTFUN2.th40.{u}))) (And.intro (And.intro
    @PARTFUN2.th41.{u} (And.intro @PARTFUN2.th42.{u} @PARTFUN2.th43.{u})) (And.intro (And.intro
    @PARTFUN2.th44.{u} @PARTFUN2.th45.{u}) (And.intro @PARTFUN2.th46.{u} @PARTFUN2.th47.{u}))))
    (And.intro (And.intro (And.intro @PARTFUN2.th48.{u} (And.intro @PARTFUN2.th49.{u}
    @PARTFUN2.th50.{u})) (And.intro (And.intro @PARTFUN2.th51.{u} @PARTFUN2.th52.{u}) (And.intro
    @PARTFUN2.th53.{u} @PARTFUN2.th54.{u}))) (And.intro (And.intro @PARTFUN2.th55.{u} (And.intro
    @PARTFUN2.th56.{u} @PARTFUN2.th57.{u})) (And.intro (And.intro @PARTFUN2.th58.{u}
    @PARTFUN2.th59.{u}) (And.intro @PARTFUN2.th60.{u} @PARTFUN2.th61.{u}))))))

/-- Conjunction of the 32 frontier theorems of CLASSES1. -/
theorem article_CLASSES1 : ((((((type_of% @CLASSES1.def1.{u}) ∧ (type_of% @CLASSES1.def2.{u})) ∧
    ((type_of% @CLASSES1.def3.{u}) ∧ (type_of% @CLASSES1.th8.{u}))) ∧ (((type_of% @CLASSES1.th9.{u})
    ∧ (type_of% @CLASSES1.th14.{u})) ∧ ((type_of% @CLASSES1.th20.{u}) ∧
    (type_of% @CLASSES1.th21.{u})))) ∧ ((((type_of% @CLASSES1.th25.{u}) ∧
    (type_of% @CLASSES1.th28.{u})) ∧ ((type_of% @CLASSES1.th34.{u}) ∧
    (type_of% @CLASSES1.th35.{u}))) ∧ (((type_of% @CLASSES1.th39.{u}) ∧
    (type_of% @CLASSES1.th45.{u})) ∧ ((type_of% @CLASSES1.th47.{u}) ∧
    (type_of% @CLASSES1.th48.{u}))))) ∧ (((((type_of% @CLASSES1.th50.{u}) ∧
    (type_of% @CLASSES1.th54.{u})) ∧ ((type_of% @CLASSES1.th56.{u}) ∧
    (type_of% @CLASSES1.th57.{u}))) ∧ (((type_of% @CLASSES1.th59.{u}) ∧
    (type_of% @CLASSES1.th60.{u})) ∧ ((type_of% @CLASSES1.th61.{u}) ∧
    (type_of% @CLASSES1.th64.{u})))) ∧ ((((type_of% @CLASSES1.th73.{u}) ∧
    (type_of% @CLASSES1.th74.{u})) ∧ ((type_of% @CLASSES1.def9.{u}) ∧
    (type_of% @CLASSES1.areFiberwiseEquipotent_symm.{u}))) ∧ (((type_of% @CLASSES1.th76.{u}) ∧
    (type_of% @CLASSES1.th79.{u})) ∧ ((type_of% @CLASSES1.th82.{u}) ∧
    (type_of% @CLASSES1.th83.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CLASSES1.def1.{u} @CLASSES1.def2.{u})
    (And.intro @CLASSES1.def3.{u} @CLASSES1.th8.{u})) (And.intro (And.intro @CLASSES1.th9.{u}
    @CLASSES1.th14.{u}) (And.intro @CLASSES1.th20.{u} @CLASSES1.th21.{u}))) (And.intro (And.intro
    (And.intro @CLASSES1.th25.{u} @CLASSES1.th28.{u}) (And.intro @CLASSES1.th34.{u}
    @CLASSES1.th35.{u})) (And.intro (And.intro @CLASSES1.th39.{u} @CLASSES1.th45.{u}) (And.intro
    @CLASSES1.th47.{u} @CLASSES1.th48.{u})))) (And.intro (And.intro (And.intro (And.intro
    @CLASSES1.th50.{u} @CLASSES1.th54.{u}) (And.intro @CLASSES1.th56.{u} @CLASSES1.th57.{u}))
    (And.intro (And.intro @CLASSES1.th59.{u} @CLASSES1.th60.{u}) (And.intro @CLASSES1.th61.{u}
    @CLASSES1.th64.{u}))) (And.intro (And.intro (And.intro @CLASSES1.th73.{u} @CLASSES1.th74.{u})
    (And.intro @CLASSES1.def9.{u} @CLASSES1.areFiberwiseEquipotent_symm.{u})) (And.intro (And.intro
    @CLASSES1.th76.{u} @CLASSES1.th79.{u}) (And.intro @CLASSES1.th82.{u} @CLASSES1.th83.{u})))))

/-- Conjunction of the 111 frontier theorems of PBOOLE. -/
theorem article_PBOOLE : (((((((type_of% @PBOOLE.th1.{u}) ∧ ((type_of% @PBOOLE.th2.{u}) ∧
    (type_of% @PBOOLE.exists_manySortedSet.{u}))) ∧ ((type_of% @PBOOLE.def1.{u}) ∧
    ((type_of% @PBOOLE.msMem_asymm.{u}) ∧ (type_of% @PBOOLE.sch_PSeparation.{u})))) ∧
    (((type_of% @PBOOLE.msUnion_idem.{u}) ∧ ((type_of% @PBOOLE.def7.{u}) ∧
    (type_of% @PBOOLE.def8.{u}))) ∧ (((type_of% @PBOOLE.msMisses_symm.{u}) ∧
    (type_of% @PBOOLE.msSymDiff_comm.{u})) ∧ ((type_of% @PBOOLE.th7.{u}) ∧
    (type_of% @PBOOLE.th10.{u}))))) ∧ ((((type_of% @PBOOLE.th12.{u}) ∧ ((type_of% @PBOOLE.th18.{u})
    ∧ (type_of% @PBOOLE.th21.{u}))) ∧ (((type_of% @PBOOLE.th24.{u}) ∧ (type_of% @PBOOLE.th25.{u})) ∧
    ((type_of% @PBOOLE.th26.{u}) ∧ (type_of% @PBOOLE.th27.{u})))) ∧ (((type_of% @PBOOLE.th30.{u}) ∧
    ((type_of% @PBOOLE.th31.{u}) ∧ (type_of% @PBOOLE.th34.{u}))) ∧ (((type_of% @PBOOLE.th35.{u}) ∧
    (type_of% @PBOOLE.th36.{u})) ∧ ((type_of% @PBOOLE.th37.{u}) ∧ (type_of% @PBOOLE.th38.{u})))))) ∧
    (((((type_of% @PBOOLE.th39.{u}) ∧ ((type_of% @PBOOLE.th40.{u}) ∧ (type_of% @PBOOLE.th41.{u}))) ∧
    (((type_of% @PBOOLE.th42.{u}) ∧ (type_of% @PBOOLE.th46.{u})) ∧ ((type_of% @PBOOLE.th48.{u}) ∧
    (type_of% @PBOOLE.th49.{u})))) ∧ (((type_of% @PBOOLE.th50.{u}) ∧ ((type_of% @PBOOLE.th51.{u}) ∧
    (type_of% @PBOOLE.th55.{u}))) ∧ (((type_of% @PBOOLE.th57.{u}) ∧ (type_of% @PBOOLE.th61.{u})) ∧
    ((type_of% @PBOOLE.th62.{u}) ∧ (type_of% @PBOOLE.th63.{u}))))) ∧ ((((type_of% @PBOOLE.th64.{u})
    ∧ ((type_of% @PBOOLE.th65.{u}) ∧ (type_of% @PBOOLE.th66.{u}))) ∧ (((type_of% @PBOOLE.th67.{u}) ∧
    (type_of% @PBOOLE.th68.{u})) ∧ ((type_of% @PBOOLE.th69.{u}) ∧ (type_of% @PBOOLE.th70.{u})))) ∧
    (((type_of% @PBOOLE.th74.{u}) ∧ ((type_of% @PBOOLE.th76.{u}) ∧ (type_of% @PBOOLE.th78.{u}))) ∧
    (((type_of% @PBOOLE.th79.{u}) ∧ (type_of% @PBOOLE.th80.{u})) ∧ ((type_of% @PBOOLE.th81.{u}) ∧
    (type_of% @PBOOLE.th82.{u}))))))) ∧ ((((((type_of% @PBOOLE.th83.{u}) ∧
    ((type_of% @PBOOLE.th84.{u}) ∧ (type_of% @PBOOLE.th85.{u}))) ∧ (((type_of% @PBOOLE.th86.{u}) ∧
    (type_of% @PBOOLE.th87.{u})) ∧ ((type_of% @PBOOLE.th88.{u}) ∧ (type_of% @PBOOLE.th89.{u})))) ∧
    (((type_of% @PBOOLE.th90.{u}) ∧ ((type_of% @PBOOLE.th91.{u}) ∧ (type_of% @PBOOLE.th92.{u}))) ∧
    (((type_of% @PBOOLE.th93.{u}) ∧ (type_of% @PBOOLE.th94.{u})) ∧ ((type_of% @PBOOLE.th95.{u}) ∧
    (type_of% @PBOOLE.th96.{u}))))) ∧ ((((type_of% @PBOOLE.th97.{u}) ∧ ((type_of% @PBOOLE.th98.{u})
    ∧ (type_of% @PBOOLE.th102.{u}))) ∧ (((type_of% @PBOOLE.th103.{u}) ∧
    (type_of% @PBOOLE.th104.{u})) ∧ ((type_of% @PBOOLE.th105.{u}) ∧ (type_of% @PBOOLE.th106.{u}))))
    ∧ (((type_of% @PBOOLE.th107.{u}) ∧ ((type_of% @PBOOLE.th108.{u}) ∧
    (type_of% @PBOOLE.th109.{u}))) ∧ (((type_of% @PBOOLE.th110.{u}) ∧ (type_of% @PBOOLE.th112.{u}))
    ∧ ((type_of% @PBOOLE.th113.{u}) ∧ (type_of% @PBOOLE.th114.{u})))))) ∧
    (((((type_of% @PBOOLE.th116.{u}) ∧ ((type_of% @PBOOLE.th117.{u}) ∧
    (type_of% @PBOOLE.th118.{u}))) ∧ (((type_of% @PBOOLE.def11.{u}) ∧
    (type_of% @PBOOLE.msSubMem_refl.{u})) ∧ ((type_of% @PBOOLE.th119.{u}) ∧
    (type_of% @PBOOLE.th120.{u})))) ∧ (((type_of% @PBOOLE.th121.{u}) ∧ ((type_of% @PBOOLE.th122.{u})
    ∧ (type_of% @PBOOLE.th123.{u}))) ∧ (((type_of% @PBOOLE.th125.{u}) ∧
    (type_of% @PBOOLE.th126.{u})) ∧ ((type_of% @PBOOLE.th128.{u}) ∧
    (type_of% @PBOOLE.nonEmpty_not_emptyYielding.{u}))))) ∧ ((((type_of% @PBOOLE.th130.{u}) ∧
    ((type_of% @PBOOLE.th133.{u}) ∧ (type_of% @PBOOLE.th136.{u}))) ∧ (((type_of% @PBOOLE.th137.{u})
    ∧ (type_of% @PBOOLE.exists_manySortedFunction.{u})) ∧ ((type_of% @PBOOLE.th139.{u}) ∧
    (type_of% @PBOOLE.sch_LambdaDMS.{u})))) ∧ (((type_of% @PBOOLE.msComp_isFunctionYielding.{u}) ∧
    ((type_of% @PBOOLE.sch_MSSExD.{u}) ∧ (type_of% @PBOOLE.th141.{u}))) ∧
    (((type_of% @PBOOLE.th142.{u}) ∧ (type_of% @PBOOLE.th143.{u})) ∧ ((type_of% @PBOOLE.th144.{u}) ∧
    (type_of% @PBOOLE.th145.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @PBOOLE.th1.{u} (And.intro
    @PBOOLE.th2.{u} @PBOOLE.exists_manySortedSet.{u})) (And.intro @PBOOLE.def1.{u} (And.intro
    @PBOOLE.msMem_asymm.{u} @PBOOLE.sch_PSeparation.{u}))) (And.intro (And.intro
    @PBOOLE.msUnion_idem.{u} (And.intro @PBOOLE.def7.{u} @PBOOLE.def8.{u})) (And.intro (And.intro
    @PBOOLE.msMisses_symm.{u} @PBOOLE.msSymDiff_comm.{u}) (And.intro @PBOOLE.th7.{u}
    @PBOOLE.th10.{u})))) (And.intro (And.intro (And.intro @PBOOLE.th12.{u} (And.intro
    @PBOOLE.th18.{u} @PBOOLE.th21.{u})) (And.intro (And.intro @PBOOLE.th24.{u} @PBOOLE.th25.{u})
    (And.intro @PBOOLE.th26.{u} @PBOOLE.th27.{u}))) (And.intro (And.intro @PBOOLE.th30.{u}
    (And.intro @PBOOLE.th31.{u} @PBOOLE.th34.{u})) (And.intro (And.intro @PBOOLE.th35.{u}
    @PBOOLE.th36.{u}) (And.intro @PBOOLE.th37.{u} @PBOOLE.th38.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @PBOOLE.th39.{u} (And.intro @PBOOLE.th40.{u} @PBOOLE.th41.{u})) (And.intro
    (And.intro @PBOOLE.th42.{u} @PBOOLE.th46.{u}) (And.intro @PBOOLE.th48.{u} @PBOOLE.th49.{u})))
    (And.intro (And.intro @PBOOLE.th50.{u} (And.intro @PBOOLE.th51.{u} @PBOOLE.th55.{u})) (And.intro
    (And.intro @PBOOLE.th57.{u} @PBOOLE.th61.{u}) (And.intro @PBOOLE.th62.{u} @PBOOLE.th63.{u}))))
    (And.intro (And.intro (And.intro @PBOOLE.th64.{u} (And.intro @PBOOLE.th65.{u} @PBOOLE.th66.{u}))
    (And.intro (And.intro @PBOOLE.th67.{u} @PBOOLE.th68.{u}) (And.intro @PBOOLE.th69.{u}
    @PBOOLE.th70.{u}))) (And.intro (And.intro @PBOOLE.th74.{u} (And.intro @PBOOLE.th76.{u}
    @PBOOLE.th78.{u})) (And.intro (And.intro @PBOOLE.th79.{u} @PBOOLE.th80.{u}) (And.intro
    @PBOOLE.th81.{u} @PBOOLE.th82.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @PBOOLE.th83.{u} (And.intro @PBOOLE.th84.{u} @PBOOLE.th85.{u})) (And.intro (And.intro
    @PBOOLE.th86.{u} @PBOOLE.th87.{u}) (And.intro @PBOOLE.th88.{u} @PBOOLE.th89.{u}))) (And.intro
    (And.intro @PBOOLE.th90.{u} (And.intro @PBOOLE.th91.{u} @PBOOLE.th92.{u})) (And.intro (And.intro
    @PBOOLE.th93.{u} @PBOOLE.th94.{u}) (And.intro @PBOOLE.th95.{u} @PBOOLE.th96.{u})))) (And.intro
    (And.intro (And.intro @PBOOLE.th97.{u} (And.intro @PBOOLE.th98.{u} @PBOOLE.th102.{u}))
    (And.intro (And.intro @PBOOLE.th103.{u} @PBOOLE.th104.{u}) (And.intro @PBOOLE.th105.{u}
    @PBOOLE.th106.{u}))) (And.intro (And.intro @PBOOLE.th107.{u} (And.intro @PBOOLE.th108.{u}
    @PBOOLE.th109.{u})) (And.intro (And.intro @PBOOLE.th110.{u} @PBOOLE.th112.{u}) (And.intro
    @PBOOLE.th113.{u} @PBOOLE.th114.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @PBOOLE.th116.{u} (And.intro @PBOOLE.th117.{u} @PBOOLE.th118.{u})) (And.intro (And.intro
    @PBOOLE.def11.{u} @PBOOLE.msSubMem_refl.{u}) (And.intro @PBOOLE.th119.{u} @PBOOLE.th120.{u})))
    (And.intro (And.intro @PBOOLE.th121.{u} (And.intro @PBOOLE.th122.{u} @PBOOLE.th123.{u}))
    (And.intro (And.intro @PBOOLE.th125.{u} @PBOOLE.th126.{u}) (And.intro @PBOOLE.th128.{u}
    @PBOOLE.nonEmpty_not_emptyYielding.{u})))) (And.intro (And.intro (And.intro @PBOOLE.th130.{u}
    (And.intro @PBOOLE.th133.{u} @PBOOLE.th136.{u})) (And.intro (And.intro @PBOOLE.th137.{u}
    @PBOOLE.exists_manySortedFunction.{u}) (And.intro @PBOOLE.th139.{u} @PBOOLE.sch_LambdaDMS.{u})))
    (And.intro (And.intro @PBOOLE.msComp_isFunctionYielding.{u} (And.intro @PBOOLE.sch_MSSExD.{u}
    @PBOOLE.th141.{u})) (And.intro (And.intro @PBOOLE.th142.{u} @PBOOLE.th143.{u}) (And.intro
    @PBOOLE.th144.{u} @PBOOLE.th145.{u})))))))

/-- Conjunction of the 58 frontier theorems of CARD_3. -/
theorem article_CARD_3 : ((((((type_of% @CARD_3.def1.{u}) ∧
    ((type_of% @CARD_3.empty_isCardinalYielding.{u}) ∧
    (type_of% @CARD_3.restrict_isCardinalYielding.{u}))) ∧
    (((type_of% @CARD_3.mapsTo_isCardinalYielding.{u}) ∧ (type_of% @CARD_3.sch_CFLambda.{u})) ∧
    ((type_of% @CARD_3.th2.{u}) ∧ (type_of% @CARD_3.th5.{u})))) ∧ (((type_of% @CARD_3.th13.{u}) ∧
    ((type_of% @CARD_3.th14.{u}) ∧ (type_of% @CARD_3.th15.{u}))) ∧ (((type_of% @CARD_3.th17.{u}) ∧
    (type_of% @CARD_3.th19.{u})) ∧ ((type_of% @CARD_3.th32.{u}) ∧ (type_of% @CARD_3.th33.{u}))))) ∧
    ((((type_of% @CARD_3.th34.{u}) ∧ ((type_of% @CARD_3.th35.{u}) ∧ (type_of% @CARD_3.th36.{u}))) ∧
    (((type_of% @CARD_3.th37.{u}) ∧ (type_of% @CARD_3.th38.{u})) ∧
    ((type_of% @CARD_3.sch_FuncSeparation.{u}) ∧ (type_of% @CARD_3.th44.{u})))) ∧
    ((((type_of% @CARD_3.th47.{u}) ∧ (type_of% @CARD_3.sproduct_nonempty.{u})) ∧
    ((type_of% @CARD_3.th55.{u}) ∧ (type_of% @CARD_3.th57.{u}))) ∧ (((type_of% @CARD_3.th58.{u}) ∧
    (type_of% @CARD_3.th59.{u})) ∧ ((type_of% @CARD_3.th61.{u}) ∧ (type_of% @CARD_3.th63.{u})))))) ∧
    (((((type_of% @CARD_3.th66.{u}) ∧ ((type_of% @CARD_3.th67.{u}) ∧ (type_of% @CARD_3.th69.{u}))) ∧
    (((type_of% @CARD_3.th71.{u}) ∧ (type_of% @CARD_3.DOM_empty.{u})) ∧ ((type_of% @CARD_3.th74.{u})
    ∧ (type_of% @CARD_3.def13.{u})))) ∧ (((type_of% @CARD_3.productLike_isFunctional.{u}) ∧
    ((type_of% @CARD_3.th78.{u}) ∧ (type_of% @CARD_3.th79.{u}))) ∧ (((type_of% @CARD_3.th81.{u}) ∧
    (type_of% @CARD_3.th82.{u})) ∧ ((type_of% @CARD_3.th89.{u}) ∧ (type_of% @CARD_3.def15.{u}))))) ∧
    ((((type_of% @CARD_3.denumerable_isCountable.{u}) ∧
    ((type_of% @CARD_3.denumerable_isInfinite.{u}) ∧ (type_of% @CARD_3.omega_isDenumerable.{u}))) ∧
    (((type_of% @CARD_3.th94.{u}) ∧ (type_of% @CARD_3.th95.{u})) ∧ ((type_of% @CARD_3.th97.{u}) ∧
    (type_of% @CARD_3.th98.{u})))) ∧ ((((type_of% @CARD_3.th99.{u}) ∧ (type_of% @CARD_3.th102.{u}))
    ∧ ((type_of% @CARD_3.th104.{u}) ∧ (type_of% @CARD_3.th105.{u}))) ∧
    (((type_of% @CARD_3.th106.{u}) ∧ (type_of% @CARD_3.th107.{u})) ∧ ((type_of% @CARD_3.th108.{u}) ∧
    (type_of% @CARD_3.th109.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CARD_3.def1.{u} (And.intro
    @CARD_3.empty_isCardinalYielding.{u} @CARD_3.restrict_isCardinalYielding.{u})) (And.intro
    (And.intro @CARD_3.mapsTo_isCardinalYielding.{u} @CARD_3.sch_CFLambda.{u}) (And.intro
    @CARD_3.th2.{u} @CARD_3.th5.{u}))) (And.intro (And.intro @CARD_3.th13.{u} (And.intro
    @CARD_3.th14.{u} @CARD_3.th15.{u})) (And.intro (And.intro @CARD_3.th17.{u} @CARD_3.th19.{u})
    (And.intro @CARD_3.th32.{u} @CARD_3.th33.{u})))) (And.intro (And.intro (And.intro
    @CARD_3.th34.{u} (And.intro @CARD_3.th35.{u} @CARD_3.th36.{u})) (And.intro (And.intro
    @CARD_3.th37.{u} @CARD_3.th38.{u}) (And.intro @CARD_3.sch_FuncSeparation.{u} @CARD_3.th44.{u})))
    (And.intro (And.intro (And.intro @CARD_3.th47.{u} @CARD_3.sproduct_nonempty.{u}) (And.intro
    @CARD_3.th55.{u} @CARD_3.th57.{u})) (And.intro (And.intro @CARD_3.th58.{u} @CARD_3.th59.{u})
    (And.intro @CARD_3.th61.{u} @CARD_3.th63.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @CARD_3.th66.{u} (And.intro @CARD_3.th67.{u} @CARD_3.th69.{u})) (And.intro (And.intro
    @CARD_3.th71.{u} @CARD_3.DOM_empty.{u}) (And.intro @CARD_3.th74.{u} @CARD_3.def13.{u})))
    (And.intro (And.intro @CARD_3.productLike_isFunctional.{u} (And.intro @CARD_3.th78.{u}
    @CARD_3.th79.{u})) (And.intro (And.intro @CARD_3.th81.{u} @CARD_3.th82.{u}) (And.intro
    @CARD_3.th89.{u} @CARD_3.def15.{u})))) (And.intro (And.intro (And.intro
    @CARD_3.denumerable_isCountable.{u} (And.intro @CARD_3.denumerable_isInfinite.{u}
    @CARD_3.omega_isDenumerable.{u})) (And.intro (And.intro @CARD_3.th94.{u} @CARD_3.th95.{u})
    (And.intro @CARD_3.th97.{u} @CARD_3.th98.{u}))) (And.intro (And.intro (And.intro
    @CARD_3.th99.{u} @CARD_3.th102.{u}) (And.intro @CARD_3.th104.{u} @CARD_3.th105.{u})) (And.intro
    (And.intro @CARD_3.th106.{u} @CARD_3.th107.{u}) (And.intro @CARD_3.th108.{u}
    @CARD_3.th109.{u}))))))

/-- Conjunction of the 33 frontier theorems of FUNCT_6. -/
theorem article_FUNCT_6 : ((((((type_of% @FUNCT_6.th1.{u}) ∧ (type_of% @FUNCT_6.th5.{u})) ∧
    ((type_of% @FUNCT_6.th6.{u}) ∧ (type_of% @FUNCT_6.th9.{u}))) ∧ (((type_of% @FUNCT_6.th12.{u}) ∧
    (type_of% @FUNCT_6.th13.{u})) ∧ ((type_of% @FUNCT_6.th14.{u}) ∧ (type_of% @FUNCT_6.th16.{u}))))
    ∧ ((((type_of% @FUNCT_6.th17.{u}) ∧ (type_of% @FUNCT_6.th18.{u})) ∧
    ((type_of% @FUNCT_6.th20.{u}) ∧ (type_of% @FUNCT_6.th21.{u}))) ∧ (((type_of% @FUNCT_6.th26.{u})
    ∧ (type_of% @FUNCT_6.th28.{u})) ∧ ((type_of% @FUNCT_6.def6.{u}) ∧
    (type_of% @FUNCT_6.th33.{u}))))) ∧ (((((type_of% @FUNCT_6.th35.{u}) ∧
    (type_of% @FUNCT_6.th36.{u})) ∧ ((type_of% @FUNCT_6.th40.{u}) ∧ (type_of% @FUNCT_6.th41.{u}))) ∧
    (((type_of% @FUNCT_6.th42.{u}) ∧ (type_of% @FUNCT_6.th45.{u})) ∧ ((type_of% @FUNCT_6.th46.{u}) ∧
    (type_of% @FUNCT_6.th47.{u})))) ∧ ((((type_of% @FUNCT_6.th48.{u}) ∧ (type_of% @FUNCT_6.lm4.{u}))
    ∧ ((type_of% @FUNCT_6.th49.{u}) ∧ (type_of% @FUNCT_6.th50.{u}))) ∧
    (((type_of% @FUNCT_6.th51.{u}) ∧ (type_of% @FUNCT_6.th52.{u})) ∧ ((type_of% @FUNCT_6.th53.{u}) ∧
    ((type_of% @FUNCT_6.commute_isFunctionYielding.{u}) ∧ (type_of% @FUNCT_6.th58.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FUNCT_6.th1.{u} @FUNCT_6.th5.{u})
    (And.intro @FUNCT_6.th6.{u} @FUNCT_6.th9.{u})) (And.intro (And.intro @FUNCT_6.th12.{u}
    @FUNCT_6.th13.{u}) (And.intro @FUNCT_6.th14.{u} @FUNCT_6.th16.{u}))) (And.intro (And.intro
    (And.intro @FUNCT_6.th17.{u} @FUNCT_6.th18.{u}) (And.intro @FUNCT_6.th20.{u} @FUNCT_6.th21.{u}))
    (And.intro (And.intro @FUNCT_6.th26.{u} @FUNCT_6.th28.{u}) (And.intro @FUNCT_6.def6.{u}
    @FUNCT_6.th33.{u})))) (And.intro (And.intro (And.intro (And.intro @FUNCT_6.th35.{u}
    @FUNCT_6.th36.{u}) (And.intro @FUNCT_6.th40.{u} @FUNCT_6.th41.{u})) (And.intro (And.intro
    @FUNCT_6.th42.{u} @FUNCT_6.th45.{u}) (And.intro @FUNCT_6.th46.{u} @FUNCT_6.th47.{u})))
    (And.intro (And.intro (And.intro @FUNCT_6.th48.{u} @FUNCT_6.lm4.{u}) (And.intro
    @FUNCT_6.th49.{u} @FUNCT_6.th50.{u})) (And.intro (And.intro @FUNCT_6.th51.{u} @FUNCT_6.th52.{u})
    (And.intro @FUNCT_6.th53.{u} (And.intro @FUNCT_6.commute_isFunctionYielding.{u}
    @FUNCT_6.th58.{u}))))))

/-- Conjunction of the 22 frontier theorems of ARYTM_3. -/
theorem article_ARYTM_3 : (((((type_of% @ARYTM_3.def2.{u}) ∧ (type_of% @ARYTM_3.th1.{u})) ∧
    ((type_of% @ARYTM_3.th4.{u}) ∧ ((type_of% @ARYTM_3.def3.{u}) ∧ (type_of% @ARYTM_3.lm3.{u})))) ∧
    (((type_of% @ARYTM_3.def6.{u}) ∧ ((type_of% @ARYTM_3.lm4.{u}) ∧
    (type_of% @ARYTM_3.RATplus_nonempty_ordinal_exists.{u}))) ∧
    ((type_of% @ARYTM_3.ordinal_RATplus_isNatural.{u}) ∧ ((type_of% @ARYTM_3.def10.{u}) ∧
    (type_of% @ARYTM_3.th43.{u}))))) ∧ ((((type_of% @ARYTM_3.def11.{u}) ∧
    (type_of% @ARYTM_3.def12.{u})) ∧ ((type_of% @ARYTM_3.th59.{u}) ∧ ((type_of% @ARYTM_3.def13.{u})
    ∧ (type_of% @ARYTM_3.lt_def.{u})))) ∧ (((type_of% @ARYTM_3.th70.{u}) ∧
    ((type_of% @ARYTM_3.th75.{u}) ∧ (type_of% @ARYTM_3.th85.{u}))) ∧ ((type_of% @ARYTM_3.th89.{u}) ∧
    ((type_of% @ARYTM_3.th92.{u}) ∧ (type_of% @ARYTM_3.th94.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ARYTM_3.def2.{u} @ARYTM_3.th1.{u}) (And.intro
    @ARYTM_3.th4.{u} (And.intro @ARYTM_3.def3.{u} @ARYTM_3.lm3.{u}))) (And.intro (And.intro
    @ARYTM_3.def6.{u} (And.intro @ARYTM_3.lm4.{u} @ARYTM_3.RATplus_nonempty_ordinal_exists.{u}))
    (And.intro @ARYTM_3.ordinal_RATplus_isNatural.{u} (And.intro @ARYTM_3.def10.{u}
    @ARYTM_3.th43.{u})))) (And.intro (And.intro (And.intro @ARYTM_3.def11.{u} @ARYTM_3.def12.{u})
    (And.intro @ARYTM_3.th59.{u} (And.intro @ARYTM_3.def13.{u} @ARYTM_3.lt_def.{u}))) (And.intro
    (And.intro @ARYTM_3.th70.{u} (And.intro @ARYTM_3.th75.{u} @ARYTM_3.th85.{u})) (And.intro
    @ARYTM_3.th89.{u} (And.intro @ARYTM_3.th92.{u} @ARYTM_3.th94.{u})))))

/-- Conjunction of the 15 frontier theorems of ARYTM_2. -/
theorem article_ARYTM_2 : ((((type_of% @ARYTM_2.def1.{u}) ∧
    ((type_of% @ARYTM_2.DEDEKIND_CUTS_sub.{u}) ∧ (type_of% @ARYTM_2.DEDEKIND_CUTS_nonempty.{u}))) ∧
    (((type_of% @ARYTM_2.def2.{u}) ∧ (type_of% @ARYTM_2.lm29.{u})) ∧ ((type_of% @ARYTM_2.lm19.{u}) ∧
    (type_of% @ARYTM_2.lm28.{u})))) ∧ ((((type_of% @ARYTM_2.lm30.{u}) ∧ (type_of% @ARYTM_2.th7.{u}))
    ∧ ((type_of% @ARYTM_2.def6.{u}) ∧ (type_of% @ARYTM_2.def7.{u}))) ∧
    (((type_of% @ARYTM_2.def9.{u}) ∧ (type_of% @ARYTM_2.lm32.{u})) ∧ ((type_of% @ARYTM_2.lm33.{u}) ∧
    (type_of% @ARYTM_2.lm42.{u}))))) :=
  (And.intro (And.intro (And.intro @ARYTM_2.def1.{u} (And.intro @ARYTM_2.DEDEKIND_CUTS_sub.{u}
    @ARYTM_2.DEDEKIND_CUTS_nonempty.{u})) (And.intro (And.intro @ARYTM_2.def2.{u} @ARYTM_2.lm29.{u})
    (And.intro @ARYTM_2.lm19.{u} @ARYTM_2.lm28.{u}))) (And.intro (And.intro (And.intro
    @ARYTM_2.lm30.{u} @ARYTM_2.th7.{u}) (And.intro @ARYTM_2.def6.{u} @ARYTM_2.def7.{u})) (And.intro
    (And.intro @ARYTM_2.def9.{u} @ARYTM_2.lm32.{u}) (And.intro @ARYTM_2.lm33.{u}
    @ARYTM_2.lm42.{u}))))

/-- Conjunction of the 15 frontier theorems of ARYTM_1. -/
theorem article_ARYTM_1 : ((((type_of% @ARYTM_1.th1.{u}) ∧ ((type_of% @ARYTM_1.th9.{u}) ∧
    (type_of% @ARYTM_1.lm5.{u}))) ∧ (((type_of% @ARYTM_1.lm6.{u}) ∧ (type_of% @ARYTM_1.th14.{u})) ∧
    ((type_of% @ARYTM_1.th15.{u}) ∧ (type_of% @ARYTM_1.th16.{u})))) ∧
    ((((type_of% @ARYTM_1.th17.{u}) ∧ (type_of% @ARYTM_1.th20.{u})) ∧ ((type_of% @ARYTM_1.th21.{u})
    ∧ (type_of% @ARYTM_1.th22.{u}))) ∧ (((type_of% @ARYTM_1.th23.{u}) ∧
    (type_of% @ARYTM_1.th25.{u})) ∧ ((type_of% @ARYTM_1.th26.{u}) ∧ (type_of% @ARYTM_1.th28.{u})))))
    :=
  (And.intro (And.intro (And.intro @ARYTM_1.th1.{u} (And.intro @ARYTM_1.th9.{u} @ARYTM_1.lm5.{u}))
    (And.intro (And.intro @ARYTM_1.lm6.{u} @ARYTM_1.th14.{u}) (And.intro @ARYTM_1.th15.{u}
    @ARYTM_1.th16.{u}))) (And.intro (And.intro (And.intro @ARYTM_1.th17.{u} @ARYTM_1.th20.{u})
    (And.intro @ARYTM_1.th21.{u} @ARYTM_1.th22.{u})) (And.intro (And.intro @ARYTM_1.th23.{u}
    @ARYTM_1.th25.{u}) (And.intro @ARYTM_1.th26.{u} @ARYTM_1.th28.{u}))))

/-- Conjunction of the 25 frontier theorems of NUMBERS. -/
theorem article_NUMBERS : (((((type_of% @NUMBERS.lm1.{u}) ∧
    ((type_of% @NUMBERS.COMPLEX_nonempty.{u}) ∧ (type_of% @NUMBERS.RAT_nonempty.{u}))) ∧
    ((type_of% @NUMBERS.INT_nonempty.{u}) ∧ ((type_of% @NUMBERS.lm9.{u}) ∧
    (type_of% @NUMBERS.lm10.{u})))) ∧ (((type_of% @NUMBERS.th13.{u}) ∧ ((type_of% @NUMBERS.th16.{u})
    ∧ (type_of% @NUMBERS.th21.{u}))) ∧ ((type_of% @NUMBERS.th22.{u}) ∧ ((type_of% @NUMBERS.th23.{u})
    ∧ (type_of% @NUMBERS.th24.{u}))))) ∧ ((((type_of% @NUMBERS.th25.{u}) ∧
    ((type_of% @NUMBERS.th26.{u}) ∧ (type_of% @NUMBERS.th27.{u}))) ∧ ((type_of% @NUMBERS.th28.{u}) ∧
    ((type_of% @NUMBERS.th29.{u}) ∧ (type_of% @NUMBERS.th30.{u})))) ∧ (((type_of% @NUMBERS.def5.{u})
    ∧ ((type_of% @NUMBERS.ExtREAL_nonempty.{u}) ∧ (type_of% @NUMBERS.th33.{u}))) ∧
    (((type_of% @NUMBERS.INT_isInfinite.{u}) ∧ (type_of% @NUMBERS.RAT_isInfinite.{u})) ∧
    ((type_of% @NUMBERS.REAL_isInfinite.{u}) ∧ (type_of% @NUMBERS.COMPLEX_isInfinite.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @NUMBERS.lm1.{u} (And.intro
    @NUMBERS.COMPLEX_nonempty.{u} @NUMBERS.RAT_nonempty.{u})) (And.intro @NUMBERS.INT_nonempty.{u}
    (And.intro @NUMBERS.lm9.{u} @NUMBERS.lm10.{u}))) (And.intro (And.intro @NUMBERS.th13.{u}
    (And.intro @NUMBERS.th16.{u} @NUMBERS.th21.{u})) (And.intro @NUMBERS.th22.{u} (And.intro
    @NUMBERS.th23.{u} @NUMBERS.th24.{u})))) (And.intro (And.intro (And.intro @NUMBERS.th25.{u}
    (And.intro @NUMBERS.th26.{u} @NUMBERS.th27.{u})) (And.intro @NUMBERS.th28.{u} (And.intro
    @NUMBERS.th29.{u} @NUMBERS.th30.{u}))) (And.intro (And.intro @NUMBERS.def5.{u} (And.intro
    @NUMBERS.ExtREAL_nonempty.{u} @NUMBERS.th33.{u})) (And.intro (And.intro
    @NUMBERS.INT_isInfinite.{u} @NUMBERS.RAT_isInfinite.{u}) (And.intro @NUMBERS.REAL_isInfinite.{u}
    @NUMBERS.COMPLEX_isInfinite.{u})))))

/-- Conjunction of the 6 frontier theorems of ARYTM_0. -/
theorem article_ARYTM_0 : (((type_of% @ARYTM_0.def1.{u}) ∧ ((type_of% @ARYTM_0.def2.{u}) ∧
    (type_of% @ARYTM_0.inv_involutive.{u}))) ∧ ((type_of% @ARYTM_0.lm3.{u}) ∧
    ((type_of% @ARYTM_0.th18.{u}) ∧ (type_of% @ARYTM_0.th22.{u})))) :=
  (And.intro (And.intro @ARYTM_0.def1.{u} (And.intro @ARYTM_0.def2.{u} @ARYTM_0.inv_involutive.{u}))
    (And.intro @ARYTM_0.lm3.{u} (And.intro @ARYTM_0.th18.{u} @ARYTM_0.th22.{u})))

/-- Conjunction of the 11 frontier theorems of XCMPLX_0. -/
theorem article_XCMPLX_0 : ((((type_of% @XCMPLX_0.def1.{u}) ∧
    (type_of% @XCMPLX_0.exists_complex.{u})) ∧ ((type_of% @XCMPLX_0.sethood_complex.{u}) ∧
    ((type_of% @XCMPLX_0.def3.{u}) ∧ (type_of% @XCMPLX_0.isZero_iff_isEmpty.{u})))) ∧
    (((type_of% @XCMPLX_0.lm2.{u}) ∧ ((type_of% @XCMPLX_0.def4.{u}) ∧
    (type_of% @XCMPLX_0.def5.{u}))) ∧ ((type_of% @XCMPLX_0.exists_nonzero_complex.{u}) ∧
    ((type_of% @XCMPLX_0.natural_isComplex.{u}) ∧ (type_of% @XCMPLX_0.complex_mem_isComplex.{u})))))
    :=
  (And.intro (And.intro (And.intro @XCMPLX_0.def1.{u} @XCMPLX_0.exists_complex.{u}) (And.intro
    @XCMPLX_0.sethood_complex.{u} (And.intro @XCMPLX_0.def3.{u} @XCMPLX_0.isZero_iff_isEmpty.{u})))
    (And.intro (And.intro @XCMPLX_0.lm2.{u} (And.intro @XCMPLX_0.def4.{u} @XCMPLX_0.def5.{u}))
    (And.intro @XCMPLX_0.exists_nonzero_complex.{u} (And.intro @XCMPLX_0.natural_isComplex.{u}
    @XCMPLX_0.complex_mem_isComplex.{u}))))

/-- Conjunction of the 34 frontier theorems of XXREAL_0. -/
theorem article_XXREAL_0 : ((((((type_of% @XXREAL_0.def3.{u}) ∧ (type_of% @XXREAL_0.def4.{u})) ∧
    ((type_of% @XXREAL_0.exists_extReal.{u}) ∧ (type_of% @XXREAL_0.extReal_mem_isExtReal.{u}))) ∧
    (((type_of% @XXREAL_0.sethood_extReal.{u}) ∧ (type_of% @XXREAL_0.lm1.{u})) ∧
    ((type_of% @XXREAL_0.def5.{u}) ∧ (type_of% @XXREAL_0.def6.{u})))) ∧
    ((((type_of% @XXREAL_0.def7.{u}) ∧ (type_of% @XXREAL_0.def8.{u})) ∧
    ((type_of% @XXREAL_0.nonneg_nonpos_zero.{u}) ∧
    (type_of% @XXREAL_0.exists_positive_extReal.{u}))) ∧
    (((type_of% @XXREAL_0.exists_negative_extReal.{u}) ∧
    (type_of% @XXREAL_0.exists_zero_extReal.{u})) ∧ ((type_of% @XXREAL_0.min_idem.{u}) ∧
    ((type_of% @XXREAL_0.th19.{u}) ∧ (type_of% @XXREAL_0.th23.{u})))))) ∧
    (((((type_of% @XXREAL_0.th24.{u}) ∧ (type_of% @XXREAL_0.th27.{u})) ∧
    ((type_of% @XXREAL_0.th31.{u}) ∧ (type_of% @XXREAL_0.th32.{u}))) ∧
    (((type_of% @XXREAL_0.th40.{u}) ∧ (type_of% @XXREAL_0.th41.{u})) ∧
    ((type_of% @XXREAL_0.th42.{u}) ∧ (type_of% @XXREAL_0.th43.{u})))) ∧
    ((((type_of% @XXREAL_0.th44.{u}) ∧ (type_of% @XXREAL_0.th45.{u})) ∧
    ((type_of% @XXREAL_0.th46.{u}) ∧ (type_of% @XXREAL_0.th47.{u}))) ∧
    (((type_of% @XXREAL_0.th48.{u}) ∧ (type_of% @XXREAL_0.def11.{u})) ∧
    ((type_of% @XXREAL_0.IFGT_isNatural.{u}) ∧ ((type_of% @XXREAL_0.th49.{u}) ∧
    (type_of% @XXREAL_0.th50.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @XXREAL_0.def3.{u} @XXREAL_0.def4.{u})
    (And.intro @XXREAL_0.exists_extReal.{u} @XXREAL_0.extReal_mem_isExtReal.{u})) (And.intro
    (And.intro @XXREAL_0.sethood_extReal.{u} @XXREAL_0.lm1.{u}) (And.intro @XXREAL_0.def5.{u}
    @XXREAL_0.def6.{u}))) (And.intro (And.intro (And.intro @XXREAL_0.def7.{u} @XXREAL_0.def8.{u})
    (And.intro @XXREAL_0.nonneg_nonpos_zero.{u} @XXREAL_0.exists_positive_extReal.{u})) (And.intro
    (And.intro @XXREAL_0.exists_negative_extReal.{u} @XXREAL_0.exists_zero_extReal.{u}) (And.intro
    @XXREAL_0.min_idem.{u} (And.intro @XXREAL_0.th19.{u} @XXREAL_0.th23.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @XXREAL_0.th24.{u} @XXREAL_0.th27.{u}) (And.intro
    @XXREAL_0.th31.{u} @XXREAL_0.th32.{u})) (And.intro (And.intro @XXREAL_0.th40.{u}
    @XXREAL_0.th41.{u}) (And.intro @XXREAL_0.th42.{u} @XXREAL_0.th43.{u}))) (And.intro (And.intro
    (And.intro @XXREAL_0.th44.{u} @XXREAL_0.th45.{u}) (And.intro @XXREAL_0.th46.{u}
    @XXREAL_0.th47.{u})) (And.intro (And.intro @XXREAL_0.th48.{u} @XXREAL_0.def11.{u}) (And.intro
    @XXREAL_0.IFGT_isNatural.{u} (And.intro @XXREAL_0.th49.{u} @XXREAL_0.th50.{u}))))))

/-- Conjunction of the 16 frontier theorems of XREAL_0. -/
theorem article_XREAL_0 : (((((type_of% @XREAL_0.real_mem_isReal.{u}) ∧
    (type_of% @XREAL_0.exists_real.{u})) ∧ ((type_of% @XREAL_0.exists_negative_real.{u}) ∧
    (type_of% @XREAL_0.exists_zero_real.{u}))) ∧ (((type_of% @XREAL_0.sub_nonneg.{u}) ∧
    (type_of% @XREAL_0.sub_nonpos.{u})) ∧ ((type_of% @XREAL_0.sub_pos_nonpos.{u}) ∧
    (type_of% @XREAL_0.sub_nonpos_pos.{u})))) ∧ ((((type_of% @XREAL_0.sub_neg_nonneg.{u}) ∧
    (type_of% @XREAL_0.sub_nonneg_neg.{u})) ∧ ((type_of% @XREAL_0.div_nonpos_nonneg.{u}) ∧
    (type_of% @XREAL_0.div_nonneg_nonpos.{u}))) ∧ (((type_of% @XREAL_0.div_nonneg_nonneg.{u}) ∧
    (type_of% @XREAL_0.div_nonpos_nonpos.{u})) ∧ ((type_of% @XREAL_0.subPlus_isReal.{u}) ∧
    (type_of% @XREAL_0.subPlus_nonneg.{u}))))) :=
  (And.intro (And.intro (And.intro (And.intro @XREAL_0.real_mem_isReal.{u} @XREAL_0.exists_real.{u})
    (And.intro @XREAL_0.exists_negative_real.{u} @XREAL_0.exists_zero_real.{u})) (And.intro
    (And.intro @XREAL_0.sub_nonneg.{u} @XREAL_0.sub_nonpos.{u}) (And.intro
    @XREAL_0.sub_pos_nonpos.{u} @XREAL_0.sub_nonpos_pos.{u}))) (And.intro (And.intro (And.intro
    @XREAL_0.sub_neg_nonneg.{u} @XREAL_0.sub_nonneg_neg.{u}) (And.intro
    @XREAL_0.div_nonpos_nonneg.{u} @XREAL_0.div_nonneg_nonpos.{u})) (And.intro (And.intro
    @XREAL_0.div_nonneg_nonneg.{u} @XREAL_0.div_nonpos_nonpos.{u}) (And.intro
    @XREAL_0.subPlus_isReal.{u} @XREAL_0.subPlus_nonneg.{u}))))

/-- Conjunction of the 129 frontier theorems of XCMPLX_1. -/
theorem article_XCMPLX_1 : ((((((((type_of% @XCMPLX_1.th9.{u}) ∧ (type_of% @XCMPLX_1.th10.{u})) ∧
    ((type_of% @XCMPLX_1.th22.{u}) ∧ (type_of% @XCMPLX_1.th24.{u}))) ∧
    (((type_of% @XCMPLX_1.th28.{u}) ∧ (type_of% @XCMPLX_1.th30.{u})) ∧
    ((type_of% @XCMPLX_1.th31.{u}) ∧ (type_of% @XCMPLX_1.th33.{u})))) ∧
    ((((type_of% @XCMPLX_1.th34.{u}) ∧ (type_of% @XCMPLX_1.th35.{u})) ∧
    ((type_of% @XCMPLX_1.th38.{u}) ∧ (type_of% @XCMPLX_1.th41.{u}))) ∧
    (((type_of% @XCMPLX_1.th42.{u}) ∧ (type_of% @XCMPLX_1.th43.{u})) ∧
    ((type_of% @XCMPLX_1.th44.{u}) ∧ (type_of% @XCMPLX_1.th45.{u}))))) ∧
    (((((type_of% @XCMPLX_1.th47.{u}) ∧ (type_of% @XCMPLX_1.th48.{u})) ∧
    ((type_of% @XCMPLX_1.th55.{u}) ∧ (type_of% @XCMPLX_1.th59.{u}))) ∧
    (((type_of% @XCMPLX_1.th61.{u}) ∧ (type_of% @XCMPLX_1.th66.{u})) ∧
    ((type_of% @XCMPLX_1.th70.{u}) ∧ (type_of% @XCMPLX_1.th72.{u})))) ∧
    ((((type_of% @XCMPLX_1.th75.{u}) ∧ (type_of% @XCMPLX_1.th80.{u})) ∧
    ((type_of% @XCMPLX_1.th82.{u}) ∧ (type_of% @XCMPLX_1.th83.{u}))) ∧
    (((type_of% @XCMPLX_1.th85.{u}) ∧ (type_of% @XCMPLX_1.th92.{u})) ∧
    ((type_of% @XCMPLX_1.th93.{u}) ∧ (type_of% @XCMPLX_1.th96.{u})))))) ∧
    ((((((type_of% @XCMPLX_1.th97.{u}) ∧ (type_of% @XCMPLX_1.th98.{u})) ∧
    ((type_of% @XCMPLX_1.th100.{u}) ∧ (type_of% @XCMPLX_1.th101.{u}))) ∧
    (((type_of% @XCMPLX_1.th102.{u}) ∧ (type_of% @XCMPLX_1.th103.{u})) ∧
    ((type_of% @XCMPLX_1.th104.{u}) ∧ (type_of% @XCMPLX_1.th105.{u})))) ∧
    ((((type_of% @XCMPLX_1.th107.{u}) ∧ (type_of% @XCMPLX_1.th108.{u})) ∧
    ((type_of% @XCMPLX_1.th109.{u}) ∧ (type_of% @XCMPLX_1.th110.{u}))) ∧
    (((type_of% @XCMPLX_1.th111.{u}) ∧ (type_of% @XCMPLX_1.th112.{u})) ∧
    ((type_of% @XCMPLX_1.th113.{u}) ∧ (type_of% @XCMPLX_1.th114.{u}))))) ∧
    (((((type_of% @XCMPLX_1.th115.{u}) ∧ (type_of% @XCMPLX_1.th117.{u})) ∧
    ((type_of% @XCMPLX_1.th118.{u}) ∧ (type_of% @XCMPLX_1.th119.{u}))) ∧
    (((type_of% @XCMPLX_1.th121.{u}) ∧ (type_of% @XCMPLX_1.th122.{u})) ∧
    ((type_of% @XCMPLX_1.th123.{u}) ∧ (type_of% @XCMPLX_1.th124.{u})))) ∧
    ((((type_of% @XCMPLX_1.th125.{u}) ∧ (type_of% @XCMPLX_1.th126.{u})) ∧
    ((type_of% @XCMPLX_1.th127.{u}) ∧ (type_of% @XCMPLX_1.th128.{u}))) ∧
    (((type_of% @XCMPLX_1.th129.{u}) ∧ (type_of% @XCMPLX_1.th131.{u})) ∧
    ((type_of% @XCMPLX_1.th132.{u}) ∧ (type_of% @XCMPLX_1.th135.{u}))))))) ∧
    (((((((type_of% @XCMPLX_1.th136.{u}) ∧ (type_of% @XCMPLX_1.th137.{u})) ∧
    ((type_of% @XCMPLX_1.th138.{u}) ∧ (type_of% @XCMPLX_1.th144.{u}))) ∧
    (((type_of% @XCMPLX_1.th145.{u}) ∧ (type_of% @XCMPLX_1.th147.{u})) ∧
    ((type_of% @XCMPLX_1.th148.{u}) ∧ (type_of% @XCMPLX_1.th151.{u})))) ∧
    ((((type_of% @XCMPLX_1.th152.{u}) ∧ (type_of% @XCMPLX_1.th153.{u})) ∧
    ((type_of% @XCMPLX_1.th154.{u}) ∧ (type_of% @XCMPLX_1.th155.{u}))) ∧
    (((type_of% @XCMPLX_1.th156.{u}) ∧ (type_of% @XCMPLX_1.th158.{u})) ∧
    ((type_of% @XCMPLX_1.th159.{u}) ∧ (type_of% @XCMPLX_1.th165.{u}))))) ∧
    (((((type_of% @XCMPLX_1.th166.{u}) ∧ (type_of% @XCMPLX_1.th167.{u})) ∧
    ((type_of% @XCMPLX_1.th168.{u}) ∧ (type_of% @XCMPLX_1.th169.{u}))) ∧
    (((type_of% @XCMPLX_1.th170.{u}) ∧ (type_of% @XCMPLX_1.th171.{u})) ∧
    ((type_of% @XCMPLX_1.th172.{u}) ∧ (type_of% @XCMPLX_1.th173.{u})))) ∧
    ((((type_of% @XCMPLX_1.th180.{u}) ∧ (type_of% @XCMPLX_1.th183.{u})) ∧
    ((type_of% @XCMPLX_1.th184.{u}) ∧ (type_of% @XCMPLX_1.th185.{u}))) ∧
    (((type_of% @XCMPLX_1.th186.{u}) ∧ (type_of% @XCMPLX_1.th189.{u})) ∧
    ((type_of% @XCMPLX_1.th194.{u}) ∧ (type_of% @XCMPLX_1.th195.{u})))))) ∧
    ((((((type_of% @XCMPLX_1.th196.{u}) ∧ (type_of% @XCMPLX_1.th197.{u})) ∧
    ((type_of% @XCMPLX_1.th198.{u}) ∧ (type_of% @XCMPLX_1.th199.{u}))) ∧
    (((type_of% @XCMPLX_1.th200.{u}) ∧ (type_of% @XCMPLX_1.th202.{u})) ∧
    ((type_of% @XCMPLX_1.th203.{u}) ∧ (type_of% @XCMPLX_1.th205.{u})))) ∧
    ((((type_of% @XCMPLX_1.th206.{u}) ∧ (type_of% @XCMPLX_1.th207.{u})) ∧
    ((type_of% @XCMPLX_1.th208.{u}) ∧ (type_of% @XCMPLX_1.th209.{u}))) ∧
    (((type_of% @XCMPLX_1.th211.{u}) ∧ (type_of% @XCMPLX_1.th212.{u})) ∧
    ((type_of% @XCMPLX_1.th214.{u}) ∧ (type_of% @XCMPLX_1.th216.{u}))))) ∧
    (((((type_of% @XCMPLX_1.th217.{u}) ∧ (type_of% @XCMPLX_1.th218.{u})) ∧
    ((type_of% @XCMPLX_1.th219.{u}) ∧ (type_of% @XCMPLX_1.th220.{u}))) ∧
    (((type_of% @XCMPLX_1.th221.{u}) ∧ (type_of% @XCMPLX_1.th223.{u})) ∧
    ((type_of% @XCMPLX_1.th224.{u}) ∧ (type_of% @XCMPLX_1.th225.{u})))) ∧
    ((((type_of% @XCMPLX_1.th226.{u}) ∧ (type_of% @XCMPLX_1.th227.{u})) ∧
    ((type_of% @XCMPLX_1.th229.{u}) ∧ (type_of% @XCMPLX_1.th230.{u}))) ∧
    (((type_of% @XCMPLX_1.th231.{u}) ∧ (type_of% @XCMPLX_1.th232.{u})) ∧
    ((type_of% @XCMPLX_1.th233.{u}) ∧ ((type_of% @XCMPLX_1.th234.{u}) ∧
    (type_of% @XCMPLX_1.th235.{u}))))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @XCMPLX_1.th9.{u}
    @XCMPLX_1.th10.{u}) (And.intro @XCMPLX_1.th22.{u} @XCMPLX_1.th24.{u})) (And.intro (And.intro
    @XCMPLX_1.th28.{u} @XCMPLX_1.th30.{u}) (And.intro @XCMPLX_1.th31.{u} @XCMPLX_1.th33.{u})))
    (And.intro (And.intro (And.intro @XCMPLX_1.th34.{u} @XCMPLX_1.th35.{u}) (And.intro
    @XCMPLX_1.th38.{u} @XCMPLX_1.th41.{u})) (And.intro (And.intro @XCMPLX_1.th42.{u}
    @XCMPLX_1.th43.{u}) (And.intro @XCMPLX_1.th44.{u} @XCMPLX_1.th45.{u})))) (And.intro (And.intro
    (And.intro (And.intro @XCMPLX_1.th47.{u} @XCMPLX_1.th48.{u}) (And.intro @XCMPLX_1.th55.{u}
    @XCMPLX_1.th59.{u})) (And.intro (And.intro @XCMPLX_1.th61.{u} @XCMPLX_1.th66.{u}) (And.intro
    @XCMPLX_1.th70.{u} @XCMPLX_1.th72.{u}))) (And.intro (And.intro (And.intro @XCMPLX_1.th75.{u}
    @XCMPLX_1.th80.{u}) (And.intro @XCMPLX_1.th82.{u} @XCMPLX_1.th83.{u})) (And.intro (And.intro
    @XCMPLX_1.th85.{u} @XCMPLX_1.th92.{u}) (And.intro @XCMPLX_1.th93.{u} @XCMPLX_1.th96.{u})))))
    (And.intro (And.intro (And.intro (And.intro (And.intro @XCMPLX_1.th97.{u} @XCMPLX_1.th98.{u})
    (And.intro @XCMPLX_1.th100.{u} @XCMPLX_1.th101.{u})) (And.intro (And.intro @XCMPLX_1.th102.{u}
    @XCMPLX_1.th103.{u}) (And.intro @XCMPLX_1.th104.{u} @XCMPLX_1.th105.{u}))) (And.intro (And.intro
    (And.intro @XCMPLX_1.th107.{u} @XCMPLX_1.th108.{u}) (And.intro @XCMPLX_1.th109.{u}
    @XCMPLX_1.th110.{u})) (And.intro (And.intro @XCMPLX_1.th111.{u} @XCMPLX_1.th112.{u}) (And.intro
    @XCMPLX_1.th113.{u} @XCMPLX_1.th114.{u})))) (And.intro (And.intro (And.intro (And.intro
    @XCMPLX_1.th115.{u} @XCMPLX_1.th117.{u}) (And.intro @XCMPLX_1.th118.{u} @XCMPLX_1.th119.{u}))
    (And.intro (And.intro @XCMPLX_1.th121.{u} @XCMPLX_1.th122.{u}) (And.intro @XCMPLX_1.th123.{u}
    @XCMPLX_1.th124.{u}))) (And.intro (And.intro (And.intro @XCMPLX_1.th125.{u} @XCMPLX_1.th126.{u})
    (And.intro @XCMPLX_1.th127.{u} @XCMPLX_1.th128.{u})) (And.intro (And.intro @XCMPLX_1.th129.{u}
    @XCMPLX_1.th131.{u}) (And.intro @XCMPLX_1.th132.{u} @XCMPLX_1.th135.{u})))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro (And.intro @XCMPLX_1.th136.{u} @XCMPLX_1.th137.{u})
    (And.intro @XCMPLX_1.th138.{u} @XCMPLX_1.th144.{u})) (And.intro (And.intro @XCMPLX_1.th145.{u}
    @XCMPLX_1.th147.{u}) (And.intro @XCMPLX_1.th148.{u} @XCMPLX_1.th151.{u}))) (And.intro (And.intro
    (And.intro @XCMPLX_1.th152.{u} @XCMPLX_1.th153.{u}) (And.intro @XCMPLX_1.th154.{u}
    @XCMPLX_1.th155.{u})) (And.intro (And.intro @XCMPLX_1.th156.{u} @XCMPLX_1.th158.{u}) (And.intro
    @XCMPLX_1.th159.{u} @XCMPLX_1.th165.{u})))) (And.intro (And.intro (And.intro (And.intro
    @XCMPLX_1.th166.{u} @XCMPLX_1.th167.{u}) (And.intro @XCMPLX_1.th168.{u} @XCMPLX_1.th169.{u}))
    (And.intro (And.intro @XCMPLX_1.th170.{u} @XCMPLX_1.th171.{u}) (And.intro @XCMPLX_1.th172.{u}
    @XCMPLX_1.th173.{u}))) (And.intro (And.intro (And.intro @XCMPLX_1.th180.{u} @XCMPLX_1.th183.{u})
    (And.intro @XCMPLX_1.th184.{u} @XCMPLX_1.th185.{u})) (And.intro (And.intro @XCMPLX_1.th186.{u}
    @XCMPLX_1.th189.{u}) (And.intro @XCMPLX_1.th194.{u} @XCMPLX_1.th195.{u}))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro @XCMPLX_1.th196.{u} @XCMPLX_1.th197.{u}) (And.intro
    @XCMPLX_1.th198.{u} @XCMPLX_1.th199.{u})) (And.intro (And.intro @XCMPLX_1.th200.{u}
    @XCMPLX_1.th202.{u}) (And.intro @XCMPLX_1.th203.{u} @XCMPLX_1.th205.{u}))) (And.intro (And.intro
    (And.intro @XCMPLX_1.th206.{u} @XCMPLX_1.th207.{u}) (And.intro @XCMPLX_1.th208.{u}
    @XCMPLX_1.th209.{u})) (And.intro (And.intro @XCMPLX_1.th211.{u} @XCMPLX_1.th212.{u}) (And.intro
    @XCMPLX_1.th214.{u} @XCMPLX_1.th216.{u})))) (And.intro (And.intro (And.intro (And.intro
    @XCMPLX_1.th217.{u} @XCMPLX_1.th218.{u}) (And.intro @XCMPLX_1.th219.{u} @XCMPLX_1.th220.{u}))
    (And.intro (And.intro @XCMPLX_1.th221.{u} @XCMPLX_1.th223.{u}) (And.intro @XCMPLX_1.th224.{u}
    @XCMPLX_1.th225.{u}))) (And.intro (And.intro (And.intro @XCMPLX_1.th226.{u} @XCMPLX_1.th227.{u})
    (And.intro @XCMPLX_1.th229.{u} @XCMPLX_1.th230.{u})) (And.intro (And.intro @XCMPLX_1.th231.{u}
    @XCMPLX_1.th232.{u}) (And.intro @XCMPLX_1.th233.{u} (And.intro @XCMPLX_1.th234.{u}
    @XCMPLX_1.th235.{u}))))))))

/-- Conjunction of the 132 frontier theorems of XREAL_1. -/
theorem article_XREAL_1 : ((((((((type_of% @XREAL_1.lm1.{u}) ∧ (type_of% @XREAL_1.lm2.{u})) ∧
    ((type_of% @XREAL_1.lm3.{u}) ∧ (type_of% @XREAL_1.lm4.{u}))) ∧ (((type_of% @XREAL_1.lm11.{u}) ∧
    (type_of% @XREAL_1.real_mem_isExtReal.{u})) ∧ ((type_of% @XREAL_1.th3.{u}) ∧
    (type_of% @XREAL_1.th4.{u})))) ∧ ((((type_of% @XREAL_1.th11.{u}) ∧ (type_of% @XREAL_1.th12.{u}))
    ∧ ((type_of% @XREAL_1.th16.{u}) ∧ (type_of% @XREAL_1.th17.{u}))) ∧
    (((type_of% @XREAL_1.th18.{u}) ∧ (type_of% @XREAL_1.th21.{u})) ∧ ((type_of% @XREAL_1.th22.{u}) ∧
    (type_of% @XREAL_1.th23.{u}))))) ∧ (((((type_of% @XREAL_1.th28.{u}) ∧
    (type_of% @XREAL_1.th35.{u})) ∧ ((type_of% @XREAL_1.th36.{u}) ∧ (type_of% @XREAL_1.th37.{u}))) ∧
    (((type_of% @XREAL_1.th39.{u}) ∧ (type_of% @XREAL_1.th51.{u})) ∧ ((type_of% @XREAL_1.th52.{u}) ∧
    (type_of% @XREAL_1.th53.{u})))) ∧ ((((type_of% @XREAL_1.th54.{u}) ∧
    (type_of% @XREAL_1.th55.{u})) ∧ ((type_of% @XREAL_1.th56.{u}) ∧ (type_of% @XREAL_1.th57.{u}))) ∧
    (((type_of% @XREAL_1.th59.{u}) ∧ (type_of% @XREAL_1.th60.{u})) ∧ ((type_of% @XREAL_1.th86.{u}) ∧
    ((type_of% @XREAL_1.th87.{u}) ∧ (type_of% @XREAL_1.th89.{u}))))))) ∧
    ((((((type_of% @XREAL_1.th90.{u}) ∧ (type_of% @XREAL_1.th91.{u})) ∧
    ((type_of% @XREAL_1.th92.{u}) ∧ (type_of% @XREAL_1.th95.{u}))) ∧ (((type_of% @XREAL_1.th97.{u})
    ∧ (type_of% @XREAL_1.th98.{u})) ∧ ((type_of% @XREAL_1.th99.{u}) ∧
    (type_of% @XREAL_1.th100.{u})))) ∧ ((((type_of% @XREAL_1.th101.{u}) ∧
    (type_of% @XREAL_1.th103.{u})) ∧ ((type_of% @XREAL_1.th104.{u}) ∧
    (type_of% @XREAL_1.th105.{u}))) ∧ (((type_of% @XREAL_1.th106.{u}) ∧
    (type_of% @XREAL_1.th107.{u})) ∧ ((type_of% @XREAL_1.th108.{u}) ∧
    (type_of% @XREAL_1.th109.{u}))))) ∧ (((((type_of% @XREAL_1.th110.{u}) ∧
    (type_of% @XREAL_1.th111.{u})) ∧ ((type_of% @XREAL_1.th112.{u}) ∧
    (type_of% @XREAL_1.th113.{u}))) ∧ (((type_of% @XREAL_1.th114.{u}) ∧
    (type_of% @XREAL_1.th115.{u})) ∧ ((type_of% @XREAL_1.th116.{u}) ∧
    (type_of% @XREAL_1.th117.{u})))) ∧ ((((type_of% @XREAL_1.th119.{u}) ∧
    (type_of% @XREAL_1.th120.{u})) ∧ ((type_of% @XREAL_1.th121.{u}) ∧
    (type_of% @XREAL_1.th124.{u}))) ∧ (((type_of% @XREAL_1.th125.{u}) ∧
    (type_of% @XREAL_1.th126.{u})) ∧ ((type_of% @XREAL_1.th135.{u}) ∧ ((type_of% @XREAL_1.th137.{u})
    ∧ (type_of% @XREAL_1.th141.{u})))))))) ∧ (((((((type_of% @XREAL_1.th142.{u}) ∧
    (type_of% @XREAL_1.th143.{u})) ∧ ((type_of% @XREAL_1.th144.{u}) ∧
    (type_of% @XREAL_1.th145.{u}))) ∧ (((type_of% @XREAL_1.th147.{u}) ∧
    (type_of% @XREAL_1.th148.{u})) ∧ ((type_of% @XREAL_1.th149.{u}) ∧
    (type_of% @XREAL_1.th150.{u})))) ∧ ((((type_of% @XREAL_1.th152.{u}) ∧
    (type_of% @XREAL_1.th154.{u})) ∧ ((type_of% @XREAL_1.th159.{u}) ∧
    (type_of% @XREAL_1.th161.{u}))) ∧ (((type_of% @XREAL_1.th162.{u}) ∧
    (type_of% @XREAL_1.th163.{u})) ∧ ((type_of% @XREAL_1.th164.{u}) ∧
    (type_of% @XREAL_1.th165.{u}))))) ∧ (((((type_of% @XREAL_1.th166.{u}) ∧
    (type_of% @XREAL_1.th169.{u})) ∧ ((type_of% @XREAL_1.th170.{u}) ∧
    (type_of% @XREAL_1.th171.{u}))) ∧ (((type_of% @XREAL_1.th173.{u}) ∧
    (type_of% @XREAL_1.th174.{u})) ∧ ((type_of% @XREAL_1.th175.{u}) ∧
    (type_of% @XREAL_1.th176.{u})))) ∧ ((((type_of% @XREAL_1.th177.{u}) ∧
    (type_of% @XREAL_1.th178.{u})) ∧ ((type_of% @XREAL_1.th180.{u}) ∧
    (type_of% @XREAL_1.th181.{u}))) ∧ (((type_of% @XREAL_1.th182.{u}) ∧
    (type_of% @XREAL_1.th184.{u})) ∧ ((type_of% @XREAL_1.th185.{u}) ∧ ((type_of% @XREAL_1.th186.{u})
    ∧ (type_of% @XREAL_1.th188.{u}))))))) ∧ ((((((type_of% @XREAL_1.th190.{u}) ∧
    (type_of% @XREAL_1.th191.{u})) ∧ ((type_of% @XREAL_1.th192.{u}) ∧
    (type_of% @XREAL_1.th194.{u}))) ∧ (((type_of% @XREAL_1.th196.{u}) ∧
    (type_of% @XREAL_1.th198.{u})) ∧ ((type_of% @XREAL_1.th200.{u}) ∧
    (type_of% @XREAL_1.th202.{u})))) ∧ ((((type_of% @XREAL_1.th204.{u}) ∧
    (type_of% @XREAL_1.th206.{u})) ∧ ((type_of% @XREAL_1.th208.{u}) ∧
    (type_of% @XREAL_1.th209.{u}))) ∧ (((type_of% @XREAL_1.th210.{u}) ∧
    (type_of% @XREAL_1.th211.{u})) ∧ ((type_of% @XREAL_1.th212.{u}) ∧
    (type_of% @XREAL_1.th213.{u}))))) ∧ (((((type_of% @XREAL_1.th214.{u}) ∧
    (type_of% @XREAL_1.th217.{u})) ∧ ((type_of% @XREAL_1.th218.{u}) ∧
    (type_of% @XREAL_1.th219.{u}))) ∧ (((type_of% @XREAL_1.th220.{u}) ∧
    (type_of% @XREAL_1.th221.{u})) ∧ ((type_of% @XREAL_1.th223.{u}) ∧
    (type_of% @XREAL_1.th224.{u})))) ∧ ((((type_of% @XREAL_1.th225.{u}) ∧
    (type_of% @XREAL_1.th226.{u})) ∧ ((type_of% @XREAL_1.th228.{u}) ∧
    (type_of% @XREAL_1.th229.{u}))) ∧ (((type_of% @XREAL_1.th230.{u}) ∧
    (type_of% @XREAL_1.th231.{u})) ∧ ((type_of% @XREAL_1.th234.{u}) ∧ ((type_of% @XREAL_1.th236.{u})
    ∧ (type_of% @XREAL_1.th237.{u}))))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @XREAL_1.lm1.{u}
    @XREAL_1.lm2.{u}) (And.intro @XREAL_1.lm3.{u} @XREAL_1.lm4.{u})) (And.intro (And.intro
    @XREAL_1.lm11.{u} @XREAL_1.real_mem_isExtReal.{u}) (And.intro @XREAL_1.th3.{u}
    @XREAL_1.th4.{u}))) (And.intro (And.intro (And.intro @XREAL_1.th11.{u} @XREAL_1.th12.{u})
    (And.intro @XREAL_1.th16.{u} @XREAL_1.th17.{u})) (And.intro (And.intro @XREAL_1.th18.{u}
    @XREAL_1.th21.{u}) (And.intro @XREAL_1.th22.{u} @XREAL_1.th23.{u})))) (And.intro (And.intro
    (And.intro (And.intro @XREAL_1.th28.{u} @XREAL_1.th35.{u}) (And.intro @XREAL_1.th36.{u}
    @XREAL_1.th37.{u})) (And.intro (And.intro @XREAL_1.th39.{u} @XREAL_1.th51.{u}) (And.intro
    @XREAL_1.th52.{u} @XREAL_1.th53.{u}))) (And.intro (And.intro (And.intro @XREAL_1.th54.{u}
    @XREAL_1.th55.{u}) (And.intro @XREAL_1.th56.{u} @XREAL_1.th57.{u})) (And.intro (And.intro
    @XREAL_1.th59.{u} @XREAL_1.th60.{u}) (And.intro @XREAL_1.th86.{u} (And.intro @XREAL_1.th87.{u}
    @XREAL_1.th89.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro @XREAL_1.th90.{u}
    @XREAL_1.th91.{u}) (And.intro @XREAL_1.th92.{u} @XREAL_1.th95.{u})) (And.intro (And.intro
    @XREAL_1.th97.{u} @XREAL_1.th98.{u}) (And.intro @XREAL_1.th99.{u} @XREAL_1.th100.{u})))
    (And.intro (And.intro (And.intro @XREAL_1.th101.{u} @XREAL_1.th103.{u}) (And.intro
    @XREAL_1.th104.{u} @XREAL_1.th105.{u})) (And.intro (And.intro @XREAL_1.th106.{u}
    @XREAL_1.th107.{u}) (And.intro @XREAL_1.th108.{u} @XREAL_1.th109.{u})))) (And.intro (And.intro
    (And.intro (And.intro @XREAL_1.th110.{u} @XREAL_1.th111.{u}) (And.intro @XREAL_1.th112.{u}
    @XREAL_1.th113.{u})) (And.intro (And.intro @XREAL_1.th114.{u} @XREAL_1.th115.{u}) (And.intro
    @XREAL_1.th116.{u} @XREAL_1.th117.{u}))) (And.intro (And.intro (And.intro @XREAL_1.th119.{u}
    @XREAL_1.th120.{u}) (And.intro @XREAL_1.th121.{u} @XREAL_1.th124.{u})) (And.intro (And.intro
    @XREAL_1.th125.{u} @XREAL_1.th126.{u}) (And.intro @XREAL_1.th135.{u} (And.intro
    @XREAL_1.th137.{u} @XREAL_1.th141.{u}))))))) (And.intro (And.intro (And.intro (And.intro
    (And.intro (And.intro @XREAL_1.th142.{u} @XREAL_1.th143.{u}) (And.intro @XREAL_1.th144.{u}
    @XREAL_1.th145.{u})) (And.intro (And.intro @XREAL_1.th147.{u} @XREAL_1.th148.{u}) (And.intro
    @XREAL_1.th149.{u} @XREAL_1.th150.{u}))) (And.intro (And.intro (And.intro @XREAL_1.th152.{u}
    @XREAL_1.th154.{u}) (And.intro @XREAL_1.th159.{u} @XREAL_1.th161.{u})) (And.intro (And.intro
    @XREAL_1.th162.{u} @XREAL_1.th163.{u}) (And.intro @XREAL_1.th164.{u} @XREAL_1.th165.{u}))))
    (And.intro (And.intro (And.intro (And.intro @XREAL_1.th166.{u} @XREAL_1.th169.{u}) (And.intro
    @XREAL_1.th170.{u} @XREAL_1.th171.{u})) (And.intro (And.intro @XREAL_1.th173.{u}
    @XREAL_1.th174.{u}) (And.intro @XREAL_1.th175.{u} @XREAL_1.th176.{u}))) (And.intro (And.intro
    (And.intro @XREAL_1.th177.{u} @XREAL_1.th178.{u}) (And.intro @XREAL_1.th180.{u}
    @XREAL_1.th181.{u})) (And.intro (And.intro @XREAL_1.th182.{u} @XREAL_1.th184.{u}) (And.intro
    @XREAL_1.th185.{u} (And.intro @XREAL_1.th186.{u} @XREAL_1.th188.{u})))))) (And.intro (And.intro
    (And.intro (And.intro (And.intro @XREAL_1.th190.{u} @XREAL_1.th191.{u}) (And.intro
    @XREAL_1.th192.{u} @XREAL_1.th194.{u})) (And.intro (And.intro @XREAL_1.th196.{u}
    @XREAL_1.th198.{u}) (And.intro @XREAL_1.th200.{u} @XREAL_1.th202.{u}))) (And.intro (And.intro
    (And.intro @XREAL_1.th204.{u} @XREAL_1.th206.{u}) (And.intro @XREAL_1.th208.{u}
    @XREAL_1.th209.{u})) (And.intro (And.intro @XREAL_1.th210.{u} @XREAL_1.th211.{u}) (And.intro
    @XREAL_1.th212.{u} @XREAL_1.th213.{u})))) (And.intro (And.intro (And.intro (And.intro
    @XREAL_1.th214.{u} @XREAL_1.th217.{u}) (And.intro @XREAL_1.th218.{u} @XREAL_1.th219.{u}))
    (And.intro (And.intro @XREAL_1.th220.{u} @XREAL_1.th221.{u}) (And.intro @XREAL_1.th223.{u}
    @XREAL_1.th224.{u}))) (And.intro (And.intro (And.intro @XREAL_1.th225.{u} @XREAL_1.th226.{u})
    (And.intro @XREAL_1.th228.{u} @XREAL_1.th229.{u})) (And.intro (And.intro @XREAL_1.th230.{u}
    @XREAL_1.th231.{u}) (And.intro @XREAL_1.th234.{u} (And.intro @XREAL_1.th236.{u}
    @XREAL_1.th237.{u}))))))))

/-- Conjunction of the 4 frontier theorems of AXIOMS. -/
theorem article_AXIOMS : (((type_of% @AXIOMS.lm1.{u}) ∧ (type_of% @AXIOMS.lm2.{u})) ∧
    ((type_of% @AXIOMS.lm3.{u}) ∧ (type_of% @AXIOMS.lm4.{u}))) :=
  (And.intro (And.intro @AXIOMS.lm1.{u} @AXIOMS.lm2.{u}) (And.intro @AXIOMS.lm3.{u}
    @AXIOMS.lm4.{u}))

/-- Conjunction of the 13 frontier theorems of REAL_1. -/
theorem article_REAL_1 : ((((type_of% @REAL_1.realElement_isReal.{u}) ∧
    ((type_of% @REAL_1.exists_positive_Real.{u}) ∧ (type_of% @REAL_1.neg_Real.{u}))) ∧
    ((type_of% @REAL_1.inv_Real.{u}) ∧ ((type_of% @REAL_1.add_real_Real.{u}) ∧
    (type_of% @REAL_1.mul_real_Real.{u})))) ∧ (((type_of% @REAL_1.sub_real_Real.{u}) ∧
    ((type_of% @REAL_1.div_real_Real.{u}) ∧ (type_of% @REAL_1.add_Real_real.{u}))) ∧
    (((type_of% @REAL_1.mul_Real_real.{u}) ∧ (type_of% @REAL_1.sub_Real_real.{u})) ∧
    ((type_of% @REAL_1.div_Real_real.{u}) ∧ (type_of% @REAL_1.th1.{u}))))) :=
  (And.intro (And.intro (And.intro @REAL_1.realElement_isReal.{u} (And.intro
    @REAL_1.exists_positive_Real.{u} @REAL_1.neg_Real.{u})) (And.intro @REAL_1.inv_Real.{u}
    (And.intro @REAL_1.add_real_Real.{u} @REAL_1.mul_real_Real.{u}))) (And.intro (And.intro
    @REAL_1.sub_real_Real.{u} (And.intro @REAL_1.div_real_Real.{u} @REAL_1.add_Real_real.{u}))
    (And.intro (And.intro @REAL_1.mul_Real_real.{u} @REAL_1.sub_Real_real.{u}) (And.intro
    @REAL_1.div_Real_real.{u} @REAL_1.th1.{u}))))

/-- Conjunction of the 32 frontier theorems of SQUARE_1. -/
theorem article_SQUARE_1 : ((((((type_of% @SQUARE_1.min_REAL.{u}) ∧
    (type_of% @SQUARE_1.max_REAL.{u})) ∧ ((type_of% @SQUARE_1.th1.{u}) ∧
    (type_of% @SQUARE_1.th2.{u}))) ∧ (((type_of% @SQUARE_1.sq_COMPLEX.{u}) ∧
    (type_of% @SQUARE_1.sq_REAL.{u})) ∧ ((type_of% @SQUARE_1.th7.{u}) ∧
    (type_of% @SQUARE_1.th19.{u})))) ∧ ((((type_of% @SQUARE_1.lm4.{u}) ∧
    (type_of% @SQUARE_1.th21.{u})) ∧ ((type_of% @SQUARE_1.th31.{u}) ∧
    (type_of% @SQUARE_1.th32.{u}))) ∧ (((type_of% @SQUARE_1.th33.{u}) ∧
    (type_of% @SQUARE_1.th34.{u})) ∧ ((type_of% @SQUARE_1.th35.{u}) ∧
    (type_of% @SQUARE_1.th37.{u}))))) ∧ (((((type_of% @SQUARE_1.th39.{u}) ∧
    (type_of% @SQUARE_1.th41.{u})) ∧ ((type_of% @SQUARE_1.th42.{u}) ∧
    (type_of% @SQUARE_1.th43.{u}))) ∧ (((type_of% @SQUARE_1.th44.{u}) ∧
    (type_of% @SQUARE_1.th45.{u})) ∧ ((type_of% @SQUARE_1.th46.{u}) ∧
    (type_of% @SQUARE_1.th50.{u})))) ∧ ((((type_of% @SQUARE_1.th51.{u}) ∧
    (type_of% @SQUARE_1.th52.{u})) ∧ ((type_of% @SQUARE_1.th54.{u}) ∧
    (type_of% @SQUARE_1.th55.{u}))) ∧ (((type_of% @SQUARE_1.th56.{u}) ∧
    (type_of% @SQUARE_1.th57.{u})) ∧ ((type_of% @SQUARE_1.th58.{u}) ∧
    (type_of% @SQUARE_1.th59.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @SQUARE_1.min_REAL.{u}
    @SQUARE_1.max_REAL.{u}) (And.intro @SQUARE_1.th1.{u} @SQUARE_1.th2.{u})) (And.intro (And.intro
    @SQUARE_1.sq_COMPLEX.{u} @SQUARE_1.sq_REAL.{u}) (And.intro @SQUARE_1.th7.{u}
    @SQUARE_1.th19.{u}))) (And.intro (And.intro (And.intro @SQUARE_1.lm4.{u} @SQUARE_1.th21.{u})
    (And.intro @SQUARE_1.th31.{u} @SQUARE_1.th32.{u})) (And.intro (And.intro @SQUARE_1.th33.{u}
    @SQUARE_1.th34.{u}) (And.intro @SQUARE_1.th35.{u} @SQUARE_1.th37.{u})))) (And.intro (And.intro
    (And.intro (And.intro @SQUARE_1.th39.{u} @SQUARE_1.th41.{u}) (And.intro @SQUARE_1.th42.{u}
    @SQUARE_1.th43.{u})) (And.intro (And.intro @SQUARE_1.th44.{u} @SQUARE_1.th45.{u}) (And.intro
    @SQUARE_1.th46.{u} @SQUARE_1.th50.{u}))) (And.intro (And.intro (And.intro @SQUARE_1.th51.{u}
    @SQUARE_1.th52.{u}) (And.intro @SQUARE_1.th54.{u} @SQUARE_1.th55.{u})) (And.intro (And.intro
    @SQUARE_1.th56.{u} @SQUARE_1.th57.{u}) (And.intro @SQUARE_1.th58.{u} @SQUARE_1.th59.{u})))))

/-- Conjunction of the 35 frontier theorems of NAT_1. -/
theorem article_NAT_1 : ((((((type_of% @NAT_1.mul_mem_NAT.{u}) ∧
    (type_of% @NAT_1.exists_nonzero_Nat.{u})) ∧ ((type_of% @NAT_1.add_nonzero_Nat.{u}) ∧
    (type_of% @NAT_1.sch_DefbyInd.{u}))) ∧ (((type_of% @NAT_1.sch_Max.{u}) ∧
    (type_of% @NAT_1.th17.{u})) ∧ ((type_of% @NAT_1.exists_nonempty_ordinal_REAL_subset.{u}) ∧
    (type_of% @NAT_1.th19.{u})))) ∧ ((((type_of% @NAT_1.th20.{u}) ∧
    (type_of% @NAT_1.exists_nonzero_NAT.{u})) ∧ ((type_of% @NAT_1.NAT_nonneg.{u}) ∧
    (type_of% @NAT_1.sch_CompInd1.{u}))) ∧ (((type_of% @NAT_1.th40.{u}) ∧
    (type_of% @NAT_1.th43.{u})) ∧ ((type_of% @NAT_1.th46.{u}) ∧ ((type_of% @NAT_1.min_isNatural.{u})
    ∧ (type_of% @NAT_1.max_isNatural.{u})))))) ∧ (((((type_of% @NAT_1.def1_uniq.{u}) ∧
    (type_of% @NAT_1.sch_LambdaRecUn.{u})) ∧ ((type_of% @NAT_1.sch_LambdaRecUnD.{u}) ∧
    (type_of% @NAT_1.sch_MinIndex.{u}))) ∧ (((type_of% @NAT_1.apply_mem_codomain.{u}) ∧
    (type_of% @NAT_1.th47.{u})) ∧ ((type_of% @NAT_1.th49.{u}) ∧ ((type_of% @NAT_1.th50.{u}) ∧
    (type_of% @NAT_1.th51.{u}))))) ∧ ((((type_of% @NAT_1.th52.{u}) ∧ (type_of% @NAT_1.th53.{u})) ∧
    ((type_of% @NAT_1.th54.{u}) ∧ (type_of% @NAT_1.sch_MinPred.{u}))) ∧
    (((type_of% @NAT_1.const_isTSequence.{u}) ∧ (type_of% @NAT_1.th55.{u})) ∧
    ((type_of% @NAT_1.th58.{u}) ∧ ((type_of% @NAT_1.th59.{u}) ∧ (type_of% @NAT_1.th60.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @NAT_1.mul_mem_NAT.{u}
    @NAT_1.exists_nonzero_Nat.{u}) (And.intro @NAT_1.add_nonzero_Nat.{u} @NAT_1.sch_DefbyInd.{u}))
    (And.intro (And.intro @NAT_1.sch_Max.{u} @NAT_1.th17.{u}) (And.intro
    @NAT_1.exists_nonempty_ordinal_REAL_subset.{u} @NAT_1.th19.{u}))) (And.intro (And.intro
    (And.intro @NAT_1.th20.{u} @NAT_1.exists_nonzero_NAT.{u}) (And.intro @NAT_1.NAT_nonneg.{u}
    @NAT_1.sch_CompInd1.{u})) (And.intro (And.intro @NAT_1.th40.{u} @NAT_1.th43.{u}) (And.intro
    @NAT_1.th46.{u} (And.intro @NAT_1.min_isNatural.{u} @NAT_1.max_isNatural.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @NAT_1.def1_uniq.{u} @NAT_1.sch_LambdaRecUn.{u}) (And.intro
    @NAT_1.sch_LambdaRecUnD.{u} @NAT_1.sch_MinIndex.{u})) (And.intro (And.intro
    @NAT_1.apply_mem_codomain.{u} @NAT_1.th47.{u}) (And.intro @NAT_1.th49.{u} (And.intro
    @NAT_1.th50.{u} @NAT_1.th51.{u})))) (And.intro (And.intro (And.intro @NAT_1.th52.{u}
    @NAT_1.th53.{u}) (And.intro @NAT_1.th54.{u} @NAT_1.sch_MinPred.{u})) (And.intro (And.intro
    @NAT_1.const_isTSequence.{u} @NAT_1.th55.{u}) (And.intro @NAT_1.th58.{u} (And.intro
    @NAT_1.th59.{u} @NAT_1.th60.{u}))))))

/-- Conjunction of the 40 frontier theorems of INT_1. -/
theorem article_INT_1 : ((((((type_of% @INT_1.elem_INT_isInteger.{u}) ∧ (type_of% @INT_1.th4.{u})) ∧
    ((type_of% @INT_1.th8.{u}) ∧ ((type_of% @INT_1.th10.{u}) ∧ (type_of% @INT_1.sch_SepInt.{u})))) ∧
    (((type_of% @INT_1.sch_IntIndFull.{u}) ∧ (type_of% @INT_1.sch_IntMin.{u})) ∧
    ((type_of% @INT_1.def4.{u}) ∧ ((type_of% @INT_1.th11.{u}) ∧ (type_of% @INT_1.th12.{u}))))) ∧
    ((((type_of% @INT_1.th13.{u}) ∧ (type_of% @INT_1.th14.{u})) ∧ ((type_of% @INT_1.th15.{u}) ∧
    ((type_of% @INT_1.th17.{u}) ∧ (type_of% @INT_1.th18.{u})))) ∧ (((type_of% @INT_1.th19.{u}) ∧
    (type_of% @INT_1.th20.{u})) ∧ ((type_of% @INT_1.th22.{u}) ∧ ((type_of% @INT_1.th27.{u}) ∧
    (type_of% @INT_1.th31.{u})))))) ∧ (((((type_of% @INT_1.th32.{u}) ∧ (type_of% @INT_1.th33.{u})) ∧
    ((type_of% @INT_1.th35.{u}) ∧ ((type_of% @INT_1.th36.{u}) ∧ (type_of% @INT_1.th37.{u})))) ∧
    (((type_of% @INT_1.th40.{u}) ∧ (type_of% @INT_1.th41.{u})) ∧ ((type_of% @INT_1.def8.{u}) ∧
    ((type_of% @INT_1.frac_mem_REAL.{u}) ∧ (type_of% @INT_1.th44.{u}))))) ∧
    ((((type_of% @INT_1.th46.{u}) ∧ (type_of% @INT_1.th50.{u})) ∧ ((type_of% @INT_1.th56.{u}) ∧
    ((type_of% @INT_1.th60.{u}) ∧ (type_of% @INT_1.th61.{u})))) ∧ (((type_of% @INT_1.th65.{u}) ∧
    (type_of% @INT_1.sch_FinInd2.{u})) ∧ ((type_of% @INT_1.th66.{u}) ∧ ((type_of% @INT_1.th69.{u}) ∧
    (type_of% @INT_1.th72.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @INT_1.elem_INT_isInteger.{u}
    @INT_1.th4.{u}) (And.intro @INT_1.th8.{u} (And.intro @INT_1.th10.{u} @INT_1.sch_SepInt.{u})))
    (And.intro (And.intro @INT_1.sch_IntIndFull.{u} @INT_1.sch_IntMin.{u}) (And.intro
    @INT_1.def4.{u} (And.intro @INT_1.th11.{u} @INT_1.th12.{u})))) (And.intro (And.intro (And.intro
    @INT_1.th13.{u} @INT_1.th14.{u}) (And.intro @INT_1.th15.{u} (And.intro @INT_1.th17.{u}
    @INT_1.th18.{u}))) (And.intro (And.intro @INT_1.th19.{u} @INT_1.th20.{u}) (And.intro
    @INT_1.th22.{u} (And.intro @INT_1.th27.{u} @INT_1.th31.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @INT_1.th32.{u} @INT_1.th33.{u}) (And.intro @INT_1.th35.{u} (And.intro
    @INT_1.th36.{u} @INT_1.th37.{u}))) (And.intro (And.intro @INT_1.th40.{u} @INT_1.th41.{u})
    (And.intro @INT_1.def8.{u} (And.intro @INT_1.frac_mem_REAL.{u} @INT_1.th44.{u})))) (And.intro
    (And.intro (And.intro @INT_1.th46.{u} @INT_1.th50.{u}) (And.intro @INT_1.th56.{u} (And.intro
    @INT_1.th60.{u} @INT_1.th61.{u}))) (And.intro (And.intro @INT_1.th65.{u} @INT_1.sch_FinInd2.{u})
    (And.intro @INT_1.th66.{u} (And.intro @INT_1.th69.{u} @INT_1.th72.{u}))))))

/-- Conjunction of the 23 frontier theorems of RAT_1. -/
theorem article_RAT_1 : (((((type_of% @RAT_1.elem_RAT_isRational.{u}) ∧ (type_of% @RAT_1.th7.{u})) ∧
    ((type_of% @RAT_1.def3.{u}) ∧ ((type_of% @RAT_1.th13.{u}) ∧ (type_of% @RAT_1.th14.{u})))) ∧
    (((type_of% @RAT_1.th16.{u}) ∧ ((type_of% @RAT_1.th19.{u}) ∧ (type_of% @RAT_1.th20.{u}))) ∧
    ((type_of% @RAT_1.lm7.{u}) ∧ ((type_of% @RAT_1.th22.{u}) ∧ (type_of% @RAT_1.th23.{u}))))) ∧
    ((((type_of% @RAT_1.th25.{u}) ∧ ((type_of% @RAT_1.th28.{u}) ∧ (type_of% @RAT_1.th33.{u}))) ∧
    ((type_of% @RAT_1.th34.{u}) ∧ ((type_of% @RAT_1.th35.{u}) ∧ (type_of% @RAT_1.th36.{u})))) ∧
    (((type_of% @RAT_1.th37.{u}) ∧ ((type_of% @RAT_1.th38.{u}) ∧ (type_of% @RAT_1.th40.{u}))) ∧
    ((type_of% @RAT_1.th41.{u}) ∧ ((type_of% @RAT_1.th42.{u}) ∧ (type_of% @RAT_1.th45.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @RAT_1.elem_RAT_isRational.{u} @RAT_1.th7.{u})
    (And.intro @RAT_1.def3.{u} (And.intro @RAT_1.th13.{u} @RAT_1.th14.{u}))) (And.intro (And.intro
    @RAT_1.th16.{u} (And.intro @RAT_1.th19.{u} @RAT_1.th20.{u})) (And.intro @RAT_1.lm7.{u}
    (And.intro @RAT_1.th22.{u} @RAT_1.th23.{u})))) (And.intro (And.intro (And.intro @RAT_1.th25.{u}
    (And.intro @RAT_1.th28.{u} @RAT_1.th33.{u})) (And.intro @RAT_1.th34.{u} (And.intro
    @RAT_1.th35.{u} @RAT_1.th36.{u}))) (And.intro (And.intro @RAT_1.th37.{u} (And.intro
    @RAT_1.th38.{u} @RAT_1.th40.{u})) (And.intro @RAT_1.th41.{u} (And.intro @RAT_1.th42.{u}
    @RAT_1.th45.{u})))))

/-- Conjunction of the 102 frontier theorems of MEMBERED. -/
theorem article_MEMBERED : (((((((type_of% @MEMBERED.def2.{u}) ∧ ((type_of% @MEMBERED.def3.{u}) ∧
    (type_of% @MEMBERED.def4.{u}))) ∧ ((type_of% @MEMBERED.def5.{u}) ∧
    ((type_of% @MEMBERED.def6.{u}) ∧ (type_of% @MEMBERED.naturalMembered_isIntegerMembered.{u})))) ∧
    (((type_of% @MEMBERED.integerMembered_isRationalMembered.{u}) ∧
    ((type_of% @MEMBERED.rationalMembered_isRealMembered.{u}) ∧
    (type_of% @MEMBERED.ExtREAL_isExtRealMembered.{u}))) ∧
    ((type_of% @MEMBERED.RAT_isRationalMembered.{u}) ∧
    ((type_of% @MEMBERED.INT_isIntegerMembered.{u}) ∧
    (type_of% @MEMBERED.exists_nonempty_naturalMembered.{u}))))) ∧
    ((((type_of% @MEMBERED.elem_complexMembered.{u}) ∧
    ((type_of% @MEMBERED.elem_extRealMembered.{u}) ∧ (type_of% @MEMBERED.elem_realMembered.{u}))) ∧
    ((type_of% @MEMBERED.elem_rationalMembered.{u}) ∧ ((type_of% @MEMBERED.elem_integerMembered.{u})
    ∧ (type_of% @MEMBERED.elem_naturalMembered.{u})))) ∧ (((type_of% @MEMBERED.th7.{u}) ∧
    ((type_of% @MEMBERED.th8.{u}) ∧ (type_of% @MEMBERED.th10.{u}))) ∧
    (((type_of% @MEMBERED.th11.{u}) ∧ (type_of% @MEMBERED.th12.{u})) ∧
    ((type_of% @MEMBERED.th13.{u}) ∧ (type_of% @MEMBERED.th14.{u})))))) ∧
    (((((type_of% @MEMBERED.th15.{u}) ∧ ((type_of% @MEMBERED.th16.{u}) ∧
    (type_of% @MEMBERED.th17.{u}))) ∧ ((type_of% @MEMBERED.th18.{u}) ∧
    ((type_of% @MEMBERED.empty_isNaturalMembered.{u}) ∧
    (type_of% @MEMBERED.singleton_isComplexMembered.{u})))) ∧
    (((type_of% @MEMBERED.singleton_isExtRealMembered.{u}) ∧
    ((type_of% @MEMBERED.singleton_isRealMembered.{u}) ∧
    (type_of% @MEMBERED.singleton_isRationalMembered.{u}))) ∧
    (((type_of% @MEMBERED.singleton_isIntegerMembered.{u}) ∧
    (type_of% @MEMBERED.singleton_isNaturalMembered.{u})) ∧
    ((type_of% @MEMBERED.upair_isComplexMembered.{u}) ∧
    (type_of% @MEMBERED.upair_isExtRealMembered.{u}))))) ∧
    ((((type_of% @MEMBERED.upair_isRealMembered.{u}) ∧
    ((type_of% @MEMBERED.upair_isRationalMembered.{u}) ∧
    (type_of% @MEMBERED.upair_isIntegerMembered.{u}))) ∧
    ((type_of% @MEMBERED.upair_isNaturalMembered.{u}) ∧
    ((type_of% @MEMBERED.enum3_isComplexMembered.{u}) ∧
    (type_of% @MEMBERED.enum3_isExtRealMembered.{u})))) ∧
    (((type_of% @MEMBERED.enum3_isRealMembered.{u}) ∧
    ((type_of% @MEMBERED.enum3_isRationalMembered.{u}) ∧
    (type_of% @MEMBERED.enum3_isIntegerMembered.{u}))) ∧
    (((type_of% @MEMBERED.enum3_isNaturalMembered.{u}) ∧
    (type_of% @MEMBERED.inter_isComplexMembered.{u})) ∧
    ((type_of% @MEMBERED.inter_isExtRealMembered.{u}) ∧
    (type_of% @MEMBERED.inter_isRealMembered.{u}))))))) ∧
    ((((((type_of% @MEMBERED.inter_isRationalMembered.{u}) ∧
    ((type_of% @MEMBERED.inter_isIntegerMembered.{u}) ∧
    (type_of% @MEMBERED.inter_isNaturalMembered.{u}))) ∧
    ((type_of% @MEMBERED.symDiff_isComplexMembered.{u}) ∧
    ((type_of% @MEMBERED.symDiff_isExtRealMembered.{u}) ∧
    (type_of% @MEMBERED.symDiff_isRealMembered.{u})))) ∧
    (((type_of% @MEMBERED.symDiff_isRationalMembered.{u}) ∧
    ((type_of% @MEMBERED.symDiff_isIntegerMembered.{u}) ∧
    (type_of% @MEMBERED.symDiff_isNaturalMembered.{u}))) ∧ ((type_of% @MEMBERED.def7.{u}) ∧
    ((type_of% @MEMBERED.def8.{u}) ∧ (type_of% @MEMBERED.def9.{u}))))) ∧
    ((((type_of% @MEMBERED.def10.{u}) ∧ ((type_of% @MEMBERED.def11.{u}) ∧
    (type_of% @MEMBERED.def12.{u}))) ∧ ((type_of% @MEMBERED.eq_iff_complex.{u}) ∧
    ((type_of% @MEMBERED.eq_iff_extReal.{u}) ∧ (type_of% @MEMBERED.eq_iff_real.{u})))) ∧
    (((type_of% @MEMBERED.eq_iff_rational.{u}) ∧ ((type_of% @MEMBERED.eq_iff_integer.{u}) ∧
    (type_of% @MEMBERED.eq_iff_natural.{u}))) ∧ (((type_of% @MEMBERED.meets_iff_complex.{u}) ∧
    (type_of% @MEMBERED.meets_iff_extReal.{u})) ∧ ((type_of% @MEMBERED.meets_iff_real.{u}) ∧
    (type_of% @MEMBERED.meets_iff_rational.{u})))))) ∧
    (((((type_of% @MEMBERED.meets_iff_integer.{u}) ∧ ((type_of% @MEMBERED.meets_iff_natural.{u}) ∧
    (type_of% @MEMBERED.th25.{u}))) ∧ ((type_of% @MEMBERED.th26.{u}) ∧
    ((type_of% @MEMBERED.th27.{u}) ∧ (type_of% @MEMBERED.th28.{u})))) ∧
    (((type_of% @MEMBERED.th29.{u}) ∧ ((type_of% @MEMBERED.th30.{u}) ∧
    (type_of% @MEMBERED.th31.{u}))) ∧ (((type_of% @MEMBERED.th32.{u}) ∧
    (type_of% @MEMBERED.th33.{u})) ∧ ((type_of% @MEMBERED.th34.{u}) ∧
    (type_of% @MEMBERED.th35.{u}))))) ∧ ((((type_of% @MEMBERED.th36.{u}) ∧
    ((type_of% @MEMBERED.sch_CMSeparation.{u}) ∧ (type_of% @MEMBERED.sch_EMSeparation.{u}))) ∧
    ((type_of% @MEMBERED.sch_RMSeparation.{u}) ∧ ((type_of% @MEMBERED.sch_WMSeparation.{u}) ∧
    (type_of% @MEMBERED.sch_IMSeparation.{u})))) ∧ (((type_of% @MEMBERED.sch_NMSeparation.{u}) ∧
    ((type_of% @MEMBERED.elem_NAT_isNaturalMembered.{u}) ∧ (type_of% @MEMBERED.th37.{u}))) ∧
    (((type_of% @MEMBERED.empty_isAddClosed.{u}) ∧ (type_of% @MEMBERED.RAT_isAddClosed.{u})) ∧
    ((type_of% @MEMBERED.INT_isAddClosed.{u}) ∧
    (type_of% @MEMBERED.exists_nonempty_addClosed_naturalMembered.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @MEMBERED.def2.{u} (And.intro
    @MEMBERED.def3.{u} @MEMBERED.def4.{u})) (And.intro @MEMBERED.def5.{u} (And.intro
    @MEMBERED.def6.{u} @MEMBERED.naturalMembered_isIntegerMembered.{u}))) (And.intro (And.intro
    @MEMBERED.integerMembered_isRationalMembered.{u} (And.intro
    @MEMBERED.rationalMembered_isRealMembered.{u} @MEMBERED.ExtREAL_isExtRealMembered.{u}))
    (And.intro @MEMBERED.RAT_isRationalMembered.{u} (And.intro @MEMBERED.INT_isIntegerMembered.{u}
    @MEMBERED.exists_nonempty_naturalMembered.{u})))) (And.intro (And.intro (And.intro
    @MEMBERED.elem_complexMembered.{u} (And.intro @MEMBERED.elem_extRealMembered.{u}
    @MEMBERED.elem_realMembered.{u})) (And.intro @MEMBERED.elem_rationalMembered.{u} (And.intro
    @MEMBERED.elem_integerMembered.{u} @MEMBERED.elem_naturalMembered.{u}))) (And.intro (And.intro
    @MEMBERED.th7.{u} (And.intro @MEMBERED.th8.{u} @MEMBERED.th10.{u})) (And.intro (And.intro
    @MEMBERED.th11.{u} @MEMBERED.th12.{u}) (And.intro @MEMBERED.th13.{u} @MEMBERED.th14.{u})))))
    (And.intro (And.intro (And.intro (And.intro @MEMBERED.th15.{u} (And.intro @MEMBERED.th16.{u}
    @MEMBERED.th17.{u})) (And.intro @MEMBERED.th18.{u} (And.intro
    @MEMBERED.empty_isNaturalMembered.{u} @MEMBERED.singleton_isComplexMembered.{u}))) (And.intro
    (And.intro @MEMBERED.singleton_isExtRealMembered.{u} (And.intro
    @MEMBERED.singleton_isRealMembered.{u} @MEMBERED.singleton_isRationalMembered.{u})) (And.intro
    (And.intro @MEMBERED.singleton_isIntegerMembered.{u} @MEMBERED.singleton_isNaturalMembered.{u})
    (And.intro @MEMBERED.upair_isComplexMembered.{u} @MEMBERED.upair_isExtRealMembered.{u}))))
    (And.intro (And.intro (And.intro @MEMBERED.upair_isRealMembered.{u} (And.intro
    @MEMBERED.upair_isRationalMembered.{u} @MEMBERED.upair_isIntegerMembered.{u})) (And.intro
    @MEMBERED.upair_isNaturalMembered.{u} (And.intro @MEMBERED.enum3_isComplexMembered.{u}
    @MEMBERED.enum3_isExtRealMembered.{u}))) (And.intro (And.intro
    @MEMBERED.enum3_isRealMembered.{u} (And.intro @MEMBERED.enum3_isRationalMembered.{u}
    @MEMBERED.enum3_isIntegerMembered.{u})) (And.intro (And.intro
    @MEMBERED.enum3_isNaturalMembered.{u} @MEMBERED.inter_isComplexMembered.{u}) (And.intro
    @MEMBERED.inter_isExtRealMembered.{u} @MEMBERED.inter_isRealMembered.{u})))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro @MEMBERED.inter_isRationalMembered.{u} (And.intro
    @MEMBERED.inter_isIntegerMembered.{u} @MEMBERED.inter_isNaturalMembered.{u})) (And.intro
    @MEMBERED.symDiff_isComplexMembered.{u} (And.intro @MEMBERED.symDiff_isExtRealMembered.{u}
    @MEMBERED.symDiff_isRealMembered.{u}))) (And.intro (And.intro
    @MEMBERED.symDiff_isRationalMembered.{u} (And.intro @MEMBERED.symDiff_isIntegerMembered.{u}
    @MEMBERED.symDiff_isNaturalMembered.{u})) (And.intro @MEMBERED.def7.{u} (And.intro
    @MEMBERED.def8.{u} @MEMBERED.def9.{u})))) (And.intro (And.intro (And.intro @MEMBERED.def10.{u}
    (And.intro @MEMBERED.def11.{u} @MEMBERED.def12.{u})) (And.intro @MEMBERED.eq_iff_complex.{u}
    (And.intro @MEMBERED.eq_iff_extReal.{u} @MEMBERED.eq_iff_real.{u}))) (And.intro (And.intro
    @MEMBERED.eq_iff_rational.{u} (And.intro @MEMBERED.eq_iff_integer.{u}
    @MEMBERED.eq_iff_natural.{u})) (And.intro (And.intro @MEMBERED.meets_iff_complex.{u}
    @MEMBERED.meets_iff_extReal.{u}) (And.intro @MEMBERED.meets_iff_real.{u}
    @MEMBERED.meets_iff_rational.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @MEMBERED.meets_iff_integer.{u} (And.intro @MEMBERED.meets_iff_natural.{u} @MEMBERED.th25.{u}))
    (And.intro @MEMBERED.th26.{u} (And.intro @MEMBERED.th27.{u} @MEMBERED.th28.{u}))) (And.intro
    (And.intro @MEMBERED.th29.{u} (And.intro @MEMBERED.th30.{u} @MEMBERED.th31.{u})) (And.intro
    (And.intro @MEMBERED.th32.{u} @MEMBERED.th33.{u}) (And.intro @MEMBERED.th34.{u}
    @MEMBERED.th35.{u})))) (And.intro (And.intro (And.intro @MEMBERED.th36.{u} (And.intro
    @MEMBERED.sch_CMSeparation.{u} @MEMBERED.sch_EMSeparation.{u})) (And.intro
    @MEMBERED.sch_RMSeparation.{u} (And.intro @MEMBERED.sch_WMSeparation.{u}
    @MEMBERED.sch_IMSeparation.{u}))) (And.intro (And.intro @MEMBERED.sch_NMSeparation.{u}
    (And.intro @MEMBERED.elem_NAT_isNaturalMembered.{u} @MEMBERED.th37.{u})) (And.intro (And.intro
    @MEMBERED.empty_isAddClosed.{u} @MEMBERED.RAT_isAddClosed.{u}) (And.intro
    @MEMBERED.INT_isAddClosed.{u} @MEMBERED.exists_nonempty_addClosed_naturalMembered.{u})))))))

/-- Conjunction of the 70 frontier theorems of VALUED_0. -/
theorem article_VALUED_0 : (((((((type_of% @VALUED_0.empty_isNaturalValued.{u}) ∧
    (type_of% @VALUED_0.rng_isComplexMembered.{u})) ∧
    ((type_of% @VALUED_0.rng_isExtRealMembered.{u}) ∧ (type_of% @VALUED_0.rng_isRealMembered.{u})))
    ∧ (((type_of% @VALUED_0.rng_isRationalMembered.{u}) ∧
    (type_of% @VALUED_0.rng_isIntegerMembered.{u})) ∧
    ((type_of% @VALUED_0.rng_isNaturalMembered.{u}) ∧
    (type_of% @VALUED_0.union2_isComplexValued.{u})))) ∧
    ((((type_of% @VALUED_0.union2_isExtRealValued.{u}) ∧
    (type_of% @VALUED_0.union2_isRealValued.{u})) ∧ ((type_of% @VALUED_0.union2_isRatValued.{u}) ∧
    (type_of% @VALUED_0.union2_isIntValued.{u}))) ∧
    (((type_of% @VALUED_0.union2_isNaturalValued.{u}) ∧
    (type_of% @VALUED_0.inter_isComplexValued.{u})) ∧
    ((type_of% @VALUED_0.sdiff_isComplexValued.{u}) ∧
    ((type_of% @VALUED_0.inter_isExtRealValued.{u}) ∧
    (type_of% @VALUED_0.sdiff_isExtRealValued.{u})))))) ∧
    (((((type_of% @VALUED_0.inter_isRealValued.{u}) ∧ (type_of% @VALUED_0.sdiff_isRealValued.{u})) ∧
    ((type_of% @VALUED_0.inter_isRatValued.{u}) ∧ (type_of% @VALUED_0.sdiff_isRatValued.{u}))) ∧
    (((type_of% @VALUED_0.inter_isIntValued.{u}) ∧ (type_of% @VALUED_0.sdiff_isIntValued.{u})) ∧
    ((type_of% @VALUED_0.inter_isNaturalValued.{u}) ∧
    ((type_of% @VALUED_0.sdiff_isNaturalValued.{u}) ∧
    (type_of% @VALUED_0.comp_isComplexValued.{u}))))) ∧
    ((((type_of% @VALUED_0.comp_isExtRealValued.{u}) ∧ (type_of% @VALUED_0.comp_isRealValued.{u})) ∧
    ((type_of% @VALUED_0.comp_isRatValued.{u}) ∧ (type_of% @VALUED_0.comp_isIntValued.{u}))) ∧
    (((type_of% @VALUED_0.comp_isNaturalValued.{u}) ∧ (type_of% @VALUED_0.id_isComplexValued.{u})) ∧
    ((type_of% @VALUED_0.id_isExtRealValued.{u}) ∧ ((type_of% @VALUED_0.id_isRealValued.{u}) ∧
    (type_of% @VALUED_0.id_isRatValued.{u}))))))) ∧ ((((((type_of% @VALUED_0.id_isIntValued.{u}) ∧
    (type_of% @VALUED_0.id_isNaturalValued.{u})) ∧ ((type_of% @VALUED_0.th8.{u}) ∧
    (type_of% @VALUED_0.th10.{u}))) ∧ (((type_of% @VALUED_0.th11.{u}) ∧
    (type_of% @VALUED_0.th12.{u})) ∧ ((type_of% @VALUED_0.th13.{u}) ∧
    (type_of% @VALUED_0.th14.{u})))) ∧ ((((type_of% @VALUED_0.th15.{u}) ∧
    (type_of% @VALUED_0.th16.{u})) ∧ ((type_of% @VALUED_0.th17.{u}) ∧
    (type_of% @VALUED_0.th18.{u}))) ∧ (((type_of% @VALUED_0.def14.{u}) ∧
    (type_of% @VALUED_0.def15.{u})) ∧ ((type_of% @VALUED_0.def16.{u}) ∧
    ((type_of% @VALUED_0.def17.{u}) ∧ (type_of% @VALUED_0.th19.{u})))))) ∧
    (((((type_of% @VALUED_0.th20.{u}) ∧ (type_of% @VALUED_0.subsequence_constant.{u})) ∧
    ((type_of% @VALUED_0.th22.{u}) ∧ (type_of% @VALUED_0.constant_seq_iff.{u}))) ∧
    (((type_of% @VALUED_0.th23.{u}) ∧ (type_of% @VALUED_0.th25.{u})) ∧
    ((type_of% @VALUED_0.th26.{u}) ∧ ((type_of% @VALUED_0.th28.{u}) ∧
    (type_of% @VALUED_0.th29.{u}))))) ∧ ((((type_of% @VALUED_0.th30.{u}) ∧
    (type_of% @VALUED_0.th31.{u})) ∧ ((type_of% @VALUED_0.def18.{u}) ∧
    (type_of% @VALUED_0.Xvalued_COMPLEX_isComplexValued.{u}))) ∧
    (((type_of% @VALUED_0.Xvalued_ExtREAL_isExtRealValued.{u}) ∧
    (type_of% @VALUED_0.Xvalued_REAL_isRealValued.{u})) ∧
    ((type_of% @VALUED_0.Xvalued_NAT_isNaturalValued.{u}) ∧ ((type_of% @VALUED_0.th32.{u}) ∧
    (type_of% @VALUED_0.exists_naturalValued_manySortedSet.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    @VALUED_0.empty_isNaturalValued.{u} @VALUED_0.rng_isComplexMembered.{u}) (And.intro
    @VALUED_0.rng_isExtRealMembered.{u} @VALUED_0.rng_isRealMembered.{u})) (And.intro (And.intro
    @VALUED_0.rng_isRationalMembered.{u} @VALUED_0.rng_isIntegerMembered.{u}) (And.intro
    @VALUED_0.rng_isNaturalMembered.{u} @VALUED_0.union2_isComplexValued.{u}))) (And.intro
    (And.intro (And.intro @VALUED_0.union2_isExtRealValued.{u} @VALUED_0.union2_isRealValued.{u})
    (And.intro @VALUED_0.union2_isRatValued.{u} @VALUED_0.union2_isIntValued.{u})) (And.intro
    (And.intro @VALUED_0.union2_isNaturalValued.{u} @VALUED_0.inter_isComplexValued.{u}) (And.intro
    @VALUED_0.sdiff_isComplexValued.{u} (And.intro @VALUED_0.inter_isExtRealValued.{u}
    @VALUED_0.sdiff_isExtRealValued.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @VALUED_0.inter_isRealValued.{u} @VALUED_0.sdiff_isRealValued.{u}) (And.intro
    @VALUED_0.inter_isRatValued.{u} @VALUED_0.sdiff_isRatValued.{u})) (And.intro (And.intro
    @VALUED_0.inter_isIntValued.{u} @VALUED_0.sdiff_isIntValued.{u}) (And.intro
    @VALUED_0.inter_isNaturalValued.{u} (And.intro @VALUED_0.sdiff_isNaturalValued.{u}
    @VALUED_0.comp_isComplexValued.{u})))) (And.intro (And.intro (And.intro
    @VALUED_0.comp_isExtRealValued.{u} @VALUED_0.comp_isRealValued.{u}) (And.intro
    @VALUED_0.comp_isRatValued.{u} @VALUED_0.comp_isIntValued.{u})) (And.intro (And.intro
    @VALUED_0.comp_isNaturalValued.{u} @VALUED_0.id_isComplexValued.{u}) (And.intro
    @VALUED_0.id_isExtRealValued.{u} (And.intro @VALUED_0.id_isRealValued.{u}
    @VALUED_0.id_isRatValued.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @VALUED_0.id_isIntValued.{u} @VALUED_0.id_isNaturalValued.{u}) (And.intro @VALUED_0.th8.{u}
    @VALUED_0.th10.{u})) (And.intro (And.intro @VALUED_0.th11.{u} @VALUED_0.th12.{u}) (And.intro
    @VALUED_0.th13.{u} @VALUED_0.th14.{u}))) (And.intro (And.intro (And.intro @VALUED_0.th15.{u}
    @VALUED_0.th16.{u}) (And.intro @VALUED_0.th17.{u} @VALUED_0.th18.{u})) (And.intro (And.intro
    @VALUED_0.def14.{u} @VALUED_0.def15.{u}) (And.intro @VALUED_0.def16.{u} (And.intro
    @VALUED_0.def17.{u} @VALUED_0.th19.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @VALUED_0.th20.{u} @VALUED_0.subsequence_constant.{u}) (And.intro @VALUED_0.th22.{u}
    @VALUED_0.constant_seq_iff.{u})) (And.intro (And.intro @VALUED_0.th23.{u} @VALUED_0.th25.{u})
    (And.intro @VALUED_0.th26.{u} (And.intro @VALUED_0.th28.{u} @VALUED_0.th29.{u})))) (And.intro
    (And.intro (And.intro @VALUED_0.th30.{u} @VALUED_0.th31.{u}) (And.intro @VALUED_0.def18.{u}
    @VALUED_0.Xvalued_COMPLEX_isComplexValued.{u})) (And.intro (And.intro
    @VALUED_0.Xvalued_ExtREAL_isExtRealValued.{u} @VALUED_0.Xvalued_REAL_isRealValued.{u})
    (And.intro @VALUED_0.Xvalued_NAT_isNaturalValued.{u} (And.intro @VALUED_0.th32.{u}
    @VALUED_0.exists_naturalValued_manySortedSet.{u})))))))

/-- Conjunction of the 41 frontier theorems of COMPLEX1. -/
theorem article_COMPLEX1 : ((((((type_of% @COMPLEX1.def1.{u}) ∧ (type_of% @COMPLEX1.th2.{u})) ∧
    ((type_of% @COMPLEX1.lm4.{u}) ∧ ((type_of% @COMPLEX1.lm5.{u}) ∧ (type_of% @COMPLEX1.lm7.{u}))))
    ∧ (((type_of% @COMPLEX1.lm11.{u}) ∧ (type_of% @COMPLEX1.lm12.{u})) ∧
    ((type_of% @COMPLEX1.lm13.{u}) ∧ ((type_of% @COMPLEX1.lm14.{u}) ∧
    (type_of% @COMPLEX1.th16.{u}))))) ∧ ((((type_of% @COMPLEX1.def7.{u}) ∧
    (type_of% @COMPLEX1.def8.{u})) ∧ ((type_of% @COMPLEX1.th21.{u}) ∧ ((type_of% @COMPLEX1.th22.{u})
    ∧ (type_of% @COMPLEX1.th23.{u})))) ∧ (((type_of% @COMPLEX1.def10.{u}) ∧
    (type_of% @COMPLEX1.th25.{u})) ∧ ((type_of% @COMPLEX1.th26.{u}) ∧
    ((type_of% @COMPLEX1.def11.{u}) ∧ (type_of% @COMPLEX1.th29.{u})))))) ∧
    (((((type_of% @COMPLEX1.th31.{u}) ∧ (type_of% @COMPLEX1.th38.{u})) ∧
    ((type_of% @COMPLEX1.th39.{u}) ∧ ((type_of% @COMPLEX1.th41.{u}) ∧
    (type_of% @COMPLEX1.th42.{u})))) ∧ (((type_of% @COMPLEX1.def12.{u}) ∧
    (type_of% @COMPLEX1.cabs_nonneg.{u})) ∧ ((type_of% @COMPLEX1.th50.{u}) ∧
    ((type_of% @COMPLEX1.th51.{u}) ∧ (type_of% @COMPLEX1.th55.{u}))))) ∧
    ((((type_of% @COMPLEX1.th61.{u}) ∧ (type_of% @COMPLEX1.th62.{u})) ∧
    ((type_of% @COMPLEX1.th63.{u}) ∧ ((type_of% @COMPLEX1.th64.{u}) ∧
    (type_of% @COMPLEX1.th68.{u})))) ∧ (((type_of% @COMPLEX1.th69.{u}) ∧
    ((type_of% @COMPLEX1.th72.{u}) ∧ (type_of% @COMPLEX1.th73.{u}))) ∧
    ((type_of% @COMPLEX1.th74.{u}) ∧ ((type_of% @COMPLEX1.th77.{u}) ∧
    (type_of% @COMPLEX1.th78.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @COMPLEX1.def1.{u} @COMPLEX1.th2.{u})
    (And.intro @COMPLEX1.lm4.{u} (And.intro @COMPLEX1.lm5.{u} @COMPLEX1.lm7.{u}))) (And.intro
    (And.intro @COMPLEX1.lm11.{u} @COMPLEX1.lm12.{u}) (And.intro @COMPLEX1.lm13.{u} (And.intro
    @COMPLEX1.lm14.{u} @COMPLEX1.th16.{u})))) (And.intro (And.intro (And.intro @COMPLEX1.def7.{u}
    @COMPLEX1.def8.{u}) (And.intro @COMPLEX1.th21.{u} (And.intro @COMPLEX1.th22.{u}
    @COMPLEX1.th23.{u}))) (And.intro (And.intro @COMPLEX1.def10.{u} @COMPLEX1.th25.{u}) (And.intro
    @COMPLEX1.th26.{u} (And.intro @COMPLEX1.def11.{u} @COMPLEX1.th29.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @COMPLEX1.th31.{u} @COMPLEX1.th38.{u}) (And.intro @COMPLEX1.th39.{u}
    (And.intro @COMPLEX1.th41.{u} @COMPLEX1.th42.{u}))) (And.intro (And.intro @COMPLEX1.def12.{u}
    @COMPLEX1.cabs_nonneg.{u}) (And.intro @COMPLEX1.th50.{u} (And.intro @COMPLEX1.th51.{u}
    @COMPLEX1.th55.{u})))) (And.intro (And.intro (And.intro @COMPLEX1.th61.{u} @COMPLEX1.th62.{u})
    (And.intro @COMPLEX1.th63.{u} (And.intro @COMPLEX1.th64.{u} @COMPLEX1.th68.{u}))) (And.intro
    (And.intro @COMPLEX1.th69.{u} (And.intro @COMPLEX1.th72.{u} @COMPLEX1.th73.{u})) (And.intro
    @COMPLEX1.th74.{u} (And.intro @COMPLEX1.th77.{u} @COMPLEX1.th78.{u}))))))

/-- Conjunction of the 21 frontier theorems of ABSVALUE. -/
theorem article_ABSVALUE : (((((type_of% @ABSVALUE.th3.{u}) ∧ (type_of% @ABSVALUE.th6.{u})) ∧
    ((type_of% @ABSVALUE.th8.{u}) ∧ ((type_of% @ABSVALUE.th9.{u}) ∧ (type_of% @ABSVALUE.th10.{u}))))
    ∧ (((type_of% @ABSVALUE.th11.{u}) ∧ (type_of% @ABSVALUE.th12.{u})) ∧
    ((type_of% @ABSVALUE.th13.{u}) ∧ ((type_of% @ABSVALUE.def2.{u}) ∧
    (type_of% @ABSVALUE.sgn_mem_REAL.{u}))))) ∧ ((((type_of% @ABSVALUE.sgn_isInteger.{u}) ∧
    (type_of% @ABSVALUE.sgn_projective.{u})) ∧ ((type_of% @ABSVALUE.th14.{u}) ∧
    ((type_of% @ABSVALUE.th15.{u}) ∧ (type_of% @ABSVALUE.th17.{u})))) ∧
    (((type_of% @ABSVALUE.th23.{u}) ∧ ((type_of% @ABSVALUE.th24.{u}) ∧
    (type_of% @ABSVALUE.th25.{u}))) ∧ ((type_of% @ABSVALUE.th27.{u}) ∧
    ((type_of% @ABSVALUE.th29.{u}) ∧ (type_of% @ABSVALUE.th30.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ABSVALUE.th3.{u} @ABSVALUE.th6.{u}) (And.intro
    @ABSVALUE.th8.{u} (And.intro @ABSVALUE.th9.{u} @ABSVALUE.th10.{u}))) (And.intro (And.intro
    @ABSVALUE.th11.{u} @ABSVALUE.th12.{u}) (And.intro @ABSVALUE.th13.{u} (And.intro
    @ABSVALUE.def2.{u} @ABSVALUE.sgn_mem_REAL.{u})))) (And.intro (And.intro (And.intro
    @ABSVALUE.sgn_isInteger.{u} @ABSVALUE.sgn_projective.{u}) (And.intro @ABSVALUE.th14.{u}
    (And.intro @ABSVALUE.th15.{u} @ABSVALUE.th17.{u}))) (And.intro (And.intro @ABSVALUE.th23.{u}
    (And.intro @ABSVALUE.th24.{u} @ABSVALUE.th25.{u})) (And.intro @ABSVALUE.th27.{u} (And.intro
    @ABSVALUE.th29.{u} @ABSVALUE.th30.{u})))))

/-- Conjunction of the 17 frontier theorems of INT_2. -/
theorem article_INT_2 : (((((type_of% @INT_2.neg_pos_not_natural.{u}) ∧ (type_of% @INT_2.th7.{u})) ∧
    ((type_of% @INT_2.th8.{u}) ∧ (type_of% @INT_2.th14.{u}))) ∧ (((type_of% @INT_2.th15.{u}) ∧
    (type_of% @INT_2.th18.{u})) ∧ ((type_of% @INT_2.th19.{u}) ∧ (type_of% @INT_2.th22.{u})))) ∧
    ((((type_of% @INT_2.are_relative_prime_symm.{u}) ∧ (type_of% @INT_2.th24.{u})) ∧
    ((type_of% @INT_2.def4.{u}) ∧ (type_of% @INT_2.th29.{u}))) ∧
    (((type_of% @INT_2.exists_prime.{u}) ∧ (type_of% @INT_2.exists_nonzero_nonprime.{u})) ∧
    ((type_of% @INT_2.th30.{u}) ∧ ((type_of% @INT_2.th32.{u}) ∧ (type_of% @INT_2.th33.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @INT_2.neg_pos_not_natural.{u} @INT_2.th7.{u})
    (And.intro @INT_2.th8.{u} @INT_2.th14.{u})) (And.intro (And.intro @INT_2.th15.{u}
    @INT_2.th18.{u}) (And.intro @INT_2.th19.{u} @INT_2.th22.{u}))) (And.intro (And.intro (And.intro
    @INT_2.are_relative_prime_symm.{u} @INT_2.th24.{u}) (And.intro @INT_2.def4.{u} @INT_2.th29.{u}))
    (And.intro (And.intro @INT_2.exists_prime.{u} @INT_2.exists_nonzero_nonprime.{u}) (And.intro
    @INT_2.th30.{u} (And.intro @INT_2.th32.{u} @INT_2.th33.{u})))))

/-- Conjunction of the 43 frontier theorems of NAT_D. -/
theorem article_NAT_D : ((((((type_of% @NAT_D.th4.{u}) ∧ (type_of% @NAT_D.th6.{u})) ∧
    ((type_of% @NAT_D.th10.{u}) ∧ ((type_of% @NAT_D.th11.{u}) ∧ (type_of% @NAT_D.lcm_mem_NAT.{u}))))
    ∧ (((type_of% @NAT_D.th14.{u}) ∧ (type_of% @NAT_D.th15.{u})) ∧ ((type_of% @NAT_D.th20.{u}) ∧
    ((type_of% @NAT_D.th23.{u}) ∧ (type_of% @NAT_D.th26.{u}))))) ∧
    ((((type_of% @NAT_D.sch_Euklides.{u}) ∧ (type_of% @NAT_D.sch_INDI.{u})) ∧
    ((type_of% @NAT_D.th29.{u}) ∧ ((type_of% @NAT_D.th31.{u}) ∧ (type_of% @NAT_D.th32.{u})))) ∧
    (((type_of% @NAT_D.th33.{u}) ∧ ((type_of% @NAT_D.subPlus_mem_NAT.{u}) ∧
    (type_of% @NAT_D.th36.{u}))) ∧ ((type_of% @NAT_D.th38.{u}) ∧ ((type_of% @NAT_D.th40.{u}) ∧
    (type_of% @NAT_D.th41.{u})))))) ∧ (((((type_of% @NAT_D.th43.{u}) ∧ (type_of% @NAT_D.th44.{u})) ∧
    ((type_of% @NAT_D.th45.{u}) ∧ ((type_of% @NAT_D.th47.{u}) ∧ (type_of% @NAT_D.th48.{u})))) ∧
    (((type_of% @NAT_D.th49.{u}) ∧ ((type_of% @NAT_D.th50.{u}) ∧ (type_of% @NAT_D.th51.{u}))) ∧
    ((type_of% @NAT_D.th52.{u}) ∧ ((type_of% @NAT_D.th53.{u}) ∧ (type_of% @NAT_D.th54.{u}))))) ∧
    ((((type_of% @NAT_D.th55.{u}) ∧ (type_of% @NAT_D.th57.{u})) ∧ ((type_of% @NAT_D.th58.{u}) ∧
    ((type_of% @NAT_D.th59.{u}) ∧ (type_of% @NAT_D.th60.{u})))) ∧ (((type_of% @NAT_D.th65.{u}) ∧
    ((type_of% @NAT_D.th66.{u}) ∧ (type_of% @NAT_D.th67.{u}))) ∧ ((type_of% @NAT_D.th68.{u}) ∧
    ((type_of% @NAT_D.th69.{u}) ∧ (type_of% @NAT_D.th70.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @NAT_D.th4.{u} @NAT_D.th6.{u}) (And.intro
    @NAT_D.th10.{u} (And.intro @NAT_D.th11.{u} @NAT_D.lcm_mem_NAT.{u}))) (And.intro (And.intro
    @NAT_D.th14.{u} @NAT_D.th15.{u}) (And.intro @NAT_D.th20.{u} (And.intro @NAT_D.th23.{u}
    @NAT_D.th26.{u})))) (And.intro (And.intro (And.intro @NAT_D.sch_Euklides.{u}
    @NAT_D.sch_INDI.{u}) (And.intro @NAT_D.th29.{u} (And.intro @NAT_D.th31.{u} @NAT_D.th32.{u})))
    (And.intro (And.intro @NAT_D.th33.{u} (And.intro @NAT_D.subPlus_mem_NAT.{u} @NAT_D.th36.{u}))
    (And.intro @NAT_D.th38.{u} (And.intro @NAT_D.th40.{u} @NAT_D.th41.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @NAT_D.th43.{u} @NAT_D.th44.{u}) (And.intro @NAT_D.th45.{u} (And.intro
    @NAT_D.th47.{u} @NAT_D.th48.{u}))) (And.intro (And.intro @NAT_D.th49.{u} (And.intro
    @NAT_D.th50.{u} @NAT_D.th51.{u})) (And.intro @NAT_D.th52.{u} (And.intro @NAT_D.th53.{u}
    @NAT_D.th54.{u})))) (And.intro (And.intro (And.intro @NAT_D.th55.{u} @NAT_D.th57.{u}) (And.intro
    @NAT_D.th58.{u} (And.intro @NAT_D.th59.{u} @NAT_D.th60.{u}))) (And.intro (And.intro
    @NAT_D.th65.{u} (And.intro @NAT_D.th66.{u} @NAT_D.th67.{u})) (And.intro @NAT_D.th68.{u}
    (And.intro @NAT_D.th69.{u} @NAT_D.th70.{u}))))))

/-- Conjunction of the 79 frontier theorems of BINOP_2. -/
theorem article_BINOP_2 : (((((((type_of% @BINOP_2.elem_RAT_isRational.{u}) ∧
    (type_of% @BINOP_2.sch_FuncDefUniq.{u})) ∧ ((type_of% @BINOP_2.sch_BinOpDefuniq.{u}) ∧
    (type_of% @BINOP_2.sch_CFuncDefUniq.{u}))) ∧ (((type_of% @BINOP_2.sch_RFuncDefUniq.{u}) ∧
    (type_of% @BINOP_2.sch_WFuncDefUniq.{u})) ∧ ((type_of% @BINOP_2.sch_IFuncDefUniq.{u}) ∧
    ((type_of% @BINOP_2.sch_NFuncDefUniq.{u}) ∧ (type_of% @BINOP_2.sch_CBinOpDefuniq.{u}))))) ∧
    ((((type_of% @BINOP_2.sch_RBinOpDefuniq.{u}) ∧ (type_of% @BINOP_2.sch_WBinOpDefuniq.{u})) ∧
    ((type_of% @BINOP_2.sch_IBinOpDefuniq.{u}) ∧ ((type_of% @BINOP_2.sch_NBinOpDefuniq.{u}) ∧
    (type_of% @BINOP_2.sch_NLambdaD.{u})))) ∧ (((type_of% @BINOP_2.neg_isComplex_elem.{u}) ∧
    (type_of% @BINOP_2.inv_isComplex_elem.{u})) ∧ ((type_of% @BINOP_2.add_isComplex_elem.{u}) ∧
    ((type_of% @BINOP_2.sub_isComplex_elem.{u}) ∧ (type_of% @BINOP_2.mul_isComplex_elem.{u})))))) ∧
    (((((type_of% @BINOP_2.div_isComplex_elem.{u}) ∧ (type_of% @BINOP_2.neg_isReal_elem.{u})) ∧
    ((type_of% @BINOP_2.inv_isReal_elem.{u}) ∧ ((type_of% @BINOP_2.add_isReal_elem.{u}) ∧
    (type_of% @BINOP_2.sub_isReal_elem.{u})))) ∧ (((type_of% @BINOP_2.mul_isReal_elem.{u}) ∧
    (type_of% @BINOP_2.div_isReal_elem.{u})) ∧ ((type_of% @BINOP_2.neg_isRat_elem.{u}) ∧
    ((type_of% @BINOP_2.inv_isRat_elem.{u}) ∧ (type_of% @BINOP_2.add_isRat_elem.{u}))))) ∧
    ((((type_of% @BINOP_2.sub_isRat_elem.{u}) ∧ (type_of% @BINOP_2.mul_isRat_elem.{u})) ∧
    ((type_of% @BINOP_2.div_isRat_elem.{u}) ∧ ((type_of% @BINOP_2.neg_isInt_elem.{u}) ∧
    (type_of% @BINOP_2.add_isInt_elem.{u})))) ∧ (((type_of% @BINOP_2.sub_isInt_elem.{u}) ∧
    (type_of% @BINOP_2.mul_isInt_elem.{u})) ∧ ((type_of% @BINOP_2.add_isNat_elem.{u}) ∧
    ((type_of% @BINOP_2.mul_isNat_elem.{u}) ∧ (type_of% @BINOP_2.invcomplex_isUnOp.{u}))))))) ∧
    ((((((type_of% @BINOP_2.def2.{u}) ∧ (type_of% @BINOP_2.divcomplex_isBinOp.{u})) ∧
    ((type_of% @BINOP_2.def6.{u}) ∧ ((type_of% @BINOP_2.invreal_isUnOp.{u}) ∧
    (type_of% @BINOP_2.def8.{u})))) ∧ (((type_of% @BINOP_2.divreal_isBinOp.{u}) ∧
    (type_of% @BINOP_2.def12.{u})) ∧ ((type_of% @BINOP_2.comprat_isUnOp.{u}) ∧
    ((type_of% @BINOP_2.def13.{u}) ∧ (type_of% @BINOP_2.invrat_isUnOp.{u}))))) ∧
    ((((type_of% @BINOP_2.def14.{u}) ∧ (type_of% @BINOP_2.addrat_isBinOp.{u})) ∧
    ((type_of% @BINOP_2.diffrat_isBinOp.{u}) ∧ ((type_of% @BINOP_2.def16.{u}) ∧
    (type_of% @BINOP_2.multrat_isBinOp.{u})))) ∧ (((type_of% @BINOP_2.divrat_isBinOp.{u}) ∧
    (type_of% @BINOP_2.def18.{u})) ∧ ((type_of% @BINOP_2.compint_isUnOp.{u}) ∧
    ((type_of% @BINOP_2.def19.{u}) ∧ (type_of% @BINOP_2.diffint_isBinOp.{u})))))) ∧
    (((((type_of% @BINOP_2.def21.{u}) ∧ (type_of% @BINOP_2.multint_isBinOp.{u})) ∧
    ((type_of% @BINOP_2.addcomplex_isCommutative.{u}) ∧
    ((type_of% @BINOP_2.addrat_isCommutative.{u}) ∧ (type_of% @BINOP_2.addrat_isAssociative.{u}))))
    ∧ (((type_of% @BINOP_2.multrat_isCommutative.{u}) ∧
    (type_of% @BINOP_2.multrat_isAssociative.{u})) ∧ ((type_of% @BINOP_2.addint_isCommutative.{u}) ∧
    ((type_of% @BINOP_2.addint_isAssociative.{u}) ∧
    (type_of% @BINOP_2.multint_isCommutative.{u}))))) ∧
    ((((type_of% @BINOP_2.multint_isAssociative.{u}) ∧ (type_of% @BINOP_2.addnat_isCommutative.{u}))
    ∧ ((type_of% @BINOP_2.addnat_isAssociative.{u}) ∧ ((type_of% @BINOP_2.multnat_isCommutative.{u})
    ∧ (type_of% @BINOP_2.multnat_isAssociative.{u})))) ∧ (((type_of% @BINOP_2.th3.{u}) ∧
    (type_of% @BINOP_2.th5.{u})) ∧ ((type_of% @BINOP_2.th8.{u}) ∧ ((type_of% @BINOP_2.th9.{u}) ∧
    (type_of% @BINOP_2.th10.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @BINOP_2.elem_RAT_isRational.{u}
    @BINOP_2.sch_FuncDefUniq.{u}) (And.intro @BINOP_2.sch_BinOpDefuniq.{u}
    @BINOP_2.sch_CFuncDefUniq.{u})) (And.intro (And.intro @BINOP_2.sch_RFuncDefUniq.{u}
    @BINOP_2.sch_WFuncDefUniq.{u}) (And.intro @BINOP_2.sch_IFuncDefUniq.{u} (And.intro
    @BINOP_2.sch_NFuncDefUniq.{u} @BINOP_2.sch_CBinOpDefuniq.{u})))) (And.intro (And.intro
    (And.intro @BINOP_2.sch_RBinOpDefuniq.{u} @BINOP_2.sch_WBinOpDefuniq.{u}) (And.intro
    @BINOP_2.sch_IBinOpDefuniq.{u} (And.intro @BINOP_2.sch_NBinOpDefuniq.{u}
    @BINOP_2.sch_NLambdaD.{u}))) (And.intro (And.intro @BINOP_2.neg_isComplex_elem.{u}
    @BINOP_2.inv_isComplex_elem.{u}) (And.intro @BINOP_2.add_isComplex_elem.{u} (And.intro
    @BINOP_2.sub_isComplex_elem.{u} @BINOP_2.mul_isComplex_elem.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @BINOP_2.div_isComplex_elem.{u} @BINOP_2.neg_isReal_elem.{u}) (And.intro
    @BINOP_2.inv_isReal_elem.{u} (And.intro @BINOP_2.add_isReal_elem.{u}
    @BINOP_2.sub_isReal_elem.{u}))) (And.intro (And.intro @BINOP_2.mul_isReal_elem.{u}
    @BINOP_2.div_isReal_elem.{u}) (And.intro @BINOP_2.neg_isRat_elem.{u} (And.intro
    @BINOP_2.inv_isRat_elem.{u} @BINOP_2.add_isRat_elem.{u})))) (And.intro (And.intro (And.intro
    @BINOP_2.sub_isRat_elem.{u} @BINOP_2.mul_isRat_elem.{u}) (And.intro @BINOP_2.div_isRat_elem.{u}
    (And.intro @BINOP_2.neg_isInt_elem.{u} @BINOP_2.add_isInt_elem.{u}))) (And.intro (And.intro
    @BINOP_2.sub_isInt_elem.{u} @BINOP_2.mul_isInt_elem.{u}) (And.intro @BINOP_2.add_isNat_elem.{u}
    (And.intro @BINOP_2.mul_isNat_elem.{u} @BINOP_2.invcomplex_isUnOp.{u})))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro @BINOP_2.def2.{u} @BINOP_2.divcomplex_isBinOp.{u})
    (And.intro @BINOP_2.def6.{u} (And.intro @BINOP_2.invreal_isUnOp.{u} @BINOP_2.def8.{u})))
    (And.intro (And.intro @BINOP_2.divreal_isBinOp.{u} @BINOP_2.def12.{u}) (And.intro
    @BINOP_2.comprat_isUnOp.{u} (And.intro @BINOP_2.def13.{u} @BINOP_2.invrat_isUnOp.{u}))))
    (And.intro (And.intro (And.intro @BINOP_2.def14.{u} @BINOP_2.addrat_isBinOp.{u}) (And.intro
    @BINOP_2.diffrat_isBinOp.{u} (And.intro @BINOP_2.def16.{u} @BINOP_2.multrat_isBinOp.{u})))
    (And.intro (And.intro @BINOP_2.divrat_isBinOp.{u} @BINOP_2.def18.{u}) (And.intro
    @BINOP_2.compint_isUnOp.{u} (And.intro @BINOP_2.def19.{u} @BINOP_2.diffint_isBinOp.{u})))))
    (And.intro (And.intro (And.intro (And.intro @BINOP_2.def21.{u} @BINOP_2.multint_isBinOp.{u})
    (And.intro @BINOP_2.addcomplex_isCommutative.{u} (And.intro @BINOP_2.addrat_isCommutative.{u}
    @BINOP_2.addrat_isAssociative.{u}))) (And.intro (And.intro @BINOP_2.multrat_isCommutative.{u}
    @BINOP_2.multrat_isAssociative.{u}) (And.intro @BINOP_2.addint_isCommutative.{u} (And.intro
    @BINOP_2.addint_isAssociative.{u} @BINOP_2.multint_isCommutative.{u})))) (And.intro (And.intro
    (And.intro @BINOP_2.multint_isAssociative.{u} @BINOP_2.addnat_isCommutative.{u}) (And.intro
    @BINOP_2.addnat_isAssociative.{u} (And.intro @BINOP_2.multnat_isCommutative.{u}
    @BINOP_2.multnat_isAssociative.{u}))) (And.intro (And.intro @BINOP_2.th3.{u} @BINOP_2.th5.{u})
    (And.intro @BINOP_2.th8.{u} (And.intro @BINOP_2.th9.{u} @BINOP_2.th10.{u})))))))

/-- Conjunction of the 271 frontier theorems of XXREAL_1. -/
theorem article_XXREAL_1 : (((((((((type_of% @XXREAL_1.def1.{u}) ∧ (type_of% @XXREAL_1.def2.{u})) ∧
    ((type_of% @XXREAL_1.def3.{u}) ∧ (type_of% @XXREAL_1.th10.{u}))) ∧
    (((type_of% @XXREAL_1.th11.{u}) ∧ (type_of% @XXREAL_1.closedInt_self_nonempty.{u})) ∧
    ((type_of% @XXREAL_1.halfOpenR_self_empty.{u}) ∧
    (type_of% @XXREAL_1.halfOpenL_self_empty.{u})))) ∧
    ((((type_of% @XXREAL_1.openInt_self_empty.{u}) ∧ (type_of% @XXREAL_1.th30.{u})) ∧
    ((type_of% @XXREAL_1.th31.{u}) ∧ (type_of% @XXREAL_1.th32.{u}))) ∧
    (((type_of% @XXREAL_1.th66.{u}) ∧ (type_of% @XXREAL_1.th67.{u})) ∧
    ((type_of% @XXREAL_1.th68.{u}) ∧ (type_of% @XXREAL_1.th69.{u}))))) ∧
    (((((type_of% @XXREAL_1.th73.{u}) ∧ (type_of% @XXREAL_1.th76.{u})) ∧
    ((type_of% @XXREAL_1.th77.{u}) ∧ (type_of% @XXREAL_1.th79.{u}))) ∧
    (((type_of% @XXREAL_1.th80.{u}) ∧ (type_of% @XXREAL_1.th81.{u})) ∧
    ((type_of% @XXREAL_1.th82.{u}) ∧ (type_of% @XXREAL_1.th83.{u})))) ∧
    ((((type_of% @XXREAL_1.th84.{u}) ∧ (type_of% @XXREAL_1.th85.{u})) ∧
    ((type_of% @XXREAL_1.th91.{u}) ∧ (type_of% @XXREAL_1.th92.{u}))) ∧
    (((type_of% @XXREAL_1.th93.{u}) ∧ (type_of% @XXREAL_1.th94.{u})) ∧
    ((type_of% @XXREAL_1.th95.{u}) ∧ ((type_of% @XXREAL_1.th96.{u}) ∧
    (type_of% @XXREAL_1.th97.{u}))))))) ∧ ((((((type_of% @XXREAL_1.th98.{u}) ∧
    (type_of% @XXREAL_1.th99.{u})) ∧ ((type_of% @XXREAL_1.th100.{u}) ∧
    (type_of% @XXREAL_1.th101.{u}))) ∧ (((type_of% @XXREAL_1.th102.{u}) ∧
    (type_of% @XXREAL_1.th103.{u})) ∧ ((type_of% @XXREAL_1.th104.{u}) ∧
    (type_of% @XXREAL_1.th105.{u})))) ∧ ((((type_of% @XXREAL_1.th106.{u}) ∧
    (type_of% @XXREAL_1.th107.{u})) ∧ ((type_of% @XXREAL_1.th108.{u}) ∧
    (type_of% @XXREAL_1.th109.{u}))) ∧ (((type_of% @XXREAL_1.th110.{u}) ∧
    (type_of% @XXREAL_1.th111.{u})) ∧ ((type_of% @XXREAL_1.th112.{u}) ∧
    ((type_of% @XXREAL_1.th113.{u}) ∧ (type_of% @XXREAL_1.th114.{u})))))) ∧
    (((((type_of% @XXREAL_1.th115.{u}) ∧ (type_of% @XXREAL_1.th116.{u})) ∧
    ((type_of% @XXREAL_1.th117.{u}) ∧ (type_of% @XXREAL_1.th118.{u}))) ∧
    (((type_of% @XXREAL_1.th119.{u}) ∧ (type_of% @XXREAL_1.th120.{u})) ∧
    ((type_of% @XXREAL_1.th121.{u}) ∧ (type_of% @XXREAL_1.th122.{u})))) ∧
    ((((type_of% @XXREAL_1.th123.{u}) ∧ (type_of% @XXREAL_1.th124.{u})) ∧
    ((type_of% @XXREAL_1.th125.{u}) ∧ (type_of% @XXREAL_1.th126.{u}))) ∧
    (((type_of% @XXREAL_1.th127.{u}) ∧ (type_of% @XXREAL_1.th133.{u})) ∧
    ((type_of% @XXREAL_1.th134.{u}) ∧ ((type_of% @XXREAL_1.th135.{u}) ∧
    (type_of% @XXREAL_1.th136.{u})))))))) ∧ (((((((type_of% @XXREAL_1.th137.{u}) ∧
    (type_of% @XXREAL_1.th138.{u})) ∧ ((type_of% @XXREAL_1.th139.{u}) ∧
    (type_of% @XXREAL_1.th140.{u}))) ∧ (((type_of% @XXREAL_1.th141.{u}) ∧
    (type_of% @XXREAL_1.th142.{u})) ∧ ((type_of% @XXREAL_1.th143.{u}) ∧
    (type_of% @XXREAL_1.th144.{u})))) ∧ ((((type_of% @XXREAL_1.th145.{u}) ∧
    (type_of% @XXREAL_1.th146.{u})) ∧ ((type_of% @XXREAL_1.th147.{u}) ∧
    (type_of% @XXREAL_1.th148.{u}))) ∧ (((type_of% @XXREAL_1.th149.{u}) ∧
    (type_of% @XXREAL_1.th151.{u})) ∧ ((type_of% @XXREAL_1.th153.{u}) ∧
    ((type_of% @XXREAL_1.th155.{u}) ∧ (type_of% @XXREAL_1.th157.{u})))))) ∧
    (((((type_of% @XXREAL_1.th158.{u}) ∧ (type_of% @XXREAL_1.th162.{u})) ∧
    ((type_of% @XXREAL_1.th164.{u}) ∧ (type_of% @XXREAL_1.th168.{u}))) ∧
    (((type_of% @XXREAL_1.th170.{u}) ∧ (type_of% @XXREAL_1.th174.{u})) ∧
    ((type_of% @XXREAL_1.th175.{u}) ∧ (type_of% @XXREAL_1.th178.{u})))) ∧
    ((((type_of% @XXREAL_1.th179.{u}) ∧ (type_of% @XXREAL_1.th180.{u})) ∧
    ((type_of% @XXREAL_1.th181.{u}) ∧ (type_of% @XXREAL_1.th198.{u}))) ∧
    (((type_of% @XXREAL_1.th199.{u}) ∧ (type_of% @XXREAL_1.th200.{u})) ∧
    ((type_of% @XXREAL_1.th201.{u}) ∧ ((type_of% @XXREAL_1.th202.{u}) ∧
    (type_of% @XXREAL_1.th203.{u}))))))) ∧ ((((((type_of% @XXREAL_1.th204.{u}) ∧
    (type_of% @XXREAL_1.th205.{u})) ∧ ((type_of% @XXREAL_1.th206.{u}) ∧
    (type_of% @XXREAL_1.th207.{u}))) ∧ (((type_of% @XXREAL_1.th208.{u}) ∧
    (type_of% @XXREAL_1.th209.{u})) ∧ ((type_of% @XXREAL_1.th210.{u}) ∧
    (type_of% @XXREAL_1.th211.{u})))) ∧ ((((type_of% @XXREAL_1.th212.{u}) ∧
    (type_of% @XXREAL_1.th213.{u})) ∧ ((type_of% @XXREAL_1.th214.{u}) ∧
    (type_of% @XXREAL_1.th215.{u}))) ∧ (((type_of% @XXREAL_1.th216.{u}) ∧
    (type_of% @XXREAL_1.th217.{u})) ∧ ((type_of% @XXREAL_1.th218.{u}) ∧
    ((type_of% @XXREAL_1.th219.{u}) ∧ (type_of% @XXREAL_1.th220.{u})))))) ∧
    (((((type_of% @XXREAL_1.th221.{u}) ∧ (type_of% @XXREAL_1.th222.{u})) ∧
    ((type_of% @XXREAL_1.th223.{u}) ∧ (type_of% @XXREAL_1.openInt_isRealMembered.{u}))) ∧
    (((type_of% @XXREAL_1.halfOpenR_isRealMembered.{u}) ∧
    (type_of% @XXREAL_1.halfOpenL_isRealMembered.{u})) ∧
    ((type_of% @XXREAL_1.closedInt_isRealMembered.{u}) ∧ (type_of% @XXREAL_1.th229.{u})))) ∧
    ((((type_of% @XXREAL_1.th230.{u}) ∧ (type_of% @XXREAL_1.th231.{u})) ∧
    ((type_of% @XXREAL_1.th232.{u}) ∧ (type_of% @XXREAL_1.th233.{u}))) ∧
    (((type_of% @XXREAL_1.th234.{u}) ∧ (type_of% @XXREAL_1.th235.{u})) ∧
    ((type_of% @XXREAL_1.th236.{u}) ∧ ((type_of% @XXREAL_1.th237.{u}) ∧
    (type_of% @XXREAL_1.th238.{u}))))))))) ∧ ((((((((type_of% @XXREAL_1.th239.{u}) ∧
    (type_of% @XXREAL_1.th240.{u})) ∧ ((type_of% @XXREAL_1.th241.{u}) ∧
    (type_of% @XXREAL_1.th242.{u}))) ∧ (((type_of% @XXREAL_1.th243.{u}) ∧
    (type_of% @XXREAL_1.th244.{u})) ∧ ((type_of% @XXREAL_1.th245.{u}) ∧
    (type_of% @XXREAL_1.th246.{u})))) ∧ ((((type_of% @XXREAL_1.th247.{u}) ∧
    (type_of% @XXREAL_1.th248.{u})) ∧ ((type_of% @XXREAL_1.th249.{u}) ∧
    (type_of% @XXREAL_1.th250.{u}))) ∧ (((type_of% @XXREAL_1.th251.{u}) ∧
    (type_of% @XXREAL_1.th252.{u})) ∧ ((type_of% @XXREAL_1.th253.{u}) ∧
    ((type_of% @XXREAL_1.th254.{u}) ∧ (type_of% @XXREAL_1.th255.{u})))))) ∧
    (((((type_of% @XXREAL_1.th256.{u}) ∧ (type_of% @XXREAL_1.th257.{u})) ∧
    ((type_of% @XXREAL_1.th258.{u}) ∧ (type_of% @XXREAL_1.th259.{u}))) ∧
    (((type_of% @XXREAL_1.th260.{u}) ∧ (type_of% @XXREAL_1.th261.{u})) ∧
    ((type_of% @XXREAL_1.th262.{u}) ∧ (type_of% @XXREAL_1.th263.{u})))) ∧
    ((((type_of% @XXREAL_1.th264.{u}) ∧ (type_of% @XXREAL_1.th265.{u})) ∧
    ((type_of% @XXREAL_1.th266.{u}) ∧ (type_of% @XXREAL_1.th267.{u}))) ∧
    (((type_of% @XXREAL_1.th268.{u}) ∧ (type_of% @XXREAL_1.th269.{u})) ∧
    ((type_of% @XXREAL_1.th270.{u}) ∧ ((type_of% @XXREAL_1.th271.{u}) ∧
    (type_of% @XXREAL_1.th272.{u}))))))) ∧ ((((((type_of% @XXREAL_1.th273.{u}) ∧
    (type_of% @XXREAL_1.th274.{u})) ∧ ((type_of% @XXREAL_1.th275.{u}) ∧
    (type_of% @XXREAL_1.th276.{u}))) ∧ (((type_of% @XXREAL_1.th279.{u}) ∧
    (type_of% @XXREAL_1.th280.{u})) ∧ ((type_of% @XXREAL_1.th281.{u}) ∧
    (type_of% @XXREAL_1.th282.{u})))) ∧ ((((type_of% @XXREAL_1.th283.{u}) ∧
    (type_of% @XXREAL_1.th284.{u})) ∧ ((type_of% @XXREAL_1.th285.{u}) ∧
    (type_of% @XXREAL_1.th286.{u}))) ∧ (((type_of% @XXREAL_1.th287.{u}) ∧
    (type_of% @XXREAL_1.th288.{u})) ∧ ((type_of% @XXREAL_1.th289.{u}) ∧
    ((type_of% @XXREAL_1.th290.{u}) ∧ (type_of% @XXREAL_1.th291.{u})))))) ∧
    (((((type_of% @XXREAL_1.th292.{u}) ∧ (type_of% @XXREAL_1.th293.{u})) ∧
    ((type_of% @XXREAL_1.th294.{u}) ∧ (type_of% @XXREAL_1.th295.{u}))) ∧
    (((type_of% @XXREAL_1.th296.{u}) ∧ (type_of% @XXREAL_1.th343.{u})) ∧
    ((type_of% @XXREAL_1.th344.{u}) ∧ (type_of% @XXREAL_1.th345.{u})))) ∧
    ((((type_of% @XXREAL_1.th346.{u}) ∧ (type_of% @XXREAL_1.th347.{u})) ∧
    ((type_of% @XXREAL_1.th348.{u}) ∧ (type_of% @XXREAL_1.th351.{u}))) ∧
    (((type_of% @XXREAL_1.th352.{u}) ∧ (type_of% @XXREAL_1.th353.{u})) ∧
    ((type_of% @XXREAL_1.th354.{u}) ∧ ((type_of% @XXREAL_1.th355.{u}) ∧
    (type_of% @XXREAL_1.th356.{u})))))))) ∧ (((((((type_of% @XXREAL_1.th357.{u}) ∧
    (type_of% @XXREAL_1.th358.{u})) ∧ ((type_of% @XXREAL_1.th359.{u}) ∧
    (type_of% @XXREAL_1.th360.{u}))) ∧ (((type_of% @XXREAL_1.th361.{u}) ∧
    (type_of% @XXREAL_1.th362.{u})) ∧ ((type_of% @XXREAL_1.th363.{u}) ∧
    (type_of% @XXREAL_1.th364.{u})))) ∧ ((((type_of% @XXREAL_1.th365.{u}) ∧
    (type_of% @XXREAL_1.th366.{u})) ∧ ((type_of% @XXREAL_1.th367.{u}) ∧
    (type_of% @XXREAL_1.th368.{u}))) ∧ (((type_of% @XXREAL_1.th369.{u}) ∧
    (type_of% @XXREAL_1.th370.{u})) ∧ ((type_of% @XXREAL_1.th371.{u}) ∧
    ((type_of% @XXREAL_1.th372.{u}) ∧ (type_of% @XXREAL_1.th373.{u})))))) ∧
    (((((type_of% @XXREAL_1.th374.{u}) ∧ (type_of% @XXREAL_1.th375.{u})) ∧
    ((type_of% @XXREAL_1.th376.{u}) ∧ (type_of% @XXREAL_1.th377.{u}))) ∧
    (((type_of% @XXREAL_1.th378.{u}) ∧ (type_of% @XXREAL_1.th379.{u})) ∧
    ((type_of% @XXREAL_1.th380.{u}) ∧ (type_of% @XXREAL_1.th381.{u})))) ∧
    ((((type_of% @XXREAL_1.th382.{u}) ∧ (type_of% @XXREAL_1.th383.{u})) ∧
    ((type_of% @XXREAL_1.th384.{u}) ∧ (type_of% @XXREAL_1.th385.{u}))) ∧
    (((type_of% @XXREAL_1.th386.{u}) ∧ (type_of% @XXREAL_1.th387.{u})) ∧
    ((type_of% @XXREAL_1.th388.{u}) ∧ ((type_of% @XXREAL_1.th389.{u}) ∧
    (type_of% @XXREAL_1.th390.{u}))))))) ∧ ((((((type_of% @XXREAL_1.th391.{u}) ∧
    (type_of% @XXREAL_1.th392.{u})) ∧ ((type_of% @XXREAL_1.th393.{u}) ∧
    (type_of% @XXREAL_1.th394.{u}))) ∧ (((type_of% @XXREAL_1.th395.{u}) ∧
    (type_of% @XXREAL_1.th396.{u})) ∧ ((type_of% @XXREAL_1.th397.{u}) ∧
    (type_of% @XXREAL_1.th398.{u})))) ∧ ((((type_of% @XXREAL_1.th399.{u}) ∧
    (type_of% @XXREAL_1.th400.{u})) ∧ ((type_of% @XXREAL_1.th405.{u}) ∧
    (type_of% @XXREAL_1.th406.{u}))) ∧ (((type_of% @XXREAL_1.th407.{u}) ∧
    (type_of% @XXREAL_1.th408.{u})) ∧ ((type_of% @XXREAL_1.th409.{u}) ∧
    ((type_of% @XXREAL_1.th410.{u}) ∧ (type_of% @XXREAL_1.th411.{u})))))) ∧
    (((((type_of% @XXREAL_1.th412.{u}) ∧ (type_of% @XXREAL_1.th413.{u})) ∧
    ((type_of% @XXREAL_1.th414.{u}) ∧ (type_of% @XXREAL_1.th415.{u}))) ∧
    (((type_of% @XXREAL_1.th416.{u}) ∧ (type_of% @XXREAL_1.th417.{u})) ∧
    ((type_of% @XXREAL_1.th418.{u}) ∧ (type_of% @XXREAL_1.th419.{u})))) ∧
    ((((type_of% @XXREAL_1.th420.{u}) ∧ (type_of% @XXREAL_1.th421.{u})) ∧
    ((type_of% @XXREAL_1.th422.{u}) ∧ (type_of% @XXREAL_1.th423.{u}))) ∧
    (((type_of% @XXREAL_1.th424.{u}) ∧ (type_of% @XXREAL_1.th425.{u})) ∧
    ((type_of% @XXREAL_1.th426.{u}) ∧ ((type_of% @XXREAL_1.th427.{u}) ∧
    (type_of% @XXREAL_1.th428.{u})))))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.def1.{u} @XXREAL_1.def2.{u}) (And.intro @XXREAL_1.def3.{u} @XXREAL_1.th10.{u}))
    (And.intro (And.intro @XXREAL_1.th11.{u} @XXREAL_1.closedInt_self_nonempty.{u}) (And.intro
    @XXREAL_1.halfOpenR_self_empty.{u} @XXREAL_1.halfOpenL_self_empty.{u}))) (And.intro (And.intro
    (And.intro @XXREAL_1.openInt_self_empty.{u} @XXREAL_1.th30.{u}) (And.intro @XXREAL_1.th31.{u}
    @XXREAL_1.th32.{u})) (And.intro (And.intro @XXREAL_1.th66.{u} @XXREAL_1.th67.{u}) (And.intro
    @XXREAL_1.th68.{u} @XXREAL_1.th69.{u})))) (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th73.{u} @XXREAL_1.th76.{u}) (And.intro @XXREAL_1.th77.{u} @XXREAL_1.th79.{u}))
    (And.intro (And.intro @XXREAL_1.th80.{u} @XXREAL_1.th81.{u}) (And.intro @XXREAL_1.th82.{u}
    @XXREAL_1.th83.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th84.{u} @XXREAL_1.th85.{u})
    (And.intro @XXREAL_1.th91.{u} @XXREAL_1.th92.{u})) (And.intro (And.intro @XXREAL_1.th93.{u}
    @XXREAL_1.th94.{u}) (And.intro @XXREAL_1.th95.{u} (And.intro @XXREAL_1.th96.{u}
    @XXREAL_1.th97.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th98.{u} @XXREAL_1.th99.{u}) (And.intro @XXREAL_1.th100.{u} @XXREAL_1.th101.{u}))
    (And.intro (And.intro @XXREAL_1.th102.{u} @XXREAL_1.th103.{u}) (And.intro @XXREAL_1.th104.{u}
    @XXREAL_1.th105.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th106.{u} @XXREAL_1.th107.{u})
    (And.intro @XXREAL_1.th108.{u} @XXREAL_1.th109.{u})) (And.intro (And.intro @XXREAL_1.th110.{u}
    @XXREAL_1.th111.{u}) (And.intro @XXREAL_1.th112.{u} (And.intro @XXREAL_1.th113.{u}
    @XXREAL_1.th114.{u}))))) (And.intro (And.intro (And.intro (And.intro @XXREAL_1.th115.{u}
    @XXREAL_1.th116.{u}) (And.intro @XXREAL_1.th117.{u} @XXREAL_1.th118.{u})) (And.intro (And.intro
    @XXREAL_1.th119.{u} @XXREAL_1.th120.{u}) (And.intro @XXREAL_1.th121.{u} @XXREAL_1.th122.{u})))
    (And.intro (And.intro (And.intro @XXREAL_1.th123.{u} @XXREAL_1.th124.{u}) (And.intro
    @XXREAL_1.th125.{u} @XXREAL_1.th126.{u})) (And.intro (And.intro @XXREAL_1.th127.{u}
    @XXREAL_1.th133.{u}) (And.intro @XXREAL_1.th134.{u} (And.intro @XXREAL_1.th135.{u}
    @XXREAL_1.th136.{u}))))))) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th137.{u} @XXREAL_1.th138.{u}) (And.intro @XXREAL_1.th139.{u} @XXREAL_1.th140.{u}))
    (And.intro (And.intro @XXREAL_1.th141.{u} @XXREAL_1.th142.{u}) (And.intro @XXREAL_1.th143.{u}
    @XXREAL_1.th144.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th145.{u} @XXREAL_1.th146.{u})
    (And.intro @XXREAL_1.th147.{u} @XXREAL_1.th148.{u})) (And.intro (And.intro @XXREAL_1.th149.{u}
    @XXREAL_1.th151.{u}) (And.intro @XXREAL_1.th153.{u} (And.intro @XXREAL_1.th155.{u}
    @XXREAL_1.th157.{u}))))) (And.intro (And.intro (And.intro (And.intro @XXREAL_1.th158.{u}
    @XXREAL_1.th162.{u}) (And.intro @XXREAL_1.th164.{u} @XXREAL_1.th168.{u})) (And.intro (And.intro
    @XXREAL_1.th170.{u} @XXREAL_1.th174.{u}) (And.intro @XXREAL_1.th175.{u} @XXREAL_1.th178.{u})))
    (And.intro (And.intro (And.intro @XXREAL_1.th179.{u} @XXREAL_1.th180.{u}) (And.intro
    @XXREAL_1.th181.{u} @XXREAL_1.th198.{u})) (And.intro (And.intro @XXREAL_1.th199.{u}
    @XXREAL_1.th200.{u}) (And.intro @XXREAL_1.th201.{u} (And.intro @XXREAL_1.th202.{u}
    @XXREAL_1.th203.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th204.{u} @XXREAL_1.th205.{u}) (And.intro @XXREAL_1.th206.{u} @XXREAL_1.th207.{u}))
    (And.intro (And.intro @XXREAL_1.th208.{u} @XXREAL_1.th209.{u}) (And.intro @XXREAL_1.th210.{u}
    @XXREAL_1.th211.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th212.{u} @XXREAL_1.th213.{u})
    (And.intro @XXREAL_1.th214.{u} @XXREAL_1.th215.{u})) (And.intro (And.intro @XXREAL_1.th216.{u}
    @XXREAL_1.th217.{u}) (And.intro @XXREAL_1.th218.{u} (And.intro @XXREAL_1.th219.{u}
    @XXREAL_1.th220.{u}))))) (And.intro (And.intro (And.intro (And.intro @XXREAL_1.th221.{u}
    @XXREAL_1.th222.{u}) (And.intro @XXREAL_1.th223.{u} @XXREAL_1.openInt_isRealMembered.{u}))
    (And.intro (And.intro @XXREAL_1.halfOpenR_isRealMembered.{u}
    @XXREAL_1.halfOpenL_isRealMembered.{u}) (And.intro @XXREAL_1.closedInt_isRealMembered.{u}
    @XXREAL_1.th229.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th230.{u} @XXREAL_1.th231.{u})
    (And.intro @XXREAL_1.th232.{u} @XXREAL_1.th233.{u})) (And.intro (And.intro @XXREAL_1.th234.{u}
    @XXREAL_1.th235.{u}) (And.intro @XXREAL_1.th236.{u} (And.intro @XXREAL_1.th237.{u}
    @XXREAL_1.th238.{u})))))))) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro @XXREAL_1.th239.{u} @XXREAL_1.th240.{u}) (And.intro @XXREAL_1.th241.{u}
    @XXREAL_1.th242.{u})) (And.intro (And.intro @XXREAL_1.th243.{u} @XXREAL_1.th244.{u}) (And.intro
    @XXREAL_1.th245.{u} @XXREAL_1.th246.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th247.{u}
    @XXREAL_1.th248.{u}) (And.intro @XXREAL_1.th249.{u} @XXREAL_1.th250.{u})) (And.intro (And.intro
    @XXREAL_1.th251.{u} @XXREAL_1.th252.{u}) (And.intro @XXREAL_1.th253.{u} (And.intro
    @XXREAL_1.th254.{u} @XXREAL_1.th255.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th256.{u} @XXREAL_1.th257.{u}) (And.intro @XXREAL_1.th258.{u} @XXREAL_1.th259.{u}))
    (And.intro (And.intro @XXREAL_1.th260.{u} @XXREAL_1.th261.{u}) (And.intro @XXREAL_1.th262.{u}
    @XXREAL_1.th263.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th264.{u} @XXREAL_1.th265.{u})
    (And.intro @XXREAL_1.th266.{u} @XXREAL_1.th267.{u})) (And.intro (And.intro @XXREAL_1.th268.{u}
    @XXREAL_1.th269.{u}) (And.intro @XXREAL_1.th270.{u} (And.intro @XXREAL_1.th271.{u}
    @XXREAL_1.th272.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th273.{u} @XXREAL_1.th274.{u}) (And.intro @XXREAL_1.th275.{u} @XXREAL_1.th276.{u}))
    (And.intro (And.intro @XXREAL_1.th279.{u} @XXREAL_1.th280.{u}) (And.intro @XXREAL_1.th281.{u}
    @XXREAL_1.th282.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th283.{u} @XXREAL_1.th284.{u})
    (And.intro @XXREAL_1.th285.{u} @XXREAL_1.th286.{u})) (And.intro (And.intro @XXREAL_1.th287.{u}
    @XXREAL_1.th288.{u}) (And.intro @XXREAL_1.th289.{u} (And.intro @XXREAL_1.th290.{u}
    @XXREAL_1.th291.{u}))))) (And.intro (And.intro (And.intro (And.intro @XXREAL_1.th292.{u}
    @XXREAL_1.th293.{u}) (And.intro @XXREAL_1.th294.{u} @XXREAL_1.th295.{u})) (And.intro (And.intro
    @XXREAL_1.th296.{u} @XXREAL_1.th343.{u}) (And.intro @XXREAL_1.th344.{u} @XXREAL_1.th345.{u})))
    (And.intro (And.intro (And.intro @XXREAL_1.th346.{u} @XXREAL_1.th347.{u}) (And.intro
    @XXREAL_1.th348.{u} @XXREAL_1.th351.{u})) (And.intro (And.intro @XXREAL_1.th352.{u}
    @XXREAL_1.th353.{u}) (And.intro @XXREAL_1.th354.{u} (And.intro @XXREAL_1.th355.{u}
    @XXREAL_1.th356.{u}))))))) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th357.{u} @XXREAL_1.th358.{u}) (And.intro @XXREAL_1.th359.{u} @XXREAL_1.th360.{u}))
    (And.intro (And.intro @XXREAL_1.th361.{u} @XXREAL_1.th362.{u}) (And.intro @XXREAL_1.th363.{u}
    @XXREAL_1.th364.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th365.{u} @XXREAL_1.th366.{u})
    (And.intro @XXREAL_1.th367.{u} @XXREAL_1.th368.{u})) (And.intro (And.intro @XXREAL_1.th369.{u}
    @XXREAL_1.th370.{u}) (And.intro @XXREAL_1.th371.{u} (And.intro @XXREAL_1.th372.{u}
    @XXREAL_1.th373.{u}))))) (And.intro (And.intro (And.intro (And.intro @XXREAL_1.th374.{u}
    @XXREAL_1.th375.{u}) (And.intro @XXREAL_1.th376.{u} @XXREAL_1.th377.{u})) (And.intro (And.intro
    @XXREAL_1.th378.{u} @XXREAL_1.th379.{u}) (And.intro @XXREAL_1.th380.{u} @XXREAL_1.th381.{u})))
    (And.intro (And.intro (And.intro @XXREAL_1.th382.{u} @XXREAL_1.th383.{u}) (And.intro
    @XXREAL_1.th384.{u} @XXREAL_1.th385.{u})) (And.intro (And.intro @XXREAL_1.th386.{u}
    @XXREAL_1.th387.{u}) (And.intro @XXREAL_1.th388.{u} (And.intro @XXREAL_1.th389.{u}
    @XXREAL_1.th390.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro
    @XXREAL_1.th391.{u} @XXREAL_1.th392.{u}) (And.intro @XXREAL_1.th393.{u} @XXREAL_1.th394.{u}))
    (And.intro (And.intro @XXREAL_1.th395.{u} @XXREAL_1.th396.{u}) (And.intro @XXREAL_1.th397.{u}
    @XXREAL_1.th398.{u}))) (And.intro (And.intro (And.intro @XXREAL_1.th399.{u} @XXREAL_1.th400.{u})
    (And.intro @XXREAL_1.th405.{u} @XXREAL_1.th406.{u})) (And.intro (And.intro @XXREAL_1.th407.{u}
    @XXREAL_1.th408.{u}) (And.intro @XXREAL_1.th409.{u} (And.intro @XXREAL_1.th410.{u}
    @XXREAL_1.th411.{u}))))) (And.intro (And.intro (And.intro (And.intro @XXREAL_1.th412.{u}
    @XXREAL_1.th413.{u}) (And.intro @XXREAL_1.th414.{u} @XXREAL_1.th415.{u})) (And.intro (And.intro
    @XXREAL_1.th416.{u} @XXREAL_1.th417.{u}) (And.intro @XXREAL_1.th418.{u} @XXREAL_1.th419.{u})))
    (And.intro (And.intro (And.intro @XXREAL_1.th420.{u} @XXREAL_1.th421.{u}) (And.intro
    @XXREAL_1.th422.{u} @XXREAL_1.th423.{u})) (And.intro (And.intro @XXREAL_1.th424.{u}
    @XXREAL_1.th425.{u}) (And.intro @XXREAL_1.th426.{u} (And.intro @XXREAL_1.th427.{u}
    @XXREAL_1.th428.{u})))))))))

/-- Conjunction of the 38 frontier theorems of CARD_2. -/
theorem article_CARD_2 : ((((((type_of% @CARD_2.th2.{u}) ∧ (type_of% @CARD_2.th3.{u})) ∧
    ((type_of% @CARD_2.def3.{u}) ∧ (type_of% @CARD_2.lm3.{u}))) ∧ (((type_of% @CARD_2.th9.{u}) ∧
    (type_of% @CARD_2.th15.{u})) ∧ ((type_of% @CARD_2.th16.{u}) ∧ ((type_of% @CARD_2.th18.{u}) ∧
    (type_of% @CARD_2.th27.{u}))))) ∧ ((((type_of% @CARD_2.th28.{u}) ∧ (type_of% @CARD_2.th29.{u}))
    ∧ ((type_of% @CARD_2.th33.{u}) ∧ ((type_of% @CARD_2.th47.{u}) ∧ (type_of% @CARD_2.th56.{u})))) ∧
    (((type_of% @CARD_2.th63.{u}) ∧ (type_of% @CARD_2.th64.{u})) ∧
    ((type_of% @CARD_2.pair_non_natural.{u}) ∧ ((type_of% @CARD_2.th66.{u}) ∧
    (type_of% @CARD_2.sch_FinRegularity.{u})))))) ∧ (((((type_of% @CARD_2.lm8.{u}) ∧
    (type_of% @CARD_2.lm9.{u})) ∧ ((type_of% @CARD_2.th69.{u}) ∧ (type_of% @CARD_2.th77.{u}))) ∧
    (((type_of% @CARD_2.th79.{u}) ∧ (type_of% @CARD_2.th81.{u})) ∧ ((type_of% @CARD_2.th82.{u}) ∧
    ((type_of% @CARD_2.th87.{u}) ∧ (type_of% @CARD_2.th89.{u}))))) ∧ ((((type_of% @CARD_2.th93.{u})
    ∧ (type_of% @CARD_2.th94.{u})) ∧ ((type_of% @CARD_2.th95.{u}) ∧ ((type_of% @CARD_2.th97.{u}) ∧
    (type_of% @CARD_2.th98.{u})))) ∧ (((type_of% @CARD_2.th99.{u}) ∧ (type_of% @CARD_2.th100.{u})) ∧
    ((type_of% @CARD_2.Union_Fin_isFinite.{u}) ∧ ((type_of% @CARD_2.product_isFinite.{u}) ∧
    (type_of% @CARD_2.th101.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CARD_2.th2.{u} @CARD_2.th3.{u}) (And.intro
    @CARD_2.def3.{u} @CARD_2.lm3.{u})) (And.intro (And.intro @CARD_2.th9.{u} @CARD_2.th15.{u})
    (And.intro @CARD_2.th16.{u} (And.intro @CARD_2.th18.{u} @CARD_2.th27.{u})))) (And.intro
    (And.intro (And.intro @CARD_2.th28.{u} @CARD_2.th29.{u}) (And.intro @CARD_2.th33.{u} (And.intro
    @CARD_2.th47.{u} @CARD_2.th56.{u}))) (And.intro (And.intro @CARD_2.th63.{u} @CARD_2.th64.{u})
    (And.intro @CARD_2.pair_non_natural.{u} (And.intro @CARD_2.th66.{u}
    @CARD_2.sch_FinRegularity.{u}))))) (And.intro (And.intro (And.intro (And.intro @CARD_2.lm8.{u}
    @CARD_2.lm9.{u}) (And.intro @CARD_2.th69.{u} @CARD_2.th77.{u})) (And.intro (And.intro
    @CARD_2.th79.{u} @CARD_2.th81.{u}) (And.intro @CARD_2.th82.{u} (And.intro @CARD_2.th87.{u}
    @CARD_2.th89.{u})))) (And.intro (And.intro (And.intro @CARD_2.th93.{u} @CARD_2.th94.{u})
    (And.intro @CARD_2.th95.{u} (And.intro @CARD_2.th97.{u} @CARD_2.th98.{u}))) (And.intro
    (And.intro @CARD_2.th99.{u} @CARD_2.th100.{u}) (And.intro @CARD_2.Union_Fin_isFinite.{u}
    (And.intro @CARD_2.product_isFinite.{u} @CARD_2.th101.{u}))))))

/-- Conjunction of the 58 frontier theorems of XXREAL_2. -/
theorem article_XXREAL_2 : ((((((type_of% @XXREAL_2.def5.{u}) ∧ ((type_of% @XXREAL_2.def6.{u}) ∧
    (type_of% @XXREAL_2.def9.{u}))) ∧ (((type_of% @XXREAL_2.def10.{u}) ∧
    (type_of% @XXREAL_2.def11.{u})) ∧ ((type_of% @XXREAL_2.def12.{u}) ∧
    (type_of% @XXREAL_2.lm3.{u})))) ∧ (((type_of% @XXREAL_2.th12.{u}) ∧
    ((type_of% @XXREAL_2.lm5.{u}) ∧ (type_of% @XXREAL_2.th14.{u}))) ∧
    (((type_of% @XXREAL_2.nat_left_end.{u}) ∧ (type_of% @XXREAL_2.finite_real_isRealBounded.{u})) ∧
    ((type_of% @XXREAL_2.int_boundedAbove_right_end.{u}) ∧
    (type_of% @XXREAL_2.int_boundedBelow_left_end.{u}))))) ∧
    ((((type_of% @XXREAL_2.nat_boundedAbove_isFinite.{u}) ∧
    ((type_of% @XXREAL_2.realBounded_isRealMembered.{u}) ∧ (type_of% @XXREAL_2.th33.{u}))) ∧
    (((type_of% @XXREAL_2.th34.{u}) ∧ (type_of% @XXREAL_2.th35.{u})) ∧
    ((type_of% @XXREAL_2.th41.{u}) ∧ (type_of% @XXREAL_2.th42.{u})))) ∧
    ((((type_of% @XXREAL_2.th45.{u}) ∧ (type_of% @XXREAL_2.th46.{u})) ∧
    ((type_of% @XXREAL_2.th47.{u}) ∧ (type_of% @XXREAL_2.th48.{u}))) ∧
    (((type_of% @XXREAL_2.th51.{u}) ∧ (type_of% @XXREAL_2.th52.{u})) ∧
    ((type_of% @XXREAL_2.th57.{u}) ∧ (type_of% @XXREAL_2.th58.{u})))))) ∧
    (((((type_of% @XXREAL_2.th63.{u}) ∧ ((type_of% @XXREAL_2.th64.{u}) ∧
    (type_of% @XXREAL_2.th67.{u}))) ∧ (((type_of% @XXREAL_2.th68.{u}) ∧
    (type_of% @XXREAL_2.th70.{u})) ∧ ((type_of% @XXREAL_2.th71.{u}) ∧
    (type_of% @XXREAL_2.th72.{u})))) ∧ (((type_of% @XXREAL_2.th73.{u}) ∧
    ((type_of% @XXREAL_2.th74.{u}) ∧ (type_of% @XXREAL_2.ExtREAL_isInterval.{u}))) ∧
    (((type_of% @XXREAL_2.REAL_isInterval.{u}) ∧ (type_of% @XXREAL_2.inter_isInterval.{u})) ∧
    ((type_of% @XXREAL_2.halfOpenL_non_leftEnd.{u}) ∧
    (type_of% @XXREAL_2.halfOpenR_non_rightEnd.{u}))))) ∧
    ((((type_of% @XXREAL_2.openInt_non_ends.{u}) ∧ ((type_of% @XXREAL_2.th75.{u}) ∧
    (type_of% @XXREAL_2.th76.{u}))) ∧ (((type_of% @XXREAL_2.th77.{u}) ∧
    (type_of% @XXREAL_2.th79.{u})) ∧ ((type_of% @XXREAL_2.th83.{u}) ∧
    (type_of% @XXREAL_2.th85.{u})))) ∧ ((((type_of% @XXREAL_2.th86.{u}) ∧
    (type_of% @XXREAL_2.th87.{u})) ∧ ((type_of% @XXREAL_2.th89.{u}) ∧
    (type_of% @XXREAL_2.th90.{u}))) ∧ (((type_of% @XXREAL_2.th91.{u}) ∧
    (type_of% @XXREAL_2.th92.{u})) ∧ ((type_of% @XXREAL_2.th93.{u}) ∧
    (type_of% @XXREAL_2.th96.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @XXREAL_2.def5.{u} (And.intro
    @XXREAL_2.def6.{u} @XXREAL_2.def9.{u})) (And.intro (And.intro @XXREAL_2.def10.{u}
    @XXREAL_2.def11.{u}) (And.intro @XXREAL_2.def12.{u} @XXREAL_2.lm3.{u}))) (And.intro (And.intro
    @XXREAL_2.th12.{u} (And.intro @XXREAL_2.lm5.{u} @XXREAL_2.th14.{u})) (And.intro (And.intro
    @XXREAL_2.nat_left_end.{u} @XXREAL_2.finite_real_isRealBounded.{u}) (And.intro
    @XXREAL_2.int_boundedAbove_right_end.{u} @XXREAL_2.int_boundedBelow_left_end.{u})))) (And.intro
    (And.intro (And.intro @XXREAL_2.nat_boundedAbove_isFinite.{u} (And.intro
    @XXREAL_2.realBounded_isRealMembered.{u} @XXREAL_2.th33.{u})) (And.intro (And.intro
    @XXREAL_2.th34.{u} @XXREAL_2.th35.{u}) (And.intro @XXREAL_2.th41.{u} @XXREAL_2.th42.{u})))
    (And.intro (And.intro (And.intro @XXREAL_2.th45.{u} @XXREAL_2.th46.{u}) (And.intro
    @XXREAL_2.th47.{u} @XXREAL_2.th48.{u})) (And.intro (And.intro @XXREAL_2.th51.{u}
    @XXREAL_2.th52.{u}) (And.intro @XXREAL_2.th57.{u} @XXREAL_2.th58.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @XXREAL_2.th63.{u} (And.intro @XXREAL_2.th64.{u} @XXREAL_2.th67.{u}))
    (And.intro (And.intro @XXREAL_2.th68.{u} @XXREAL_2.th70.{u}) (And.intro @XXREAL_2.th71.{u}
    @XXREAL_2.th72.{u}))) (And.intro (And.intro @XXREAL_2.th73.{u} (And.intro @XXREAL_2.th74.{u}
    @XXREAL_2.ExtREAL_isInterval.{u})) (And.intro (And.intro @XXREAL_2.REAL_isInterval.{u}
    @XXREAL_2.inter_isInterval.{u}) (And.intro @XXREAL_2.halfOpenL_non_leftEnd.{u}
    @XXREAL_2.halfOpenR_non_rightEnd.{u})))) (And.intro (And.intro (And.intro
    @XXREAL_2.openInt_non_ends.{u} (And.intro @XXREAL_2.th75.{u} @XXREAL_2.th76.{u})) (And.intro
    (And.intro @XXREAL_2.th77.{u} @XXREAL_2.th79.{u}) (And.intro @XXREAL_2.th83.{u}
    @XXREAL_2.th85.{u}))) (And.intro (And.intro (And.intro @XXREAL_2.th86.{u} @XXREAL_2.th87.{u})
    (And.intro @XXREAL_2.th89.{u} @XXREAL_2.th90.{u})) (And.intro (And.intro @XXREAL_2.th91.{u}
    @XXREAL_2.th92.{u}) (And.intro @XXREAL_2.th93.{u} @XXREAL_2.th96.{u}))))))

/-- Conjunction of the 85 frontier theorems of XXREAL_3. -/
theorem article_XXREAL_3 : (((((((type_of% @XXREAL_3.def1.{u}) ∧
    (type_of% @XXREAL_3.exists_nonreal_positive.{u})) ∧
    ((type_of% @XXREAL_3.exists_nonreal_negative.{u}) ∧
    ((type_of% @XXREAL_3.nonreal_nonneg_positive.{u}) ∧
    (type_of% @XXREAL_3.nonreal_nonpos_negative.{u})))) ∧ (((type_of% @XXREAL_3.def2.{u}) ∧
    (type_of% @XXREAL_3.def3.{u})) ∧ ((type_of% @XXREAL_3.add_real_isReal.{u}) ∧
    ((type_of% @XXREAL_3.sub_real_isReal.{u}) ∧
    (type_of% @XXREAL_3.add_nonreal_real_not_real.{u}))))) ∧
    ((((type_of% @XXREAL_3.add_nonreal_pos_pos_not_real.{u}) ∧
    (type_of% @XXREAL_3.add_nonreal_neg_neg_not_real.{u})) ∧
    ((type_of% @XXREAL_3.add_nonreal_pos_neg_zero.{u}) ∧ ((type_of% @XXREAL_3.th8.{u}) ∧
    (type_of% @XXREAL_3.lm4.{u})))) ∧ (((type_of% @XXREAL_3.lm5.{u}) ∧
    ((type_of% @XXREAL_3.th12.{u}) ∧ (type_of% @XXREAL_3.th15.{u}))) ∧
    ((type_of% @XXREAL_3.th16.{u}) ∧ ((type_of% @XXREAL_3.th17.{u}) ∧
    (type_of% @XXREAL_3.th18.{u})))))) ∧ (((((type_of% @XXREAL_3.th19.{u}) ∧
    (type_of% @XXREAL_3.th21.{u})) ∧ ((type_of% @XXREAL_3.lm10.{u}) ∧ ((type_of% @XXREAL_3.lm11.{u})
    ∧ (type_of% @XXREAL_3.th25.{u})))) ∧ (((type_of% @XXREAL_3.th27.{u}) ∧
    (type_of% @XXREAL_3.th30.{u})) ∧ ((type_of% @XXREAL_3.th32.{u}) ∧ ((type_of% @XXREAL_3.th34.{u})
    ∧ (type_of% @XXREAL_3.lm14.{u}))))) ∧ ((((type_of% @XXREAL_3.add_nonneg_nonneg.{u}) ∧
    (type_of% @XXREAL_3.add_nonpos_nonpos.{u})) ∧ ((type_of% @XXREAL_3.neg_neg_pos.{u}) ∧
    ((type_of% @XXREAL_3.th35.{u}) ∧ (type_of% @XXREAL_3.th37.{u})))) ∧
    (((type_of% @XXREAL_3.th40.{u}) ∧ ((type_of% @XXREAL_3.th41.{u}) ∧
    (type_of% @XXREAL_3.th42.{u}))) ∧ ((type_of% @XXREAL_3.th44.{u}) ∧
    ((type_of% @XXREAL_3.th46.{u}) ∧ (type_of% @XXREAL_3.th47.{u}))))))) ∧
    ((((((type_of% @XXREAL_3.th48.{u}) ∧ (type_of% @XXREAL_3.th49.{u})) ∧
    ((type_of% @XXREAL_3.th50.{u}) ∧ ((type_of% @XXREAL_3.th51.{u}) ∧
    (type_of% @XXREAL_3.th54.{u})))) ∧ (((type_of% @XXREAL_3.th55.{u}) ∧
    (type_of% @XXREAL_3.th56.{u})) ∧ ((type_of% @XXREAL_3.th57.{u}) ∧ ((type_of% @XXREAL_3.th58.{u})
    ∧ (type_of% @XXREAL_3.th59.{u}))))) ∧ ((((type_of% @XXREAL_3.th60.{u}) ∧
    (type_of% @XXREAL_3.th61.{u})) ∧ ((type_of% @XXREAL_3.th62.{u}) ∧ ((type_of% @XXREAL_3.th63.{u})
    ∧ (type_of% @XXREAL_3.th64.{u})))) ∧ (((type_of% @XXREAL_3.th65.{u}) ∧
    ((type_of% @XXREAL_3.def5.{u}) ∧ (type_of% @XXREAL_3.def6.{u}))) ∧
    ((type_of% @XXREAL_3.mul_nonpos_nonpos.{u}) ∧ ((type_of% @XXREAL_3.mul_nonpos_nonneg.{u}) ∧
    (type_of% @XXREAL_3.mul_nonzero.{u})))))) ∧ (((((type_of% @XXREAL_3.th69.{u}) ∧
    (type_of% @XXREAL_3.th70.{u})) ∧ ((type_of% @XXREAL_3.th73.{u}) ∧ ((type_of% @XXREAL_3.th76.{u})
    ∧ (type_of% @XXREAL_3.th77.{u})))) ∧ (((type_of% @XXREAL_3.th79.{u}) ∧
    ((type_of% @XXREAL_3.th80.{u}) ∧ (type_of% @XXREAL_3.th82.{u}))) ∧
    ((type_of% @XXREAL_3.th83.{u}) ∧ ((type_of% @XXREAL_3.th84.{u}) ∧
    (type_of% @XXREAL_3.th85.{u}))))) ∧ ((((type_of% @XXREAL_3.th86.{u}) ∧
    (type_of% @XXREAL_3.th87.{u})) ∧ ((type_of% @XXREAL_3.th89.{u}) ∧ ((type_of% @XXREAL_3.th90.{u})
    ∧ (type_of% @XXREAL_3.lm25.{u})))) ∧ (((type_of% @XXREAL_3.th97.{u}) ∧
    ((type_of% @XXREAL_3.th98.{u}) ∧ (type_of% @XXREAL_3.th100.{u}))) ∧
    ((type_of% @XXREAL_3.th103.{u}) ∧ ((type_of% @XXREAL_3.th104.{u}) ∧
    (type_of% @XXREAL_3.th105.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @XXREAL_3.def1.{u}
    @XXREAL_3.exists_nonreal_positive.{u}) (And.intro @XXREAL_3.exists_nonreal_negative.{u}
    (And.intro @XXREAL_3.nonreal_nonneg_positive.{u} @XXREAL_3.nonreal_nonpos_negative.{u})))
    (And.intro (And.intro @XXREAL_3.def2.{u} @XXREAL_3.def3.{u}) (And.intro
    @XXREAL_3.add_real_isReal.{u} (And.intro @XXREAL_3.sub_real_isReal.{u}
    @XXREAL_3.add_nonreal_real_not_real.{u})))) (And.intro (And.intro (And.intro
    @XXREAL_3.add_nonreal_pos_pos_not_real.{u} @XXREAL_3.add_nonreal_neg_neg_not_real.{u})
    (And.intro @XXREAL_3.add_nonreal_pos_neg_zero.{u} (And.intro @XXREAL_3.th8.{u}
    @XXREAL_3.lm4.{u}))) (And.intro (And.intro @XXREAL_3.lm5.{u} (And.intro @XXREAL_3.th12.{u}
    @XXREAL_3.th15.{u})) (And.intro @XXREAL_3.th16.{u} (And.intro @XXREAL_3.th17.{u}
    @XXREAL_3.th18.{u}))))) (And.intro (And.intro (And.intro (And.intro @XXREAL_3.th19.{u}
    @XXREAL_3.th21.{u}) (And.intro @XXREAL_3.lm10.{u} (And.intro @XXREAL_3.lm11.{u}
    @XXREAL_3.th25.{u}))) (And.intro (And.intro @XXREAL_3.th27.{u} @XXREAL_3.th30.{u}) (And.intro
    @XXREAL_3.th32.{u} (And.intro @XXREAL_3.th34.{u} @XXREAL_3.lm14.{u})))) (And.intro (And.intro
    (And.intro @XXREAL_3.add_nonneg_nonneg.{u} @XXREAL_3.add_nonpos_nonpos.{u}) (And.intro
    @XXREAL_3.neg_neg_pos.{u} (And.intro @XXREAL_3.th35.{u} @XXREAL_3.th37.{u}))) (And.intro
    (And.intro @XXREAL_3.th40.{u} (And.intro @XXREAL_3.th41.{u} @XXREAL_3.th42.{u})) (And.intro
    @XXREAL_3.th44.{u} (And.intro @XXREAL_3.th46.{u} @XXREAL_3.th47.{u})))))) (And.intro (And.intro
    (And.intro (And.intro (And.intro @XXREAL_3.th48.{u} @XXREAL_3.th49.{u}) (And.intro
    @XXREAL_3.th50.{u} (And.intro @XXREAL_3.th51.{u} @XXREAL_3.th54.{u}))) (And.intro (And.intro
    @XXREAL_3.th55.{u} @XXREAL_3.th56.{u}) (And.intro @XXREAL_3.th57.{u} (And.intro
    @XXREAL_3.th58.{u} @XXREAL_3.th59.{u})))) (And.intro (And.intro (And.intro @XXREAL_3.th60.{u}
    @XXREAL_3.th61.{u}) (And.intro @XXREAL_3.th62.{u} (And.intro @XXREAL_3.th63.{u}
    @XXREAL_3.th64.{u}))) (And.intro (And.intro @XXREAL_3.th65.{u} (And.intro @XXREAL_3.def5.{u}
    @XXREAL_3.def6.{u})) (And.intro @XXREAL_3.mul_nonpos_nonpos.{u} (And.intro
    @XXREAL_3.mul_nonpos_nonneg.{u} @XXREAL_3.mul_nonzero.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @XXREAL_3.th69.{u} @XXREAL_3.th70.{u}) (And.intro @XXREAL_3.th73.{u} (And.intro
    @XXREAL_3.th76.{u} @XXREAL_3.th77.{u}))) (And.intro (And.intro @XXREAL_3.th79.{u} (And.intro
    @XXREAL_3.th80.{u} @XXREAL_3.th82.{u})) (And.intro @XXREAL_3.th83.{u} (And.intro
    @XXREAL_3.th84.{u} @XXREAL_3.th85.{u})))) (And.intro (And.intro (And.intro @XXREAL_3.th86.{u}
    @XXREAL_3.th87.{u}) (And.intro @XXREAL_3.th89.{u} (And.intro @XXREAL_3.th90.{u}
    @XXREAL_3.lm25.{u}))) (And.intro (And.intro @XXREAL_3.th97.{u} (And.intro @XXREAL_3.th98.{u}
    @XXREAL_3.th100.{u})) (And.intro @XXREAL_3.th103.{u} (And.intro @XXREAL_3.th104.{u}
    @XXREAL_3.th105.{u})))))))

/-- Conjunction of the 192 frontier theorems of MEMBER_1. -/
theorem article_MEMBER_1 : ((((((((type_of% @MEMBER_1.th2.{u}) ∧ ((type_of% @MEMBER_1.th4.{u}) ∧
    (type_of% @MEMBER_1.th10.{u}))) ∧ ((type_of% @MEMBER_1.th12.{u}) ∧
    ((type_of% @MEMBER_1.th14.{u}) ∧ (type_of% @MEMBER_1.th20.{u})))) ∧
    (((type_of% @MEMBER_1.th21.{u}) ∧ ((type_of% @MEMBER_1.th25.{u}) ∧
    (type_of% @MEMBER_1.th26.{u}))) ∧ ((type_of% @MEMBER_1.th27.{u}) ∧
    ((type_of% @MEMBER_1.th29.{u}) ∧ (type_of% @MEMBER_1.th31.{u}))))) ∧
    ((((type_of% @MEMBER_1.th38.{u}) ∧ ((type_of% @MEMBER_1.th43.{u}) ∧
    (type_of% @MEMBER_1.th44.{u}))) ∧ ((type_of% @MEMBER_1.th45.{u}) ∧
    ((type_of% @MEMBER_1.th52.{u}) ∧ (type_of% @MEMBER_1.th53.{u})))) ∧
    (((type_of% @MEMBER_1.extSubSet_nonempty.{u}) ∧ ((type_of% @MEMBER_1.th56.{u}) ∧
    (type_of% @MEMBER_1.th57.{u}))) ∧ ((type_of% @MEMBER_1.th58.{u}) ∧
    ((type_of% @MEMBER_1.th59.{u}) ∧ (type_of% @MEMBER_1.th61.{u})))))) ∧
    (((((type_of% @MEMBER_1.th62.{u}) ∧ ((type_of% @MEMBER_1.th63.{u}) ∧
    (type_of% @MEMBER_1.th64.{u}))) ∧ ((type_of% @MEMBER_1.cplxSubSet_nonempty.{u}) ∧
    ((type_of% @MEMBER_1.th67.{u}) ∧ (type_of% @MEMBER_1.th68.{u})))) ∧
    (((type_of% @MEMBER_1.th69.{u}) ∧ ((type_of% @MEMBER_1.th70.{u}) ∧
    (type_of% @MEMBER_1.th72.{u}))) ∧ ((type_of% @MEMBER_1.th73.{u}) ∧
    ((type_of% @MEMBER_1.th74.{u}) ∧ (type_of% @MEMBER_1.th76.{u}))))) ∧
    ((((type_of% @MEMBER_1.th77.{u}) ∧ ((type_of% @MEMBER_1.th78.{u}) ∧
    (type_of% @MEMBER_1.th84.{u}))) ∧ ((type_of% @MEMBER_1.th86.{u}) ∧
    ((type_of% @MEMBER_1.th87.{u}) ∧ (type_of% @MEMBER_1.th88.{u})))) ∧
    (((type_of% @MEMBER_1.th99.{u}) ∧ ((type_of% @MEMBER_1.th100.{u}) ∧
    (type_of% @MEMBER_1.extDivSet_nonempty.{u}))) ∧ ((type_of% @MEMBER_1.th103.{u}) ∧
    ((type_of% @MEMBER_1.th104.{u}) ∧ (type_of% @MEMBER_1.th105.{u}))))))) ∧
    ((((((type_of% @MEMBER_1.th106.{u}) ∧ ((type_of% @MEMBER_1.th107.{u}) ∧
    (type_of% @MEMBER_1.th108.{u}))) ∧ ((type_of% @MEMBER_1.th109.{u}) ∧
    ((type_of% @MEMBER_1.th110.{u}) ∧ (type_of% @MEMBER_1.th111.{u})))) ∧
    (((type_of% @MEMBER_1.th112.{u}) ∧ ((type_of% @MEMBER_1.th113.{u}) ∧
    (type_of% @MEMBER_1.th114.{u}))) ∧ ((type_of% @MEMBER_1.cplxDivSet_nonempty.{u}) ∧
    ((type_of% @MEMBER_1.th117.{u}) ∧ (type_of% @MEMBER_1.th118.{u}))))) ∧
    ((((type_of% @MEMBER_1.th119.{u}) ∧ ((type_of% @MEMBER_1.th120.{u}) ∧
    (type_of% @MEMBER_1.th124.{u}))) ∧ ((type_of% @MEMBER_1.th125.{u}) ∧
    ((type_of% @MEMBER_1.th126.{u}) ∧ (type_of% @MEMBER_1.th127.{u})))) ∧
    (((type_of% @MEMBER_1.th128.{u}) ∧ ((type_of% @MEMBER_1.th129.{u}) ∧
    (type_of% @MEMBER_1.th130.{u}))) ∧ ((type_of% @MEMBER_1.th131.{u}) ∧
    ((type_of% @MEMBER_1.extScalarAdd_empty.{u}) ∧
    (type_of% @MEMBER_1.extScalarAdd_nonempty.{u})))))) ∧
    (((((type_of% @MEMBER_1.extScalarAdd_isExtRealMembered.{u}) ∧ ((type_of% @MEMBER_1.th136.{u}) ∧
    (type_of% @MEMBER_1.th138.{u}))) ∧ ((type_of% @MEMBER_1.cplxScalarAdd_empty.{u}) ∧
    ((type_of% @MEMBER_1.cplxScalarAdd_nonempty.{u}) ∧
    (type_of% @MEMBER_1.cplxScalarAdd_isComplexMembered.{u})))) ∧
    (((type_of% @MEMBER_1.cplxScalarAdd_real.{u}) ∧ ((type_of% @MEMBER_1.cplxScalarAdd_rat.{u}) ∧
    (type_of% @MEMBER_1.cplxScalarAdd_int.{u}))) ∧ ((type_of% @MEMBER_1.cplxScalarAdd_nat.{u}) ∧
    ((type_of% @MEMBER_1.cplxScalarAdd_eq_extScalarAdd.{u}) ∧ (type_of% @MEMBER_1.th145.{u}))))) ∧
    ((((type_of% @MEMBER_1.th146.{u}) ∧ ((type_of% @MEMBER_1.th147.{u}) ∧
    (type_of% @MEMBER_1.th148.{u}))) ∧ ((type_of% @MEMBER_1.th152.{u}) ∧
    ((type_of% @MEMBER_1.th154.{u}) ∧ (type_of% @MEMBER_1.extScalarSub_empty.{u})))) ∧
    (((type_of% @MEMBER_1.extScalarSub_nonempty.{u}) ∧ ((type_of% @MEMBER_1.th156.{u}) ∧
    (type_of% @MEMBER_1.th157.{u}))) ∧ ((type_of% @MEMBER_1.th158.{u}) ∧
    ((type_of% @MEMBER_1.th159.{u}) ∧ (type_of% @MEMBER_1.th160.{u})))))))) ∧
    (((((((type_of% @MEMBER_1.th162.{u}) ∧ ((type_of% @MEMBER_1.cplxScalarSub_empty.{u}) ∧
    (type_of% @MEMBER_1.cplxScalarSub_nonempty.{u}))) ∧ ((type_of% @MEMBER_1.cplxScalarSub_real.{u})
    ∧ ((type_of% @MEMBER_1.cplxScalarSub_rat.{u}) ∧ (type_of% @MEMBER_1.cplxScalarSub_int.{u})))) ∧
    (((type_of% @MEMBER_1.cplxScalarSub_eq_extScalarSub.{u}) ∧ ((type_of% @MEMBER_1.th164.{u}) ∧
    (type_of% @MEMBER_1.th165.{u}))) ∧ ((type_of% @MEMBER_1.th166.{u}) ∧
    ((type_of% @MEMBER_1.th167.{u}) ∧ (type_of% @MEMBER_1.th168.{u}))))) ∧
    ((((type_of% @MEMBER_1.th170.{u}) ∧ ((type_of% @MEMBER_1.extSetSubScalar_empty.{u}) ∧
    (type_of% @MEMBER_1.extSetSubScalar_nonempty.{u}))) ∧
    ((type_of% @MEMBER_1.extSetSubScalar_isExtRealMembered.{u}) ∧ ((type_of% @MEMBER_1.th172.{u}) ∧
    (type_of% @MEMBER_1.th173.{u})))) ∧ (((type_of% @MEMBER_1.th174.{u}) ∧
    ((type_of% @MEMBER_1.th175.{u}) ∧ (type_of% @MEMBER_1.th176.{u}))) ∧
    ((type_of% @MEMBER_1.th178.{u}) ∧ ((type_of% @MEMBER_1.cplxSetSubScalar_empty.{u}) ∧
    (type_of% @MEMBER_1.cplxSetSubScalar_nonempty.{u})))))) ∧
    (((((type_of% @MEMBER_1.cplxSetSubScalar_isComplexMembered.{u}) ∧
    ((type_of% @MEMBER_1.cplxSetSubScalar_real.{u}) ∧
    (type_of% @MEMBER_1.cplxSetSubScalar_rat.{u}))) ∧ ((type_of% @MEMBER_1.cplxSetSubScalar_int.{u})
    ∧ ((type_of% @MEMBER_1.cplxSetSubScalar_eq_extSetSubScalar.{u}) ∧
    (type_of% @MEMBER_1.th180.{u})))) ∧ (((type_of% @MEMBER_1.th182.{u}) ∧
    ((type_of% @MEMBER_1.th183.{u}) ∧ (type_of% @MEMBER_1.th184.{u}))) ∧
    ((type_of% @MEMBER_1.th185.{u}) ∧ ((type_of% @MEMBER_1.th186.{u}) ∧
    (type_of% @MEMBER_1.th188.{u}))))) ∧ ((((type_of% @MEMBER_1.extScalarMul_empty.{u}) ∧
    ((type_of% @MEMBER_1.extScalarMul_nonempty.{u}) ∧
    (type_of% @MEMBER_1.extScalarMul_isExtRealMembered.{u}))) ∧ ((type_of% @MEMBER_1.th189.{u}) ∧
    ((type_of% @MEMBER_1.th190.{u}) ∧ (type_of% @MEMBER_1.th191.{u})))) ∧
    (((type_of% @MEMBER_1.th192.{u}) ∧ ((type_of% @MEMBER_1.cplxScalarMul_empty.{u}) ∧
    (type_of% @MEMBER_1.cplxScalarMul_nonempty.{u}))) ∧
    ((type_of% @MEMBER_1.cplxScalarMul_isComplexMembered.{u}) ∧
    ((type_of% @MEMBER_1.cplxScalarMul_real.{u}) ∧ (type_of% @MEMBER_1.cplxScalarMul_rat.{u})))))))
    ∧ ((((((type_of% @MEMBER_1.cplxScalarMul_int.{u}) ∧ ((type_of% @MEMBER_1.cplxScalarMul_nat.{u})
    ∧ (type_of% @MEMBER_1.cplxScalarMul_eq_extScalarMul.{u}))) ∧ ((type_of% @MEMBER_1.th197.{u}) ∧
    ((type_of% @MEMBER_1.th202.{u}) ∧ (type_of% @MEMBER_1.th203.{u})))) ∧
    (((type_of% @MEMBER_1.th204.{u}) ∧ ((type_of% @MEMBER_1.th205.{u}) ∧
    (type_of% @MEMBER_1.th206.{u}))) ∧ ((type_of% @MEMBER_1.th207.{u}) ∧
    ((type_of% @MEMBER_1.th210.{u}) ∧ (type_of% @MEMBER_1.th212.{u}))))) ∧
    ((((type_of% @MEMBER_1.extScalarDiv_empty.{u}) ∧ ((type_of% @MEMBER_1.extScalarDiv_nonempty.{u})
    ∧ (type_of% @MEMBER_1.extScalarDiv_isExtRealMembered.{u}))) ∧ ((type_of% @MEMBER_1.th213.{u}) ∧
    ((type_of% @MEMBER_1.th215.{u}) ∧ (type_of% @MEMBER_1.cplxScalarDiv_empty.{u})))) ∧
    (((type_of% @MEMBER_1.cplxScalarDiv_nonempty.{u}) ∧
    ((type_of% @MEMBER_1.cplxScalarDiv_isComplexMembered.{u}) ∧
    (type_of% @MEMBER_1.cplxScalarDiv_real.{u}))) ∧ ((type_of% @MEMBER_1.cplxScalarDiv_rat.{u}) ∧
    ((type_of% @MEMBER_1.cplxScalarDiv_eq_extScalarDiv.{u}) ∧ (type_of% @MEMBER_1.th217.{u})))))) ∧
    (((((type_of% @MEMBER_1.th218.{u}) ∧ ((type_of% @MEMBER_1.th219.{u}) ∧
    (type_of% @MEMBER_1.th220.{u}))) ∧ ((type_of% @MEMBER_1.th221.{u}) ∧
    ((type_of% @MEMBER_1.th222.{u}) ∧ (type_of% @MEMBER_1.th223.{u})))) ∧
    (((type_of% @MEMBER_1.th225.{u}) ∧ ((type_of% @MEMBER_1.extSetDivScalar_empty.{u}) ∧
    (type_of% @MEMBER_1.extSetDivScalar_nonempty.{u}))) ∧
    ((type_of% @MEMBER_1.extSetDivScalar_isExtRealMembered.{u}) ∧ ((type_of% @MEMBER_1.th226.{u}) ∧
    (type_of% @MEMBER_1.th228.{u}))))) ∧ ((((type_of% @MEMBER_1.cplxSetDivScalar_empty.{u}) ∧
    ((type_of% @MEMBER_1.cplxSetDivScalar_nonempty.{u}) ∧
    (type_of% @MEMBER_1.cplxSetDivScalar_isComplexMembered.{u}))) ∧
    ((type_of% @MEMBER_1.cplxSetDivScalar_real.{u}) ∧ ((type_of% @MEMBER_1.cplxSetDivScalar_rat.{u})
    ∧ (type_of% @MEMBER_1.cplxSetDivScalar_eq_extSetDivScalar.{u})))) ∧
    (((type_of% @MEMBER_1.th230.{u}) ∧ ((type_of% @MEMBER_1.th231.{u}) ∧
    (type_of% @MEMBER_1.th232.{u}))) ∧ ((type_of% @MEMBER_1.th233.{u}) ∧
    ((type_of% @MEMBER_1.th234.{u}) ∧ (type_of% @MEMBER_1.th235.{u}))))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @MEMBER_1.th2.{u}
    (And.intro @MEMBER_1.th4.{u} @MEMBER_1.th10.{u})) (And.intro @MEMBER_1.th12.{u} (And.intro
    @MEMBER_1.th14.{u} @MEMBER_1.th20.{u}))) (And.intro (And.intro @MEMBER_1.th21.{u} (And.intro
    @MEMBER_1.th25.{u} @MEMBER_1.th26.{u})) (And.intro @MEMBER_1.th27.{u} (And.intro
    @MEMBER_1.th29.{u} @MEMBER_1.th31.{u})))) (And.intro (And.intro (And.intro @MEMBER_1.th38.{u}
    (And.intro @MEMBER_1.th43.{u} @MEMBER_1.th44.{u})) (And.intro @MEMBER_1.th45.{u} (And.intro
    @MEMBER_1.th52.{u} @MEMBER_1.th53.{u}))) (And.intro (And.intro @MEMBER_1.extSubSet_nonempty.{u}
    (And.intro @MEMBER_1.th56.{u} @MEMBER_1.th57.{u})) (And.intro @MEMBER_1.th58.{u} (And.intro
    @MEMBER_1.th59.{u} @MEMBER_1.th61.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @MEMBER_1.th62.{u} (And.intro @MEMBER_1.th63.{u} @MEMBER_1.th64.{u})) (And.intro
    @MEMBER_1.cplxSubSet_nonempty.{u} (And.intro @MEMBER_1.th67.{u} @MEMBER_1.th68.{u}))) (And.intro
    (And.intro @MEMBER_1.th69.{u} (And.intro @MEMBER_1.th70.{u} @MEMBER_1.th72.{u})) (And.intro
    @MEMBER_1.th73.{u} (And.intro @MEMBER_1.th74.{u} @MEMBER_1.th76.{u})))) (And.intro (And.intro
    (And.intro @MEMBER_1.th77.{u} (And.intro @MEMBER_1.th78.{u} @MEMBER_1.th84.{u})) (And.intro
    @MEMBER_1.th86.{u} (And.intro @MEMBER_1.th87.{u} @MEMBER_1.th88.{u}))) (And.intro (And.intro
    @MEMBER_1.th99.{u} (And.intro @MEMBER_1.th100.{u} @MEMBER_1.extDivSet_nonempty.{u})) (And.intro
    @MEMBER_1.th103.{u} (And.intro @MEMBER_1.th104.{u} @MEMBER_1.th105.{u})))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro @MEMBER_1.th106.{u} (And.intro @MEMBER_1.th107.{u}
    @MEMBER_1.th108.{u})) (And.intro @MEMBER_1.th109.{u} (And.intro @MEMBER_1.th110.{u}
    @MEMBER_1.th111.{u}))) (And.intro (And.intro @MEMBER_1.th112.{u} (And.intro @MEMBER_1.th113.{u}
    @MEMBER_1.th114.{u})) (And.intro @MEMBER_1.cplxDivSet_nonempty.{u} (And.intro
    @MEMBER_1.th117.{u} @MEMBER_1.th118.{u})))) (And.intro (And.intro (And.intro @MEMBER_1.th119.{u}
    (And.intro @MEMBER_1.th120.{u} @MEMBER_1.th124.{u})) (And.intro @MEMBER_1.th125.{u} (And.intro
    @MEMBER_1.th126.{u} @MEMBER_1.th127.{u}))) (And.intro (And.intro @MEMBER_1.th128.{u} (And.intro
    @MEMBER_1.th129.{u} @MEMBER_1.th130.{u})) (And.intro @MEMBER_1.th131.{u} (And.intro
    @MEMBER_1.extScalarAdd_empty.{u} @MEMBER_1.extScalarAdd_nonempty.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @MEMBER_1.extScalarAdd_isExtRealMembered.{u} (And.intro
    @MEMBER_1.th136.{u} @MEMBER_1.th138.{u})) (And.intro @MEMBER_1.cplxScalarAdd_empty.{u}
    (And.intro @MEMBER_1.cplxScalarAdd_nonempty.{u} @MEMBER_1.cplxScalarAdd_isComplexMembered.{u})))
    (And.intro (And.intro @MEMBER_1.cplxScalarAdd_real.{u} (And.intro
    @MEMBER_1.cplxScalarAdd_rat.{u} @MEMBER_1.cplxScalarAdd_int.{u})) (And.intro
    @MEMBER_1.cplxScalarAdd_nat.{u} (And.intro @MEMBER_1.cplxScalarAdd_eq_extScalarAdd.{u}
    @MEMBER_1.th145.{u})))) (And.intro (And.intro (And.intro @MEMBER_1.th146.{u} (And.intro
    @MEMBER_1.th147.{u} @MEMBER_1.th148.{u})) (And.intro @MEMBER_1.th152.{u} (And.intro
    @MEMBER_1.th154.{u} @MEMBER_1.extScalarSub_empty.{u}))) (And.intro (And.intro
    @MEMBER_1.extScalarSub_nonempty.{u} (And.intro @MEMBER_1.th156.{u} @MEMBER_1.th157.{u}))
    (And.intro @MEMBER_1.th158.{u} (And.intro @MEMBER_1.th159.{u} @MEMBER_1.th160.{u})))))))
    (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @MEMBER_1.th162.{u} (And.intro
    @MEMBER_1.cplxScalarSub_empty.{u} @MEMBER_1.cplxScalarSub_nonempty.{u})) (And.intro
    @MEMBER_1.cplxScalarSub_real.{u} (And.intro @MEMBER_1.cplxScalarSub_rat.{u}
    @MEMBER_1.cplxScalarSub_int.{u}))) (And.intro (And.intro
    @MEMBER_1.cplxScalarSub_eq_extScalarSub.{u} (And.intro @MEMBER_1.th164.{u} @MEMBER_1.th165.{u}))
    (And.intro @MEMBER_1.th166.{u} (And.intro @MEMBER_1.th167.{u} @MEMBER_1.th168.{u})))) (And.intro
    (And.intro (And.intro @MEMBER_1.th170.{u} (And.intro @MEMBER_1.extSetSubScalar_empty.{u}
    @MEMBER_1.extSetSubScalar_nonempty.{u})) (And.intro
    @MEMBER_1.extSetSubScalar_isExtRealMembered.{u} (And.intro @MEMBER_1.th172.{u}
    @MEMBER_1.th173.{u}))) (And.intro (And.intro @MEMBER_1.th174.{u} (And.intro @MEMBER_1.th175.{u}
    @MEMBER_1.th176.{u})) (And.intro @MEMBER_1.th178.{u} (And.intro
    @MEMBER_1.cplxSetSubScalar_empty.{u} @MEMBER_1.cplxSetSubScalar_nonempty.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @MEMBER_1.cplxSetSubScalar_isComplexMembered.{u} (And.intro
    @MEMBER_1.cplxSetSubScalar_real.{u} @MEMBER_1.cplxSetSubScalar_rat.{u})) (And.intro
    @MEMBER_1.cplxSetSubScalar_int.{u} (And.intro @MEMBER_1.cplxSetSubScalar_eq_extSetSubScalar.{u}
    @MEMBER_1.th180.{u}))) (And.intro (And.intro @MEMBER_1.th182.{u} (And.intro @MEMBER_1.th183.{u}
    @MEMBER_1.th184.{u})) (And.intro @MEMBER_1.th185.{u} (And.intro @MEMBER_1.th186.{u}
    @MEMBER_1.th188.{u})))) (And.intro (And.intro (And.intro @MEMBER_1.extScalarMul_empty.{u}
    (And.intro @MEMBER_1.extScalarMul_nonempty.{u} @MEMBER_1.extScalarMul_isExtRealMembered.{u}))
    (And.intro @MEMBER_1.th189.{u} (And.intro @MEMBER_1.th190.{u} @MEMBER_1.th191.{u}))) (And.intro
    (And.intro @MEMBER_1.th192.{u} (And.intro @MEMBER_1.cplxScalarMul_empty.{u}
    @MEMBER_1.cplxScalarMul_nonempty.{u})) (And.intro @MEMBER_1.cplxScalarMul_isComplexMembered.{u}
    (And.intro @MEMBER_1.cplxScalarMul_real.{u} @MEMBER_1.cplxScalarMul_rat.{u})))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro @MEMBER_1.cplxScalarMul_int.{u} (And.intro
    @MEMBER_1.cplxScalarMul_nat.{u} @MEMBER_1.cplxScalarMul_eq_extScalarMul.{u})) (And.intro
    @MEMBER_1.th197.{u} (And.intro @MEMBER_1.th202.{u} @MEMBER_1.th203.{u}))) (And.intro (And.intro
    @MEMBER_1.th204.{u} (And.intro @MEMBER_1.th205.{u} @MEMBER_1.th206.{u})) (And.intro
    @MEMBER_1.th207.{u} (And.intro @MEMBER_1.th210.{u} @MEMBER_1.th212.{u})))) (And.intro (And.intro
    (And.intro @MEMBER_1.extScalarDiv_empty.{u} (And.intro @MEMBER_1.extScalarDiv_nonempty.{u}
    @MEMBER_1.extScalarDiv_isExtRealMembered.{u})) (And.intro @MEMBER_1.th213.{u} (And.intro
    @MEMBER_1.th215.{u} @MEMBER_1.cplxScalarDiv_empty.{u}))) (And.intro (And.intro
    @MEMBER_1.cplxScalarDiv_nonempty.{u} (And.intro @MEMBER_1.cplxScalarDiv_isComplexMembered.{u}
    @MEMBER_1.cplxScalarDiv_real.{u})) (And.intro @MEMBER_1.cplxScalarDiv_rat.{u} (And.intro
    @MEMBER_1.cplxScalarDiv_eq_extScalarDiv.{u} @MEMBER_1.th217.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @MEMBER_1.th218.{u} (And.intro @MEMBER_1.th219.{u} @MEMBER_1.th220.{u}))
    (And.intro @MEMBER_1.th221.{u} (And.intro @MEMBER_1.th222.{u} @MEMBER_1.th223.{u}))) (And.intro
    (And.intro @MEMBER_1.th225.{u} (And.intro @MEMBER_1.extSetDivScalar_empty.{u}
    @MEMBER_1.extSetDivScalar_nonempty.{u})) (And.intro
    @MEMBER_1.extSetDivScalar_isExtRealMembered.{u} (And.intro @MEMBER_1.th226.{u}
    @MEMBER_1.th228.{u})))) (And.intro (And.intro (And.intro @MEMBER_1.cplxSetDivScalar_empty.{u}
    (And.intro @MEMBER_1.cplxSetDivScalar_nonempty.{u}
    @MEMBER_1.cplxSetDivScalar_isComplexMembered.{u})) (And.intro
    @MEMBER_1.cplxSetDivScalar_real.{u} (And.intro @MEMBER_1.cplxSetDivScalar_rat.{u}
    @MEMBER_1.cplxSetDivScalar_eq_extSetDivScalar.{u}))) (And.intro (And.intro @MEMBER_1.th230.{u}
    (And.intro @MEMBER_1.th231.{u} @MEMBER_1.th232.{u})) (And.intro @MEMBER_1.th233.{u} (And.intro
    @MEMBER_1.th234.{u} @MEMBER_1.th235.{u}))))))))

/-- Conjunction of the 12 frontier theorems of SUPINF_1. -/
theorem article_SUPINF_1 : ((((type_of% @SUPINF_1.posInfty_isR_eal.{u}) ∧
    ((type_of% @SUPINF_1.negInfty_isR_eal.{u}) ∧ (type_of% @SUPINF_1.SetMajorant_nonempty.{u}))) ∧
    ((type_of% @SUPINF_1.th1.{u}) ∧ ((type_of% @SUPINF_1.SetMinorant_nonempty.{u}) ∧
    (type_of% @SUPINF_1.th2.{u})))) ∧ (((type_of% @SUPINF_1.th3.{u}) ∧
    ((type_of% @SUPINF_1.exists_boolDomain.{u}) ∧ (type_of% @SUPINF_1.SUP_nonempty.{u}))) ∧
    ((type_of% @SUPINF_1.th6.{u}) ∧ ((type_of% @SUPINF_1.INF_nonempty.{u}) ∧
    (type_of% @SUPINF_1.th9.{u}))))) :=
  (And.intro (And.intro (And.intro @SUPINF_1.posInfty_isR_eal.{u} (And.intro
    @SUPINF_1.negInfty_isR_eal.{u} @SUPINF_1.SetMajorant_nonempty.{u})) (And.intro @SUPINF_1.th1.{u}
    (And.intro @SUPINF_1.SetMinorant_nonempty.{u} @SUPINF_1.th2.{u}))) (And.intro (And.intro
    @SUPINF_1.th3.{u} (And.intro @SUPINF_1.exists_boolDomain.{u} @SUPINF_1.SUP_nonempty.{u}))
    (And.intro @SUPINF_1.th6.{u} (And.intro @SUPINF_1.INF_nonempty.{u} @SUPINF_1.th9.{u}))))

/-- Conjunction of the 19 frontier theorems of QUIN_1. -/
theorem article_QUIN_1 : (((((type_of% @QUIN_1.delta_REAL.{u}) ∧ (type_of% @QUIN_1.th2.{u})) ∧
    ((type_of% @QUIN_1.th3.{u}) ∧ (type_of% @QUIN_1.th4.{u}))) ∧ (((type_of% @QUIN_1.th5.{u}) ∧
    (type_of% @QUIN_1.th10.{u})) ∧ ((type_of% @QUIN_1.th11.{u}) ∧ ((type_of% @QUIN_1.th12.{u}) ∧
    (type_of% @QUIN_1.th13.{u}))))) ∧ ((((type_of% @QUIN_1.th15.{u}) ∧ (type_of% @QUIN_1.th18.{u}))
    ∧ ((type_of% @QUIN_1.th19.{u}) ∧ ((type_of% @QUIN_1.th20.{u}) ∧ (type_of% @QUIN_1.th21.{u})))) ∧
    (((type_of% @QUIN_1.th22.{u}) ∧ (type_of% @QUIN_1.th23.{u})) ∧ ((type_of% @QUIN_1.th24.{u}) ∧
    ((type_of% @QUIN_1.th26.{u}) ∧ (type_of% @QUIN_1.th27.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @QUIN_1.delta_REAL.{u} @QUIN_1.th2.{u}) (And.intro
    @QUIN_1.th3.{u} @QUIN_1.th4.{u})) (And.intro (And.intro @QUIN_1.th5.{u} @QUIN_1.th10.{u})
    (And.intro @QUIN_1.th11.{u} (And.intro @QUIN_1.th12.{u} @QUIN_1.th13.{u})))) (And.intro
    (And.intro (And.intro @QUIN_1.th15.{u} @QUIN_1.th18.{u}) (And.intro @QUIN_1.th19.{u} (And.intro
    @QUIN_1.th20.{u} @QUIN_1.th21.{u}))) (And.intro (And.intro @QUIN_1.th22.{u} @QUIN_1.th23.{u})
    (And.intro @QUIN_1.th24.{u} (And.intro @QUIN_1.th26.{u} @QUIN_1.th27.{u})))))

/-- Conjunction of the 14 frontier theorems of REALSET1. -/
theorem article_REALSET1 : ((((type_of% @REALSET1.def1.{u}) ∧
    ((type_of% @REALSET1.preserv_exists.{u}) ∧ (type_of% @REALSET1.restrictBinOp_isRelation.{u}))) ∧
    (((type_of% @REALSET1.th4.{u}) ∧ (type_of% @REALSET1.def3.{u})) ∧ ((type_of% @REALSET1.def4.{u})
    ∧ (type_of% @REALSET1.presv_exists.{u})))) ∧ (((type_of% @REALSET1.def5.{u}) ∧
    ((type_of% @REALSET1.restrictPresv_isBinOp.{u}) ∧ (type_of% @REALSET1.def6.{u}))) ∧
    (((type_of% @REALSET1.dnt_exists.{u}) ∧ (type_of% @REALSET1.def7.{u})) ∧
    ((type_of% @REALSET1.restrictDnT_isBinOp.{u}) ∧
    (type_of% @REALSET1.diff_singleton_nonempty.{u}))))) :=
  (And.intro (And.intro (And.intro @REALSET1.def1.{u} (And.intro @REALSET1.preserv_exists.{u}
    @REALSET1.restrictBinOp_isRelation.{u})) (And.intro (And.intro @REALSET1.th4.{u}
    @REALSET1.def3.{u}) (And.intro @REALSET1.def4.{u} @REALSET1.presv_exists.{u}))) (And.intro
    (And.intro @REALSET1.def5.{u} (And.intro @REALSET1.restrictPresv_isBinOp.{u}
    @REALSET1.def6.{u})) (And.intro (And.intro @REALSET1.dnt_exists.{u} @REALSET1.def7.{u})
    (And.intro @REALSET1.restrictDnT_isBinOp.{u} @REALSET1.diff_singleton_nonempty.{u}))))

/-- Conjunction of the 28 frontier theorems of CLASSES2. -/
theorem article_CLASSES2 : (((((type_of% @CLASSES2.tarski_isSubsetClosed.{u}) ∧
    ((type_of% @CLASSES2.th6.{u}) ∧ (type_of% @CLASSES2.th8.{u}))) ∧ (((type_of% @CLASSES2.th10.{u})
    ∧ (type_of% @CLASSES2.th12.{u})) ∧ ((type_of% @CLASSES2.th14.{u}) ∧
    (type_of% @CLASSES2.th16.{u})))) ∧ (((type_of% @CLASSES2.th18.{u}) ∧
    ((type_of% @CLASSES2.th21.{u}) ∧ (type_of% @CLASSES2.th23.{u}))) ∧
    (((type_of% @CLASSES2.th26.{u}) ∧ (type_of% @CLASSES2.th33.{u})) ∧
    ((type_of% @CLASSES2.th35.{u}) ∧ (type_of% @CLASSES2.th37.{u}))))) ∧
    ((((type_of% @CLASSES2.th45.{u}) ∧ ((type_of% @CLASSES2.def1.{u}) ∧
    (type_of% @CLASSES2.th55.{u}))) ∧ (((type_of% @CLASSES2.universe_has_nonempty_elem.{u}) ∧
    (type_of% @CLASSES2.def2.{u})) ∧ ((type_of% @CLASSES2.th64.{u}) ∧
    (type_of% @CLASSES2.def3.{u})))) ∧ (((type_of% @CLASSES2.SETS_isUniverse.{u}) ∧
    ((type_of% @CLASSES2.def4_uniq.{u}) ∧ (type_of% @CLASSES2.th67.{u}))) ∧
    (((type_of% @CLASSES2.th69.{u}) ∧ (type_of% @CLASSES2.th71.{u})) ∧
    ((type_of% @CLASSES2.th72.{u}) ∧ (type_of% @CLASSES2.th73.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @CLASSES2.tarski_isSubsetClosed.{u} (And.intro
    @CLASSES2.th6.{u} @CLASSES2.th8.{u})) (And.intro (And.intro @CLASSES2.th10.{u}
    @CLASSES2.th12.{u}) (And.intro @CLASSES2.th14.{u} @CLASSES2.th16.{u}))) (And.intro (And.intro
    @CLASSES2.th18.{u} (And.intro @CLASSES2.th21.{u} @CLASSES2.th23.{u})) (And.intro (And.intro
    @CLASSES2.th26.{u} @CLASSES2.th33.{u}) (And.intro @CLASSES2.th35.{u} @CLASSES2.th37.{u}))))
    (And.intro (And.intro (And.intro @CLASSES2.th45.{u} (And.intro @CLASSES2.def1.{u}
    @CLASSES2.th55.{u})) (And.intro (And.intro @CLASSES2.universe_has_nonempty_elem.{u}
    @CLASSES2.def2.{u}) (And.intro @CLASSES2.th64.{u} @CLASSES2.def3.{u}))) (And.intro (And.intro
    @CLASSES2.SETS_isUniverse.{u} (And.intro @CLASSES2.def4_uniq.{u} @CLASSES2.th67.{u})) (And.intro
    (And.intro @CLASSES2.th69.{u} @CLASSES2.th71.{u}) (And.intro @CLASSES2.th72.{u}
    @CLASSES2.th73.{u})))))

/-- Conjunction of the 22 frontier theorems of ORDINAL4. -/
theorem article_ORDINAL4 : (((((type_of% @ORDINAL4.th1.{u}) ∧ (type_of% @ORDINAL4.def1_uniq.{u})) ∧
    ((type_of% @ORDINAL4.concat_isOrdinalSequence.{u}) ∧ ((type_of% @ORDINAL4.concat_valued.{u}) ∧
    (type_of% @ORDINAL4.th3.{u})))) ∧ (((type_of% @ORDINAL4.th4.{u}) ∧ ((type_of% @ORDINAL4.th5.{u})
    ∧ (type_of% @ORDINAL4.th6.{u}))) ∧ ((type_of% @ORDINAL4.th7.{u}) ∧
    ((type_of% @ORDINAL4.th13.{u}) ∧ (type_of% @ORDINAL4.th18.{u}))))) ∧
    ((((type_of% @ORDINAL4.th19.{u}) ∧ (type_of% @ORDINAL4.th28.{u})) ∧
    ((type_of% @ORDINAL4.th31.{u}) ∧ ((type_of% @ORDINAL4.th32.{u}) ∧
    (type_of% @ORDINAL4.sch_CriticalNumber.{u})))) ∧ (((type_of% @ORDINAL4.sch_UOSLambda.{u}) ∧
    ((type_of% @ORDINAL4.oneOf_isOrdinalOf.{u}) ∧ (type_of% @ORDINAL4.th33.{u}))) ∧
    ((type_of% @ORDINAL4.mul_isOrdinalOf.{u}) ∧ ((type_of% @ORDINAL4.th36.{u}) ∧
    (type_of% @ORDINAL4.concat_rng_subset.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ORDINAL4.th1.{u} @ORDINAL4.def1_uniq.{u}) (And.intro
    @ORDINAL4.concat_isOrdinalSequence.{u} (And.intro @ORDINAL4.concat_valued.{u}
    @ORDINAL4.th3.{u}))) (And.intro (And.intro @ORDINAL4.th4.{u} (And.intro @ORDINAL4.th5.{u}
    @ORDINAL4.th6.{u})) (And.intro @ORDINAL4.th7.{u} (And.intro @ORDINAL4.th13.{u}
    @ORDINAL4.th18.{u})))) (And.intro (And.intro (And.intro @ORDINAL4.th19.{u} @ORDINAL4.th28.{u})
    (And.intro @ORDINAL4.th31.{u} (And.intro @ORDINAL4.th32.{u} @ORDINAL4.sch_CriticalNumber.{u})))
    (And.intro (And.intro @ORDINAL4.sch_UOSLambda.{u} (And.intro @ORDINAL4.oneOf_isOrdinalOf.{u}
    @ORDINAL4.th33.{u})) (And.intro @ORDINAL4.mul_isOrdinalOf.{u} (And.intro @ORDINAL4.th36.{u}
    @ORDINAL4.concat_rng_subset.{u})))))

/-- Conjunction of the 34 frontier theorems of FINSEQ_1. -/
theorem article_FINSEQ_1 : ((((((type_of% @FINSEQ_1.seg_nonempty.{u}) ∧
    (type_of% @FINSEQ_1.th8.{u})) ∧ ((type_of% @FINSEQ_1.th61.{u}) ∧ (type_of% @FINSEQ_1.th83.{u})))
    ∧ (((type_of% @FINSEQ_1.seg_isNElement.{u}) ∧ (type_of% @FINSEQ_1.def2.{u})) ∧
    ((type_of% @FINSEQ_1.finSequence_isFinite.{u}) ∧ (type_of% @FINSEQ_1.th11.{u})))) ∧
    ((((type_of% @FINSEQ_1.def4.{u}) ∧ (type_of% @FINSEQ_1.th36.{u})) ∧
    ((type_of% @FINSEQ_1.th47.{u}) ∧ (type_of% @FINSEQ_1.sch_SepSeq.{u}))) ∧
    (((type_of% @FINSEQ_1.def12.{u}) ∧ (type_of% @FINSEQ_1.finSequence_isFinSubsequence.{u})) ∧
    ((type_of% @FINSEQ_1.finSubsequence_dom_subset_NAT.{u}) ∧ ((type_of% @FINSEQ_1.th73.{u}) ∧
    (type_of% @FINSEQ_1.sch_FinSegRng.{u})))))) ∧ (((((type_of% @FINSEQ_1.th71.{u}) ∧
    (type_of% @FINSEQ_1.th77.{u})) ∧ ((type_of% @FINSEQ_1.th78.{u}) ∧
    (type_of% @FINSEQ_1.th80.{u}))) ∧ (((type_of% @FINSEQ_1.th81.{u}) ∧
    (type_of% @FINSEQ_1.th82.{u})) ∧ ((type_of% @FINSEQ_1.def18.{u}) ∧
    (type_of% @FINSEQ_1.th84.{u})))) ∧ ((((type_of% @FINSEQ_1.th85.{u}) ∧
    (type_of% @FINSEQ_1.th86.{u})) ∧ ((type_of% @FINSEQ_1.th87.{u}) ∧
    (type_of% @FINSEQ_1.th88.{u}))) ∧ (((type_of% @FINSEQ_1.th89.{u}) ∧
    (type_of% @FINSEQ_1.concat_nonempty_right.{u})) ∧ ((type_of% @FINSEQ_1.tripleSeq_nonempty.{u}) ∧
    ((type_of% @FINSEQ_1.concat_isNElement.{u}) ∧
    (type_of% @FINSEQ_1.increasing_finSequence_isOneToOne.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FINSEQ_1.seg_nonempty.{u}
    @FINSEQ_1.th8.{u}) (And.intro @FINSEQ_1.th61.{u} @FINSEQ_1.th83.{u})) (And.intro (And.intro
    @FINSEQ_1.seg_isNElement.{u} @FINSEQ_1.def2.{u}) (And.intro @FINSEQ_1.finSequence_isFinite.{u}
    @FINSEQ_1.th11.{u}))) (And.intro (And.intro (And.intro @FINSEQ_1.def4.{u} @FINSEQ_1.th36.{u})
    (And.intro @FINSEQ_1.th47.{u} @FINSEQ_1.sch_SepSeq.{u})) (And.intro (And.intro
    @FINSEQ_1.def12.{u} @FINSEQ_1.finSequence_isFinSubsequence.{u}) (And.intro
    @FINSEQ_1.finSubsequence_dom_subset_NAT.{u} (And.intro @FINSEQ_1.th73.{u}
    @FINSEQ_1.sch_FinSegRng.{u}))))) (And.intro (And.intro (And.intro (And.intro @FINSEQ_1.th71.{u}
    @FINSEQ_1.th77.{u}) (And.intro @FINSEQ_1.th78.{u} @FINSEQ_1.th80.{u})) (And.intro (And.intro
    @FINSEQ_1.th81.{u} @FINSEQ_1.th82.{u}) (And.intro @FINSEQ_1.def18.{u} @FINSEQ_1.th84.{u})))
    (And.intro (And.intro (And.intro @FINSEQ_1.th85.{u} @FINSEQ_1.th86.{u}) (And.intro
    @FINSEQ_1.th87.{u} @FINSEQ_1.th88.{u})) (And.intro (And.intro @FINSEQ_1.th89.{u}
    @FINSEQ_1.concat_nonempty_right.{u}) (And.intro @FINSEQ_1.tripleSeq_nonempty.{u} (And.intro
    @FINSEQ_1.concat_isNElement.{u} @FINSEQ_1.increasing_finSequence_isOneToOne.{u}))))))

/-- Conjunction of the 8 frontier theorems of RECDEF_1. -/
theorem article_RECDEF_1 : ((((type_of% @RECDEF_1.redef_naturalValued_apply.{u}) ∧
    (type_of% @RECDEF_1.sch_FinRecUnD.{u})) ∧ ((type_of% @RECDEF_1.sch_LambdaDefRec.{u}) ∧
    (type_of% @RECDEF_1.sch_LambdaDefRecD.{u}))) ∧ (((type_of% @RECDEF_1.sch_SeqBinOpDef.{u}) ∧
    (type_of% @RECDEF_1.sch_LambdaSeqBinOpDef.{u})) ∧ ((type_of% @RECDEF_1.sch_SeqExD.{u}) ∧
    (type_of% @RECDEF_1.sch_FinRecExD2.{u})))) :=
  (And.intro (And.intro (And.intro @RECDEF_1.redef_naturalValued_apply.{u}
    @RECDEF_1.sch_FinRecUnD.{u}) (And.intro @RECDEF_1.sch_LambdaDefRec.{u}
    @RECDEF_1.sch_LambdaDefRecD.{u})) (And.intro (And.intro @RECDEF_1.sch_SeqBinOpDef.{u}
    @RECDEF_1.sch_LambdaSeqBinOpDef.{u}) (And.intro @RECDEF_1.sch_SeqExD.{u}
    @RECDEF_1.sch_FinRecExD2.{u})))

/-- Conjunction of the 45 frontier theorems of VALUED_1. -/
theorem article_VALUED_1 : ((((((type_of% @VALUED_1.exists_complexValued_finSequence.{u}) ∧
    (type_of% @VALUED_1.fadd_isPartFunc_COMPLEX.{u})) ∧
    ((type_of% @VALUED_1.fadd_isPartFunc_RAT.{u}) ∧ ((type_of% @VALUED_1.fadd_isPartFunc_INT.{u}) ∧
    (type_of% @VALUED_1.fadd_isPartFunc_NAT.{u})))) ∧ (((type_of% @VALUED_1.fadd_isTotal.{u}) ∧
    ((type_of% @VALUED_1.th1.{u}) ∧ (type_of% @VALUED_1.sadd_isRealValued.{u}))) ∧
    ((type_of% @VALUED_1.sadd_isRatValued.{u}) ∧ ((type_of% @VALUED_1.sadd_isIntValued.{u}) ∧
    (type_of% @VALUED_1.sadd_isNaturalValued.{u}))))) ∧ ((((type_of% @VALUED_1.th2.{u}) ∧
    (type_of% @VALUED_1.th4.{u})) ∧ ((type_of% @VALUED_1.fsubr_isFinSequence.{u}) ∧
    ((type_of% @VALUED_1.fmul_isRatValued.{u}) ∧ (type_of% @VALUED_1.fmul_isIntValued.{u})))) ∧
    (((type_of% @VALUED_1.fmul_isNaturalValued.{u}) ∧ ((type_of% @VALUED_1.th7.{u}) ∧
    (type_of% @VALUED_1.smul_isNaturalValued.{u}))) ∧ ((type_of% @VALUED_1.fneg_isRatValued.{u}) ∧
    ((type_of% @VALUED_1.fneg_isIntValued.{u}) ∧ (type_of% @VALUED_1.th9.{u})))))) ∧
    (((((type_of% @VALUED_1.finv_isRealValued.{u}) ∧ (type_of% @VALUED_1.finv_isRatValued.{u})) ∧
    ((type_of% @VALUED_1.finv_isFinSequence.{u}) ∧ ((type_of% @VALUED_1.th14.{u}) ∧
    (type_of% @VALUED_1.th15.{u})))) ∧ (((type_of% @VALUED_1.fabs_isRatValued.{u}) ∧
    ((type_of% @VALUED_1.fabs_isFinSequence.{u}) ∧ (type_of% @VALUED_1.th20.{u}))) ∧
    ((type_of% @VALUED_1.th21.{u}) ∧ ((type_of% @VALUED_1.th22.{u}) ∧
    (type_of% @VALUED_1.th23.{u}))))) ∧ ((((type_of% @VALUED_1.th26.{u}) ∧
    ((type_of% @VALUED_1.th27.{u}) ∧ (type_of% @VALUED_1.th28.{u}))) ∧
    ((type_of% @VALUED_1.th29.{u}) ∧ ((type_of% @VALUED_1.th31.{u}) ∧
    (type_of% @VALUED_1.th32.{u})))) ∧ (((type_of% @VALUED_1.CutLastLoc_isFunction.{u}) ∧
    ((type_of% @VALUED_1.th34.{u}) ∧ (type_of% @VALUED_1.th35.{u}))) ∧
    ((type_of% @VALUED_1.th37.{u}) ∧ ((type_of% @VALUED_1.CutLastLoc_isXvalued.{u}) ∧
    (type_of% @VALUED_1.CutLastLoc_empty_of_card_one.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro
    @VALUED_1.exists_complexValued_finSequence.{u} @VALUED_1.fadd_isPartFunc_COMPLEX.{u}) (And.intro
    @VALUED_1.fadd_isPartFunc_RAT.{u} (And.intro @VALUED_1.fadd_isPartFunc_INT.{u}
    @VALUED_1.fadd_isPartFunc_NAT.{u}))) (And.intro (And.intro @VALUED_1.fadd_isTotal.{u} (And.intro
    @VALUED_1.th1.{u} @VALUED_1.sadd_isRealValued.{u})) (And.intro @VALUED_1.sadd_isRatValued.{u}
    (And.intro @VALUED_1.sadd_isIntValued.{u} @VALUED_1.sadd_isNaturalValued.{u})))) (And.intro
    (And.intro (And.intro @VALUED_1.th2.{u} @VALUED_1.th4.{u}) (And.intro
    @VALUED_1.fsubr_isFinSequence.{u} (And.intro @VALUED_1.fmul_isRatValued.{u}
    @VALUED_1.fmul_isIntValued.{u}))) (And.intro (And.intro @VALUED_1.fmul_isNaturalValued.{u}
    (And.intro @VALUED_1.th7.{u} @VALUED_1.smul_isNaturalValued.{u})) (And.intro
    @VALUED_1.fneg_isRatValued.{u} (And.intro @VALUED_1.fneg_isIntValued.{u} @VALUED_1.th9.{u})))))
    (And.intro (And.intro (And.intro (And.intro @VALUED_1.finv_isRealValued.{u}
    @VALUED_1.finv_isRatValued.{u}) (And.intro @VALUED_1.finv_isFinSequence.{u} (And.intro
    @VALUED_1.th14.{u} @VALUED_1.th15.{u}))) (And.intro (And.intro @VALUED_1.fabs_isRatValued.{u}
    (And.intro @VALUED_1.fabs_isFinSequence.{u} @VALUED_1.th20.{u})) (And.intro @VALUED_1.th21.{u}
    (And.intro @VALUED_1.th22.{u} @VALUED_1.th23.{u})))) (And.intro (And.intro (And.intro
    @VALUED_1.th26.{u} (And.intro @VALUED_1.th27.{u} @VALUED_1.th28.{u})) (And.intro
    @VALUED_1.th29.{u} (And.intro @VALUED_1.th31.{u} @VALUED_1.th32.{u}))) (And.intro (And.intro
    @VALUED_1.CutLastLoc_isFunction.{u} (And.intro @VALUED_1.th34.{u} @VALUED_1.th35.{u}))
    (And.intro @VALUED_1.th37.{u} (And.intro @VALUED_1.CutLastLoc_isXvalued.{u}
    @VALUED_1.CutLastLoc_empty_of_card_one.{u}))))))

/-- Conjunction of the 58 frontier theorems of FINSEQ_2. -/
theorem article_FINSEQ_2 : ((((((type_of% @FINSEQ_2.th5.{u}) ∧ ((type_of% @FINSEQ_2.th15.{u}) ∧
    (type_of% @FINSEQ_2.th17.{u}))) ∧ (((type_of% @FINSEQ_2.th18.{u}) ∧
    (type_of% @FINSEQ_2.th20.{u})) ∧ ((type_of% @FINSEQ_2.th21.{u}) ∧
    (type_of% @FINSEQ_2.sch_SeqLambdaD.{u})))) ∧ (((type_of% @FINSEQ_2.th26.{u}) ∧
    ((type_of% @FINSEQ_2.th28.{u}) ∧ (type_of% @FINSEQ_2.th31.{u}))) ∧
    (((type_of% @FINSEQ_2.th35.{u}) ∧ (type_of% @FINSEQ_2.th36.{u})) ∧
    ((type_of% @FINSEQ_2.th37.{u}) ∧ (type_of% @FINSEQ_2.th43.{u}))))) ∧
    ((((type_of% @FINSEQ_2.th44.{u}) ∧ ((type_of% @FINSEQ_2.th47.{u}) ∧
    (type_of% @FINSEQ_2.th53.{u}))) ∧ (((type_of% @FINSEQ_2.th55.{u}) ∧
    (type_of% @FINSEQ_2.th73.{u})) ∧ ((type_of% @FINSEQ_2.th79.{u}) ∧
    (type_of% @FINSEQ_2.th80.{u})))) ∧ ((((type_of% @FINSEQ_2.th81.{u}) ∧
    (type_of% @FINSEQ_2.th82.{u})) ∧ ((type_of% @FINSEQ_2.th85.{u}) ∧
    (type_of% @FINSEQ_2.th86.{u}))) ∧ (((type_of% @FINSEQ_2.th87.{u}) ∧
    (type_of% @FINSEQ_2.th88.{u})) ∧ ((type_of% @FINSEQ_2.th89.{u}) ∧
    (type_of% @FINSEQ_2.th91.{u})))))) ∧ (((((type_of% @FINSEQ_2.th95.{u}) ∧
    ((type_of% @FINSEQ_2.th96.{u}) ∧ (type_of% @FINSEQ_2.th136.{u}))) ∧
    (((type_of% @FINSEQ_2.th99.{u}) ∧ (type_of% @FINSEQ_2.th101.{u})) ∧
    ((type_of% @FINSEQ_2.th138.{u}) ∧ (type_of% @FINSEQ_2.th102.{u})))) ∧
    (((type_of% @FINSEQ_2.th103.{u}) ∧ ((type_of% @FINSEQ_2.th104.{u}) ∧
    (type_of% @FINSEQ_2.th140.{u}))) ∧ (((type_of% @FINSEQ_2.th108.{u}) ∧
    (type_of% @FINSEQ_2.th109.{u})) ∧ ((type_of% @FINSEQ_2.th110.{u}) ∧
    (type_of% @FINSEQ_2.th111.{u}))))) ∧ ((((type_of% @FINSEQ_2.th113.{u}) ∧
    ((type_of% @FINSEQ_2.th115.{u}) ∧ (type_of% @FINSEQ_2.th116.{u}))) ∧
    (((type_of% @FINSEQ_2.th118.{u}) ∧ (type_of% @FINSEQ_2.th120.{u})) ∧
    ((type_of% @FINSEQ_2.th121.{u}) ∧ (type_of% @FINSEQ_2.th122.{u})))) ∧
    ((((type_of% @FINSEQ_2.th124.{u}) ∧ (type_of% @FINSEQ_2.th129.{u})) ∧
    ((type_of% @FINSEQ_2.th130.{u}) ∧ (type_of% @FINSEQ_2.th141.{u}))) ∧
    (((type_of% @FINSEQ_2.th142.{u}) ∧ (type_of% @FINSEQ_2.th143.{u})) ∧
    ((type_of% @FINSEQ_2.th145.{u}) ∧ (type_of% @FINSEQ_2.th146.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FINSEQ_2.th5.{u} (And.intro
    @FINSEQ_2.th15.{u} @FINSEQ_2.th17.{u})) (And.intro (And.intro @FINSEQ_2.th18.{u}
    @FINSEQ_2.th20.{u}) (And.intro @FINSEQ_2.th21.{u} @FINSEQ_2.sch_SeqLambdaD.{u}))) (And.intro
    (And.intro @FINSEQ_2.th26.{u} (And.intro @FINSEQ_2.th28.{u} @FINSEQ_2.th31.{u})) (And.intro
    (And.intro @FINSEQ_2.th35.{u} @FINSEQ_2.th36.{u}) (And.intro @FINSEQ_2.th37.{u}
    @FINSEQ_2.th43.{u})))) (And.intro (And.intro (And.intro @FINSEQ_2.th44.{u} (And.intro
    @FINSEQ_2.th47.{u} @FINSEQ_2.th53.{u})) (And.intro (And.intro @FINSEQ_2.th55.{u}
    @FINSEQ_2.th73.{u}) (And.intro @FINSEQ_2.th79.{u} @FINSEQ_2.th80.{u}))) (And.intro (And.intro
    (And.intro @FINSEQ_2.th81.{u} @FINSEQ_2.th82.{u}) (And.intro @FINSEQ_2.th85.{u}
    @FINSEQ_2.th86.{u})) (And.intro (And.intro @FINSEQ_2.th87.{u} @FINSEQ_2.th88.{u}) (And.intro
    @FINSEQ_2.th89.{u} @FINSEQ_2.th91.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @FINSEQ_2.th95.{u} (And.intro @FINSEQ_2.th96.{u} @FINSEQ_2.th136.{u})) (And.intro (And.intro
    @FINSEQ_2.th99.{u} @FINSEQ_2.th101.{u}) (And.intro @FINSEQ_2.th138.{u} @FINSEQ_2.th102.{u})))
    (And.intro (And.intro @FINSEQ_2.th103.{u} (And.intro @FINSEQ_2.th104.{u} @FINSEQ_2.th140.{u}))
    (And.intro (And.intro @FINSEQ_2.th108.{u} @FINSEQ_2.th109.{u}) (And.intro @FINSEQ_2.th110.{u}
    @FINSEQ_2.th111.{u})))) (And.intro (And.intro (And.intro @FINSEQ_2.th113.{u} (And.intro
    @FINSEQ_2.th115.{u} @FINSEQ_2.th116.{u})) (And.intro (And.intro @FINSEQ_2.th118.{u}
    @FINSEQ_2.th120.{u}) (And.intro @FINSEQ_2.th121.{u} @FINSEQ_2.th122.{u}))) (And.intro (And.intro
    (And.intro @FINSEQ_2.th124.{u} @FINSEQ_2.th129.{u}) (And.intro @FINSEQ_2.th130.{u}
    @FINSEQ_2.th141.{u})) (And.intro (And.intro @FINSEQ_2.th142.{u} @FINSEQ_2.th143.{u}) (And.intro
    @FINSEQ_2.th145.{u} @FINSEQ_2.th146.{u}))))))

/-- Conjunction of the 31 frontier theorems of SEQ_1. -/
theorem article_SEQ_1 : (((((type_of% @SEQ_1.th2.{u}) ∧
    ((type_of% @SEQ_1.redef_realValued_apply.{u}) ∧
    (type_of% @SEQ_1.nonZero_partFunc_NAT_REAL_exists.{u}))) ∧ (((type_of% @SEQ_1.th3.{u}) ∧
    (type_of% @SEQ_1.th6.{u})) ∧ ((type_of% @SEQ_1.sch_LambdaPFD9.{u}) ∧
    (type_of% @SEQ_1.sch_UnPartFuncD9.{u})))) ∧ ((((type_of% @SEQ_1.th7.{u}) ∧
    (type_of% @SEQ_1.th8.{u})) ∧ ((type_of% @SEQ_1.th9.{u}) ∧ (type_of% @SEQ_1.th10.{u}))) ∧
    (((type_of% @SEQ_1.th12.{u}) ∧ (type_of% @SEQ_1.th21.{u})) ∧ ((type_of% @SEQ_1.th24.{u}) ∧
    (type_of% @SEQ_1.th25.{u}))))) ∧ (((((type_of% @SEQ_1.th26.{u}) ∧ (type_of% @SEQ_1.th27.{u})) ∧
    ((type_of% @SEQ_1.th29.{u}) ∧ (type_of% @SEQ_1.th30.{u}))) ∧ (((type_of% @SEQ_1.th31.{u}) ∧
    (type_of% @SEQ_1.th36.{u})) ∧ ((type_of% @SEQ_1.th37.{u}) ∧ (type_of% @SEQ_1.th39.{u})))) ∧
    ((((type_of% @SEQ_1.th42.{u}) ∧ (type_of% @SEQ_1.th45.{u})) ∧ ((type_of% @SEQ_1.th48.{u}) ∧
    (type_of% @SEQ_1.th50.{u}))) ∧ (((type_of% @SEQ_1.th51.{u}) ∧ (type_of% @SEQ_1.th53.{u})) ∧
    ((type_of% @SEQ_1.th55.{u}) ∧ (type_of% @SEQ_1.th56.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @SEQ_1.th2.{u} (And.intro
    @SEQ_1.redef_realValued_apply.{u} @SEQ_1.nonZero_partFunc_NAT_REAL_exists.{u})) (And.intro
    (And.intro @SEQ_1.th3.{u} @SEQ_1.th6.{u}) (And.intro @SEQ_1.sch_LambdaPFD9.{u}
    @SEQ_1.sch_UnPartFuncD9.{u}))) (And.intro (And.intro (And.intro @SEQ_1.th7.{u} @SEQ_1.th8.{u})
    (And.intro @SEQ_1.th9.{u} @SEQ_1.th10.{u})) (And.intro (And.intro @SEQ_1.th12.{u}
    @SEQ_1.th21.{u}) (And.intro @SEQ_1.th24.{u} @SEQ_1.th25.{u})))) (And.intro (And.intro (And.intro
    (And.intro @SEQ_1.th26.{u} @SEQ_1.th27.{u}) (And.intro @SEQ_1.th29.{u} @SEQ_1.th30.{u}))
    (And.intro (And.intro @SEQ_1.th31.{u} @SEQ_1.th36.{u}) (And.intro @SEQ_1.th37.{u}
    @SEQ_1.th39.{u}))) (And.intro (And.intro (And.intro @SEQ_1.th42.{u} @SEQ_1.th45.{u}) (And.intro
    @SEQ_1.th48.{u} @SEQ_1.th50.{u})) (And.intro (And.intro @SEQ_1.th51.{u} @SEQ_1.th53.{u})
    (And.intro @SEQ_1.th55.{u} @SEQ_1.th56.{u})))))

/-- Conjunction of the 23 frontier theorems of COMSEQ_1. -/
theorem article_COMSEQ_1 : (((((type_of% @COMSEQ_1.th2.{u}) ∧
    (type_of% @COMSEQ_1.nonZero_complexSequence_exists.{u})) ∧ ((type_of% @COMSEQ_1.th5.{u}) ∧
    ((type_of% @COMSEQ_1.th6.{u}) ∧ (type_of% @COMSEQ_1.th15.{u})))) ∧
    (((type_of% @COMSEQ_1.th18.{u}) ∧ ((type_of% @COMSEQ_1.th19.{u}) ∧
    (type_of% @COMSEQ_1.th20.{u}))) ∧ ((type_of% @COMSEQ_1.th21.{u}) ∧
    ((type_of% @COMSEQ_1.th23.{u}) ∧ (type_of% @COMSEQ_1.th24.{u}))))) ∧
    ((((type_of% @COMSEQ_1.th25.{u}) ∧ ((type_of% @COMSEQ_1.th30.{u}) ∧
    (type_of% @COMSEQ_1.th31.{u}))) ∧ ((type_of% @COMSEQ_1.th33.{u}) ∧
    ((type_of% @COMSEQ_1.th36.{u}) ∧ (type_of% @COMSEQ_1.th39.{u})))) ∧
    (((type_of% @COMSEQ_1.th42.{u}) ∧ ((type_of% @COMSEQ_1.th44.{u}) ∧
    (type_of% @COMSEQ_1.th45.{u}))) ∧ ((type_of% @COMSEQ_1.th47.{u}) ∧
    ((type_of% @COMSEQ_1.th49.{u}) ∧ (type_of% @COMSEQ_1.th50.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @COMSEQ_1.th2.{u}
    @COMSEQ_1.nonZero_complexSequence_exists.{u}) (And.intro @COMSEQ_1.th5.{u} (And.intro
    @COMSEQ_1.th6.{u} @COMSEQ_1.th15.{u}))) (And.intro (And.intro @COMSEQ_1.th18.{u} (And.intro
    @COMSEQ_1.th19.{u} @COMSEQ_1.th20.{u})) (And.intro @COMSEQ_1.th21.{u} (And.intro
    @COMSEQ_1.th23.{u} @COMSEQ_1.th24.{u})))) (And.intro (And.intro (And.intro @COMSEQ_1.th25.{u}
    (And.intro @COMSEQ_1.th30.{u} @COMSEQ_1.th31.{u})) (And.intro @COMSEQ_1.th33.{u} (And.intro
    @COMSEQ_1.th36.{u} @COMSEQ_1.th39.{u}))) (And.intro (And.intro @COMSEQ_1.th42.{u} (And.intro
    @COMSEQ_1.th44.{u} @COMSEQ_1.th45.{u})) (And.intro @COMSEQ_1.th47.{u} (And.intro
    @COMSEQ_1.th49.{u} @COMSEQ_1.th50.{u})))))

/-- Conjunction of the 164 frontier theorems of XBOOLEAN. -/
theorem article_XBOOLEAN : ((((((((type_of% @XBOOLEAN.TRUE_isBoolean.{u}) ∧
    (type_of% @XBOOLEAN.exists_boolean.{u})) ∧ ((type_of% @XBOOLEAN.boolean_isNatural.{u}) ∧
    ((type_of% @XBOOLEAN.bnot_involutive.{u}) ∧ (type_of% @XBOOLEAN.band_comm.{u})))) ∧
    (((type_of% @XBOOLEAN.bor_isBoolean.{u}) ∧ (type_of% @XBOOLEAN.bor_comm.{u})) ∧
    ((type_of% @XBOOLEAN.bimp_isBoolean.{u}) ∧ ((type_of% @XBOOLEAN.biff_isBoolean.{u}) ∧
    (type_of% @XBOOLEAN.biff_comm.{u}))))) ∧ ((((type_of% @XBOOLEAN.bnand_isBoolean.{u}) ∧
    (type_of% @XBOOLEAN.bnand_comm.{u})) ∧ ((type_of% @XBOOLEAN.bnor_isBoolean.{u}) ∧
    ((type_of% @XBOOLEAN.bnor_comm.{u}) ∧ (type_of% @XBOOLEAN.bxor_isBoolean.{u})))) ∧
    (((type_of% @XBOOLEAN.bxor_comm.{u}) ∧ (type_of% @XBOOLEAN.bdiff_isBoolean.{u})) ∧
    ((type_of% @XBOOLEAN.th1.{u}) ∧ ((type_of% @XBOOLEAN.th2.{u}) ∧
    (type_of% @XBOOLEAN.th3.{u})))))) ∧ (((((type_of% @XBOOLEAN.th4.{u}) ∧
    (type_of% @XBOOLEAN.th5.{u})) ∧ ((type_of% @XBOOLEAN.th6.{u}) ∧ ((type_of% @XBOOLEAN.th7.{u}) ∧
    (type_of% @XBOOLEAN.th8.{u})))) ∧ (((type_of% @XBOOLEAN.th9.{u}) ∧
    (type_of% @XBOOLEAN.th10.{u})) ∧ ((type_of% @XBOOLEAN.th11.{u}) ∧ ((type_of% @XBOOLEAN.th12.{u})
    ∧ (type_of% @XBOOLEAN.th13.{u}))))) ∧ ((((type_of% @XBOOLEAN.th14.{u}) ∧
    (type_of% @XBOOLEAN.th15.{u})) ∧ ((type_of% @XBOOLEAN.th16.{u}) ∧ ((type_of% @XBOOLEAN.th17.{u})
    ∧ (type_of% @XBOOLEAN.th18.{u})))) ∧ (((type_of% @XBOOLEAN.th19.{u}) ∧
    ((type_of% @XBOOLEAN.th20.{u}) ∧ (type_of% @XBOOLEAN.th21.{u}))) ∧
    ((type_of% @XBOOLEAN.th22.{u}) ∧ ((type_of% @XBOOLEAN.th23.{u}) ∧
    (type_of% @XBOOLEAN.th24.{u}))))))) ∧ ((((((type_of% @XBOOLEAN.th25.{u}) ∧
    (type_of% @XBOOLEAN.th26.{u})) ∧ ((type_of% @XBOOLEAN.th27.{u}) ∧ ((type_of% @XBOOLEAN.th28.{u})
    ∧ (type_of% @XBOOLEAN.th29.{u})))) ∧ (((type_of% @XBOOLEAN.th30.{u}) ∧
    (type_of% @XBOOLEAN.th31.{u})) ∧ ((type_of% @XBOOLEAN.th32.{u}) ∧ ((type_of% @XBOOLEAN.th33.{u})
    ∧ (type_of% @XBOOLEAN.th34.{u}))))) ∧ ((((type_of% @XBOOLEAN.th35.{u}) ∧
    (type_of% @XBOOLEAN.th36.{u})) ∧ ((type_of% @XBOOLEAN.th37.{u}) ∧ ((type_of% @XBOOLEAN.th38.{u})
    ∧ (type_of% @XBOOLEAN.th39.{u})))) ∧ (((type_of% @XBOOLEAN.th40.{u}) ∧
    (type_of% @XBOOLEAN.th41.{u})) ∧ ((type_of% @XBOOLEAN.th42.{u}) ∧ ((type_of% @XBOOLEAN.th43.{u})
    ∧ (type_of% @XBOOLEAN.th44.{u})))))) ∧ (((((type_of% @XBOOLEAN.th45.{u}) ∧
    (type_of% @XBOOLEAN.th46.{u})) ∧ ((type_of% @XBOOLEAN.th47.{u}) ∧ ((type_of% @XBOOLEAN.th48.{u})
    ∧ (type_of% @XBOOLEAN.th49.{u})))) ∧ (((type_of% @XBOOLEAN.th50.{u}) ∧
    (type_of% @XBOOLEAN.th51.{u})) ∧ ((type_of% @XBOOLEAN.th52.{u}) ∧ ((type_of% @XBOOLEAN.th53.{u})
    ∧ (type_of% @XBOOLEAN.th54.{u}))))) ∧ ((((type_of% @XBOOLEAN.th55.{u}) ∧
    (type_of% @XBOOLEAN.th56.{u})) ∧ ((type_of% @XBOOLEAN.th57.{u}) ∧ ((type_of% @XBOOLEAN.th58.{u})
    ∧ (type_of% @XBOOLEAN.th59.{u})))) ∧ (((type_of% @XBOOLEAN.th60.{u}) ∧
    ((type_of% @XBOOLEAN.th61.{u}) ∧ (type_of% @XBOOLEAN.th62.{u}))) ∧
    ((type_of% @XBOOLEAN.th63.{u}) ∧ ((type_of% @XBOOLEAN.th64.{u}) ∧
    (type_of% @XBOOLEAN.th65.{u})))))))) ∧ (((((((type_of% @XBOOLEAN.th66.{u}) ∧
    (type_of% @XBOOLEAN.th67.{u})) ∧ ((type_of% @XBOOLEAN.th68.{u}) ∧ ((type_of% @XBOOLEAN.th69.{u})
    ∧ (type_of% @XBOOLEAN.th70.{u})))) ∧ (((type_of% @XBOOLEAN.th71.{u}) ∧
    (type_of% @XBOOLEAN.th72.{u})) ∧ ((type_of% @XBOOLEAN.th73.{u}) ∧ ((type_of% @XBOOLEAN.th74.{u})
    ∧ (type_of% @XBOOLEAN.th75.{u}))))) ∧ ((((type_of% @XBOOLEAN.th76.{u}) ∧
    (type_of% @XBOOLEAN.th77.{u})) ∧ ((type_of% @XBOOLEAN.th78.{u}) ∧ ((type_of% @XBOOLEAN.th79.{u})
    ∧ (type_of% @XBOOLEAN.th80.{u})))) ∧ (((type_of% @XBOOLEAN.th81.{u}) ∧
    (type_of% @XBOOLEAN.th82.{u})) ∧ ((type_of% @XBOOLEAN.th83.{u}) ∧ ((type_of% @XBOOLEAN.th84.{u})
    ∧ (type_of% @XBOOLEAN.th85.{u})))))) ∧ (((((type_of% @XBOOLEAN.th86.{u}) ∧
    (type_of% @XBOOLEAN.th87.{u})) ∧ ((type_of% @XBOOLEAN.th88.{u}) ∧ ((type_of% @XBOOLEAN.th89.{u})
    ∧ (type_of% @XBOOLEAN.th90.{u})))) ∧ (((type_of% @XBOOLEAN.th91.{u}) ∧
    (type_of% @XBOOLEAN.th92.{u})) ∧ ((type_of% @XBOOLEAN.th93.{u}) ∧ ((type_of% @XBOOLEAN.th94.{u})
    ∧ (type_of% @XBOOLEAN.th95.{u}))))) ∧ ((((type_of% @XBOOLEAN.th96.{u}) ∧
    (type_of% @XBOOLEAN.th97.{u})) ∧ ((type_of% @XBOOLEAN.th98.{u}) ∧ ((type_of% @XBOOLEAN.th99.{u})
    ∧ (type_of% @XBOOLEAN.th100.{u})))) ∧ (((type_of% @XBOOLEAN.th101.{u}) ∧
    ((type_of% @XBOOLEAN.th102.{u}) ∧ (type_of% @XBOOLEAN.th103.{u}))) ∧
    ((type_of% @XBOOLEAN.th104.{u}) ∧ ((type_of% @XBOOLEAN.th105.{u}) ∧
    (type_of% @XBOOLEAN.th106.{u}))))))) ∧ ((((((type_of% @XBOOLEAN.th107.{u}) ∧
    (type_of% @XBOOLEAN.th108.{u})) ∧ ((type_of% @XBOOLEAN.th109.{u}) ∧
    ((type_of% @XBOOLEAN.th110.{u}) ∧ (type_of% @XBOOLEAN.th111.{u})))) ∧
    (((type_of% @XBOOLEAN.th112.{u}) ∧ (type_of% @XBOOLEAN.th113.{u})) ∧
    ((type_of% @XBOOLEAN.th114.{u}) ∧ ((type_of% @XBOOLEAN.th115.{u}) ∧
    (type_of% @XBOOLEAN.th116.{u}))))) ∧ ((((type_of% @XBOOLEAN.th117.{u}) ∧
    (type_of% @XBOOLEAN.th118.{u})) ∧ ((type_of% @XBOOLEAN.th119.{u}) ∧
    ((type_of% @XBOOLEAN.th120.{u}) ∧ (type_of% @XBOOLEAN.th121.{u})))) ∧
    (((type_of% @XBOOLEAN.th122.{u}) ∧ (type_of% @XBOOLEAN.th123.{u})) ∧
    ((type_of% @XBOOLEAN.th124.{u}) ∧ ((type_of% @XBOOLEAN.th125.{u}) ∧
    (type_of% @XBOOLEAN.th126.{u})))))) ∧ (((((type_of% @XBOOLEAN.th127.{u}) ∧
    (type_of% @XBOOLEAN.th128.{u})) ∧ ((type_of% @XBOOLEAN.th129.{u}) ∧
    ((type_of% @XBOOLEAN.th130.{u}) ∧ (type_of% @XBOOLEAN.th131.{u})))) ∧
    (((type_of% @XBOOLEAN.th132.{u}) ∧ (type_of% @XBOOLEAN.th133.{u})) ∧
    ((type_of% @XBOOLEAN.th134.{u}) ∧ ((type_of% @XBOOLEAN.th135.{u}) ∧
    (type_of% @XBOOLEAN.th136.{u}))))) ∧ ((((type_of% @XBOOLEAN.th137.{u}) ∧
    (type_of% @XBOOLEAN.th138.{u})) ∧ ((type_of% @XBOOLEAN.th139.{u}) ∧
    ((type_of% @XBOOLEAN.th140.{u}) ∧ (type_of% @XBOOLEAN.th141.{u})))) ∧
    (((type_of% @XBOOLEAN.th142.{u}) ∧ ((type_of% @XBOOLEAN.th143.{u}) ∧
    (type_of% @XBOOLEAN.th144.{u}))) ∧ ((type_of% @XBOOLEAN.th145.{u}) ∧
    ((type_of% @XBOOLEAN.th146.{u}) ∧ (type_of% @XBOOLEAN.th147.{u}))))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro
    @XBOOLEAN.TRUE_isBoolean.{u} @XBOOLEAN.exists_boolean.{u}) (And.intro
    @XBOOLEAN.boolean_isNatural.{u} (And.intro @XBOOLEAN.bnot_involutive.{u}
    @XBOOLEAN.band_comm.{u}))) (And.intro (And.intro @XBOOLEAN.bor_isBoolean.{u}
    @XBOOLEAN.bor_comm.{u}) (And.intro @XBOOLEAN.bimp_isBoolean.{u} (And.intro
    @XBOOLEAN.biff_isBoolean.{u} @XBOOLEAN.biff_comm.{u})))) (And.intro (And.intro (And.intro
    @XBOOLEAN.bnand_isBoolean.{u} @XBOOLEAN.bnand_comm.{u}) (And.intro @XBOOLEAN.bnor_isBoolean.{u}
    (And.intro @XBOOLEAN.bnor_comm.{u} @XBOOLEAN.bxor_isBoolean.{u}))) (And.intro (And.intro
    @XBOOLEAN.bxor_comm.{u} @XBOOLEAN.bdiff_isBoolean.{u}) (And.intro @XBOOLEAN.th1.{u} (And.intro
    @XBOOLEAN.th2.{u} @XBOOLEAN.th3.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @XBOOLEAN.th4.{u} @XBOOLEAN.th5.{u}) (And.intro @XBOOLEAN.th6.{u} (And.intro @XBOOLEAN.th7.{u}
    @XBOOLEAN.th8.{u}))) (And.intro (And.intro @XBOOLEAN.th9.{u} @XBOOLEAN.th10.{u}) (And.intro
    @XBOOLEAN.th11.{u} (And.intro @XBOOLEAN.th12.{u} @XBOOLEAN.th13.{u})))) (And.intro (And.intro
    (And.intro @XBOOLEAN.th14.{u} @XBOOLEAN.th15.{u}) (And.intro @XBOOLEAN.th16.{u} (And.intro
    @XBOOLEAN.th17.{u} @XBOOLEAN.th18.{u}))) (And.intro (And.intro @XBOOLEAN.th19.{u} (And.intro
    @XBOOLEAN.th20.{u} @XBOOLEAN.th21.{u})) (And.intro @XBOOLEAN.th22.{u} (And.intro
    @XBOOLEAN.th23.{u} @XBOOLEAN.th24.{u})))))) (And.intro (And.intro (And.intro (And.intro
    (And.intro @XBOOLEAN.th25.{u} @XBOOLEAN.th26.{u}) (And.intro @XBOOLEAN.th27.{u} (And.intro
    @XBOOLEAN.th28.{u} @XBOOLEAN.th29.{u}))) (And.intro (And.intro @XBOOLEAN.th30.{u}
    @XBOOLEAN.th31.{u}) (And.intro @XBOOLEAN.th32.{u} (And.intro @XBOOLEAN.th33.{u}
    @XBOOLEAN.th34.{u})))) (And.intro (And.intro (And.intro @XBOOLEAN.th35.{u} @XBOOLEAN.th36.{u})
    (And.intro @XBOOLEAN.th37.{u} (And.intro @XBOOLEAN.th38.{u} @XBOOLEAN.th39.{u}))) (And.intro
    (And.intro @XBOOLEAN.th40.{u} @XBOOLEAN.th41.{u}) (And.intro @XBOOLEAN.th42.{u} (And.intro
    @XBOOLEAN.th43.{u} @XBOOLEAN.th44.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @XBOOLEAN.th45.{u} @XBOOLEAN.th46.{u}) (And.intro @XBOOLEAN.th47.{u} (And.intro
    @XBOOLEAN.th48.{u} @XBOOLEAN.th49.{u}))) (And.intro (And.intro @XBOOLEAN.th50.{u}
    @XBOOLEAN.th51.{u}) (And.intro @XBOOLEAN.th52.{u} (And.intro @XBOOLEAN.th53.{u}
    @XBOOLEAN.th54.{u})))) (And.intro (And.intro (And.intro @XBOOLEAN.th55.{u} @XBOOLEAN.th56.{u})
    (And.intro @XBOOLEAN.th57.{u} (And.intro @XBOOLEAN.th58.{u} @XBOOLEAN.th59.{u}))) (And.intro
    (And.intro @XBOOLEAN.th60.{u} (And.intro @XBOOLEAN.th61.{u} @XBOOLEAN.th62.{u})) (And.intro
    @XBOOLEAN.th63.{u} (And.intro @XBOOLEAN.th64.{u} @XBOOLEAN.th65.{u}))))))) (And.intro (And.intro
    (And.intro (And.intro (And.intro (And.intro @XBOOLEAN.th66.{u} @XBOOLEAN.th67.{u}) (And.intro
    @XBOOLEAN.th68.{u} (And.intro @XBOOLEAN.th69.{u} @XBOOLEAN.th70.{u}))) (And.intro (And.intro
    @XBOOLEAN.th71.{u} @XBOOLEAN.th72.{u}) (And.intro @XBOOLEAN.th73.{u} (And.intro
    @XBOOLEAN.th74.{u} @XBOOLEAN.th75.{u})))) (And.intro (And.intro (And.intro @XBOOLEAN.th76.{u}
    @XBOOLEAN.th77.{u}) (And.intro @XBOOLEAN.th78.{u} (And.intro @XBOOLEAN.th79.{u}
    @XBOOLEAN.th80.{u}))) (And.intro (And.intro @XBOOLEAN.th81.{u} @XBOOLEAN.th82.{u}) (And.intro
    @XBOOLEAN.th83.{u} (And.intro @XBOOLEAN.th84.{u} @XBOOLEAN.th85.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @XBOOLEAN.th86.{u} @XBOOLEAN.th87.{u}) (And.intro @XBOOLEAN.th88.{u}
    (And.intro @XBOOLEAN.th89.{u} @XBOOLEAN.th90.{u}))) (And.intro (And.intro @XBOOLEAN.th91.{u}
    @XBOOLEAN.th92.{u}) (And.intro @XBOOLEAN.th93.{u} (And.intro @XBOOLEAN.th94.{u}
    @XBOOLEAN.th95.{u})))) (And.intro (And.intro (And.intro @XBOOLEAN.th96.{u} @XBOOLEAN.th97.{u})
    (And.intro @XBOOLEAN.th98.{u} (And.intro @XBOOLEAN.th99.{u} @XBOOLEAN.th100.{u}))) (And.intro
    (And.intro @XBOOLEAN.th101.{u} (And.intro @XBOOLEAN.th102.{u} @XBOOLEAN.th103.{u})) (And.intro
    @XBOOLEAN.th104.{u} (And.intro @XBOOLEAN.th105.{u} @XBOOLEAN.th106.{u})))))) (And.intro
    (And.intro (And.intro (And.intro (And.intro @XBOOLEAN.th107.{u} @XBOOLEAN.th108.{u}) (And.intro
    @XBOOLEAN.th109.{u} (And.intro @XBOOLEAN.th110.{u} @XBOOLEAN.th111.{u}))) (And.intro (And.intro
    @XBOOLEAN.th112.{u} @XBOOLEAN.th113.{u}) (And.intro @XBOOLEAN.th114.{u} (And.intro
    @XBOOLEAN.th115.{u} @XBOOLEAN.th116.{u})))) (And.intro (And.intro (And.intro @XBOOLEAN.th117.{u}
    @XBOOLEAN.th118.{u}) (And.intro @XBOOLEAN.th119.{u} (And.intro @XBOOLEAN.th120.{u}
    @XBOOLEAN.th121.{u}))) (And.intro (And.intro @XBOOLEAN.th122.{u} @XBOOLEAN.th123.{u}) (And.intro
    @XBOOLEAN.th124.{u} (And.intro @XBOOLEAN.th125.{u} @XBOOLEAN.th126.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @XBOOLEAN.th127.{u} @XBOOLEAN.th128.{u}) (And.intro
    @XBOOLEAN.th129.{u} (And.intro @XBOOLEAN.th130.{u} @XBOOLEAN.th131.{u}))) (And.intro (And.intro
    @XBOOLEAN.th132.{u} @XBOOLEAN.th133.{u}) (And.intro @XBOOLEAN.th134.{u} (And.intro
    @XBOOLEAN.th135.{u} @XBOOLEAN.th136.{u})))) (And.intro (And.intro (And.intro @XBOOLEAN.th137.{u}
    @XBOOLEAN.th138.{u}) (And.intro @XBOOLEAN.th139.{u} (And.intro @XBOOLEAN.th140.{u}
    @XBOOLEAN.th141.{u}))) (And.intro (And.intro @XBOOLEAN.th142.{u} (And.intro @XBOOLEAN.th143.{u}
    @XBOOLEAN.th144.{u})) (And.intro @XBOOLEAN.th145.{u} (And.intro @XBOOLEAN.th146.{u}
    @XBOOLEAN.th147.{u}))))))))

/-- Conjunction of the 38 frontier theorems of EQREL_1. -/
theorem article_EQREL_1 : ((((((type_of% @EQREL_1.nabla_isReflexive.{u}) ∧
    (type_of% @EQREL_1.th1.{u})) ∧ ((type_of% @EQREL_1.th8.{u}) ∧ (type_of% @EQREL_1.th15.{u}))) ∧
    (((type_of% @EQREL_1.th16.{u}) ∧ (type_of% @EQREL_1.th17.{u})) ∧ ((type_of% @EQREL_1.th21.{u}) ∧
    ((type_of% @EQREL_1.th30.{u}) ∧ (type_of% @EQREL_1.th31.{u}))))) ∧
    ((((type_of% @EQREL_1.th32.{u}) ∧ (type_of% @EQREL_1.partition_withNonemptyElements.{u})) ∧
    ((type_of% @EQREL_1.th38.{u}) ∧ ((type_of% @EQREL_1.th39.{u}) ∧
    (type_of% @EQREL_1.exists_nonempty_partFamily.{u})))) ∧ (((type_of% @EQREL_1.th42.{u}) ∧
    (type_of% @EQREL_1.def8.{u})) ∧ ((type_of% @EQREL_1.th44.{u}) ∧ ((type_of% @EQREL_1.th45.{u}) ∧
    (type_of% @EQREL_1.th46.{u})))))) ∧ (((((type_of% @EQREL_1.th51.{u}) ∧
    (type_of% @EQREL_1.th52.{u})) ∧ ((type_of% @EQREL_1.th53.{u}) ∧ (type_of% @EQREL_1.th54.{u}))) ∧
    (((type_of% @EQREL_1.th55.{u}) ∧ (type_of% @EQREL_1.th56.{u})) ∧ ((type_of% @EQREL_1.th57.{u}) ∧
    ((type_of% @EQREL_1.th58.{u}) ∧ (type_of% @EQREL_1.th59.{u}))))) ∧
    ((((type_of% @EQREL_1.th60.{u}) ∧ (type_of% @EQREL_1.th61.{u})) ∧ ((type_of% @EQREL_1.th62.{u})
    ∧ ((type_of% @EQREL_1.th63.{u}) ∧ (type_of% @EQREL_1.th64.{u})))) ∧
    (((type_of% @EQREL_1.th66.{u}) ∧ (type_of% @EQREL_1.th67.{u})) ∧ ((type_of% @EQREL_1.th68.{u}) ∧
    ((type_of% @EQREL_1.th69.{u}) ∧ (type_of% @EQREL_1.th70.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @EQREL_1.nabla_isReflexive.{u}
    @EQREL_1.th1.{u}) (And.intro @EQREL_1.th8.{u} @EQREL_1.th15.{u})) (And.intro (And.intro
    @EQREL_1.th16.{u} @EQREL_1.th17.{u}) (And.intro @EQREL_1.th21.{u} (And.intro @EQREL_1.th30.{u}
    @EQREL_1.th31.{u})))) (And.intro (And.intro (And.intro @EQREL_1.th32.{u}
    @EQREL_1.partition_withNonemptyElements.{u}) (And.intro @EQREL_1.th38.{u} (And.intro
    @EQREL_1.th39.{u} @EQREL_1.exists_nonempty_partFamily.{u}))) (And.intro (And.intro
    @EQREL_1.th42.{u} @EQREL_1.def8.{u}) (And.intro @EQREL_1.th44.{u} (And.intro @EQREL_1.th45.{u}
    @EQREL_1.th46.{u}))))) (And.intro (And.intro (And.intro (And.intro @EQREL_1.th51.{u}
    @EQREL_1.th52.{u}) (And.intro @EQREL_1.th53.{u} @EQREL_1.th54.{u})) (And.intro (And.intro
    @EQREL_1.th55.{u} @EQREL_1.th56.{u}) (And.intro @EQREL_1.th57.{u} (And.intro @EQREL_1.th58.{u}
    @EQREL_1.th59.{u})))) (And.intro (And.intro (And.intro @EQREL_1.th60.{u} @EQREL_1.th61.{u})
    (And.intro @EQREL_1.th62.{u} (And.intro @EQREL_1.th63.{u} @EQREL_1.th64.{u}))) (And.intro
    (And.intro @EQREL_1.th66.{u} @EQREL_1.th67.{u}) (And.intro @EQREL_1.th68.{u} (And.intro
    @EQREL_1.th69.{u} @EQREL_1.th70.{u}))))))

/-- Conjunction of the 15 frontier theorems of COMSEQ_2. -/
theorem article_COMSEQ_2 : ((((type_of% @COMSEQ_2.def2.{u}) ∧
    ((type_of% @COMSEQ_2.conj_isCDefined_total.{u}) ∧ (type_of% @COMSEQ_2.th4.{u}))) ∧
    (((type_of% @COMSEQ_2.th7.{u}) ∧ (type_of% @COMSEQ_2.bounded_exists.{u})) ∧
    ((type_of% @COMSEQ_2.convergent_exists.{u}) ∧ (type_of% @COMSEQ_2.th16.{u})))) ∧
    ((((type_of% @COMSEQ_2.th20.{u}) ∧ (type_of% @COMSEQ_2.th24.{u})) ∧
    ((type_of% @COMSEQ_2.th28.{u}) ∧ (type_of% @COMSEQ_2.nonBounded_nonConvergent.{u}))) ∧
    (((type_of% @COMSEQ_2.th32.{u}) ∧ (type_of% @COMSEQ_2.th37.{u})) ∧
    ((type_of% @COMSEQ_2.th41.{u}) ∧ (type_of% @COMSEQ_2.th45.{u}))))) :=
  (And.intro (And.intro (And.intro @COMSEQ_2.def2.{u} (And.intro @COMSEQ_2.conj_isCDefined_total.{u}
    @COMSEQ_2.th4.{u})) (And.intro (And.intro @COMSEQ_2.th7.{u} @COMSEQ_2.bounded_exists.{u})
    (And.intro @COMSEQ_2.convergent_exists.{u} @COMSEQ_2.th16.{u}))) (And.intro (And.intro
    (And.intro @COMSEQ_2.th20.{u} @COMSEQ_2.th24.{u}) (And.intro @COMSEQ_2.th28.{u}
    @COMSEQ_2.nonBounded_nonConvergent.{u})) (And.intro (And.intro @COMSEQ_2.th32.{u}
    @COMSEQ_2.th37.{u}) (And.intro @COMSEQ_2.th41.{u} @COMSEQ_2.th45.{u}))))

/-- Conjunction of the 14 frontier theorems of SEQ_2. -/
theorem article_SEQ_2 : ((((type_of% @SEQ_2.th2.{u}) ∧
    ((type_of% @SEQ_2.constant_realSequence_exists.{u}) ∧ (type_of% @SEQ_2.th23.{u}))) ∧
    (((type_of% @SEQ_2.th24.{u}) ∧ (type_of% @SEQ_2.th25.{u})) ∧ ((type_of% @SEQ_2.th26.{u}) ∧
    (type_of% @SEQ_2.th28.{u})))) ∧ (((type_of% @SEQ_2.th29.{u}) ∧ ((type_of% @SEQ_2.th30.{u}) ∧
    (type_of% @SEQ_2.th31.{u}))) ∧ (((type_of% @SEQ_2.th32.{u}) ∧ (type_of% @SEQ_2.th33.{u})) ∧
    ((type_of% @SEQ_2.th34.{u}) ∧ (type_of% @SEQ_2.th35.{u}))))) :=
  (And.intro (And.intro (And.intro @SEQ_2.th2.{u} (And.intro @SEQ_2.constant_realSequence_exists.{u}
    @SEQ_2.th23.{u})) (And.intro (And.intro @SEQ_2.th24.{u} @SEQ_2.th25.{u}) (And.intro
    @SEQ_2.th26.{u} @SEQ_2.th28.{u}))) (And.intro (And.intro @SEQ_2.th29.{u} (And.intro
    @SEQ_2.th30.{u} @SEQ_2.th31.{u})) (And.intro (And.intro @SEQ_2.th32.{u} @SEQ_2.th33.{u})
    (And.intro @SEQ_2.th34.{u} @SEQ_2.th35.{u}))))

/-- Conjunction of the 48 frontier theorems of FINSEQOP. -/
theorem article_FINSEQOP : ((((((type_of% @FINSEQOP.th2.{u}) ∧ ((type_of% @FINSEQOP.th4.{u}) ∧
    (type_of% @FINSEQOP.th5.{u}))) ∧ ((type_of% @FINSEQOP.th8.{u}) ∧ ((type_of% @FINSEQOP.th9.{u}) ∧
    (type_of% @FINSEQOP.th12.{u})))) ∧ (((type_of% @FINSEQOP.th13.{u}) ∧
    ((type_of% @FINSEQOP.th14.{u}) ∧ (type_of% @FINSEQOP.th15.{u}))) ∧
    ((type_of% @FINSEQOP.th16.{u}) ∧ ((type_of% @FINSEQOP.th18.{u}) ∧
    (type_of% @FINSEQOP.th19.{u}))))) ∧ ((((type_of% @FINSEQOP.th20.{u}) ∧
    ((type_of% @FINSEQOP.th21.{u}) ∧ (type_of% @FINSEQOP.th22.{u}))) ∧
    ((type_of% @FINSEQOP.th23.{u}) ∧ ((type_of% @FINSEQOP.th26.{u}) ∧
    (type_of% @FINSEQOP.th27.{u})))) ∧ (((type_of% @FINSEQOP.th28.{u}) ∧
    ((type_of% @FINSEQOP.th29.{u}) ∧ (type_of% @FINSEQOP.th30.{u}))) ∧
    ((type_of% @FINSEQOP.th31.{u}) ∧ ((type_of% @FINSEQOP.th32.{u}) ∧
    (type_of% @FINSEQOP.th33.{u})))))) ∧ (((((type_of% @FINSEQOP.th34.{u}) ∧
    ((type_of% @FINSEQOP.th46.{u}) ∧ (type_of% @FINSEQOP.th47.{u}))) ∧
    ((type_of% @FINSEQOP.th48.{u}) ∧ ((type_of% @FINSEQOP.th49.{u}) ∧
    (type_of% @FINSEQOP.th50.{u})))) ∧ (((type_of% @FINSEQOP.th51.{u}) ∧
    ((type_of% @FINSEQOP.th52.{u}) ∧ (type_of% @FINSEQOP.th53.{u}))) ∧
    ((type_of% @FINSEQOP.th56.{u}) ∧ ((type_of% @FINSEQOP.th57.{u}) ∧
    (type_of% @FINSEQOP.th58.{u}))))) ∧ ((((type_of% @FINSEQOP.th68.{u}) ∧
    ((type_of% @FINSEQOP.th70.{u}) ∧ (type_of% @FINSEQOP.th73.{u}))) ∧
    ((type_of% @FINSEQOP.th74.{u}) ∧ ((type_of% @FINSEQOP.th76.{u}) ∧
    (type_of% @FINSEQOP.th78.{u})))) ∧ (((type_of% @FINSEQOP.th84.{u}) ∧
    ((type_of% @FINSEQOP.th85.{u}) ∧ (type_of% @FINSEQOP.th86.{u}))) ∧
    ((type_of% @FINSEQOP.th87.{u}) ∧ ((type_of% @FINSEQOP.th88.{u}) ∧
    (type_of% @FINSEQOP.th89.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FINSEQOP.th2.{u} (And.intro
    @FINSEQOP.th4.{u} @FINSEQOP.th5.{u})) (And.intro @FINSEQOP.th8.{u} (And.intro @FINSEQOP.th9.{u}
    @FINSEQOP.th12.{u}))) (And.intro (And.intro @FINSEQOP.th13.{u} (And.intro @FINSEQOP.th14.{u}
    @FINSEQOP.th15.{u})) (And.intro @FINSEQOP.th16.{u} (And.intro @FINSEQOP.th18.{u}
    @FINSEQOP.th19.{u})))) (And.intro (And.intro (And.intro @FINSEQOP.th20.{u} (And.intro
    @FINSEQOP.th21.{u} @FINSEQOP.th22.{u})) (And.intro @FINSEQOP.th23.{u} (And.intro
    @FINSEQOP.th26.{u} @FINSEQOP.th27.{u}))) (And.intro (And.intro @FINSEQOP.th28.{u} (And.intro
    @FINSEQOP.th29.{u} @FINSEQOP.th30.{u})) (And.intro @FINSEQOP.th31.{u} (And.intro
    @FINSEQOP.th32.{u} @FINSEQOP.th33.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @FINSEQOP.th34.{u} (And.intro @FINSEQOP.th46.{u} @FINSEQOP.th47.{u})) (And.intro
    @FINSEQOP.th48.{u} (And.intro @FINSEQOP.th49.{u} @FINSEQOP.th50.{u}))) (And.intro (And.intro
    @FINSEQOP.th51.{u} (And.intro @FINSEQOP.th52.{u} @FINSEQOP.th53.{u})) (And.intro
    @FINSEQOP.th56.{u} (And.intro @FINSEQOP.th57.{u} @FINSEQOP.th58.{u})))) (And.intro (And.intro
    (And.intro @FINSEQOP.th68.{u} (And.intro @FINSEQOP.th70.{u} @FINSEQOP.th73.{u})) (And.intro
    @FINSEQOP.th74.{u} (And.intro @FINSEQOP.th76.{u} @FINSEQOP.th78.{u}))) (And.intro (And.intro
    @FINSEQOP.th84.{u} (And.intro @FINSEQOP.th85.{u} @FINSEQOP.th86.{u})) (And.intro
    @FINSEQOP.th87.{u} (And.intro @FINSEQOP.th88.{u} @FINSEQOP.th89.{u}))))))

/-- Conjunction of the 72 frontier theorems of FINSEQ_3. -/
theorem article_FINSEQ_3 : (((((((type_of% @FINSEQ_3.th6.{u}) ∧ (type_of% @FINSEQ_3.th7.{u})) ∧
    ((type_of% @FINSEQ_3.th9.{u}) ∧ (type_of% @FINSEQ_3.th11.{u}))) ∧
    (((type_of% @FINSEQ_3.th13.{u}) ∧ (type_of% @FINSEQ_3.th14.{u})) ∧
    ((type_of% @FINSEQ_3.th15.{u}) ∧ ((type_of% @FINSEQ_3.th16.{u}) ∧
    (type_of% @FINSEQ_3.th17.{u}))))) ∧ ((((type_of% @FINSEQ_3.th19.{u}) ∧
    (type_of% @FINSEQ_3.th20.{u})) ∧ ((type_of% @FINSEQ_3.th21.{u}) ∧
    (type_of% @FINSEQ_3.th26.{u}))) ∧ (((type_of% @FINSEQ_3.th32.{u}) ∧
    (type_of% @FINSEQ_3.th33.{u})) ∧ ((type_of% @FINSEQ_3.th34.{u}) ∧ ((type_of% @FINSEQ_3.th35.{u})
    ∧ (type_of% @FINSEQ_3.th36.{u})))))) ∧ (((((type_of% @FINSEQ_3.th37.{u}) ∧
    (type_of% @FINSEQ_3.th41.{u})) ∧ ((type_of% @FINSEQ_3.th43.{u}) ∧
    (type_of% @FINSEQ_3.th45.{u}))) ∧ (((type_of% @FINSEQ_3.th46.{u}) ∧
    (type_of% @FINSEQ_3.th51.{u})) ∧ ((type_of% @FINSEQ_3.th52.{u}) ∧ ((type_of% @FINSEQ_3.th56.{u})
    ∧ (type_of% @FINSEQ_3.th62.{u}))))) ∧ ((((type_of% @FINSEQ_3.th63.{u}) ∧
    (type_of% @FINSEQ_3.th64.{u})) ∧ ((type_of% @FINSEQ_3.th67.{u}) ∧
    (type_of% @FINSEQ_3.th71.{u}))) ∧ (((type_of% @FINSEQ_3.th72.{u}) ∧
    (type_of% @FINSEQ_3.th77.{u})) ∧ ((type_of% @FINSEQ_3.th78.{u}) ∧ ((type_of% @FINSEQ_3.th79.{u})
    ∧ (type_of% @FINSEQ_3.th80.{u}))))))) ∧ ((((((type_of% @FINSEQ_3.th81.{u}) ∧
    (type_of% @FINSEQ_3.th82.{u})) ∧ ((type_of% @FINSEQ_3.th84.{u}) ∧
    (type_of% @FINSEQ_3.th85.{u}))) ∧ (((type_of% @FINSEQ_3.th86.{u}) ∧
    (type_of% @FINSEQ_3.th90.{u})) ∧ ((type_of% @FINSEQ_3.th92.{u}) ∧ ((type_of% @FINSEQ_3.th97.{u})
    ∧ (type_of% @FINSEQ_3.th99.{u}))))) ∧ ((((type_of% @FINSEQ_3.th100.{u}) ∧
    (type_of% @FINSEQ_3.th102.{u})) ∧ ((type_of% @FINSEQ_3.th103.{u}) ∧
    (type_of% @FINSEQ_3.th115.{u}))) ∧ (((type_of% @FINSEQ_3.th118.{u}) ∧
    (type_of% @FINSEQ_3.th119.{u})) ∧ ((type_of% @FINSEQ_3.th120.{u}) ∧
    ((type_of% @FINSEQ_3.th121.{u}) ∧ (type_of% @FINSEQ_3.th126.{u})))))) ∧
    (((((type_of% @FINSEQ_3.th127.{u}) ∧ (type_of% @FINSEQ_3.th128.{u})) ∧
    ((type_of% @FINSEQ_3.th129.{u}) ∧ (type_of% @FINSEQ_3.th130.{u}))) ∧
    (((type_of% @FINSEQ_3.th131.{u}) ∧ (type_of% @FINSEQ_3.th134.{u})) ∧
    ((type_of% @FINSEQ_3.th137.{u}) ∧ ((type_of% @FINSEQ_3.th140.{u}) ∧
    (type_of% @FINSEQ_3.th141.{u}))))) ∧ ((((type_of% @FINSEQ_3.th143.{u}) ∧
    (type_of% @FINSEQ_3.th145.{u})) ∧ ((type_of% @FINSEQ_3.th146.{u}) ∧
    (type_of% @FINSEQ_3.th147.{u}))) ∧ (((type_of% @FINSEQ_3.th148.{u}) ∧
    (type_of% @FINSEQ_3.th149.{u})) ∧ ((type_of% @FINSEQ_3.th150.{u}) ∧
    ((type_of% @FINSEQ_3.th151.{u}) ∧ (type_of% @FINSEQ_3.th152.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @FINSEQ_3.th6.{u}
    @FINSEQ_3.th7.{u}) (And.intro @FINSEQ_3.th9.{u} @FINSEQ_3.th11.{u})) (And.intro (And.intro
    @FINSEQ_3.th13.{u} @FINSEQ_3.th14.{u}) (And.intro @FINSEQ_3.th15.{u} (And.intro
    @FINSEQ_3.th16.{u} @FINSEQ_3.th17.{u})))) (And.intro (And.intro (And.intro @FINSEQ_3.th19.{u}
    @FINSEQ_3.th20.{u}) (And.intro @FINSEQ_3.th21.{u} @FINSEQ_3.th26.{u})) (And.intro (And.intro
    @FINSEQ_3.th32.{u} @FINSEQ_3.th33.{u}) (And.intro @FINSEQ_3.th34.{u} (And.intro
    @FINSEQ_3.th35.{u} @FINSEQ_3.th36.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @FINSEQ_3.th37.{u} @FINSEQ_3.th41.{u}) (And.intro @FINSEQ_3.th43.{u} @FINSEQ_3.th45.{u}))
    (And.intro (And.intro @FINSEQ_3.th46.{u} @FINSEQ_3.th51.{u}) (And.intro @FINSEQ_3.th52.{u}
    (And.intro @FINSEQ_3.th56.{u} @FINSEQ_3.th62.{u})))) (And.intro (And.intro (And.intro
    @FINSEQ_3.th63.{u} @FINSEQ_3.th64.{u}) (And.intro @FINSEQ_3.th67.{u} @FINSEQ_3.th71.{u}))
    (And.intro (And.intro @FINSEQ_3.th72.{u} @FINSEQ_3.th77.{u}) (And.intro @FINSEQ_3.th78.{u}
    (And.intro @FINSEQ_3.th79.{u} @FINSEQ_3.th80.{u})))))) (And.intro (And.intro (And.intro
    (And.intro (And.intro @FINSEQ_3.th81.{u} @FINSEQ_3.th82.{u}) (And.intro @FINSEQ_3.th84.{u}
    @FINSEQ_3.th85.{u})) (And.intro (And.intro @FINSEQ_3.th86.{u} @FINSEQ_3.th90.{u}) (And.intro
    @FINSEQ_3.th92.{u} (And.intro @FINSEQ_3.th97.{u} @FINSEQ_3.th99.{u})))) (And.intro (And.intro
    (And.intro @FINSEQ_3.th100.{u} @FINSEQ_3.th102.{u}) (And.intro @FINSEQ_3.th103.{u}
    @FINSEQ_3.th115.{u})) (And.intro (And.intro @FINSEQ_3.th118.{u} @FINSEQ_3.th119.{u}) (And.intro
    @FINSEQ_3.th120.{u} (And.intro @FINSEQ_3.th121.{u} @FINSEQ_3.th126.{u}))))) (And.intro
    (And.intro (And.intro (And.intro @FINSEQ_3.th127.{u} @FINSEQ_3.th128.{u}) (And.intro
    @FINSEQ_3.th129.{u} @FINSEQ_3.th130.{u})) (And.intro (And.intro @FINSEQ_3.th131.{u}
    @FINSEQ_3.th134.{u}) (And.intro @FINSEQ_3.th137.{u} (And.intro @FINSEQ_3.th140.{u}
    @FINSEQ_3.th141.{u})))) (And.intro (And.intro (And.intro @FINSEQ_3.th143.{u}
    @FINSEQ_3.th145.{u}) (And.intro @FINSEQ_3.th146.{u} @FINSEQ_3.th147.{u})) (And.intro (And.intro
    @FINSEQ_3.th148.{u} @FINSEQ_3.th149.{u}) (And.intro @FINSEQ_3.th150.{u} (And.intro
    @FINSEQ_3.th151.{u} @FINSEQ_3.th152.{u})))))))

/-- Conjunction of the 28 frontier theorems of MARGREL1. -/
theorem article_MARGREL1 : (((((type_of% @MARGREL1.mapsTo_isFunctionOf.{u}) ∧
    ((type_of% @MARGREL1.th1.{u}) ∧ (type_of% @MARGREL1.th2.{u}))) ∧
    (((type_of% @MARGREL1.sch_relexist.{u}) ∧ (type_of% @MARGREL1.th3.{u})) ∧
    ((type_of% @MARGREL1.def3_isNatural.{u}) ∧ (type_of% @MARGREL1.def3_unique.{u})))) ∧
    (((type_of% @MARGREL1.th4.{u}) ∧ ((type_of% @MARGREL1.th5.{u}) ∧ (type_of% @MARGREL1.th6.{u})))
    ∧ (((type_of% @MARGREL1.th8.{u}) ∧ (type_of% @MARGREL1.def8.{u})) ∧
    ((type_of% @MARGREL1.sch_relDexist.{u}) ∧ (type_of% @MARGREL1.th9.{u}))))) ∧
    ((((type_of% @MARGREL1.def10.{u}) ∧ ((type_of% @MARGREL1.sch_relDexist2.{u}) ∧
    (type_of% @MARGREL1.def11.{u}))) ∧ (((type_of% @MARGREL1.def13.{u}) ∧
    (type_of% @MARGREL1.th11.{u})) ∧ ((type_of% @MARGREL1.th13.{u}) ∧
    (type_of% @MARGREL1.th14.{u})))) ∧ (((type_of% @MARGREL1.th15.{u}) ∧
    ((type_of% @MARGREL1.th16.{u}) ∧ (type_of% @MARGREL1.def15.{u}))) ∧
    (((type_of% @MARGREL1.fand_comm.{u}) ∧ (type_of% @MARGREL1.def19.{u})) ∧
    ((type_of% @MARGREL1.def20.{u}) ∧ (type_of% @MARGREL1.def26_exists.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MARGREL1.mapsTo_isFunctionOf.{u} (And.intro
    @MARGREL1.th1.{u} @MARGREL1.th2.{u})) (And.intro (And.intro @MARGREL1.sch_relexist.{u}
    @MARGREL1.th3.{u}) (And.intro @MARGREL1.def3_isNatural.{u} @MARGREL1.def3_unique.{u})))
    (And.intro (And.intro @MARGREL1.th4.{u} (And.intro @MARGREL1.th5.{u} @MARGREL1.th6.{u}))
    (And.intro (And.intro @MARGREL1.th8.{u} @MARGREL1.def8.{u}) (And.intro
    @MARGREL1.sch_relDexist.{u} @MARGREL1.th9.{u})))) (And.intro (And.intro (And.intro
    @MARGREL1.def10.{u} (And.intro @MARGREL1.sch_relDexist2.{u} @MARGREL1.def11.{u})) (And.intro
    (And.intro @MARGREL1.def13.{u} @MARGREL1.th11.{u}) (And.intro @MARGREL1.th13.{u}
    @MARGREL1.th14.{u}))) (And.intro (And.intro @MARGREL1.th15.{u} (And.intro @MARGREL1.th16.{u}
    @MARGREL1.def15.{u})) (And.intro (And.intro @MARGREL1.fand_comm.{u} @MARGREL1.def19.{u})
    (And.intro @MARGREL1.def20.{u} @MARGREL1.def26_exists.{u})))))

/-- Conjunction of the 26 frontier theorems of TOLER_1. -/
theorem article_TOLER_1 : (((((type_of% @TOLER_1.th1.{u}) ∧ ((type_of% @TOLER_1.th4.{u}) ∧
    (type_of% @TOLER_1.th5.{u}))) ∧ ((type_of% @TOLER_1.th6.{u}) ∧ ((type_of% @TOLER_1.th7.{u}) ∧
    (type_of% @TOLER_1.th11.{u})))) ∧ (((type_of% @TOLER_1.th12.{u}) ∧ ((type_of% @TOLER_1.th13.{u})
    ∧ (type_of% @TOLER_1.th14.{u}))) ∧ (((type_of% @TOLER_1.th17.{u}) ∧
    (type_of% @TOLER_1.th22.{u})) ∧ ((type_of% @TOLER_1.th23.{u}) ∧ (type_of% @TOLER_1.th24.{u})))))
    ∧ ((((type_of% @TOLER_1.th26.{u}) ∧ ((type_of% @TOLER_1.th28.{u}) ∧
    (type_of% @TOLER_1.th29.{u}))) ∧ ((type_of% @TOLER_1.th31.{u}) ∧ ((type_of% @TOLER_1.th32.{u}) ∧
    (type_of% @TOLER_1.th33.{u})))) ∧ (((type_of% @TOLER_1.th34.{u}) ∧ ((type_of% @TOLER_1.th35.{u})
    ∧ (type_of% @TOLER_1.th36.{u}))) ∧ (((type_of% @TOLER_1.th37.{u}) ∧
    (type_of% @TOLER_1.th38.{u})) ∧ ((type_of% @TOLER_1.th39.{u}) ∧
    (type_of% @TOLER_1.th40.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TOLER_1.th1.{u} (And.intro @TOLER_1.th4.{u}
    @TOLER_1.th5.{u})) (And.intro @TOLER_1.th6.{u} (And.intro @TOLER_1.th7.{u} @TOLER_1.th11.{u})))
    (And.intro (And.intro @TOLER_1.th12.{u} (And.intro @TOLER_1.th13.{u} @TOLER_1.th14.{u}))
    (And.intro (And.intro @TOLER_1.th17.{u} @TOLER_1.th22.{u}) (And.intro @TOLER_1.th23.{u}
    @TOLER_1.th24.{u})))) (And.intro (And.intro (And.intro @TOLER_1.th26.{u} (And.intro
    @TOLER_1.th28.{u} @TOLER_1.th29.{u})) (And.intro @TOLER_1.th31.{u} (And.intro @TOLER_1.th32.{u}
    @TOLER_1.th33.{u}))) (And.intro (And.intro @TOLER_1.th34.{u} (And.intro @TOLER_1.th35.{u}
    @TOLER_1.th36.{u})) (And.intro (And.intro @TOLER_1.th37.{u} @TOLER_1.th38.{u}) (And.intro
    @TOLER_1.th39.{u} @TOLER_1.th40.{u})))))

/-- Conjunction of the 23 frontier theorems of TREES_1. -/
theorem article_TREES_1 : (((((type_of% @TREES_1.th4.{u}) ∧ (type_of% @TREES_1.th6.{u})) ∧
    ((type_of% @TREES_1.th7.{u}) ∧ ((type_of% @TREES_1.th14.{u}) ∧ (type_of% @TREES_1.th17.{u})))) ∧
    (((type_of% @TREES_1.th26.{u}) ∧ ((type_of% @TREES_1.th27.{u}) ∧ (type_of% @TREES_1.th32.{u})))
    ∧ ((type_of% @TREES_1.th33.{u}) ∧ ((type_of% @TREES_1.th35.{u}) ∧
    (type_of% @TREES_1.th40.{u}))))) ∧ ((((type_of% @TREES_1.th41.{u}) ∧
    ((type_of% @TREES_1.th44.{u}) ∧ (type_of% @TREES_1.th45.{u}))) ∧ ((type_of% @TREES_1.th46.{u}) ∧
    ((type_of% @TREES_1.th47.{u}) ∧ (type_of% @TREES_1.th49.{u})))) ∧ (((type_of% @TREES_1.th50.{u})
    ∧ ((type_of% @TREES_1.th51.{u}) ∧ (type_of% @TREES_1.th52.{u}))) ∧ ((type_of% @TREES_1.th53.{u})
    ∧ ((type_of% @TREES_1.th55.{u}) ∧ (type_of% @TREES_1.th56.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TREES_1.th4.{u} @TREES_1.th6.{u}) (And.intro
    @TREES_1.th7.{u} (And.intro @TREES_1.th14.{u} @TREES_1.th17.{u}))) (And.intro (And.intro
    @TREES_1.th26.{u} (And.intro @TREES_1.th27.{u} @TREES_1.th32.{u})) (And.intro @TREES_1.th33.{u}
    (And.intro @TREES_1.th35.{u} @TREES_1.th40.{u})))) (And.intro (And.intro (And.intro
    @TREES_1.th41.{u} (And.intro @TREES_1.th44.{u} @TREES_1.th45.{u})) (And.intro @TREES_1.th46.{u}
    (And.intro @TREES_1.th47.{u} @TREES_1.th49.{u}))) (And.intro (And.intro @TREES_1.th50.{u}
    (And.intro @TREES_1.th51.{u} @TREES_1.th52.{u})) (And.intro @TREES_1.th53.{u} (And.intro
    @TREES_1.th55.{u} @TREES_1.th56.{u})))))

/-- Conjunction of the 42 frontier theorems of FINSEQ_4. -/
theorem article_FINSEQ_4 : ((((((type_of% @FINSEQ_4.th4.{u}) ∧ (type_of% @FINSEQ_4.th10.{u})) ∧
    ((type_of% @FINSEQ_4.th12.{u}) ∧ ((type_of% @FINSEQ_4.th13.{u}) ∧
    (type_of% @FINSEQ_4.th14.{u})))) ∧ (((type_of% @FINSEQ_4.th16.{u}) ∧
    (type_of% @FINSEQ_4.th17.{u})) ∧ ((type_of% @FINSEQ_4.th18.{u}) ∧ ((type_of% @FINSEQ_4.th29.{u})
    ∧ (type_of% @FINSEQ_4.th32.{u}))))) ∧ ((((type_of% @FINSEQ_4.th40.{u}) ∧
    (type_of% @FINSEQ_4.th41.{u})) ∧ ((type_of% @FINSEQ_4.th46.{u}) ∧ ((type_of% @FINSEQ_4.th48.{u})
    ∧ (type_of% @FINSEQ_4.th49.{u})))) ∧ (((type_of% @FINSEQ_4.th50.{u}) ∧
    ((type_of% @FINSEQ_4.th52.{u}) ∧ (type_of% @FINSEQ_4.th53.{u}))) ∧
    ((type_of% @FINSEQ_4.th56.{u}) ∧ ((type_of% @FINSEQ_4.th57.{u}) ∧
    (type_of% @FINSEQ_4.th60.{u})))))) ∧ (((((type_of% @FINSEQ_4.th61.{u}) ∧
    (type_of% @FINSEQ_4.th63.{u})) ∧ ((type_of% @FINSEQ_4.th65.{u}) ∧ ((type_of% @FINSEQ_4.th66.{u})
    ∧ (type_of% @FINSEQ_4.th69.{u})))) ∧ (((type_of% @FINSEQ_4.th71.{u}) ∧
    (type_of% @FINSEQ_4.th72.{u})) ∧ ((type_of% @FINSEQ_4.quintSeq_isFinSequenceOf.{u}) ∧
    ((type_of% @FINSEQ_4.th75.{u}) ∧ (type_of% @FINSEQ_4.th80.{u}))))) ∧
    ((((type_of% @FINSEQ_4.th81.{u}) ∧ (type_of% @FINSEQ_4.sch_Sch1.{u})) ∧
    ((type_of% @FINSEQ_4.th82.{u}) ∧ ((type_of% @FINSEQ_4.th83.{u}) ∧
    (type_of% @FINSEQ_4.sch_PiLambdaD.{u})))) ∧ (((type_of% @FINSEQ_4.th84.{u}) ∧
    ((type_of% @FINSEQ_4.th85.{u}) ∧ (type_of% @FINSEQ_4.th86.{u}))) ∧
    ((type_of% @FINSEQ_4.th88.{u}) ∧ ((type_of% @FINSEQ_4.th89.{u}) ∧
    (type_of% @FINSEQ_4.th91.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @FINSEQ_4.th4.{u} @FINSEQ_4.th10.{u})
    (And.intro @FINSEQ_4.th12.{u} (And.intro @FINSEQ_4.th13.{u} @FINSEQ_4.th14.{u}))) (And.intro
    (And.intro @FINSEQ_4.th16.{u} @FINSEQ_4.th17.{u}) (And.intro @FINSEQ_4.th18.{u} (And.intro
    @FINSEQ_4.th29.{u} @FINSEQ_4.th32.{u})))) (And.intro (And.intro (And.intro @FINSEQ_4.th40.{u}
    @FINSEQ_4.th41.{u}) (And.intro @FINSEQ_4.th46.{u} (And.intro @FINSEQ_4.th48.{u}
    @FINSEQ_4.th49.{u}))) (And.intro (And.intro @FINSEQ_4.th50.{u} (And.intro @FINSEQ_4.th52.{u}
    @FINSEQ_4.th53.{u})) (And.intro @FINSEQ_4.th56.{u} (And.intro @FINSEQ_4.th57.{u}
    @FINSEQ_4.th60.{u}))))) (And.intro (And.intro (And.intro (And.intro @FINSEQ_4.th61.{u}
    @FINSEQ_4.th63.{u}) (And.intro @FINSEQ_4.th65.{u} (And.intro @FINSEQ_4.th66.{u}
    @FINSEQ_4.th69.{u}))) (And.intro (And.intro @FINSEQ_4.th71.{u} @FINSEQ_4.th72.{u}) (And.intro
    @FINSEQ_4.quintSeq_isFinSequenceOf.{u} (And.intro @FINSEQ_4.th75.{u} @FINSEQ_4.th80.{u}))))
    (And.intro (And.intro (And.intro @FINSEQ_4.th81.{u} @FINSEQ_4.sch_Sch1.{u}) (And.intro
    @FINSEQ_4.th82.{u} (And.intro @FINSEQ_4.th83.{u} @FINSEQ_4.sch_PiLambdaD.{u}))) (And.intro
    (And.intro @FINSEQ_4.th84.{u} (And.intro @FINSEQ_4.th85.{u} @FINSEQ_4.th86.{u})) (And.intro
    @FINSEQ_4.th88.{u} (And.intro @FINSEQ_4.th89.{u} @FINSEQ_4.th91.{u}))))))

end MizarCCL.Capstone
