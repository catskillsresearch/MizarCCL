module

public import MizarCCL.Capstone.Articles1
public import MizarCCL.Capstone.Articles2
public import MizarCCL.Capstone.Articles3
public import MizarCCL.Capstone.Articles4

@[expose] public section

/-!
# Article family capstones

Level 2 of the MizarCCL capstone pyramid.
-/

namespace MizarCCL.Capstone

universe u v w x y

/-- Article family HIDDEN. Capstone combining 1 preceding capstone. -/
theorem family_HIDDEN : (type_of% @article_HIDDEN.{u}) :=
  @article_HIDDEN.{u}

/-- Article family TARSKI. Capstone combining 1 preceding capstone. -/
theorem family_TARSKI : (type_of% @article_TARSKI.{u}) :=
  @article_TARSKI.{u}

/-- Article family XBOOLE. Capstone combining 2 preceding capstones. -/
theorem family_XBOOLE : ((type_of% @article_XBOOLE_0.{u}) ∧ (type_of% @article_XBOOLE_1.{u})) :=
  (And.intro @article_XBOOLE_0.{u} @article_XBOOLE_1.{u})

/-- Article family ENUMSET. Capstone combining 1 preceding capstone. -/
theorem family_ENUMSET : (type_of% @article_ENUMSET1.{u}) :=
  @article_ENUMSET1.{u}

/-- Article family XTUPLE. Capstone combining 1 preceding capstone. -/
theorem family_XTUPLE : (type_of% @article_XTUPLE_0.{u}) :=
  @article_XTUPLE_0.{u}

/-- Article family XREGULAR. Capstone combining 1 preceding capstone. -/
theorem family_XREGULAR : (type_of% @article_XREGULAR.{u}) :=
  @article_XREGULAR.{u}

/-- Article family ZFMISC. Capstone combining 1 preceding capstone. -/
theorem family_ZFMISC : (type_of% @article_ZFMISC_1.{u}) :=
  @article_ZFMISC_1.{u}

/-- Article family SUBSET. Capstone combining 1 preceding capstone. -/
theorem family_SUBSET : (type_of% @article_SUBSET_1.{u}) :=
  @article_SUBSET_1.{u}

/-- Article family SETFAM. Capstone combining 1 preceding capstone. -/
theorem family_SETFAM : (type_of% @article_SETFAM_1.{u}) :=
  @article_SETFAM_1.{u}

/-- Article family RELAT. Capstone combining 2 preceding capstones. -/
theorem family_RELAT : ((type_of% @article_RELAT_1.{u}) ∧ (type_of% @article_RELAT_2.{u})) :=
  (And.intro @article_RELAT_1.{u} @article_RELAT_2.{u})

/-- Article family FUNCT. Capstone combining 7 preceding capstones. -/
theorem family_FUNCT : (((type_of% @article_FUNCT_1.{u}) ∧ ((type_of% @article_FUNCT_2.{u}) ∧
    (type_of% @article_FUNCT_3.{u}))) ∧ (((type_of% @article_FUNCT_4.{u}) ∧
    (type_of% @article_FUNCT_5.{u})) ∧ ((type_of% @article_FUNCT_6.{u}) ∧
    (type_of% @article_FUNCT_7.{u})))) :=
  (And.intro (And.intro @article_FUNCT_1.{u} (And.intro @article_FUNCT_2.{u} @article_FUNCT_3.{u}))
    (And.intro (And.intro @article_FUNCT_4.{u} @article_FUNCT_5.{u}) (And.intro @article_FUNCT_6.{u}
    @article_FUNCT_7.{u})))

/-- Article family GRFUNC. Capstone combining 1 preceding capstone. -/
theorem family_GRFUNC : (type_of% @article_GRFUNC_1.{u}) :=
  @article_GRFUNC_1.{u}

/-- Article family ORDINAL. Capstone combining 4 preceding capstones. -/
theorem family_ORDINAL : (((type_of% @article_ORDINAL1.{u}) ∧ (type_of% @article_ORDINAL2.{u})) ∧
    ((type_of% @article_ORDINAL3.{u}) ∧ (type_of% @article_ORDINAL4.{u}))) :=
  (And.intro (And.intro @article_ORDINAL1.{u} @article_ORDINAL2.{u}) (And.intro
    @article_ORDINAL3.{u} @article_ORDINAL4.{u}))

/-- Article family WELLORD. Capstone combining 2 preceding capstones. -/
theorem family_WELLORD : ((type_of% @article_WELLORD1.{u}) ∧ (type_of% @article_WELLORD2.{u})) :=
  (And.intro @article_WELLORD1.{u} @article_WELLORD2.{u})

/-- Article family RELSET. Capstone combining 1 preceding capstone. -/
theorem family_RELSET : (type_of% @article_RELSET_1.{u}) :=
  @article_RELSET_1.{u}

/-- Article family PARTFUN. Capstone combining 2 preceding capstones. -/
theorem family_PARTFUN : ((type_of% @article_PARTFUN1.{u}) ∧ (type_of% @article_PARTFUN2.{u})) :=
  (And.intro @article_PARTFUN1.{u} @article_PARTFUN2.{u})

/-- Article family MCART. Capstone combining 1 preceding capstone. -/
theorem family_MCART : (type_of% @article_MCART_1.{u}) :=
  @article_MCART_1.{u}

/-- Article family BINOP. Capstone combining 2 preceding capstones. -/
theorem family_BINOP : ((type_of% @article_BINOP_1.{u}) ∧ (type_of% @article_BINOP_2.{u})) :=
  (And.intro @article_BINOP_1.{u} @article_BINOP_2.{u})

/-- Article family DOMAIN. Capstone combining 1 preceding capstone. -/
theorem family_DOMAIN : (type_of% @article_DOMAIN_1.{u}) :=
  @article_DOMAIN_1.{u}

/-- Article family FUNCOP. Capstone combining 1 preceding capstone. -/
theorem family_FUNCOP : (type_of% @article_FUNCOP_1.{u}) :=
  @article_FUNCOP_1.{u}

/-- Article family WELLSET. Capstone combining 1 preceding capstone. -/
theorem family_WELLSET : (type_of% @article_WELLSET1.{u}) :=
  @article_WELLSET1.{u}

/-- Article family MULTOP. Capstone combining 1 preceding capstone. -/
theorem family_MULTOP : (type_of% @article_MULTOP_1.{u}) :=
  @article_MULTOP_1.{u}

/-- Article family SYSREL. Capstone combining 1 preceding capstone. -/
theorem family_SYSREL : (type_of% @article_SYSREL.{u}) :=
  @article_SYSREL.{u}

/-- Article family FINSET. Capstone combining 1 preceding capstone. -/
theorem family_FINSET : (type_of% @article_FINSET_1.{u}) :=
  @article_FINSET_1.{u}

/-- Article family FINSUB. Capstone combining 1 preceding capstone. -/
theorem family_FINSUB : (type_of% @article_FINSUB_1.{u}) :=
  @article_FINSUB_1.{u}

/-- Article family ORDERS. Capstone combining 3 preceding capstones. -/
theorem family_ORDERS : ((type_of% @article_ORDERS_1.{u}) ∧ ((type_of% @article_ORDERS_2.{u}) ∧
    (type_of% @article_ORDERS_3.{u}))) :=
  (And.intro @article_ORDERS_1.{u} (And.intro @article_ORDERS_2.{u} @article_ORDERS_3.{u}))

/-- Article family SETWISEO. Capstone combining 1 preceding capstone. -/
theorem family_SETWISEO : (type_of% @article_SETWISEO.{u}) :=
  @article_SETWISEO.{u}

/-- Article family FRAENKEL. Capstone combining 1 preceding capstone. -/
theorem family_FRAENKEL : (type_of% @article_FRAENKEL.{u}) :=
  @article_FRAENKEL.{u}

/-- Article family CARD. Capstone combining 7 preceding capstones. -/
theorem family_CARD : (((type_of% @article_CARD_1.{u}) ∧ ((type_of% @article_CARD_3.{u}) ∧
    (type_of% @article_CARD_2.{u}))) ∧ (((type_of% @article_CARD_4.{u}) ∧
    (type_of% @article_CARD_5.{u})) ∧ ((type_of% @article_CARD_FIL.{u}) ∧
    (type_of% @article_CARD_LAR.{u})))) :=
  (And.intro (And.intro @article_CARD_1.{u} (And.intro @article_CARD_3.{u} @article_CARD_2.{u}))
    (And.intro (And.intro @article_CARD_4.{u} @article_CARD_5.{u}) (And.intro @article_CARD_FIL.{u}
    @article_CARD_LAR.{u})))

/-- Article family CLASSES. Capstone combining 2 preceding capstones. -/
theorem family_CLASSES : ((type_of% @article_CLASSES1.{u}) ∧ (type_of% @article_CLASSES2.{u})) :=
  (And.intro @article_CLASSES1.{u} @article_CLASSES2.{u})

/-- Article family PBOOLE. Capstone combining 1 preceding capstone. -/
theorem family_PBOOLE : (type_of% @article_PBOOLE.{u}) :=
  @article_PBOOLE.{u}

/-- Article family ARYTM. Capstone combining 4 preceding capstones. -/
theorem family_ARYTM : (((type_of% @article_ARYTM_3.{u}) ∧ (type_of% @article_ARYTM_2.{u})) ∧
    ((type_of% @article_ARYTM_1.{u}) ∧ (type_of% @article_ARYTM_0.{u}))) :=
  (And.intro (And.intro @article_ARYTM_3.{u} @article_ARYTM_2.{u}) (And.intro @article_ARYTM_1.{u}
    @article_ARYTM_0.{u}))

/-- Article family NUMBERS. Capstone combining 1 preceding capstone. -/
theorem family_NUMBERS : (type_of% @article_NUMBERS.{u}) :=
  @article_NUMBERS.{u}

/-- Article family XCMPLX. Capstone combining 2 preceding capstones. -/
theorem family_XCMPLX : ((type_of% @article_XCMPLX_0.{u}) ∧ (type_of% @article_XCMPLX_1.{u})) :=
  (And.intro @article_XCMPLX_0.{u} @article_XCMPLX_1.{u})

/-- Article family XXREAL. Capstone combining 4 preceding capstones. -/
theorem family_XXREAL : (((type_of% @article_XXREAL_0.{u}) ∧ (type_of% @article_XXREAL_1.{u})) ∧
    ((type_of% @article_XXREAL_2.{u}) ∧ (type_of% @article_XXREAL_3.{u}))) :=
  (And.intro (And.intro @article_XXREAL_0.{u} @article_XXREAL_1.{u}) (And.intro
    @article_XXREAL_2.{u} @article_XXREAL_3.{u}))

/-- Article family XREAL. Capstone combining 2 preceding capstones. -/
theorem family_XREAL : ((type_of% @article_XREAL_0.{u}) ∧ (type_of% @article_XREAL_1.{u})) :=
  (And.intro @article_XREAL_0.{u} @article_XREAL_1.{u})

/-- Article family AXIOMS. Capstone combining 1 preceding capstone. -/
theorem family_AXIOMS : (type_of% @article_AXIOMS.{u}) :=
  @article_AXIOMS.{u}

/-- Article family REAL. Capstone combining 1 preceding capstone. -/
theorem family_REAL : (type_of% @article_REAL_1.{u}) :=
  @article_REAL_1.{u}

/-- Article family SQUARE. Capstone combining 1 preceding capstone. -/
theorem family_SQUARE : (type_of% @article_SQUARE_1.{u}) :=
  @article_SQUARE_1.{u}

/-- Article family NAT. Capstone combining 2 preceding capstones. -/
theorem family_NAT : ((type_of% @article_NAT_1.{u}) ∧ (type_of% @article_NAT_2.{u})) :=
  (And.intro @article_NAT_1.{u} @article_NAT_2.{u})

/-- Article family INT. Capstone combining 2 preceding capstones. -/
theorem family_INT : ((type_of% @article_INT_1.{u}) ∧ (type_of% @article_INT_2.{u})) :=
  (And.intro @article_INT_1.{u} @article_INT_2.{u})

/-- Article family RAT. Capstone combining 1 preceding capstone. -/
theorem family_RAT : (type_of% @article_RAT_1.{u}) :=
  @article_RAT_1.{u}

/-- Article family MEMBERED. Capstone combining 1 preceding capstone. -/
theorem family_MEMBERED : (type_of% @article_MEMBERED.{u}) :=
  @article_MEMBERED.{u}

/-- Article family VALUED. Capstone combining 3 preceding capstones. -/
theorem family_VALUED : ((type_of% @article_VALUED_0.{u}) ∧ ((type_of% @article_VALUED_1.{u}) ∧
    (type_of% @article_VALUED_2.{u}))) :=
  (And.intro @article_VALUED_0.{u} (And.intro @article_VALUED_1.{u} @article_VALUED_2.{u}))

/-- Article family COMPLEX. Capstone combining 1 preceding capstone. -/
theorem family_COMPLEX : (type_of% @article_COMPLEX1.{u}) :=
  @article_COMPLEX1.{u}

/-- Article family ABSVALUE. Capstone combining 1 preceding capstone. -/
theorem family_ABSVALUE : (type_of% @article_ABSVALUE.{u}) :=
  @article_ABSVALUE.{u}

/-- Article family NAT_D. Capstone combining 1 preceding capstone. -/
theorem family_NAT_D : (type_of% @article_NAT_D.{u}) :=
  @article_NAT_D.{u}

/-- Article family MEMBER. Capstone combining 1 preceding capstone. -/
theorem family_MEMBER : (type_of% @article_MEMBER_1.{u}) :=
  @article_MEMBER_1.{u}

/-- Article family SUPINF. Capstone combining 2 preceding capstones. -/
theorem family_SUPINF : ((type_of% @article_SUPINF_1.{u}) ∧ (type_of% @article_SUPINF_2.{u})) :=
  (And.intro @article_SUPINF_1.{u} @article_SUPINF_2.{u})

/-- Article family QUIN. Capstone combining 1 preceding capstone. -/
theorem family_QUIN : (type_of% @article_QUIN_1.{u}) :=
  @article_QUIN_1.{u}

/-- Article family REALSET. Capstone combining 2 preceding capstones. -/
theorem family_REALSET : ((type_of% @article_REALSET1.{u}) ∧ (type_of% @article_REALSET2.{u})) :=
  (And.intro @article_REALSET1.{u} @article_REALSET2.{u})

/-- Article family FINSEQ. Capstone combining 8 preceding capstones. -/
theorem family_FINSEQ : ((((type_of% @article_FINSEQ_1.{u}) ∧ (type_of% @article_FINSEQ_2.{u})) ∧
    ((type_of% @article_FINSEQOP.{u}) ∧ (type_of% @article_FINSEQ_3.{u}))) ∧
    (((type_of% @article_FINSEQ_4.{u}) ∧ (type_of% @article_FINSOP_1.{u})) ∧
    ((type_of% @article_FINSEQ_5.{u}) ∧ (type_of% @article_FINSEQ_6.{u})))) :=
  (And.intro (And.intro (And.intro @article_FINSEQ_1.{u} @article_FINSEQ_2.{u}) (And.intro
    @article_FINSEQOP.{u} @article_FINSEQ_3.{u})) (And.intro (And.intro @article_FINSEQ_4.{u}
    @article_FINSOP_1.{u}) (And.intro @article_FINSEQ_5.{u} @article_FINSEQ_6.{u})))

/-- Article family RECDEF. Capstone combining 1 preceding capstone. -/
theorem family_RECDEF : (type_of% @article_RECDEF_1.{u}) :=
  @article_RECDEF_1.{u}

/-- Article family SEQ. Capstone combining 3 preceding capstones. -/
theorem family_SEQ : ((type_of% @article_SEQ_1.{u}) ∧ ((type_of% @article_SEQ_2.{u}) ∧
    (type_of% @article_SEQ_4.{u}))) :=
  (And.intro @article_SEQ_1.{u} (And.intro @article_SEQ_2.{u} @article_SEQ_4.{u}))

/-- Article family COMSEQ. Capstone combining 3 preceding capstones. -/
theorem family_COMSEQ : ((type_of% @article_COMSEQ_1.{u}) ∧ ((type_of% @article_COMSEQ_2.{u}) ∧
    (type_of% @article_COMSEQ_3.{u}))) :=
  (And.intro @article_COMSEQ_1.{u} (And.intro @article_COMSEQ_2.{u} @article_COMSEQ_3.{u}))

/-- Article family XBOOLEAN. Capstone combining 1 preceding capstone. -/
theorem family_XBOOLEAN : (type_of% @article_XBOOLEAN.{u}) :=
  @article_XBOOLEAN.{u}

/-- Article family EQREL. Capstone combining 1 preceding capstone. -/
theorem family_EQREL : (type_of% @article_EQREL_1.{u}) :=
  @article_EQREL_1.{u}

/-- Article family MARGREL. Capstone combining 1 preceding capstone. -/
theorem family_MARGREL : (type_of% @article_MARGREL1.{u}) :=
  @article_MARGREL1.{u}

/-- Article family TOLER. Capstone combining 1 preceding capstone. -/
theorem family_TOLER : (type_of% @article_TOLER_1.{u}) :=
  @article_TOLER_1.{u}

/-- Article family TREES. Capstone combining 6 preceding capstones. -/
theorem family_TREES : (((type_of% @article_TREES_1.{u}) ∧ ((type_of% @article_TREES_2.{u}) ∧
    (type_of% @article_TREES_A.{u}))) ∧ ((type_of% @article_TREES_3.{u}) ∧
    ((type_of% @article_TREES_4.{u}) ∧ (type_of% @article_TREES_9.{u})))) :=
  (And.intro (And.intro @article_TREES_1.{u} (And.intro @article_TREES_2.{u} @article_TREES_A.{u}))
    (And.intro @article_TREES_3.{u} (And.intro @article_TREES_4.{u} @article_TREES_9.{u})))

/-- Article family SETWOP. Capstone combining 1 preceding capstone. -/
theorem family_SETWOP : (type_of% @article_SETWOP_2.{u}) :=
  @article_SETWOP_2.{u}

/-- Article family RFUNCT. Capstone combining 3 preceding capstones. -/
theorem family_RFUNCT : ((type_of% @article_RFUNCT_1.{u}) ∧ ((type_of% @article_RFUNCT_2.{u}) ∧
    (type_of% @article_RFUNCT_3.{u}))) :=
  (And.intro @article_RFUNCT_1.{u} (And.intro @article_RFUNCT_2.{u} @article_RFUNCT_3.{u}))

/-- Article family RVSUM. Capstone combining 1 preceding capstone. -/
theorem family_RVSUM : (type_of% @article_RVSUM_1.{u}) :=
  @article_RVSUM_1.{u}

/-- Article family NEWTON. Capstone combining 1 preceding capstone. -/
theorem family_NEWTON : (type_of% @article_NEWTON.{u}) :=
  @article_NEWTON.{u}

/-- Article family SEQM. Capstone combining 1 preceding capstone. -/
theorem family_SEQM : (type_of% @article_SEQM_3.{u, v}) :=
  @article_SEQM_3.{u, v}

/-- Article family RFINSEQ. Capstone combining 1 preceding capstone. -/
theorem family_RFINSEQ : (type_of% @article_RFINSEQ.{u}) :=
  @article_RFINSEQ.{u}

/-- Article family RCOMP. Capstone combining 1 preceding capstone. -/
theorem family_RCOMP : (type_of% @article_RCOMP_1.{u}) :=
  @article_RCOMP_1.{u}

/-- Article family PREPOWER. Capstone combining 1 preceding capstone. -/
theorem family_PREPOWER : (type_of% @article_PREPOWER.{u}) :=
  @article_PREPOWER.{u}

/-- Article family REWRITE. Capstone combining 1 preceding capstone. -/
theorem family_REWRITE : (type_of% @article_REWRITE1.{u}) :=
  @article_REWRITE1.{u}

/-- Article family SCHEME. Capstone combining 1 preceding capstone. -/
theorem family_SCHEME : (type_of% @article_SCHEME1.{u}) :=
  @article_SCHEME1.{u}

/-- Article family ABIAN. Capstone combining 1 preceding capstone. -/
theorem family_ABIAN : (type_of% @article_ABIAN.{u}) :=
  @article_ABIAN.{u}

/-- Article family POWER. Capstone combining 1 preceding capstone. -/
theorem family_POWER : (type_of% @article_POWER.{u}) :=
  @article_POWER.{u}

/-- Article family SERIES. Capstone combining 1 preceding capstone. -/
theorem family_SERIES : (type_of% @article_SERIES_1.{u}) :=
  @article_SERIES_1.{u}

/-- Article family PRE_FF. Capstone combining 1 preceding capstone. -/
theorem family_PRE_FF : (type_of% @article_PRE_FF.{u}) :=
  @article_PRE_FF.{u}

/-- Article family BINARITH. Capstone combining 1 preceding capstone. -/
theorem family_BINARITH : (type_of% @article_BINARITH.{u}) :=
  @article_BINARITH.{u}

/-- Article family PRE_CIRC. Capstone combining 1 preceding capstone. -/
theorem family_PRE_CIRC : (type_of% @article_PRE_CIRC.{u}) :=
  @article_PRE_CIRC.{u}

/-- Article family MBOOLEAN. Capstone combining 1 preceding capstone. -/
theorem family_MBOOLEAN : (type_of% @article_MBOOLEAN.{u}) :=
  @article_MBOOLEAN.{u}

/-- Article family WSIERP. Capstone combining 1 preceding capstone. -/
theorem family_WSIERP : (type_of% @article_WSIERP_1.{u}) :=
  @article_WSIERP_1.{u}

/-- Article family PZFMISC. Capstone combining 1 preceding capstone. -/
theorem family_PZFMISC : (type_of% @article_PZFMISC1.{u}) :=
  @article_PZFMISC1.{u}

/-- Article family MSSUBFAM. Capstone combining 1 preceding capstone. -/
theorem family_MSSUBFAM : (type_of% @article_MSSUBFAM.{u}) :=
  @article_MSSUBFAM.{u}

/-- Article family PROB. Capstone combining 2 preceding capstones. -/
theorem family_PROB : ((type_of% @article_PROB_1.{u}) ∧ (type_of% @article_PROB_2.{u})) :=
  (And.intro @article_PROB_1.{u} @article_PROB_2.{u})

/-- Article family LIMFUNC. Capstone combining 1 preceding capstone. -/
theorem family_LIMFUNC : (type_of% @article_LIMFUNC1.{u}) :=
  @article_LIMFUNC1.{u}

/-- Article family MEASURE. Capstone combining 2 preceding capstones. -/
theorem family_MEASURE : ((type_of% @article_MEASURE1.{u}) ∧ (type_of% @article_MEASURE2.{u})) :=
  (And.intro @article_MEASURE1.{u} @article_MEASURE2.{u})

/-- Article family ARROW. Capstone combining 1 preceding capstone. -/
theorem family_ARROW : (type_of% @article_ARROW.{u}) :=
  @article_ARROW.{u}

/-- Article family PRE_POLY. Capstone combining 1 preceding capstone. -/
theorem family_PRE_POLY : (type_of% @article_PRE_POLY.{u}) :=
  @article_PRE_POLY.{u}

/-- Article family ZF_LANG. Capstone combining 2 preceding capstones. -/
theorem family_ZF_LANG : ((type_of% @article_ZF_LANG.{u}) ∧ (type_of% @article_ZF_LANG1.{u})) :=
  (And.intro @article_ZF_LANG.{u} @article_ZF_LANG1.{u})

/-- Article family ZF_MODEL. Capstone combining 1 preceding capstone. -/
theorem family_ZF_MODEL : (type_of% @article_ZF_MODEL.{u}) :=
  @article_ZF_MODEL.{u}

/-- Article family ZFMODEL. Capstone combining 1 preceding capstone. -/
theorem family_ZFMODEL : (type_of% @article_ZFMODEL1.{u}) :=
  @article_ZFMODEL1.{u}

/-- Article family ZF_REFLE. Capstone combining 1 preceding capstone. -/
theorem family_ZF_REFLE : (type_of% @article_ZF_REFLE.{u}) :=
  @article_ZF_REFLE.{u}

/-- Article family QC_LANG. Capstone combining 3 preceding capstones. -/
theorem family_QC_LANG : ((type_of% @article_QC_LANG1.{u}) ∧ ((type_of% @article_QC_LANG2.{u}) ∧
    (type_of% @article_QC_LANG3.{u}))) :=
  (And.intro @article_QC_LANG1.{u} (And.intro @article_QC_LANG2.{u} @article_QC_LANG3.{u}))

/-- Article family CQC_LANG. Capstone combining 1 preceding capstone. -/
theorem family_CQC_LANG : (type_of% @article_CQC_LANG.{u}) :=
  @article_CQC_LANG.{u}

/-- Article family CQC_THE. Capstone combining 1 preceding capstone. -/
theorem family_CQC_THE : (type_of% @article_CQC_THE1.{u}) :=
  @article_CQC_THE1.{u}

/-- Article family VALUAT. Capstone combining 1 preceding capstone. -/
theorem family_VALUAT : (type_of% @article_VALUAT_1.{u}) :=
  @article_VALUAT_1.{u}

/-- Article family ZF_FUND. Capstone combining 1 preceding capstone. -/
theorem family_ZF_FUND : (type_of% @article_ZF_FUND1.{u}) :=
  @article_ZF_FUND1.{u}

/-- Article family CQC_SIM. Capstone combining 1 preceding capstone. -/
theorem family_CQC_SIM : (type_of% @article_CQC_SIM1.{u}) :=
  @article_CQC_SIM1.{u}

/-- Article family STRUCT. Capstone combining 1 preceding capstone. -/
theorem family_STRUCT : (type_of% @article_STRUCT_0.{u}) :=
  @article_STRUCT_0.{u}

/-- Article family ALGSTR. Capstone combining 2 preceding capstones. -/
theorem family_ALGSTR : ((type_of% @article_ALGSTR_0.{u}) ∧ (type_of% @article_ALGSTR_1.{u})) :=
  (And.intro @article_ALGSTR_0.{u} @article_ALGSTR_1.{u})

/-- Article family PRE_TOPC. Capstone combining 1 preceding capstone. -/
theorem family_PRE_TOPC : (type_of% @article_PRE_TOPC.{u}) :=
  @article_PRE_TOPC.{u}

/-- Article family GRAPH. Capstone combining 2 preceding capstones. -/
theorem family_GRAPH : ((type_of% @article_GRAPH_1.{u}) ∧ (type_of% @article_GRAPH_2.{u})) :=
  (And.intro @article_GRAPH_1.{u} @article_GRAPH_2.{u})

/-- Article family CAT. Capstone combining 4 preceding capstones. -/
theorem family_CAT : (((type_of% @article_CAT_1.{u}) ∧ (type_of% @article_CAT_2.{u})) ∧
    ((type_of% @article_CAT_3.{u}) ∧ (type_of% @article_CAT_5.{u}))) :=
  (And.intro (And.intro @article_CAT_1.{u} @article_CAT_2.{u}) (And.intro @article_CAT_3.{u}
    @article_CAT_5.{u}))

/-- Article family LATTICE. Capstone combining 6 preceding capstones. -/
theorem family_LATTICE : (((type_of% @article_LATTICES.{u}) ∧ ((type_of% @article_LATTICE2.{u}) ∧
    (type_of% @article_LATTICE3.{u}))) ∧ ((type_of% @article_LATTICE4.{u}) ∧
    ((type_of% @article_LATTICE5.{u}) ∧ (type_of% @article_LATTICE7.{u})))) :=
  (And.intro (And.intro @article_LATTICES.{u} (And.intro @article_LATTICE2.{u}
    @article_LATTICE3.{u})) (And.intro @article_LATTICE4.{u} (And.intro @article_LATTICE5.{u}
    @article_LATTICE7.{u})))

/-- Article family TOPS. Capstone combining 3 preceding capstones. -/
theorem family_TOPS : ((type_of% @article_TOPS_1.{u}) ∧ ((type_of% @article_TOPS_2.{u}) ∧
    (type_of% @article_TOPS_3.{u}))) :=
  (And.intro @article_TOPS_1.{u} (And.intro @article_TOPS_2.{u} @article_TOPS_3.{u}))

/-- Article family CONNSP. Capstone combining 2 preceding capstones. -/
theorem family_CONNSP : ((type_of% @article_CONNSP_1.{u}) ∧ (type_of% @article_CONNSP_2.{u})) :=
  (And.intro @article_CONNSP_1.{u} @article_CONNSP_2.{u})

/-- Article family RLVECT. Capstone combining 5 preceding capstones. -/
theorem family_RLVECT : (((type_of% @article_RLVECT_1.{u}) ∧ (type_of% @article_RLVECT_2.{u})) ∧
    ((type_of% @article_RLVECT_3.{u}) ∧ ((type_of% @article_RLVECT_4.{u}) ∧
    (type_of% @article_RLVECT_5.{u})))) :=
  (And.intro (And.intro @article_RLVECT_1.{u} @article_RLVECT_2.{u}) (And.intro
    @article_RLVECT_3.{u} (And.intro @article_RLVECT_4.{u} @article_RLVECT_5.{u})))

/-- Article family RLSUB. Capstone combining 2 preceding capstones. -/
theorem family_RLSUB : ((type_of% @article_RLSUB_1.{u}) ∧ (type_of% @article_RLSUB_2.{u})) :=
  (And.intro @article_RLSUB_1.{u} @article_RLSUB_2.{u})

/-- Article family GROUP. Capstone combining 6 preceding capstones. -/
theorem family_GROUP : (((type_of% @article_GROUP_1.{u}) ∧ ((type_of% @article_GROUP_2.{u}) ∧
    (type_of% @article_GROUP_3.{u}))) ∧ ((type_of% @article_GROUP_4.{u}) ∧
    ((type_of% @article_GROUP_5.{u}) ∧ (type_of% @article_GROUP_6.{u})))) :=
  (And.intro (And.intro @article_GROUP_1.{u} (And.intro @article_GROUP_2.{u} @article_GROUP_3.{u}))
    (And.intro @article_GROUP_4.{u} (And.intro @article_GROUP_5.{u} @article_GROUP_6.{u})))

/-- Article family VECTSP. Capstone combining 7 preceding capstones. -/
theorem family_VECTSP : (((type_of% @article_VECTSP_1.{u}) ∧ ((type_of% @article_VECTSP_2.{u}) ∧
    (type_of% @article_VECTSP_4.{u}))) ∧ (((type_of% @article_VECTSP_5.{u}) ∧
    (type_of% @article_VECTSP_6.{u})) ∧ ((type_of% @article_VECTSP_7.{u}) ∧
    (type_of% @article_VECTSP_8.{u})))) :=
  (And.intro (And.intro @article_VECTSP_1.{u} (And.intro @article_VECTSP_2.{u}
    @article_VECTSP_4.{u})) (And.intro (And.intro @article_VECTSP_5.{u} @article_VECTSP_6.{u})
    (And.intro @article_VECTSP_7.{u} @article_VECTSP_8.{u})))

/-- Article family COMPTS. Capstone combining 1 preceding capstone. -/
theorem family_COMPTS : (type_of% @article_COMPTS_1.{u}) :=
  @article_COMPTS_1.{u}

/-- Article family MIDSP. Capstone combining 2 preceding capstones. -/
theorem family_MIDSP : ((type_of% @article_MIDSP_1.{u}) ∧ (type_of% @article_MIDSP_2.{u})) :=
  (And.intro @article_MIDSP_1.{u} @article_MIDSP_2.{u})

/-- Article family FUNCSDOM. Capstone combining 1 preceding capstone. -/
theorem family_FUNCSDOM : (type_of% @article_FUNCSDOM.{u}) :=
  @article_FUNCSDOM.{u}

/-- Article family FILTER. Capstone combining 2 preceding capstones. -/
theorem family_FILTER : ((type_of% @article_FILTER_0.{u}) ∧ (type_of% @article_FILTER_1.{u})) :=
  (And.intro @article_FILTER_0.{u} @article_FILTER_1.{u})

/-- Article family METRIC. Capstone combining 3 preceding capstones. -/
theorem family_METRIC : ((type_of% @article_METRIC_1.{u}) ∧ ((type_of% @article_METRIC_3.{u}) ∧
    (type_of% @article_METRIC_6.{u}))) :=
  (And.intro @article_METRIC_1.{u} (And.intro @article_METRIC_3.{u} @article_METRIC_6.{u}))

/-- Article family REAL_LAT. Capstone combining 1 preceding capstone. -/
theorem family_REAL_LAT : (type_of% @article_REAL_LAT.{u}) :=
  @article_REAL_LAT.{u}

/-- Article family NORMSP. Capstone combining 2 preceding capstones. -/
theorem family_NORMSP : ((type_of% @article_NORMSP_0.{u}) ∧ (type_of% @article_NORMSP_1.{u})) :=
  (And.intro @article_NORMSP_0.{u} @article_NORMSP_1.{u})

/-- Article family VFUNCT. Capstone combining 1 preceding capstone. -/
theorem family_VFUNCT : (type_of% @article_VFUNCT_1.{u}) :=
  @article_VFUNCT_1.{u}

/-- Article family GR_CY. Capstone combining 1 preceding capstone. -/
theorem family_GR_CY : (type_of% @article_GR_CY_1.{u}) :=
  @article_GR_CY_1.{u}

/-- Article family OPPCAT. Capstone combining 1 preceding capstone. -/
theorem family_OPPCAT : (type_of% @article_OPPCAT_1.{u}) :=
  @article_OPPCAT_1.{u}

/-- Article family NAT_LAT. Capstone combining 1 preceding capstone. -/
theorem family_NAT_LAT : (type_of% @article_NAT_LAT.{u}) :=
  @article_NAT_LAT.{u}

/-- Article family NATTRA. Capstone combining 1 preceding capstone. -/
theorem family_NATTRA : (type_of% @article_NATTRA_1.{u}) :=
  @article_NATTRA_1.{u}

/-- Article family MATRIX. Capstone combining 2 preceding capstones. -/
theorem family_MATRIX : ((type_of% @article_MATRIX_1.{u}) ∧ (type_of% @article_MATRIX_2.{u})) :=
  (And.intro @article_MATRIX_1.{u} @article_MATRIX_2.{u})

/-- Article family PCOMPS. Capstone combining 1 preceding capstone. -/
theorem family_PCOMPS : (type_of% @article_PCOMPS_1.{u}) :=
  @article_PCOMPS_1.{u}

/-- Article family ALI. Capstone combining 1 preceding capstone. -/
theorem family_ALI : (type_of% @article_ALI2.{u}) :=
  @article_ALI2.{u}

/-- Article family BHSP. Capstone combining 2 preceding capstones. -/
theorem family_BHSP : ((type_of% @article_BHSP_1.{u}) ∧ (type_of% @article_BHSP_2.{u})) :=
  (And.intro @article_BHSP_1.{u} @article_BHSP_2.{u})

/-- Article family ENS. Capstone combining 1 preceding capstone. -/
theorem family_ENS : (type_of% @article_ENS_1.{u}) :=
  @article_ENS_1.{u}

/-- Article family BORSUK. Capstone combining 3 preceding capstones. -/
theorem family_BORSUK : ((type_of% @article_BORSUK_1.{u}) ∧ ((type_of% @article_BORSUK_2.{u}) ∧
    (type_of% @article_BORSUK_3.{u}))) :=
  (And.intro @article_BORSUK_1.{u} (And.intro @article_BORSUK_2.{u} @article_BORSUK_3.{u}))

/-- Article family TBSP. Capstone combining 1 preceding capstone. -/
theorem family_TBSP : (type_of% @article_TBSP_1.{u}) :=
  @article_TBSP_1.{u}

/-- Article family GRCAT. Capstone combining 1 preceding capstone. -/
theorem family_GRCAT : (type_of% @article_GRCAT_1.{u}) :=
  @article_GRCAT_1.{u}

/-- Article family MONOID. Capstone combining 2 preceding capstones. -/
theorem family_MONOID : ((type_of% @article_MONOID_0.{u}) ∧ (type_of% @article_MONOID_1.{u})) :=
  (And.intro @article_MONOID_0.{u} @article_MONOID_1.{u})

/-- Article family RUSUB. Capstone combining 5 preceding capstones. -/
theorem family_RUSUB : (((type_of% @article_RUSUB_1.{u}) ∧ (type_of% @article_RUSUB_2.{u})) ∧
    ((type_of% @article_RUSUB_3.{u}) ∧ ((type_of% @article_RUSUB_4.{u}) ∧
    (type_of% @article_RUSUB_5.{u})))) :=
  (And.intro (And.intro @article_RUSUB_1.{u} @article_RUSUB_2.{u}) (And.intro @article_RUSUB_3.{u}
    (And.intro @article_RUSUB_4.{u} @article_RUSUB_5.{u})))

/-- Article family T_0TOPSP. Capstone combining 1 preceding capstone. -/
theorem family_T_0TOPSP : (type_of% @article_T_0TOPSP.{u}) :=
  @article_T_0TOPSP.{u}

/-- Article family CANTOR. Capstone combining 1 preceding capstone. -/
theorem family_CANTOR : (type_of% @article_CANTOR_1.{u}) :=
  @article_CANTOR_1.{u}

/-- Article family TSEP. Capstone combining 1 preceding capstone. -/
theorem family_TSEP : (type_of% @article_TSEP_1.{u}) :=
  @article_TSEP_1.{u}

/-- Article family TDLAT. Capstone combining 3 preceding capstones. -/
theorem family_TDLAT : ((type_of% @article_TDLAT_1.{u}) ∧ ((type_of% @article_TDLAT_2.{u}) ∧
    (type_of% @article_TDLAT_3.{u}))) :=
  (And.intro @article_TDLAT_1.{u} (And.intro @article_TDLAT_2.{u} @article_TDLAT_3.{u}))

/-- Article family URYSOHN. Capstone combining 1 preceding capstone. -/
theorem family_URYSOHN : (type_of% @article_URYSOHN1.{u}) :=
  @article_URYSOHN1.{u}

/-- Article family UNIALG. Capstone combining 2 preceding capstones. -/
theorem family_UNIALG : ((type_of% @article_UNIALG_1.{u}) ∧ (type_of% @article_UNIALG_2.{u})) :=
  (And.intro @article_UNIALG_1.{u} @article_UNIALG_2.{u})

/-- Article family LANG. Capstone combining 1 preceding capstone. -/
theorem family_LANG : (type_of% @article_LANG1.{u}) :=
  @article_LANG1.{u}

/-- Article family DTCONSTR. Capstone combining 1 preceding capstone. -/
theorem family_DTCONSTR : (type_of% @article_DTCONSTR.{u}) :=
  @article_DTCONSTR.{u}

/-- Article family PRALG. Capstone combining 3 preceding capstones. -/
theorem family_PRALG : ((type_of% @article_PRALG_1.{u}) ∧ ((type_of% @article_PRALG_2.{u}) ∧
    (type_of% @article_PRALG_3.{u}))) :=
  (And.intro @article_PRALG_1.{u} (And.intro @article_PRALG_2.{u} @article_PRALG_3.{u}))

/-- Article family YELLOW. Capstone combining 22 preceding capstones. -/
theorem family_YELLOW : (((((type_of% @article_YELLOW_0.{u}) ∧ (type_of% @article_YELLOW_1.{u})) ∧
    ((type_of% @article_YELLOW_2.{u}) ∧ ((type_of% @article_YELLOW_3.{u}) ∧
    (type_of% @article_YELLOW_4.{u})))) ∧ (((type_of% @article_YELLOW_8.{u}) ∧
    ((type_of% @article_YELLOW_6.{u}) ∧ (type_of% @article_YELLOW_5.{u}))) ∧
    ((type_of% @article_YELLOW_7.{u}) ∧ ((type_of% @article_YELLOW_9.{u}) ∧
    (type_of% @article_YELLOW12.{u}))))) ∧ ((((type_of% @article_YELLOW11.{u}) ∧
    (type_of% @article_YELLOW13.{u})) ∧ ((type_of% @article_YELLOW10.{u}) ∧
    ((type_of% @article_YELLOW15.{u}) ∧ (type_of% @article_YELLOW18.{u})))) ∧
    (((type_of% @article_YELLOW20.{u}) ∧ ((type_of% @article_YELLOW14.{u}) ∧
    (type_of% @article_YELLOW16.{u}))) ∧ ((type_of% @article_YELLOW17.{u}) ∧
    ((type_of% @article_YELLOW19.{u}) ∧ (type_of% @article_YELLOW21.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @article_YELLOW_0.{u} @article_YELLOW_1.{u})
    (And.intro @article_YELLOW_2.{u} (And.intro @article_YELLOW_3.{u} @article_YELLOW_4.{u})))
    (And.intro (And.intro @article_YELLOW_8.{u} (And.intro @article_YELLOW_6.{u}
    @article_YELLOW_5.{u})) (And.intro @article_YELLOW_7.{u} (And.intro @article_YELLOW_9.{u}
    @article_YELLOW12.{u})))) (And.intro (And.intro (And.intro @article_YELLOW11.{u}
    @article_YELLOW13.{u}) (And.intro @article_YELLOW10.{u} (And.intro @article_YELLOW15.{u}
    @article_YELLOW18.{u}))) (And.intro (And.intro @article_YELLOW20.{u} (And.intro
    @article_YELLOW14.{u} @article_YELLOW16.{u})) (And.intro @article_YELLOW17.{u} (And.intro
    @article_YELLOW19.{u} @article_YELLOW21.{u})))))

/-- Article family ALTCAT. Capstone combining 4 preceding capstones. -/
theorem family_ALTCAT : (((type_of% @article_ALTCAT_1.{u}) ∧ (type_of% @article_ALTCAT_2.{u})) ∧
    ((type_of% @article_ALTCAT_3.{u}) ∧ (type_of% @article_ALTCAT_4.{u}))) :=
  (And.intro (And.intro @article_ALTCAT_1.{u} @article_ALTCAT_2.{u}) (And.intro
    @article_ALTCAT_3.{u} @article_ALTCAT_4.{u}))

/-- Article family WAYBEL. Capstone combining 36 preceding capstones. -/
theorem family_WAYBEL : ((((((type_of% @article_WAYBEL_0.{u}) ∧ (type_of% @article_WAYBEL_1.{u})) ∧
    ((type_of% @article_WAYBEL_2.{u}) ∧ (type_of% @article_WAYBEL_3.{u}))) ∧
    (((type_of% @article_WAYBEL_5.{u}) ∧ (type_of% @article_WAYBEL_4.{u})) ∧
    ((type_of% @article_WAYBEL_6.{u}) ∧ ((type_of% @article_WAYBEL_7.{u}) ∧
    (type_of% @article_WAYBEL_8.{u}))))) ∧ ((((type_of% @article_WAYBEL_9.{u}) ∧
    (type_of% @article_WAYBEL11.{u})) ∧ ((type_of% @article_WAYBEL12.{u}) ∧
    (type_of% @article_WAYBEL14.{u}))) ∧ (((type_of% @article_WAYBEL10.{u}) ∧
    (type_of% @article_WAYBEL13.{u})) ∧ ((type_of% @article_WAYBEL15.{u}) ∧
    ((type_of% @article_WAYBEL16.{u}) ∧ (type_of% @article_WAYBEL17.{u})))))) ∧
    (((((type_of% @article_WAYBEL18.{u}) ∧ (type_of% @article_WAYBEL19.{u})) ∧
    ((type_of% @article_WAYBEL20.{u}) ∧ (type_of% @article_WAYBEL21.{u}))) ∧
    (((type_of% @article_WAYBEL22.{u}) ∧ (type_of% @article_WAYBEL23.{u})) ∧
    ((type_of% @article_WAYBEL24.{u}) ∧ ((type_of% @article_WAYBEL25.{u}) ∧
    (type_of% @article_WAYBEL26.{u}))))) ∧ ((((type_of% @article_WAYBEL27.{u}) ∧
    (type_of% @article_WAYBEL28.{u})) ∧ ((type_of% @article_WAYBEL29.{u}) ∧
    (type_of% @article_WAYBEL30.{u}))) ∧ (((type_of% @article_WAYBEL31.{u}) ∧
    (type_of% @article_WAYBEL32.{u})) ∧ ((type_of% @article_WAYBEL33.{u}) ∧
    ((type_of% @article_WAYBEL34.{u}) ∧ (type_of% @article_WAYBEL35.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @article_WAYBEL_0.{u}
    @article_WAYBEL_1.{u}) (And.intro @article_WAYBEL_2.{u} @article_WAYBEL_3.{u})) (And.intro
    (And.intro @article_WAYBEL_5.{u} @article_WAYBEL_4.{u}) (And.intro @article_WAYBEL_6.{u}
    (And.intro @article_WAYBEL_7.{u} @article_WAYBEL_8.{u})))) (And.intro (And.intro (And.intro
    @article_WAYBEL_9.{u} @article_WAYBEL11.{u}) (And.intro @article_WAYBEL12.{u}
    @article_WAYBEL14.{u})) (And.intro (And.intro @article_WAYBEL10.{u} @article_WAYBEL13.{u})
    (And.intro @article_WAYBEL15.{u} (And.intro @article_WAYBEL16.{u} @article_WAYBEL17.{u})))))
    (And.intro (And.intro (And.intro (And.intro @article_WAYBEL18.{u} @article_WAYBEL19.{u})
    (And.intro @article_WAYBEL20.{u} @article_WAYBEL21.{u})) (And.intro (And.intro
    @article_WAYBEL22.{u} @article_WAYBEL23.{u}) (And.intro @article_WAYBEL24.{u} (And.intro
    @article_WAYBEL25.{u} @article_WAYBEL26.{u})))) (And.intro (And.intro (And.intro
    @article_WAYBEL27.{u} @article_WAYBEL28.{u}) (And.intro @article_WAYBEL29.{u}
    @article_WAYBEL30.{u})) (And.intro (And.intro @article_WAYBEL31.{u} @article_WAYBEL32.{u})
    (And.intro @article_WAYBEL33.{u} (And.intro @article_WAYBEL34.{u} @article_WAYBEL35.{u}))))))

/-- Article family QUANTAL. Capstone combining 1 preceding capstone. -/
theorem family_QUANTAL : (type_of% @article_QUANTAL1.{u}) :=
  @article_QUANTAL1.{u}

/-- Article family TMAP. Capstone combining 1 preceding capstone. -/
theorem family_TMAP : (type_of% @article_TMAP_1.{u}) :=
  @article_TMAP_1.{u}

/-- Article family TEX. Capstone combining 3 preceding capstones. -/
theorem family_TEX : ((type_of% @article_TEX_1.{u}) ∧ ((type_of% @article_TEX_2.{u}) ∧
    (type_of% @article_TEX_4.{u}))) :=
  (And.intro @article_TEX_1.{u} (And.intro @article_TEX_2.{u} @article_TEX_4.{u}))

/-- Article family TSP. Capstone combining 1 preceding capstone. -/
theorem family_TSP : (type_of% @article_TSP_1.{u}) :=
  @article_TSP_1.{u}

/-- Article family TOPMETR. Capstone combining 1 preceding capstone. -/
theorem family_TOPMETR : (type_of% @article_TOPMETR.{u}) :=
  @article_TOPMETR.{u}

/-- Article family HEINE. Capstone combining 1 preceding capstone. -/
theorem family_HEINE : (type_of% @article_HEINE.{u}) :=
  @article_HEINE.{u}

/-- Article family TREAL. Capstone combining 1 preceding capstone. -/
theorem family_TREAL : (type_of% @article_TREAL_1.{u}) :=
  @article_TREAL_1.{u}

/-- Article family MSUALG. Capstone combining 9 preceding capstones. -/
theorem family_MSUALG : ((((type_of% @article_MSUALG_1.{u}) ∧ (type_of% @article_MSUALG_2.{u})) ∧
    ((type_of% @article_MSUALG_3.{u}) ∧ (type_of% @article_MSUALG_4.{u}))) ∧
    (((type_of% @article_MSUALG_5.{u}) ∧ (type_of% @article_MSUALG_7.{u})) ∧
    ((type_of% @article_MSUALG_6.{u}) ∧ ((type_of% @article_MSUALG_8.{u}) ∧
    (type_of% @article_MSUALG_9.{u}))))) :=
  (And.intro (And.intro (And.intro @article_MSUALG_1.{u} @article_MSUALG_2.{u}) (And.intro
    @article_MSUALG_3.{u} @article_MSUALG_4.{u})) (And.intro (And.intro @article_MSUALG_5.{u}
    @article_MSUALG_7.{u}) (And.intro @article_MSUALG_6.{u} (And.intro @article_MSUALG_8.{u}
    @article_MSUALG_9.{u}))))

/-- Article family ALG. Capstone combining 1 preceding capstone. -/
theorem family_ALG : (type_of% @article_ALG_1.{u}) :=
  @article_ALG_1.{u}

/-- Article family TOPGRP. Capstone combining 1 preceding capstone. -/
theorem family_TOPGRP : (type_of% @article_TOPGRP_1.{u}) :=
  @article_TOPGRP_1.{u}

/-- Article family CONVEX. Capstone combining 1 preceding capstone. -/
theorem family_CONVEX : (type_of% @article_CONVEX1.{u}) :=
  @article_CONVEX1.{u}

/-- Article family MSAFREE. Capstone combining 3 preceding capstones. -/
theorem family_MSAFREE : ((type_of% @article_MSAFREE.{u}) ∧ ((type_of% @article_MSAFREE1.{u}) ∧
    (type_of% @article_MSAFREE2.{u}))) :=
  (And.intro @article_MSAFREE.{u} (And.intro @article_MSAFREE1.{u} @article_MSAFREE2.{u}))

/-- Article family CLOSURE. Capstone combining 2 preceding capstones. -/
theorem family_CLOSURE : ((type_of% @article_CLOSURE2.{u}) ∧ (type_of% @article_CLOSURE1.{u})) :=
  (And.intro @article_CLOSURE2.{u} @article_CLOSURE1.{u})

/-- Article family RLTOPSP. Capstone combining 1 preceding capstone. -/
theorem family_RLTOPSP : (type_of% @article_RLTOPSP1.{u}) :=
  @article_RLTOPSP1.{u}

/-- Article family RSSPACE. Capstone combining 1 preceding capstone. -/
theorem family_RSSPACE : (type_of% @article_RSSPACE.{u, v, w, x, y}) :=
  @article_RSSPACE.{u, v, w, x, y}

/-- Article family EUCLID. Capstone combining 1 preceding capstone. -/
theorem family_EUCLID : (type_of% @article_EUCLID.{u}) :=
  @article_EUCLID.{u}

/-- Article family TOPREAL. Capstone combining 4 preceding capstones. -/
theorem family_TOPREAL : (((type_of% @article_TOPREAL1.{u}) ∧ (type_of% @article_TOPREAL3.{u})) ∧
    ((type_of% @article_TOPREAL2.{u}) ∧ (type_of% @article_TOPREAL4.{u}))) :=
  (And.intro (And.intro @article_TOPREAL1.{u} @article_TOPREAL3.{u}) (And.intro
    @article_TOPREAL2.{u} @article_TOPREAL4.{u}))

/-- Article family GOBOARD. Capstone combining 4 preceding capstones. -/
theorem family_GOBOARD : (((type_of% @article_GOBOARD1.{u}) ∧ (type_of% @article_GOBOARD2.{u})) ∧
    ((type_of% @article_GOBOARD5.{u}) ∧ (type_of% @article_GOBOARD6.{u}))) :=
  (And.intro (And.intro @article_GOBOARD1.{u} @article_GOBOARD2.{u}) (And.intro
    @article_GOBOARD5.{u} @article_GOBOARD6.{u}))

/-- Article family SPPOL. Capstone combining 2 preceding capstones. -/
theorem family_SPPOL : ((type_of% @article_SPPOL_1.{u}) ∧ (type_of% @article_SPPOL_2.{u})) :=
  (And.intro @article_SPPOL_1.{u} @article_SPPOL_2.{u})

/-- Article family MOD. Capstone combining 1 preceding capstone. -/
theorem family_MOD : (type_of% @article_MOD_2.{u}) :=
  @article_MOD_2.{u}

/-- Article family ISOCAT. Capstone combining 1 preceding capstone. -/
theorem family_ISOCAT : (type_of% @article_ISOCAT_1.{u}) :=
  @article_ISOCAT_1.{u}

/-- Article family COH_SP. Capstone combining 2 preceding capstones. -/
theorem family_COH_SP : ((type_of% @article_COH_SP.{u}) ∧ (type_of% @article_COHSP_1.{u})) :=
  (And.intro @article_COH_SP.{u} @article_COHSP_1.{u})

/-- Article family MSATERM. Capstone combining 1 preceding capstone. -/
theorem family_MSATERM : (type_of% @article_MSATERM.{u}) :=
  @article_MSATERM.{u}

/-- Article family MSUHOM. Capstone combining 1 preceding capstone. -/
theorem family_MSUHOM : (type_of% @article_MSUHOM_1.{u}) :=
  @article_MSUHOM_1.{u}

/-- Article family AUTALG. Capstone combining 1 preceding capstone. -/
theorem family_AUTALG : (type_of% @article_AUTALG_1.{u}) :=
  @article_AUTALG_1.{u}

/-- Article family CIRCUIT. Capstone combining 1 preceding capstone. -/
theorem family_CIRCUIT : (type_of% @article_CIRCUIT1.{u}) :=
  @article_CIRCUIT1.{u}

/-- Article family EXTENS. Capstone combining 1 preceding capstone. -/
theorem family_EXTENS : (type_of% @article_EXTENS_1.{u}) :=
  @article_EXTENS_1.{u}

/-- Article family WEIERSTR. Capstone combining 1 preceding capstone. -/
theorem family_WEIERSTR : (type_of% @article_WEIERSTR.{u}) :=
  @article_WEIERSTR.{u}

/-- Article family PUA2MSS. Capstone combining 1 preceding capstone. -/
theorem family_PUA2MSS : (type_of% @article_PUA2MSS1.{u}) :=
  @article_PUA2MSS1.{u}

/-- Article family MSSCYC. Capstone combining 1 preceding capstone. -/
theorem family_MSSCYC : (type_of% @article_MSSCYC_1.{u}) :=
  @article_MSSCYC_1.{u}

/-- Article family FUNCTOR. Capstone combining 4 preceding capstones. -/
theorem family_FUNCTOR : (((type_of% @article_FUNCTOR0.{u}) ∧ (type_of% @article_FUNCTOR1.{u})) ∧
    ((type_of% @article_FUNCTOR2.{u}) ∧ (type_of% @article_FUNCTOR3.{u}))) :=
  (And.intro (And.intro @article_FUNCTOR0.{u} @article_FUNCTOR1.{u}) (And.intro
    @article_FUNCTOR2.{u} @article_FUNCTOR3.{u}))

/-- Article family MSALIMIT. Capstone combining 1 preceding capstone. -/
theorem family_MSALIMIT : (type_of% @article_MSALIMIT.{u}) :=
  @article_MSALIMIT.{u}

/-- Article family INSTALG. Capstone combining 1 preceding capstone. -/
theorem family_INSTALG : (type_of% @article_INSTALG1.{u}) :=
  @article_INSTALG1.{u}

/-- Article family EQUATION. Capstone combining 1 preceding capstone. -/
theorem family_EQUATION : (type_of% @article_EQUATION.{u}) :=
  @article_EQUATION.{u}

/-- Article family FRECHET. Capstone combining 2 preceding capstones. -/
theorem family_FRECHET : ((type_of% @article_FRECHET.{u}) ∧ (type_of% @article_FRECHET2.{u})) :=
  (And.intro @article_FRECHET.{u} @article_FRECHET2.{u})

end MizarCCL.Capstone
