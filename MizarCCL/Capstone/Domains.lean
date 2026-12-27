module

public import MizarCCL.Capstone.Families

@[expose] public section

/-!
# Domain capstones

Level 3 of the MizarCCL capstone pyramid.
-/

namespace MizarCCL.Capstone

universe u v w x y

/-- Sets and finite sets. Capstone combining 13 preceding capstones. -/
theorem domain_Sets : ((((type_of% @family_HIDDEN.{u}) ∧ ((type_of% @family_TARSKI.{u}) ∧
    (type_of% @family_XBOOLE.{u}))) ∧ ((type_of% @family_XREGULAR.{u}) ∧
    ((type_of% @family_ENUMSET.{u}) ∧ (type_of% @family_XTUPLE.{u})))) ∧
    (((type_of% @family_ZFMISC.{u}) ∧ ((type_of% @family_SUBSET.{u}) ∧
    (type_of% @family_SETFAM.{u}))) ∧ (((type_of% @family_FRAENKEL.{u}) ∧
    (type_of% @family_MEMBER.{u})) ∧ ((type_of% @family_MEMBERED.{u}) ∧
    (type_of% @family_XBOOLEAN.{u}))))) :=
  (And.intro (And.intro (And.intro @family_HIDDEN.{u} (And.intro @family_TARSKI.{u}
    @family_XBOOLE.{u})) (And.intro @family_XREGULAR.{u} (And.intro @family_ENUMSET.{u}
    @family_XTUPLE.{u}))) (And.intro (And.intro @family_ZFMISC.{u} (And.intro @family_SUBSET.{u}
    @family_SETFAM.{u})) (And.intro (And.intro @family_FRAENKEL.{u} @family_MEMBER.{u}) (And.intro
    @family_MEMBERED.{u} @family_XBOOLEAN.{u}))))

/-- Relations and functions. Capstone combining 20 preceding capstones. -/
theorem domain_RelationsAndFunctions : (((((type_of% @family_RELAT.{u}) ∧
    (type_of% @family_RELSET.{u})) ∧ ((type_of% @family_GRFUNC.{u}) ∧ ((type_of% @family_FUNCT.{u})
    ∧ (type_of% @family_FUNCOP.{u})))) ∧ (((type_of% @family_FUNCSDOM.{u}) ∧
    (type_of% @family_PARTFUN.{u})) ∧ ((type_of% @family_VFUNCT.{u}) ∧ ((type_of% @family_BINOP.{u})
    ∧ (type_of% @family_MULTOP.{u}))))) ∧ ((((type_of% @family_MARGREL.{u}) ∧
    (type_of% @family_EQREL.{u})) ∧ ((type_of% @family_SYSREL.{u}) ∧ ((type_of% @family_TOLER.{u}) ∧
    (type_of% @family_SCHEME.{u})))) ∧ (((type_of% @family_DOMAIN.{u}) ∧
    (type_of% @family_EXTENS.{u})) ∧ ((type_of% @family_RECDEF.{u}) ∧ ((type_of% @family_MCART.{u})
    ∧ (type_of% @family_STRUCT.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @family_RELAT.{u} @family_RELSET.{u}) (And.intro
    @family_GRFUNC.{u} (And.intro @family_FUNCT.{u} @family_FUNCOP.{u}))) (And.intro (And.intro
    @family_FUNCSDOM.{u} @family_PARTFUN.{u}) (And.intro @family_VFUNCT.{u} (And.intro
    @family_BINOP.{u} @family_MULTOP.{u})))) (And.intro (And.intro (And.intro @family_MARGREL.{u}
    @family_EQREL.{u}) (And.intro @family_SYSREL.{u} (And.intro @family_TOLER.{u}
    @family_SCHEME.{u}))) (And.intro (And.intro @family_DOMAIN.{u} @family_EXTENS.{u}) (And.intro
    @family_RECDEF.{u} (And.intro @family_MCART.{u} @family_STRUCT.{u})))))

/-- Finite sequences and finite operations. Capstone combining 5 preceding capstones. -/
theorem domain_FiniteSequences : (((type_of% @family_FINSET.{u}) ∧ (type_of% @family_FINSUB.{u})) ∧
    ((type_of% @family_FINSEQ.{u}) ∧ ((type_of% @family_SETWISEO.{u}) ∧
    (type_of% @family_SETWOP.{u})))) :=
  (And.intro (And.intro @family_FINSET.{u} @family_FINSUB.{u}) (And.intro @family_FINSEQ.{u}
    (And.intro @family_SETWISEO.{u} @family_SETWOP.{u})))

/-- Ordinals, cardinals, and well-orderings. Capstone combining 5 preceding capstones. -/
theorem domain_OrdinalsAndCardinals : (((type_of% @family_ORDINAL.{u}) ∧
    (type_of% @family_CARD.{u})) ∧ ((type_of% @family_CLASSES.{u}) ∧ ((type_of% @family_WELLORD.{u})
    ∧ (type_of% @family_WELLSET.{u})))) :=
  (And.intro (And.intro @family_ORDINAL.{u} @family_CARD.{u}) (And.intro @family_CLASSES.{u}
    (And.intro @family_WELLORD.{u} @family_WELLSET.{u})))

/-- Formal logic, set-theoretic models, and discrete structures. Capstone combining 21 preceding capstones. -/
theorem domain_LogicAndDiscreteStructures : (((((type_of% @family_ZF_FUND.{u}) ∧
    (type_of% @family_ZF_LANG.{u})) ∧ ((type_of% @family_ZF_MODEL.{u}) ∧
    ((type_of% @family_ZFMODEL.{u}) ∧ (type_of% @family_ZF_REFLE.{u})))) ∧
    (((type_of% @family_CQC_LANG.{u}) ∧ (type_of% @family_CQC_SIM.{u})) ∧
    ((type_of% @family_CQC_THE.{u}) ∧ ((type_of% @family_QC_LANG.{u}) ∧
    (type_of% @family_VALUAT.{u}))))) ∧ ((((type_of% @family_LANG.{u}) ∧
    (type_of% @family_REWRITE.{u})) ∧ ((type_of% @family_TREES.{u}) ∧
    ((type_of% @family_DTCONSTR.{u}) ∧ (type_of% @family_GRAPH.{u})))) ∧
    (((type_of% @family_CIRCUIT.{u}) ∧ ((type_of% @family_PRE_CIRC.{u}) ∧
    (type_of% @family_PRE_FF.{u}))) ∧ ((type_of% @family_PRE_POLY.{u}) ∧
    ((type_of% @family_GOBOARD.{u}) ∧ (type_of% @family_ARROW.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @family_ZF_FUND.{u} @family_ZF_LANG.{u}) (And.intro
    @family_ZF_MODEL.{u} (And.intro @family_ZFMODEL.{u} @family_ZF_REFLE.{u}))) (And.intro
    (And.intro @family_CQC_LANG.{u} @family_CQC_SIM.{u}) (And.intro @family_CQC_THE.{u} (And.intro
    @family_QC_LANG.{u} @family_VALUAT.{u})))) (And.intro (And.intro (And.intro @family_LANG.{u}
    @family_REWRITE.{u}) (And.intro @family_TREES.{u} (And.intro @family_DTCONSTR.{u}
    @family_GRAPH.{u}))) (And.intro (And.intro @family_CIRCUIT.{u} (And.intro @family_PRE_CIRC.{u}
    @family_PRE_FF.{u})) (And.intro @family_PRE_POLY.{u} (And.intro @family_GOBOARD.{u}
    @family_ARROW.{u})))))

/-- Number systems and arithmetic. Capstone combining 21 preceding capstones. -/
theorem domain_Numbers : (((((type_of% @family_ARYTM.{u}) ∧ (type_of% @family_AXIOMS.{u})) ∧
    ((type_of% @family_BINARITH.{u}) ∧ ((type_of% @family_NAT.{u}) ∧ (type_of% @family_NAT_D.{u}))))
    ∧ (((type_of% @family_INT.{u}) ∧ (type_of% @family_RAT.{u})) ∧ ((type_of% @family_REAL.{u}) ∧
    ((type_of% @family_REALSET.{u}) ∧ (type_of% @family_XCMPLX.{u}))))) ∧
    ((((type_of% @family_XREAL.{u}) ∧ (type_of% @family_XXREAL.{u})) ∧
    ((type_of% @family_NUMBERS.{u}) ∧ ((type_of% @family_COMPLEX.{u}) ∧
    (type_of% @family_ABSVALUE.{u})))) ∧ (((type_of% @family_SQUARE.{u}) ∧
    ((type_of% @family_QUIN.{u}) ∧ (type_of% @family_POWER.{u}))) ∧ ((type_of% @family_PREPOWER.{u})
    ∧ ((type_of% @family_NEWTON.{u}) ∧ (type_of% @family_WSIERP.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @family_ARYTM.{u} @family_AXIOMS.{u}) (And.intro
    @family_BINARITH.{u} (And.intro @family_NAT.{u} @family_NAT_D.{u}))) (And.intro (And.intro
    @family_INT.{u} @family_RAT.{u}) (And.intro @family_REAL.{u} (And.intro @family_REALSET.{u}
    @family_XCMPLX.{u})))) (And.intro (And.intro (And.intro @family_XREAL.{u} @family_XXREAL.{u})
    (And.intro @family_NUMBERS.{u} (And.intro @family_COMPLEX.{u} @family_ABSVALUE.{u}))) (And.intro
    (And.intro @family_SQUARE.{u} (And.intro @family_QUIN.{u} @family_POWER.{u})) (And.intro
    @family_PREPOWER.{u} (And.intro @family_NEWTON.{u} @family_WSIERP.{u})))))

/-- Sequences, real functions, measure, and probability. Capstone combining 13 preceding capstones. -/
theorem domain_Analysis : ((((type_of% @family_SEQ.{u}) ∧ ((type_of% @family_SEQM.{u, v}) ∧
    (type_of% @family_COMSEQ.{u}))) ∧ ((type_of% @family_SERIES.{u}) ∧
    ((type_of% @family_LIMFUNC.{u}) ∧ (type_of% @family_RFINSEQ.{u})))) ∧
    (((type_of% @family_RFUNCT.{u}) ∧ ((type_of% @family_RVSUM.{u}) ∧
    (type_of% @family_SUPINF.{u}))) ∧ (((type_of% @family_VALUED.{u}) ∧
    (type_of% @family_WEIERSTR.{u})) ∧ ((type_of% @family_MEASURE.{u}) ∧
    (type_of% @family_PROB.{u}))))) :=
  (And.intro (And.intro (And.intro @family_SEQ.{u} (And.intro @family_SEQM.{u, v}
    @family_COMSEQ.{u})) (And.intro @family_SERIES.{u} (And.intro @family_LIMFUNC.{u}
    @family_RFINSEQ.{u}))) (And.intro (And.intro @family_RFUNCT.{u} (And.intro @family_RVSUM.{u}
    @family_SUPINF.{u})) (And.intro (And.intro @family_VALUED.{u} @family_WEIERSTR.{u}) (And.intro
    @family_MEASURE.{u} @family_PROB.{u}))))

/-- Groups, monoids, and universal algebra. Capstone combining 25 preceding capstones. -/
theorem domain_Algebra : (((((type_of% @family_GROUP.{u}) ∧ ((type_of% @family_GR_CY.{u}) ∧
    (type_of% @family_MONOID.{u}))) ∧ ((type_of% @family_ALG.{u}) ∧ ((type_of% @family_ALGSTR.{u}) ∧
    (type_of% @family_AUTALG.{u})))) ∧ (((type_of% @family_UNIALG.{u}) ∧
    ((type_of% @family_PRALG.{u}) ∧ (type_of% @family_INSTALG.{u}))) ∧
    ((type_of% @family_PBOOLE.{u}) ∧ ((type_of% @family_PZFMISC.{u}) ∧
    (type_of% @family_MSSUBFAM.{u}))))) ∧ ((((type_of% @family_MSUALG.{u}) ∧
    ((type_of% @family_MSUHOM.{u}) ∧ (type_of% @family_MSAFREE.{u}))) ∧
    ((type_of% @family_MSALIMIT.{u}) ∧ ((type_of% @family_MSATERM.{u}) ∧
    (type_of% @family_MSSCYC.{u})))) ∧ (((type_of% @family_MBOOLEAN.{u}) ∧
    ((type_of% @family_EQUATION.{u}) ∧ (type_of% @family_PUA2MSS.{u}))) ∧
    (((type_of% @family_CLOSURE.{u}) ∧ (type_of% @family_MIDSP.{u})) ∧ ((type_of% @family_MOD.{u}) ∧
    (type_of% @family_MATRIX.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @family_GROUP.{u} (And.intro @family_GR_CY.{u}
    @family_MONOID.{u})) (And.intro @family_ALG.{u} (And.intro @family_ALGSTR.{u}
    @family_AUTALG.{u}))) (And.intro (And.intro @family_UNIALG.{u} (And.intro @family_PRALG.{u}
    @family_INSTALG.{u})) (And.intro @family_PBOOLE.{u} (And.intro @family_PZFMISC.{u}
    @family_MSSUBFAM.{u})))) (And.intro (And.intro (And.intro @family_MSUALG.{u} (And.intro
    @family_MSUHOM.{u} @family_MSAFREE.{u})) (And.intro @family_MSALIMIT.{u} (And.intro
    @family_MSATERM.{u} @family_MSSCYC.{u}))) (And.intro (And.intro @family_MBOOLEAN.{u} (And.intro
    @family_EQUATION.{u} @family_PUA2MSS.{u})) (And.intro (And.intro @family_CLOSURE.{u}
    @family_MIDSP.{u}) (And.intro @family_MOD.{u} @family_MATRIX.{u})))))

/-- Linear spaces and geometry. Capstone combining 10 preceding capstones. -/
theorem domain_LinearSpaces : ((((type_of% @family_VECTSP.{u}) ∧ (type_of% @family_RLVECT.{u})) ∧
    ((type_of% @family_RLSUB.{u}) ∧ ((type_of% @family_BHSP.{u}) ∧ (type_of% @family_NORMSP.{u}))))
    ∧ (((type_of% @family_RUSUB.{u}) ∧ (type_of% @family_RSSPACE.{u, v, w, x, y})) ∧
    ((type_of% @family_CONVEX.{u}) ∧ ((type_of% @family_EUCLID.{u}) ∧
    (type_of% @family_SPPOL.{u}))))) :=
  (And.intro (And.intro (And.intro @family_VECTSP.{u} @family_RLVECT.{u}) (And.intro
    @family_RLSUB.{u} (And.intro @family_BHSP.{u} @family_NORMSP.{u}))) (And.intro (And.intro
    @family_RUSUB.{u} @family_RSSPACE.{u, v, w, x, y}) (And.intro @family_CONVEX.{u} (And.intro
    @family_EUCLID.{u} @family_SPPOL.{u}))))

/-- Orders, lattices, and filters. Capstone combining 7 preceding capstones. -/
theorem domain_Orders : (((type_of% @family_ORDERS.{u}) ∧ ((type_of% @family_LATTICE.{u}) ∧
    (type_of% @family_FILTER.{u}))) ∧ (((type_of% @family_NAT_LAT.{u}) ∧
    (type_of% @family_REAL_LAT.{u})) ∧ ((type_of% @family_QUANTAL.{u}) ∧
    (type_of% @family_ABIAN.{u})))) :=
  (And.intro (And.intro @family_ORDERS.{u} (And.intro @family_LATTICE.{u} @family_FILTER.{u}))
    (And.intro (And.intro @family_NAT_LAT.{u} @family_REAL_LAT.{u}) (And.intro @family_QUANTAL.{u}
    @family_ABIAN.{u})))

/-- The way-below relation. Capstone combining 1 preceding capstone. -/
theorem domain_WayBelow : (type_of% @family_WAYBEL.{u}) :=
  @family_WAYBEL.{u}

/-- Continuous lattices and domain theory. Capstone combining 3 preceding capstones. -/
theorem domain_ContinuousLattices : ((type_of% @family_YELLOW.{u}) ∧ ((type_of% @family_TDLAT.{u}) ∧
    (type_of% @family_COH_SP.{u}))) :=
  (And.intro @family_YELLOW.{u} (And.intro @family_TDLAT.{u} @family_COH_SP.{u}))

/-- General topology. Capstone combining 15 preceding capstones. -/
theorem domain_GeneralTopology : ((((type_of% @family_PRE_TOPC.{u}) ∧ ((type_of% @family_TOPS.{u}) ∧
    (type_of% @family_COMPTS.{u}))) ∧ (((type_of% @family_CONNSP.{u}) ∧
    (type_of% @family_BORSUK.{u})) ∧ ((type_of% @family_CANTOR.{u}) ∧
    (type_of% @family_FRECHET.{u})))) ∧ ((((type_of% @family_PCOMPS.{u}) ∧
    (type_of% @family_TEX.{u})) ∧ ((type_of% @family_TMAP.{u}) ∧ (type_of% @family_TSEP.{u}))) ∧
    (((type_of% @family_TSP.{u}) ∧ (type_of% @family_T_0TOPSP.{u})) ∧
    ((type_of% @family_URYSOHN.{u}) ∧ (type_of% @family_ALI.{u}))))) :=
  (And.intro (And.intro (And.intro @family_PRE_TOPC.{u} (And.intro @family_TOPS.{u}
    @family_COMPTS.{u})) (And.intro (And.intro @family_CONNSP.{u} @family_BORSUK.{u}) (And.intro
    @family_CANTOR.{u} @family_FRECHET.{u}))) (And.intro (And.intro (And.intro @family_PCOMPS.{u}
    @family_TEX.{u}) (And.intro @family_TMAP.{u} @family_TSEP.{u})) (And.intro (And.intro
    @family_TSP.{u} @family_T_0TOPSP.{u}) (And.intro @family_URYSOHN.{u} @family_ALI.{u}))))

/-- Metric spaces and topology of real spaces. Capstone combining 9 preceding capstones. -/
theorem domain_MetricAndRealTopology : ((((type_of% @family_HEINE.{u}) ∧
    (type_of% @family_RCOMP.{u})) ∧ ((type_of% @family_TBSP.{u}) ∧ (type_of% @family_TOPGRP.{u}))) ∧
    (((type_of% @family_TOPMETR.{u}) ∧ (type_of% @family_TOPREAL.{u})) ∧
    ((type_of% @family_TREAL.{u}) ∧ ((type_of% @family_METRIC.{u}) ∧
    (type_of% @family_RLTOPSP.{u}))))) :=
  (And.intro (And.intro (And.intro @family_HEINE.{u} @family_RCOMP.{u}) (And.intro @family_TBSP.{u}
    @family_TOPGRP.{u})) (And.intro (And.intro @family_TOPMETR.{u} @family_TOPREAL.{u}) (And.intro
    @family_TREAL.{u} (And.intro @family_METRIC.{u} @family_RLTOPSP.{u}))))

/-- Categories, functors, and natural transformations. Capstone combining 8 preceding capstones. -/
theorem domain_Categories : ((((type_of% @family_CAT.{u}) ∧ (type_of% @family_ALTCAT.{u})) ∧
    ((type_of% @family_FUNCTOR.{u}) ∧ (type_of% @family_ENS.{u}))) ∧ (((type_of% @family_GRCAT.{u})
    ∧ (type_of% @family_ISOCAT.{u})) ∧ ((type_of% @family_NATTRA.{u}) ∧
    (type_of% @family_OPPCAT.{u})))) :=
  (And.intro (And.intro (And.intro @family_CAT.{u} @family_ALTCAT.{u}) (And.intro
    @family_FUNCTOR.{u} @family_ENS.{u})) (And.intro (And.intro @family_GRCAT.{u}
    @family_ISOCAT.{u}) (And.intro @family_NATTRA.{u} @family_OPPCAT.{u})))

end MizarCCL.Capstone
