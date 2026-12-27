module

public import MizarCCL.VFUNCT_1
public import MizarCCL.VECTSP_6
public import MizarCCL.VECTSP_7
public import MizarCCL.GROUP_3
public import MizarCCL.GROUP_4
public import MizarCCL.GR_CY_1
public import MizarCCL.REALSET2
public import MizarCCL.CONNSP_2
public import MizarCCL.METRIC_3
public import MizarCCL.OPPCAT_1
public import MizarCCL.FILTER_1
public import MizarCCL.NAT_LAT
public import MizarCCL.GROUP_5
public import MizarCCL.CAT_3
public import MizarCCL.NATTRA_1
public import MizarCCL.MATRIX_1
public import MizarCCL.PCOMPS_1
public import MizarCCL.MIDSP_2
public import MizarCCL.ALI2
public import MizarCCL.BHSP_1
public import MizarCCL.BHSP_2
public import MizarCCL.ENS_1
public import MizarCCL.BORSUK_1
public import MizarCCL.TBSP_1
public import MizarCCL.GRCAT_1
public import MizarCCL.GROUP_6
public import MizarCCL.MATRIX_2
public import MizarCCL.MONOID_0
public import MizarCCL.RUSUB_1
public import MizarCCL.RUSUB_2
public import MizarCCL.RLVECT_4
public import MizarCCL.RUSUB_3
public import MizarCCL.RLVECT_5
public import MizarCCL.RUSUB_4
public import MizarCCL.T_0TOPSP
public import MizarCCL.CANTOR_1
public import MizarCCL.TSEP_1
public import MizarCCL.TDLAT_1
public import MizarCCL.LATTICE3
public import MizarCCL.TDLAT_2
public import MizarCCL.TDLAT_3
public import MizarCCL.TOPS_3
public import MizarCCL.URYSOHN1
public import MizarCCL.UNIALG_1
public import MizarCCL.UNIALG_2
public import MizarCCL.LANG1
public import MizarCCL.DTCONSTR
public import MizarCCL.PRALG_1
public import MizarCCL.YELLOW_0
public import MizarCCL.CAT_5
public import MizarCCL.ALTCAT_1
public import MizarCCL.ORDERS_3
public import MizarCCL.YELLOW_1
public import MizarCCL.WAYBEL_0
public import MizarCCL.QUANTAL1
public import MizarCCL.YELLOW_2
public import MizarCCL.WAYBEL_1
public import MizarCCL.YELLOW_3
public import MizarCCL.YELLOW_4
public import MizarCCL.TMAP_1
public import MizarCCL.TEX_1
public import MizarCCL.WAYBEL_2
public import MizarCCL.WAYBEL_3
public import MizarCCL.TEX_2
public import MizarCCL.TEX_4
public import MizarCCL.TSP_1
public import MizarCCL.YELLOW_8
public import MizarCCL.TOPMETR
public import MizarCCL.HEINE
public import MizarCCL.TREAL_1
public import MizarCCL.BORSUK_2
public import MizarCCL.YELLOW_6
public import MizarCCL.MSUALG_1
public import MizarCCL.PRALG_2
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.WAYBEL_5
public import MizarCCL.YELLOW_5
public import MizarCCL.YELLOW_7
public import MizarCCL.ALG_1
public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL_6
public import MizarCCL.WAYBEL_7
public import MizarCCL.WAYBEL_8
public import MizarCCL.WAYBEL_9
public import MizarCCL.WAYBEL11
public import MizarCCL.YELLOW_9
public import MizarCCL.TOPGRP_1
public import MizarCCL.RUSUB_5
public import MizarCCL.CONVEX1
public import MizarCCL.MSAFREE
public import MizarCCL.MSUALG_4

@[expose] public section

/-!
# Article capstones, part 3

Level 1 of the MizarCCL capstone pyramid.
-/

namespace MizarCCL.Capstone

universe u v w x y

/-- Conjunction of the 55 frontier theorems of VFUNCT_1. -/
theorem article_VFUNCT_1 : ((((((type_of% @VFUNCT_1.fAdd_isPartFunc.{u}) ∧
    ((type_of% @VFUNCT_1.fSub_isPartFunc.{u}) ∧ (type_of% @VFUNCT_1.fAdd_isTotal.{u}))) ∧
    ((type_of% @VFUNCT_1.fMul_isPartFunc.{u}) ∧ ((type_of% @VFUNCT_1.fMul_isTotal.{u}) ∧
    (type_of% @VFUNCT_1.fSmul_isPartFunc.{u})))) ∧ (((type_of% @VFUNCT_1.fSmul_isTotal.{u}) ∧
    ((type_of% @VFUNCT_1.fNeg_isTotal.{u}) ∧ (type_of% @VFUNCT_1.th1.{u}))) ∧
    (((type_of% @VFUNCT_1.th2.{u}) ∧ (type_of% @VFUNCT_1.th3.{u})) ∧ ((type_of% @VFUNCT_1.th4.{u}) ∧
    (type_of% @VFUNCT_1.th5.{u}))))) ∧ ((((type_of% @VFUNCT_1.th6.{u}) ∧
    ((type_of% @VFUNCT_1.th7.{u}) ∧ (type_of% @VFUNCT_1.th8.{u}))) ∧ (((type_of% @VFUNCT_1.th9.{u})
    ∧ (type_of% @VFUNCT_1.th10.{u})) ∧ ((type_of% @VFUNCT_1.th11.{u}) ∧
    (type_of% @VFUNCT_1.th12.{u})))) ∧ (((type_of% @VFUNCT_1.th13.{u}) ∧
    ((type_of% @VFUNCT_1.th14.{u}) ∧ (type_of% @VFUNCT_1.th15.{u}))) ∧
    (((type_of% @VFUNCT_1.th16.{u}) ∧ (type_of% @VFUNCT_1.th17.{u})) ∧
    ((type_of% @VFUNCT_1.th18.{u}) ∧ (type_of% @VFUNCT_1.th19.{u})))))) ∧
    (((((type_of% @VFUNCT_1.th20.{u}) ∧ ((type_of% @VFUNCT_1.th21.{u}) ∧
    (type_of% @VFUNCT_1.th22.{u}))) ∧ (((type_of% @VFUNCT_1.th23.{u}) ∧
    (type_of% @VFUNCT_1.th26.{u})) ∧ ((type_of% @VFUNCT_1.th28.{u}) ∧
    (type_of% @VFUNCT_1.th30.{u})))) ∧ (((type_of% @VFUNCT_1.th31.{u}) ∧
    ((type_of% @VFUNCT_1.th32.{u}) ∧ (type_of% @VFUNCT_1.th33.{u}))) ∧
    (((type_of% @VFUNCT_1.th34.{u}) ∧ (type_of% @VFUNCT_1.th35.{u})) ∧
    ((type_of% @VFUNCT_1.th36.{u}) ∧ (type_of% @VFUNCT_1.th37.{u}))))) ∧
    ((((type_of% @VFUNCT_1.th38.{u}) ∧ ((type_of% @VFUNCT_1.th39.{u}) ∧
    (type_of% @VFUNCT_1.th40.{u}))) ∧ (((type_of% @VFUNCT_1.th41.{u}) ∧
    (type_of% @VFUNCT_1.th43.{u})) ∧ ((type_of% @VFUNCT_1.th47.{u}) ∧
    (type_of% @VFUNCT_1.th49.{u})))) ∧ (((type_of% @VFUNCT_1.th50.{u}) ∧
    ((type_of% @VFUNCT_1.th51.{u}) ∧ (type_of% @VFUNCT_1.th52.{u}))) ∧
    (((type_of% @VFUNCT_1.th53.{u}) ∧ (type_of% @VFUNCT_1.th55.{u})) ∧
    ((type_of% @VFUNCT_1.th56.{u}) ∧ (type_of% @VFUNCT_1.th57.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @VFUNCT_1.fAdd_isPartFunc.{u} (And.intro
    @VFUNCT_1.fSub_isPartFunc.{u} @VFUNCT_1.fAdd_isTotal.{u})) (And.intro
    @VFUNCT_1.fMul_isPartFunc.{u} (And.intro @VFUNCT_1.fMul_isTotal.{u}
    @VFUNCT_1.fSmul_isPartFunc.{u}))) (And.intro (And.intro @VFUNCT_1.fSmul_isTotal.{u} (And.intro
    @VFUNCT_1.fNeg_isTotal.{u} @VFUNCT_1.th1.{u})) (And.intro (And.intro @VFUNCT_1.th2.{u}
    @VFUNCT_1.th3.{u}) (And.intro @VFUNCT_1.th4.{u} @VFUNCT_1.th5.{u})))) (And.intro (And.intro
    (And.intro @VFUNCT_1.th6.{u} (And.intro @VFUNCT_1.th7.{u} @VFUNCT_1.th8.{u})) (And.intro
    (And.intro @VFUNCT_1.th9.{u} @VFUNCT_1.th10.{u}) (And.intro @VFUNCT_1.th11.{u}
    @VFUNCT_1.th12.{u}))) (And.intro (And.intro @VFUNCT_1.th13.{u} (And.intro @VFUNCT_1.th14.{u}
    @VFUNCT_1.th15.{u})) (And.intro (And.intro @VFUNCT_1.th16.{u} @VFUNCT_1.th17.{u}) (And.intro
    @VFUNCT_1.th18.{u} @VFUNCT_1.th19.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @VFUNCT_1.th20.{u} (And.intro @VFUNCT_1.th21.{u} @VFUNCT_1.th22.{u})) (And.intro (And.intro
    @VFUNCT_1.th23.{u} @VFUNCT_1.th26.{u}) (And.intro @VFUNCT_1.th28.{u} @VFUNCT_1.th30.{u})))
    (And.intro (And.intro @VFUNCT_1.th31.{u} (And.intro @VFUNCT_1.th32.{u} @VFUNCT_1.th33.{u}))
    (And.intro (And.intro @VFUNCT_1.th34.{u} @VFUNCT_1.th35.{u}) (And.intro @VFUNCT_1.th36.{u}
    @VFUNCT_1.th37.{u})))) (And.intro (And.intro (And.intro @VFUNCT_1.th38.{u} (And.intro
    @VFUNCT_1.th39.{u} @VFUNCT_1.th40.{u})) (And.intro (And.intro @VFUNCT_1.th41.{u}
    @VFUNCT_1.th43.{u}) (And.intro @VFUNCT_1.th47.{u} @VFUNCT_1.th49.{u}))) (And.intro (And.intro
    @VFUNCT_1.th50.{u} (And.intro @VFUNCT_1.th51.{u} @VFUNCT_1.th52.{u})) (And.intro (And.intro
    @VFUNCT_1.th53.{u} @VFUNCT_1.th55.{u}) (And.intro @VFUNCT_1.th56.{u} @VFUNCT_1.th57.{u}))))))

/-- Conjunction of the 24 frontier theorems of VECTSP_6. -/
theorem article_VECTSP_6 : (((((type_of% @VECTSP_6.th1.{u}) ∧ ((type_of% @VECTSP_6.th7.{u}) ∧
    (type_of% @VECTSP_6.th8.{u}))) ∧ ((type_of% @VECTSP_6.th9.{u}) ∧ ((type_of% @VECTSP_6.th10.{u})
    ∧ (type_of% @VECTSP_6.th11.{u})))) ∧ (((type_of% @VECTSP_6.th12.{u}) ∧
    ((type_of% @VECTSP_6.th13.{u}) ∧ (type_of% @VECTSP_6.SumLC_def6.{u}))) ∧
    ((type_of% @VECTSP_6.th19.{u}) ∧ ((type_of% @VECTSP_6.th20.{u}) ∧
    (type_of% @VECTSP_6.th21.{u}))))) ∧ ((((type_of% @VECTSP_6.th26.{u}) ∧
    ((type_of% @VECTSP_6.th27.{u}) ∧ (type_of% @VECTSP_6.th30.{u}))) ∧
    ((type_of% @VECTSP_6.th32.{u}) ∧ ((type_of% @VECTSP_6.th33.{u}) ∧
    (type_of% @VECTSP_6.th34.{u})))) ∧ (((type_of% @VECTSP_6.th35.{u}) ∧
    ((type_of% @VECTSP_6.th37.{u}) ∧ (type_of% @VECTSP_6.th41.{u}))) ∧
    ((type_of% @VECTSP_6.th42.{u}) ∧ ((type_of% @VECTSP_6.th43.{u}) ∧
    (type_of% @VECTSP_6.th47.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @VECTSP_6.th1.{u} (And.intro @VECTSP_6.th7.{u}
    @VECTSP_6.th8.{u})) (And.intro @VECTSP_6.th9.{u} (And.intro @VECTSP_6.th10.{u}
    @VECTSP_6.th11.{u}))) (And.intro (And.intro @VECTSP_6.th12.{u} (And.intro @VECTSP_6.th13.{u}
    @VECTSP_6.SumLC_def6.{u})) (And.intro @VECTSP_6.th19.{u} (And.intro @VECTSP_6.th20.{u}
    @VECTSP_6.th21.{u})))) (And.intro (And.intro (And.intro @VECTSP_6.th26.{u} (And.intro
    @VECTSP_6.th27.{u} @VECTSP_6.th30.{u})) (And.intro @VECTSP_6.th32.{u} (And.intro
    @VECTSP_6.th33.{u} @VECTSP_6.th34.{u}))) (And.intro (And.intro @VECTSP_6.th35.{u} (And.intro
    @VECTSP_6.th37.{u} @VECTSP_6.th41.{u})) (And.intro @VECTSP_6.th42.{u} (And.intro
    @VECTSP_6.th43.{u} @VECTSP_6.th47.{u})))))

/-- Conjunction of the 14 frontier theorems of VECTSP_7. -/
theorem article_VECTSP_7 : ((((type_of% @VECTSP_7.exists_finite_linearlyIndependent.{u}) ∧
    ((type_of% @VECTSP_7.th1.{u}) ∧ (type_of% @VECTSP_7.th3.{u}))) ∧ (((type_of% @VECTSP_7.th4.{u})
    ∧ (type_of% @VECTSP_7.th5.{u})) ∧ ((type_of% @VECTSP_7.th9.{u}) ∧
    (type_of% @VECTSP_7.th10.{u})))) ∧ (((type_of% @VECTSP_7.th12.{u}) ∧
    ((type_of% @VECTSP_7.th14.{u}) ∧ (type_of% @VECTSP_7.th15.{u}))) ∧
    (((type_of% @VECTSP_7.th16.{u}) ∧ (type_of% @VECTSP_7.exists_basis.{u})) ∧
    ((type_of% @VECTSP_7.th19.{u}) ∧ (type_of% @VECTSP_7.th20.{u}))))) :=
  (And.intro (And.intro (And.intro @VECTSP_7.exists_finite_linearlyIndependent.{u} (And.intro
    @VECTSP_7.th1.{u} @VECTSP_7.th3.{u})) (And.intro (And.intro @VECTSP_7.th4.{u} @VECTSP_7.th5.{u})
    (And.intro @VECTSP_7.th9.{u} @VECTSP_7.th10.{u}))) (And.intro (And.intro @VECTSP_7.th12.{u}
    (And.intro @VECTSP_7.th14.{u} @VECTSP_7.th15.{u})) (And.intro (And.intro @VECTSP_7.th16.{u}
    @VECTSP_7.exists_basis.{u}) (And.intro @VECTSP_7.th19.{u} @VECTSP_7.th20.{u}))))

/-- Conjunction of the 55 frontier theorems of GROUP_3. -/
theorem article_GROUP_3 : ((((((type_of% @GROUP_3.th2.{u}) ∧ ((type_of% @GROUP_3.th3.{u}) ∧
    (type_of% @GROUP_3.th6.{u}))) ∧ ((type_of% @GROUP_3.th7.{u}) ∧ ((type_of% @GROUP_3.th8.{u}) ∧
    (type_of% @GROUP_3.th10.{u})))) ∧ (((type_of% @GROUP_3.th11.{u}) ∧ ((type_of% @GROUP_3.th12.{u})
    ∧ (type_of% @GROUP_3.th13.{u}))) ∧ (((type_of% @GROUP_3.th14.{u}) ∧
    (type_of% @GROUP_3.th32.{u})) ∧ ((type_of% @GROUP_3.th36.{u}) ∧ (type_of% @GROUP_3.th38.{u})))))
    ∧ ((((type_of% @GROUP_3.th39.{u}) ∧ ((type_of% @GROUP_3.th40.{u}) ∧
    (type_of% @GROUP_3.th43.{u}))) ∧ (((type_of% @GROUP_3.th44.{u}) ∧ (type_of% @GROUP_3.th45.{u}))
    ∧ ((type_of% @GROUP_3.th46.{u}) ∧ (type_of% @GROUP_3.th48.{u})))) ∧
    (((type_of% @GROUP_3.th49.{u}) ∧ ((type_of% @GROUP_3.th51.{u}) ∧ (type_of% @GROUP_3.th57.{u})))
    ∧ (((type_of% @GROUP_3.th60.{u}) ∧ (type_of% @GROUP_3.th61.{u})) ∧ ((type_of% @GROUP_3.th66.{u})
    ∧ (type_of% @GROUP_3.th68.{u})))))) ∧ (((((type_of% @GROUP_3.th70.{u}) ∧
    ((type_of% @GROUP_3.th72.{u}) ∧ (type_of% @GROUP_3.th78.{u}))) ∧ (((type_of% @GROUP_3.th84.{u})
    ∧ (type_of% @GROUP_3.th85.{u})) ∧ ((type_of% @GROUP_3.th86.{u}) ∧
    (type_of% @GROUP_3.th87.{u})))) ∧ (((type_of% @GROUP_3.th93.{u}) ∧ ((type_of% @GROUP_3.th98.{u})
    ∧ (type_of% @GROUP_3.th99.{u}))) ∧ (((type_of% @GROUP_3.th101.{u}) ∧
    (type_of% @GROUP_3.th110.{u})) ∧ ((type_of% @GROUP_3.th111.{u}) ∧
    (type_of% @GROUP_3.th112.{u}))))) ∧ ((((type_of% @GROUP_3.th115.{u}) ∧
    ((type_of% @GROUP_3.th116.{u}) ∧ (type_of% @GROUP_3.th118.{u}))) ∧
    (((type_of% @GROUP_3.th119.{u}) ∧ (type_of% @GROUP_3.th121.{u})) ∧
    ((type_of% @GROUP_3.th123.{u}) ∧ (type_of% @GROUP_3.th126.{u})))) ∧
    (((type_of% @GROUP_3.th127.{u}) ∧ ((type_of% @GROUP_3.th128.{u}) ∧
    (type_of% @GROUP_3.th131.{u}))) ∧ (((type_of% @GROUP_3.th133.{u}) ∧
    (type_of% @GROUP_3.th136.{u})) ∧ ((type_of% @GROUP_3.th138.{u}) ∧
    (type_of% @GROUP_3.th139.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @GROUP_3.th2.{u} (And.intro
    @GROUP_3.th3.{u} @GROUP_3.th6.{u})) (And.intro @GROUP_3.th7.{u} (And.intro @GROUP_3.th8.{u}
    @GROUP_3.th10.{u}))) (And.intro (And.intro @GROUP_3.th11.{u} (And.intro @GROUP_3.th12.{u}
    @GROUP_3.th13.{u})) (And.intro (And.intro @GROUP_3.th14.{u} @GROUP_3.th32.{u}) (And.intro
    @GROUP_3.th36.{u} @GROUP_3.th38.{u})))) (And.intro (And.intro (And.intro @GROUP_3.th39.{u}
    (And.intro @GROUP_3.th40.{u} @GROUP_3.th43.{u})) (And.intro (And.intro @GROUP_3.th44.{u}
    @GROUP_3.th45.{u}) (And.intro @GROUP_3.th46.{u} @GROUP_3.th48.{u}))) (And.intro (And.intro
    @GROUP_3.th49.{u} (And.intro @GROUP_3.th51.{u} @GROUP_3.th57.{u})) (And.intro (And.intro
    @GROUP_3.th60.{u} @GROUP_3.th61.{u}) (And.intro @GROUP_3.th66.{u} @GROUP_3.th68.{u})))))
    (And.intro (And.intro (And.intro (And.intro @GROUP_3.th70.{u} (And.intro @GROUP_3.th72.{u}
    @GROUP_3.th78.{u})) (And.intro (And.intro @GROUP_3.th84.{u} @GROUP_3.th85.{u}) (And.intro
    @GROUP_3.th86.{u} @GROUP_3.th87.{u}))) (And.intro (And.intro @GROUP_3.th93.{u} (And.intro
    @GROUP_3.th98.{u} @GROUP_3.th99.{u})) (And.intro (And.intro @GROUP_3.th101.{u}
    @GROUP_3.th110.{u}) (And.intro @GROUP_3.th111.{u} @GROUP_3.th112.{u})))) (And.intro (And.intro
    (And.intro @GROUP_3.th115.{u} (And.intro @GROUP_3.th116.{u} @GROUP_3.th118.{u})) (And.intro
    (And.intro @GROUP_3.th119.{u} @GROUP_3.th121.{u}) (And.intro @GROUP_3.th123.{u}
    @GROUP_3.th126.{u}))) (And.intro (And.intro @GROUP_3.th127.{u} (And.intro @GROUP_3.th128.{u}
    @GROUP_3.th131.{u})) (And.intro (And.intro @GROUP_3.th133.{u} @GROUP_3.th136.{u}) (And.intro
    @GROUP_3.th138.{u} @GROUP_3.th139.{u}))))))

/-- Conjunction of the 36 frontier theorems of GROUP_4. -/
theorem article_GROUP_4 : ((((((type_of% @GROUP_4.sch_SubgrSep.{u}) ∧ (type_of% @GROUP_4.th3.{u})) ∧
    ((type_of% @GROUP_4.th11.{u}) ∧ (type_of% @GROUP_4.th12.{u}))) ∧ (((type_of% @GROUP_4.th13.{u})
    ∧ (type_of% @GROUP_4.th15.{u})) ∧ ((type_of% @GROUP_4.th16.{u}) ∧ ((type_of% @GROUP_4.th17.{u})
    ∧ (type_of% @GROUP_4.th24.{u}))))) ∧ ((((type_of% @GROUP_4.th25.{u}) ∧
    (type_of% @GROUP_4.th26.{u})) ∧ ((type_of% @GROUP_4.th27.{u}) ∧ (type_of% @GROUP_4.th29.{u}))) ∧
    (((type_of% @GROUP_4.th30.{u}) ∧ (type_of% @GROUP_4.th33.{u})) ∧ ((type_of% @GROUP_4.th34.{u}) ∧
    ((type_of% @GROUP_4.th36.{u}) ∧ (type_of% @GROUP_4.th40.{u})))))) ∧
    (((((type_of% @GROUP_4.th42.{u}) ∧ (type_of% @GROUP_4.th43.{u})) ∧ ((type_of% @GROUP_4.th44.{u})
    ∧ (type_of% @GROUP_4.th46.{u}))) ∧ (((type_of% @GROUP_4.th47.{u}) ∧
    (type_of% @GROUP_4.th48.{u})) ∧ ((type_of% @GROUP_4.th52.{u}) ∧ ((type_of% @GROUP_4.th54.{u}) ∧
    (type_of% @GROUP_4.th55.{u}))))) ∧ ((((type_of% @GROUP_4.th58.{u}) ∧
    (type_of% @GROUP_4.th64.{u})) ∧ ((type_of% @GROUP_4.th65.{u}) ∧ (type_of% @GROUP_4.th68.{u}))) ∧
    (((type_of% @GROUP_4.th69.{u}) ∧ (type_of% @GROUP_4.th70.{u})) ∧ ((type_of% @GROUP_4.th71.{u}) ∧
    ((type_of% @GROUP_4.th72.{u}) ∧ (type_of% @GROUP_4.th73.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @GROUP_4.sch_SubgrSep.{u} @GROUP_4.th3.{u})
    (And.intro @GROUP_4.th11.{u} @GROUP_4.th12.{u})) (And.intro (And.intro @GROUP_4.th13.{u}
    @GROUP_4.th15.{u}) (And.intro @GROUP_4.th16.{u} (And.intro @GROUP_4.th17.{u}
    @GROUP_4.th24.{u})))) (And.intro (And.intro (And.intro @GROUP_4.th25.{u} @GROUP_4.th26.{u})
    (And.intro @GROUP_4.th27.{u} @GROUP_4.th29.{u})) (And.intro (And.intro @GROUP_4.th30.{u}
    @GROUP_4.th33.{u}) (And.intro @GROUP_4.th34.{u} (And.intro @GROUP_4.th36.{u}
    @GROUP_4.th40.{u}))))) (And.intro (And.intro (And.intro (And.intro @GROUP_4.th42.{u}
    @GROUP_4.th43.{u}) (And.intro @GROUP_4.th44.{u} @GROUP_4.th46.{u})) (And.intro (And.intro
    @GROUP_4.th47.{u} @GROUP_4.th48.{u}) (And.intro @GROUP_4.th52.{u} (And.intro @GROUP_4.th54.{u}
    @GROUP_4.th55.{u})))) (And.intro (And.intro (And.intro @GROUP_4.th58.{u} @GROUP_4.th64.{u})
    (And.intro @GROUP_4.th65.{u} @GROUP_4.th68.{u})) (And.intro (And.intro @GROUP_4.th69.{u}
    @GROUP_4.th70.{u}) (And.intro @GROUP_4.th71.{u} (And.intro @GROUP_4.th72.{u}
    @GROUP_4.th73.{u}))))))

/-- Conjunction of the 8 frontier theorems of GR_CY_1. -/
theorem article_GR_CY_1 : ((((type_of% @GR_CY_1.th2.{u}) ∧ (type_of% @GR_CY_1.th10.{u})) ∧
    ((type_of% @GR_CY_1.th19.{u}) ∧ (type_of% @GR_CY_1.th20.{u}))) ∧ (((type_of% @GR_CY_1.th21.{u})
    ∧ (type_of% @GR_CY_1.cyclic_isCommutative.{u})) ∧ ((type_of% @GR_CY_1.INTGroup_isCyclic.{u}) ∧
    (type_of% @GR_CY_1.INTGroupN_isCyclic.{u})))) :=
  (And.intro (And.intro (And.intro @GR_CY_1.th2.{u} @GR_CY_1.th10.{u}) (And.intro @GR_CY_1.th19.{u}
    @GR_CY_1.th20.{u})) (And.intro (And.intro @GR_CY_1.th21.{u} @GR_CY_1.cyclic_isCommutative.{u})
    (And.intro @GR_CY_1.INTGroup_isCyclic.{u} @GR_CY_1.INTGroupN_isCyclic.{u})))

/-- Conjunction of the 22 frontier theorems of REALSET2. -/
theorem article_REALSET2 : (((((type_of% @REALSET2.dL_Z_2_nonEmpty_nonDegenerated.{u}) ∧
    (type_of% @REALSET2.dL_Z_2_carrier_isNaturalMembered.{u})) ∧
    ((type_of% @REALSET2.dL_Z_2_exists_empty_elem.{u}) ∧ ((type_of% @REALSET2.def4.{u}) ∧
    (type_of% @REALSET2.exists_FieldLike_DoubleLoopStr.{u})))) ∧
    (((type_of% @REALSET2.omf_isDnT.{u}) ∧ ((type_of% @REALSET2.th1.{u}) ∧
    (type_of% @REALSET2.th2.{u}))) ∧ ((type_of% @REALSET2.th8.{u}) ∧ ((type_of% @REALSET2.th9.{u}) ∧
    (type_of% @REALSET2.th10.{u}))))) ∧ ((((type_of% @REALSET2.th11.{u}) ∧
    (type_of% @REALSET2.th12.{u})) ∧ ((type_of% @REALSET2.th15.{u}) ∧ ((type_of% @REALSET2.th16.{u})
    ∧ (type_of% @REALSET2.th17.{u})))) ∧ (((type_of% @REALSET2.th18.{u}) ∧
    ((type_of% @REALSET2.isPreField_isField.{u}) ∧ (type_of% @REALSET2.th23.{u}))) ∧
    ((type_of% @REALSET2.th24.{u}) ∧ ((type_of% @REALSET2.th25.{u}) ∧
    (type_of% @REALSET2.th26.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @REALSET2.dL_Z_2_nonEmpty_nonDegenerated.{u}
    @REALSET2.dL_Z_2_carrier_isNaturalMembered.{u}) (And.intro
    @REALSET2.dL_Z_2_exists_empty_elem.{u} (And.intro @REALSET2.def4.{u}
    @REALSET2.exists_FieldLike_DoubleLoopStr.{u}))) (And.intro (And.intro @REALSET2.omf_isDnT.{u}
    (And.intro @REALSET2.th1.{u} @REALSET2.th2.{u})) (And.intro @REALSET2.th8.{u} (And.intro
    @REALSET2.th9.{u} @REALSET2.th10.{u})))) (And.intro (And.intro (And.intro @REALSET2.th11.{u}
    @REALSET2.th12.{u}) (And.intro @REALSET2.th15.{u} (And.intro @REALSET2.th16.{u}
    @REALSET2.th17.{u}))) (And.intro (And.intro @REALSET2.th18.{u} (And.intro
    @REALSET2.isPreField_isField.{u} @REALSET2.th23.{u})) (And.intro @REALSET2.th24.{u} (And.intro
    @REALSET2.th25.{u} @REALSET2.th26.{u})))))

/-- Conjunction of the 20 frontier theorems of CONNSP_2. -/
theorem article_CONNSP_2 : (((((type_of% @CONNSP_2.neighborhoodOfPoint_exists.{u}) ∧
    (type_of% @CONNSP_2.def2.{u})) ∧ ((type_of% @CONNSP_2.neighborhoodOfSet_exists.{u}) ∧
    ((type_of% @CONNSP_2.th1.{u}) ∧ (type_of% @CONNSP_2.th8.{u})))) ∧
    (((type_of% @CONNSP_2.th12.{u}) ∧ (type_of% @CONNSP_2.def3.{u})) ∧
    ((type_of% @CONNSP_2.def4.{u}) ∧ ((type_of% @CONNSP_2.def5.{u}) ∧
    (type_of% @CONNSP_2.def6.{u}))))) ∧ ((((type_of% @CONNSP_2.th19.{u}) ∧
    (type_of% @CONNSP_2.th21.{u})) ∧ ((type_of% @CONNSP_2.def7.{u}) ∧
    ((type_of% @CONNSP_2.qComponentOf_isSubset.{u}) ∧ (type_of% @CONNSP_2.th23.{u})))) ∧
    (((type_of% @CONNSP_2.th24.{u}) ∧ (type_of% @CONNSP_2.th25.{u})) ∧
    ((type_of% @CONNSP_2.th26.{u}) ∧ ((type_of% @CONNSP_2.th28.{u}) ∧
    (type_of% @CONNSP_2.th29.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @CONNSP_2.neighborhoodOfPoint_exists.{u}
    @CONNSP_2.def2.{u}) (And.intro @CONNSP_2.neighborhoodOfSet_exists.{u} (And.intro
    @CONNSP_2.th1.{u} @CONNSP_2.th8.{u}))) (And.intro (And.intro @CONNSP_2.th12.{u}
    @CONNSP_2.def3.{u}) (And.intro @CONNSP_2.def4.{u} (And.intro @CONNSP_2.def5.{u}
    @CONNSP_2.def6.{u})))) (And.intro (And.intro (And.intro @CONNSP_2.th19.{u} @CONNSP_2.th21.{u})
    (And.intro @CONNSP_2.def7.{u} (And.intro @CONNSP_2.qComponentOf_isSubset.{u}
    @CONNSP_2.th23.{u}))) (And.intro (And.intro @CONNSP_2.th24.{u} @CONNSP_2.th25.{u}) (And.intro
    @CONNSP_2.th26.{u} (And.intro @CONNSP_2.th28.{u} @CONNSP_2.th29.{u})))))

/-- Conjunction of the 25 frontier theorems of METRIC_3. -/
theorem article_METRIC_3 : (((((type_of% @METRIC_3.MetrSpaceCart4_isMetrSpace.{u}) ∧
    ((type_of% @METRIC_3.taxi_dist2_isFunctionOf.{u}) ∧ (type_of% @METRIC_3.def16.{u}))) ∧
    ((type_of% @METRIC_3.th19.{u}) ∧ ((type_of% @METRIC_3.th20.{u}) ∧
    (type_of% @METRIC_3.th21.{u})))) ∧ (((type_of% @METRIC_3.RealSpaceCart2_isMetrSpace.{u}) ∧
    ((type_of% @METRIC_3.Eukl_dist2_isFunctionOf.{u}) ∧ (type_of% @METRIC_3.def18.{u}))) ∧
    ((type_of% @METRIC_3.th22.{u}) ∧ ((type_of% @METRIC_3.th23.{u}) ∧
    (type_of% @METRIC_3.th24.{u}))))) ∧ ((((type_of% @METRIC_3.EuklSpace2_isMetrSpace.{u}) ∧
    ((type_of% @METRIC_3.taxi_dist3_isFunctionOf.{u}) ∧ (type_of% @METRIC_3.def20.{u}))) ∧
    ((type_of% @METRIC_3.th25.{u}) ∧ ((type_of% @METRIC_3.th26.{u}) ∧
    (type_of% @METRIC_3.th27.{u})))) ∧ (((type_of% @METRIC_3.RealSpaceCart3_isMetrSpace.{u}) ∧
    ((type_of% @METRIC_3.Eukl_dist3_isFunctionOf.{u}) ∧ (type_of% @METRIC_3.def22.{u}))) ∧
    (((type_of% @METRIC_3.th28.{u}) ∧ (type_of% @METRIC_3.th29.{u})) ∧
    ((type_of% @METRIC_3.th30.{u}) ∧ (type_of% @METRIC_3.EuklSpace3_isMetrSpace.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @METRIC_3.MetrSpaceCart4_isMetrSpace.{u} (And.intro
    @METRIC_3.taxi_dist2_isFunctionOf.{u} @METRIC_3.def16.{u})) (And.intro @METRIC_3.th19.{u}
    (And.intro @METRIC_3.th20.{u} @METRIC_3.th21.{u}))) (And.intro (And.intro
    @METRIC_3.RealSpaceCart2_isMetrSpace.{u} (And.intro @METRIC_3.Eukl_dist2_isFunctionOf.{u}
    @METRIC_3.def18.{u})) (And.intro @METRIC_3.th22.{u} (And.intro @METRIC_3.th23.{u}
    @METRIC_3.th24.{u})))) (And.intro (And.intro (And.intro @METRIC_3.EuklSpace2_isMetrSpace.{u}
    (And.intro @METRIC_3.taxi_dist3_isFunctionOf.{u} @METRIC_3.def20.{u})) (And.intro
    @METRIC_3.th25.{u} (And.intro @METRIC_3.th26.{u} @METRIC_3.th27.{u}))) (And.intro (And.intro
    @METRIC_3.RealSpaceCart3_isMetrSpace.{u} (And.intro @METRIC_3.Eukl_dist3_isFunctionOf.{u}
    @METRIC_3.def22.{u})) (And.intro (And.intro @METRIC_3.th28.{u} @METRIC_3.th29.{u}) (And.intro
    @METRIC_3.th30.{u} @METRIC_3.EuklSpace3_isMetrSpace.{u})))))

/-- Conjunction of the 58 frontier theorems of OPPCAT_1. -/
theorem article_OPPCAT_1 : ((((((type_of% @OPPCAT_1.swapDom_isPartFunc.{u}) ∧
    ((type_of% @OPPCAT_1.th2.{u}) ∧ (type_of% @OPPCAT_1.th3.{u}))) ∧ (((type_of% @OPPCAT_1.th4.{u})
    ∧ (type_of% @OPPCAT_1.oppHomMor_isMorphismOf.{u})) ∧ ((type_of% @OPPCAT_1.th7.{u}) ∧
    (type_of% @OPPCAT_1.th8.{u})))) ∧ (((type_of% @OPPCAT_1.th9.{u}) ∧
    ((type_of% @OPPCAT_1.th10.{u}) ∧ (type_of% @OPPCAT_1.th11.{u}))) ∧
    (((type_of% @OPPCAT_1.th12.{u}) ∧ (type_of% @OPPCAT_1.th13.{u})) ∧
    ((type_of% @OPPCAT_1.th17.{u}) ∧ (type_of% @OPPCAT_1.th18.{u}))))) ∧
    ((((type_of% @OPPCAT_1.th19.{u}) ∧ ((type_of% @OPPCAT_1.th22.{u}) ∧
    (type_of% @OPPCAT_1.th23.{u}))) ∧ (((type_of% @OPPCAT_1.th26.{u}) ∧
    (type_of% @OPPCAT_1.slashStar_isFunctionOf.{u})) ∧ ((type_of% @OPPCAT_1.slashStar_def.{u}) ∧
    (type_of% @OPPCAT_1.slashStar_unique.{u})))) ∧ ((((type_of% @OPPCAT_1.th27.{u}) ∧
    (type_of% @OPPCAT_1.th29.{u})) ∧ ((type_of% @OPPCAT_1.exists_isContravariantFunctor.{u}) ∧
    (type_of% @OPPCAT_1.th37.{u}))) ∧ (((type_of% @OPPCAT_1.th38.{u}) ∧
    (type_of% @OPPCAT_1.starLeft_isFunctionOf.{u})) ∧ ((type_of% @OPPCAT_1.starLeft_def.{u}) ∧
    (type_of% @OPPCAT_1.starLeft_unique.{u})))))) ∧
    (((((type_of% @OPPCAT_1.starRight_isFunctionOf.{u}) ∧ ((type_of% @OPPCAT_1.starRight_def.{u}) ∧
    (type_of% @OPPCAT_1.starRight_unique.{u}))) ∧ (((type_of% @OPPCAT_1.th39.{u}) ∧
    (type_of% @OPPCAT_1.th46.{u})) ∧ ((type_of% @OPPCAT_1.th47.{u}) ∧
    (type_of% @OPPCAT_1.th48.{u})))) ∧ (((type_of% @OPPCAT_1.th49.{u}) ∧
    ((type_of% @OPPCAT_1.th50.{u}) ∧ (type_of% @OPPCAT_1.th51.{u}))) ∧
    (((type_of% @OPPCAT_1.th52.{u}) ∧ (type_of% @OPPCAT_1.th53.{u})) ∧
    ((type_of% @OPPCAT_1.th54.{u}) ∧ (type_of% @OPPCAT_1.th59.{u}))))) ∧
    ((((type_of% @OPPCAT_1.th60.{u}) ∧ ((type_of% @OPPCAT_1.th61.{u}) ∧
    (type_of% @OPPCAT_1.th62.{u}))) ∧ (((type_of% @OPPCAT_1.th63.{u}) ∧
    (type_of% @OPPCAT_1.th64.{u})) ∧ ((type_of% @OPPCAT_1.idStar_isContravariantFunctor.{u}) ∧
    (type_of% @OPPCAT_1.starId_isContravariantFunctor.{u})))) ∧ ((((type_of% @OPPCAT_1.th65.{u}) ∧
    (type_of% @OPPCAT_1.th66.{u})) ∧ ((type_of% @OPPCAT_1.th67.{u}) ∧
    (type_of% @OPPCAT_1.th68.{u}))) ∧ (((type_of% @OPPCAT_1.th69.{u}) ∧
    (type_of% @OPPCAT_1.th70.{u})) ∧ ((type_of% @OPPCAT_1.th71.{u}) ∧
    (type_of% @OPPCAT_1.th72.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @OPPCAT_1.swapDom_isPartFunc.{u} (And.intro
    @OPPCAT_1.th2.{u} @OPPCAT_1.th3.{u})) (And.intro (And.intro @OPPCAT_1.th4.{u}
    @OPPCAT_1.oppHomMor_isMorphismOf.{u}) (And.intro @OPPCAT_1.th7.{u} @OPPCAT_1.th8.{u})))
    (And.intro (And.intro @OPPCAT_1.th9.{u} (And.intro @OPPCAT_1.th10.{u} @OPPCAT_1.th11.{u}))
    (And.intro (And.intro @OPPCAT_1.th12.{u} @OPPCAT_1.th13.{u}) (And.intro @OPPCAT_1.th17.{u}
    @OPPCAT_1.th18.{u})))) (And.intro (And.intro (And.intro @OPPCAT_1.th19.{u} (And.intro
    @OPPCAT_1.th22.{u} @OPPCAT_1.th23.{u})) (And.intro (And.intro @OPPCAT_1.th26.{u}
    @OPPCAT_1.slashStar_isFunctionOf.{u}) (And.intro @OPPCAT_1.slashStar_def.{u}
    @OPPCAT_1.slashStar_unique.{u}))) (And.intro (And.intro (And.intro @OPPCAT_1.th27.{u}
    @OPPCAT_1.th29.{u}) (And.intro @OPPCAT_1.exists_isContravariantFunctor.{u} @OPPCAT_1.th37.{u}))
    (And.intro (And.intro @OPPCAT_1.th38.{u} @OPPCAT_1.starLeft_isFunctionOf.{u}) (And.intro
    @OPPCAT_1.starLeft_def.{u} @OPPCAT_1.starLeft_unique.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @OPPCAT_1.starRight_isFunctionOf.{u} (And.intro @OPPCAT_1.starRight_def.{u}
    @OPPCAT_1.starRight_unique.{u})) (And.intro (And.intro @OPPCAT_1.th39.{u} @OPPCAT_1.th46.{u})
    (And.intro @OPPCAT_1.th47.{u} @OPPCAT_1.th48.{u}))) (And.intro (And.intro @OPPCAT_1.th49.{u}
    (And.intro @OPPCAT_1.th50.{u} @OPPCAT_1.th51.{u})) (And.intro (And.intro @OPPCAT_1.th52.{u}
    @OPPCAT_1.th53.{u}) (And.intro @OPPCAT_1.th54.{u} @OPPCAT_1.th59.{u})))) (And.intro (And.intro
    (And.intro @OPPCAT_1.th60.{u} (And.intro @OPPCAT_1.th61.{u} @OPPCAT_1.th62.{u})) (And.intro
    (And.intro @OPPCAT_1.th63.{u} @OPPCAT_1.th64.{u}) (And.intro
    @OPPCAT_1.idStar_isContravariantFunctor.{u} @OPPCAT_1.starId_isContravariantFunctor.{u})))
    (And.intro (And.intro (And.intro @OPPCAT_1.th65.{u} @OPPCAT_1.th66.{u}) (And.intro
    @OPPCAT_1.th67.{u} @OPPCAT_1.th68.{u})) (And.intro (And.intro @OPPCAT_1.th69.{u}
    @OPPCAT_1.th70.{u}) (And.intro @OPPCAT_1.th71.{u} @OPPCAT_1.th72.{u}))))))

/-- Conjunction of the 28 frontier theorems of FILTER_1. -/
theorem article_FILTER_1 : (((((type_of% @FILTER_1.th1.{u}) ∧ ((type_of% @FILTER_1.th2.{u}) ∧
    (type_of% @FILTER_1.quotientUnOp_spec.{u}))) ∧ (((type_of% @FILTER_1.sch_SchAux1.{u}) ∧
    (type_of% @FILTER_1.sch_SchAux2.{u})) ∧ ((type_of% @FILTER_1.sch_SchAux3.{u}) ∧
    (type_of% @FILTER_1.th8.{u})))) ∧ (((type_of% @FILTER_1.th11.{u}) ∧
    ((type_of% @FILTER_1.th20.{u}) ∧ (type_of% @FILTER_1.sch_AuxCart1.{u}))) ∧
    (((type_of% @FILTER_1.sch_AuxCart2.{u}) ∧ (type_of% @FILTER_1.sch_AuxCart3.{u})) ∧
    ((type_of% @FILTER_1.th26.{u}) ∧ (type_of% @FILTER_1.th29.{u}))))) ∧
    ((((type_of% @FILTER_1.areIsomorphic_refl.{u}) ∧ ((type_of% @FILTER_1.areIsomorphic_symm.{u}) ∧
    (type_of% @FILTER_1.th33.{u}))) ∧ (((type_of% @FILTER_1.th34.{u}) ∧
    (type_of% @FILTER_1.th37.{u})) ∧ ((type_of% @FILTER_1.th46.{u}) ∧
    (type_of% @FILTER_1.th47.{u})))) ∧ (((type_of% @FILTER_1.th48.{u}) ∧
    ((type_of% @FILTER_1.th49.{u}) ∧ (type_of% @FILTER_1.th52.{u}))) ∧
    (((type_of% @FILTER_1.th54.{u}) ∧ (type_of% @FILTER_1.th59.{u})) ∧
    ((type_of% @FILTER_1.th60.{u}) ∧ (type_of% @FILTER_1.th61.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @FILTER_1.th1.{u} (And.intro @FILTER_1.th2.{u}
    @FILTER_1.quotientUnOp_spec.{u})) (And.intro (And.intro @FILTER_1.sch_SchAux1.{u}
    @FILTER_1.sch_SchAux2.{u}) (And.intro @FILTER_1.sch_SchAux3.{u} @FILTER_1.th8.{u}))) (And.intro
    (And.intro @FILTER_1.th11.{u} (And.intro @FILTER_1.th20.{u} @FILTER_1.sch_AuxCart1.{u}))
    (And.intro (And.intro @FILTER_1.sch_AuxCart2.{u} @FILTER_1.sch_AuxCart3.{u}) (And.intro
    @FILTER_1.th26.{u} @FILTER_1.th29.{u})))) (And.intro (And.intro (And.intro
    @FILTER_1.areIsomorphic_refl.{u} (And.intro @FILTER_1.areIsomorphic_symm.{u}
    @FILTER_1.th33.{u})) (And.intro (And.intro @FILTER_1.th34.{u} @FILTER_1.th37.{u}) (And.intro
    @FILTER_1.th46.{u} @FILTER_1.th47.{u}))) (And.intro (And.intro @FILTER_1.th48.{u} (And.intro
    @FILTER_1.th49.{u} @FILTER_1.th52.{u})) (And.intro (And.intro @FILTER_1.th54.{u}
    @FILTER_1.th59.{u}) (And.intro @FILTER_1.th60.{u} @FILTER_1.th61.{u})))))

/-- Conjunction of the 9 frontier theorems of NAT_LAT. -/
theorem article_NAT_LAT : ((((type_of% @NAT_LAT.th3.{u}) ∧ (type_of% @NAT_LAT.th4.{u})) ∧
    ((type_of% @NAT_LAT.Nat_Lattice_isLowerBounded.{u}) ∧ (type_of% @NAT_LAT.th8.{u}))) ∧
    (((type_of% @NAT_LAT.th10.{u}) ∧ (type_of% @NAT_LAT.th11.{u})) ∧ ((type_of% @NAT_LAT.th12.{u}) ∧
    ((type_of% @NAT_LAT.SubLattice_exists.{u}) ∧ (type_of% @NAT_LAT.th16.{u}))))) :=
  (And.intro (And.intro (And.intro @NAT_LAT.th3.{u} @NAT_LAT.th4.{u}) (And.intro
    @NAT_LAT.Nat_Lattice_isLowerBounded.{u} @NAT_LAT.th8.{u})) (And.intro (And.intro
    @NAT_LAT.th10.{u} @NAT_LAT.th11.{u}) (And.intro @NAT_LAT.th12.{u} (And.intro
    @NAT_LAT.SubLattice_exists.{u} @NAT_LAT.th16.{u}))))

/-- Conjunction of the 32 frontier theorems of GROUP_5. -/
theorem article_GROUP_5 : ((((((type_of% @GROUP_5.th6.{u}) ∧ (type_of% @GROUP_5.th13.{u})) ∧
    ((type_of% @GROUP_5.th24.{u}) ∧ (type_of% @GROUP_5.th29.{u}))) ∧ (((type_of% @GROUP_5.th30.{u})
    ∧ (type_of% @GROUP_5.th31.{u})) ∧ ((type_of% @GROUP_5.th32.{u}) ∧
    (type_of% @GROUP_5.th33.{u})))) ∧ ((((type_of% @GROUP_5.th38.{u}) ∧
    (type_of% @GROUP_5.th39.{u})) ∧ ((type_of% @GROUP_5.th40.{u}) ∧ (type_of% @GROUP_5.th41.{u}))) ∧
    (((type_of% @GROUP_5.th42.{u}) ∧ (type_of% @GROUP_5.th43.{u})) ∧ ((type_of% @GROUP_5.th44.{u}) ∧
    (type_of% @GROUP_5.th45.{u}))))) ∧ (((((type_of% @GROUP_5.th46.{u}) ∧
    (type_of% @GROUP_5.th48.{u})) ∧ ((type_of% @GROUP_5.th54.{u}) ∧ (type_of% @GROUP_5.th56.{u}))) ∧
    (((type_of% @GROUP_5.th63.{u}) ∧ (type_of% @GROUP_5.th67.{u})) ∧ ((type_of% @GROUP_5.th71.{u}) ∧
    (type_of% @GROUP_5.derivedSubgroup_isNormal.{u})))) ∧ ((((type_of% @GROUP_5.th73.{u}) ∧
    (type_of% @GROUP_5.th75.{u})) ∧ ((type_of% @GROUP_5.th76.{u}) ∧ (type_of% @GROUP_5.th78.{u}))) ∧
    (((type_of% @GROUP_5.th79.{u}) ∧ (type_of% @GROUP_5.th80.{u})) ∧ ((type_of% @GROUP_5.th81.{u}) ∧
    (type_of% @GROUP_5.th82.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @GROUP_5.th6.{u} @GROUP_5.th13.{u})
    (And.intro @GROUP_5.th24.{u} @GROUP_5.th29.{u})) (And.intro (And.intro @GROUP_5.th30.{u}
    @GROUP_5.th31.{u}) (And.intro @GROUP_5.th32.{u} @GROUP_5.th33.{u}))) (And.intro (And.intro
    (And.intro @GROUP_5.th38.{u} @GROUP_5.th39.{u}) (And.intro @GROUP_5.th40.{u} @GROUP_5.th41.{u}))
    (And.intro (And.intro @GROUP_5.th42.{u} @GROUP_5.th43.{u}) (And.intro @GROUP_5.th44.{u}
    @GROUP_5.th45.{u})))) (And.intro (And.intro (And.intro (And.intro @GROUP_5.th46.{u}
    @GROUP_5.th48.{u}) (And.intro @GROUP_5.th54.{u} @GROUP_5.th56.{u})) (And.intro (And.intro
    @GROUP_5.th63.{u} @GROUP_5.th67.{u}) (And.intro @GROUP_5.th71.{u}
    @GROUP_5.derivedSubgroup_isNormal.{u}))) (And.intro (And.intro (And.intro @GROUP_5.th73.{u}
    @GROUP_5.th75.{u}) (And.intro @GROUP_5.th76.{u} @GROUP_5.th78.{u})) (And.intro (And.intro
    @GROUP_5.th79.{u} @GROUP_5.th80.{u}) (And.intro @GROUP_5.th81.{u} @GROUP_5.th82.{u})))))

/-- Conjunction of the 52 frontier theorems of CAT_3. -/
theorem article_CAT_3 : ((((((type_of% @CAT_3.cat_obj_ne.{u}) ∧ ((type_of% @CAT_3.cat_mor_ne.{u}) ∧
    (type_of% @CAT_3.sch_FuncIdxcorrectness.{u}))) ∧ ((type_of% @CAT_3.oppFam_spec.{u}) ∧
    ((type_of% @CAT_3.th8.{u}) ∧ (type_of% @CAT_3.th9.{u})))) ∧ (((type_of% @CAT_3.th10.{u}) ∧
    ((type_of% @CAT_3.th11.{u}) ∧ (type_of% @CAT_3.th12.{u}))) ∧ (((type_of% @CAT_3.th13.{u}) ∧
    (type_of% @CAT_3.th15.{u})) ∧ ((type_of% @CAT_3.th19.{u}) ∧ (type_of% @CAT_3.th20.{u}))))) ∧
    ((((type_of% @CAT_3.th21.{u}) ∧ ((type_of% @CAT_3.th22.{u}) ∧ (type_of% @CAT_3.th24.{u}))) ∧
    ((type_of% @CAT_3.th25.{u}) ∧ ((type_of% @CAT_3.th26.{u}) ∧ (type_of% @CAT_3.th27.{u})))) ∧
    (((type_of% @CAT_3.th29.{u}) ∧ ((type_of% @CAT_3.th30.{u}) ∧ (type_of% @CAT_3.th31.{u}))) ∧
    (((type_of% @CAT_3.th32.{u}) ∧ (type_of% @CAT_3.th33.{u})) ∧ ((type_of% @CAT_3.th36.{u}) ∧
    (type_of% @CAT_3.th38.{u})))))) ∧ (((((type_of% @CAT_3.th39.{u}) ∧ ((type_of% @CAT_3.th40.{u}) ∧
    (type_of% @CAT_3.th46.{u}))) ∧ ((type_of% @CAT_3.th47.{u}) ∧ ((type_of% @CAT_3.th55.{u}) ∧
    (type_of% @CAT_3.th63.{u})))) ∧ (((type_of% @CAT_3.th64.{u}) ∧ ((type_of% @CAT_3.th65.{u}) ∧
    (type_of% @CAT_3.th66.{u}))) ∧ (((type_of% @CAT_3.th67.{u}) ∧ (type_of% @CAT_3.th71.{u})) ∧
    ((type_of% @CAT_3.th72.{u}) ∧ (type_of% @CAT_3.th73.{u}))))) ∧ ((((type_of% @CAT_3.th74.{u}) ∧
    ((type_of% @CAT_3.th75.{u}) ∧ (type_of% @CAT_3.th76.{u}))) ∧ ((type_of% @CAT_3.th77.{u}) ∧
    ((type_of% @CAT_3.th78.{u}) ∧ (type_of% @CAT_3.th79.{u})))) ∧ (((type_of% @CAT_3.th80.{u}) ∧
    ((type_of% @CAT_3.th81.{u}) ∧ (type_of% @CAT_3.th82.{u}))) ∧ (((type_of% @CAT_3.th83.{u}) ∧
    (type_of% @CAT_3.th84.{u})) ∧ ((type_of% @CAT_3.th85.{u}) ∧ (type_of% @CAT_3.th86.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @CAT_3.cat_obj_ne.{u} (And.intro
    @CAT_3.cat_mor_ne.{u} @CAT_3.sch_FuncIdxcorrectness.{u})) (And.intro @CAT_3.oppFam_spec.{u}
    (And.intro @CAT_3.th8.{u} @CAT_3.th9.{u}))) (And.intro (And.intro @CAT_3.th10.{u} (And.intro
    @CAT_3.th11.{u} @CAT_3.th12.{u})) (And.intro (And.intro @CAT_3.th13.{u} @CAT_3.th15.{u})
    (And.intro @CAT_3.th19.{u} @CAT_3.th20.{u})))) (And.intro (And.intro (And.intro @CAT_3.th21.{u}
    (And.intro @CAT_3.th22.{u} @CAT_3.th24.{u})) (And.intro @CAT_3.th25.{u} (And.intro
    @CAT_3.th26.{u} @CAT_3.th27.{u}))) (And.intro (And.intro @CAT_3.th29.{u} (And.intro
    @CAT_3.th30.{u} @CAT_3.th31.{u})) (And.intro (And.intro @CAT_3.th32.{u} @CAT_3.th33.{u})
    (And.intro @CAT_3.th36.{u} @CAT_3.th38.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @CAT_3.th39.{u} (And.intro @CAT_3.th40.{u} @CAT_3.th46.{u})) (And.intro @CAT_3.th47.{u}
    (And.intro @CAT_3.th55.{u} @CAT_3.th63.{u}))) (And.intro (And.intro @CAT_3.th64.{u} (And.intro
    @CAT_3.th65.{u} @CAT_3.th66.{u})) (And.intro (And.intro @CAT_3.th67.{u} @CAT_3.th71.{u})
    (And.intro @CAT_3.th72.{u} @CAT_3.th73.{u})))) (And.intro (And.intro (And.intro @CAT_3.th74.{u}
    (And.intro @CAT_3.th75.{u} @CAT_3.th76.{u})) (And.intro @CAT_3.th77.{u} (And.intro
    @CAT_3.th78.{u} @CAT_3.th79.{u}))) (And.intro (And.intro @CAT_3.th80.{u} (And.intro
    @CAT_3.th81.{u} @CAT_3.th82.{u})) (And.intro (And.intro @CAT_3.th83.{u} @CAT_3.th84.{u})
    (And.intro @CAT_3.th85.{u} @CAT_3.th86.{u}))))))

/-- Conjunction of the 18 frontier theorems of NATTRA_1. -/
theorem article_NATTRA_1 : (((((type_of% @NATTRA_1.th7.{u}) ∧ (type_of% @NATTRA_1.th17.{u})) ∧
    ((type_of% @NATTRA_1.isTransformation_exists.{u}) ∧ (type_of% @NATTRA_1.th30.{u}))) ∧
    (((type_of% @NATTRA_1.th31.{u}) ∧ (type_of% @NATTRA_1.th32.{u})) ∧
    ((type_of% @NATTRA_1.th34.{u}) ∧ ((type_of% @NATTRA_1.th35.{u}) ∧
    (type_of% @NATTRA_1.th36.{u}))))) ∧ ((((type_of% @NATTRA_1.th38.{u}) ∧
    (type_of% @NATTRA_1.discrete_category_exists.{u})) ∧ ((type_of% @NATTRA_1.th40.{u}) ∧
    (type_of% @NATTRA_1.th41.{u}))) ∧ (((type_of% @NATTRA_1.th44.{u}) ∧
    (type_of% @NATTRA_1.discrete_subcategory_exists.{u})) ∧ ((type_of% @NATTRA_1.th46.{u}) ∧
    ((type_of% @NATTRA_1.th47.{u}) ∧ (type_of% @NATTRA_1.th48.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @NATTRA_1.th7.{u} @NATTRA_1.th17.{u}) (And.intro
    @NATTRA_1.isTransformation_exists.{u} @NATTRA_1.th30.{u})) (And.intro (And.intro
    @NATTRA_1.th31.{u} @NATTRA_1.th32.{u}) (And.intro @NATTRA_1.th34.{u} (And.intro
    @NATTRA_1.th35.{u} @NATTRA_1.th36.{u})))) (And.intro (And.intro (And.intro @NATTRA_1.th38.{u}
    @NATTRA_1.discrete_category_exists.{u}) (And.intro @NATTRA_1.th40.{u} @NATTRA_1.th41.{u}))
    (And.intro (And.intro @NATTRA_1.th44.{u} @NATTRA_1.discrete_subcategory_exists.{u}) (And.intro
    @NATTRA_1.th46.{u} (And.intro @NATTRA_1.th47.{u} @NATTRA_1.th48.{u})))))

/-- Conjunction of the 27 frontier theorems of MATRIX_1. -/
theorem article_MATRIX_1 : (((((type_of% @MATRIX_1.th1.{u}) ∧
    ((type_of% @MATRIX_1.tabular_exists.{u}) ∧ (type_of% @MATRIX_1.th6.{u}))) ∧
    ((type_of% @MATRIX_1.th7.{u}) ∧ ((type_of% @MATRIX_1.th8.{u}) ∧ (type_of% @MATRIX_1.th9.{u}))))
    ∧ (((type_of% @MATRIX_1.matrix_exists.{u}) ∧ ((type_of% @MATRIX_1.nonempty_matrix_exists.{u}) ∧
    (type_of% @MATRIX_1.th13.{u}))) ∧ (((type_of% @MATRIX_1.th14.{u}) ∧
    (type_of% @MATRIX_1.th15.{u})) ∧ ((type_of% @MATRIX_1.th16.{u}) ∧
    (type_of% @MATRIX_1.th17.{u}))))) ∧ ((((type_of% @MATRIX_1.th18.{u}) ∧
    ((type_of% @MATRIX_1.th19.{u}) ∧ (type_of% @MATRIX_1.th28.{u}))) ∧
    (((type_of% @MATRIX_1.sch_MatrixEx.{u}) ∧ (type_of% @MATRIX_1.transpose_isMatrixOf.{u})) ∧
    ((type_of% @MATRIX_1.oneMat_spec.{u}) ∧ (type_of% @MATRIX_1.diagonal_matrix_exists.{u})))) ∧
    (((type_of% @MATRIX_1.G_Matrix_over_isAbGroup.{u}) ∧ ((type_of% @MATRIX_1.th35.{u}) ∧
    (type_of% @MATRIX_1.th37.{u}))) ∧ (((type_of% @MATRIX_1.th39.{u}) ∧
    (type_of% @MATRIX_1.Values_isFinite.{u})) ∧ ((type_of% @MATRIX_1.th46.{u}) ∧
    (type_of% @MATRIX_1.th47.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MATRIX_1.th1.{u} (And.intro
    @MATRIX_1.tabular_exists.{u} @MATRIX_1.th6.{u})) (And.intro @MATRIX_1.th7.{u} (And.intro
    @MATRIX_1.th8.{u} @MATRIX_1.th9.{u}))) (And.intro (And.intro @MATRIX_1.matrix_exists.{u}
    (And.intro @MATRIX_1.nonempty_matrix_exists.{u} @MATRIX_1.th13.{u})) (And.intro (And.intro
    @MATRIX_1.th14.{u} @MATRIX_1.th15.{u}) (And.intro @MATRIX_1.th16.{u} @MATRIX_1.th17.{u}))))
    (And.intro (And.intro (And.intro @MATRIX_1.th18.{u} (And.intro @MATRIX_1.th19.{u}
    @MATRIX_1.th28.{u})) (And.intro (And.intro @MATRIX_1.sch_MatrixEx.{u}
    @MATRIX_1.transpose_isMatrixOf.{u}) (And.intro @MATRIX_1.oneMat_spec.{u}
    @MATRIX_1.diagonal_matrix_exists.{u}))) (And.intro (And.intro
    @MATRIX_1.G_Matrix_over_isAbGroup.{u} (And.intro @MATRIX_1.th35.{u} @MATRIX_1.th37.{u}))
    (And.intro (And.intro @MATRIX_1.th39.{u} @MATRIX_1.Values_isFinite.{u}) (And.intro
    @MATRIX_1.th46.{u} @MATRIX_1.th47.{u})))))

/-- Conjunction of the 15 frontier theorems of PCOMPS_1. -/
theorem article_PCOMPS_1 : ((((type_of% @PCOMPS_1.th2.{u}) ∧ ((type_of% @PCOMPS_1.th3.{u}) ∧
    (type_of% @PCOMPS_1.th4.{u}))) ∧ (((type_of% @PCOMPS_1.th5.{u}) ∧ (type_of% @PCOMPS_1.th7.{u}))
    ∧ ((type_of% @PCOMPS_1.th11.{u}) ∧ (type_of% @PCOMPS_1.sch_Lambda1top.{u})))) ∧
    ((((type_of% @PCOMPS_1.th18.{u}) ∧ (type_of% @PCOMPS_1.th19.{u})) ∧
    ((type_of% @PCOMPS_1.th21.{u}) ∧ (type_of% @PCOMPS_1.paracompact_nonempty_TopSpace_exists.{u})))
    ∧ (((type_of% @PCOMPS_1.th25.{u}) ∧ (type_of% @PCOMPS_1.th28.{u})) ∧
    ((type_of% @PCOMPS_1.metrizable_nonempty_TopSpace_exists.{u}) ∧
    (type_of% @PCOMPS_1.th36.{u}))))) :=
  (And.intro (And.intro (And.intro @PCOMPS_1.th2.{u} (And.intro @PCOMPS_1.th3.{u}
    @PCOMPS_1.th4.{u})) (And.intro (And.intro @PCOMPS_1.th5.{u} @PCOMPS_1.th7.{u}) (And.intro
    @PCOMPS_1.th11.{u} @PCOMPS_1.sch_Lambda1top.{u}))) (And.intro (And.intro (And.intro
    @PCOMPS_1.th18.{u} @PCOMPS_1.th19.{u}) (And.intro @PCOMPS_1.th21.{u}
    @PCOMPS_1.paracompact_nonempty_TopSpace_exists.{u})) (And.intro (And.intro @PCOMPS_1.th25.{u}
    @PCOMPS_1.th28.{u}) (And.intro @PCOMPS_1.metrizable_nonempty_TopSpace_exists.{u}
    @PCOMPS_1.th36.{u}))))

/-- Conjunction of the 12 frontier theorems of MIDSP_2. -/
theorem article_MIDSP_2 : ((((type_of% @MIDSP_2.th14.{u}) ∧ ((type_of% @MIDSP_2.th16.{u}) ∧
    (type_of% @MIDSP_2.th18.{u}))) ∧ ((type_of% @MIDSP_2.midpointOperator_AbGroup_exists.{u}) ∧
    ((type_of% @MIDSP_2.MidSpOf_isMidSp.{u}) ∧ (type_of% @MIDSP_2.th27.{u})))) ∧
    (((type_of% @MIDSP_2.atlas_exists.{u}) ∧ ((type_of% @MIDSP_2.th30.{u}) ∧
    (type_of% @MIDSP_2.th31.{u}))) ∧ ((type_of% @MIDSP_2.th32.{u}) ∧ ((type_of% @MIDSP_2.th33.{u}) ∧
    (type_of% @MIDSP_2.th34.{u}))))) :=
  (And.intro (And.intro (And.intro @MIDSP_2.th14.{u} (And.intro @MIDSP_2.th16.{u}
    @MIDSP_2.th18.{u})) (And.intro @MIDSP_2.midpointOperator_AbGroup_exists.{u} (And.intro
    @MIDSP_2.MidSpOf_isMidSp.{u} @MIDSP_2.th27.{u}))) (And.intro (And.intro
    @MIDSP_2.atlas_exists.{u} (And.intro @MIDSP_2.th30.{u} @MIDSP_2.th31.{u})) (And.intro
    @MIDSP_2.th32.{u} (And.intro @MIDSP_2.th33.{u} @MIDSP_2.th34.{u}))))

/-- Conjunction of the 2 frontier theorems of ALI2. -/
theorem article_ALI2 : ((type_of% @ALI2.contraction_exists.{u}) ∧ (type_of% @ALI2.th1.{u})) :=
  (And.intro @ALI2.contraction_exists.{u} @ALI2.th1.{u})

/-- Conjunction of the 34 frontier theorems of BHSP_1. -/
theorem article_BHSP_1 : ((((((type_of% @BHSP_1.UNITSTR_nonempty_exists.{u}) ∧
    (type_of% @BHSP_1.RealUnitarySpace_exists.{u})) ∧ ((type_of% @BHSP_1.th4.{u}) ∧
    (type_of% @BHSP_1.th6.{u}))) ∧ (((type_of% @BHSP_1.th7.{u}) ∧ (type_of% @BHSP_1.th13.{u})) ∧
    ((type_of% @BHSP_1.th17.{u}) ∧ (type_of% @BHSP_1.areOrthogonal_symm.{u})))) ∧
    ((((type_of% @BHSP_1.th20.{u}) ∧ (type_of% @BHSP_1.th21.{u})) ∧ ((type_of% @BHSP_1.th22.{u}) ∧
    (type_of% @BHSP_1.th23.{u}))) ∧ (((type_of% @BHSP_1.th24.{u}) ∧ (type_of% @BHSP_1.th25.{u})) ∧
    ((type_of% @BHSP_1.th39.{u}) ∧ ((type_of% @BHSP_1.th43.{u}) ∧
    (type_of% @BHSP_1.seqAdd_comm.{u})))))) ∧ (((((type_of% @BHSP_1.th45.{u}) ∧
    (type_of% @BHSP_1.th46.{u})) ∧ ((type_of% @BHSP_1.th47.{u}) ∧ (type_of% @BHSP_1.th48.{u}))) ∧
    (((type_of% @BHSP_1.th49.{u}) ∧ (type_of% @BHSP_1.th50.{u})) ∧ ((type_of% @BHSP_1.th51.{u}) ∧
    (type_of% @BHSP_1.th52.{u})))) ∧ ((((type_of% @BHSP_1.th53.{u}) ∧ (type_of% @BHSP_1.th54.{u})) ∧
    ((type_of% @BHSP_1.th57.{u}) ∧ (type_of% @BHSP_1.th58.{u}))) ∧ (((type_of% @BHSP_1.th59.{u}) ∧
    (type_of% @BHSP_1.th60.{u})) ∧ ((type_of% @BHSP_1.th61.{u}) ∧ ((type_of% @BHSP_1.th62.{u}) ∧
    (type_of% @BHSP_1.th63.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @BHSP_1.UNITSTR_nonempty_exists.{u}
    @BHSP_1.RealUnitarySpace_exists.{u}) (And.intro @BHSP_1.th4.{u} @BHSP_1.th6.{u})) (And.intro
    (And.intro @BHSP_1.th7.{u} @BHSP_1.th13.{u}) (And.intro @BHSP_1.th17.{u}
    @BHSP_1.areOrthogonal_symm.{u}))) (And.intro (And.intro (And.intro @BHSP_1.th20.{u}
    @BHSP_1.th21.{u}) (And.intro @BHSP_1.th22.{u} @BHSP_1.th23.{u})) (And.intro (And.intro
    @BHSP_1.th24.{u} @BHSP_1.th25.{u}) (And.intro @BHSP_1.th39.{u} (And.intro @BHSP_1.th43.{u}
    @BHSP_1.seqAdd_comm.{u}))))) (And.intro (And.intro (And.intro (And.intro @BHSP_1.th45.{u}
    @BHSP_1.th46.{u}) (And.intro @BHSP_1.th47.{u} @BHSP_1.th48.{u})) (And.intro (And.intro
    @BHSP_1.th49.{u} @BHSP_1.th50.{u}) (And.intro @BHSP_1.th51.{u} @BHSP_1.th52.{u}))) (And.intro
    (And.intro (And.intro @BHSP_1.th53.{u} @BHSP_1.th54.{u}) (And.intro @BHSP_1.th57.{u}
    @BHSP_1.th58.{u})) (And.intro (And.intro @BHSP_1.th59.{u} @BHSP_1.th60.{u}) (And.intro
    @BHSP_1.th61.{u} (And.intro @BHSP_1.th62.{u} @BHSP_1.th63.{u}))))))

/-- Conjunction of the 30 frontier theorems of BHSP_2. -/
theorem article_BHSP_2 : (((((type_of% @BHSP_2.th9.{u}) ∧ ((type_of% @BHSP_2.th11.{u}) ∧
    (type_of% @BHSP_2.th12.{u}))) ∧ (((type_of% @BHSP_2.th19.{u}) ∧ (type_of% @BHSP_2.th20.{u})) ∧
    ((type_of% @BHSP_2.th23.{u}) ∧ (type_of% @BHSP_2.th25.{u})))) ∧ ((((type_of% @BHSP_2.th26.{u}) ∧
    (type_of% @BHSP_2.th27.{u})) ∧ ((type_of% @BHSP_2.th28.{u}) ∧ (type_of% @BHSP_2.th29.{u}))) ∧
    (((type_of% @BHSP_2.th30.{u}) ∧ (type_of% @BHSP_2.th31.{u})) ∧ ((type_of% @BHSP_2.th32.{u}) ∧
    (type_of% @BHSP_2.lm1.{u}))))) ∧ ((((type_of% @BHSP_2.th33.{u}) ∧ ((type_of% @BHSP_2.th34.{u}) ∧
    (type_of% @BHSP_2.th35.{u}))) ∧ (((type_of% @BHSP_2.th36.{u}) ∧ (type_of% @BHSP_2.th37.{u})) ∧
    ((type_of% @BHSP_2.th38.{u}) ∧ (type_of% @BHSP_2.th39.{u})))) ∧ ((((type_of% @BHSP_2.th43.{u}) ∧
    (type_of% @BHSP_2.th45.{u})) ∧ ((type_of% @BHSP_2.th46.{u}) ∧ (type_of% @BHSP_2.th49.{u}))) ∧
    (((type_of% @BHSP_2.th52.{u}) ∧ (type_of% @BHSP_2.th54.{u})) ∧ ((type_of% @BHSP_2.th55.{u}) ∧
    (type_of% @BHSP_2.th56.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @BHSP_2.th9.{u} (And.intro @BHSP_2.th11.{u}
    @BHSP_2.th12.{u})) (And.intro (And.intro @BHSP_2.th19.{u} @BHSP_2.th20.{u}) (And.intro
    @BHSP_2.th23.{u} @BHSP_2.th25.{u}))) (And.intro (And.intro (And.intro @BHSP_2.th26.{u}
    @BHSP_2.th27.{u}) (And.intro @BHSP_2.th28.{u} @BHSP_2.th29.{u})) (And.intro (And.intro
    @BHSP_2.th30.{u} @BHSP_2.th31.{u}) (And.intro @BHSP_2.th32.{u} @BHSP_2.lm1.{u})))) (And.intro
    (And.intro (And.intro @BHSP_2.th33.{u} (And.intro @BHSP_2.th34.{u} @BHSP_2.th35.{u})) (And.intro
    (And.intro @BHSP_2.th36.{u} @BHSP_2.th37.{u}) (And.intro @BHSP_2.th38.{u} @BHSP_2.th39.{u})))
    (And.intro (And.intro (And.intro @BHSP_2.th43.{u} @BHSP_2.th45.{u}) (And.intro @BHSP_2.th46.{u}
    @BHSP_2.th49.{u})) (And.intro (And.intro @BHSP_2.th52.{u} @BHSP_2.th54.{u}) (And.intro
    @BHSP_2.th55.{u} @BHSP_2.th56.{u})))))

/-- Conjunction of the 30 frontier theorems of ENS_1. -/
theorem article_ENS_1 : (((((type_of% @ENS_1.FuncsV_isFunctional.{u}) ∧
    ((type_of% @ENS_1.FuncsV_nonempty.{u}) ∧ (type_of% @ENS_1.th3.{u}))) ∧
    (((type_of% @ENS_1.th6.{u}) ∧ (type_of% @ENS_1.mapFun_isFunction.{u})) ∧
    ((type_of% @ENS_1.th10.{u}) ∧ (type_of% @ENS_1.th16.{u})))) ∧ ((((type_of% @ENS_1.th18.{u}) ∧
    (type_of% @ENS_1.th20.{u})) ∧ ((type_of% @ENS_1.th22.{u}) ∧ (type_of% @ENS_1.th23.{u}))) ∧
    (((type_of% @ENS_1.th24.{u}) ∧ (type_of% @ENS_1.th25.{u})) ∧ ((type_of% @ENS_1.th30.{u}) ∧
    (type_of% @ENS_1.th32.{u}))))) ∧ ((((type_of% @ENS_1.th33.{u}) ∧ ((type_of% @ENS_1.th35.{u}) ∧
    (type_of% @ENS_1.th36.{u}))) ∧ (((type_of% @ENS_1.th38.{u}) ∧ (type_of% @ENS_1.th39.{u})) ∧
    ((type_of% @ENS_1.th40.{u}) ∧ (type_of% @ENS_1.th55.{u})))) ∧ ((((type_of% @ENS_1.th59.{u}) ∧
    (type_of% @ENS_1.th60.{u})) ∧ ((type_of% @ENS_1.th61.{u}) ∧ (type_of% @ENS_1.th62.{u}))) ∧
    (((type_of% @ENS_1.th63.{u}) ∧ (type_of% @ENS_1.th64.{u})) ∧ ((type_of% @ENS_1.th65.{u}) ∧
    (type_of% @ENS_1.th66.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ENS_1.FuncsV_isFunctional.{u} (And.intro
    @ENS_1.FuncsV_nonempty.{u} @ENS_1.th3.{u})) (And.intro (And.intro @ENS_1.th6.{u}
    @ENS_1.mapFun_isFunction.{u}) (And.intro @ENS_1.th10.{u} @ENS_1.th16.{u}))) (And.intro
    (And.intro (And.intro @ENS_1.th18.{u} @ENS_1.th20.{u}) (And.intro @ENS_1.th22.{u}
    @ENS_1.th23.{u})) (And.intro (And.intro @ENS_1.th24.{u} @ENS_1.th25.{u}) (And.intro
    @ENS_1.th30.{u} @ENS_1.th32.{u})))) (And.intro (And.intro (And.intro @ENS_1.th33.{u} (And.intro
    @ENS_1.th35.{u} @ENS_1.th36.{u})) (And.intro (And.intro @ENS_1.th38.{u} @ENS_1.th39.{u})
    (And.intro @ENS_1.th40.{u} @ENS_1.th55.{u}))) (And.intro (And.intro (And.intro @ENS_1.th59.{u}
    @ENS_1.th60.{u}) (And.intro @ENS_1.th61.{u} @ENS_1.th62.{u})) (And.intro (And.intro
    @ENS_1.th63.{u} @ENS_1.th64.{u}) (And.intro @ENS_1.th65.{u} @ENS_1.th66.{u})))))

/-- Conjunction of the 12 frontier theorems of BORSUK_1. -/
theorem article_BORSUK_1 : ((((type_of% @BORSUK_1.comp_isContinuous.{u}) ∧
    ((type_of% @BORSUK_1.th4.{u}) ∧ (type_of% @BORSUK_1.prodTop_empty_right.{u}))) ∧
    ((type_of% @BORSUK_1.th9.{u}) ∧ ((type_of% @BORSUK_1.th24.{u}) ∧
    (type_of% @BORSUK_1.th30.{u})))) ∧ (((type_of% @BORSUK_1.th35.{u}) ∧
    ((type_of% @BORSUK_1.th36.{u}) ∧ (type_of% @BORSUK_1.TrivDecomp_isDecomposition.{u}))) ∧
    ((type_of% @BORSUK_1.space_isClosedSubSpace.{u}) ∧ ((type_of% @BORSUK_1.th41.{u}) ∧
    (type_of% @BORSUK_1.th42.{u}))))) :=
  (And.intro (And.intro (And.intro @BORSUK_1.comp_isContinuous.{u} (And.intro @BORSUK_1.th4.{u}
    @BORSUK_1.prodTop_empty_right.{u})) (And.intro @BORSUK_1.th9.{u} (And.intro @BORSUK_1.th24.{u}
    @BORSUK_1.th30.{u}))) (And.intro (And.intro @BORSUK_1.th35.{u} (And.intro @BORSUK_1.th36.{u}
    @BORSUK_1.TrivDecomp_isDecomposition.{u})) (And.intro @BORSUK_1.space_isClosedSubSpace.{u}
    (And.intro @BORSUK_1.th41.{u} @BORSUK_1.th42.{u}))))

/-- Conjunction of the 13 frontier theorems of TBSP_1. -/
theorem article_TBSP_1 : ((((type_of% @TBSP_1.th7.{u}) ∧ ((type_of% @TBSP_1.th8.{u}) ∧
    (type_of% @TBSP_1.th9.{u}))) ∧ ((type_of% @TBSP_1.DiscreteSpace_isBounded.{u}) ∧
    ((type_of% @TBSP_1.th16.{u}) ∧ (type_of% @TBSP_1.finite_nonempty_subset_exists.{u})))) ∧
    (((type_of% @TBSP_1.th19.{u}) ∧ ((type_of% @TBSP_1.th20.{u}) ∧ (type_of% @TBSP_1.th22.{u}))) ∧
    (((type_of% @TBSP_1.th23.{u}) ∧ (type_of% @TBSP_1.th24.{u})) ∧ ((type_of% @TBSP_1.th25.{u}) ∧
    (type_of% @TBSP_1.th26.{u}))))) :=
  (And.intro (And.intro (And.intro @TBSP_1.th7.{u} (And.intro @TBSP_1.th8.{u} @TBSP_1.th9.{u}))
    (And.intro @TBSP_1.DiscreteSpace_isBounded.{u} (And.intro @TBSP_1.th16.{u}
    @TBSP_1.finite_nonempty_subset_exists.{u}))) (And.intro (And.intro @TBSP_1.th19.{u} (And.intro
    @TBSP_1.th20.{u} @TBSP_1.th22.{u})) (And.intro (And.intro @TBSP_1.th23.{u} @TBSP_1.th24.{u})
    (And.intro @TBSP_1.th25.{u} @TBSP_1.th26.{u}))))

/-- Conjunction of the 25 frontier theorems of GRCAT_1. -/
theorem article_GRCAT_1 : (((((type_of% @GRCAT_1.MorphsSub_ne_empty.{u}) ∧
    ((type_of% @GRCAT_1.th9.{u}) ∧ (type_of% @GRCAT_1.th10.{u}))) ∧ ((type_of% @GRCAT_1.th11.{u}) ∧
    ((type_of% @GRCAT_1.th13.{u}) ∧ (type_of% @GRCAT_1.th14.{u})))) ∧ (((type_of% @GRCAT_1.th16.{u})
    ∧ ((type_of% @GRCAT_1.th17.{u}) ∧ (type_of% @GRCAT_1.th18.{u}))) ∧ ((type_of% @GRCAT_1.th19.{u})
    ∧ ((type_of% @GRCAT_1.th20.{u}) ∧ (type_of% @GRCAT_1.th22.{u}))))) ∧
    ((((type_of% @GRCAT_1.mcomp_ID_right.{u}) ∧ ((type_of% @GRCAT_1.GroupDomain_exists.{u}) ∧
    (type_of% @GRCAT_1.th24.{u}))) ∧ ((type_of% @GRCAT_1.th25.{u}) ∧
    ((type_of% @GRCAT_1.Maps_ne_empty.{u}) ∧
    (type_of% @GRCAT_1.MorphsGH_isGroupMorphismDomainOf.{u})))) ∧ (((type_of% @GRCAT_1.th27.{u}) ∧
    ((type_of% @GRCAT_1.th31.{u}) ∧ (type_of% @GRCAT_1.th32.{u}))) ∧ (((type_of% @GRCAT_1.th34.{u})
    ∧ (type_of% @GRCAT_1.th36.{u})) ∧ ((type_of% @GRCAT_1.MidOpGroupCat_isSubcategory.{u}) ∧
    (type_of% @GRCAT_1.th_waybel29_1.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @GRCAT_1.MorphsSub_ne_empty.{u} (And.intro
    @GRCAT_1.th9.{u} @GRCAT_1.th10.{u})) (And.intro @GRCAT_1.th11.{u} (And.intro @GRCAT_1.th13.{u}
    @GRCAT_1.th14.{u}))) (And.intro (And.intro @GRCAT_1.th16.{u} (And.intro @GRCAT_1.th17.{u}
    @GRCAT_1.th18.{u})) (And.intro @GRCAT_1.th19.{u} (And.intro @GRCAT_1.th20.{u}
    @GRCAT_1.th22.{u})))) (And.intro (And.intro (And.intro @GRCAT_1.mcomp_ID_right.{u} (And.intro
    @GRCAT_1.GroupDomain_exists.{u} @GRCAT_1.th24.{u})) (And.intro @GRCAT_1.th25.{u} (And.intro
    @GRCAT_1.Maps_ne_empty.{u} @GRCAT_1.MorphsGH_isGroupMorphismDomainOf.{u}))) (And.intro
    (And.intro @GRCAT_1.th27.{u} (And.intro @GRCAT_1.th31.{u} @GRCAT_1.th32.{u})) (And.intro
    (And.intro @GRCAT_1.th34.{u} @GRCAT_1.th36.{u}) (And.intro
    @GRCAT_1.MidOpGroupCat_isSubcategory.{u} @GRCAT_1.th_waybel29_1.{u})))))

/-- Conjunction of the 39 frontier theorems of GROUP_6. -/
theorem article_GROUP_6 : ((((((type_of% @GROUP_6.th3.{u}) ∧ (type_of% @GROUP_6.th4.{u})) ∧
    ((type_of% @GROUP_6.th5.{u}) ∧ (type_of% @GROUP_6.th6.{u}))) ∧
    (((type_of% @GROUP_6.normalSubIn_eq.{u}) ∧ (type_of% @GROUP_6.normalSubIn_isNormal.{u})) ∧
    ((type_of% @GROUP_6.th15.{u}) ∧ ((type_of% @GROUP_6.th17.{u}) ∧ (type_of% @GROUP_6.th18.{u})))))
    ∧ ((((type_of% @GROUP_6.th19.{u}) ∧ (type_of% @GROUP_6.th21.{u})) ∧
    ((type_of% @GROUP_6.th22.{u}) ∧ ((type_of% @GROUP_6.th23.{u}) ∧ (type_of% @GROUP_6.th25.{u}))))
    ∧ (((type_of% @GROUP_6.th26.{u}) ∧ (type_of% @GROUP_6.th27.{u})) ∧ ((type_of% @GROUP_6.th30.{u})
    ∧ ((type_of% @GROUP_6.th33.{u}) ∧ (type_of% @GROUP_6.th35.{u})))))) ∧
    (((((type_of% @GROUP_6.th37.{u}) ∧ (type_of% @GROUP_6.th38.{u})) ∧ ((type_of% @GROUP_6.th40.{u})
    ∧ ((type_of% @GROUP_6.th44.{u}) ∧ (type_of% @GROUP_6.th46.{u})))) ∧
    (((type_of% @GROUP_6.th53.{u}) ∧ (type_of% @GROUP_6.th54.{u})) ∧ ((type_of% @GROUP_6.th60.{u}) ∧
    ((type_of% @GROUP_6.th61.{u}) ∧ (type_of% @GROUP_6.th67.{u}))))) ∧
    ((((type_of% @GROUP_6.th68.{u}) ∧ (type_of% @GROUP_6.th70.{u})) ∧ ((type_of% @GROUP_6.th71.{u})
    ∧ ((type_of% @GROUP_6.th72.{u}) ∧ (type_of% @GROUP_6.th75.{u})))) ∧
    (((type_of% @GROUP_6.th76.{u}) ∧ (type_of% @GROUP_6.th77.{u})) ∧ ((type_of% @GROUP_6.th79.{u}) ∧
    ((type_of% @GROUP_6.th80.{u}) ∧ (type_of% @GROUP_6.th81.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @GROUP_6.th3.{u} @GROUP_6.th4.{u})
    (And.intro @GROUP_6.th5.{u} @GROUP_6.th6.{u})) (And.intro (And.intro @GROUP_6.normalSubIn_eq.{u}
    @GROUP_6.normalSubIn_isNormal.{u}) (And.intro @GROUP_6.th15.{u} (And.intro @GROUP_6.th17.{u}
    @GROUP_6.th18.{u})))) (And.intro (And.intro (And.intro @GROUP_6.th19.{u} @GROUP_6.th21.{u})
    (And.intro @GROUP_6.th22.{u} (And.intro @GROUP_6.th23.{u} @GROUP_6.th25.{u}))) (And.intro
    (And.intro @GROUP_6.th26.{u} @GROUP_6.th27.{u}) (And.intro @GROUP_6.th30.{u} (And.intro
    @GROUP_6.th33.{u} @GROUP_6.th35.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @GROUP_6.th37.{u} @GROUP_6.th38.{u}) (And.intro @GROUP_6.th40.{u} (And.intro @GROUP_6.th44.{u}
    @GROUP_6.th46.{u}))) (And.intro (And.intro @GROUP_6.th53.{u} @GROUP_6.th54.{u}) (And.intro
    @GROUP_6.th60.{u} (And.intro @GROUP_6.th61.{u} @GROUP_6.th67.{u})))) (And.intro (And.intro
    (And.intro @GROUP_6.th68.{u} @GROUP_6.th70.{u}) (And.intro @GROUP_6.th71.{u} (And.intro
    @GROUP_6.th72.{u} @GROUP_6.th75.{u}))) (And.intro (And.intro @GROUP_6.th76.{u}
    @GROUP_6.th77.{u}) (And.intro @GROUP_6.th79.{u} (And.intro @GROUP_6.th80.{u}
    @GROUP_6.th81.{u}))))))

/-- Conjunction of the 20 frontier theorems of MATRIX_2. -/
theorem article_MATRIX_2 : (((((type_of% @MATRIX_2.th2.{u}) ∧ (type_of% @MATRIX_2.th4.{u})) ∧
    ((type_of% @MATRIX_2.th5.{u}) ∧ ((type_of% @MATRIX_2.th6.{u}) ∧ (type_of% @MATRIX_2.th9.{u}))))
    ∧ (((type_of% @MATRIX_2.th10.{u}) ∧ (type_of% @MATRIX_2.th13.{u})) ∧
    ((type_of% @MATRIX_2.th14.{u}) ∧ ((type_of% @MATRIX_2.th15.{u}) ∧
    (type_of% @MATRIX_2.th16.{u}))))) ∧ ((((type_of% @MATRIX_2.diagonal_isUpperTriangular.{u}) ∧
    (type_of% @MATRIX_2.diagonal_isLowerTriangular.{u})) ∧
    ((type_of% @MATRIX_2.Deleting_isMatrix.{u}) ∧ ((type_of% @MATRIX_2.th17.{u}) ∧
    (type_of% @MATRIX_2.th18.{u})))) ∧ (((type_of% @MATRIX_2.th19.{u}) ∧
    (type_of% @MATRIX_2.th23.{u})) ∧ ((type_of% @MATRIX_2.th25.{u}) ∧
    ((type_of% @MATRIX_2.FinOmega_mem_Fin.{u}) ∧ (type_of% @MATRIX_2.th26.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MATRIX_2.th2.{u} @MATRIX_2.th4.{u}) (And.intro
    @MATRIX_2.th5.{u} (And.intro @MATRIX_2.th6.{u} @MATRIX_2.th9.{u}))) (And.intro (And.intro
    @MATRIX_2.th10.{u} @MATRIX_2.th13.{u}) (And.intro @MATRIX_2.th14.{u} (And.intro
    @MATRIX_2.th15.{u} @MATRIX_2.th16.{u})))) (And.intro (And.intro (And.intro
    @MATRIX_2.diagonal_isUpperTriangular.{u} @MATRIX_2.diagonal_isLowerTriangular.{u}) (And.intro
    @MATRIX_2.Deleting_isMatrix.{u} (And.intro @MATRIX_2.th17.{u} @MATRIX_2.th18.{u}))) (And.intro
    (And.intro @MATRIX_2.th19.{u} @MATRIX_2.th23.{u}) (And.intro @MATRIX_2.th25.{u} (And.intro
    @MATRIX_2.FinOmega_mem_Fin.{u} @MATRIX_2.th26.{u})))))

/-- Conjunction of the 33 frontier theorems of MONOID_0. -/
theorem article_MONOID_0 : ((((((type_of% @MONOID_0.constitutedFinSeqs_isConstitutedFunctions.{u}) ∧
    (type_of% @MONOID_0.th1.{u})) ∧ ((type_of% @MONOID_0.th2.{u}) ∧ (type_of% @MONOID_0.th3.{u}))) ∧
    (((type_of% @MONOID_0.def11.{u}) ∧ (type_of% @MONOID_0.th4.{u})) ∧
    ((type_of% @MONOID_0.th10.{u}) ∧ (type_of% @MONOID_0.th13.{u})))) ∧
    ((((type_of% @MONOID_0.th14.{u}) ∧ (type_of% @MONOID_0.th15.{u})) ∧
    ((type_of% @MONOID_0.def21.{u}) ∧ (type_of% @MONOID_0.th19.{u}))) ∧
    (((type_of% @MONOID_0.th20.{u}) ∧ (type_of% @MONOID_0.th26.{u})) ∧
    ((type_of% @MONOID_0.th28.{u}) ∧ (type_of% @MONOID_0.th31.{u}))))) ∧
    (((((type_of% @MONOID_0.th32.{u}) ∧ (type_of% @MONOID_0.th33.{u})) ∧
    ((type_of% @MONOID_0.th34.{u}) ∧ (type_of% @MONOID_0.th35.{u}))) ∧
    (((type_of% @MONOID_0.th37.{u}) ∧ (type_of% @MONOID_0.REAL_add_props.{u})) ∧
    ((type_of% @MONOID_0.th40.{u}) ∧ (type_of% @MONOID_0.th43.{u})))) ∧
    ((((type_of% @MONOID_0.th50.{u}) ∧ (type_of% @MONOID_0.th52.{u})) ∧
    ((type_of% @MONOID_0.th54.{u}) ∧ (type_of% @MONOID_0.th60.{u}))) ∧
    (((type_of% @MONOID_0.th63.{u}) ∧ (type_of% @MONOID_0.th74.{u})) ∧
    ((type_of% @MONOID_0.th75.{u}) ∧ ((type_of% @MONOID_0.th77.{u}) ∧
    (type_of% @MONOID_0.th78.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro
    @MONOID_0.constitutedFinSeqs_isConstitutedFunctions.{u} @MONOID_0.th1.{u}) (And.intro
    @MONOID_0.th2.{u} @MONOID_0.th3.{u})) (And.intro (And.intro @MONOID_0.def11.{u}
    @MONOID_0.th4.{u}) (And.intro @MONOID_0.th10.{u} @MONOID_0.th13.{u}))) (And.intro (And.intro
    (And.intro @MONOID_0.th14.{u} @MONOID_0.th15.{u}) (And.intro @MONOID_0.def21.{u}
    @MONOID_0.th19.{u})) (And.intro (And.intro @MONOID_0.th20.{u} @MONOID_0.th26.{u}) (And.intro
    @MONOID_0.th28.{u} @MONOID_0.th31.{u})))) (And.intro (And.intro (And.intro (And.intro
    @MONOID_0.th32.{u} @MONOID_0.th33.{u}) (And.intro @MONOID_0.th34.{u} @MONOID_0.th35.{u}))
    (And.intro (And.intro @MONOID_0.th37.{u} @MONOID_0.REAL_add_props.{u}) (And.intro
    @MONOID_0.th40.{u} @MONOID_0.th43.{u}))) (And.intro (And.intro (And.intro @MONOID_0.th50.{u}
    @MONOID_0.th52.{u}) (And.intro @MONOID_0.th54.{u} @MONOID_0.th60.{u})) (And.intro (And.intro
    @MONOID_0.th63.{u} @MONOID_0.th74.{u}) (And.intro @MONOID_0.th75.{u} (And.intro
    @MONOID_0.th77.{u} @MONOID_0.th78.{u}))))))

/-- Conjunction of the 36 frontier theorems of RUSUB_1. -/
theorem article_RUSUB_1 : ((((((type_of% @RUSUB_1.th2.{u}) ∧ (type_of% @RUSUB_1.th3.{u})) ∧
    ((type_of% @RUSUB_1.th6.{u}) ∧ (type_of% @RUSUB_1.th7.{u}))) ∧ (((type_of% @RUSUB_1.th9.{u}) ∧
    (type_of% @RUSUB_1.th10.{u})) ∧ ((type_of% @RUSUB_1.th11.{u}) ∧ ((type_of% @RUSUB_1.th14.{u}) ∧
    (type_of% @RUSUB_1.th15.{u}))))) ∧ ((((type_of% @RUSUB_1.th16.{u}) ∧
    (type_of% @RUSUB_1.th17.{u})) ∧ ((type_of% @RUSUB_1.th18.{u}) ∧ (type_of% @RUSUB_1.th25.{u}))) ∧
    (((type_of% @RUSUB_1.th29.{u}) ∧ (type_of% @RUSUB_1.th31.{u})) ∧ ((type_of% @RUSUB_1.th36.{u}) ∧
    ((type_of% @RUSUB_1.th39.{u}) ∧ (type_of% @RUSUB_1.th40.{u})))))) ∧
    (((((type_of% @RUSUB_1.th41.{u}) ∧ (type_of% @RUSUB_1.th43.{u})) ∧ ((type_of% @RUSUB_1.th44.{u})
    ∧ (type_of% @RUSUB_1.th45.{u}))) ∧ (((type_of% @RUSUB_1.th46.{u}) ∧
    (type_of% @RUSUB_1.th48.{u})) ∧ ((type_of% @RUSUB_1.th49.{u}) ∧ ((type_of% @RUSUB_1.th50.{u}) ∧
    (type_of% @RUSUB_1.th52.{u}))))) ∧ ((((type_of% @RUSUB_1.th53.{u}) ∧
    (type_of% @RUSUB_1.th55.{u})) ∧ ((type_of% @RUSUB_1.th57.{u}) ∧ (type_of% @RUSUB_1.th59.{u}))) ∧
    (((type_of% @RUSUB_1.th60.{u}) ∧ (type_of% @RUSUB_1.th61.{u})) ∧ ((type_of% @RUSUB_1.th62.{u}) ∧
    ((type_of% @RUSUB_1.th63.{u}) ∧ (type_of% @RUSUB_1.th72.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RUSUB_1.th2.{u} @RUSUB_1.th3.{u})
    (And.intro @RUSUB_1.th6.{u} @RUSUB_1.th7.{u})) (And.intro (And.intro @RUSUB_1.th9.{u}
    @RUSUB_1.th10.{u}) (And.intro @RUSUB_1.th11.{u} (And.intro @RUSUB_1.th14.{u}
    @RUSUB_1.th15.{u})))) (And.intro (And.intro (And.intro @RUSUB_1.th16.{u} @RUSUB_1.th17.{u})
    (And.intro @RUSUB_1.th18.{u} @RUSUB_1.th25.{u})) (And.intro (And.intro @RUSUB_1.th29.{u}
    @RUSUB_1.th31.{u}) (And.intro @RUSUB_1.th36.{u} (And.intro @RUSUB_1.th39.{u}
    @RUSUB_1.th40.{u}))))) (And.intro (And.intro (And.intro (And.intro @RUSUB_1.th41.{u}
    @RUSUB_1.th43.{u}) (And.intro @RUSUB_1.th44.{u} @RUSUB_1.th45.{u})) (And.intro (And.intro
    @RUSUB_1.th46.{u} @RUSUB_1.th48.{u}) (And.intro @RUSUB_1.th49.{u} (And.intro @RUSUB_1.th50.{u}
    @RUSUB_1.th52.{u})))) (And.intro (And.intro (And.intro @RUSUB_1.th53.{u} @RUSUB_1.th55.{u})
    (And.intro @RUSUB_1.th57.{u} @RUSUB_1.th59.{u})) (And.intro (And.intro @RUSUB_1.th60.{u}
    @RUSUB_1.th61.{u}) (And.intro @RUSUB_1.th62.{u} (And.intro @RUSUB_1.th63.{u}
    @RUSUB_1.th72.{u}))))))

/-- Conjunction of the 62 frontier theorems of RUSUB_2. -/
theorem article_RUSUB_2 : ((((((type_of% @RUSUB_2.liftSubspace_eq_of_isSubspace.{u}) ∧
    ((type_of% @RUSUB_2.subAdd_carrier.{u}) ∧ (type_of% @RUSUB_2.subMeet_carrier.{u}))) ∧
    (((type_of% @RUSUB_2.th1.{u}) ∧ (type_of% @RUSUB_2.th2.{u})) ∧ ((type_of% @RUSUB_2.th3.{u}) ∧
    (type_of% @RUSUB_2.th4.{u})))) ∧ ((((type_of% @RUSUB_2.th5.{u}) ∧ (type_of% @RUSUB_2.th6.{u})) ∧
    ((type_of% @RUSUB_2.th7.{u}) ∧ (type_of% @RUSUB_2.th12.{u}))) ∧ (((type_of% @RUSUB_2.th13.{u}) ∧
    (type_of% @RUSUB_2.th14.{u})) ∧ ((type_of% @RUSUB_2.th15.{u}) ∧ (type_of% @RUSUB_2.th16.{u})))))
    ∧ (((((type_of% @RUSUB_2.th21.{u}) ∧ (type_of% @RUSUB_2.th22.{u})) ∧
    ((type_of% @RUSUB_2.th23.{u}) ∧ (type_of% @RUSUB_2.th24.{u}))) ∧ (((type_of% @RUSUB_2.th25.{u})
    ∧ (type_of% @RUSUB_2.th26.{u})) ∧ ((type_of% @RUSUB_2.th27.{u}) ∧
    (type_of% @RUSUB_2.th28.{u})))) ∧ ((((type_of% @RUSUB_2.th29.{u}) ∧
    (type_of% @RUSUB_2.th30.{u})) ∧ ((type_of% @RUSUB_2.th31.{u}) ∧ (type_of% @RUSUB_2.th32.{u}))) ∧
    (((type_of% @RUSUB_2.Subspaces_mem.{u}) ∧ (type_of% @RUSUB_2.th33.{u})) ∧
    ((type_of% @RUSUB_2.exists_linear_compl.{u}) ∧ (type_of% @RUSUB_2.th36.{u})))))) ∧
    (((((type_of% @RUSUB_2.th37.{u}) ∧ ((type_of% @RUSUB_2.th40.{u}) ∧
    (type_of% @RUSUB_2.th41.{u}))) ∧ (((type_of% @RUSUB_2.th42.{u}) ∧ (type_of% @RUSUB_2.th43.{u}))
    ∧ ((type_of% @RUSUB_2.th44.{u}) ∧ (type_of% @RUSUB_2.th45.{u})))) ∧
    ((((type_of% @RUSUB_2.th46.{u}) ∧ (type_of% @RUSUB_2.decomp_spec.{u})) ∧
    ((type_of% @RUSUB_2.decomp_unique.{u}) ∧ (type_of% @RUSUB_2.th47.{u}))) ∧
    (((type_of% @RUSUB_2.th48.{u}) ∧ (type_of% @RUSUB_2.th49.{u})) ∧ ((type_of% @RUSUB_2.th50.{u}) ∧
    (type_of% @RUSUB_2.th51.{u}))))) ∧ (((((type_of% @RUSUB_2.th52.{u}) ∧
    (type_of% @RUSUB_2.th53.{u})) ∧ ((type_of% @RUSUB_2.SubJoin_isBinOp.{u}) ∧
    (type_of% @RUSUB_2.SubJoin_apply.{u}))) ∧ (((type_of% @RUSUB_2.SubMeet_isBinOp.{u}) ∧
    (type_of% @RUSUB_2.SubMeet_apply.{u})) ∧ ((type_of% @RUSUB_2.th54.{u}) ∧
    (type_of% @RUSUB_2.th55.{u})))) ∧ ((((type_of% @RUSUB_2.th56.{u}) ∧
    (type_of% @RUSUB_2.th57.{u})) ∧ ((type_of% @RUSUB_2.th58.{u}) ∧ (type_of% @RUSUB_2.th59.{u}))) ∧
    (((type_of% @RUSUB_2.th60.{u}) ∧ (type_of% @RUSUB_2.th61.{u})) ∧ ((type_of% @RUSUB_2.th62.{u}) ∧
    (type_of% @RUSUB_2.th63.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @RUSUB_2.liftSubspace_eq_of_isSubspace.{u}
    (And.intro @RUSUB_2.subAdd_carrier.{u} @RUSUB_2.subMeet_carrier.{u})) (And.intro (And.intro
    @RUSUB_2.th1.{u} @RUSUB_2.th2.{u}) (And.intro @RUSUB_2.th3.{u} @RUSUB_2.th4.{u}))) (And.intro
    (And.intro (And.intro @RUSUB_2.th5.{u} @RUSUB_2.th6.{u}) (And.intro @RUSUB_2.th7.{u}
    @RUSUB_2.th12.{u})) (And.intro (And.intro @RUSUB_2.th13.{u} @RUSUB_2.th14.{u}) (And.intro
    @RUSUB_2.th15.{u} @RUSUB_2.th16.{u})))) (And.intro (And.intro (And.intro (And.intro
    @RUSUB_2.th21.{u} @RUSUB_2.th22.{u}) (And.intro @RUSUB_2.th23.{u} @RUSUB_2.th24.{u})) (And.intro
    (And.intro @RUSUB_2.th25.{u} @RUSUB_2.th26.{u}) (And.intro @RUSUB_2.th27.{u}
    @RUSUB_2.th28.{u}))) (And.intro (And.intro (And.intro @RUSUB_2.th29.{u} @RUSUB_2.th30.{u})
    (And.intro @RUSUB_2.th31.{u} @RUSUB_2.th32.{u})) (And.intro (And.intro
    @RUSUB_2.Subspaces_mem.{u} @RUSUB_2.th33.{u}) (And.intro @RUSUB_2.exists_linear_compl.{u}
    @RUSUB_2.th36.{u}))))) (And.intro (And.intro (And.intro (And.intro @RUSUB_2.th37.{u} (And.intro
    @RUSUB_2.th40.{u} @RUSUB_2.th41.{u})) (And.intro (And.intro @RUSUB_2.th42.{u} @RUSUB_2.th43.{u})
    (And.intro @RUSUB_2.th44.{u} @RUSUB_2.th45.{u}))) (And.intro (And.intro (And.intro
    @RUSUB_2.th46.{u} @RUSUB_2.decomp_spec.{u}) (And.intro @RUSUB_2.decomp_unique.{u}
    @RUSUB_2.th47.{u})) (And.intro (And.intro @RUSUB_2.th48.{u} @RUSUB_2.th49.{u}) (And.intro
    @RUSUB_2.th50.{u} @RUSUB_2.th51.{u})))) (And.intro (And.intro (And.intro (And.intro
    @RUSUB_2.th52.{u} @RUSUB_2.th53.{u}) (And.intro @RUSUB_2.SubJoin_isBinOp.{u}
    @RUSUB_2.SubJoin_apply.{u})) (And.intro (And.intro @RUSUB_2.SubMeet_isBinOp.{u}
    @RUSUB_2.SubMeet_apply.{u}) (And.intro @RUSUB_2.th54.{u} @RUSUB_2.th55.{u}))) (And.intro
    (And.intro (And.intro @RUSUB_2.th56.{u} @RUSUB_2.th57.{u}) (And.intro @RUSUB_2.th58.{u}
    @RUSUB_2.th59.{u})) (And.intro (And.intro @RUSUB_2.th60.{u} @RUSUB_2.th61.{u}) (And.intro
    @RUSUB_2.th62.{u} @RUSUB_2.th63.{u}))))))

/-- Conjunction of the 15 frontier theorems of RLVECT_4. -/
theorem article_RLVECT_4 : ((((type_of% @RLVECT_4.th2.{u}) ∧ ((type_of% @RLVECT_4.th5.{u}) ∧
    (type_of% @RLVECT_4.th17.{u}))) ∧ (((type_of% @RLVECT_4.th18.{u}) ∧
    (type_of% @RLVECT_4.th20.{u})) ∧ ((type_of% @RLVECT_4.th22.{u}) ∧
    (type_of% @RLVECT_4.th23.{u})))) ∧ ((((type_of% @RLVECT_4.th24.{u}) ∧
    (type_of% @RLVECT_4.th25.{u})) ∧ ((type_of% @RLVECT_4.th26.{u}) ∧
    (type_of% @RLVECT_4.th29.{u}))) ∧ (((type_of% @RLVECT_4.th30.{u}) ∧
    (type_of% @RLVECT_4.th32.{u})) ∧ ((type_of% @RLVECT_4.th35.{u}) ∧
    (type_of% @RLVECT_4.th36.{u}))))) :=
  (And.intro (And.intro (And.intro @RLVECT_4.th2.{u} (And.intro @RLVECT_4.th5.{u}
    @RLVECT_4.th17.{u})) (And.intro (And.intro @RLVECT_4.th18.{u} @RLVECT_4.th20.{u}) (And.intro
    @RLVECT_4.th22.{u} @RLVECT_4.th23.{u}))) (And.intro (And.intro (And.intro @RLVECT_4.th24.{u}
    @RLVECT_4.th25.{u}) (And.intro @RLVECT_4.th26.{u} @RLVECT_4.th29.{u})) (And.intro (And.intro
    @RLVECT_4.th30.{u} @RLVECT_4.th32.{u}) (And.intro @RLVECT_4.th35.{u} @RLVECT_4.th36.{u}))))

/-- Conjunction of the 28 frontier theorems of RUSUB_3. -/
theorem article_RUSUB_3 : (((((type_of% @RUSUB_3.th2.{u}) ∧ ((type_of% @RUSUB_3.th4.{u}) ∧
    (type_of% @RUSUB_3.th6.{u}))) ∧ (((type_of% @RUSUB_3.th8.{u}) ∧ (type_of% @RUSUB_3.th9.{u})) ∧
    ((type_of% @RUSUB_3.th10.{u}) ∧ (type_of% @RUSUB_3.th14.{u})))) ∧ (((type_of% @RUSUB_3.th17.{u})
    ∧ ((type_of% @RUSUB_3.th24.{u}) ∧ (type_of% @RUSUB_3.th26.{u}))) ∧
    (((type_of% @RUSUB_3.th27.{u}) ∧ (type_of% @RUSUB_3.th29.{u})) ∧ ((type_of% @RUSUB_3.th30.{u}) ∧
    (type_of% @RUSUB_3.th31.{u}))))) ∧ ((((type_of% @RUSUB_3.th32.{u}) ∧
    ((type_of% @RUSUB_3.th33.{u}) ∧ (type_of% @RUSUB_3.th34.{u}))) ∧ (((type_of% @RUSUB_3.th35.{u})
    ∧ (type_of% @RUSUB_3.th36.{u})) ∧ ((type_of% @RUSUB_3.th37.{u}) ∧
    (type_of% @RUSUB_3.th38.{u})))) ∧ (((type_of% @RUSUB_3.th39.{u}) ∧ ((type_of% @RUSUB_3.th40.{u})
    ∧ (type_of% @RUSUB_3.th41.{u}))) ∧ (((type_of% @RUSUB_3.th42.{u}) ∧
    (type_of% @RUSUB_3.th43.{u})) ∧ ((type_of% @RUSUB_3.th44.{u}) ∧
    (type_of% @RUSUB_3.th45.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @RUSUB_3.th2.{u} (And.intro @RUSUB_3.th4.{u}
    @RUSUB_3.th6.{u})) (And.intro (And.intro @RUSUB_3.th8.{u} @RUSUB_3.th9.{u}) (And.intro
    @RUSUB_3.th10.{u} @RUSUB_3.th14.{u}))) (And.intro (And.intro @RUSUB_3.th17.{u} (And.intro
    @RUSUB_3.th24.{u} @RUSUB_3.th26.{u})) (And.intro (And.intro @RUSUB_3.th27.{u} @RUSUB_3.th29.{u})
    (And.intro @RUSUB_3.th30.{u} @RUSUB_3.th31.{u})))) (And.intro (And.intro (And.intro
    @RUSUB_3.th32.{u} (And.intro @RUSUB_3.th33.{u} @RUSUB_3.th34.{u})) (And.intro (And.intro
    @RUSUB_3.th35.{u} @RUSUB_3.th36.{u}) (And.intro @RUSUB_3.th37.{u} @RUSUB_3.th38.{u})))
    (And.intro (And.intro @RUSUB_3.th39.{u} (And.intro @RUSUB_3.th40.{u} @RUSUB_3.th41.{u}))
    (And.intro (And.intro @RUSUB_3.th42.{u} @RUSUB_3.th43.{u}) (And.intro @RUSUB_3.th44.{u}
    @RUSUB_3.th45.{u})))))

/-- Conjunction of the 8 frontier theorems of RLVECT_5. -/
theorem article_RLVECT_5 : ((((type_of% @RLVECT_5.th3.{u}) ∧ (type_of% @RLVECT_5.th5.{u})) ∧
    ((type_of% @RLVECT_5.th6.{u}) ∧ (type_of% @RLVECT_5.th7.{u}))) ∧ (((type_of% @RLVECT_5.th9.{u})
    ∧ (type_of% @RLVECT_5.th18.{u})) ∧ ((type_of% @RLVECT_5.th26.{u}) ∧
    (type_of% @RLVECT_5.th36.{u})))) :=
  (And.intro (And.intro (And.intro @RLVECT_5.th3.{u} @RLVECT_5.th5.{u}) (And.intro @RLVECT_5.th6.{u}
    @RLVECT_5.th7.{u})) (And.intro (And.intro @RLVECT_5.th9.{u} @RLVECT_5.th18.{u}) (And.intro
    @RLVECT_5.th26.{u} @RLVECT_5.th36.{u})))

/-- Conjunction of the 26 frontier theorems of RUSUB_4. -/
theorem article_RUSUB_4 : (((((type_of% @RUSUB_4.th1.{u}) ∧ ((type_of% @RUSUB_4.th2.{u}) ∧
    (type_of% @RUSUB_4.th3.{u}))) ∧ ((type_of% @RUSUB_4.th4.{u}) ∧ ((type_of% @RUSUB_4.th5.{u}) ∧
    (type_of% @RUSUB_4.th6.{u})))) ∧ (((type_of% @RUSUB_4.th9.{u}) ∧ ((type_of% @RUSUB_4.th10.{u}) ∧
    (type_of% @RUSUB_4.th11.{u}))) ∧ (((type_of% @RUSUB_4.th12.{u}) ∧ (type_of% @RUSUB_4.th13.{u}))
    ∧ ((type_of% @RUSUB_4.th14.{u}) ∧ (type_of% @RUSUB_4.th16.{u}))))) ∧
    ((((type_of% @RUSUB_4.th17.{u}) ∧ ((type_of% @RUSUB_4.th18.{u}) ∧
    (type_of% @RUSUB_4.nSubspacesOf_mem.{u}))) ∧ ((type_of% @RUSUB_4.th19.{u}) ∧
    ((type_of% @RUSUB_4.th20.{u}) ∧ (type_of% @RUSUB_4.th21.{u})))) ∧ (((type_of% @RUSUB_4.th22.{u})
    ∧ ((type_of% @RUSUB_4.th28.{u}) ∧ (type_of% @RUSUB_4.th29.{u}))) ∧
    (((type_of% @RUSUB_4.th32.{u}) ∧ (type_of% @RUSUB_4.th34.{u})) ∧ ((type_of% @RUSUB_4.th35.{u}) ∧
    (type_of% @RUSUB_4.th36.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @RUSUB_4.th1.{u} (And.intro @RUSUB_4.th2.{u}
    @RUSUB_4.th3.{u})) (And.intro @RUSUB_4.th4.{u} (And.intro @RUSUB_4.th5.{u} @RUSUB_4.th6.{u})))
    (And.intro (And.intro @RUSUB_4.th9.{u} (And.intro @RUSUB_4.th10.{u} @RUSUB_4.th11.{u}))
    (And.intro (And.intro @RUSUB_4.th12.{u} @RUSUB_4.th13.{u}) (And.intro @RUSUB_4.th14.{u}
    @RUSUB_4.th16.{u})))) (And.intro (And.intro (And.intro @RUSUB_4.th17.{u} (And.intro
    @RUSUB_4.th18.{u} @RUSUB_4.nSubspacesOf_mem.{u})) (And.intro @RUSUB_4.th19.{u} (And.intro
    @RUSUB_4.th20.{u} @RUSUB_4.th21.{u}))) (And.intro (And.intro @RUSUB_4.th22.{u} (And.intro
    @RUSUB_4.th28.{u} @RUSUB_4.th29.{u})) (And.intro (And.intro @RUSUB_4.th32.{u} @RUSUB_4.th34.{u})
    (And.intro @RUSUB_4.th35.{u} @RUSUB_4.th36.{u})))))

/-- Conjunction of the 5 frontier theorems of T_0TOPSP. -/
theorem article_T_0TOPSP : (((type_of% @T_0TOPSP.exists_T0TopSpace.{u}) ∧
    (type_of% @T_0TOPSP.th9.{u})) ∧ ((type_of% @T_0TOPSP.th10.{u}) ∧ ((type_of% @T_0TOPSP.th12.{u})
    ∧ (type_of% @T_0TOPSP.th13.{u})))) :=
  (And.intro (And.intro @T_0TOPSP.exists_T0TopSpace.{u} @T_0TOPSP.th9.{u}) (And.intro
    @T_0TOPSP.th10.{u} (And.intro @T_0TOPSP.th12.{u} @T_0TOPSP.th13.{u})))

/-- Conjunction of the 8 frontier theorems of CANTOR_1. -/
theorem article_CANTOR_1 : ((((type_of% @CANTOR_1.th7.{u}) ∧
    (type_of% @CANTOR_1.FinMeetCl_nonempty.{u})) ∧ ((type_of% @CANTOR_1.th10.{u}) ∧
    (type_of% @CANTOR_1.th11.{u}))) ∧ (((type_of% @CANTOR_1.topology_isPrebasis.{u}) ∧
    (type_of% @CANTOR_1.theCantorSet_isTopSpace.{u})) ∧
    ((type_of% @CANTOR_1.theCantorSet_nonempty.{u}) ∧ (type_of% @CANTOR_1.theCantorSet_spec.{u}))))
    :=
  (And.intro (And.intro (And.intro @CANTOR_1.th7.{u} @CANTOR_1.FinMeetCl_nonempty.{u}) (And.intro
    @CANTOR_1.th10.{u} @CANTOR_1.th11.{u})) (And.intro (And.intro @CANTOR_1.topology_isPrebasis.{u}
    @CANTOR_1.theCantorSet_isTopSpace.{u}) (And.intro @CANTOR_1.theCantorSet_nonempty.{u}
    @CANTOR_1.theCantorSet_spec.{u})))

/-- Conjunction of the 45 frontier theorems of TSEP_1. -/
theorem article_TSEP_1 : ((((((type_of% @TSEP_1.th1.{u}) ∧ (type_of% @TSEP_1.th13.{u})) ∧
    ((type_of% @TSEP_1.th14.{u}) ∧ ((type_of% @TSEP_1.th18.{u}) ∧ (type_of% @TSEP_1.th19.{u})))) ∧
    (((type_of% @TSEP_1.subspaceUnion_nonempty.{u}) ∧ ((type_of% @TSEP_1.th21.{u}) ∧
    (type_of% @TSEP_1.th23.{u}))) ∧ ((type_of% @TSEP_1.th24.{u}) ∧ ((type_of% @TSEP_1.th25.{u}) ∧
    (type_of% @TSEP_1.missesSubSpace_symm.{u}))))) ∧ ((((type_of% @TSEP_1.meetsSubSpace_symm.{u}) ∧
    (type_of% @TSEP_1.subspaceMeet_nonempty.{u})) ∧ ((type_of% @TSEP_1.th29.{u}) ∧
    ((type_of% @TSEP_1.th30.{u}) ∧ (type_of% @TSEP_1.th31.{u})))) ∧ (((type_of% @TSEP_1.th32.{u}) ∧
    ((type_of% @TSEP_1.th33.{u}) ∧ (type_of% @TSEP_1.th40.{u}))) ∧ ((type_of% @TSEP_1.th56.{u}) ∧
    ((type_of% @TSEP_1.th57.{u}) ∧ (type_of% @TSEP_1.th60.{u})))))) ∧
    (((((type_of% @TSEP_1.th61.{u}) ∧ (type_of% @TSEP_1.th64.{u})) ∧ ((type_of% @TSEP_1.th66.{u}) ∧
    ((type_of% @TSEP_1.th67.{u}) ∧ (type_of% @TSEP_1.th69.{u})))) ∧ (((type_of% @TSEP_1.th70.{u}) ∧
    ((type_of% @TSEP_1.th72.{u}) ∧ (type_of% @TSEP_1.th73.{u}))) ∧ ((type_of% @TSEP_1.th74.{u}) ∧
    ((type_of% @TSEP_1.th75.{u}) ∧ (type_of% @TSEP_1.th76.{u}))))) ∧ ((((type_of% @TSEP_1.th77.{u})
    ∧ ((type_of% @TSEP_1.th79.{u}) ∧ (type_of% @TSEP_1.th82.{u}))) ∧ ((type_of% @TSEP_1.th83.{u}) ∧
    ((type_of% @TSEP_1.th84.{u}) ∧ (type_of% @TSEP_1.th85.{u})))) ∧ (((type_of% @TSEP_1.th87.{u}) ∧
    ((type_of% @TSEP_1.th88.{u}) ∧ (type_of% @TSEP_1.th90.{u}))) ∧ ((type_of% @TSEP_1.th91.{u}) ∧
    ((type_of% @TSEP_1.th92.{u}) ∧ (type_of% @TSEP_1.th93.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TSEP_1.th1.{u} @TSEP_1.th13.{u})
    (And.intro @TSEP_1.th14.{u} (And.intro @TSEP_1.th18.{u} @TSEP_1.th19.{u}))) (And.intro
    (And.intro @TSEP_1.subspaceUnion_nonempty.{u} (And.intro @TSEP_1.th21.{u} @TSEP_1.th23.{u}))
    (And.intro @TSEP_1.th24.{u} (And.intro @TSEP_1.th25.{u} @TSEP_1.missesSubSpace_symm.{u}))))
    (And.intro (And.intro (And.intro @TSEP_1.meetsSubSpace_symm.{u}
    @TSEP_1.subspaceMeet_nonempty.{u}) (And.intro @TSEP_1.th29.{u} (And.intro @TSEP_1.th30.{u}
    @TSEP_1.th31.{u}))) (And.intro (And.intro @TSEP_1.th32.{u} (And.intro @TSEP_1.th33.{u}
    @TSEP_1.th40.{u})) (And.intro @TSEP_1.th56.{u} (And.intro @TSEP_1.th57.{u} @TSEP_1.th60.{u})))))
    (And.intro (And.intro (And.intro (And.intro @TSEP_1.th61.{u} @TSEP_1.th64.{u}) (And.intro
    @TSEP_1.th66.{u} (And.intro @TSEP_1.th67.{u} @TSEP_1.th69.{u}))) (And.intro (And.intro
    @TSEP_1.th70.{u} (And.intro @TSEP_1.th72.{u} @TSEP_1.th73.{u})) (And.intro @TSEP_1.th74.{u}
    (And.intro @TSEP_1.th75.{u} @TSEP_1.th76.{u})))) (And.intro (And.intro (And.intro
    @TSEP_1.th77.{u} (And.intro @TSEP_1.th79.{u} @TSEP_1.th82.{u})) (And.intro @TSEP_1.th83.{u}
    (And.intro @TSEP_1.th84.{u} @TSEP_1.th85.{u}))) (And.intro (And.intro @TSEP_1.th87.{u}
    (And.intro @TSEP_1.th88.{u} @TSEP_1.th90.{u})) (And.intro @TSEP_1.th91.{u} (And.intro
    @TSEP_1.th92.{u} @TSEP_1.th93.{u}))))))

/-- Conjunction of the 4 frontier theorems of TDLAT_1. -/
theorem article_TDLAT_1 : (((type_of% @TDLAT_1.th2.{u}) ∧ (type_of% @TDLAT_1.th5.{u})) ∧
    ((type_of% @TDLAT_1.th41.{u}) ∧ (type_of% @TDLAT_1.th44.{u}))) :=
  (And.intro (And.intro @TDLAT_1.th2.{u} @TDLAT_1.th5.{u}) (And.intro @TDLAT_1.th41.{u}
    @TDLAT_1.th44.{u}))

/-- Conjunction of the 27 frontier theorems of LATTICE3. -/
theorem article_LATTICE3 : (((((type_of% @LATTICE3.BooleLatt_isBoolean.{u}) ∧
    ((type_of% @LATTICE3.th5.{u}) ∧ (type_of% @LATTICE3.th6.{u}))) ∧ ((type_of% @LATTICE3.th10.{u})
    ∧ ((type_of% @LATTICE3.th20.{u}) ∧ (type_of% @LATTICE3.th23.{u})))) ∧
    (((type_of% @LATTICE3.th24.{u}) ∧ ((type_of% @LATTICE3.th25.{u}) ∧
    (type_of% @LATTICE3.th26.{u}))) ∧ (((type_of% @LATTICE3.th27.{u}) ∧
    (type_of% @LATTICE3.th29.{u})) ∧ ((type_of% @LATTICE3.th31.{u}) ∧
    (type_of% @LATTICE3.th37.{u}))))) ∧ ((((type_of% @LATTICE3.th42.{u}) ∧
    ((type_of% @LATTICE3.th43.{u}) ∧ (type_of% @LATTICE3.th44.{u}))) ∧
    (((type_of% @LATTICE3.th46.{u}) ∧ (type_of% @LATTICE3.th47.{u})) ∧
    ((type_of% @LATTICE3.th48.{u}) ∧ (type_of% @LATTICE3.th49.{u})))) ∧
    (((type_of% @LATTICE3.th50.{u}) ∧ ((type_of% @LATTICE3.th51.{u}) ∧
    (type_of% @LATTICE3.th52.{u}))) ∧ (((type_of% @LATTICE3.th53.{u}) ∧
    (type_of% @LATTICE3.th54.{u})) ∧ ((type_of% @LATTICE3.sch_SingleFraenkel.{u}) ∧
    (type_of% @LATTICE3.sch_FuncFraenkel.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @LATTICE3.BooleLatt_isBoolean.{u} (And.intro
    @LATTICE3.th5.{u} @LATTICE3.th6.{u})) (And.intro @LATTICE3.th10.{u} (And.intro
    @LATTICE3.th20.{u} @LATTICE3.th23.{u}))) (And.intro (And.intro @LATTICE3.th24.{u} (And.intro
    @LATTICE3.th25.{u} @LATTICE3.th26.{u})) (And.intro (And.intro @LATTICE3.th27.{u}
    @LATTICE3.th29.{u}) (And.intro @LATTICE3.th31.{u} @LATTICE3.th37.{u})))) (And.intro (And.intro
    (And.intro @LATTICE3.th42.{u} (And.intro @LATTICE3.th43.{u} @LATTICE3.th44.{u})) (And.intro
    (And.intro @LATTICE3.th46.{u} @LATTICE3.th47.{u}) (And.intro @LATTICE3.th48.{u}
    @LATTICE3.th49.{u}))) (And.intro (And.intro @LATTICE3.th50.{u} (And.intro @LATTICE3.th51.{u}
    @LATTICE3.th52.{u})) (And.intro (And.intro @LATTICE3.th53.{u} @LATTICE3.th54.{u}) (And.intro
    @LATTICE3.sch_SingleFraenkel.{u} @LATTICE3.sch_FuncFraenkel.{u})))))

/-- Conjunction of the 48 frontier theorems of TDLAT_2. -/
theorem article_TDLAT_2 : ((((((type_of% @TDLAT_2.th3.{u}) ∧ ((type_of% @TDLAT_2.th8.{u}) ∧
    (type_of% @TDLAT_2.th10.{u}))) ∧ ((type_of% @TDLAT_2.th11.{u}) ∧ ((type_of% @TDLAT_2.th12.{u}) ∧
    (type_of% @TDLAT_2.th13.{u})))) ∧ (((type_of% @TDLAT_2.th18.{u}) ∧ ((type_of% @TDLAT_2.th21.{u})
    ∧ (type_of% @TDLAT_2.th23.{u}))) ∧ ((type_of% @TDLAT_2.th24.{u}) ∧ ((type_of% @TDLAT_2.th25.{u})
    ∧ (type_of% @TDLAT_2.th26.{u}))))) ∧ ((((type_of% @TDLAT_2.th27.{u}) ∧
    ((type_of% @TDLAT_2.th30.{u}) ∧ (type_of% @TDLAT_2.th35.{u}))) ∧ ((type_of% @TDLAT_2.th36.{u}) ∧
    ((type_of% @TDLAT_2.th37.{u}) ∧ (type_of% @TDLAT_2.th38.{u})))) ∧ (((type_of% @TDLAT_2.th39.{u})
    ∧ ((type_of% @TDLAT_2.th40.{u}) ∧ (type_of% @TDLAT_2.th41.{u}))) ∧ ((type_of% @TDLAT_2.th42.{u})
    ∧ ((type_of% @TDLAT_2.th43.{u}) ∧ (type_of% @TDLAT_2.th44.{u})))))) ∧
    (((((type_of% @TDLAT_2.th45.{u}) ∧ ((type_of% @TDLAT_2.th46.{u}) ∧
    (type_of% @TDLAT_2.th47.{u}))) ∧ ((type_of% @TDLAT_2.th48.{u}) ∧ ((type_of% @TDLAT_2.th53.{u}) ∧
    (type_of% @TDLAT_2.th54.{u})))) ∧ (((type_of% @TDLAT_2.th55.{u}) ∧ ((type_of% @TDLAT_2.th56.{u})
    ∧ (type_of% @TDLAT_2.th60.{u}))) ∧ ((type_of% @TDLAT_2.th61.{u}) ∧ ((type_of% @TDLAT_2.th62.{u})
    ∧ (type_of% @TDLAT_2.th63.{u}))))) ∧ ((((type_of% @TDLAT_2.th75.{u}) ∧
    ((type_of% @TDLAT_2.th82.{u}) ∧ (type_of% @TDLAT_2.th86.{u}))) ∧ ((type_of% @TDLAT_2.th88.{u}) ∧
    ((type_of% @TDLAT_2.th94.{u}) ∧ (type_of% @TDLAT_2.th96.{u})))) ∧
    (((type_of% @TDLAT_2.th101.{u}) ∧ ((type_of% @TDLAT_2.th102.{u}) ∧
    (type_of% @TDLAT_2.th103.{u}))) ∧ ((type_of% @TDLAT_2.th105.{u}) ∧
    ((type_of% @TDLAT_2.th109.{u}) ∧ (type_of% @TDLAT_2.th111.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TDLAT_2.th3.{u} (And.intro
    @TDLAT_2.th8.{u} @TDLAT_2.th10.{u})) (And.intro @TDLAT_2.th11.{u} (And.intro @TDLAT_2.th12.{u}
    @TDLAT_2.th13.{u}))) (And.intro (And.intro @TDLAT_2.th18.{u} (And.intro @TDLAT_2.th21.{u}
    @TDLAT_2.th23.{u})) (And.intro @TDLAT_2.th24.{u} (And.intro @TDLAT_2.th25.{u}
    @TDLAT_2.th26.{u})))) (And.intro (And.intro (And.intro @TDLAT_2.th27.{u} (And.intro
    @TDLAT_2.th30.{u} @TDLAT_2.th35.{u})) (And.intro @TDLAT_2.th36.{u} (And.intro @TDLAT_2.th37.{u}
    @TDLAT_2.th38.{u}))) (And.intro (And.intro @TDLAT_2.th39.{u} (And.intro @TDLAT_2.th40.{u}
    @TDLAT_2.th41.{u})) (And.intro @TDLAT_2.th42.{u} (And.intro @TDLAT_2.th43.{u}
    @TDLAT_2.th44.{u}))))) (And.intro (And.intro (And.intro (And.intro @TDLAT_2.th45.{u} (And.intro
    @TDLAT_2.th46.{u} @TDLAT_2.th47.{u})) (And.intro @TDLAT_2.th48.{u} (And.intro @TDLAT_2.th53.{u}
    @TDLAT_2.th54.{u}))) (And.intro (And.intro @TDLAT_2.th55.{u} (And.intro @TDLAT_2.th56.{u}
    @TDLAT_2.th60.{u})) (And.intro @TDLAT_2.th61.{u} (And.intro @TDLAT_2.th62.{u}
    @TDLAT_2.th63.{u})))) (And.intro (And.intro (And.intro @TDLAT_2.th75.{u} (And.intro
    @TDLAT_2.th82.{u} @TDLAT_2.th86.{u})) (And.intro @TDLAT_2.th88.{u} (And.intro @TDLAT_2.th94.{u}
    @TDLAT_2.th96.{u}))) (And.intro (And.intro @TDLAT_2.th101.{u} (And.intro @TDLAT_2.th102.{u}
    @TDLAT_2.th103.{u})) (And.intro @TDLAT_2.th105.{u} (And.intro @TDLAT_2.th109.{u}
    @TDLAT_2.th111.{u}))))))

/-- Conjunction of the 29 frontier theorems of TDLAT_3. -/
theorem article_TDLAT_3 : (((((type_of% @TDLAT_3.th1.{u}) ∧ ((type_of% @TDLAT_3.th4.{u}) ∧
    (type_of% @TDLAT_3.th5.{u}))) ∧ (((type_of% @TDLAT_3.th6.{u}) ∧ (type_of% @TDLAT_3.th10.{u})) ∧
    ((type_of% @TDLAT_3.th14.{u}) ∧ (type_of% @TDLAT_3.antiDiscrete_isAlmostDiscrete.{u})))) ∧
    (((type_of% @TDLAT_3.subSpace_of_discrete.{u}) ∧ ((type_of% @TDLAT_3.th20.{u}) ∧
    (type_of% @TDLAT_3.th24.{u}))) ∧ (((type_of% @TDLAT_3.th25.{u}) ∧ (type_of% @TDLAT_3.th26.{u}))
    ∧ ((type_of% @TDLAT_3.subSpace_of_almostDiscrete.{u}) ∧
    (type_of% @TDLAT_3.almostDiscrete_isExtremallyDisconnected.{u}))))) ∧
    ((((type_of% @TDLAT_3.th29.{u}) ∧ ((type_of% @TDLAT_3.th30.{u}) ∧ (type_of% @TDLAT_3.th31.{u})))
    ∧ (((type_of% @TDLAT_3.th35.{u}) ∧
    (type_of% @TDLAT_3.heredExtremallyDisconnected_isExtremallyDisconnected.{u})) ∧
    ((type_of% @TDLAT_3.openSubSpace_isExtremallyDisconnected.{u}) ∧
    (type_of% @TDLAT_3.subSpace_of_heredExtremallyDisconnected.{u})))) ∧
    ((((type_of% @TDLAT_3.th38.{u}) ∧ (type_of% @TDLAT_3.th46.{u})) ∧ ((type_of% @TDLAT_3.th47.{u})
    ∧ (type_of% @TDLAT_3.th48.{u}))) ∧ (((type_of% @TDLAT_3.th50.{u}) ∧
    (type_of% @TDLAT_3.th51.{u})) ∧ ((type_of% @TDLAT_3.th52.{u}) ∧
    (type_of% @TDLAT_3.th53.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TDLAT_3.th1.{u} (And.intro @TDLAT_3.th4.{u}
    @TDLAT_3.th5.{u})) (And.intro (And.intro @TDLAT_3.th6.{u} @TDLAT_3.th10.{u}) (And.intro
    @TDLAT_3.th14.{u} @TDLAT_3.antiDiscrete_isAlmostDiscrete.{u}))) (And.intro (And.intro
    @TDLAT_3.subSpace_of_discrete.{u} (And.intro @TDLAT_3.th20.{u} @TDLAT_3.th24.{u})) (And.intro
    (And.intro @TDLAT_3.th25.{u} @TDLAT_3.th26.{u}) (And.intro
    @TDLAT_3.subSpace_of_almostDiscrete.{u} @TDLAT_3.almostDiscrete_isExtremallyDisconnected.{u}))))
    (And.intro (And.intro (And.intro @TDLAT_3.th29.{u} (And.intro @TDLAT_3.th30.{u}
    @TDLAT_3.th31.{u})) (And.intro (And.intro @TDLAT_3.th35.{u}
    @TDLAT_3.heredExtremallyDisconnected_isExtremallyDisconnected.{u}) (And.intro
    @TDLAT_3.openSubSpace_isExtremallyDisconnected.{u}
    @TDLAT_3.subSpace_of_heredExtremallyDisconnected.{u}))) (And.intro (And.intro (And.intro
    @TDLAT_3.th38.{u} @TDLAT_3.th46.{u}) (And.intro @TDLAT_3.th47.{u} @TDLAT_3.th48.{u})) (And.intro
    (And.intro @TDLAT_3.th50.{u} @TDLAT_3.th51.{u}) (And.intro @TDLAT_3.th52.{u}
    @TDLAT_3.th53.{u})))))

/-- Conjunction of the 48 frontier theorems of TOPS_3. -/
theorem article_TOPS_3 : ((((((type_of% @TOPS_3.th8.{u}) ∧ ((type_of% @TOPS_3.th9.{u}) ∧
    (type_of% @TOPS_3.th10.{u}))) ∧ ((type_of% @TOPS_3.th14.{u}) ∧ ((type_of% @TOPS_3.th15.{u}) ∧
    (type_of% @TOPS_3.def2.{u})))) ∧ (((type_of% @TOPS_3.th16.{u}) ∧ ((type_of% @TOPS_3.th19.{u}) ∧
    (type_of% @TOPS_3.th21.{u}))) ∧ ((type_of% @TOPS_3.th22.{u}) ∧ ((type_of% @TOPS_3.th23.{u}) ∧
    (type_of% @TOPS_3.th25.{u}))))) ∧ ((((type_of% @TOPS_3.th27.{u}) ∧ ((type_of% @TOPS_3.th29.{u})
    ∧ (type_of% @TOPS_3.th30.{u}))) ∧ ((type_of% @TOPS_3.th31.{u}) ∧ ((type_of% @TOPS_3.th34.{u}) ∧
    (type_of% @TOPS_3.th37.{u})))) ∧ (((type_of% @TOPS_3.th41.{u}) ∧ ((type_of% @TOPS_3.th42.{u}) ∧
    (type_of% @TOPS_3.th43.{u}))) ∧ ((type_of% @TOPS_3.th46.{u}) ∧ ((type_of% @TOPS_3.th47.{u}) ∧
    (type_of% @TOPS_3.th48.{u})))))) ∧ (((((type_of% @TOPS_3.th49.{u}) ∧
    ((type_of% @TOPS_3.th50.{u}) ∧ (type_of% @TOPS_3.th51.{u}))) ∧ ((type_of% @TOPS_3.th52.{u}) ∧
    ((type_of% @TOPS_3.th53.{u}) ∧ (type_of% @TOPS_3.th55.{u})))) ∧ (((type_of% @TOPS_3.th58.{u}) ∧
    ((type_of% @TOPS_3.th63.{u}) ∧ (type_of% @TOPS_3.th64.{u}))) ∧ ((type_of% @TOPS_3.th67.{u}) ∧
    ((type_of% @TOPS_3.th70.{u}) ∧ (type_of% @TOPS_3.th71.{u}))))) ∧ ((((type_of% @TOPS_3.th74.{u})
    ∧ ((type_of% @TOPS_3.th75.{u}) ∧ (type_of% @TOPS_3.th76.{u}))) ∧ ((type_of% @TOPS_3.th77.{u}) ∧
    ((type_of% @TOPS_3.th78.{u}) ∧ (type_of% @TOPS_3.th79.{u})))) ∧ (((type_of% @TOPS_3.th80.{u}) ∧
    ((type_of% @TOPS_3.th81.{u}) ∧ (type_of% @TOPS_3.th82.{u}))) ∧ ((type_of% @TOPS_3.th83.{u}) ∧
    ((type_of% @TOPS_3.th84.{u}) ∧ (type_of% @TOPS_3.th85.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TOPS_3.th8.{u} (And.intro @TOPS_3.th9.{u}
    @TOPS_3.th10.{u})) (And.intro @TOPS_3.th14.{u} (And.intro @TOPS_3.th15.{u} @TOPS_3.def2.{u})))
    (And.intro (And.intro @TOPS_3.th16.{u} (And.intro @TOPS_3.th19.{u} @TOPS_3.th21.{u})) (And.intro
    @TOPS_3.th22.{u} (And.intro @TOPS_3.th23.{u} @TOPS_3.th25.{u})))) (And.intro (And.intro
    (And.intro @TOPS_3.th27.{u} (And.intro @TOPS_3.th29.{u} @TOPS_3.th30.{u})) (And.intro
    @TOPS_3.th31.{u} (And.intro @TOPS_3.th34.{u} @TOPS_3.th37.{u}))) (And.intro (And.intro
    @TOPS_3.th41.{u} (And.intro @TOPS_3.th42.{u} @TOPS_3.th43.{u})) (And.intro @TOPS_3.th46.{u}
    (And.intro @TOPS_3.th47.{u} @TOPS_3.th48.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @TOPS_3.th49.{u} (And.intro @TOPS_3.th50.{u} @TOPS_3.th51.{u})) (And.intro @TOPS_3.th52.{u}
    (And.intro @TOPS_3.th53.{u} @TOPS_3.th55.{u}))) (And.intro (And.intro @TOPS_3.th58.{u}
    (And.intro @TOPS_3.th63.{u} @TOPS_3.th64.{u})) (And.intro @TOPS_3.th67.{u} (And.intro
    @TOPS_3.th70.{u} @TOPS_3.th71.{u})))) (And.intro (And.intro (And.intro @TOPS_3.th74.{u}
    (And.intro @TOPS_3.th75.{u} @TOPS_3.th76.{u})) (And.intro @TOPS_3.th77.{u} (And.intro
    @TOPS_3.th78.{u} @TOPS_3.th79.{u}))) (And.intro (And.intro @TOPS_3.th80.{u} (And.intro
    @TOPS_3.th81.{u} @TOPS_3.th82.{u})) (And.intro @TOPS_3.th83.{u} (And.intro @TOPS_3.th84.{u}
    @TOPS_3.th85.{u}))))))

/-- Conjunction of the 14 frontier theorems of URYSOHN1. -/
theorem article_URYSOHN1 : ((((type_of% @URYSOHN1.dyadic_nonempty.{u}) ∧
    ((type_of% @URYSOHN1.DYADIC_nonempty.{u}) ∧ (type_of% @URYSOHN1.DOM_nonempty.{u}))) ∧
    (((type_of% @URYSOHN1.th2.{u}) ∧ (type_of% @URYSOHN1.th3.{u})) ∧ ((type_of% @URYSOHN1.th4.{u}) ∧
    (type_of% @URYSOHN1.th9.{u})))) ∧ (((type_of% @URYSOHN1.axis_unique.{u}) ∧
    ((type_of% @URYSOHN1.th10.{u}) ∧ (type_of% @URYSOHN1.th18.{u}))) ∧
    (((type_of% @URYSOHN1.th21.{u}) ∧ (type_of% @URYSOHN1.th22.{u})) ∧
    ((type_of% @URYSOHN1.th23.{u}) ∧ (type_of% @URYSOHN1.th24.{u}))))) :=
  (And.intro (And.intro (And.intro @URYSOHN1.dyadic_nonempty.{u} (And.intro
    @URYSOHN1.DYADIC_nonempty.{u} @URYSOHN1.DOM_nonempty.{u})) (And.intro (And.intro
    @URYSOHN1.th2.{u} @URYSOHN1.th3.{u}) (And.intro @URYSOHN1.th4.{u} @URYSOHN1.th9.{u})))
    (And.intro (And.intro @URYSOHN1.axis_unique.{u} (And.intro @URYSOHN1.th10.{u}
    @URYSOHN1.th18.{u})) (And.intro (And.intro @URYSOHN1.th21.{u} @URYSOHN1.th22.{u}) (And.intro
    @URYSOHN1.th23.{u} @URYSOHN1.th24.{u}))))

/-- Conjunction of the 10 frontier theorems of UNIALG_1. -/
theorem article_UNIALG_1 : ((((type_of% @UNIALG_1.UAStr_mk_nonempty.{u}) ∧
    (type_of% @UNIALG_1.def1.{u})) ∧ ((type_of% @UNIALG_1.def2.{u}) ∧ ((type_of% @UNIALG_1.def3.{u})
    ∧ (type_of% @UNIALG_1.UAStr_nonempty_exists.{u})))) ∧
    (((type_of% @UNIALG_1.charact_isHomogeneous.{u}) ∧
    (type_of% @UNIALG_1.charact_isQuasiTotal.{u})) ∧ ((type_of% @UNIALG_1.charact_isNonEmpty.{u}) ∧
    ((type_of% @UNIALG_1.def4_unique.{u}) ∧ (type_of% @UNIALG_1.charact_isFunctionYielding.{u})))))
    :=
  (And.intro (And.intro (And.intro @UNIALG_1.UAStr_mk_nonempty.{u} @UNIALG_1.def1.{u}) (And.intro
    @UNIALG_1.def2.{u} (And.intro @UNIALG_1.def3.{u} @UNIALG_1.UAStr_nonempty_exists.{u})))
    (And.intro (And.intro @UNIALG_1.charact_isHomogeneous.{u} @UNIALG_1.charact_isQuasiTotal.{u})
    (And.intro @UNIALG_1.charact_isNonEmpty.{u} (And.intro @UNIALG_1.def4_unique.{u}
    @UNIALG_1.charact_isFunctionYielding.{u}))))

/-- Conjunction of the 20 frontier theorems of UNIALG_2. -/
theorem article_UNIALG_2 : (((((type_of% @UNIALG_2.def1.{u}) ∧
    (type_of% @UNIALG_2.areSimilar_refl.{u})) ∧ ((type_of% @UNIALG_2.def2.{u}) ∧
    ((type_of% @UNIALG_2.Operations_isPFuncsDomHQN.{u}) ∧ (type_of% @UNIALG_2.def3.{u})))) ∧
    (((type_of% @UNIALG_2.def4.{u}) ∧ (type_of% @UNIALG_2.def5.{u})) ∧
    ((type_of% @UNIALG_2.def6_unique.{u}) ∧ ((type_of% @UNIALG_2.def7.{u}) ∧
    (type_of% @UNIALG_2.SubAlgebra_exists.{u}))))) ∧ ((((type_of% @UNIALG_2.th9.{u}) ∧
    (type_of% @UNIALG_2.def11.{u})) ∧ ((type_of% @UNIALG_2.withConstOp_exists.{u}) ∧
    ((type_of% @UNIALG_2.th16.{u}) ∧ (type_of% @UNIALG_2.th18.{u})))) ∧
    (((type_of% @UNIALG_2.th19.{u}) ∧ (type_of% @UNIALG_2.th20.{u})) ∧
    ((type_of% @UNIALG_2.def15.{u}) ∧ ((type_of% @UNIALG_2.def16.{u}) ∧
    (type_of% @UNIALG_2.UnSubAlLattice_isLattice.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @UNIALG_2.def1.{u} @UNIALG_2.areSimilar_refl.{u})
    (And.intro @UNIALG_2.def2.{u} (And.intro @UNIALG_2.Operations_isPFuncsDomHQN.{u}
    @UNIALG_2.def3.{u}))) (And.intro (And.intro @UNIALG_2.def4.{u} @UNIALG_2.def5.{u}) (And.intro
    @UNIALG_2.def6_unique.{u} (And.intro @UNIALG_2.def7.{u} @UNIALG_2.SubAlgebra_exists.{u}))))
    (And.intro (And.intro (And.intro @UNIALG_2.th9.{u} @UNIALG_2.def11.{u}) (And.intro
    @UNIALG_2.withConstOp_exists.{u} (And.intro @UNIALG_2.th16.{u} @UNIALG_2.th18.{u}))) (And.intro
    (And.intro @UNIALG_2.th19.{u} @UNIALG_2.th20.{u}) (And.intro @UNIALG_2.def15.{u} (And.intro
    @UNIALG_2.def16.{u} @UNIALG_2.UnSubAlLattice_isLattice.{u})))))

/-- Conjunction of the 24 frontier theorems of LANG1. -/
theorem article_LANG1 : (((((type_of% @LANG1.DTConstrStr_nonempty_exists.{u}) ∧
    ((type_of% @LANG1.GrammarStr_nonempty_exists.{u}) ∧ (type_of% @LANG1.th1.{u}))) ∧
    ((type_of% @LANG1.def4.{u}) ∧ ((type_of% @LANG1.th2.{u}) ∧ (type_of% @LANG1.def5.{u})))) ∧
    (((type_of% @LANG1.th8.{u}) ∧ ((type_of% @LANG1.def7.{u}) ∧
    (type_of% @LANG1.EmptyGrammar_nonempty.{u}))) ∧ ((type_of% @LANG1.def8.{u}) ∧
    ((type_of% @LANG1.def9.{u}) ∧ (type_of% @LANG1.IterGrammar_nonempty.{u}))))) ∧
    ((((type_of% @LANG1.TotalGrammar_nonempty.{u}) ∧ ((type_of% @LANG1.th11.{u}) ∧
    (type_of% @LANG1.th15.{u}))) ∧ ((type_of% @LANG1.th17.{u}) ∧ ((type_of% @LANG1.def11.{u}) ∧
    (type_of% @LANG1.def12.{u})))) ∧ (((type_of% @LANG1.efective_finite_GrammarStr_exists.{u}) ∧
    ((type_of% @LANG1.NonTerminals_nonempty_of_efective.{u}) ∧ (type_of% @LANG1.def13.{u}))) ∧
    ((type_of% @LANG1.th18.{u}) ∧ ((type_of% @LANG1.transClosure_isRelationOf.{u}) ∧
    (type_of% @LANG1.def14.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @LANG1.DTConstrStr_nonempty_exists.{u} (And.intro
    @LANG1.GrammarStr_nonempty_exists.{u} @LANG1.th1.{u})) (And.intro @LANG1.def4.{u} (And.intro
    @LANG1.th2.{u} @LANG1.def5.{u}))) (And.intro (And.intro @LANG1.th8.{u} (And.intro
    @LANG1.def7.{u} @LANG1.EmptyGrammar_nonempty.{u})) (And.intro @LANG1.def8.{u} (And.intro
    @LANG1.def9.{u} @LANG1.IterGrammar_nonempty.{u})))) (And.intro (And.intro (And.intro
    @LANG1.TotalGrammar_nonempty.{u} (And.intro @LANG1.th11.{u} @LANG1.th15.{u})) (And.intro
    @LANG1.th17.{u} (And.intro @LANG1.def11.{u} @LANG1.def12.{u}))) (And.intro (And.intro
    @LANG1.efective_finite_GrammarStr_exists.{u} (And.intro
    @LANG1.NonTerminals_nonempty_of_efective.{u} @LANG1.def13.{u})) (And.intro @LANG1.th18.{u}
    (And.intro @LANG1.transClosure_isRelationOf.{u} @LANG1.def14.{u})))))

/-- Conjunction of the 13 frontier theorems of DTCONSTR. -/
theorem article_DTCONSTR : ((((type_of% @DTCONSTR.th1.{u}) ∧
    ((type_of% @DTCONSTR.roots_isFinSequenceOf.{u}) ∧ (type_of% @DTCONSTR.th6.{u}))) ∧
    ((type_of% @DTCONSTR.th7.{u}) ∧ ((type_of% @DTCONSTR.sch_DTConstrStrEx.{u}) ∧
    (type_of% @DTCONSTR.sch_DTConstrStrUniq.{u})))) ∧ (((type_of% @DTCONSTR.sch_DTConstrUniqDef.{u})
    ∧ ((type_of% @DTCONSTR.PeanoNat_attrs.{u}) ∧ (type_of% @DTCONSTR.th11.{u}))) ∧
    (((type_of% @DTCONSTR.th12.{u}) ∧ (type_of% @DTCONSTR.th14.{u})) ∧
    ((type_of% @DTCONSTR.th16.{u}) ∧ (type_of% @DTCONSTR.th18.{u}))))) :=
  (And.intro (And.intro (And.intro @DTCONSTR.th1.{u} (And.intro @DTCONSTR.roots_isFinSequenceOf.{u}
    @DTCONSTR.th6.{u})) (And.intro @DTCONSTR.th7.{u} (And.intro @DTCONSTR.sch_DTConstrStrEx.{u}
    @DTCONSTR.sch_DTConstrStrUniq.{u}))) (And.intro (And.intro @DTCONSTR.sch_DTConstrUniqDef.{u}
    (And.intro @DTCONSTR.PeanoNat_attrs.{u} @DTCONSTR.th11.{u})) (And.intro (And.intro
    @DTCONSTR.th12.{u} @DTCONSTR.th14.{u}) (And.intro @DTCONSTR.th16.{u} @DTCONSTR.th18.{u}))))

/-- Conjunction of the 13 frontier theorems of PRALG_1. -/
theorem article_PRALG_1 : ((((type_of% @PRALG_1.th2.{u}) ∧ ((type_of% @PRALG_1.th3.{u}) ∧
    (type_of% @PRALG_1.th4.{u}))) ∧ ((type_of% @PRALG_1.th6.{u}) ∧ ((type_of% @PRALG_1.th7.{u}) ∧
    (type_of% @PRALG_1.nonempty_finSeq_exists.{u})))) ∧ (((type_of% @PRALG_1.th10.{u}) ∧
    ((type_of% @PRALG_1.Trivial_Algebra_signature.{u}) ∧
    (type_of% @PRALG_1.isUnivAlgYielding_exists.{u}))) ∧
    (((type_of% @PRALG_1.isOneSortedYielding_manySorted_exists.{u}) ∧
    (type_of% @PRALG_1.isEqualSignature_UnivAlgYielding_exists.{u})) ∧
    ((type_of% @PRALG_1.isEqualArity_ManySortedOperation_exists.{u}) ∧
    (type_of% @PRALG_1.ProdUnivAlg_isUniversalAlgebra.{u}))))) :=
  (And.intro (And.intro (And.intro @PRALG_1.th2.{u} (And.intro @PRALG_1.th3.{u} @PRALG_1.th4.{u}))
    (And.intro @PRALG_1.th6.{u} (And.intro @PRALG_1.th7.{u} @PRALG_1.nonempty_finSeq_exists.{u})))
    (And.intro (And.intro @PRALG_1.th10.{u} (And.intro @PRALG_1.Trivial_Algebra_signature.{u}
    @PRALG_1.isUnivAlgYielding_exists.{u})) (And.intro (And.intro
    @PRALG_1.isOneSortedYielding_manySorted_exists.{u}
    @PRALG_1.isEqualSignature_UnivAlgYielding_exists.{u}) (And.intro
    @PRALG_1.isEqualArity_ManySortedOperation_exists.{u}
    @PRALG_1.ProdUnivAlg_isUniversalAlgebra.{u}))))

/-- Conjunction of the 21 frontier theorems of YELLOW_0. -/
theorem article_YELLOW_0 : (((((type_of% @YELLOW_0.sch_RelStrEx.{u}) ∧
    (type_of% @YELLOW_0.def1.{u})) ∧ ((type_of% @YELLOW_0.def2.{u}) ∧ ((type_of% @YELLOW_0.th1.{u})
    ∧ (type_of% @YELLOW_0.th2.{u})))) ∧ (((type_of% @YELLOW_0.th3.{u}) ∧
    (type_of% @YELLOW_0.th13.{u})) ∧ ((type_of% @YELLOW_0.th14.{u}) ∧ ((type_of% @YELLOW_0.th26.{u})
    ∧ (type_of% @YELLOW_0.th27.{u}))))) ∧ ((((type_of% @YELLOW_0.th28.{u}) ∧
    (type_of% @YELLOW_0.th29.{u})) ∧ ((type_of% @YELLOW_0.th37.{u}) ∧ ((type_of% @YELLOW_0.th51.{u})
    ∧ (type_of% @YELLOW_0.th52.{u})))) ∧ (((type_of% @YELLOW_0.th58.{u}) ∧
    ((type_of% @YELLOW_0.infsInheriting_to_meetInheriting.{u}) ∧
    (type_of% @YELLOW_0.supsInheriting_to_joinInheriting.{u}))) ∧ ((type_of% @YELLOW_0.th67.{u}) ∧
    ((type_of% @YELLOW_0.th69.{u}) ∧ (type_of% @YELLOW_0.th70.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW_0.sch_RelStrEx.{u} @YELLOW_0.def1.{u})
    (And.intro @YELLOW_0.def2.{u} (And.intro @YELLOW_0.th1.{u} @YELLOW_0.th2.{u}))) (And.intro
    (And.intro @YELLOW_0.th3.{u} @YELLOW_0.th13.{u}) (And.intro @YELLOW_0.th14.{u} (And.intro
    @YELLOW_0.th26.{u} @YELLOW_0.th27.{u})))) (And.intro (And.intro (And.intro @YELLOW_0.th28.{u}
    @YELLOW_0.th29.{u}) (And.intro @YELLOW_0.th37.{u} (And.intro @YELLOW_0.th51.{u}
    @YELLOW_0.th52.{u}))) (And.intro (And.intro @YELLOW_0.th58.{u} (And.intro
    @YELLOW_0.infsInheriting_to_meetInheriting.{u} @YELLOW_0.supsInheriting_to_joinInheriting.{u}))
    (And.intro @YELLOW_0.th67.{u} (And.intro @YELLOW_0.th69.{u} @YELLOW_0.th70.{u})))))

/-- Conjunction of the 26 frontier theorems of CAT_5. -/
theorem article_CAT_5 : (((((type_of% @CAT_5.th1.{u}) ∧ ((type_of% @CAT_5.lm1.{u}) ∧
    (type_of% @CAT_5.tripleLike_category_exists.{u}))) ∧ ((type_of% @CAT_5.redef_fst11_object.{u}) ∧
    ((type_of% @CAT_5.redef_fst12_object.{u}) ∧ (type_of% @CAT_5.th8.{u})))) ∧
    (((type_of% @CAT_5.def5.{u}) ∧ ((type_of% @CAT_5.categorialSet_exists.{u}) ∧
    (type_of% @CAT_5.element_of_categorial.{u}))) ∧ (((type_of% @CAT_5.th10.{u}) ∧
    (type_of% @CAT_5.categorial_exists.{u})) ∧ ((type_of% @CAT_5.th12.{u}) ∧
    (type_of% @CAT_5.redef_fst11_category.{u}))))) ∧ ((((type_of% @CAT_5.redef_fst12_category.{u}) ∧
    ((type_of% @CAT_5.subcategory_categorial.{u}) ∧ (type_of% @CAT_5.th16.{u}))) ∧
    ((type_of% @CAT_5.redef_snd_functor.{u}) ∧ ((type_of% @CAT_5.full_categorial_exists.{u}) ∧
    (type_of% @CAT_5.th19.{u})))) ∧ (((type_of% @CAT_5.th22.{u}) ∧ ((type_of% @CAT_5.th25.{u}) ∧
    (type_of% @CAT_5.th26.{u}))) ∧ (((type_of% @CAT_5.sliceCat_unique.{u}) ∧
    (type_of% @CAT_5.cosliceCat_unique.{u})) ∧ ((type_of% @CAT_5.th33.{u}) ∧
    (type_of% @CAT_5.th34.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @CAT_5.th1.{u} (And.intro @CAT_5.lm1.{u}
    @CAT_5.tripleLike_category_exists.{u})) (And.intro @CAT_5.redef_fst11_object.{u} (And.intro
    @CAT_5.redef_fst12_object.{u} @CAT_5.th8.{u}))) (And.intro (And.intro @CAT_5.def5.{u} (And.intro
    @CAT_5.categorialSet_exists.{u} @CAT_5.element_of_categorial.{u})) (And.intro (And.intro
    @CAT_5.th10.{u} @CAT_5.categorial_exists.{u}) (And.intro @CAT_5.th12.{u}
    @CAT_5.redef_fst11_category.{u})))) (And.intro (And.intro (And.intro
    @CAT_5.redef_fst12_category.{u} (And.intro @CAT_5.subcategory_categorial.{u} @CAT_5.th16.{u}))
    (And.intro @CAT_5.redef_snd_functor.{u} (And.intro @CAT_5.full_categorial_exists.{u}
    @CAT_5.th19.{u}))) (And.intro (And.intro @CAT_5.th22.{u} (And.intro @CAT_5.th25.{u}
    @CAT_5.th26.{u})) (And.intro (And.intro @CAT_5.sliceCat_unique.{u} @CAT_5.cosliceCat_unique.{u})
    (And.intro @CAT_5.th33.{u} @CAT_5.th34.{u})))))

/-- Conjunction of the 17 frontier theorems of ALTCAT_1. -/
theorem article_ALTCAT_1 : (((((type_of% @ALTCAT_1.th5.{u}) ∧
    (type_of% @ALTCAT_1.sch_MSSLambda2D.{u})) ∧ ((type_of% @ALTCAT_1.sch_MSSLambda3D.{u}) ∧
    (type_of% @ALTCAT_1.th7.{u}))) ∧ (((type_of% @ALTCAT_1.th9.{u}) ∧ (type_of% @ALTCAT_1.th10.{u}))
    ∧ ((type_of% @ALTCAT_1.EnsCat_carrier.{u}) ∧ (type_of% @ALTCAT_1.pseudoFunctional_exists.{u}))))
    ∧ ((((type_of% @ALTCAT_1.quasi_semi_transitive_pseudo.{u}) ∧
    (type_of% @ALTCAT_1.units_pseudo_transitive_quasi_semi.{u})) ∧
    ((type_of% @ALTCAT_1.pseudoDiscrete_iff.{u}) ∧
    (type_of% @ALTCAT_1.oneElement_quasiDiscrete.{u}))) ∧
    (((type_of% @ALTCAT_1.quasiDiscrete_transitive.{u}) ∧
    (type_of% @ALTCAT_1.DiscrCat_pseudoDiscrete.{u})) ∧
    ((type_of% @ALTCAT_1.DiscrCat_associative.{u}) ∧ ((type_of% @ALTCAT_1.th23.{u}) ∧
    (type_of% @ALTCAT_1.DiscrCat_pseudoFunctional.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @ALTCAT_1.th5.{u} @ALTCAT_1.sch_MSSLambda2D.{u})
    (And.intro @ALTCAT_1.sch_MSSLambda3D.{u} @ALTCAT_1.th7.{u})) (And.intro (And.intro
    @ALTCAT_1.th9.{u} @ALTCAT_1.th10.{u}) (And.intro @ALTCAT_1.EnsCat_carrier.{u}
    @ALTCAT_1.pseudoFunctional_exists.{u}))) (And.intro (And.intro (And.intro
    @ALTCAT_1.quasi_semi_transitive_pseudo.{u} @ALTCAT_1.units_pseudo_transitive_quasi_semi.{u})
    (And.intro @ALTCAT_1.pseudoDiscrete_iff.{u} @ALTCAT_1.oneElement_quasiDiscrete.{u})) (And.intro
    (And.intro @ALTCAT_1.quasiDiscrete_transitive.{u} @ALTCAT_1.DiscrCat_pseudoDiscrete.{u})
    (And.intro @ALTCAT_1.DiscrCat_associative.{u} (And.intro @ALTCAT_1.th23.{u}
    @ALTCAT_1.DiscrCat_pseudoFunctional.{u})))))

/-- Conjunction of the 13 frontier theorems of ORDERS_3. -/
theorem article_ORDERS_3 : ((((type_of% @ORDERS_3.discrete_poset_exists.{u}) ∧
    ((type_of% @ORDERS_3.lm1.{u}) ∧ (type_of% @ORDERS_3.order_singleton.{u}))) ∧
    ((type_of% @ORDERS_3.reflexive_singleton_discrete.{u}) ∧ ((type_of% @ORDERS_3.th4.{u}) ∧
    (type_of% @ORDERS_3.th5.{u})))) ∧ (((type_of% @ORDERS_3.carr_singleton.{u}) ∧
    ((type_of% @ORDERS_3.sch_AltCatEx.{u}) ∧ (type_of% @ORDERS_3.sch_AltCatUniq.{u}))) ∧
    (((type_of% @ORDERS_3.POSAltCat_transitive.{u}) ∧
    (type_of% @ORDERS_3.POSAltCat_associative.{u})) ∧ ((type_of% @ORDERS_3.POSAltCat_withUnits.{u})
    ∧ (type_of% @ORDERS_3.posAltCat_hom_sub.{u}))))) :=
  (And.intro (And.intro (And.intro @ORDERS_3.discrete_poset_exists.{u} (And.intro @ORDERS_3.lm1.{u}
    @ORDERS_3.order_singleton.{u})) (And.intro @ORDERS_3.reflexive_singleton_discrete.{u} (And.intro
    @ORDERS_3.th4.{u} @ORDERS_3.th5.{u}))) (And.intro (And.intro @ORDERS_3.carr_singleton.{u}
    (And.intro @ORDERS_3.sch_AltCatEx.{u} @ORDERS_3.sch_AltCatUniq.{u})) (And.intro (And.intro
    @ORDERS_3.POSAltCat_transitive.{u} @ORDERS_3.POSAltCat_associative.{u}) (And.intro
    @ORDERS_3.POSAltCat_withUnits.{u} @ORDERS_3.posAltCat_hom_sub.{u}))))

/-- Conjunction of the 29 frontier theorems of YELLOW_1. -/
theorem article_YELLOW_1 : (((((type_of% @YELLOW_1.LattPOSet_withSuprema_withInfima.{u}) ∧
    ((type_of% @YELLOW_1.LattPOSet_isUpperBounded.{u}) ∧
    (type_of% @YELLOW_1.LattPOSet_isLowerBounded.{u}))) ∧
    (((type_of% @YELLOW_1.LattPOSet_isComplete.{u}) ∧ (type_of% @YELLOW_1.InclPoset_carrier.{u})) ∧
    ((type_of% @YELLOW_1.InclPoset_rel.{u}) ∧ (type_of% @YELLOW_1.th5.{u})))) ∧
    (((type_of% @YELLOW_1.th6.{u}) ∧ ((type_of% @YELLOW_1.th7.{u}) ∧ (type_of% @YELLOW_1.th10.{u})))
    ∧ (((type_of% @YELLOW_1.th15.{u}) ∧ (type_of% @YELLOW_1.th16.{u})) ∧
    ((type_of% @YELLOW_1.th18.{u}) ∧ (type_of% @YELLOW_1.th23.{u}))))) ∧
    ((((type_of% @YELLOW_1.lm2.{u}) ∧ ((type_of% @YELLOW_1.th24.{u}) ∧
    (type_of% @YELLOW_1.topInclPoset_complete_nonTrivial.{u}))) ∧ (((type_of% @YELLOW_1.th25.{u}) ∧
    (type_of% @YELLOW_1.isRelStrYielding_manySorted_exists.{u})) ∧
    ((type_of% @YELLOW_1.product_uniq.{u}) ∧ (type_of% @YELLOW_1.lm5.{u})))) ∧
    ((((type_of% @YELLOW_1.powerRelStr_reflexive.{u}) ∧
    (type_of% @YELLOW_1.powerRelStr_empty_trivial.{u})) ∧
    ((type_of% @YELLOW_1.powerRelStr_empty_props.{u}) ∧
    (type_of% @YELLOW_1.powerRelStr_transitive.{u}))) ∧
    (((type_of% @YELLOW_1.powerRelStr_antisymmetric.{u}) ∧
    (type_of% @YELLOW_1.powerRelStr_withInfima.{u})) ∧
    ((type_of% @YELLOW_1.powerRelStr_withSuprema.{u}) ∧ (type_of% @YELLOW_1.MonMaps_uniq.{u}))))))
    :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW_1.LattPOSet_withSuprema_withInfima.{u}
    (And.intro @YELLOW_1.LattPOSet_isUpperBounded.{u} @YELLOW_1.LattPOSet_isLowerBounded.{u}))
    (And.intro (And.intro @YELLOW_1.LattPOSet_isComplete.{u} @YELLOW_1.InclPoset_carrier.{u})
    (And.intro @YELLOW_1.InclPoset_rel.{u} @YELLOW_1.th5.{u}))) (And.intro (And.intro
    @YELLOW_1.th6.{u} (And.intro @YELLOW_1.th7.{u} @YELLOW_1.th10.{u})) (And.intro (And.intro
    @YELLOW_1.th15.{u} @YELLOW_1.th16.{u}) (And.intro @YELLOW_1.th18.{u} @YELLOW_1.th23.{u}))))
    (And.intro (And.intro (And.intro @YELLOW_1.lm2.{u} (And.intro @YELLOW_1.th24.{u}
    @YELLOW_1.topInclPoset_complete_nonTrivial.{u})) (And.intro (And.intro @YELLOW_1.th25.{u}
    @YELLOW_1.isRelStrYielding_manySorted_exists.{u}) (And.intro @YELLOW_1.product_uniq.{u}
    @YELLOW_1.lm5.{u}))) (And.intro (And.intro (And.intro @YELLOW_1.powerRelStr_reflexive.{u}
    @YELLOW_1.powerRelStr_empty_trivial.{u}) (And.intro @YELLOW_1.powerRelStr_empty_props.{u}
    @YELLOW_1.powerRelStr_transitive.{u})) (And.intro (And.intro
    @YELLOW_1.powerRelStr_antisymmetric.{u} @YELLOW_1.powerRelStr_withInfima.{u}) (And.intro
    @YELLOW_1.powerRelStr_withSuprema.{u} @YELLOW_1.MonMaps_uniq.{u})))))

/-- Conjunction of the 41 frontier theorems of WAYBEL_0. -/
theorem article_WAYBEL_0 : ((((((type_of% @WAYBEL_0.empty_isDirected_isFiltered.{u}) ∧
    (type_of% @WAYBEL_0.th4.{u})) ∧ ((type_of% @WAYBEL_0.carrier_directed_of_upperBounded.{u}) ∧
    ((type_of% @WAYBEL_0.carrier_filtered_of_withInfima.{u}) ∧
    (type_of% @WAYBEL_0.carrier_filtered_of_lowerBounded.{u})))) ∧
    (((type_of% @WAYBEL_0.infsInheriting_to_filtered.{u}) ∧
    (type_of% @WAYBEL_0.supsInheriting_to_directed.{u})) ∧ ((type_of% @WAYBEL_0.th6.{u}) ∧
    ((type_of% @WAYBEL_0.th9.{u}) ∧ (type_of% @WAYBEL_0.antitone_to_eventuallyFiltered.{u}))))) ∧
    ((((type_of% @WAYBEL_0.th13.{u}) ∧ (type_of% @WAYBEL_0.th14.{u})) ∧
    ((type_of% @WAYBEL_0.th15.{u}) ∧ ((type_of% @WAYBEL_0.th20.{u}) ∧
    (type_of% @WAYBEL_0.th22.{u})))) ∧ (((type_of% @WAYBEL_0.th23.{u}) ∧
    (type_of% @WAYBEL_0.th25.{u})) ∧ ((type_of% @WAYBEL_0.th28.{u}) ∧ ((type_of% @WAYBEL_0.th44.{u})
    ∧ (type_of% @WAYBEL_0.th45.{u})))))) ∧ (((((type_of% @WAYBEL_0.th46.{u}) ∧
    (type_of% @WAYBEL_0.th47.{u})) ∧ ((type_of% @WAYBEL_0.th49.{u}) ∧
    ((type_of% @WAYBEL_0.fininfs_nonempty_of_upperBounded.{u}) ∧ (type_of% @WAYBEL_0.th61.{u})))) ∧
    (((type_of% @WAYBEL_0.th62.{u}) ∧ (type_of% @WAYBEL_0.trivial_isConnected.{u})) ∧
    ((type_of% @WAYBEL_0.dual_isConnected.{u}) ∧ ((type_of% @WAYBEL_0.th63.{u}) ∧
    (type_of% @WAYBEL_0.th64.{u}))))) ∧ ((((type_of% @WAYBEL_0.th65.{u}) ∧
    (type_of% @WAYBEL_0.infsPreserving_implies.{u})) ∧
    ((type_of% @WAYBEL_0.supsPreserving_implies.{u}) ∧ ((type_of% @WAYBEL_0.th70.{u}) ∧
    (type_of% @WAYBEL_0.th73.{u})))) ∧ (((type_of% @WAYBEL_0.th74.{u}) ∧
    ((type_of% @WAYBEL_0.upComplete_isUpperBounded.{u}) ∧
    (type_of% @WAYBEL_0.meetComplete_isLowerBounded.{u}))) ∧
    ((type_of% @WAYBEL_0.meetComplete_withInfima.{u}) ∧
    ((type_of% @WAYBEL_0.meetComplete_upperBounded_withSuprema.{u}) ∧
    (type_of% @WAYBEL_0.complete_LATTICE_exists.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @WAYBEL_0.empty_isDirected_isFiltered.{u}
    @WAYBEL_0.th4.{u}) (And.intro @WAYBEL_0.carrier_directed_of_upperBounded.{u} (And.intro
    @WAYBEL_0.carrier_filtered_of_withInfima.{u} @WAYBEL_0.carrier_filtered_of_lowerBounded.{u})))
    (And.intro (And.intro @WAYBEL_0.infsInheriting_to_filtered.{u}
    @WAYBEL_0.supsInheriting_to_directed.{u}) (And.intro @WAYBEL_0.th6.{u} (And.intro
    @WAYBEL_0.th9.{u} @WAYBEL_0.antitone_to_eventuallyFiltered.{u})))) (And.intro (And.intro
    (And.intro @WAYBEL_0.th13.{u} @WAYBEL_0.th14.{u}) (And.intro @WAYBEL_0.th15.{u} (And.intro
    @WAYBEL_0.th20.{u} @WAYBEL_0.th22.{u}))) (And.intro (And.intro @WAYBEL_0.th23.{u}
    @WAYBEL_0.th25.{u}) (And.intro @WAYBEL_0.th28.{u} (And.intro @WAYBEL_0.th44.{u}
    @WAYBEL_0.th45.{u}))))) (And.intro (And.intro (And.intro (And.intro @WAYBEL_0.th46.{u}
    @WAYBEL_0.th47.{u}) (And.intro @WAYBEL_0.th49.{u} (And.intro
    @WAYBEL_0.fininfs_nonempty_of_upperBounded.{u} @WAYBEL_0.th61.{u}))) (And.intro (And.intro
    @WAYBEL_0.th62.{u} @WAYBEL_0.trivial_isConnected.{u}) (And.intro @WAYBEL_0.dual_isConnected.{u}
    (And.intro @WAYBEL_0.th63.{u} @WAYBEL_0.th64.{u})))) (And.intro (And.intro (And.intro
    @WAYBEL_0.th65.{u} @WAYBEL_0.infsPreserving_implies.{u}) (And.intro
    @WAYBEL_0.supsPreserving_implies.{u} (And.intro @WAYBEL_0.th70.{u} @WAYBEL_0.th73.{u})))
    (And.intro (And.intro @WAYBEL_0.th74.{u} (And.intro @WAYBEL_0.upComplete_isUpperBounded.{u}
    @WAYBEL_0.meetComplete_isLowerBounded.{u})) (And.intro @WAYBEL_0.meetComplete_withInfima.{u}
    (And.intro @WAYBEL_0.meetComplete_upperBounded_withSuprema.{u}
    @WAYBEL_0.complete_LATTICE_exists.{u}))))))

/-- Conjunction of the 18 frontier theorems of QUANTAL1. -/
theorem article_QUANTAL1 : (((((type_of% @QUANTAL1.sch_DenestFraenkel.{u}) ∧
    (type_of% @QUANTAL1.sch_EmptyFraenkel.{u})) ∧ ((type_of% @QUANTAL1.th1.{u}) ∧
    (type_of% @QUANTAL1.th2.{u}))) ∧ (((type_of% @QUANTAL1.th3.{u}) ∧ (type_of% @QUANTAL1.th7.{u}))
    ∧ ((type_of% @QUANTAL1.th14.{u}) ∧ ((type_of% @QUANTAL1.th17.{u}) ∧
    (type_of% @QUANTAL1.th18.{u}))))) ∧ ((((type_of% @QUANTAL1.th20.{u}) ∧
    (type_of% @QUANTAL1.th21.{u})) ∧ ((type_of% @QUANTAL1.def24.{u}) ∧
    (type_of% @QUANTAL1.th26.{u}))) ∧ (((type_of% @QUANTAL1.th29.{u}) ∧
    (type_of% @QUANTAL1.th30.{u})) ∧ ((type_of% @QUANTAL1.th31.{u}) ∧ ((type_of% @QUANTAL1.th33.{u})
    ∧ (type_of% @QUANTAL1.th34.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @QUANTAL1.sch_DenestFraenkel.{u}
    @QUANTAL1.sch_EmptyFraenkel.{u}) (And.intro @QUANTAL1.th1.{u} @QUANTAL1.th2.{u})) (And.intro
    (And.intro @QUANTAL1.th3.{u} @QUANTAL1.th7.{u}) (And.intro @QUANTAL1.th14.{u} (And.intro
    @QUANTAL1.th17.{u} @QUANTAL1.th18.{u})))) (And.intro (And.intro (And.intro @QUANTAL1.th20.{u}
    @QUANTAL1.th21.{u}) (And.intro @QUANTAL1.def24.{u} @QUANTAL1.th26.{u})) (And.intro (And.intro
    @QUANTAL1.th29.{u} @QUANTAL1.th30.{u}) (And.intro @QUANTAL1.th31.{u} (And.intro
    @QUANTAL1.th33.{u} @QUANTAL1.th34.{u})))))

/-- Conjunction of the 10 frontier theorems of YELLOW_2. -/
theorem article_YELLOW_2 : ((((type_of% @YELLOW_2.th2.{u}) ∧ (type_of% @YELLOW_2.th8.{u})) ∧
    ((type_of% @YELLOW_2.th17.{u}) ∧
    ((type_of% @YELLOW_2.upComplete_meetComplete_upperBounded_isComplete.{u}) ∧
    (type_of% @YELLOW_2.th37.{u})))) ∧ (((type_of% @YELLOW_2.th39.{u}) ∧
    (type_of% @YELLOW_2.th42.{u})) ∧ ((type_of% @YELLOW_2.InclPoset_Ids_withInfima.{u}) ∧
    ((type_of% @YELLOW_2.InclPoset_Ids_withSuprema.{u}) ∧ (type_of% @YELLOW_2.th54.{u}))))) :=
  (And.intro (And.intro (And.intro @YELLOW_2.th2.{u} @YELLOW_2.th8.{u}) (And.intro
    @YELLOW_2.th17.{u} (And.intro @YELLOW_2.upComplete_meetComplete_upperBounded_isComplete.{u}
    @YELLOW_2.th37.{u}))) (And.intro (And.intro @YELLOW_2.th39.{u} @YELLOW_2.th42.{u}) (And.intro
    @YELLOW_2.InclPoset_Ids_withInfima.{u} (And.intro @YELLOW_2.InclPoset_Ids_withSuprema.{u}
    @YELLOW_2.th54.{u}))))

/-- Conjunction of the 13 frontier theorems of WAYBEL_1. -/
theorem article_WAYBEL_1 : ((((type_of% @WAYBEL_1.def2.{u}) ∧
    ((type_of% @WAYBEL_1.areIsomorphic_refl.{u}) ∧ (type_of% @WAYBEL_1.th34.{u}))) ∧
    ((type_of% @WAYBEL_1.th35.{u}) ∧ ((type_of% @WAYBEL_1.th37.{u}) ∧
    (type_of% @WAYBEL_1.th40.{u})))) ∧ (((type_of% @WAYBEL_1.th58.{u}) ∧
    ((type_of% @WAYBEL_1.th71.{u}) ∧ (type_of% @WAYBEL_1.th73.{u}))) ∧
    (((type_of% @WAYBEL_1.th76.{u}) ∧ (type_of% @WAYBEL_1.th77.{u})) ∧
    ((type_of% @WAYBEL_1.th79.{u}) ∧ (type_of% @WAYBEL_1.th85.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL_1.def2.{u} (And.intro @WAYBEL_1.areIsomorphic_refl.{u}
    @WAYBEL_1.th34.{u})) (And.intro @WAYBEL_1.th35.{u} (And.intro @WAYBEL_1.th37.{u}
    @WAYBEL_1.th40.{u}))) (And.intro (And.intro @WAYBEL_1.th58.{u} (And.intro @WAYBEL_1.th71.{u}
    @WAYBEL_1.th73.{u})) (And.intro (And.intro @WAYBEL_1.th76.{u} @WAYBEL_1.th77.{u}) (And.intro
    @WAYBEL_1.th79.{u} @WAYBEL_1.th85.{u}))))

/-- Conjunction of the 43 frontier theorems of YELLOW_3. -/
theorem article_YELLOW_3 : ((((((type_of% @YELLOW_3.sch_FraenkelA2.{u}) ∧
    (type_of% @YELLOW_3.downarrow_empty.{u})) ∧ ((type_of% @YELLOW_3.th1.{u}) ∧
    ((type_of% @YELLOW_3.lm1.{u}) ∧ (type_of% @YELLOW_3.th2.{u})))) ∧ (((type_of% @YELLOW_3.th3.{u})
    ∧ (type_of% @YELLOW_3.th4.{u})) ∧ ((type_of% @YELLOW_3.th5.{u}) ∧ ((type_of% @YELLOW_3.th6.{u})
    ∧ (type_of% @YELLOW_3.th7.{u}))))) ∧ ((((type_of% @YELLOW_3.th8.{u}) ∧
    (type_of% @YELLOW_3.th9.{u})) ∧ ((type_of% @YELLOW_3.relProd_isRelation.{u}) ∧
    ((type_of% @YELLOW_3.th10.{u}) ∧ (type_of% @YELLOW_3.th12.{u})))) ∧
    (((type_of% @YELLOW_3.th13.{u}) ∧ ((type_of% @YELLOW_3.th14.{u}) ∧
    (type_of% @YELLOW_3.th15.{u}))) ∧ ((type_of% @YELLOW_3.th16.{u}) ∧
    ((type_of% @YELLOW_3.th17.{u}) ∧ (type_of% @YELLOW_3.th18.{u})))))) ∧
    (((((type_of% @YELLOW_3.th19.{u}) ∧ (type_of% @YELLOW_3.th20.{u})) ∧
    ((type_of% @YELLOW_3.prod_filtered.{u}) ∧ ((type_of% @YELLOW_3.th23.{u}) ∧
    (type_of% @YELLOW_3.th24.{u})))) ∧ (((type_of% @YELLOW_3.prod_upper.{u}) ∧
    ((type_of% @YELLOW_3.th25.{u}) ∧ (type_of% @YELLOW_3.th26.{u}))) ∧
    ((type_of% @YELLOW_3.prod_lower.{u}) ∧ ((type_of% @YELLOW_3.th27.{u}) ∧
    (type_of% @YELLOW_3.th28.{u}))))) ∧ ((((type_of% @YELLOW_3.nonvoid_nonempty.{u}) ∧
    (type_of% @YELLOW_3.nonempty_reflexive_nonvoid.{u})) ∧ ((type_of% @YELLOW_3.th35.{u}) ∧
    ((type_of% @YELLOW_3.th36.{u}) ∧ (type_of% @YELLOW_3.th40.{u})))) ∧
    (((type_of% @YELLOW_3.th43.{u}) ∧ ((type_of% @YELLOW_3.th44.{u}) ∧
    (type_of% @YELLOW_3.th45.{u}))) ∧ ((type_of% @YELLOW_3.th48.{u}) ∧
    ((type_of% @YELLOW_3.th49.{u}) ∧ (type_of% @YELLOW_3.sch_Kappa2DS.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @YELLOW_3.sch_FraenkelA2.{u}
    @YELLOW_3.downarrow_empty.{u}) (And.intro @YELLOW_3.th1.{u} (And.intro @YELLOW_3.lm1.{u}
    @YELLOW_3.th2.{u}))) (And.intro (And.intro @YELLOW_3.th3.{u} @YELLOW_3.th4.{u}) (And.intro
    @YELLOW_3.th5.{u} (And.intro @YELLOW_3.th6.{u} @YELLOW_3.th7.{u})))) (And.intro (And.intro
    (And.intro @YELLOW_3.th8.{u} @YELLOW_3.th9.{u}) (And.intro @YELLOW_3.relProd_isRelation.{u}
    (And.intro @YELLOW_3.th10.{u} @YELLOW_3.th12.{u}))) (And.intro (And.intro @YELLOW_3.th13.{u}
    (And.intro @YELLOW_3.th14.{u} @YELLOW_3.th15.{u})) (And.intro @YELLOW_3.th16.{u} (And.intro
    @YELLOW_3.th17.{u} @YELLOW_3.th18.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @YELLOW_3.th19.{u} @YELLOW_3.th20.{u}) (And.intro @YELLOW_3.prod_filtered.{u} (And.intro
    @YELLOW_3.th23.{u} @YELLOW_3.th24.{u}))) (And.intro (And.intro @YELLOW_3.prod_upper.{u}
    (And.intro @YELLOW_3.th25.{u} @YELLOW_3.th26.{u})) (And.intro @YELLOW_3.prod_lower.{u}
    (And.intro @YELLOW_3.th27.{u} @YELLOW_3.th28.{u})))) (And.intro (And.intro (And.intro
    @YELLOW_3.nonvoid_nonempty.{u} @YELLOW_3.nonempty_reflexive_nonvoid.{u}) (And.intro
    @YELLOW_3.th35.{u} (And.intro @YELLOW_3.th36.{u} @YELLOW_3.th40.{u}))) (And.intro (And.intro
    @YELLOW_3.th43.{u} (And.intro @YELLOW_3.th44.{u} @YELLOW_3.th45.{u})) (And.intro
    @YELLOW_3.th48.{u} (And.intro @YELLOW_3.th49.{u} @YELLOW_3.sch_Kappa2DS.{u}))))))

/-- Conjunction of the 52 frontier theorems of YELLOW_4. -/
theorem article_YELLOW_4 : ((((((type_of% @YELLOW_4.th1.{u}) ∧ ((type_of% @YELLOW_4.th2.{u}) ∧
    (type_of% @YELLOW_4.isFinerThan_refl.{u}))) ∧ ((type_of% @YELLOW_4.isCoarserThan_refl.{u}) ∧
    ((type_of% @YELLOW_4.th3.{u}) ∧ (type_of% @YELLOW_4.th4.{u})))) ∧ (((type_of% @YELLOW_4.th5.{u})
    ∧ ((type_of% @YELLOW_4.th6.{u}) ∧ (type_of% @YELLOW_4.th7.{u}))) ∧
    (((type_of% @YELLOW_4.th8.{u}) ∧ (type_of% @YELLOW_4.th9.{u})) ∧ ((type_of% @YELLOW_4.th12.{u})
    ∧ (type_of% @YELLOW_4.th13.{u}))))) ∧ ((((type_of% @YELLOW_4.th14.{u}) ∧
    ((type_of% @YELLOW_4.subsetJoin_filtered.{u}) ∧ (type_of% @YELLOW_4.subsetJoin_upper.{u}))) ∧
    ((type_of% @YELLOW_4.th15.{u}) ∧ ((type_of% @YELLOW_4.th16.{u}) ∧
    (type_of% @YELLOW_4.th17.{u})))) ∧ (((type_of% @YELLOW_4.th18.{u}) ∧
    ((type_of% @YELLOW_4.th19.{u}) ∧ (type_of% @YELLOW_4.th20.{u}))) ∧
    (((type_of% @YELLOW_4.th22.{u}) ∧ (type_of% @YELLOW_4.th23.{u})) ∧
    ((type_of% @YELLOW_4.th24.{u}) ∧ (type_of% @YELLOW_4.th26.{u})))))) ∧
    (((((type_of% @YELLOW_4.th28.{u}) ∧ ((type_of% @YELLOW_4.th30.{u}) ∧
    (type_of% @YELLOW_4.th31.{u}))) ∧ ((type_of% @YELLOW_4.th33.{u}) ∧
    ((type_of% @YELLOW_4.th35.{u}) ∧ (type_of% @YELLOW_4.th36.{u})))) ∧
    (((type_of% @YELLOW_4.th39.{u}) ∧ ((type_of% @YELLOW_4.th40.{u}) ∧
    (type_of% @YELLOW_4.th41.{u}))) ∧ (((type_of% @YELLOW_4.subsetMeet_filtered.{u}) ∧
    (type_of% @YELLOW_4.subsetMeet_lower.{u})) ∧ ((type_of% @YELLOW_4.th43.{u}) ∧
    (type_of% @YELLOW_4.th44.{u}))))) ∧ ((((type_of% @YELLOW_4.th45.{u}) ∧
    ((type_of% @YELLOW_4.th46.{u}) ∧ (type_of% @YELLOW_4.th47.{u}))) ∧
    ((type_of% @YELLOW_4.th51.{u}) ∧ ((type_of% @YELLOW_4.th52.{u}) ∧
    (type_of% @YELLOW_4.th53.{u})))) ∧ (((type_of% @YELLOW_4.th56.{u}) ∧
    ((type_of% @YELLOW_4.th57.{u}) ∧ (type_of% @YELLOW_4.th58.{u}))) ∧
    (((type_of% @YELLOW_4.th59.{u}) ∧ (type_of% @YELLOW_4.th60.{u})) ∧
    ((type_of% @YELLOW_4.th62.{u}) ∧ (type_of% @YELLOW_4.th64.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @YELLOW_4.th1.{u} (And.intro
    @YELLOW_4.th2.{u} @YELLOW_4.isFinerThan_refl.{u})) (And.intro @YELLOW_4.isCoarserThan_refl.{u}
    (And.intro @YELLOW_4.th3.{u} @YELLOW_4.th4.{u}))) (And.intro (And.intro @YELLOW_4.th5.{u}
    (And.intro @YELLOW_4.th6.{u} @YELLOW_4.th7.{u})) (And.intro (And.intro @YELLOW_4.th8.{u}
    @YELLOW_4.th9.{u}) (And.intro @YELLOW_4.th12.{u} @YELLOW_4.th13.{u})))) (And.intro (And.intro
    (And.intro @YELLOW_4.th14.{u} (And.intro @YELLOW_4.subsetJoin_filtered.{u}
    @YELLOW_4.subsetJoin_upper.{u})) (And.intro @YELLOW_4.th15.{u} (And.intro @YELLOW_4.th16.{u}
    @YELLOW_4.th17.{u}))) (And.intro (And.intro @YELLOW_4.th18.{u} (And.intro @YELLOW_4.th19.{u}
    @YELLOW_4.th20.{u})) (And.intro (And.intro @YELLOW_4.th22.{u} @YELLOW_4.th23.{u}) (And.intro
    @YELLOW_4.th24.{u} @YELLOW_4.th26.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @YELLOW_4.th28.{u} (And.intro @YELLOW_4.th30.{u} @YELLOW_4.th31.{u})) (And.intro
    @YELLOW_4.th33.{u} (And.intro @YELLOW_4.th35.{u} @YELLOW_4.th36.{u}))) (And.intro (And.intro
    @YELLOW_4.th39.{u} (And.intro @YELLOW_4.th40.{u} @YELLOW_4.th41.{u})) (And.intro (And.intro
    @YELLOW_4.subsetMeet_filtered.{u} @YELLOW_4.subsetMeet_lower.{u}) (And.intro @YELLOW_4.th43.{u}
    @YELLOW_4.th44.{u})))) (And.intro (And.intro (And.intro @YELLOW_4.th45.{u} (And.intro
    @YELLOW_4.th46.{u} @YELLOW_4.th47.{u})) (And.intro @YELLOW_4.th51.{u} (And.intro
    @YELLOW_4.th52.{u} @YELLOW_4.th53.{u}))) (And.intro (And.intro @YELLOW_4.th56.{u} (And.intro
    @YELLOW_4.th57.{u} @YELLOW_4.th58.{u})) (And.intro (And.intro @YELLOW_4.th59.{u}
    @YELLOW_4.th60.{u}) (And.intro @YELLOW_4.th62.{u} @YELLOW_4.th64.{u}))))))

/-- Conjunction of the 71 frontier theorems of TMAP_1. -/
theorem article_TMAP_1 : (((((((type_of% @TMAP_1.th4.{u}) ∧ (type_of% @TMAP_1.th6.{u})) ∧
    ((type_of% @TMAP_1.th7.{u}) ∧ (type_of% @TMAP_1.th8.{u}))) ∧ (((type_of% @TMAP_1.th9.{u}) ∧
    (type_of% @TMAP_1.th10.{u})) ∧ ((type_of% @TMAP_1.th11.{u}) ∧ (type_of% @TMAP_1.th12.{u})))) ∧
    ((((type_of% @TMAP_1.th13.{u}) ∧ (type_of% @TMAP_1.th17.{u})) ∧ ((type_of% @TMAP_1.th18.{u}) ∧
    (type_of% @TMAP_1.th19.{u}))) ∧ (((type_of% @TMAP_1.th24.{u}) ∧ (type_of% @TMAP_1.th25.{u})) ∧
    ((type_of% @TMAP_1.th27.{u}) ∧ ((type_of% @TMAP_1.th29.{u}) ∧ (type_of% @TMAP_1.th30.{u})))))) ∧
    (((((type_of% @TMAP_1.th31.{u}) ∧ (type_of% @TMAP_1.th33.{u})) ∧ ((type_of% @TMAP_1.th35.{u}) ∧
    (type_of% @TMAP_1.th37.{u}))) ∧ (((type_of% @TMAP_1.th40.{u}) ∧ (type_of% @TMAP_1.th41.{u})) ∧
    ((type_of% @TMAP_1.th42.{u}) ∧ ((type_of% @TMAP_1.th48.{u}) ∧ (type_of% @TMAP_1.th50.{u}))))) ∧
    ((((type_of% @TMAP_1.th51.{u}) ∧ (type_of% @TMAP_1.th52.{u})) ∧ ((type_of% @TMAP_1.th64.{u}) ∧
    (type_of% @TMAP_1.th65.{u}))) ∧ (((type_of% @TMAP_1.th66.{u}) ∧ (type_of% @TMAP_1.th68.{u})) ∧
    ((type_of% @TMAP_1.th69.{u}) ∧ ((type_of% @TMAP_1.th73.{u}) ∧ (type_of% @TMAP_1.th75.{u})))))))
    ∧ ((((((type_of% @TMAP_1.th76.{u}) ∧ (type_of% @TMAP_1.th79.{u})) ∧ ((type_of% @TMAP_1.th80.{u})
    ∧ (type_of% @TMAP_1.th81.{u}))) ∧ (((type_of% @TMAP_1.th83.{u}) ∧ (type_of% @TMAP_1.th85.{u})) ∧
    ((type_of% @TMAP_1.th86.{u}) ∧ ((type_of% @TMAP_1.th89.{u}) ∧ (type_of% @TMAP_1.th90.{u}))))) ∧
    ((((type_of% @TMAP_1.modifiedTop_nonempty.{u}) ∧ (type_of% @TMAP_1.th93.{u})) ∧
    ((type_of% @TMAP_1.th102.{u}) ∧ (type_of% @TMAP_1.th103.{u}))) ∧ (((type_of% @TMAP_1.th104.{u})
    ∧ (type_of% @TMAP_1.th105.{u})) ∧ ((type_of% @TMAP_1.th106.{u}) ∧ ((type_of% @TMAP_1.th107.{u})
    ∧ (type_of% @TMAP_1.th113.{u})))))) ∧ (((((type_of% @TMAP_1.th115.{u}) ∧
    (type_of% @TMAP_1.th116.{u})) ∧ ((type_of% @TMAP_1.th118.{u}) ∧ (type_of% @TMAP_1.th119.{u}))) ∧
    (((type_of% @TMAP_1.th121.{u}) ∧ (type_of% @TMAP_1.th122.{u})) ∧ ((type_of% @TMAP_1.th125.{u}) ∧
    ((type_of% @TMAP_1.th127.{u}) ∧ (type_of% @TMAP_1.th129.{u}))))) ∧
    ((((type_of% @TMAP_1.th130.{u}) ∧ (type_of% @TMAP_1.th131.{u})) ∧ ((type_of% @TMAP_1.th134.{u})
    ∧ (type_of% @TMAP_1.th135.{u}))) ∧ (((type_of% @TMAP_1.th136.{u}) ∧
    (type_of% @TMAP_1.th137.{u})) ∧ ((type_of% @TMAP_1.th138.{u}) ∧ ((type_of% @TMAP_1.th140.{u}) ∧
    (type_of% @TMAP_1.th141.{u})))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro @TMAP_1.th4.{u} @TMAP_1.th6.{u})
    (And.intro @TMAP_1.th7.{u} @TMAP_1.th8.{u})) (And.intro (And.intro @TMAP_1.th9.{u}
    @TMAP_1.th10.{u}) (And.intro @TMAP_1.th11.{u} @TMAP_1.th12.{u}))) (And.intro (And.intro
    (And.intro @TMAP_1.th13.{u} @TMAP_1.th17.{u}) (And.intro @TMAP_1.th18.{u} @TMAP_1.th19.{u}))
    (And.intro (And.intro @TMAP_1.th24.{u} @TMAP_1.th25.{u}) (And.intro @TMAP_1.th27.{u} (And.intro
    @TMAP_1.th29.{u} @TMAP_1.th30.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @TMAP_1.th31.{u} @TMAP_1.th33.{u}) (And.intro @TMAP_1.th35.{u} @TMAP_1.th37.{u})) (And.intro
    (And.intro @TMAP_1.th40.{u} @TMAP_1.th41.{u}) (And.intro @TMAP_1.th42.{u} (And.intro
    @TMAP_1.th48.{u} @TMAP_1.th50.{u})))) (And.intro (And.intro (And.intro @TMAP_1.th51.{u}
    @TMAP_1.th52.{u}) (And.intro @TMAP_1.th64.{u} @TMAP_1.th65.{u})) (And.intro (And.intro
    @TMAP_1.th66.{u} @TMAP_1.th68.{u}) (And.intro @TMAP_1.th69.{u} (And.intro @TMAP_1.th73.{u}
    @TMAP_1.th75.{u})))))) (And.intro (And.intro (And.intro (And.intro (And.intro @TMAP_1.th76.{u}
    @TMAP_1.th79.{u}) (And.intro @TMAP_1.th80.{u} @TMAP_1.th81.{u})) (And.intro (And.intro
    @TMAP_1.th83.{u} @TMAP_1.th85.{u}) (And.intro @TMAP_1.th86.{u} (And.intro @TMAP_1.th89.{u}
    @TMAP_1.th90.{u})))) (And.intro (And.intro (And.intro @TMAP_1.modifiedTop_nonempty.{u}
    @TMAP_1.th93.{u}) (And.intro @TMAP_1.th102.{u} @TMAP_1.th103.{u})) (And.intro (And.intro
    @TMAP_1.th104.{u} @TMAP_1.th105.{u}) (And.intro @TMAP_1.th106.{u} (And.intro @TMAP_1.th107.{u}
    @TMAP_1.th113.{u}))))) (And.intro (And.intro (And.intro (And.intro @TMAP_1.th115.{u}
    @TMAP_1.th116.{u}) (And.intro @TMAP_1.th118.{u} @TMAP_1.th119.{u})) (And.intro (And.intro
    @TMAP_1.th121.{u} @TMAP_1.th122.{u}) (And.intro @TMAP_1.th125.{u} (And.intro @TMAP_1.th127.{u}
    @TMAP_1.th129.{u})))) (And.intro (And.intro (And.intro @TMAP_1.th130.{u} @TMAP_1.th131.{u})
    (And.intro @TMAP_1.th134.{u} @TMAP_1.th135.{u})) (And.intro (And.intro @TMAP_1.th136.{u}
    @TMAP_1.th137.{u}) (And.intro @TMAP_1.th138.{u} (And.intro @TMAP_1.th140.{u}
    @TMAP_1.th141.{u})))))))

/-- Conjunction of the 23 frontier theorems of TEX_1. -/
theorem article_TEX_1 : (((((type_of% @TEX_1.th2.{u}) ∧ (type_of% @TEX_1.th3.{u})) ∧
    ((type_of% @TEX_1.th5.{u}) ∧ ((type_of% @TEX_1.th7.{u}) ∧ (type_of% @TEX_1.th8.{u})))) ∧
    (((type_of% @TEX_1.cobool_nonempty.{u}) ∧ ((type_of% @TEX_1.th13.{u}) ∧
    (type_of% @TEX_1.th14.{u}))) ∧ ((type_of% @TEX_1.th15.{u}) ∧
    ((type_of% @TEX_1.oneTopSp_discrete.{u}) ∧ (type_of% @TEX_1.th17.{u}))))) ∧
    ((((type_of% @TEX_1.th19.{u}) ∧ ((type_of% @TEX_1.th23.{u}) ∧ (type_of% @TEX_1.th26.{u}))) ∧
    ((type_of% @TEX_1.th27.{u}) ∧ ((type_of% @TEX_1.th28.{u}) ∧ (type_of% @TEX_1.th29.{u})))) ∧
    (((type_of% @TEX_1.th30.{u}) ∧ ((type_of% @TEX_1.th31.{u}) ∧ (type_of% @TEX_1.th32.{u}))) ∧
    ((type_of% @TEX_1.th35.{u}) ∧ ((type_of% @TEX_1.th36.{u}) ∧ (type_of% @TEX_1.th37.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TEX_1.th2.{u} @TEX_1.th3.{u}) (And.intro
    @TEX_1.th5.{u} (And.intro @TEX_1.th7.{u} @TEX_1.th8.{u}))) (And.intro (And.intro
    @TEX_1.cobool_nonempty.{u} (And.intro @TEX_1.th13.{u} @TEX_1.th14.{u})) (And.intro
    @TEX_1.th15.{u} (And.intro @TEX_1.oneTopSp_discrete.{u} @TEX_1.th17.{u})))) (And.intro
    (And.intro (And.intro @TEX_1.th19.{u} (And.intro @TEX_1.th23.{u} @TEX_1.th26.{u})) (And.intro
    @TEX_1.th27.{u} (And.intro @TEX_1.th28.{u} @TEX_1.th29.{u}))) (And.intro (And.intro
    @TEX_1.th30.{u} (And.intro @TEX_1.th31.{u} @TEX_1.th32.{u})) (And.intro @TEX_1.th35.{u}
    (And.intro @TEX_1.th36.{u} @TEX_1.th37.{u})))))

/-- Conjunction of the 28 frontier theorems of WAYBEL_2. -/
theorem article_WAYBEL_2 : (((((type_of% @WAYBEL_2.reg_connected_with_infima_suprema.{u}) ∧
    ((type_of% @WAYBEL_2.reg_chain_directed.{u}) ∧ (type_of% @WAYBEL_2.th2.{u}))) ∧
    (((type_of% @WAYBEL_2.th4.{u}) ∧ (type_of% @WAYBEL_2.th11.{u})) ∧ ((type_of% @WAYBEL_2.th13.{u})
    ∧ (type_of% @WAYBEL_2.th14.{u})))) ∧
    (((type_of% @WAYBEL_2.reg_1element_distributive_complemented.{u}) ∧
    ((type_of% @WAYBEL_2.th16.{u}) ∧ (type_of% @WAYBEL_2.th17.{u}))) ∧
    (((type_of% @WAYBEL_2.sch_ExNet.{u}) ∧ (type_of% @WAYBEL_2.th21.{u})) ∧
    ((type_of% @WAYBEL_2.th22.{u}) ∧ (type_of% @WAYBEL_2.reg_infNet_nonempty.{u}))))) ∧
    ((((type_of% @WAYBEL_2.reg_infNet_directed.{u}) ∧ ((type_of% @WAYBEL_2.th27.{u}) ∧
    (type_of% @WAYBEL_2.th29.{u}))) ∧ (((type_of% @WAYBEL_2.th30.{u}) ∧
    (type_of% @WAYBEL_2.th31.{u})) ∧ ((type_of% @WAYBEL_2.th34.{u}) ∧
    (type_of% @WAYBEL_2.reg_sup_op_monotone.{u})))) ∧ (((type_of% @WAYBEL_2.th35.{u}) ∧
    ((type_of% @WAYBEL_2.th36.{u}) ∧ (type_of% @WAYBEL_2.reg_1element_satisfying_MC.{u}))) ∧
    (((type_of% @WAYBEL_2.reg_meet_continuous_iff.{u}) ∧
    (type_of% @WAYBEL_2.reg_SupMap_meet_join_preserving.{u})) ∧ ((type_of% @WAYBEL_2.th55.{u}) ∧
    (type_of% @WAYBEL_2.reg_complete_heyting_iff_mc_distributive.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL_2.reg_connected_with_infima_suprema.{u}
    (And.intro @WAYBEL_2.reg_chain_directed.{u} @WAYBEL_2.th2.{u})) (And.intro (And.intro
    @WAYBEL_2.th4.{u} @WAYBEL_2.th11.{u}) (And.intro @WAYBEL_2.th13.{u} @WAYBEL_2.th14.{u})))
    (And.intro (And.intro @WAYBEL_2.reg_1element_distributive_complemented.{u} (And.intro
    @WAYBEL_2.th16.{u} @WAYBEL_2.th17.{u})) (And.intro (And.intro @WAYBEL_2.sch_ExNet.{u}
    @WAYBEL_2.th21.{u}) (And.intro @WAYBEL_2.th22.{u} @WAYBEL_2.reg_infNet_nonempty.{u}))))
    (And.intro (And.intro (And.intro @WAYBEL_2.reg_infNet_directed.{u} (And.intro @WAYBEL_2.th27.{u}
    @WAYBEL_2.th29.{u})) (And.intro (And.intro @WAYBEL_2.th30.{u} @WAYBEL_2.th31.{u}) (And.intro
    @WAYBEL_2.th34.{u} @WAYBEL_2.reg_sup_op_monotone.{u}))) (And.intro (And.intro @WAYBEL_2.th35.{u}
    (And.intro @WAYBEL_2.th36.{u} @WAYBEL_2.reg_1element_satisfying_MC.{u})) (And.intro (And.intro
    @WAYBEL_2.reg_meet_continuous_iff.{u} @WAYBEL_2.reg_SupMap_meet_join_preserving.{u}) (And.intro
    @WAYBEL_2.th55.{u} @WAYBEL_2.reg_complete_heyting_iff_mc_distributive.{u})))))

/-- Conjunction of the 15 frontier theorems of WAYBEL_3. -/
theorem article_WAYBEL_3 : ((((type_of% @WAYBEL_3.th5.{u}) ∧ ((type_of% @WAYBEL_3.th6.{u}) ∧
    (type_of% @WAYBEL_3.th10.{u}))) ∧ (((type_of% @WAYBEL_3.reg_chain_complete.{u}) ∧
    (type_of% @WAYBEL_3.th15.{u})) ∧ ((type_of% @WAYBEL_3.th17.{u}) ∧
    (type_of% @WAYBEL_3.th22.{u})))) ∧ ((((type_of% @WAYBEL_3.th23.{u}) ∧
    (type_of% @WAYBEL_3.th25.{u})) ∧ ((type_of% @WAYBEL_3.th26.{u}) ∧
    (type_of% @WAYBEL_3.reg_exists_nonempty_reflexive_yielding.{u}))) ∧
    (((type_of% @WAYBEL_3.reg_compact_T2_regular_normal_locally_compact.{u}) ∧
    (type_of% @WAYBEL_3.reg_exists_compact_T2.{u})) ∧ ((type_of% @WAYBEL_3.th40.{u}) ∧
    (type_of% @WAYBEL_3.th41.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL_3.th5.{u} (And.intro @WAYBEL_3.th6.{u}
    @WAYBEL_3.th10.{u})) (And.intro (And.intro @WAYBEL_3.reg_chain_complete.{u} @WAYBEL_3.th15.{u})
    (And.intro @WAYBEL_3.th17.{u} @WAYBEL_3.th22.{u}))) (And.intro (And.intro (And.intro
    @WAYBEL_3.th23.{u} @WAYBEL_3.th25.{u}) (And.intro @WAYBEL_3.th26.{u}
    @WAYBEL_3.reg_exists_nonempty_reflexive_yielding.{u})) (And.intro (And.intro
    @WAYBEL_3.reg_compact_T2_regular_normal_locally_compact.{u} @WAYBEL_3.reg_exists_compact_T2.{u})
    (And.intro @WAYBEL_3.th40.{u} @WAYBEL_3.th41.{u}))))

/-- Conjunction of the 38 frontier theorems of TEX_2. -/
theorem article_TEX_2 : ((((((type_of% @TEX_2.th2.{u}) ∧ (type_of% @TEX_2.th5.{u})) ∧
    ((type_of% @TEX_2.th6.{u}) ∧ (type_of% @TEX_2.th7.{u}))) ∧ (((type_of% @TEX_2.th9.{u}) ∧
    (type_of% @TEX_2.nonempty_subSpace_of_trivial_not_proper.{u})) ∧
    ((type_of% @TEX_2.trivial_subSpace_of_nontrivial_proper.{u}) ∧ ((type_of% @TEX_2.th12.{u}) ∧
    (type_of% @TEX_2.th13.{u}))))) ∧ ((((type_of% @TEX_2.th14.{u}) ∧
    (type_of% @TEX_2.Sspace_nonempty.{u})) ∧ ((type_of% @TEX_2.th16.{u}) ∧
    ((type_of% @TEX_2.th17.{u}) ∧ (type_of% @TEX_2.nonproper_subSpace_open_closed.{u})))) ∧
    (((type_of% @TEX_2.proper_nonempty_subSpace_of_antiDiscrete.{u}) ∧ (type_of% @TEX_2.th19.{u})) ∧
    ((type_of% @TEX_2.th23.{u}) ∧ ((type_of% @TEX_2.th27.{u}) ∧ (type_of% @TEX_2.th32.{u})))))) ∧
    (((((type_of% @TEX_2.th33.{u}) ∧ (type_of% @TEX_2.th34.{u})) ∧ ((type_of% @TEX_2.th39.{u}) ∧
    (type_of% @TEX_2.th40.{u}))) ∧ (((type_of% @TEX_2.th46.{u}) ∧
    (type_of% @TEX_2.discrete_maximalDiscrete_iff_nonproper.{u})) ∧
    ((type_of% @TEX_2.antiDiscrete_maximalDiscrete_iff_trivial.{u}) ∧ ((type_of% @TEX_2.th55.{u}) ∧
    (type_of% @TEX_2.th57.{u}))))) ∧ ((((type_of% @TEX_2.th60.{u}) ∧
    (type_of% @TEX_2.maximalDiscrete_proper_of_nonDiscrete.{u})) ∧
    ((type_of% @TEX_2.maximalDiscrete_nontrivial_of_nonAntiDiscrete.{u}) ∧
    ((type_of% @TEX_2.th63.{u}) ∧ (type_of% @TEX_2.th64.{u})))) ∧ (((type_of% @TEX_2.th65.{u}) ∧
    (type_of% @TEX_2.th67.{u})) ∧ ((type_of% @TEX_2.th69.{u}) ∧ ((type_of% @TEX_2.th71.{u}) ∧
    (type_of% @TEX_2.th73.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TEX_2.th2.{u} @TEX_2.th5.{u}) (And.intro
    @TEX_2.th6.{u} @TEX_2.th7.{u})) (And.intro (And.intro @TEX_2.th9.{u}
    @TEX_2.nonempty_subSpace_of_trivial_not_proper.{u}) (And.intro
    @TEX_2.trivial_subSpace_of_nontrivial_proper.{u} (And.intro @TEX_2.th12.{u} @TEX_2.th13.{u}))))
    (And.intro (And.intro (And.intro @TEX_2.th14.{u} @TEX_2.Sspace_nonempty.{u}) (And.intro
    @TEX_2.th16.{u} (And.intro @TEX_2.th17.{u} @TEX_2.nonproper_subSpace_open_closed.{u})))
    (And.intro (And.intro @TEX_2.proper_nonempty_subSpace_of_antiDiscrete.{u} @TEX_2.th19.{u})
    (And.intro @TEX_2.th23.{u} (And.intro @TEX_2.th27.{u} @TEX_2.th32.{u}))))) (And.intro (And.intro
    (And.intro (And.intro @TEX_2.th33.{u} @TEX_2.th34.{u}) (And.intro @TEX_2.th39.{u}
    @TEX_2.th40.{u})) (And.intro (And.intro @TEX_2.th46.{u}
    @TEX_2.discrete_maximalDiscrete_iff_nonproper.{u}) (And.intro
    @TEX_2.antiDiscrete_maximalDiscrete_iff_trivial.{u} (And.intro @TEX_2.th55.{u}
    @TEX_2.th57.{u})))) (And.intro (And.intro (And.intro @TEX_2.th60.{u}
    @TEX_2.maximalDiscrete_proper_of_nonDiscrete.{u}) (And.intro
    @TEX_2.maximalDiscrete_nontrivial_of_nonAntiDiscrete.{u} (And.intro @TEX_2.th63.{u}
    @TEX_2.th64.{u}))) (And.intro (And.intro @TEX_2.th65.{u} @TEX_2.th67.{u}) (And.intro
    @TEX_2.th69.{u} (And.intro @TEX_2.th71.{u} @TEX_2.th73.{u}))))))

/-- Conjunction of the 41 frontier theorems of TEX_4. -/
theorem article_TEX_4 : ((((((type_of% @TEX_4.th3.{u}) ∧ (type_of% @TEX_4.th4.{u})) ∧
    ((type_of% @TEX_4.th9.{u}) ∧ ((type_of% @TEX_4.th14.{u}) ∧ (type_of% @TEX_4.th16.{u})))) ∧
    (((type_of% @TEX_4.isMaximalAntiDiscreteSubset_iff_exists.{u}) ∧
    (type_of% @TEX_4.isMaximalAntiDiscreteSubset_iff_forall.{u})) ∧ ((type_of% @TEX_4.th30.{u}) ∧
    ((type_of% @TEX_4.th36.{u}) ∧ (type_of% @TEX_4.th42.{u}))))) ∧ ((((type_of% @TEX_4.th43.{u}) ∧
    (type_of% @TEX_4.th44.{u})) ∧ ((type_of% @TEX_4.MaxADSet_eq_Cl_inter_openMeet.{u}) ∧
    ((type_of% @TEX_4.th52.{u}) ∧ (type_of% @TEX_4.th54.{u})))) ∧ (((type_of% @TEX_4.th55.{u}) ∧
    (type_of% @TEX_4.th57.{u})) ∧ ((type_of% @TEX_4.th61.{u}) ∧ ((type_of% @TEX_4.th63.{u}) ∧
    (type_of% @TEX_4.th64.{u})))))) ∧ (((((type_of% @TEX_4.th65.{u}) ∧ (type_of% @TEX_4.th68.{u})) ∧
    ((type_of% @TEX_4.th69.{u}) ∧ ((type_of% @TEX_4.th70.{u}) ∧ (type_of% @TEX_4.th71.{u})))) ∧
    (((type_of% @TEX_4.MaxADSspace_isMaximalAntiDiscrete.{u}) ∧ (type_of% @TEX_4.th73.{u})) ∧
    ((type_of% @TEX_4.th74.{u}) ∧ ((type_of% @TEX_4.th75.{u}) ∧ (type_of% @TEX_4.th76.{u}))))) ∧
    ((((type_of% @TEX_4.th77.{u}) ∧ (type_of% @TEX_4.th78.{u})) ∧ ((type_of% @TEX_4.th79.{u}) ∧
    ((type_of% @TEX_4.th82.{u}) ∧ (type_of% @TEX_4.th83.{u})))) ∧ (((type_of% @TEX_4.th84.{u}) ∧
    ((type_of% @TEX_4.th85.{u}) ∧ (type_of% @TEX_4.th86.{u}))) ∧ ((type_of% @TEX_4.th87.{u}) ∧
    ((type_of% @TEX_4.th88.{u}) ∧ (type_of% @TEX_4.th89.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @TEX_4.th3.{u} @TEX_4.th4.{u}) (And.intro
    @TEX_4.th9.{u} (And.intro @TEX_4.th14.{u} @TEX_4.th16.{u}))) (And.intro (And.intro
    @TEX_4.isMaximalAntiDiscreteSubset_iff_exists.{u}
    @TEX_4.isMaximalAntiDiscreteSubset_iff_forall.{u}) (And.intro @TEX_4.th30.{u} (And.intro
    @TEX_4.th36.{u} @TEX_4.th42.{u})))) (And.intro (And.intro (And.intro @TEX_4.th43.{u}
    @TEX_4.th44.{u}) (And.intro @TEX_4.MaxADSet_eq_Cl_inter_openMeet.{u} (And.intro @TEX_4.th52.{u}
    @TEX_4.th54.{u}))) (And.intro (And.intro @TEX_4.th55.{u} @TEX_4.th57.{u}) (And.intro
    @TEX_4.th61.{u} (And.intro @TEX_4.th63.{u} @TEX_4.th64.{u}))))) (And.intro (And.intro (And.intro
    (And.intro @TEX_4.th65.{u} @TEX_4.th68.{u}) (And.intro @TEX_4.th69.{u} (And.intro
    @TEX_4.th70.{u} @TEX_4.th71.{u}))) (And.intro (And.intro
    @TEX_4.MaxADSspace_isMaximalAntiDiscrete.{u} @TEX_4.th73.{u}) (And.intro @TEX_4.th74.{u}
    (And.intro @TEX_4.th75.{u} @TEX_4.th76.{u})))) (And.intro (And.intro (And.intro @TEX_4.th77.{u}
    @TEX_4.th78.{u}) (And.intro @TEX_4.th79.{u} (And.intro @TEX_4.th82.{u} @TEX_4.th83.{u})))
    (And.intro (And.intro @TEX_4.th84.{u} (And.intro @TEX_4.th85.{u} @TEX_4.th86.{u})) (And.intro
    @TEX_4.th87.{u} (And.intro @TEX_4.th88.{u} @TEX_4.th89.{u}))))))

/-- Conjunction of the 15 frontier theorems of TSP_1. -/
theorem article_TSP_1 : ((((type_of% @TSP_1.isSubSpace_iff_open.{u}) ∧ ((type_of% @TSP_1.th2.{u}) ∧
    (type_of% @TSP_1.isT0_iff_closed.{u}))) ∧ (((type_of% @TSP_1.isT0_iff_not_Cl_sub.{u}) ∧
    (type_of% @TSP_1.th3.{u})) ∧ ((type_of% @TSP_1.isT0Subset_iff_not_Cl_sub.{u}) ∧
    (type_of% @TSP_1.th12.{u})))) ∧ ((((type_of% @TSP_1.subSpace_isT0_iff_closed.{u}) ∧
    (type_of% @TSP_1.th15.{u})) ∧ ((type_of% @TSP_1.th16.{u}) ∧ (type_of% @TSP_1.th17.{u}))) ∧
    (((type_of% @TSP_1.th18.{u}) ∧ (type_of% @TSP_1.th19.{u})) ∧
    ((type_of% @TSP_1.discrete_isT0.{u}) ∧
    (type_of% @TSP_1.nontrivial_antiDiscrete_not_isT0.{u}))))) :=
  (And.intro (And.intro (And.intro @TSP_1.isSubSpace_iff_open.{u} (And.intro @TSP_1.th2.{u}
    @TSP_1.isT0_iff_closed.{u})) (And.intro (And.intro @TSP_1.isT0_iff_not_Cl_sub.{u}
    @TSP_1.th3.{u}) (And.intro @TSP_1.isT0Subset_iff_not_Cl_sub.{u} @TSP_1.th12.{u}))) (And.intro
    (And.intro (And.intro @TSP_1.subSpace_isT0_iff_closed.{u} @TSP_1.th15.{u}) (And.intro
    @TSP_1.th16.{u} @TSP_1.th17.{u})) (And.intro (And.intro @TSP_1.th18.{u} @TSP_1.th19.{u})
    (And.intro @TSP_1.discrete_isT0.{u} @TSP_1.nontrivial_antiDiscrete_not_isT0.{u}))))

/-- Conjunction of the 12 frontier theorems of YELLOW_8. -/
theorem article_YELLOW_8 : ((((type_of% @YELLOW_8.th2.{u}) ∧ ((type_of% @YELLOW_8.th8.{u}) ∧
    (type_of% @YELLOW_8.th15.{u}))) ∧ ((type_of% @YELLOW_8.irreducible_exists.{u}) ∧
    ((type_of% @YELLOW_8.irreducible_trivial_of_hausdorff.{u}) ∧
    (type_of% @YELLOW_8.hausdorff_sober.{u})))) ∧ (((type_of% @YELLOW_8.sober_T0.{u}) ∧
    ((type_of% @YELLOW_8.CofinTop_carrier.{u}) ∧ (type_of% @YELLOW_8.T1_non_sober_exists.{u}))) ∧
    ((type_of% @YELLOW_8.th28.{u}) ∧ ((type_of% @YELLOW_8.basisAt_exists.{u}) ∧
    (type_of% @YELLOW_8.sober_exists.{u}))))) :=
  (And.intro (And.intro (And.intro @YELLOW_8.th2.{u} (And.intro @YELLOW_8.th8.{u}
    @YELLOW_8.th15.{u})) (And.intro @YELLOW_8.irreducible_exists.{u} (And.intro
    @YELLOW_8.irreducible_trivial_of_hausdorff.{u} @YELLOW_8.hausdorff_sober.{u}))) (And.intro
    (And.intro @YELLOW_8.sober_T0.{u} (And.intro @YELLOW_8.CofinTop_carrier.{u}
    @YELLOW_8.T1_non_sober_exists.{u})) (And.intro @YELLOW_8.th28.{u} (And.intro
    @YELLOW_8.basisAt_exists.{u} @YELLOW_8.sober_exists.{u}))))

/-- Conjunction of the 19 frontier theorems of TOPMETR. -/
theorem article_TOPMETR : (((((type_of% @TOPMETR.th1.{u}) ∧
    (type_of% @TOPMETR.restrictTop_carrier.{u})) ∧ ((type_of% @TOPMETR.th5.{u}) ∧
    (type_of% @TOPMETR.th7.{u}))) ∧ (((type_of% @TOPMETR.metrSub_carrier.{u}) ∧
    (type_of% @TOPMETR.lm1.{u})) ∧ ((type_of% @TOPMETR.metrSubSpace_exists.{u}) ∧
    ((type_of% @TOPMETR.th8.{u}) ∧ (type_of% @TOPMETR.metrRestrict_carrier.{u}))))) ∧
    ((((type_of% @TOPMETR.th10.{u}) ∧ (type_of% @TOPMETR.th12.{u})) ∧ ((type_of% @TOPMETR.th22.{u})
    ∧ ((type_of% @TOPMETR.th24.{u}) ∧ (type_of% @TOPMETR.nonempty_realMembered_exists.{u})))) ∧
    (((type_of% @TOPMETR.carrier_isRealMembered.{u}) ∧ (type_of% @TOPMETR.R1_isRealMembered.{u})) ∧
    ((type_of% @TOPMETR.strict_nonempty_realMembered_TopSpace_exists.{u}) ∧
    ((type_of% @TOPMETR.subspace_isRealMembered.{u}) ∧
    (type_of% @TOPMETR.RealSpace_isRealMembered.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TOPMETR.th1.{u} @TOPMETR.restrictTop_carrier.{u})
    (And.intro @TOPMETR.th5.{u} @TOPMETR.th7.{u})) (And.intro (And.intro
    @TOPMETR.metrSub_carrier.{u} @TOPMETR.lm1.{u}) (And.intro @TOPMETR.metrSubSpace_exists.{u}
    (And.intro @TOPMETR.th8.{u} @TOPMETR.metrRestrict_carrier.{u})))) (And.intro (And.intro
    (And.intro @TOPMETR.th10.{u} @TOPMETR.th12.{u}) (And.intro @TOPMETR.th22.{u} (And.intro
    @TOPMETR.th24.{u} @TOPMETR.nonempty_realMembered_exists.{u}))) (And.intro (And.intro
    @TOPMETR.carrier_isRealMembered.{u} @TOPMETR.R1_isRealMembered.{u}) (And.intro
    @TOPMETR.strict_nonempty_realMembered_TopSpace_exists.{u} (And.intro
    @TOPMETR.subspace_isRealMembered.{u} @TOPMETR.RealSpace_isRealMembered.{u})))))

/-- Conjunction of the 3 frontier theorems of HEINE. -/
theorem article_HEINE : ((type_of% @HEINE.th2.{u}) ∧ ((type_of% @HEINE.powerSeq_isRealSequence.{u})
    ∧ (type_of% @HEINE.th3.{u}))) :=
  (And.intro @HEINE.th2.{u} (And.intro @HEINE.powerSeq_isRealSequence.{u} @HEINE.th3.{u}))

/-- Conjunction of the 8 frontier theorems of TREAL_1. -/
theorem article_TREAL_1 : ((((type_of% @TREAL_1.th5.{u}) ∧ (type_of% @TREAL_1.th6.{u})) ∧
    ((type_of% @TREAL_1.th10.{u}) ∧ (type_of% @TREAL_1.th13.{u}))) ∧ (((type_of% @TREAL_1.th14.{u})
    ∧ (type_of% @TREAL_1.th18.{u})) ∧ ((type_of% @TREAL_1.th20.{u}) ∧
    (type_of% @TREAL_1.th23.{u})))) :=
  (And.intro (And.intro (And.intro @TREAL_1.th5.{u} @TREAL_1.th6.{u}) (And.intro @TREAL_1.th10.{u}
    @TREAL_1.th13.{u})) (And.intro (And.intro @TREAL_1.th14.{u} @TREAL_1.th18.{u}) (And.intro
    @TREAL_1.th20.{u} @TREAL_1.th23.{u})))

/-- Conjunction of the 20 frontier theorems of BORSUK_2. -/
theorem article_BORSUK_2 : (((((type_of% @BORSUK_2.lm1.{u}) ∧ (type_of% @BORSUK_2.sch_FrCard.{u})) ∧
    ((type_of% @BORSUK_2.id_isOpenMap.{u}) ∧ ((type_of% @BORSUK_2.continuous_oneToOne_exists.{u}) ∧
    (type_of% @BORSUK_2.th2.{u})))) ∧ (((type_of% @BORSUK_2.areConnected_refl.{u}) ∧
    (type_of% @BORSUK_2.pathwiseConnected_isConnected.{u})) ∧ ((type_of% @BORSUK_2.th6.{u}) ∧
    ((type_of% @BORSUK_2.th7.{u}) ∧ (type_of% @BORSUK_2.I01_isCompact.{u}))))) ∧
    ((((type_of% @BORSUK_2.th15.{u}) ∧ (type_of% @BORSUK_2.th14.{u})) ∧
    ((type_of% @BORSUK_2.th13.{u}) ∧ ((type_of% @BORSUK_2.prodTop_isT0.{u}) ∧
    (type_of% @BORSUK_2.prodTop_isT1.{u})))) ∧ (((type_of% @BORSUK_2.prodTop_isT2.{u}) ∧
    (type_of% @BORSUK_2.areHomotopic_symm.{u})) ∧ ((type_of% @BORSUK_2.th12.{u}) ∧
    ((type_of% @BORSUK_2.nonempty_compact_connected_subset_exists.{u}) ∧
    (type_of% @BORSUK_2.pathwiseConnected_TopSpace_exists.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @BORSUK_2.lm1.{u} @BORSUK_2.sch_FrCard.{u}) (And.intro
    @BORSUK_2.id_isOpenMap.{u} (And.intro @BORSUK_2.continuous_oneToOne_exists.{u}
    @BORSUK_2.th2.{u}))) (And.intro (And.intro @BORSUK_2.areConnected_refl.{u}
    @BORSUK_2.pathwiseConnected_isConnected.{u}) (And.intro @BORSUK_2.th6.{u} (And.intro
    @BORSUK_2.th7.{u} @BORSUK_2.I01_isCompact.{u})))) (And.intro (And.intro (And.intro
    @BORSUK_2.th15.{u} @BORSUK_2.th14.{u}) (And.intro @BORSUK_2.th13.{u} (And.intro
    @BORSUK_2.prodTop_isT0.{u} @BORSUK_2.prodTop_isT1.{u}))) (And.intro (And.intro
    @BORSUK_2.prodTop_isT2.{u} @BORSUK_2.areHomotopic_symm.{u}) (And.intro @BORSUK_2.th12.{u}
    (And.intro @BORSUK_2.nonempty_compact_connected_subset_exists.{u}
    @BORSUK_2.pathwiseConnected_TopSpace_exists.{u})))))

/-- Conjunction of the 11 frontier theorems of YELLOW_6. -/
theorem article_YELLOW_6 : ((((type_of% @YELLOW_6.const_isOneSortedYielding.{u}) ∧
    (type_of% @YELLOW_6.def3.{u})) ∧ ((type_of% @YELLOW_6.th3.{u}) ∧ ((type_of% @YELLOW_6.th4.{u}) ∧
    (type_of% @YELLOW_6.th9.{u})))) ∧ (((type_of% @YELLOW_6.th18.{u}) ∧
    ((type_of% @YELLOW_6.NetUniv_nonempty.{u}) ∧
    (type_of% @YELLOW_6.isNetSet_isYieldingNonEmptyCarriers.{u}))) ∧ ((type_of% @YELLOW_6.th26.{u})
    ∧ ((type_of% @YELLOW_6.th36.{u}) ∧ (type_of% @YELLOW_6.isConvergenceClass_isRelation.{u}))))) :=
  (And.intro (And.intro (And.intro @YELLOW_6.const_isOneSortedYielding.{u} @YELLOW_6.def3.{u})
    (And.intro @YELLOW_6.th3.{u} (And.intro @YELLOW_6.th4.{u} @YELLOW_6.th9.{u}))) (And.intro
    (And.intro @YELLOW_6.th18.{u} (And.intro @YELLOW_6.NetUniv_nonempty.{u}
    @YELLOW_6.isNetSet_isYieldingNonEmptyCarriers.{u})) (And.intro @YELLOW_6.th26.{u} (And.intro
    @YELLOW_6.th36.{u} @YELLOW_6.isConvergenceClass_isRelation.{u}))))

/-- Conjunction of the 4 frontier theorems of MSUALG_1. -/
theorem article_MSUALG_1 : (((type_of% @MSUALG_1.exists_void_nonEmpty_ManySortedSign.{u}) ∧
    (type_of% @MSUALG_1.oneAlg_isUniversalAlgebra.{u})) ∧ ((type_of% @MSUALG_1.th9.{u}) ∧
    (type_of% @MSUALG_1.th10.{u}))) :=
  (And.intro (And.intro @MSUALG_1.exists_void_nonEmpty_ManySortedSign.{u}
    @MSUALG_1.oneAlg_isUniversalAlgebra.{u}) (And.intro @MSUALG_1.th9.{u} @MSUALG_1.th10.{u}))

/-- Conjunction of the 10 frontier theorems of PRALG_2. -/
theorem article_PRALG_2 : ((((type_of% @PRALG_2.th1.{u}) ∧
    (type_of% @PRALG_2.msProd_isNonEmpty.{u})) ∧ ((type_of% @PRALG_2.th2.{u}) ∧
    ((type_of% @PRALG_2.def3.{u}) ∧ (type_of% @PRALG_2.def4.{u})))) ∧
    (((type_of% @PRALG_2.unionSorts_nonEmpty.{u}) ∧ (type_of% @PRALG_2.def9.{u})) ∧
    ((type_of% @PRALG_2.th5.{u}) ∧ ((type_of% @PRALG_2.th8.{u}) ∧ (type_of% @PRALG_2.th12.{u})))))
    :=
  (And.intro (And.intro (And.intro @PRALG_2.th1.{u} @PRALG_2.msProd_isNonEmpty.{u}) (And.intro
    @PRALG_2.th2.{u} (And.intro @PRALG_2.def3.{u} @PRALG_2.def4.{u}))) (And.intro (And.intro
    @PRALG_2.unionSorts_nonEmpty.{u} @PRALG_2.def9.{u}) (And.intro @PRALG_2.th5.{u} (And.intro
    @PRALG_2.th8.{u} @PRALG_2.th12.{u}))))

/-- Conjunction of the 20 frontier theorems of MSUALG_2. -/
theorem article_MSUALG_2 : (((((type_of% @MSUALG_2.msUnion_isNonEmpty.{u}) ∧
    (type_of% @MSUALG_2.isMSSubset_iff.{u})) ∧
    ((type_of% @MSUALG_2.exists_allWithConstOp_ManySortedSign.{u}) ∧ ((type_of% @MSUALG_2.th11.{u})
    ∧ (type_of% @MSUALG_2.th12.{u})))) ∧ (((type_of% @MSUALG_2.SubSort_nonEmpty.{u}) ∧
    (type_of% @MSUALG_2.SubSortAll_nonEmpty.{u})) ∧ ((type_of% @MSUALG_2.th16.{u}) ∧
    ((type_of% @MSUALG_2.restrictAlg_Sorts.{u}) ∧ (type_of% @MSUALG_2.restrictAlg_Charact.{u}))))) ∧
    ((((type_of% @MSUALG_2.Den_of_sub.{u}) ∧ (type_of% @MSUALG_2.msArgs_inter.{u})) ∧
    ((type_of% @MSUALG_2.def16.{u}) ∧ ((type_of% @MSUALG_2.def18.{u}) ∧
    (type_of% @MSUALG_2.MSSubAlLattice_join.{u})))) ∧ (((type_of% @MSUALG_2.MSSubAlLattice_meet.{u})
    ∧ (type_of% @MSUALG_2.MSSubAlLattice_isLattice.{u})) ∧ ((type_of% @MSUALG_2.bottom_eq.{u}) ∧
    ((type_of% @MSUALG_2.top_eq.{u}) ∧ (type_of% @MSUALG_2.SubSort_sub_SubSortAll.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @MSUALG_2.msUnion_isNonEmpty.{u}
    @MSUALG_2.isMSSubset_iff.{u}) (And.intro @MSUALG_2.exists_allWithConstOp_ManySortedSign.{u}
    (And.intro @MSUALG_2.th11.{u} @MSUALG_2.th12.{u}))) (And.intro (And.intro
    @MSUALG_2.SubSort_nonEmpty.{u} @MSUALG_2.SubSortAll_nonEmpty.{u}) (And.intro @MSUALG_2.th16.{u}
    (And.intro @MSUALG_2.restrictAlg_Sorts.{u} @MSUALG_2.restrictAlg_Charact.{u})))) (And.intro
    (And.intro (And.intro @MSUALG_2.Den_of_sub.{u} @MSUALG_2.msArgs_inter.{u}) (And.intro
    @MSUALG_2.def16.{u} (And.intro @MSUALG_2.def18.{u} @MSUALG_2.MSSubAlLattice_join.{u})))
    (And.intro (And.intro @MSUALG_2.MSSubAlLattice_meet.{u} @MSUALG_2.MSSubAlLattice_isLattice.{u})
    (And.intro @MSUALG_2.bottom_eq.{u} (And.intro @MSUALG_2.top_eq.{u}
    @MSUALG_2.SubSort_sub_SubSortAll.{u})))))

/-- Conjunction of the 7 frontier theorems of MSUALG_3. -/
theorem article_MSUALG_3 : (((type_of% @MSUALG_3.areIsomorphic_refl.{u}) ∧
    ((type_of% @MSUALG_3.areIsomorphic_symm.{u}) ∧ (type_of% @MSUALG_3.areIsomorphic_trans.{u}))) ∧
    (((type_of% @MSUALG_3.Image_eq_GenMSAlg.{u}) ∧ (type_of% @MSUALG_3.epi_iff_Image_eq.{u})) ∧
    ((type_of% @MSUALG_3.restrict_apply_of_mem.{u}) ∧ (type_of% @MSUALG_3.factorization.{u})))) :=
  (And.intro (And.intro @MSUALG_3.areIsomorphic_refl.{u} (And.intro @MSUALG_3.areIsomorphic_symm.{u}
    @MSUALG_3.areIsomorphic_trans.{u})) (And.intro (And.intro @MSUALG_3.Image_eq_GenMSAlg.{u}
    @MSUALG_3.epi_iff_Image_eq.{u}) (And.intro @MSUALG_3.restrict_apply_of_mem.{u}
    @MSUALG_3.factorization.{u})))

/-- Conjunction of the 14 frontier theorems of WAYBEL_5. -/
theorem article_WAYBEL_5 : ((((type_of% @WAYBEL_5.thm21_1_iff_2.{u}) ∧
    ((type_of% @WAYBEL_5.thm21_1_iff_3.{u}) ∧ (type_of% @WAYBEL_5.preimage_sub_Ids.{u}))) ∧
    (((type_of% @WAYBEL_5.thm21_4_imp_1.{u}) ∧ (type_of% @WAYBEL_5.thm21_5_imp_4.{u})) ∧
    ((type_of% @WAYBEL_5.th12.{u}) ∧ (type_of% @WAYBEL_5.th18.{u})))) ∧
    (((type_of% @WAYBEL_5.thm23_1_iff_2.{u}) ∧ ((type_of% @WAYBEL_5.th25.{u}) ∧
    (type_of% @WAYBEL_5.thm23_1_iff_2'.{u}))) ∧ (((type_of% @WAYBEL_5.thm23_1_iff_3.{u}) ∧
    (type_of% @WAYBEL_5.reg_1elem_completelyDistributive.{u})) ∧
    ((type_of% @WAYBEL_5.reg_completelyDistributive_Heyting.{u}) ∧ (type_of% @WAYBEL_5.th30.{u})))))
    :=
  (And.intro (And.intro (And.intro @WAYBEL_5.thm21_1_iff_2.{u} (And.intro
    @WAYBEL_5.thm21_1_iff_3.{u} @WAYBEL_5.preimage_sub_Ids.{u})) (And.intro (And.intro
    @WAYBEL_5.thm21_4_imp_1.{u} @WAYBEL_5.thm21_5_imp_4.{u}) (And.intro @WAYBEL_5.th12.{u}
    @WAYBEL_5.th18.{u}))) (And.intro (And.intro @WAYBEL_5.thm23_1_iff_2.{u} (And.intro
    @WAYBEL_5.th25.{u} @WAYBEL_5.thm23_1_iff_2'.{u})) (And.intro (And.intro
    @WAYBEL_5.thm23_1_iff_3.{u} @WAYBEL_5.reg_1elem_completelyDistributive.{u}) (And.intro
    @WAYBEL_5.reg_completelyDistributive_Heyting.{u} @WAYBEL_5.th30.{u}))))

/-- Conjunction of the 37 frontier theorems of YELLOW_5. -/
theorem article_YELLOW_5 : ((((((type_of% @YELLOW_5.th3.{u}) ∧ (type_of% @YELLOW_5.th4.{u})) ∧
    ((type_of% @YELLOW_5.th7.{u}) ∧ (type_of% @YELLOW_5.symDiff_comm.{u}))) ∧
    (((type_of% @YELLOW_5.th12.{u}) ∧ (type_of% @YELLOW_5.th14.{u})) ∧
    ((type_of% @YELLOW_5.th15.{u}) ∧ ((type_of% @YELLOW_5.th16.{u}) ∧
    (type_of% @YELLOW_5.th21.{u}))))) ∧ ((((type_of% @YELLOW_5.th23.{u}) ∧
    (type_of% @YELLOW_5.th27.{u})) ∧ ((type_of% @YELLOW_5.th28.{u}) ∧
    (type_of% @YELLOW_5.th30.{u}))) ∧ (((type_of% @YELLOW_5.th31.{u}) ∧
    (type_of% @YELLOW_5.th32.{u})) ∧ ((type_of% @YELLOW_5.th33.{u}) ∧ ((type_of% @YELLOW_5.th39.{u})
    ∧ (type_of% @YELLOW_5.th40.{u})))))) ∧ (((((type_of% @YELLOW_5.th41.{u}) ∧
    (type_of% @YELLOW_5.th42.{u})) ∧ ((type_of% @YELLOW_5.th43.{u}) ∧
    (type_of% @YELLOW_5.th44.{u}))) ∧ (((type_of% @YELLOW_5.th46.{u}) ∧
    (type_of% @YELLOW_5.th48.{u})) ∧ ((type_of% @YELLOW_5.th51.{u}) ∧ ((type_of% @YELLOW_5.th54.{u})
    ∧ (type_of% @YELLOW_5.th57.{u}))))) ∧ ((((type_of% @YELLOW_5.th59.{u}) ∧
    (type_of% @YELLOW_5.th60.{u})) ∧ ((type_of% @YELLOW_5.th61.{u}) ∧ ((type_of% @YELLOW_5.th63.{u})
    ∧ (type_of% @YELLOW_5.th64.{u})))) ∧ (((type_of% @YELLOW_5.th65.{u}) ∧
    (type_of% @YELLOW_5.th66.{u})) ∧ ((type_of% @YELLOW_5.th67.{u}) ∧ ((type_of% @YELLOW_5.th68.{u})
    ∧ (type_of% @YELLOW_5.th69.{u}))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @YELLOW_5.th3.{u} @YELLOW_5.th4.{u})
    (And.intro @YELLOW_5.th7.{u} @YELLOW_5.symDiff_comm.{u})) (And.intro (And.intro
    @YELLOW_5.th12.{u} @YELLOW_5.th14.{u}) (And.intro @YELLOW_5.th15.{u} (And.intro
    @YELLOW_5.th16.{u} @YELLOW_5.th21.{u})))) (And.intro (And.intro (And.intro @YELLOW_5.th23.{u}
    @YELLOW_5.th27.{u}) (And.intro @YELLOW_5.th28.{u} @YELLOW_5.th30.{u})) (And.intro (And.intro
    @YELLOW_5.th31.{u} @YELLOW_5.th32.{u}) (And.intro @YELLOW_5.th33.{u} (And.intro
    @YELLOW_5.th39.{u} @YELLOW_5.th40.{u}))))) (And.intro (And.intro (And.intro (And.intro
    @YELLOW_5.th41.{u} @YELLOW_5.th42.{u}) (And.intro @YELLOW_5.th43.{u} @YELLOW_5.th44.{u}))
    (And.intro (And.intro @YELLOW_5.th46.{u} @YELLOW_5.th48.{u}) (And.intro @YELLOW_5.th51.{u}
    (And.intro @YELLOW_5.th54.{u} @YELLOW_5.th57.{u})))) (And.intro (And.intro (And.intro
    @YELLOW_5.th59.{u} @YELLOW_5.th60.{u}) (And.intro @YELLOW_5.th61.{u} (And.intro
    @YELLOW_5.th63.{u} @YELLOW_5.th64.{u}))) (And.intro (And.intro @YELLOW_5.th65.{u}
    @YELLOW_5.th66.{u}) (And.intro @YELLOW_5.th67.{u} (And.intro @YELLOW_5.th68.{u}
    @YELLOW_5.th69.{u}))))))

/-- Conjunction of the 16 frontier theorems of YELLOW_7. -/
theorem article_YELLOW_7 : (((((type_of% @YELLOW_7.opp_carrier.{u}) ∧ (type_of% @YELLOW_7.th3.{u}))
    ∧ ((type_of% @YELLOW_7.th7.{u}) ∧ (type_of% @YELLOW_7.th9.{u}))) ∧
    (((type_of% @YELLOW_7.th14.{u}) ∧ (type_of% @YELLOW_7.th15.{u})) ∧
    ((type_of% @YELLOW_7.th18.{u}) ∧ (type_of% @YELLOW_7.th20.{u})))) ∧
    ((((type_of% @YELLOW_7.th37.{u}) ∧ (type_of% @YELLOW_7.th39.{u})) ∧
    ((type_of% @YELLOW_7.th40.{u}) ∧ (type_of% @YELLOW_7.th41.{u}))) ∧
    (((type_of% @YELLOW_7.th43.{u}) ∧ (type_of% @YELLOW_7.th45.{u})) ∧
    ((type_of% @YELLOW_7.doubleIndexed_apply_mem.{u}) ∧ (type_of% @YELLOW_7.th46.{u}))))) :=
  (And.intro (And.intro (And.intro (And.intro @YELLOW_7.opp_carrier.{u} @YELLOW_7.th3.{u})
    (And.intro @YELLOW_7.th7.{u} @YELLOW_7.th9.{u})) (And.intro (And.intro @YELLOW_7.th14.{u}
    @YELLOW_7.th15.{u}) (And.intro @YELLOW_7.th18.{u} @YELLOW_7.th20.{u}))) (And.intro (And.intro
    (And.intro @YELLOW_7.th37.{u} @YELLOW_7.th39.{u}) (And.intro @YELLOW_7.th40.{u}
    @YELLOW_7.th41.{u})) (And.intro (And.intro @YELLOW_7.th43.{u} @YELLOW_7.th45.{u}) (And.intro
    @YELLOW_7.doubleIndexed_apply_mem.{u} @YELLOW_7.th46.{u}))))

/-- Conjunction of the 10 frontier theorems of ALG_1. -/
theorem article_ALG_1 : ((((type_of% @ALG_1.th2.{u}) ∧ (type_of% @ALG_1.th8.{u})) ∧
    ((type_of% @ALG_1.th12.{u}) ∧ ((type_of% @ALG_1.th13.{u}) ∧ (type_of% @ALG_1.th14.{u})))) ∧
    (((type_of% @ALG_1.Image_isSubAlgebra.{u}) ∧ (type_of% @ALG_1.th15.{u})) ∧
    ((type_of% @ALG_1.th16.{u}) ∧ ((type_of% @ALG_1.th18.{u}) ∧ (type_of% @ALG_1.th21.{u}))))) :=
  (And.intro (And.intro (And.intro @ALG_1.th2.{u} @ALG_1.th8.{u}) (And.intro @ALG_1.th12.{u}
    (And.intro @ALG_1.th13.{u} @ALG_1.th14.{u}))) (And.intro (And.intro
    @ALG_1.Image_isSubAlgebra.{u} @ALG_1.th15.{u}) (And.intro @ALG_1.th16.{u} (And.intro
    @ALG_1.th18.{u} @ALG_1.th21.{u}))))

/-- Conjunction of the 26 frontier theorems of WAYBEL_4. -/
theorem article_WAYBEL_4 : (((((type_of% @WAYBEL_4.lm1.{u}) ∧ ((type_of% @WAYBEL_4.th3.{u}) ∧
    (type_of% @WAYBEL_4.th5.{u}))) ∧ ((type_of% @WAYBEL_4.th10.{u}) ∧
    ((type_of% @WAYBEL_4.InclPoset_Aux_isComplete.{u}) ∧ (type_of% @WAYBEL_4.ARAbove_sub.{u})))) ∧
    (((type_of% @WAYBEL_4.th13.{u}) ∧ ((type_of% @WAYBEL_4.th14.{u}) ∧
    (type_of% @WAYBEL_4.th15.{u}))) ∧ (((type_of% @WAYBEL_4.th16.{u}) ∧
    (type_of% @WAYBEL_4.th19.{u})) ∧ ((type_of% @WAYBEL_4.th20.{u}) ∧
    (type_of% @WAYBEL_4.th22.{u}))))) ∧ ((((type_of% @WAYBEL_4.th24.{u}) ∧
    ((type_of% @WAYBEL_4.th27.{u}) ∧ (type_of% @WAYBEL_4.th30.{u}))) ∧
    ((type_of% @WAYBEL_4.th32.{u}) ∧ ((type_of% @WAYBEL_4.th39.{u}) ∧
    (type_of% @WAYBEL_4.th46.{u})))) ∧ (((type_of% @WAYBEL_4.th54.{u}) ∧
    ((type_of% @WAYBEL_4.th56.{u}) ∧ (type_of% @WAYBEL_4.th57.{u}))) ∧
    (((type_of% @WAYBEL_4.th58.{u}) ∧ (type_of% @WAYBEL_4.th59.{u})) ∧
    ((type_of% @WAYBEL_4.th60.{u}) ∧ (type_of% @WAYBEL_4.th61.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL_4.lm1.{u} (And.intro @WAYBEL_4.th3.{u}
    @WAYBEL_4.th5.{u})) (And.intro @WAYBEL_4.th10.{u} (And.intro
    @WAYBEL_4.InclPoset_Aux_isComplete.{u} @WAYBEL_4.ARAbove_sub.{u}))) (And.intro (And.intro
    @WAYBEL_4.th13.{u} (And.intro @WAYBEL_4.th14.{u} @WAYBEL_4.th15.{u})) (And.intro (And.intro
    @WAYBEL_4.th16.{u} @WAYBEL_4.th19.{u}) (And.intro @WAYBEL_4.th20.{u} @WAYBEL_4.th22.{u}))))
    (And.intro (And.intro (And.intro @WAYBEL_4.th24.{u} (And.intro @WAYBEL_4.th27.{u}
    @WAYBEL_4.th30.{u})) (And.intro @WAYBEL_4.th32.{u} (And.intro @WAYBEL_4.th39.{u}
    @WAYBEL_4.th46.{u}))) (And.intro (And.intro @WAYBEL_4.th54.{u} (And.intro @WAYBEL_4.th56.{u}
    @WAYBEL_4.th57.{u})) (And.intro (And.intro @WAYBEL_4.th58.{u} @WAYBEL_4.th59.{u}) (And.intro
    @WAYBEL_4.th60.{u} @WAYBEL_4.th61.{u})))))

/-- Conjunction of the 12 frontier theorems of WAYBEL_6. -/
theorem article_WAYBEL_6 : ((((type_of% @WAYBEL_6.th5.{u}) ∧ ((type_of% @WAYBEL_6.th6.{u}) ∧
    (type_of% @WAYBEL_6.th7.{u}))) ∧ ((type_of% @WAYBEL_6.th10.{u}) ∧ ((type_of% @WAYBEL_6.th11.{u})
    ∧ (type_of% @WAYBEL_6.th12.{u})))) ∧ (((type_of% @WAYBEL_6.th16.{u}) ∧
    ((type_of% @WAYBEL_6.th21.{u}) ∧ (type_of% @WAYBEL_6.th29.{u}))) ∧
    ((type_of% @WAYBEL_6.th30.{u}) ∧ ((type_of% @WAYBEL_6.th33.{u}) ∧
    (type_of% @WAYBEL_6.th36.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL_6.th5.{u} (And.intro @WAYBEL_6.th6.{u}
    @WAYBEL_6.th7.{u})) (And.intro @WAYBEL_6.th10.{u} (And.intro @WAYBEL_6.th11.{u}
    @WAYBEL_6.th12.{u}))) (And.intro (And.intro @WAYBEL_6.th16.{u} (And.intro @WAYBEL_6.th21.{u}
    @WAYBEL_6.th29.{u})) (And.intro @WAYBEL_6.th30.{u} (And.intro @WAYBEL_6.th33.{u}
    @WAYBEL_6.th36.{u}))))

/-- Conjunction of the 22 frontier theorems of WAYBEL_7. -/
theorem article_WAYBEL_7 : (((((type_of% @WAYBEL_7.th2.{u}) ∧
    (type_of% @WAYBEL_7.BoolePoset_isBoolean.{u})) ∧
    ((type_of% @WAYBEL_7.exists_nonTrivial_Boolean_LATTICE.{u}) ∧ ((type_of% @WAYBEL_7.th10.{u}) ∧
    (type_of% @WAYBEL_7.exists_prime_Ideal.{u})))) ∧ (((type_of% @WAYBEL_7.th13.{u}) ∧
    ((type_of% @WAYBEL_7.th14.{u}) ∧ (type_of% @WAYBEL_7.exists_prime_Filter.{u}))) ∧
    ((type_of% @WAYBEL_7.th15.{u}) ∧ ((type_of% @WAYBEL_7.th18.{u}) ∧
    (type_of% @WAYBEL_7.th19.{u}))))) ∧ ((((type_of% @WAYBEL_7.ultra_isProper.{u}) ∧
    (type_of% @WAYBEL_7.exists_ultra_BoolePoset.{u})) ∧ ((type_of% @WAYBEL_7.th29.{u}) ∧
    ((type_of% @WAYBEL_7.th36.{u}) ∧ (type_of% @WAYBEL_7.th37.{u})))) ∧
    (((type_of% @WAYBEL_7.th38.{u}) ∧ ((type_of% @WAYBEL_7.th39.{u}) ∧
    (type_of% @WAYBEL_7.ARAbove_isUpper.{u}))) ∧ ((type_of% @WAYBEL_7.th40.{u}) ∧
    ((type_of% @WAYBEL_7.th42.{u}) ∧ (type_of% @WAYBEL_7.th43.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL_7.th2.{u} @WAYBEL_7.BoolePoset_isBoolean.{u})
    (And.intro @WAYBEL_7.exists_nonTrivial_Boolean_LATTICE.{u} (And.intro @WAYBEL_7.th10.{u}
    @WAYBEL_7.exists_prime_Ideal.{u}))) (And.intro (And.intro @WAYBEL_7.th13.{u} (And.intro
    @WAYBEL_7.th14.{u} @WAYBEL_7.exists_prime_Filter.{u})) (And.intro @WAYBEL_7.th15.{u} (And.intro
    @WAYBEL_7.th18.{u} @WAYBEL_7.th19.{u})))) (And.intro (And.intro (And.intro
    @WAYBEL_7.ultra_isProper.{u} @WAYBEL_7.exists_ultra_BoolePoset.{u}) (And.intro
    @WAYBEL_7.th29.{u} (And.intro @WAYBEL_7.th36.{u} @WAYBEL_7.th37.{u}))) (And.intro (And.intro
    @WAYBEL_7.th38.{u} (And.intro @WAYBEL_7.th39.{u} @WAYBEL_7.ARAbove_isUpper.{u})) (And.intro
    @WAYBEL_7.th40.{u} (And.intro @WAYBEL_7.th42.{u} @WAYBEL_7.th43.{u})))))

/-- Conjunction of the 13 frontier theorems of WAYBEL_8. -/
theorem article_WAYBEL_8 : ((((type_of% @WAYBEL_8.trivial_isArithmetic.{u}) ∧
    ((type_of% @WAYBEL_8.th8.{u}) ∧ (type_of% @WAYBEL_8.th9.{u}))) ∧ ((type_of% @WAYBEL_8.th10.{u})
    ∧ ((type_of% @WAYBEL_8.th11.{u}) ∧ (type_of% @WAYBEL_8.th12.{u})))) ∧
    (((type_of% @WAYBEL_8.th13.{u}) ∧ ((type_of% @WAYBEL_8.th14.{u}) ∧
    (type_of% @WAYBEL_8.th16.{u}))) ∧ (((type_of% @WAYBEL_8.th17.{u}) ∧
    (type_of% @WAYBEL_8.th18.{u})) ∧ ((type_of% @WAYBEL_8.th21.{u}) ∧
    (type_of% @WAYBEL_8.th22.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL_8.trivial_isArithmetic.{u} (And.intro @WAYBEL_8.th8.{u}
    @WAYBEL_8.th9.{u})) (And.intro @WAYBEL_8.th10.{u} (And.intro @WAYBEL_8.th11.{u}
    @WAYBEL_8.th12.{u}))) (And.intro (And.intro @WAYBEL_8.th13.{u} (And.intro @WAYBEL_8.th14.{u}
    @WAYBEL_8.th16.{u})) (And.intro (And.intro @WAYBEL_8.th17.{u} @WAYBEL_8.th18.{u}) (And.intro
    @WAYBEL_8.th21.{u} @WAYBEL_8.th22.{u}))))

/-- Conjunction of the 19 frontier theorems of WAYBEL_9. -/
theorem article_WAYBEL_9 : (((((type_of% @WAYBEL_9.th1.{u}) ∧ (type_of% @WAYBEL_9.th2.{u})) ∧
    ((type_of% @WAYBEL_9.th3.{u}) ∧ (type_of% @WAYBEL_9.lm1.{u}))) ∧ (((type_of% @WAYBEL_9.th4.{u})
    ∧ (type_of% @WAYBEL_9.lm2.{u})) ∧ ((type_of% @WAYBEL_9.th5.{u}) ∧ ((type_of% @WAYBEL_9.th6.{u})
    ∧ (type_of% @WAYBEL_9.th8.{u}))))) ∧ ((((type_of% @WAYBEL_9.th11.{u}) ∧
    (type_of% @WAYBEL_9.th12.{u})) ∧ ((type_of% @WAYBEL_9.th14.{u}) ∧ ((type_of% @WAYBEL_9.th16.{u})
    ∧ (type_of% @WAYBEL_9.th19.{u})))) ∧ (((type_of% @WAYBEL_9.th20.{u}) ∧
    (type_of% @WAYBEL_9.lm4.{u})) ∧ ((type_of% @WAYBEL_9.th23.{u}) ∧ ((type_of% @WAYBEL_9.th40.{u})
    ∧ (type_of% @WAYBEL_9.th41.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @WAYBEL_9.th1.{u} @WAYBEL_9.th2.{u}) (And.intro
    @WAYBEL_9.th3.{u} @WAYBEL_9.lm1.{u})) (And.intro (And.intro @WAYBEL_9.th4.{u} @WAYBEL_9.lm2.{u})
    (And.intro @WAYBEL_9.th5.{u} (And.intro @WAYBEL_9.th6.{u} @WAYBEL_9.th8.{u})))) (And.intro
    (And.intro (And.intro @WAYBEL_9.th11.{u} @WAYBEL_9.th12.{u}) (And.intro @WAYBEL_9.th14.{u}
    (And.intro @WAYBEL_9.th16.{u} @WAYBEL_9.th19.{u}))) (And.intro (And.intro @WAYBEL_9.th20.{u}
    @WAYBEL_9.lm4.{u}) (And.intro @WAYBEL_9.th23.{u} (And.intro @WAYBEL_9.th40.{u}
    @WAYBEL_9.th41.{u})))))

/-- Conjunction of the 10 frontier theorems of WAYBEL11. -/
theorem article_WAYBEL11 : ((((type_of% @WAYBEL11.th1.{u}) ∧ (type_of% @WAYBEL11.th2.{u})) ∧
    ((type_of% @WAYBEL11.th3.{u}) ∧ ((type_of% @WAYBEL11.th4.{u}) ∧ (type_of% @WAYBEL11.th14.{u}))))
    ∧ (((type_of% @WAYBEL11.th35.{u}) ∧ (type_of% @WAYBEL11.th38.{u})) ∧
    ((type_of% @WAYBEL11.th40.{u}) ∧ ((type_of% @WAYBEL11.th44.{u}) ∧
    (type_of% @WAYBEL11.th48.{u}))))) :=
  (And.intro (And.intro (And.intro @WAYBEL11.th1.{u} @WAYBEL11.th2.{u}) (And.intro @WAYBEL11.th3.{u}
    (And.intro @WAYBEL11.th4.{u} @WAYBEL11.th14.{u}))) (And.intro (And.intro @WAYBEL11.th35.{u}
    @WAYBEL11.th38.{u}) (And.intro @WAYBEL11.th40.{u} (And.intro @WAYBEL11.th44.{u}
    @WAYBEL11.th48.{u}))))

/-- Conjunction of the 32 frontier theorems of YELLOW_9. -/
theorem article_YELLOW_9 : ((((((type_of% @YELLOW_9.th1.{u}) ∧ (type_of% @YELLOW_9.th5.{u})) ∧
    ((type_of% @YELLOW_9.th6.{u}) ∧ (type_of% @YELLOW_9.th8.{u}))) ∧ (((type_of% @YELLOW_9.th10.{u})
    ∧ (type_of% @YELLOW_9.th11.{u})) ∧ ((type_of% @YELLOW_9.th14.{u}) ∧
    (type_of% @YELLOW_9.th16.{u})))) ∧ ((((type_of% @YELLOW_9.th17.{u}) ∧
    (type_of% @YELLOW_9.th18.{u})) ∧ ((type_of% @YELLOW_9.th20.{u}) ∧
    (type_of% @YELLOW_9.th27.{u}))) ∧ (((type_of% @YELLOW_9.th28.{u}) ∧
    (type_of% @YELLOW_9.th29.{u})) ∧ ((type_of% @YELLOW_9.th30.{u}) ∧
    (type_of% @YELLOW_9.th34.{u}))))) ∧ (((((type_of% @YELLOW_9.th36.{u}) ∧
    (type_of% @YELLOW_9.th38.{u})) ∧ ((type_of% @YELLOW_9.th39.{u}) ∧
    (type_of% @YELLOW_9.th42.{u}))) ∧ (((type_of% @YELLOW_9.th43.{u}) ∧
    (type_of% @YELLOW_9.th45.{u})) ∧ ((type_of% @YELLOW_9.th46.{u}) ∧
    (type_of% @YELLOW_9.th47.{u})))) ∧ ((((type_of% @YELLOW_9.th48.{u}) ∧
    (type_of% @YELLOW_9.th49.{u})) ∧ ((type_of% @YELLOW_9.th50.{u}) ∧
    (type_of% @YELLOW_9.th52.{u}))) ∧ (((type_of% @YELLOW_9.th53.{u}) ∧
    (type_of% @YELLOW_9.th54.{u})) ∧ ((type_of% @YELLOW_9.th56.{u}) ∧
    (type_of% @YELLOW_9.th61.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro @YELLOW_9.th1.{u} @YELLOW_9.th5.{u})
    (And.intro @YELLOW_9.th6.{u} @YELLOW_9.th8.{u})) (And.intro (And.intro @YELLOW_9.th10.{u}
    @YELLOW_9.th11.{u}) (And.intro @YELLOW_9.th14.{u} @YELLOW_9.th16.{u}))) (And.intro (And.intro
    (And.intro @YELLOW_9.th17.{u} @YELLOW_9.th18.{u}) (And.intro @YELLOW_9.th20.{u}
    @YELLOW_9.th27.{u})) (And.intro (And.intro @YELLOW_9.th28.{u} @YELLOW_9.th29.{u}) (And.intro
    @YELLOW_9.th30.{u} @YELLOW_9.th34.{u})))) (And.intro (And.intro (And.intro (And.intro
    @YELLOW_9.th36.{u} @YELLOW_9.th38.{u}) (And.intro @YELLOW_9.th39.{u} @YELLOW_9.th42.{u}))
    (And.intro (And.intro @YELLOW_9.th43.{u} @YELLOW_9.th45.{u}) (And.intro @YELLOW_9.th46.{u}
    @YELLOW_9.th47.{u}))) (And.intro (And.intro (And.intro @YELLOW_9.th48.{u} @YELLOW_9.th49.{u})
    (And.intro @YELLOW_9.th50.{u} @YELLOW_9.th52.{u})) (And.intro (And.intro @YELLOW_9.th53.{u}
    @YELLOW_9.th54.{u}) (And.intro @YELLOW_9.th56.{u} @YELLOW_9.th61.{u})))))

/-- Conjunction of the 27 frontier theorems of TOPGRP_1. -/
theorem article_TOPGRP_1 : (((((type_of% @TOPGRP_1.th1.{u}) ∧ ((type_of% @TOPGRP_1.th2.{u}) ∧
    (type_of% @TOPGRP_1.th5.{u}))) ∧ ((type_of% @TOPGRP_1.th6.{u}) ∧ ((type_of% @TOPGRP_1.th9.{u}) ∧
    (type_of% @TOPGRP_1.th15.{u})))) ∧ (((type_of% @TOPGRP_1.th21.{u}) ∧
    ((type_of% @TOPGRP_1.th22.{u}) ∧ (type_of% @TOPGRP_1.th23.{u}))) ∧
    (((type_of% @TOPGRP_1.th27.{u}) ∧ (type_of% @TOPGRP_1.th29.{u})) ∧
    ((type_of% @TOPGRP_1.th30.{u}) ∧ (type_of% @TOPGRP_1.th34.{u}))))) ∧
    ((((type_of% @TOPGRP_1.th35.{u}) ∧ ((type_of% @TOPGRP_1.th42.{u}) ∧
    (type_of% @TOPGRP_1.th46.{u}))) ∧ (((type_of% @TOPGRP_1.th47.{u}) ∧
    (type_of% @TOPGRP_1.th48.{u})) ∧ ((type_of% @TOPGRP_1.th52.{u}) ∧
    (type_of% @TOPGRP_1.th53.{u})))) ∧ (((type_of% @TOPGRP_1.th54.{u}) ∧
    ((type_of% @TOPGRP_1.th56.{u}) ∧ (type_of% @TOPGRP_1.th57.{u}))) ∧
    (((type_of% @TOPGRP_1.th58.{u}) ∧ (type_of% @TOPGRP_1.th59.{u})) ∧
    ((type_of% @TOPGRP_1.th60.{u}) ∧ (type_of% @TOPGRP_1.th61.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @TOPGRP_1.th1.{u} (And.intro @TOPGRP_1.th2.{u}
    @TOPGRP_1.th5.{u})) (And.intro @TOPGRP_1.th6.{u} (And.intro @TOPGRP_1.th9.{u}
    @TOPGRP_1.th15.{u}))) (And.intro (And.intro @TOPGRP_1.th21.{u} (And.intro @TOPGRP_1.th22.{u}
    @TOPGRP_1.th23.{u})) (And.intro (And.intro @TOPGRP_1.th27.{u} @TOPGRP_1.th29.{u}) (And.intro
    @TOPGRP_1.th30.{u} @TOPGRP_1.th34.{u})))) (And.intro (And.intro (And.intro @TOPGRP_1.th35.{u}
    (And.intro @TOPGRP_1.th42.{u} @TOPGRP_1.th46.{u})) (And.intro (And.intro @TOPGRP_1.th47.{u}
    @TOPGRP_1.th48.{u}) (And.intro @TOPGRP_1.th52.{u} @TOPGRP_1.th53.{u}))) (And.intro (And.intro
    @TOPGRP_1.th54.{u} (And.intro @TOPGRP_1.th56.{u} @TOPGRP_1.th57.{u})) (And.intro (And.intro
    @TOPGRP_1.th58.{u} @TOPGRP_1.th59.{u}) (And.intro @TOPGRP_1.th60.{u} @TOPGRP_1.th61.{u})))))

/-- Conjunction of the 28 frontier theorems of RUSUB_5. -/
theorem article_RUSUB_5 : (((((type_of% @RUSUB_5.th1.{u}) ∧ ((type_of% @RUSUB_5.th6.{u}) ∧
    (type_of% @RUSUB_5.th7.{u}))) ∧ (((type_of% @RUSUB_5.th8.{u}) ∧ (type_of% @RUSUB_5.th10.{u})) ∧
    ((type_of% @RUSUB_5.th12.{u}) ∧ (type_of% @RUSUB_5.th20.{u})))) ∧
    (((type_of% @RUSUB_5.OrtCompSub_isSubspace.{u}) ∧ ((type_of% @RUSUB_5.th21.{u}) ∧
    (type_of% @RUSUB_5.th22.{u}))) ∧ (((type_of% @RUSUB_5.th23.{u}) ∧ (type_of% @RUSUB_5.th24.{u}))
    ∧ ((type_of% @RUSUB_5.th27.{u}) ∧ (type_of% @RUSUB_5.th28.{u}))))) ∧
    ((((type_of% @RUSUB_5.th30.{u}) ∧ ((type_of% @RUSUB_5.th31.{u}) ∧ (type_of% @RUSUB_5.th32.{u})))
    ∧ (((type_of% @RUSUB_5.th36.{u}) ∧ (type_of% @RUSUB_5.th42.{u})) ∧ ((type_of% @RUSUB_5.th43.{u})
    ∧ (type_of% @RUSUB_5.th44.{u})))) ∧ (((type_of% @RUSUB_5.th46.{u}) ∧
    ((type_of% @RUSUB_5.th47.{u}) ∧ (type_of% @RUSUB_5.th48.{u}))) ∧ (((type_of% @RUSUB_5.th49.{u})
    ∧ (type_of% @RUSUB_5.th51.{u})) ∧ ((type_of% @RUSUB_5.th52.{u}) ∧
    (type_of% @RUSUB_5.th54.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @RUSUB_5.th1.{u} (And.intro @RUSUB_5.th6.{u}
    @RUSUB_5.th7.{u})) (And.intro (And.intro @RUSUB_5.th8.{u} @RUSUB_5.th10.{u}) (And.intro
    @RUSUB_5.th12.{u} @RUSUB_5.th20.{u}))) (And.intro (And.intro @RUSUB_5.OrtCompSub_isSubspace.{u}
    (And.intro @RUSUB_5.th21.{u} @RUSUB_5.th22.{u})) (And.intro (And.intro @RUSUB_5.th23.{u}
    @RUSUB_5.th24.{u}) (And.intro @RUSUB_5.th27.{u} @RUSUB_5.th28.{u})))) (And.intro (And.intro
    (And.intro @RUSUB_5.th30.{u} (And.intro @RUSUB_5.th31.{u} @RUSUB_5.th32.{u})) (And.intro
    (And.intro @RUSUB_5.th36.{u} @RUSUB_5.th42.{u}) (And.intro @RUSUB_5.th43.{u}
    @RUSUB_5.th44.{u}))) (And.intro (And.intro @RUSUB_5.th46.{u} (And.intro @RUSUB_5.th47.{u}
    @RUSUB_5.th48.{u})) (And.intro (And.intro @RUSUB_5.th49.{u} @RUSUB_5.th51.{u}) (And.intro
    @RUSUB_5.th52.{u} @RUSUB_5.th54.{u})))))

/-- Conjunction of the 29 frontier theorems of CONVEX1. -/
theorem article_CONVEX1 : (((((type_of% @CONVEX1.th3.{u}) ∧ ((type_of% @CONVEX1.th5.{u}) ∧
    (type_of% @CONVEX1.th6.{u}))) ∧ (((type_of% @CONVEX1.th7.{u}) ∧ (type_of% @CONVEX1.th8.{u})) ∧
    ((type_of% @CONVEX1.th13.{u}) ∧ (type_of% @CONVEX1.th14.{u})))) ∧ (((type_of% @CONVEX1.th16.{u})
    ∧ ((type_of% @CONVEX1.th17.{u}) ∧ (type_of% @CONVEX1.th18.{u}))) ∧
    (((type_of% @CONVEX1.th19.{u}) ∧ (type_of% @CONVEX1.th20.{u})) ∧ ((type_of% @CONVEX1.th22.{u}) ∧
    (type_of% @CONVEX1.th23.{u}))))) ∧ ((((type_of% @CONVEX1.th24.{u}) ∧
    ((type_of% @CONVEX1.th25.{u}) ∧ (type_of% @CONVEX1.th26.{u}))) ∧ (((type_of% @CONVEX1.th27.{u})
    ∧ (type_of% @CONVEX1.th28.{u})) ∧ ((type_of% @CONVEX1.th29.{u}) ∧
    (type_of% @CONVEX1.th31.{u})))) ∧ ((((type_of% @CONVEX1.th32.{u}) ∧
    (type_of% @CONVEX1.th35.{u})) ∧ ((type_of% @CONVEX1.th36.{u}) ∧ (type_of% @CONVEX1.th37.{u}))) ∧
    (((type_of% @CONVEX1.th38.{u}) ∧ (type_of% @CONVEX1.th39.{u})) ∧ ((type_of% @CONVEX1.th40.{u}) ∧
    (type_of% @CONVEX1.th41.{u})))))) :=
  (And.intro (And.intro (And.intro (And.intro @CONVEX1.th3.{u} (And.intro @CONVEX1.th5.{u}
    @CONVEX1.th6.{u})) (And.intro (And.intro @CONVEX1.th7.{u} @CONVEX1.th8.{u}) (And.intro
    @CONVEX1.th13.{u} @CONVEX1.th14.{u}))) (And.intro (And.intro @CONVEX1.th16.{u} (And.intro
    @CONVEX1.th17.{u} @CONVEX1.th18.{u})) (And.intro (And.intro @CONVEX1.th19.{u} @CONVEX1.th20.{u})
    (And.intro @CONVEX1.th22.{u} @CONVEX1.th23.{u})))) (And.intro (And.intro (And.intro
    @CONVEX1.th24.{u} (And.intro @CONVEX1.th25.{u} @CONVEX1.th26.{u})) (And.intro (And.intro
    @CONVEX1.th27.{u} @CONVEX1.th28.{u}) (And.intro @CONVEX1.th29.{u} @CONVEX1.th31.{u})))
    (And.intro (And.intro (And.intro @CONVEX1.th32.{u} @CONVEX1.th35.{u}) (And.intro
    @CONVEX1.th36.{u} @CONVEX1.th37.{u})) (And.intro (And.intro @CONVEX1.th38.{u} @CONVEX1.th39.{u})
    (And.intro @CONVEX1.th40.{u} @CONVEX1.th41.{u})))))

/-- Conjunction of the 5 frontier theorems of MSAFREE. -/
theorem article_MSAFREE : (((type_of% @MSAFREE.th2.{u}) ∧ (type_of% @MSAFREE.th3.{u})) ∧
    ((type_of% @MSAFREE.th13.{u}) ∧ ((type_of% @MSAFREE.th15.{u}) ∧ (type_of% @MSAFREE.th19.{u}))))
    :=
  (And.intro (And.intro @MSAFREE.th2.{u} @MSAFREE.th3.{u}) (And.intro @MSAFREE.th13.{u} (And.intro
    @MSAFREE.th15.{u} @MSAFREE.th19.{u})))

/-- Conjunction of the 6 frontier theorems of MSUALG_4. -/
theorem article_MSUALG_4 : (((type_of% @MSUALG_4.th1.{u}) ∧
    ((type_of% @MSUALG_4.QuotResAt_apply.{u}) ∧ (type_of% @MSUALG_4.QuotResAt_isFunctionOf.{u}))) ∧
    ((type_of% @MSUALG_4.QuotArgsAt_apply.{u}) ∧ ((type_of% @MSUALG_4.QuotArgsAt_isFunctionOf.{u}) ∧
    (type_of% @MSUALG_4.th6.{u})))) :=
  (And.intro (And.intro @MSUALG_4.th1.{u} (And.intro @MSUALG_4.QuotResAt_apply.{u}
    @MSUALG_4.QuotResAt_isFunctionOf.{u})) (And.intro @MSUALG_4.QuotArgsAt_apply.{u} (And.intro
    @MSUALG_4.QuotArgsAt_isFunctionOf.{u} @MSUALG_4.th6.{u})))

end MizarCCL.Capstone
