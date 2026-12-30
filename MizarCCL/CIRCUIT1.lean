module

public import MizarCCL.TARSKI
public import MizarCCL.XBOOLE_0
public import MizarCCL.XBOOLE_1
public import MizarCCL.ZFMISC_1
public import MizarCCL.SUBSET_1
public import MizarCCL.NUMBERS
public import MizarCCL.ORDINAL1
public import MizarCCL.ARYTM_0
public import MizarCCL.XCMPLX_0
public import MizarCCL.XREAL_0
public import MizarCCL.XREAL_1
public import MizarCCL.XXREAL_0
public import MizarCCL.XXREAL_2
public import MizarCCL.NAT_1
public import MizarCCL.XTUPLE_0
public import MizarCCL.RELAT_1
public import MizarCCL.FUNCT_1
public import MizarCCL.PARTFUN1
public import MizarCCL.FUNCT_2
public import MizarCCL.FUNCT_3
public import MizarCCL.FUNCOP_1
public import MizarCCL.FUNCT_6
public import MizarCCL.FINSET_1
public import MizarCCL.CARD_1
public import MizarCCL.CARD_3
public import MizarCCL.FINSEQ_1
public import MizarCCL.FINSEQ_2
public import MizarCCL.TREES_1
public import MizarCCL.TREES_2
public import MizarCCL.TREES_3
public import MizarCCL.TREES_4
public import MizarCCL.LANG1
public import MizarCCL.DTCONSTR
public import MizarCCL.PBOOLE
public import MizarCCL.STRUCT_0
public import MizarCCL.MSUALG_1
public import MizarCCL.MSUALG_2
public import MizarCCL.MSUALG_3
public import MizarCCL.MSAFREE
public import MizarCCL.MSAFREE2
public import MizarCCL.PRE_CIRC

@[expose] public section

/-!
# CIRCUIT1 — Introduction to Circuits, I

Translation of `vendor/mml/circuit1.miz` (Yatsuka Nakamura, Piotr Rudnicki,
Andrzej Trybulec, and Pauline N. Kawamoto, 1994).

- Circuits, constants, input functions, states, and `o depends_on_in s`
  (`isCircuit`, `SetConstants` `Def1`, `th1`, `isInputFuncs`, `th2`,
  `nthInputValues` `Def2`, `isState`, `th3`–`th4`, `dependsOnIn` `Def3`).
- Free environment trees and replacement (`th5`, cluster registrations, `th6`–`th9`).
- Size of vertices in a circuit (`FreeEnv_sort_isFinite`, `size` `Def4`, `th10`–`th16`).
- Depth of trees, vertices, and circuits (`depthTree` `Def5`, `depthVertex` `Def6`,
  `depthCircuit` `Def7`, `th17`–`th19`).
-/

namespace CIRCUIT1

universe u

attribute [local instance] Classical.propDecidable

private theorem eq_of_mem {X Y : TarskiSet.{u}} (h : ∀ x, x ∈ X ↔ x ∈ Y) : X = Y :=
  TARSKI.th1 h

private theorem not_mem_empty (x : TarskiSet.{u}) : x ∉ (∅ : TarskiSet.{u}) :=
  fun h => (XBOOLE_0.empty_iff x).mp h

private theorem exists_mem_of_ne_empty {X : TarskiSet.{u}} (h : X ≠ (∅ : TarskiSet.{u})) :
    ∃ x, x ∈ X :=
  Classical.byContradiction fun hall => h (XBOOLE_0.empty_eq hall)

private theorem one_isNat : ORDINAL1.isNatural (FUNCT_3.one : TarskiSet.{u}) := by
  have h1 : (FUNCT_3.one : TarskiSet.{u}) = ORDINAL1.succ (∅ : TarskiSet.{u}) := by
    apply eq_of_mem; intro z; rw [FUNCT_3.one, ORDINAL1.succ, XBOOLE_0.def3, TARSKI.def1]
    exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩
  rw [h1]; exact ORDINAL1.succ_isNatural ORDINAL1.empty_isNatural

private theorem nat_isReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XREAL_0.isReal n := NUMBERS.th19 n hn

private theorem nat_isExtReal {n : TarskiSet.{u}} (hn : ORDINAL1.isNatural n) :
    XXREAL_0.isExtReal n := XXREAL_0.real_isExtReal (nat_isReal hn)

private theorem alg_apply_ne {S : MSUALG_1.ManySortedSign.{u}} {A : MSUALG_1.MSAlgebra S}
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) {v : TarskiSet.{u}} (hv : v ∈ S.carrier) :
    FUNCT_1.apply A.Sorts v ≠ (∅ : TarskiSet.{u}) := by
  intro he
  exact hAne ((FUNCT_1.def3 A.sorts_ms.1.2).mpr ⟨v, A.sorts_ms.2.symm ▸ hv, he.symm⟩)



private theorem mem_FreeEnv_iff {S : MSUALG_1.ManySortedSign.{u}}
    (hSne : S.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : S.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra S} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {v e : TarskiSet.{u}} (hv : v ∈ S.carrier) :
    e ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v ↔
      e ∈ DTCONSTR.TS (MSAFREE.DTConMSA S A.Sorts) ∧
      ((∃ x, x ∈ FUNCT_1.apply A.Sorts v ∧ FUNCT_1.apply e ∅ = TARSKI.pair x v) ∨
       (∃ o, o ∈ S.carrier' ∧ FUNCT_1.apply e ∅ = TARSKI.pair o S.carrier ∧
         MSUALG_1.theResultSortOf S o = v)) := by
  change e ∈ FUNCT_1.apply (MSAFREE.FreeSort S A.Sorts) v ↔ _
  rw [MSAFREE.FreeSort_apply hv]
  exact MSAFREE.FreeSortAt_mem

/-! ## Section 1: Circuits, Constants, Input Functions, States (`Def1`–`Def3`, `Th1`–`Th4`) -/

/-- `CIRCUIT1:mode` — `Circuit of S`: a `finite-yielding` `MSAlgebra` over `S`. -/
def isCircuit {S : MSUALG_1.ManySortedSign.{u}} (A : MSUALG_1.MSAlgebra S) : Prop :=
  MSAFREE2.isFiniteYieldingAlg A

/-- Helper: for a `Circuit-like` sign `IIG` and `v ∈ SortsWithConstants IIG`,
    `Constants(SCS, v)` is a singleton. -/
private theorem ConstantsAt_unique {IIG : MSUALG_1.ManySortedSign.{u}}
    (hCL : MSAFREE2.isCircuitLike IIG)
    {SCS : MSUALG_1.MSAlgebra IIG}
    {v e1 e2 : TarskiSet.{u}}
    (h1 : e1 ∈ MSUALG_2.ConstantsAt SCS v) (h2 : e2 ∈ MSUALG_2.ConstantsAt SCS v) :
    e1 = e2 := by
  rcases (MSUALG_2.def3.mp h1).2 with ⟨o1, ho1, har1, hres1, he1⟩
  rcases (MSUALG_2.def3.mp h2).2 with ⟨o2, ho2, _, hres2, he2⟩
  have ho_eq : o1 = o2 := hCL o1 o2 ho1 ho2 (hres1.trans hres2.symm)
  subst ho_eq
  have hArgs_eq : MSUALG_1.Args o1 SCS = TARSKI.singleton (∅ : TarskiSet.{u}) := by
    rw [MSUALG_1.Args_eq ho1, har1]
    have hcomp0 : RELAT_1.comp (∅ : TarskiSet.{u}) SCS.Sorts = (∅ : TarskiSet.{u}) :=
      RELAT_1.th41 (RELAT_1.comp_isRelation ∅ SCS.Sorts)
        (Or.inl (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => not_mem_empty x
          (RELAT_1.th38.1 ▸ ((FUNCT_1.th11 FUNCT_1.empty_isFunction.2).mp hx).1)))
    rw [hcomp0, CARD_3.th10]
  have hden := MSUALG_1.Den_isFunctionOf (A := SCS) ho1
  have hdom_sub : RELAT_1.dom (MSUALG_1.Den o1 SCS) ⊆ TARSKI.singleton (∅ : TarskiSet.{u}) :=
    hArgs_eq ▸ FUNCT_2.functionOf_dom_sub hden
  rcases (FUNCT_1.def3 hden.1.1.2).mp he1 with ⟨x1, hx1, rfl⟩
  rcases (FUNCT_1.def3 hden.1.1.2).mp he2 with ⟨x2, hx2, rfl⟩
  rw [(TARSKI.def1 _ _).mp (hdom_sub x1 hx1), (TARSKI.def1 _ _).mp (hdom_sub x2 hx2)]

/-- `CIRCUIT1:def 1` — `Set-Constants SCS`: the `ManySortedSet` of `SortsWithConstants IIG`
    picking the unique constant at each sort with constants. -/
noncomputable def SetConstants {IIG : MSUALG_1.ManySortedSign.{u}}
    (SCS : MSUALG_1.MSAlgebra IIG) : TarskiSet.{u} :=
  PBOOLE.msLambda (MSAFREE2.SortsWithConstants IIG)
    (fun v => if h : ∃ e, e ∈ MSUALG_2.ConstantsAt SCS v then Classical.choose h else ∅)

/-- Specification for `CIRCUIT1:def 1`. -/
theorem def1 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u}))
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted) :
    PBOOLE.isManySortedSet (MSAFREE2.SortsWithConstants IIG) (SetConstants SCS) ∧
    ∀ v, v ∈ RELAT_1.dom (SetConstants SCS) →
      FUNCT_1.apply (SetConstants SCS) v ∈ MSUALG_2.ConstantsAt SCS v := by
  have hms : PBOOLE.isManySortedSet (MSAFREE2.SortsWithConstants IIG) (SetConstants SCS) :=
    PBOOLE.msLambda_isManySortedSet (MSAFREE2.SortsWithConstants IIG) _
  refine ⟨hms, fun v hv => ?_⟩
  rw [hms.2] at hv
  have hvS : v ∈ IIG.carrier := MSAFREE2.SortsWithConstants_subset IIG v hv
  have hwc : MSUALG_2.isWithConstOp IIG v := by
    unfold MSAFREE2.SortsWithConstants at hv
    split at hv
    · exact ((AXIOMS.sep_iff _ _ _).mp hv).2
    · exact (not_mem_empty v hv).elim
  rcases hwc with ⟨o, ho, har, hres⟩
  have hArgs_eq : MSUALG_1.Args o SCS = TARSKI.singleton (∅ : TarskiSet.{u}) := by
    rw [MSUALG_1.Args_eq ho, har]
    have hcomp0 : RELAT_1.comp (∅ : TarskiSet.{u}) SCS.Sorts = (∅ : TarskiSet.{u}) :=
      RELAT_1.th41 (RELAT_1.comp_isRelation ∅ SCS.Sorts)
        (Or.inl (XBOOLE_0.empty_eq fun ⟨x, hx⟩ => not_mem_empty x
          (RELAT_1.th38.1 ▸ ((FUNCT_1.th11 FUNCT_1.empty_isFunction.2).mp hx).1)))
    rw [hcomp0, CARD_3.th10]
  have hden := MSUALG_1.Den_isFunctionOf (A := SCS) ho
  have hres_eq := MSUALG_1.Result_eq (A := SCS) hSne ho
  have hres_ne : MSUALG_1.Result o SCS ≠ (∅ : TarskiSet.{u}) :=
    hres_eq ▸ hres ▸ alg_apply_ne hAne hvS
  have h0dom : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (MSUALG_1.Den o SCS) := by
    rw [hden.2.1 hres_ne, hArgs_eq]; exact (TARSKI.def1 _ _).mpr rfl
  have hex : ∃ e, e ∈ MSUALG_2.ConstantsAt SCS v :=
    ⟨FUNCT_1.apply (MSUALG_1.Den o SCS) ∅, MSUALG_2.def3.mpr
      ⟨hres ▸ hres_eq ▸ FUNCT_2.th5 hden hres_ne (hArgs_eq.symm ▸ (TARSKI.def1 _ _).mpr rfl),
       o, ho, har, hres, (FUNCT_1.def3 hden.1.1.2).mpr ⟨∅, h0dom, rfl⟩⟩⟩
  unfold SetConstants
  rw [PBOOLE.msLambda_apply _ hv, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- `CIRCUIT1:1` (`Th1`) — for `v ∈ SortsWithConstants IIG` and `e ∈ Constants(SCS, v)`,
    `(Set-Constants SCS).v = e`. -/
theorem th1 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u}))
    (hCL : MSAFREE2.isCircuitLike IIG)
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted)
    {v e : TarskiSet.{u}} (hv : v ∈ MSAFREE2.SortsWithConstants IIG)
    (he : e ∈ MSUALG_2.ConstantsAt SCS v) :
    FUNCT_1.apply (SetConstants SCS) v = e := by
  have hd := def1 hSne hAne
  exact ConstantsAt_unique hCL (hd.2 v (hd.1.2.symm ▸ hv)) he

/-- `CIRCUIT1:mode` — `InputFuncs of CS`: `ManySortedFunction` from `(InputVertices IIG) --> NAT`
    to `CS.Sorts | InputVertices IIG`. -/
def isInputFuncs {IIG : MSUALG_1.ManySortedSign.{u}} (CS : MSUALG_1.MSAlgebra IIG)
    (InpFs : TarskiSet.{u}) : Prop :=
  PBOOLE.isManySortedFunctionOf (MSAFREE2.InputVertices IIG)
    (FUNCOP_1.mapsTo (MSAFREE2.InputVertices IIG) NUMBERS.NAT)
    (RELAT_1.restrict CS.Sorts (MSAFREE2.InputVertices IIG)) InpFs

/-- `CIRCUIT1:2` (`Th2`) — if `IIG is with_input_V`, `InpFs : InputFuncs of SCS`, and `n ∈ NAT`,
    then `(commute InpFs).n` is `InputValues of SCS`. -/
theorem th2 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hInpV : MSAFREE2.isWithInputV IIG)
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted)
    {InpFs n : TarskiSet.{u}} (hInp : isInputFuncs SCS InpFs)
    (hn : ORDINAL1.isNatural n) :
    MSAFREE2.isInputValues SCS (FUNCT_1.apply (FUNCT_6.commute InpFs) n) := by
  have hNatNe : (NUMBERS.NAT : TarskiSet.{u}) ≠ (∅ : TarskiSet.{u}) :=
    fun h => not_mem_empty ∅ (h ▸ (ORDINAL1.def12 ∅).mp ORDINAL1.empty_isNatural)
  have hC : PBOOLE.isManySortedSet (MSAFREE2.InputVertices IIG)
      (RELAT_1.restrict SCS.Sorts (MSAFREE2.InputVertices IIG)) :=
    ⟨FUNCT_1.restrict_isFunction SCS.sorts_ms.1,
      by rw [RELAT_1.th61, SCS.sorts_ms.2, XBOOLE_0.inter_comm]
         exact XBOOLE_1.th28 (MSAFREE2.InputVertices_subset IIG)⟩
  have hCne : ∀ a, a ∈ MSAFREE2.InputVertices IIG →
      FUNCT_1.apply (RELAT_1.restrict SCS.Sorts (MSAFREE2.InputVertices IIG)) a ≠ (∅ : TarskiSet.{u}) := by
    intro a ha
    rw [FUNCT_1.th49 SCS.sorts_ms.1.2 ha]
    exact alg_apply_ne hAne (MSAFREE2.InputVertices_subset IIG a ha)
  obtain ⟨c, hcms, hceq, hcmem⟩ := PRE_CIRC.th7 hInpV hNatNe hC hCne hInp ((ORDINAL1.def12 n).mp hn)
  rw [← hceq]
  refine ⟨hcms, fun v hv => ?_⟩
  rcases (CARD_3.def5 hC.1 c).mp hcmem with ⟨g, _, rfl, _, hmem⟩
  have hm := hmem v (hC.2.symm ▸ hv)
  rwa [FUNCT_1.th49 SCS.sorts_ms.1.2 hv] at hm

/-- `CIRCUIT1:def 2` — `n-th_InputValues InpFs = (commute InpFs).n`. -/
noncomputable def nthInputValues (n InpFs : TarskiSet.{u}) : TarskiSet.{u} :=
  FUNCT_1.apply (FUNCT_6.commute InpFs) n

/-- `CIRCUIT1:mode` — `State of SCS`: an element of `product SCS.Sorts`. -/
def isState {IIG : MSUALG_1.ManySortedSign.{u}} (SCS : MSUALG_1.MSAlgebra IIG)
    (s : TarskiSet.{u}) : Prop :=
  s ∈ CARD_3.product SCS.Sorts

/-- `CIRCUIT1:3` (`Th3`) — for `s : State of SCS`, `dom s = IIG.carrier`. -/
theorem th3 {IIG : MSUALG_1.ManySortedSign.{u}} {SCS : MSUALG_1.MSAlgebra IIG}
    {s : TarskiSet.{u}} (hs : isState SCS s) :
    FUNCT_1.isFunction s ∧ RELAT_1.dom s = IIG.carrier := by
  rcases (CARD_3.def5 SCS.sorts_ms.1 s).mp hs with ⟨g, hgf, rfl, hdom, _⟩
  exact ⟨hgf, hdom.trans SCS.sorts_ms.2⟩

/-- `CIRCUIT1:4` (`Th4`) — for `s : State of SCS` and `v ∈ IIG.carrier`, `s.v ∈ SCS.Sorts.v`. -/
theorem th4 {IIG : MSUALG_1.ManySortedSign.{u}} {SCS : MSUALG_1.MSAlgebra IIG}
    {s v : TarskiSet.{u}} (hs : isState SCS s) (hv : v ∈ IIG.carrier) :
    FUNCT_1.apply s v ∈ FUNCT_1.apply SCS.Sorts v := by
  rcases (CARD_3.def5 SCS.sorts_ms.1 s).mp hs with ⟨g, _, rfl, _, hmem⟩
  exact hmem v (SCS.sorts_ms.2.symm ▸ hv)

/-- `CIRCUIT1:def 3` — `o depends_on_in s = s * (the_arity_of o)` (i.e. `RELAT_1.comp (theArityOf IIG o) s`). -/
noncomputable def dependsOnIn (IIG : MSUALG_1.ManySortedSign.{u}) (o s : TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.comp (MSUALG_1.theArityOf IIG o) s

/-- Coherence for `CIRCUIT1:def 3`: `o depends_on_in s ∈ Args(o, SCS)`. -/
theorem dependsOnIn_mem_Args {IIG : MSUALG_1.ManySortedSign.{u}}
    {SCS : MSUALG_1.MSAlgebra IIG} {s o : TarskiSet.{u}}
    (hs : isState SCS s) (ho : o ∈ IIG.carrier') :
    dependsOnIn IIG o s ∈ MSUALG_1.Args o SCS := by
  have ⟨hsfun, hsdom⟩ := th3 hs
  have har : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf IIG o) SCS.Sorts) :=
    FUNCT_1.comp_isFunction har.1.1 SCS.sorts_ms.1
  have hdom_comp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf IIG o) SCS.Sorts) =
      RELAT_1.dom (MSUALG_1.theArityOf IIG o) :=
    RELAT_1.th27 (SCS.sorts_ms.2.symm ▸ har.2)
  have hdom_dep : RELAT_1.dom (dependsOnIn IIG o s) = RELAT_1.dom (MSUALG_1.theArityOf IIG o) :=
    RELAT_1.th27 (hsdom.symm ▸ har.2)
  rw [MSUALG_1.Args_eq ho]
  refine (CARD_3.def5 hcomp_fun (dependsOnIn IIG o s)).mpr
    ⟨dependsOnIn IIG o s, FUNCT_1.comp_isFunction har.1.1 hsfun, rfl,
      hdom_dep.trans hdom_comp.symm, fun k hk => ?_⟩
  rw [hdom_comp] at hk
  unfold dependsOnIn
  rw [FUNCT_1.th12 har.1.1.2 hsfun.2 (hdom_dep.symm ▸ hk),
      FUNCT_1.th12 har.1.1.2 SCS.sorts_ms.1.2 (hdom_comp.symm ▸ hk)]
  exact th4 hs (har.2 _ ((FUNCT_1.def3 har.1.1.2).mpr ⟨k, hk, rfl⟩))

/-! ## Section 2: Free Environment Trees and Replacement (`Th5`–`Th9`) -/

/-- Cluster registrations (`CIRCUIT1`): every element of `(FreeEnv SCS).Sorts.v` is a finite,
    non-empty, function-like, relation-like decorated tree. -/
theorem FreeEnv_elem_attrs {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted)
    {v e : TarskiSet.{u}} (hv : v ∈ IIG.carrier)
    (he : e ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts v) :
    FINSET_1.isFinite e ∧ e ≠ (∅ : TarskiSet.{u}) ∧ FUNCT_1.isFunction e ∧ TREES_2.isDecoratedTree e :=
  MSAFREE2.FreeMSA_elem_attrs hSne hvoid SCS.sorts_ms hAne hv he

/-- `CIRCUIT1:5` (`Th5`) — if `v ∈ InnerVertices IIG` and `e1 = [action_at v, IIG.carrier]-tree q1`,
    then for `k ∈ dom q1`, `q1.k ∈ (FreeEnv SCS).Sorts.w → w = (the_arity_of action_at v).k`. -/
theorem th5 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (_hCL : MSAFREE2.isCircuitLike IIG)
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted)
    {v w e1 q1 k : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG) (hw : w ∈ IIG.carrier)
    (he1 : e1 ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts v)
    (hq1_fs : FINSEQ_1.isFinSequence q1) (hq1_dt : TREES_3.isDTreeYielding q1)
    (he1_eq : e1 = TREES_4.joinDTree (MSAFREE.Sym IIG (MSAFREE2.actionAt hSne hv)) q1)
    (hk : ORDINAL1.isNatural k) (hk_dom : k ∈ RELAT_1.dom q1)
    (hqk_w : FUNCT_1.apply q1 k ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts w) :
    w = FUNCT_1.apply (MSUALG_1.theArityOf IIG (MSAFREE2.actionAt hSne hv)) k := by
  let o := MSAFREE2.actionAt hSne hv
  have ⟨ho, hres⟩ := MSAFREE2.actionAt_spec hSne hv
  have he1_res : TREES_4.joinDTree (MSAFREE.Sym IIG o) q1 ∈
      FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid SCS.sorts_ms hAne).Sorts (MSUALG_1.theResultSortOf IIG o) := by
    rw [hres, ← he1_eq]; exact he1
  have hlen := MSAFREE2.th10 hSne hvoid SCS.sorts_ms hAne ho hq1_fs hq1_dt he1_res
  have har : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hk_ar : k ∈ RELAT_1.dom (MSUALG_1.theArityOf IIG o) := by
    rw [← FINSEQ_1.def3 har.1, ← hlen, FINSEQ_1.def3 hq1_fs]; exact hk_dom
  have hqk_ar := MSAFREE2.th11 hSne hvoid SCS.sorts_ms hAne ho hq1_fs hq1_dt he1_res k hk hk_ar
  have hwk : FUNCT_1.apply (MSUALG_1.theArityOf IIG o) k ∈ IIG.carrier :=
    har.2 _ ((FUNCT_1.def3 har.1.1.2).mpr ⟨k, hk_ar, rfl⟩)
  -- Two distinct sorts of FreeMSA X are disjoint!
  have h1 := (mem_FreeEnv_iff hSne hvoid hAne hw).mp hqk_w
  have h2 := (mem_FreeEnv_iff hSne hvoid hAne hwk).mp hqk_ar
  rcases h1.2 with ⟨x1, _, hr1⟩ | ⟨o1, _, hr1, hres1⟩
  · rcases h2.2 with ⟨x2, _, hr2⟩ | ⟨o2, _, hr2, _⟩
    · exact (TARSKI.pair_inj.mp (hr1.symm.trans hr2)).2
    · exfalso
      have hwc : w = IIG.carrier := (TARSKI.pair_inj.mp (hr1.symm.trans hr2)).2
      rw [hwc] at hw
      obtain ⟨y, hy, hdisj⟩ := TARSKI.regularity ((TARSKI.def1 IIG.carrier IIG.carrier).mpr rfl)
      rw [(TARSKI.def1 _ y).mp hy] at hdisj
      exact hdisj ⟨IIG.carrier, (TARSKI.def1 _ _).mpr rfl, hw⟩
  · rcases h2.2 with ⟨x2, _, hr2⟩ | ⟨o2, _, hr2, hres2⟩
    · exfalso
      have hwc : IIG.carrier = FUNCT_1.apply (MSUALG_1.theArityOf IIG o) k :=
        (TARSKI.pair_inj.mp (hr1.symm.trans hr2)).2
      rw [← hwc] at hwk
      obtain ⟨y, hy, hdisj⟩ := TARSKI.regularity ((TARSKI.def1 IIG.carrier IIG.carrier).mpr rfl)
      rw [(TARSKI.def1 _ y).mp hy] at hdisj
      exact hdisj ⟨IIG.carrier, (TARSKI.def1 _ _).mpr rfl, hwk⟩
    · have ho12 : o1 = o2 := (TARSKI.pair_inj.mp (hr1.symm.trans hr2)).1
      rw [← hres1, ho12, hres2]

/-- `CIRCUIT1:6` (`Th6`) — replacing the `(k1+1)`-th child of `e1 = [action_at v, IIG.carrier]-tree q1`
    with `e2 ∈ (FreeEnv SCS).Sorts.w` stays in `(FreeEnv SCS).Sorts.v`. -/
theorem th6 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hCL : MSAFREE2.isCircuitLike IIG)
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted)
    {v w e1 e2 q1 k1 : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG) (hw : w ∈ IIG.carrier)
    (he1 : e1 ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts v)
    (he2 : e2 ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts w)
    (hq1_fs : FINSEQ_1.isFinSequence q1) (hq1_dt : TREES_3.isDTreeYielding q1)
    (he1_eq : e1 = TREES_4.joinDTree (MSAFREE.Sym IIG (MSAFREE2.actionAt hSne hv)) q1)
    (hk1 : ORDINAL1.isNatural k1)
    (hk1_dom : XCMPLX_0.add k1 FUNCT_3.one ∈ RELAT_1.dom q1)
    (hqk1_w : FUNCT_1.apply q1 (XCMPLX_0.add k1 FUNCT_3.one) ∈
      FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts w) :
    TREES_2.withReplacement e1 (FINSEQ_1.singletonSeq k1) e2 ∈
      FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts v := by
  let o := MSAFREE2.actionAt hSne hv
  have ⟨ho, hres⟩ := MSAFREE2.actionAt_spec hSne hv
  have hvS : v ∈ IIG.carrier := MSAFREE2.InnerVertices_subset IIG v hv
  have he1_dt := (FreeEnv_elem_attrs hSne hvoid hAne hvS he1).2.2.2
  have he2_dt := (FreeEnv_elem_attrs hSne hvoid hAne hw he2).2.2.2
  have hk1_lt : XXREAL_0.lt k1 (FINSEQ_1.len q1) := by
    rw [← FINSEQ_1.def3 hq1_fs] at hk1_dom
    have hle := ((FINSEQ_1.th1 (NAT_1.add_isNatural hk1 one_isNat)).mp hk1_dom).2
    have hlt1 : XXREAL_0.lt k1 (XCMPLX_0.add k1 FUNCT_3.one) :=
      (NAT_1.th13 hk1 hk1).mpr (XXREAL_0.le_refl (nat_isExtReal hk1))
    exact ⟨XXREAL_0.th2 (nat_isExtReal hk1) (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat))
        (nat_isExtReal (FINSEQ_1.len_isNatural hq1_fs)) hlt1.1 hle,
      fun heq => hlt1.2 (XXREAL_0.th1 (nat_isExtReal hk1)
        (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat)) hlt1.1 (heq ▸ hle))⟩
  have hk1_node : FINSEQ_1.singletonSeq k1 ∈ RELAT_1.dom e1 := by
    rw [he1_eq]
    have hq_dt := (TREES_3.th24 hq1_fs.1).mp hq1_dt _ hk1_dom
    exact (TREES_4.th11 hq1_fs hq1_dt).mpr
      (Or.inr ⟨k1, FUNCT_1.apply q1 (XCMPLX_0.add k1 FUNCT_3.one), ∅, hk1, hq_dt,
        TREES_1.th22 hq_dt.2, hk1_lt, rfl,
        (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k1)).1.symm⟩)
  obtain ⟨q2, hq2_fs, hq2_dt, hrep_eq, hlen_q2, hq2_k1, hq2_other⟩ :=
    PRE_CIRC.th15 he1_dt he2_dt hk1 hq1_fs hq1_dt hk1_node he1_eq
  rw [hrep_eq]
  -- Show q2 ∈ Args(o, FreeEnv SCS), hence Sym(o)-tree q2 ∈ (FreeEnv SCS).Sorts.v
  have he1_res : TREES_4.joinDTree (MSAFREE.Sym IIG o) q1 ∈
      FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid SCS.sorts_ms hAne).Sorts (MSUALG_1.theResultSortOf IIG o) := by
    rw [hres, ← he1_eq]; exact he1
  have hlen_ar := MSAFREE2.th10 hSne hvoid SCS.sorts_ms hAne ho hq1_fs hq1_dt he1_res
  have har : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hw_eq : w = FUNCT_1.apply (MSUALG_1.theArityOf IIG o) (XCMPLX_0.add k1 FUNCT_3.one) :=
    th5 hSne hvoid hCL hAne hv hw he1 hq1_fs hq1_dt he1_eq (NAT_1.add_isNatural hk1 one_isNat) hk1_dom hqk1_w
  have hdom_q2 : RELAT_1.dom q2 = RELAT_1.dom (MSUALG_1.theArityOf IIG o) := by
    rw [← FINSEQ_1.def3 hq2_fs, ← FINSEQ_1.def3 har.1, hlen_q2, hlen_ar]
  have hq2_args : q2 ∈ MSUALG_1.Args o (MSAFREE.FreeMSA hSne hvoid SCS.sorts_ms hAne) := by
    rw [MSUALG_1.Args_eq ho]
    have hcomp_fun : FUNCT_1.isFunction (RELAT_1.comp (MSUALG_1.theArityOf IIG o) (MSAFREE.FreeSort IIG SCS.Sorts)) :=
      FUNCT_1.comp_isFunction har.1.1 (MSAFREE.FreeSort_isManySortedSet IIG SCS.Sorts).1
    have hdom_comp : RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf IIG o) (MSAFREE.FreeSort IIG SCS.Sorts)) =
        RELAT_1.dom (MSUALG_1.theArityOf IIG o) :=
      RELAT_1.th27 ((MSAFREE.FreeSort_isManySortedSet IIG SCS.Sorts).2.symm ▸ har.2)
    refine (CARD_3.def5 hcomp_fun q2).mpr ⟨q2, hq2_fs.1, rfl, hdom_q2.trans hdom_comp.symm, fun i hi => ?_⟩
    rw [hdom_comp] at hi
    have hi_q1 : i ∈ RELAT_1.dom q1 := by
      rw [← FINSEQ_1.def3 hq1_fs, hlen_ar, FINSEQ_1.def3 har.1]; exact hi
    have hi_nat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 har.1 ▸ hi)
    change FUNCT_1.apply q2 i ∈ FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf IIG o) (MSAFREE.FreeSort IIG SCS.Sorts)) i
    rw [FUNCT_1.th12 har.1.1.2 (MSAFREE.FreeSort_isManySortedSet IIG SCS.Sorts).1.2 (hdom_comp.symm ▸ hi)]
    by_cases heqi : i = XCMPLX_0.add k1 FUNCT_3.one
    · rw [heqi, hq2_k1, ← hw_eq]; exact he2
    · rw [hq2_other i hi_nat hi_q1 heqi]
      exact MSAFREE2.th11 hSne hvoid SCS.sorts_ms hAne ho hq1_fs hq1_dt he1_res i hi_nat hi
  have hq2_TS : FINSEQ_1.isFinSequenceOf (DTCONSTR.TS (MSAFREE.DTConMSA IIG SCS.Sorts)) q2 := by
    refine ⟨hq2_fs, fun z hz => ?_⟩
    rcases (FUNCT_1.def3 hq2_fs.1.2).mp hz with ⟨i, hi, rfl⟩
    have hi_ar : i ∈ RELAT_1.dom (MSUALG_1.theArityOf IIG o) := hdom_q2 ▸ hi
    have hsi : FUNCT_1.apply (MSUALG_1.theArityOf IIG o) i ∈ IIG.carrier :=
      har.2 _ ((FUNCT_1.def3 har.1.1.2).mpr ⟨i, hi_ar, rfl⟩)
    have h6 := MSUALG_3.th6 hSne ho hq2_args
    have hdomCA : i ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf IIG o) (MSAFREE.FreeSort IIG SCS.Sorts)) := by
      rw [FUNCT_1.th11 har.1.1.2, (MSAFREE.FreeSort_isManySortedSet IIG SCS.Sorts).2]; exact ⟨hi_ar, hsi⟩
    have hmem := h6.2.2 i hdomCA
    change FUNCT_1.apply q2 i ∈ FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf IIG o) (MSAFREE.FreeSort IIG SCS.Sorts)) i at hmem
    rw [FUNCT_1.th12 har.1.1.2 (MSAFREE.FreeSort_isManySortedSet IIG SCS.Sorts).1.2 hdomCA] at hmem
    exact ((mem_FreeEnv_iff hSne hvoid hAne hsi).mp hmem).1
  have hder := (MSAFREE.th10 SCS.sorts_ms hAne ho hq2_TS).mpr hq2_args
  have hTS : TREES_4.joinDTree (MSAFREE.Sym IIG o) q2 ∈ DTCONSTR.TS (MSAFREE.DTConMSA IIG SCS.Sorts) :=
    (DTCONSTR.def1 (MSAFREE.DTConMSA_nonempty hvoid SCS.Sorts)).2.2.1 (MSAFREE.Sym IIG o) q2 (MSAFREE.Sym_mem_carrier ho) hq2_TS hder
  exact (mem_FreeEnv_iff hSne hvoid hAne hvS).mpr
    ⟨hTS, Or.inr ⟨o, ho, (TREES_4.def4 hq2_fs hq2_dt).2.2.1, hres⟩⟩

/-- `CIRCUIT1:7` (`Th7`) — if `e ∈ (FreeEnv A).Sorts.v` and `1 < card e`, then
    `∃ o ∈ IIG.carrier', e.∅ = [o, IIG.carrier]`. -/
theorem th7 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {v e : TarskiSet.{u}} (hv : v ∈ IIG.carrier)
    (he : e ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v)
    (hgt : XXREAL_0.lt FUNCT_3.one (CARD_1.card e)) :
    ∃ o, o ∈ IIG.carrier' ∧ FUNCT_1.apply e ∅ = TARSKI.pair o IIG.carrier := by
  rcases (mem_FreeEnv_iff hSne hvoid hAne hv).mp he with ⟨heTS, ⟨x, hx, hrt⟩ | ⟨o, ho, hrt, _⟩⟩
  · exfalso
    have hterm : TARSKI.pair x v ∈ LANG1.Terminals (MSAFREE.DTConMSA IIG A.Sorts) :=
      (MSAFREE.th7 (t := ∅) A.sorts_ms).2 v x hv hx
    have heq : e = TREES_4.rootTree (TARSKI.pair x v) :=
      DTCONSTR.th9 (MSAFREE.DTConMSA_nonempty hvoid A.Sorts) heTS hterm hrt
    rw [heq, PRE_CIRC.th19] at hgt
    exact hgt.2 rfl
  · exact ⟨o, ho, hrt⟩

/-- `CIRCUIT1:8` (`Th8`) — `(Den(o, SCS)).(o depends_on_in s) ∈ SCS.Sorts.(the_result_sort_of o)`. -/
theorem th8 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u}))
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted)
    {s o : TarskiSet.{u}} (hs : isState SCS s) (ho : o ∈ IIG.carrier') :
    FUNCT_1.apply (MSUALG_1.Den o SCS) (dependsOnIn IIG o s) ∈
      FUNCT_1.apply SCS.Sorts (MSUALG_1.theResultSortOf IIG o) := by
  have hden := MSUALG_1.Den_isFunctionOf (A := SCS) ho
  have hres_eq := MSUALG_1.Result_eq (A := SCS) hSne ho
  have hres_ne : MSUALG_1.Result o SCS ≠ (∅ : TarskiSet.{u}) :=
    hres_eq ▸ alg_apply_ne hAne (MSUALG_1.theResultSortOf_mem hSne ho)
  exact hres_eq ▸ FUNCT_2.th5 hden hres_ne (dependsOnIn_mem_Args hs ho)

/-- `CIRCUIT1:9` (`Th9`) — if `e ∈ (FreeEnv A).Sorts.v` and `e.∅ = [action_at v, IIG.carrier]`,
    then `∃ p : DTree-yielding FinSequence, e = [action_at v, IIG.carrier]-tree p`. -/
theorem th9 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (_hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {v e : TarskiSet.{u}} (hv : v ∈ MSAFREE2.InnerVertices IIG)
    (he : e ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v)
    (hrt : FUNCT_1.apply e ∅ = TARSKI.pair (MSAFREE2.actionAt hSne hv) IIG.carrier) :
    ∃ p, FINSEQ_1.isFinSequence p ∧ TREES_3.isDTreeYielding p ∧
      e = TREES_4.joinDTree (MSAFREE.Sym IIG (MSAFREE2.actionAt hSne hv)) p := by
  let o := MSAFREE2.actionAt hSne hv
  have ⟨ho, _⟩ := MSAFREE2.actionAt_spec hSne hv
  have hvS : v ∈ IIG.carrier := MSAFREE2.InnerVertices_subset IIG v hv
  have heTS := ((mem_FreeEnv_iff hSne hvoid hAne hvS).mp he).1
  have hNT : MSAFREE.Sym IIG o ∈ LANG1.NonTerminals (MSAFREE.DTConMSA IIG A.Sorts) := by
    rw [((MSAFREE.th6 A.sorts_ms).2.2 hAne).1]
    exact (ZFMISC_1.def2 _ _ _).mpr ⟨o, IIG.carrier, ho, (TARSKI.def1 _ _).mpr rfl, rfl⟩
  obtain ⟨p, hpFS, heq, _⟩ := DTCONSTR.th10 (MSAFREE.DTConMSA_nonempty hvoid A.Sorts) heTS hNT hrt
  have hdt : TREES_3.isDTreeYielding p := fun z hz =>
    (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA IIG A.Sorts) z (hpFS.2 z hz))).1.1
  exact ⟨p, hpFS.1, hdt, heq⟩

/-! ## Section 3: Size of Vertices in a Circuit (`Def4`, `Th10`–`Th16`) -/

private theorem card_fin_isNat {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X) :
    ORDINAL1.isNatural (CARD_1.card X) := by
  obtain ⟨p, hpf, hprng, hpnat⟩ := hX
  have hle : CARD_1.card X ⊆ CARD_1.card (RELAT_1.dom p) :=
    hprng ▸ (CARD_1.th12 (RELAT_1.rng p) (RELAT_1.dom p)).mpr ⟨p, hpf, rfl, fun _ h => h⟩
  have homO := CARD_1.cardinal_isOrdinal CARD_1.omega_isCardinal
  have hdomO := ORDINAL1.th13 homO hpnat
  have hle2 : CARD_1.card X ⊆ RELAT_1.dom p := XBOOLE_1.th1 hle (CARD_1.th8 hdomO)
  rcases ORDINAL1.th14 (CARD_1.cardinal_isOrdinal (CARD_1.card_isCardinal X)) hdomO with hlt | heq | hgt
  · exact homO.1 (RELAT_1.dom p) hpnat _ hlt
  · rwa [heq]
  · exfalso; have hmem := hle2 _ hgt; obtain ⟨y, hy, hd⟩ := TARSKI.regularity ((TARSKI.def1 (RELAT_1.dom p) _).mpr rfl); rw [(TARSKI.def1 _ y).mp hy] at hd; exact hd ⟨RELAT_1.dom p, (TARSKI.def1 _ _).mpr rfl, hmem⟩


private theorem zero_lt_one : XXREAL_0.lt (∅ : TarskiSet.{u}) FUNCT_3.one :=
  ⟨NAT_1.th2 one_isNat, fun h => not_mem_empty (∅ : TarskiSet.{u}) (by
    have hm : (∅ : TarskiSet.{u}) ∈ FUNCT_3.one := (TARSKI.def1 ∅ ∅).mpr rfl
    rwa [← h] at hm)⟩

private theorem len_empty_eq : FINSEQ_1.len (∅ : TarskiSet.{u}) = (∅ : TarskiSet.{u}) := by
  have hN := FINSEQ_1.len_isNatural (FINSEQ_1.empty_isFinSequence.{u})
  refine NAT_1.th14 hN ⟨?_, fun h1 => ((FINSEQ_1.th20 FINSEQ_1.empty_isFinSequence).mpr
    (h1 ▸ XXREAL_0.le_refl (nat_isExtReal hN))) rfl⟩
  exact (XXREAL_0.le_connected (nat_isExtReal hN) (nat_isExtReal one_isNat)).resolve_right
    (fun hle => ((FINSEQ_1.th20 FINSEQ_1.empty_isFinSequence).mpr hle) rfl)

private theorem len_eq_empty_iff {p : TarskiSet.{u}} (hp : FINSEQ_1.isFinSequence p) :
    FINSEQ_1.len p = (∅ : TarskiSet.{u}) ↔ p = (∅ : TarskiSet.{u}) :=
  ⟨fun h => Classical.byContradiction fun hne =>
      zero_lt_one.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural) (nat_isExtReal one_isNat)
        zero_lt_one.1 (h ▸ (FINSEQ_1.th20 hp).mp hne)),
   fun h => h ▸ len_empty_eq⟩

private theorem fin_nat_has_max {s : TarskiSet.{u}}
    (hs_fin : FINSET_1.isFinite s) (hs_ne : s ≠ (∅ : TarskiSet.{u}))
    (hs_nat : ∀ x, x ∈ s → ORDINAL1.isNatural x) :
    ∃ m, m ∈ s ∧ ORDINAL1.isNatural m ∧ ∀ x, x ∈ s → XXREAL_0.le x m := by
  refine FINSET_1.sch_Finite
    (fun A => A ≠ (∅ : TarskiSet.{u}) → (∀ x, x ∈ A → ORDINAL1.isNatural x) →
      ∃ m, m ∈ A ∧ ORDINAL1.isNatural m ∧ ∀ x, x ∈ A → XXREAL_0.le x m)
    hs_fin (fun h0 _ => (h0 rfl).elim) ?_ hs_ne hs_nat
  intro x B _ _ ih _ hnat
  have hxN : ORDINAL1.isNatural x := hnat x ((XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)))
  by_cases hB0 : B = (∅ : TarskiSet.{u})
  · refine ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)), hxN, fun y hy => ?_⟩
    rcases (XBOOLE_0.def3 _ _ _).mp hy with hyB | hyx
    · exact (not_mem_empty y (hB0 ▸ hyB)).elim
    · rw [(TARSKI.def1 _ _).mp hyx]; exact XXREAL_0.le_refl (nat_isExtReal hxN)
  · obtain ⟨m, hmB, hmN, hm_max⟩ := ih hB0 (fun y hy => hnat y ((XBOOLE_0.def3 _ _ _).mpr (Or.inl hy)))
    rcases XXREAL_0.le_connected (nat_isExtReal hxN) (nat_isExtReal hmN) with hxm | hmx
    · refine ⟨m, (XBOOLE_0.def3 _ _ _).mpr (Or.inl hmB), hmN, fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hyB | hyx
      · exact hm_max y hyB
      · rw [(TARSKI.def1 _ _).mp hyx]; exact hxm
    · refine ⟨x, (XBOOLE_0.def3 _ _ _).mpr (Or.inr ((TARSKI.def1 _ _).mpr rfl)), hxN, fun y hy => ?_⟩
      rcases (XBOOLE_0.def3 _ _ _).mp hy with hyB | hyx
      · exact XXREAL_0.th2 (nat_isExtReal (hnat y hy)) (nat_isExtReal hmN) (nat_isExtReal hxN)
          (hm_max y hyB) hmx
      · rw [(TARSKI.def1 _ _).mp hyx]; exact XXREAL_0.le_refl (nat_isExtReal hxN)

private theorem max_eq_of_mem_max {s m : TarskiSet.{u}}
    (hs_nat : ∀ x, x ∈ s → ORDINAL1.isNatural x)
    (hm_mem : m ∈ s) (hm_max : ∀ x, x ∈ s → XXREAL_0.le x m) :
    XXREAL_2.max s = m := by
  have hmN : ORDINAL1.isNatural m := hs_nat m hm_mem
  have hExt : MEMBERED.isExtRealMembered s := fun x hx => nat_isExtReal (hs_nat x hx)
  have hsup := XXREAL_2.def3_spec hExt
  have hle1 : XXREAL_0.le (XXREAL_2.max s) m := hsup.2 m ⟨nat_isExtReal hmN, hm_max⟩
  have hle2 : XXREAL_0.le m (XXREAL_2.max s) := hsup.1.2 m hm_mem
  exact XXREAL_0.th1 (XXREAL_2.sup_isExtReal s) (nat_isExtReal hmN) hle1 hle2

/-- Image of a set `X` under a meta-level function `f`. -/
noncomputable def imgSet (X : TarskiSet.{u}) (f : TarskiSet.{u} → TarskiSet.{u}) : TarskiSet.{u} :=
  RELAT_1.rng (Classical.choose (FUNCT_1.sch_Lambda X f))

private theorem mem_imgSet {X y : TarskiSet.{u}} {f : TarskiSet.{u} → TarskiSet.{u}} :
    y ∈ imgSet X f ↔ ∃ x, x ∈ X ∧ y = f x := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda X f)
  unfold imgSet
  rw [FUNCT_1.def3 hspec.1.2, hspec.2.1]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hspec.2.2 x hx⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hspec.2.2 x hx).symm⟩

private theorem imgSet_isFinite {X : TarskiSet.{u}} (hX : FINSET_1.isFinite X)
    (f : TarskiSet.{u} → TarskiSet.{u}) :
    FINSET_1.isFinite (imgSet X f) := by
  have hspec := Classical.choose_spec (FUNCT_1.sch_Lambda X f)
  unfold imgSet
  exact FINSET_1.th8 hspec.1 (hspec.2.1.symm ▸ hX)

private theorem imgSet_nonEmpty {X : TarskiSet.{u}} (hX : X ≠ (∅ : TarskiSet.{u}))
    (f : TarskiSet.{u} → TarskiSet.{u}) :
    imgSet X f ≠ (∅ : TarskiSet.{u}) := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_empty hX
  exact fun h0 => not_mem_empty (f x) (h0 ▸ mem_imgSet.mpr ⟨x, hx, rfl⟩)

/-- Cluster registration (`CIRCUIT1`): for monotonic `IIG` and finite-yielding non-empty `A`,
    `(FreeEnv A).Sorts.v` is finite. -/
theorem FreeEnv_sort_isFinite {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    FINSET_1.isFinite (FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v) := by
  have hFG : MSAFREE2.isFinitelyGenerated hSne (MSAFREE2.FreeEnv hSne hvoid A hAne) :=
    MSAFREE2.th8 hSne hvoid A.sorts_ms hAne hAfin
  have hFEne : MSUALG_1.isNonEmpty (MSAFREE2.FreeEnv hSne hvoid A hAne).toManySorted :=
    MSAFREE.FreeMSA_isNonEmpty hSne hvoid A.sorts_ms hAne
  have hFY := hMono (MSAFREE2.FreeEnv hSne hvoid A hAne) hFEne hFG
  exact hFY _ ((FUNCT_1.def3 (MSAFREE2.FreeEnv hSne hvoid A hAne).sorts_ms.1.2).mpr
    ⟨v, (MSAFREE2.FreeEnv hSne hvoid A hAne).sorts_ms.2.symm ▸ hv, rfl⟩)

private theorem FreeEnv_sort_nonEmpty {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v ≠ (∅ : TarskiSet.{u}) :=
  alg_apply_ne (MSAFREE.FreeMSA_isNonEmpty hSne hvoid A.sorts_ms hAne) hv

/-- `CIRCUIT1:def 4` — `size(v, A) = max { card t | t ∈ (FreeEnv A).Sorts.v }`. -/
noncomputable def size {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (v : TarskiSet.{u}) (A : MSUALG_1.MSAlgebra IIG)
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) : TarskiSet.{u} :=
  XXREAL_2.max (imgSet (FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v) CARD_1.card)

/-- Specification for `CIRCUIT1:def 4` (`size(v, A)`). -/
theorem def4 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    ORDINAL1.isNatural (size hSne hvoid v A hAne) ∧
    (∃ t, t ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v ∧
      CARD_1.card t = size hSne hvoid v A hAne) ∧
    (∀ t, t ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v →
      XXREAL_0.le (CARD_1.card t) (size hSne hvoid v A hAne)) := by
  let S_v := imgSet (FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v) CARD_1.card
  have hfin : FINSET_1.isFinite S_v := imgSet_isFinite (FreeEnv_sort_isFinite hSne hvoid hMono hAne hAfin hv) _
  have hne : S_v ≠ (∅ : TarskiSet.{u}) := imgSet_nonEmpty (FreeEnv_sort_nonEmpty hSne hvoid hAne hv) _
  have hnat : ∀ x, x ∈ S_v → ORDINAL1.isNatural x := by
    intro x hx; rcases mem_imgSet.mp hx with ⟨t, ht, rfl⟩
    exact card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hv ht).1
  obtain ⟨m, hm_mem, hmN, hm_max⟩ := fin_nat_has_max hfin hne hnat
  have hmax : size hSne hvoid v A hAne = m := max_eq_of_mem_max hnat hm_mem hm_max
  rw [hmax]
  rcases mem_imgSet.mp hm_mem with ⟨t0, ht0, ht0_eq⟩
  exact ⟨hmN, ⟨t0, ht0, ht0_eq.symm⟩, fun t ht => hm_max (CARD_1.card t) (mem_imgSet.mpr ⟨t, ht, rfl⟩)⟩

private theorem one_le_card_of_ne_empty {e : TarskiSet.{u}}
    (hfin : FINSET_1.isFinite e) (hne : e ≠ (∅ : TarskiSet.{u})) :
    XXREAL_0.le FUNCT_3.one (CARD_1.card e) := by
  have hcN := card_fin_isNat hfin
  have hc0 : CARD_1.card e ≠ (∅ : TarskiSet.{u}) := fun h0 => hne (by
    have heq := (CARD_1.th5 e ∅).mpr (h0.trans CARD_1.th27.symm)
    obtain ⟨f, hff, _, hfdom, hfrng⟩ := (WELLORD2.are_equipotent_fun e ∅).mp heq
    exact XBOOLE_0.empty_eq fun ⟨z, hz⟩ =>
      not_mem_empty _ (hfrng ▸ (FUNCT_1.def3 hff.2).mpr ⟨z, hfdom.symm ▸ hz, rfl⟩))
  exact Classical.byContradiction fun h =>
    hc0 (NAT_1.th14 hcN ⟨(XXREAL_0.le_connected (nat_isExtReal hcN) (nat_isExtReal one_isNat)).resolve_right h,
      fun heq => h (heq ▸ XXREAL_0.le_refl (nat_isExtReal hcN))⟩)

private theorem eq_of_card_le_one {X a b : TarskiSet.{u}}
    (hfin : FINSET_1.isFinite X) (ha : a ∈ X) (hb : b ∈ X)
    (hle : XXREAL_0.le (CARD_1.card X) FUNCT_3.one) : a = b := by
  have h1le := one_le_card_of_ne_empty hfin (fun h0 => not_mem_empty a (h0 ▸ ha))
  have hc1 : CARD_1.card X = FUNCT_3.one :=
    XXREAL_0.th1 (nat_isExtReal (card_fin_isNat hfin)) (nat_isExtReal one_isNat) hle h1le
  have heq : TARSKI.are_equipotent X (TARSKI.singleton (∅ : TarskiSet.{u})) := by
    refine (CARD_1.th5 X (TARSKI.singleton ∅)).mpr (hc1.trans ?_)
    rw [CARD_1.th30 ∅]
    unfold CARD_1.num1 CARD_1.num0 ORDINAL1.succ FUNCT_3.one
    exact eq_of_mem fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨Or.inr, fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id⟩
  obtain ⟨f, hff, hinj, hfdom, hfrng⟩ := (WELLORD2.are_equipotent_fun X (TARSKI.singleton ∅)).mp heq
  have hfa : FUNCT_1.apply f a = (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 _ _).mp (hfrng ▸ (FUNCT_1.def3 hff.2).mpr ⟨a, hfdom.symm ▸ ha, rfl⟩)
  have hfb : FUNCT_1.apply f b = (∅ : TarskiSet.{u}) :=
    (TARSKI.def1 _ _).mp (hfrng ▸ (FUNCT_1.def3 hff.2).mpr ⟨b, hfdom.symm ▸ hb, rfl⟩)
  exact (FUNCT_1.def4 f).mp hinj a b (hfdom.symm ▸ ha) (hfdom.symm ▸ hb) (hfa.trans hfb.symm)

private theorem exists_operTree_in_FreeEnv {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    {o : TarskiSet.{u}} (ho : o ∈ IIG.carrier') :
    ∃ p, FINSEQ_1.isFinSequence p ∧ TREES_3.isDTreeYielding p ∧
      FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf IIG o) ∧
      TREES_4.joinDTree (MSAFREE.Sym IIG o) p ∈
        FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts (MSUALG_1.theResultSortOf IIG o) := by
  have hFEne : MSUALG_1.isNonEmpty (MSAFREE2.FreeEnv hSne hvoid A hAne).toManySorted :=
    MSAFREE.FreeMSA_isNonEmpty hSne hvoid A.sorts_ms hAne
  have hArgsNe : MSUALG_1.Args o (MSAFREE2.FreeEnv hSne hvoid A hAne) ≠ (∅ : TarskiSet.{u}) :=
    MSUALG_1.Args_nonEmpty hFEne ho
  obtain ⟨p, hpArgs⟩ := exists_mem_of_ne_empty hArgsNe
  have h6 := MSUALG_3.th6 hSne ho hpArgs
  have har : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hp_fs : FINSEQ_1.isFinSequence p :=
    ⟨h6.1, FINSEQ_1.len (MSUALG_1.theArityOf IIG o), FINSEQ_1.len_isNatural har.1,
      h6.2.1.trans (FINSEQ_1.def3 har.1).symm⟩
  have hlen : FINSEQ_1.len p = FINSEQ_1.len (MSUALG_1.theArityOf IIG o) :=
    FINSEQ_1.th6 (FINSEQ_1.len_isNatural hp_fs) (FINSEQ_1.len_isNatural har.1)
      ((FINSEQ_1.def3 hp_fs).trans (h6.2.1.trans (FINSEQ_1.def3 har.1).symm))
  have hp_TS : FINSEQ_1.isFinSequenceOf (DTCONSTR.TS (MSAFREE.DTConMSA IIG A.Sorts)) p := by
    refine ⟨hp_fs, fun z hz => ?_⟩
    rcases (FUNCT_1.def3 h6.1.2).mp hz with ⟨i, hi, rfl⟩
    have hiAr : i ∈ RELAT_1.dom (MSUALG_1.theArityOf IIG o) := h6.2.1 ▸ hi
    have hsi : FUNCT_1.apply (MSUALG_1.theArityOf IIG o) i ∈ IIG.carrier :=
      har.2 _ ((FUNCT_1.def3 har.1.1.2).mpr ⟨i, hiAr, rfl⟩)
    have hdomCA : i ∈ RELAT_1.dom (RELAT_1.comp (MSUALG_1.theArityOf IIG o) (MSAFREE.FreeSort IIG A.Sorts)) := by
      rw [FUNCT_1.th11 har.1.1.2, (MSAFREE.FreeSort_isManySortedSet IIG A.Sorts).2]; exact ⟨hiAr, hsi⟩
    have hmem := h6.2.2 i hdomCA
    change FUNCT_1.apply p i ∈ FUNCT_1.apply (RELAT_1.comp (MSUALG_1.theArityOf IIG o) (MSAFREE.FreeSort IIG A.Sorts)) i at hmem
    rw [FUNCT_1.th12 har.1.1.2 (MSAFREE.FreeSort_isManySortedSet IIG A.Sorts).1.2 hdomCA] at hmem
    exact ((mem_FreeEnv_iff hSne hvoid hAne hsi).mp hmem).1
  have hp_dt : TREES_3.isDTreeYielding p := fun z hz =>
    (TREES_3.def8_iff.mp (DTCONSTR.TS_subset (MSAFREE.DTConMSA IIG A.Sorts) z (hp_TS.2 z hz))).1.1
  have hder := (MSAFREE.th10 A.sorts_ms hAne ho hp_TS).mpr hpArgs
  have hTS := (DTCONSTR.def1 (MSAFREE.DTConMSA_nonempty hvoid A.Sorts)).2.2.1
    (MSAFREE.Sym IIG o) p (MSAFREE.Sym_mem_carrier ho) hp_TS hder
  exact ⟨p, hp_fs, hp_dt, hlen,
    (mem_FreeEnv_iff hSne hvoid hAne (MSUALG_1.theResultSortOf_mem hSne ho)).mpr
      ⟨hTS, Or.inr ⟨o, ho, (TREES_4.def4 hp_fs hp_dt).2.2.1, rfl⟩⟩⟩

/-- `CIRCUIT1:10` (`Th10`) — `size(v, A) = 1 ↔ v ∈ InputVertices IIG ∪ SortsWithConstants IIG`. -/
theorem th10 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    size hSne hvoid v A hAne = FUNCT_3.one ↔
      v ∈ MSAFREE2.InputVertices IIG ∪ MSAFREE2.SortsWithConstants IIG := by
  have hd4 := def4 hSne hvoid hMono hAne hAfin hv
  constructor
  · intro hsz1
    exact Classical.byContradiction fun hnot => by
      have hnot_in : v ∉ MSAFREE2.InputVertices IIG :=
        fun h => hnot ((XBOOLE_0.def3 _ _ _).mpr (Or.inl h))
      have hnot_swc : v ∉ MSAFREE2.SortsWithConstants IIG :=
        fun h => hnot ((XBOOLE_0.def3 _ _ _).mpr (Or.inr h))
      have hvInner : v ∈ MSAFREE2.InnerVertices IIG := by
        unfold MSAFREE2.InputVertices at hnot_in
        unfold MSAFREE2.InnerVertices
        exact Classical.byContradiction fun h => hnot_in ((XBOOLE_0.def5 _ _ _).mpr ⟨hv, h⟩)
      let o := MSAFREE2.actionAt hSne hvInner
      have ⟨ho, hres⟩ := MSAFREE2.actionAt_spec hSne hvInner
      have har_ne : MSUALG_1.theArityOf IIG o ≠ (∅ : TarskiSet.{u}) := by
        intro h0; apply hnot_swc
        unfold MSAFREE2.SortsWithConstants; rw [ite_eq_left hvoid]
        exact (AXIOMS.sep_iff _ _ _).mpr ⟨hv, o, ho, h0, hres⟩
      obtain ⟨p, hp_fs, hp_dt, hlen, htree⟩ := exists_operTree_in_FreeEnv hSne hvoid hAne ho
      rw [hres] at htree
      have hlen_ne : FINSEQ_1.len p ≠ (∅ : TarskiSet.{u}) := by
        intro h0; rw [h0] at hlen
        have har_fs : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
          (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
        exact har_ne ((len_eq_empty_iff har_fs.1).mp hlen.symm)
      have h0lt : XXREAL_0.lt (∅ : TarskiSet.{u}) (FINSEQ_1.len p) :=
        ⟨NAT_1.th2 (FINSEQ_1.len_isNatural hp_fs), fun h => hlen_ne h.symm⟩
      have h0node : (∅ : TarskiSet.{u}) ∈ RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym IIG o) p) :=
        TREES_1.th22 (TREES_4.def4 hp_fs hp_dt).1.2
      have h1node : FINSEQ_1.singletonSeq (∅ : TarskiSet.{u}) ∈
          RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym IIG o) p) := by
        have h1dom : FUNCT_3.one ∈ RELAT_1.dom p := by
          rw [← FINSEQ_1.def3 hp_fs]
          have h1le : XXREAL_0.le FUNCT_3.one (FINSEQ_1.len p) := by
            obtain ⟨m, hm, hlen_m⟩ := (NAT_1.th6 (FINSEQ_1.len_isNatural hp_fs)).resolve_left hlen_ne
            rw [hlen_m]
            have hcomm : XCMPLX_0.add m FUNCT_3.one = XCMPLX_0.add FUNCT_3.one m := by
              rw [XCMPLX_0.add_real (nat_isReal hm) (nat_isReal one_isNat),
                  XCMPLX_0.add_real (nat_isReal one_isNat) (nat_isReal hm)]
              exact ARYTM_0.add_comm (nat_isReal hm) (nat_isReal one_isNat)
            exact hcomm ▸ NAT_1.th11 one_isNat hm
          exact (FINSEQ_1.th1 one_isNat).mpr ⟨XXREAL_0.le_refl (nat_isExtReal one_isNat), h1le⟩
        have hp1_dt := (TREES_3.th24 hp_fs.1).mp hp_dt FUNCT_3.one h1dom
        have h01 : XCMPLX_0.add (∅ : TarskiSet.{u}) FUNCT_3.one = FUNCT_3.one := by
          rw [XCMPLX_0.add_real (nat_isReal ORDINAL1.empty_isNatural) (nat_isReal one_isNat),
              ARYTM_0.add_comm (nat_isReal ORDINAL1.empty_isNatural) (nat_isReal one_isNat)]
          exact ARYTM_0.th11 (nat_isReal one_isNat) (nat_isReal ORDINAL1.empty_isNatural) rfl
        exact (TREES_4.th11 hp_fs hp_dt).mpr (Or.inr ⟨∅, FUNCT_1.apply p FUNCT_3.one, ∅,
          ORDINAL1.empty_isNatural, hp1_dt, TREES_1.th22 hp1_dt.2, h0lt, h01.symm ▸ rfl,
          (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence ∅)).1.symm⟩)
      have hcard_le1 : XXREAL_0.le (CARD_1.card (RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym IIG o) p))) FUNCT_3.one := by
        rw [← CARD_1.th62 (TREES_4.def4 hp_fs hp_dt).1.1]
        exact hsz1 ▸ hd4.2.2 _ htree
      have hfin_dom := (FINSET_1.th10 (TREES_4.def4 hp_fs hp_dt).1.1).mpr
        (FreeEnv_elem_attrs hSne hvoid hAne hv htree).1
      exact FINSEQ_1.singletonSeq_nonempty ∅ (eq_of_card_le_one hfin_dom h0node h1node hcard_le1).symm
  · intro hmem
    obtain ⟨t0, ht0_mem, ht0_card⟩ := hd4.2.1
    have h1le : XXREAL_0.le FUNCT_3.one (size hSne hvoid v A hAne) :=
      ht0_card ▸ one_le_card_of_ne_empty (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).1
        (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).2.1
    have hle1 : XXREAL_0.le (size hSne hvoid v A hAne) FUNCT_3.one := by
      rw [← ht0_card]
      rcases (XBOOLE_0.def3 _ _ _).mp hmem with hvIn | hvSwc
      · obtain ⟨x, _, ht0_eq⟩ := MSAFREE2.th9 hSne hvoid hAne hvIn ht0_mem
        rw [ht0_eq, PRE_CIRC.th19]; exact XXREAL_0.le_refl (nat_isExtReal one_isNat)
      · rcases (mem_FreeEnv_iff hSne hvoid hAne hv).mp ht0_mem with ⟨ht0_TS, ⟨x, hx, hrt⟩ | ⟨o, ho, hrt, hres⟩⟩
        · have hterm : TARSKI.pair x v ∈ LANG1.Terminals (MSAFREE.DTConMSA IIG A.Sorts) :=
            (MSAFREE.th7 (t := ∅) A.sorts_ms).2 v x hv hx
          have heq := DTCONSTR.th9 (MSAFREE.DTConMSA_nonempty hvoid A.Sorts) ht0_TS hterm hrt
          rw [heq, PRE_CIRC.th19]; exact XXREAL_0.le_refl (nat_isExtReal one_isNat)
        · have hwc : MSUALG_2.isWithConstOp IIG v := by
            unfold MSAFREE2.SortsWithConstants at hvSwc
            rw [ite_eq_left hvoid] at hvSwc
            exact ((AXIOMS.sep_iff _ _ _).mp hvSwc).2
          rcases hwc with ⟨o0, ho0, har0, hres0⟩
          have hoo0 : o = o0 := hCL o o0 ho ho0 (hres.trans hres0.symm)
          subst hoo0
          have hvInner : v ∈ MSAFREE2.InnerVertices IIG := by
            unfold MSAFREE2.InnerVertices
            exact (FUNCT_1.def3 IIG.resultSort_fn.1.1.2).mpr ⟨o, (IIG.resultSort_fn.2.1 hSne).symm ▸ ho, hres.symm⟩
          have ho_eq : o = MSAFREE2.actionAt hSne hvInner :=
            hCL o _ ho (MSAFREE2.actionAt_spec hSne hvInner).1 (hres.trans (MSAFREE2.actionAt_spec hSne hvInner).2.symm)
          obtain ⟨p, hp_fs, hp_dt, ht0_eq⟩ := th9 hSne hvoid hCL hAne hvInner ht0_mem (ho_eq ▸ hrt)
          have ht0_res : TREES_4.joinDTree (MSAFREE.Sym IIG o) p ∈
              FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid A.sorts_ms hAne).Sorts (MSUALG_1.theResultSortOf IIG o) := by
            rw [hres, ho_eq, ← ht0_eq]; exact ht0_mem
          have hlen := MSAFREE2.th10 hSne hvoid A.sorts_ms hAne ho hp_fs hp_dt ht0_res
          rw [har0, len_empty_eq] at hlen
          have hp0 : p = (∅ : TarskiSet.{u}) := (len_eq_empty_iff hp_fs).mp hlen
          have hroot_eq : TREES_4.joinDTree (MSAFREE.Sym IIG o) ∅ = TREES_4.rootTree (MSAFREE.Sym IIG o) :=
            (TREES_4.th20 (MSAFREE.Sym IIG o)).2
          rw [ht0_eq, ← ho_eq, hp0, hroot_eq, PRE_CIRC.th19]
          exact XXREAL_0.le_refl (nat_isExtReal one_isNat)
    exact XXREAL_0.th1 (nat_isExtReal hd4.1) (nat_isExtReal one_isNat) hle1 h1le

/-- `CIRCUIT1:11` (`Th11`) — if `e1 ∈ (FreeEnv SCS).Sorts.v` achieves `size(v, SCS)` and
    `e1 = [action_at v, IIG.carrier]-tree q1`, then every `e2 ∈ rng q1` in sort `w` achieves `size(w, SCS)`. -/
theorem th11 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {SCS : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty SCS.toManySorted)
    (hAfin : isCircuit SCS) {v w e1 e2 q1 : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG) (hw : w ∈ IIG.carrier)
    (he1 : e1 ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts v)
    (he2 : e2 ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts w)
    (hcard1 : CARD_1.card e1 = size hSne hvoid v SCS hAne)
    (hq1_fs : FINSEQ_1.isFinSequence q1) (hq1_dt : TREES_3.isDTreeYielding q1)
    (he1_eq : e1 = TREES_4.joinDTree (MSAFREE.Sym IIG (MSAFREE2.actionAt hSne hv)) q1)
    (he2_rng : e2 ∈ RELAT_1.rng q1) :
    CARD_1.card e2 = size hSne hvoid w SCS hAne := by
  have hvS : v ∈ IIG.carrier := MSAFREE2.InnerVertices_subset IIG v hv
  have hd4v := def4 hSne hvoid hMono hAne hAfin hvS
  have hd4w := def4 hSne hvoid hMono hAne hAfin hw
  obtain ⟨e3, he3_mem, he3_card⟩ := hd4w.2.1
  rcases (FUNCT_1.def3 hq1_fs.1.2).mp he2_rng with ⟨i, hi_dom, hi_eq⟩
  have hi_nat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hq1_fs ▸ hi_dom)
  have h1le_i := ((FINSEQ_1.th1 hi_nat).mp (FINSEQ_1.def3 hq1_fs ▸ hi_dom)).1
  have hi_ne0 : i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0] at h1le_i
    have h0lt1 := zero_lt_one.{u}
    exact h0lt1.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural) (nat_isExtReal one_isNat) h0lt1.1 h1le_i)
  obtain ⟨k1, hk1, hi_k1⟩ := (NAT_1.th6 hi_nat).resolve_left hi_ne0
  have hk1_dom : XCMPLX_0.add k1 FUNCT_3.one ∈ RELAT_1.dom q1 := hi_k1 ▸ hi_dom
  have hrep_mem : TREES_2.withReplacement e1 (FINSEQ_1.singletonSeq k1) e3 ∈
      FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid SCS hAne).Sorts v :=
    th6 hSne hvoid hCL hAne hv hw he1 he3_mem hq1_fs hq1_dt he1_eq hk1 hk1_dom (hi_k1 ▸ hi_eq ▸ he2)
  have hk1_lt : XXREAL_0.lt k1 (FINSEQ_1.len q1) := by
    have hle := ((FINSEQ_1.th1 (NAT_1.add_isNatural hk1 one_isNat)).mp (FINSEQ_1.def3 hq1_fs ▸ hk1_dom)).2
    have hlt1 := (NAT_1.th13 hk1 hk1).mpr (XXREAL_0.le_refl (nat_isExtReal hk1))
    exact ⟨XXREAL_0.th2 (nat_isExtReal hk1) (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat))
        (nat_isExtReal (FINSEQ_1.len_isNatural hq1_fs)) hlt1.1 hle,
      fun heq => hlt1.2 (XXREAL_0.th1 (nat_isExtReal hk1)
        (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat)) hlt1.1 (heq ▸ hle))⟩
  have hk1_node : FINSEQ_1.singletonSeq k1 ∈ RELAT_1.dom e1 := by
    rw [he1_eq]
    have hq_dt := (TREES_3.th24 hq1_fs.1).mp hq1_dt _ hk1_dom
    exact (TREES_4.th11 hq1_fs hq1_dt).mpr
      (Or.inr ⟨k1, FUNCT_1.apply q1 (XCMPLX_0.add k1 FUNCT_3.one), ∅, hk1, hq_dt,
        TREES_1.th22 hq_dt.2, hk1_lt, rfl,
        (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k1)).1.symm⟩)
  have hsub_eq : TREES_2.subtree e1 (FINSEQ_1.singletonSeq k1) = e2 := by
    rw [he1_eq, (TREES_4.def4 hq1_fs hq1_dt).2.2.2 k1 hk1 hk1_lt, ← hi_k1, hi_eq]
  have h18 := PRE_CIRC.th18 (FreeEnv_elem_attrs hSne hvoid hAne hvS he1).2.2.2
    (FreeEnv_elem_attrs hSne hvoid hAne hvS he1).1
    (FreeEnv_elem_attrs hSne hvoid hAne hw he3_mem).2.2.2
    (FreeEnv_elem_attrs hSne hvoid hAne hw he3_mem).1 hk1_node
  rw [hsub_eq] at h18
  have hrep_le : XXREAL_0.le (CARD_1.card (TREES_2.withReplacement e1 (FINSEQ_1.singletonSeq k1) e3))
      (CARD_1.card e1) := hcard1.symm ▸ hd4v.2.2 _ hrep_mem
  have hc1R := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS he1).1)
  have hc2R := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hw he2).1)
  have hc3R := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hw he3_mem).1)
  have hcrR := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS hrep_mem).1)
  have hadd_le : XXREAL_0.le (XCMPLX_0.add (CARD_1.card e1) (CARD_1.card e3))
      (XCMPLX_0.add (CARD_1.card e1) (CARD_1.card e2)) := by
    rw [← h18]
    exact (XREAL_1.th6 hcrR hc1R hc2R).mp hrep_le
  have h3le2 : XXREAL_0.le (CARD_1.card e3) (CARD_1.card e2) :=
    (XREAL_1.th6 hc3R hc2R hc1R).mpr (by
      have hcA : XCMPLX_0.add (CARD_1.card e3) (CARD_1.card e1) = XCMPLX_0.add (CARD_1.card e1) (CARD_1.card e3) := by
        rw [XCMPLX_0.add_real hc3R hc1R, XCMPLX_0.add_real hc1R hc3R]; exact ARYTM_0.add_comm hc3R hc1R
      have hcB : XCMPLX_0.add (CARD_1.card e2) (CARD_1.card e1) = XCMPLX_0.add (CARD_1.card e1) (CARD_1.card e2) := by
        rw [XCMPLX_0.add_real hc2R hc1R, XCMPLX_0.add_real hc1R hc2R]; exact ARYTM_0.add_comm hc2R hc1R
      rw [hcA, hcB]; exact hadd_le)
  rw [he3_card] at h3le2
  exact XXREAL_0.th1 (nat_isExtReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hw he2).1))
    (nat_isExtReal hd4w.1) (hd4w.2.2 e2 he2) h3le2

/-- `CIRCUIT1:12` (`Th12`) — if `v ∈ InnerVertices IIG  SortsWithConstants IIG` and
    `card e = size(v, A)`, then `∃ q : DTree-yielding FinSequence, e = [action_at v, IIG.carrier]-tree q`. -/
theorem th12 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v e : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG \ MSAFREE2.SortsWithConstants IIG)
    (he : e ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v)
    (hcard : CARD_1.card e = size hSne hvoid v A hAne) :
    ∃ q, FINSEQ_1.isFinSequence q ∧ TREES_3.isDTreeYielding q ∧
      e = TREES_4.joinDTree (MSAFREE.Sym IIG (MSAFREE2.actionAt hSne ((XBOOLE_0.def5 _ _ _).mp hv).1)) q := by
  have ⟨hvIn, hvNotSwc⟩ := (XBOOLE_0.def5 _ _ _).mp hv
  have hvS : v ∈ IIG.carrier := MSAFREE2.InnerVertices_subset IIG v hvIn
  have hnot_mem : v ∉ MSAFREE2.InputVertices IIG ∪ MSAFREE2.SortsWithConstants IIG := by
    intro hm
    rcases (XBOOLE_0.def3 _ _ _).mp hm with hI | hS
    · exact ((XBOOLE_0.def5 _ _ _).mp hI).2 hvIn
    · exact hvNotSwc hS
  have hsz_ne1 : size hSne hvoid v A hAne ≠ FUNCT_3.one :=
    fun h1 => hnot_mem ((th10 hSne hvoid hMono hCL hAne hAfin hvS).mp h1)
  have h1le := one_le_card_of_ne_empty (FreeEnv_elem_attrs hSne hvoid hAne hvS he).1
    (FreeEnv_elem_attrs hSne hvoid hAne hvS he).2.1
  have h1lt : XXREAL_0.lt FUNCT_3.one (CARD_1.card e) := ⟨h1le, fun h => hsz_ne1 (hcard ▸ h.symm)⟩
  obtain ⟨o, ho, hrt⟩ := th7 hSne hvoid hAne hvS he h1lt
  rcases (mem_FreeEnv_iff hSne hvoid hAne hvS).mp he with ⟨_, ⟨x, _, hrt2⟩ | ⟨o1, ho1, hrt2, hres1⟩⟩
  · exfalso
    have hcv : IIG.carrier = v := (TARSKI.pair_inj.mp (hrt.symm.trans hrt2)).2
    rw [← hcv] at hvS
    obtain ⟨y, hy, hdisj⟩ := TARSKI.regularity ((TARSKI.def1 IIG.carrier IIG.carrier).mpr rfl)
    rw [(TARSKI.def1 _ y).mp hy] at hdisj
    exact hdisj ⟨IIG.carrier, (TARSKI.def1 _ _).mpr rfl, hvS⟩
  · have hoo1 : o = o1 := (TARSKI.pair_inj.mp (hrt.symm.trans hrt2)).1
    have ho_eq : o1 = MSAFREE2.actionAt hSne hvIn :=
      hCL o1 _ ho1 (MSAFREE2.actionAt_spec hSne hvIn).1 (hres1.trans (MSAFREE2.actionAt_spec hSne hvIn).2.symm)
    exact th9 hSne hvoid hCL hAne hvIn he (by rw [hrt, hoo1, ho_eq])

/-- `CIRCUIT1:13` (`Th13`) — if `v ∈ InnerVertices IIG  SortsWithConstants IIG` and
    `card e = size(v, A)`, then `∃ o ∈ IIG.carrier', e.∅ = [o, IIG.carrier]`. -/
theorem th13 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v e : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG \ MSAFREE2.SortsWithConstants IIG)
    (he : e ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v)
    (hcard : CARD_1.card e = size hSne hvoid v A hAne) :
    ∃ o, o ∈ IIG.carrier' ∧ FUNCT_1.apply e ∅ = TARSKI.pair o IIG.carrier := by
  obtain ⟨q, hq_fs, hq_dt, he_eq⟩ := th12 hSne hvoid hMono hCL hAne hAfin hv he hcard
  have hvIn := ((XBOOLE_0.def5 _ _ _).mp hv).1
  exact ⟨MSAFREE2.actionAt hSne hvIn, (MSAFREE2.actionAt_spec hSne hvIn).1,
    he_eq ▸ (TREES_4.def4 hq_fs hq_dt).2.2.1⟩

/-- `CIRCUIT1:def 5` — `depth e` for `e ∈ (FreeEnv A).Sorts.v` (coincides with `MSAFREE2.depth e`). -/
noncomputable def depthTree (e : TarskiSet.{u}) : TarskiSet.{u} :=
  MSAFREE2.depth e

/-- `CIRCUIT1:14` (`Th14`) — if `v ∈ InnerVertices IIG` and `w ∈ rng (the_arity_of action_at v)`,
    then `size(w, A) < size(v, A)`. -/
theorem th14 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v w : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG)
    (hw_rng : w ∈ RELAT_1.rng (MSUALG_1.theArityOf IIG (MSAFREE2.actionAt hSne hv))) :
    XXREAL_0.lt (size hSne hvoid w A hAne) (size hSne hvoid v A hAne) := by
  let o := MSAFREE2.actionAt hSne hv
  have ⟨ho, hres⟩ := MSAFREE2.actionAt_spec hSne hv
  have hvS : v ∈ IIG.carrier := MSAFREE2.InnerVertices_subset IIG v hv
  have har : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hwS : w ∈ IIG.carrier := har.2 w hw_rng
  have hvNotSwc : v ∉ MSAFREE2.SortsWithConstants IIG := by
    intro hswc
    unfold MSAFREE2.SortsWithConstants at hswc; rw [ite_eq_left hvoid] at hswc
    rcases ((AXIOMS.sep_iff _ _ _).mp hswc).2 with ⟨o0, ho0, har0, hres0⟩
    have hoo0 : o = o0 := hCL o o0 ho ho0 (hres.trans hres0.symm)
    change w ∈ RELAT_1.rng (MSUALG_1.theArityOf IIG o) at hw_rng; rw [hoo0, har0, RELAT_1.th38.2] at hw_rng
    exact not_mem_empty w hw_rng
  have hvDiff : v ∈ MSAFREE2.InnerVertices IIG \ MSAFREE2.SortsWithConstants IIG :=
    (XBOOLE_0.def5 _ _ _).mpr ⟨hv, hvNotSwc⟩
  have hd4v := def4 hSne hvoid hMono hAne hAfin hvS
  have hd4w := def4 hSne hvoid hMono hAne hAfin hwS
  obtain ⟨e1, he1_mem, he1_card⟩ := hd4v.2.1
  obtain ⟨q1, hq1_fs, hq1_dt, he1_eq⟩ := th12 hSne hvoid hMono hCL hAne hAfin hvDiff he1_mem he1_card
  rcases (FUNCT_1.def3 har.1.1.2).mp hw_rng with ⟨i, hi_ar, hi_w⟩
  have he1_res : TREES_4.joinDTree (MSAFREE.Sym IIG o) q1 ∈
      FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid A.sorts_ms hAne).Sorts (MSUALG_1.theResultSortOf IIG o) := by
    rw [hres, ← he1_eq]; exact he1_mem
  have hlen := MSAFREE2.th10 hSne hvoid A.sorts_ms hAne ho hq1_fs hq1_dt he1_res
  have hi_q1 : i ∈ RELAT_1.dom q1 := by
    rw [← FINSEQ_1.def3 hq1_fs, hlen, FINSEQ_1.def3 har.1]; exact hi_ar
  have hi_nat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hq1_fs ▸ hi_q1)
  have hqi_w : FUNCT_1.apply q1 i ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts w := by
    rw [hi_w]
    exact MSAFREE2.th11 hSne hvoid A.sorts_ms hAne ho hq1_fs hq1_dt he1_res i hi_nat hi_ar
  have hqi_card : CARD_1.card (FUNCT_1.apply q1 i) = size hSne hvoid w A hAne :=
    th11 hSne hvoid hMono hCL hAne hAfin hv hwS he1_mem hqi_w he1_card hq1_fs hq1_dt he1_eq
      ((FUNCT_1.def3 hq1_fs.1.2).mpr ⟨i, hi_q1, rfl⟩)
  -- Show card (q1.i) < card e1 via proper subset of dom e1 (missing ∅)!
  have h1le_i := ((FINSEQ_1.th1 hi_nat).mp (FINSEQ_1.def3 hq1_fs ▸ hi_q1)).1
  have hi_ne0 : i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0] at h1le_i
    have h0lt1 := zero_lt_one.{u}
    exact h0lt1.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural) (nat_isExtReal one_isNat) h0lt1.1 h1le_i)
  obtain ⟨k1, hk1, hi_k1⟩ := (NAT_1.th6 hi_nat).resolve_left hi_ne0
  have hk1_lt : XXREAL_0.lt k1 (FINSEQ_1.len q1) := by
    have hle := ((FINSEQ_1.th1 (NAT_1.add_isNatural hk1 one_isNat)).mp (FINSEQ_1.def3 hq1_fs ▸ (hi_k1 ▸ hi_q1))).2
    have hlt1 := (NAT_1.th13 hk1 hk1).mpr (XXREAL_0.le_refl (nat_isExtReal hk1))
    exact ⟨XXREAL_0.th2 (nat_isExtReal hk1) (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat))
        (nat_isExtReal (FINSEQ_1.len_isNatural hq1_fs)) hlt1.1 hle,
      fun heq => hlt1.2 (XXREAL_0.th1 (nat_isExtReal hk1)
        (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat)) hlt1.1 (heq ▸ hle))⟩
  have hk1_node : FINSEQ_1.singletonSeq k1 ∈ RELAT_1.dom e1 := by
    rw [he1_eq]
    have hq_dt := (TREES_3.th24 hq1_fs.1).mp hq1_dt _ (hi_k1 ▸ hi_q1)
    exact (TREES_4.th11 hq1_fs hq1_dt).mpr
      (Or.inr ⟨k1, FUNCT_1.apply q1 (XCMPLX_0.add k1 FUNCT_3.one), ∅, hk1, hq_dt,
        TREES_1.th22 hq_dt.2, hk1_lt, rfl,
        (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k1)).1.symm⟩)
  have hsub_eq : TREES_2.subtree e1 (FINSEQ_1.singletonSeq k1) = FUNCT_1.apply q1 i := by
    rw [he1_eq, (TREES_4.def4 hq1_fs hq1_dt).2.2.2 k1 hk1 hk1_lt, ← hi_k1]
  have he1_dt := (FreeEnv_elem_attrs hSne hvoid hAne hvS he1_mem).2.2.2
  have he1_fin := (FreeEnv_elem_attrs hSne hvoid hAne hvS he1_mem).1
  have h16 := PRE_CIRC.th16 he1_dt.2 ((FINSET_1.th10 he1_dt.1).mpr he1_fin) hk1_node
    (FINSEQ_1.singletonSeq_nonempty k1)
  rw [← (TREES_2.def10 he1_dt hk1_node).2.1, hsub_eq,
      ← CARD_1.th62 (FreeEnv_elem_attrs hSne hvoid hAne hwS hqi_w).2.2.1,
      ← CARD_1.th62 he1_dt.1, hqi_card, he1_card] at h16
  exact h16

/-- `CIRCUIT1:15` (`Th15`) — `0 < size(v, A)`. -/
theorem th15 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    XXREAL_0.lt (∅ : TarskiSet.{u}) (size hSne hvoid v A hAne) := by
  have hd4 := def4 hSne hvoid hMono hAne hAfin hv
  obtain ⟨t0, ht0_mem, ht0_card⟩ := hd4.2.1
  have h1le := one_le_card_of_ne_empty (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).1
    (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).2.1
  rw [ht0_card] at h1le
  have h0lt1 := zero_lt_one.{u}
  exact ⟨XXREAL_0.th2 (nat_isExtReal ORDINAL1.empty_isNatural) (nat_isExtReal one_isNat)
      (nat_isExtReal hd4.1) h0lt1.1 h1le,
    fun heq => h0lt1.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural) (nat_isExtReal one_isNat)
      h0lt1.1 (heq ▸ h1le))⟩

/-- `CIRCUIT1:16` (`Th16`) — if `v ∈ InnerVertices IIG`, `e = [action_at v, IIG.carrier]-tree p`,
    and every `p.k` achieves `size((the_arity_of action_at v).k, A)`, then `card e = size(v, A)`. -/
theorem th16 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v e p : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG)
    (he : e ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v)
    (hp_fs : FINSEQ_1.isFinSequence p) (hp_dt : TREES_3.isDTreeYielding p)
    (he_eq : e = TREES_4.joinDTree (MSAFREE.Sym IIG (MSAFREE2.actionAt hSne hv)) p)
    (hmax : ∀ k, ORDINAL1.isNatural k → k ∈ RELAT_1.dom p →
      ∃ ek, ek ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts
          (FUNCT_1.apply (MSUALG_1.theArityOf IIG (MSAFREE2.actionAt hSne hv)) k) ∧
        ek = FUNCT_1.apply p k ∧
        CARD_1.card ek = size hSne hvoid
          (FUNCT_1.apply (MSUALG_1.theArityOf IIG (MSAFREE2.actionAt hSne hv)) k) A hAne) :
    CARD_1.card e = size hSne hvoid v A hAne := by
  let o := MSAFREE2.actionAt hSne hv
  have ⟨ho, hres⟩ := MSAFREE2.actionAt_spec hSne hv
  have hvS : v ∈ IIG.carrier := MSAFREE2.InnerVertices_subset IIG v hv
  have hd4v := def4 hSne hvoid hMono hAne hAfin hvS
  by_cases hswc : v ∈ MSAFREE2.SortsWithConstants IIG
  · have hsz1 : size hSne hvoid v A hAne = FUNCT_3.one :=
      (th10 hSne hvoid hMono hCL hAne hAfin hvS).mpr ((XBOOLE_0.def3 _ _ _).mpr (Or.inr hswc))
    have h1le := one_le_card_of_ne_empty (FreeEnv_elem_attrs hSne hvoid hAne hvS he).1
      (FreeEnv_elem_attrs hSne hvoid hAne hvS he).2.1
    exact XXREAL_0.th1 (nat_isExtReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS he).1))
      (nat_isExtReal hd4v.1) (hd4v.2.2 e he) (hsz1.symm ▸ h1le)
  · have hvDiff : v ∈ MSAFREE2.InnerVertices IIG \ MSAFREE2.SortsWithConstants IIG :=
      (XBOOLE_0.def5 _ _ _).mpr ⟨hv, hswc⟩
    obtain ⟨e0, he0_mem, he0_card⟩ := hd4v.2.1
    obtain ⟨q, hq_fs, hq_dt, he0_eq⟩ := th12 hSne hvoid hMono hCL hAne hAfin hvDiff he0_mem he0_card
    have har : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
      (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
    have he_res : TREES_4.joinDTree (MSAFREE.Sym IIG o) p ∈
        FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid A.sorts_ms hAne).Sorts (MSUALG_1.theResultSortOf IIG o) := by
      rw [hres, ← he_eq]; exact he
    have he0_res : TREES_4.joinDTree (MSAFREE.Sym IIG o) q ∈
        FUNCT_1.apply (MSAFREE.FreeMSA hSne hvoid A.sorts_ms hAne).Sorts (MSUALG_1.theResultSortOf IIG o) := by
      rw [hres, ← he0_eq]; exact he0_mem
    have hlen_p := MSAFREE2.th10 hSne hvoid A.sorts_ms hAne ho hp_fs hp_dt he_res
    have hlen_q := MSAFREE2.th10 hSne hvoid A.sorts_ms hAne ho hq_fs hq_dt he0_res
    have hlen_pq : FINSEQ_1.len q = FINSEQ_1.len p := hlen_q.trans hlen_p.symm
    -- Induct on m ≤ len p: build r_m matching p on 1..m and q on (m+1)..len p with card e0 ≤ card ([o]-tree r_m)
    have hind : ∀ m, ORDINAL1.isNatural m → XXREAL_0.le m (FINSEQ_1.len p) →
        ∃ r, FINSEQ_1.isFinSequence r ∧ TREES_3.isDTreeYielding r ∧ FINSEQ_1.len r = FINSEQ_1.len p ∧
          TREES_4.joinDTree (MSAFREE.Sym IIG o) r ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v ∧
          XXREAL_0.le (CARD_1.card e0) (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r)) ∧
          (∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p →
            (XXREAL_0.le i m → FUNCT_1.apply r i = FUNCT_1.apply p i) ∧
            (XXREAL_0.lt m i → FUNCT_1.apply r i = FUNCT_1.apply q i)) := by
      refine NAT_1.sch_Ind (fun m => XXREAL_0.le m (FINSEQ_1.len p) →
        ∃ r, FINSEQ_1.isFinSequence r ∧ TREES_3.isDTreeYielding r ∧ FINSEQ_1.len r = FINSEQ_1.len p ∧
          TREES_4.joinDTree (MSAFREE.Sym IIG o) r ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v ∧
          XXREAL_0.le (CARD_1.card e0) (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r)) ∧
          (∀ i, ORDINAL1.isNatural i → i ∈ RELAT_1.dom p →
            (XXREAL_0.le i m → FUNCT_1.apply r i = FUNCT_1.apply p i) ∧
            (XXREAL_0.lt m i → FUNCT_1.apply r i = FUNCT_1.apply q i))) ?_ ?_
      · intro _
        refine ⟨q, hq_fs, hq_dt, hlen_pq, he0_eq ▸ he0_mem,
          he0_eq ▸ XXREAL_0.le_refl (nat_isExtReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS he0_mem).1)),
          fun i hi hip => ⟨fun hle0 => ?_, fun _ => rfl⟩⟩
        exfalso
        have h1le := ((FINSEQ_1.th1 hi).mp (FINSEQ_1.def3 hp_fs ▸ hip)).1
        have h0lt1 := zero_lt_one.{u}
        exact h0lt1.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural) (nat_isExtReal one_isNat)
          h0lt1.1 (XXREAL_0.th2 (nat_isExtReal one_isNat) (nat_isExtReal hi) (nat_isExtReal ORDINAL1.empty_isNatural) h1le hle0))
      · intro m hm ih hm1_le
        have hm_lt : XXREAL_0.lt m (FINSEQ_1.len p) := by
          have hlt1 := (NAT_1.th13 hm hm).mpr (XXREAL_0.le_refl (nat_isExtReal hm))
          exact ⟨XXREAL_0.th2 (nat_isExtReal hm) (nat_isExtReal (NAT_1.add_isNatural hm one_isNat))
              (nat_isExtReal (FINSEQ_1.len_isNatural hp_fs)) hlt1.1 hm1_le,
            fun heq => hlt1.2 (XXREAL_0.th1 (nat_isExtReal hm)
              (nat_isExtReal (NAT_1.add_isNatural hm one_isNat)) hlt1.1 (heq ▸ hm1_le))⟩
        obtain ⟨r, hr_fs, hr_dt, hlen_r, hr_mem, hr_card, hr_spec⟩ := ih hm_lt.1
        have hm1_nat := NAT_1.add_isNatural hm one_isNat
        have hm1_dom_p : XCMPLX_0.add m FUNCT_3.one ∈ RELAT_1.dom p := by
          rw [← FINSEQ_1.def3 hp_fs]
          have hcomm : XCMPLX_0.add m FUNCT_3.one = XCMPLX_0.add FUNCT_3.one m := by
            rw [XCMPLX_0.add_real (nat_isReal hm) (nat_isReal one_isNat),
                XCMPLX_0.add_real (nat_isReal one_isNat) (nat_isReal hm)]
            exact ARYTM_0.add_comm (nat_isReal hm) (nat_isReal one_isNat)
          exact (FINSEQ_1.th1 hm1_nat).mpr ⟨hcomm ▸ NAT_1.th11 one_isNat hm, hm1_le⟩
        have hm1_dom_r : XCMPLX_0.add m FUNCT_3.one ∈ RELAT_1.dom r := by
          rw [← FINSEQ_1.def3 hr_fs, hlen_r, FINSEQ_1.def3 hp_fs]; exact hm1_dom_p
        have hm1_dom_ar : XCMPLX_0.add m FUNCT_3.one ∈ RELAT_1.dom (MSUALG_1.theArityOf IIG o) := by
          rw [← FINSEQ_1.def3 har.1, ← hlen_p, FINSEQ_1.def3 hp_fs]; exact hm1_dom_p
        have hm_lt_m1 : XXREAL_0.lt m (XCMPLX_0.add m FUNCT_3.one) :=
          (NAT_1.th13 hm hm).mpr (XXREAL_0.le_refl (nat_isExtReal hm))
        have hrm1_eq : FUNCT_1.apply r (XCMPLX_0.add m FUNCT_3.one) =
            FUNCT_1.apply q (XCMPLX_0.add m FUNCT_3.one) :=
          (hr_spec _ hm1_nat hm1_dom_p).2 hm_lt_m1
        let wm := FUNCT_1.apply (MSUALG_1.theArityOf IIG o) (XCMPLX_0.add m FUNCT_3.one)
        have hwmS : wm ∈ IIG.carrier := har.2 _ ((FUNCT_1.def3 har.1.1.2).mpr ⟨_, hm1_dom_ar, rfl⟩)
        obtain ⟨ep, hep_mem, hep_eq, hep_card⟩ := hmax (XCMPLX_0.add m FUNCT_3.one) hm1_nat hm1_dom_p
        have hqm_mem : FUNCT_1.apply q (XCMPLX_0.add m FUNCT_3.one) ∈
            FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts wm :=
          MSAFREE2.th11 hSne hvoid A.sorts_ms hAne ho hq_fs hq_dt he0_res _ hm1_nat hm1_dom_ar
        have hm_node : FINSEQ_1.singletonSeq m ∈ RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym IIG o) r) := by
          have hrm_dt := (TREES_3.th24 hr_fs.1).mp hr_dt _ hm1_dom_r
          exact (TREES_4.th11 hr_fs hr_dt).mpr (Or.inr ⟨m, FUNCT_1.apply r (XCMPLX_0.add m FUNCT_3.one), ∅,
            hm, hrm_dt, TREES_1.th22 hrm_dt.2, hlen_r.symm ▸ hm_lt, rfl,
            (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence m)).1.symm⟩)
        obtain ⟨r', hr'_fs, hr'_dt, hrep_eq, hlen_r', hr'_m1, hr'_other⟩ :=
          PRE_CIRC.th15 (TREES_4.def4 hr_fs hr_dt).1 (FreeEnv_elem_attrs hSne hvoid hAne hwmS hep_mem).2.2.2
            hm hr_fs hr_dt hm_node rfl
        have hr'_mem : TREES_4.joinDTree (MSAFREE.Sym IIG o) r' ∈
            FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v :=
          hrep_eq ▸ th6 hSne hvoid hCL hAne hv hwmS hr_mem hep_mem hr_fs hr_dt rfl hm hm1_dom_r (hrm1_eq.symm ▸ hqm_mem)
        have hsub_r : TREES_2.subtree (TREES_4.joinDTree (MSAFREE.Sym IIG o) r) (FINSEQ_1.singletonSeq m) =
            FUNCT_1.apply q (XCMPLX_0.add m FUNCT_3.one) := by
          rw [(TREES_4.def4 hr_fs hr_dt).2.2.2 m hm (hlen_r.symm ▸ hm_lt), hrm1_eq]
        have h18 := PRE_CIRC.th18 (TREES_4.def4 hr_fs hr_dt).1
          (FreeEnv_elem_attrs hSne hvoid hAne hvS hr_mem).1
          (FreeEnv_elem_attrs hSne hvoid hAne hwmS hep_mem).2.2.2
          (FreeEnv_elem_attrs hSne hvoid hAne hwmS hep_mem).1 hm_node
        rw [hrep_eq, hsub_r] at h18
        have hqm_le_ep : XXREAL_0.le (CARD_1.card (FUNCT_1.apply q (XCMPLX_0.add m FUNCT_3.one))) (CARD_1.card ep) :=
          hep_card.symm ▸ (def4 hSne hvoid hMono hAne hAfin hwmS).2.2 _ hqm_mem
        have hcrR := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS hr_mem).1)
        have hcr'R := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS hr'_mem).1)
        have hcqR := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hwmS hqm_mem).1)
        have hcpR := nat_isReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hwmS hep_mem).1)
        have hr_le_r' : XXREAL_0.le (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r))
            (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r')) := by
          refine (XREAL_1.th6 hcrR hcr'R hcqR).mpr ?_
          rw [h18]
          have h1 : XCMPLX_0.add (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r))
              (CARD_1.card (FUNCT_1.apply q (XCMPLX_0.add m FUNCT_3.one))) =
              XCMPLX_0.add (CARD_1.card (FUNCT_1.apply q (XCMPLX_0.add m FUNCT_3.one)))
              (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r)) := by
            rw [XCMPLX_0.add_real hcrR hcqR, XCMPLX_0.add_real hcqR hcrR]; exact ARYTM_0.add_comm hcrR hcqR
          have h2 : XCMPLX_0.add (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r)) (CARD_1.card ep) =
              XCMPLX_0.add (CARD_1.card ep) (CARD_1.card (TREES_4.joinDTree (MSAFREE.Sym IIG o) r)) := by
            rw [XCMPLX_0.add_real hcrR hcpR, XCMPLX_0.add_real hcpR hcrR]; exact ARYTM_0.add_comm hcrR hcpR
          rw [h1, h2]; exact (XREAL_1.th6 hcqR hcpR hcrR).mp hqm_le_ep
        refine ⟨r', hr'_fs, hr'_dt, hlen_r'.trans hlen_r, hr'_mem,
          XXREAL_0.th2 (nat_isExtReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS he0_mem).1))
            (nat_isExtReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS hr_mem).1))
            (nat_isExtReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS hr'_mem).1))
            hr_card hr_le_r', fun i hi hip => ?_⟩
        have hir : i ∈ RELAT_1.dom r := by
          rw [← FINSEQ_1.def3 hr_fs, hlen_r, FINSEQ_1.def3 hp_fs]; exact hip
        constructor
        · intro hle
          by_cases heqi : i = XCMPLX_0.add m FUNCT_3.one
          · rw [heqi, hr'_m1, hep_eq]
          · rw [hr'_other i hi hir heqi]
            have hilt : XXREAL_0.lt i (XCMPLX_0.add m FUNCT_3.one) := ⟨hle, heqi⟩
            exact (hr_spec i hi hip).1 ((NAT_1.th13 hi hm).mp hilt)
        · intro hlt
          have hne : i ≠ XCMPLX_0.add m FUNCT_3.one := fun h => hlt.2 h.symm
          rw [hr'_other i hi hir hne]
          have hm_lt_i : XXREAL_0.lt m i :=
            ⟨XXREAL_0.th2 (nat_isExtReal hm) (nat_isExtReal hm1_nat) (nat_isExtReal hi) hm_lt_m1.1 hlt.1,
              fun heq => hlt.2 (XXREAL_0.th1 (nat_isExtReal hm1_nat) (nat_isExtReal hi) hlt.1 (heq ▸ hm_lt_m1.1))⟩
          exact (hr_spec i hi hip).2 hm_lt_i
    obtain ⟨r, hr_fs, _, hlen_r, _, hr_card, hr_spec⟩ :=
      hind (FINSEQ_1.len p) (FINSEQ_1.len_isNatural hp_fs) (XXREAL_0.le_refl (nat_isExtReal (FINSEQ_1.len_isNatural hp_fs)))
    have hr_eq_p : r = p := by
      refine FUNCT_1.th2 hr_fs.1 hp_fs.1 (by rw [← FINSEQ_1.def3 hr_fs, ← FINSEQ_1.def3 hp_fs, hlen_r]) fun i hi => ?_
      have hip : i ∈ RELAT_1.dom p := by rw [← FINSEQ_1.def3 hp_fs, ← hlen_r, FINSEQ_1.def3 hr_fs]; exact hi
      have hiN : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hp_fs ▸ hip)
      exact (hr_spec i hiN hip).1 ((FINSEQ_1.th1 hiN).mp (FINSEQ_1.def3 hp_fs ▸ hip)).2
    rw [hr_eq_p, ← he_eq, he0_card] at hr_card
    exact XXREAL_0.th1 (nat_isExtReal (card_fin_isNat (FreeEnv_elem_attrs hSne hvoid hAne hvS he).1))
      (nat_isExtReal hd4v.1) (hd4v.2.2 e he) hr_card

/-! ## Section 4: Depth of Vertices and Circuits (`Def6`–`Def7`, `Th17`–`Th19`) -/

/-- `CIRCUIT1:def 6` — `depth(v, A) = max { depth t | t ∈ (FreeEnv A).Sorts.v }`. -/
noncomputable def depthVertex {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (v : TarskiSet.{u}) (A : MSUALG_1.MSAlgebra IIG)
    (hAne : MSUALG_1.isNonEmpty A.toManySorted) : TarskiSet.{u} :=
  XXREAL_2.max (imgSet (FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v) depthTree)

/-- Specification for `CIRCUIT1:def 6` (`depth(v, A)`). -/
theorem def6 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    ORDINAL1.isNatural (depthVertex hSne hvoid v A hAne) ∧
    (∃ t, t ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v ∧
      depthTree t = depthVertex hSne hvoid v A hAne) ∧
    (∀ t, t ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v →
      XXREAL_0.le (depthTree t) (depthVertex hSne hvoid v A hAne)) := by
  let S_v := imgSet (FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v) depthTree
  have hfin : FINSET_1.isFinite S_v := imgSet_isFinite (FreeEnv_sort_isFinite hSne hvoid hMono hAne hAfin hv) _
  have hne : S_v ≠ (∅ : TarskiSet.{u}) := imgSet_nonEmpty (FreeEnv_sort_nonEmpty hSne hvoid hAne hv) _
  have hnat : ∀ x, x ∈ S_v → ORDINAL1.isNatural x := by
    intro x hx; rcases mem_imgSet.mp hx with ⟨t, ht, rfl⟩
    exact MSAFREE2.depth_isNatural hSne hvoid A.sorts_ms hAne hv ht
  obtain ⟨m, hm_mem, hmN, hm_max⟩ := fin_nat_has_max hfin hne hnat
  have hmax : depthVertex hSne hvoid v A hAne = m := max_eq_of_mem_max hnat hm_mem hm_max
  rw [hmax]
  rcases mem_imgSet.mp hm_mem with ⟨t0, ht0, ht0_eq⟩
  exact ⟨hmN, ⟨t0, ht0, ht0_eq.symm⟩, fun t ht => hm_max (depthTree t) (mem_imgSet.mpr ⟨t, ht, rfl⟩)⟩

/-- `CIRCUIT1:def 7` — `depth A = max { depth(v, A) | v ∈ IIG.carrier }`. -/
noncomputable def depthCircuit {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (A : MSUALG_1.MSAlgebra IIG) (hAne : MSUALG_1.isNonEmpty A.toManySorted) : TarskiSet.{u} :=
  XXREAL_2.max (imgSet IIG.carrier (fun v => depthVertex hSne hvoid v A hAne))

/-- Specification for `CIRCUIT1:def 7` (`depth A`). -/
theorem def7 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hSfin : FINSET_1.isFinite IIG.carrier)
    (hMono : MSAFREE2.isMonotonic IIG hSne)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) :
    ORDINAL1.isNatural (depthCircuit hSne hvoid A hAne) ∧
    (∃ v, v ∈ IIG.carrier ∧ depthVertex hSne hvoid v A hAne = depthCircuit hSne hvoid A hAne) ∧
    (∀ v, v ∈ IIG.carrier → XXREAL_0.le (depthVertex hSne hvoid v A hAne) (depthCircuit hSne hvoid A hAne)) := by
  let Ds := imgSet IIG.carrier (fun v => depthVertex hSne hvoid v A hAne)
  have hfin : FINSET_1.isFinite Ds := imgSet_isFinite hSfin _
  have hne : Ds ≠ (∅ : TarskiSet.{u}) := imgSet_nonEmpty hSne _
  have hnat : ∀ x, x ∈ Ds → ORDINAL1.isNatural x := by
    intro x hx; rcases mem_imgSet.mp hx with ⟨v, hv, rfl⟩
    exact (def6 hSne hvoid hMono hAne hAfin hv).1
  obtain ⟨m, hm_mem, hmN, hm_max⟩ := fin_nat_has_max hfin hne hnat
  have hmax : depthCircuit hSne hvoid A hAne = m := max_eq_of_mem_max hnat hm_mem hm_max
  rw [hmax]
  rcases mem_imgSet.mp hm_mem with ⟨v0, hv0, hv0_eq⟩
  exact ⟨hmN, ⟨v0, hv0, hv0_eq.symm⟩, fun v hv => hm_max _ (mem_imgSet.mpr ⟨v, hv, rfl⟩)⟩

/-- `CIRCUIT1:17` (`Th17`) — for every vertex `v`, `depth(v, A) ≤ depth A`. -/
theorem th17 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hSfin : FINSET_1.isFinite IIG.carrier)
    (hMono : MSAFREE2.isMonotonic IIG hSne)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    XXREAL_0.le (depthVertex hSne hvoid v A hAne) (depthCircuit hSne hvoid A hAne) :=
  (def7 hSne hvoid hSfin hMono hAne hAfin).2.2 v hv

/-- `CIRCUIT1:18` (`Th18`) — `depth(v, A) = 0 ↔ v ∈ InputVertices IIG ∨ v ∈ SortsWithConstants IIG`. -/
theorem th18 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v : TarskiSet.{u}} (hv : v ∈ IIG.carrier) :
    depthVertex hSne hvoid v A hAne = (∅ : TarskiSet.{u}) ↔
      v ∈ MSAFREE2.InputVertices IIG ∨ v ∈ MSAFREE2.SortsWithConstants IIG := by
  have hd6 := def6 hSne hvoid hMono hAne hAfin hv
  constructor
  · intro hd0
    refine (XBOOLE_0.def3 _ _ _).mp ((th10 hSne hvoid hMono hCL hAne hAfin hv).mp ?_)
    have hd4 := def4 hSne hvoid hMono hAne hAfin hv
    obtain ⟨t0, ht0_mem, ht0_card⟩ := hd4.2.1
    have hdt0 := (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).2.2.2
    have hfin0 := (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).1
    have hfin_dom := (FINSET_1.th10 hdt0.1).mpr hfin0
    have hdep0 : depthTree t0 = (∅ : TarskiSet.{u}) :=
      XXREAL_0.th1 (nat_isExtReal (MSAFREE2.depth_isNatural hSne hvoid A.sorts_ms hAne hv ht0_mem))
        (nat_isExtReal ORDINAL1.empty_isNatural) (hd0 ▸ hd6.2.2 t0 ht0_mem)
        (NAT_1.th2 (MSAFREE2.depth_isNatural hSne hvoid A.sorts_ms hAne hv ht0_mem))
    -- height (dom t0) = 0 means every p ∈ dom t0 has len p = 0, so p = ∅, so dom t0 = {∅}
    have hdom_eq : RELAT_1.dom t0 = TARSKI.singleton (∅ : TarskiSet.{u}) := by
      apply eq_of_mem; intro p
      rw [TARSKI.def1]
      constructor
      · intro hp
        have hspec := TREES_1.def12_spec hdt0.2 hfin_dom
        have hle := hspec.2.2 p hp
        unfold depthTree MSAFREE2.depth at hdep0
        rw [hdep0] at hle
        have hp_fs := (TREES_1.th19 hdt0.2 hp).1
        have hlen0 : FINSEQ_1.len p = (∅ : TarskiSet.{u}) :=
          XXREAL_0.th1 (nat_isExtReal (FINSEQ_1.len_isNatural hp_fs))
            (nat_isExtReal ORDINAL1.empty_isNatural) hle (NAT_1.th2 (FINSEQ_1.len_isNatural hp_fs))
        exact (len_eq_empty_iff hp_fs).mp hlen0
      · rintro rfl; exact TREES_1.th22 hdt0.2
    rw [← ht0_card, CARD_1.th62 hdt0.1, hdom_eq, CARD_1.th30 ∅]
    unfold CARD_1.num1 CARD_1.num0 ORDINAL1.succ FUNCT_3.one
    exact eq_of_mem fun z => by
      rw [XBOOLE_0.def3, TARSKI.def1]
      exact ⟨fun h => h.elim (fun h0 => (not_mem_empty z h0).elim) id, Or.inr⟩
  · intro hdisj
    have hsz1 : size hSne hvoid v A hAne = FUNCT_3.one :=
      (th10 hSne hvoid hMono hCL hAne hAfin hv).mpr ((XBOOLE_0.def3 _ _ _).mpr hdisj)
    obtain ⟨t0, ht0_mem, ht0_dep⟩ := hd6.2.1
    have hdt0 := (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).2.2.2
    have hfin0 := (FreeEnv_elem_attrs hSne hvoid hAne hv ht0_mem).1
    have hfin_dom := (FINSET_1.th10 hdt0.1).mpr hfin0
    have hcard_le1 : XXREAL_0.le (CARD_1.card (RELAT_1.dom t0)) FUNCT_3.one := by
      rw [← CARD_1.th62 hdt0.1]; exact hsz1 ▸ (def4 hSne hvoid hMono hAne hAfin hv).2.2 t0 ht0_mem
    have hdom_eq : RELAT_1.dom t0 = TARSKI.singleton (∅ : TarskiSet.{u}) := by
      apply eq_of_mem; intro p; rw [TARSKI.def1]
      exact ⟨fun hp => eq_of_card_le_one hfin_dom hp (TREES_1.th22 hdt0.2) hcard_le1,
             fun h => h ▸ TREES_1.th22 hdt0.2⟩
    have hspec := TREES_1.def12_spec hdt0.2 hfin_dom
    obtain ⟨p, hp, hlen⟩ := hspec.2.1
    rw [hdom_eq, TARSKI.def1] at hp
    rw [hp, len_empty_eq] at hlen
    rw [← ht0_dep]; unfold depthTree MSAFREE2.depth; exact hlen.symm

/-- `CIRCUIT1:19` (`Th19`) — if `v ∈ InnerVertices IIG` and `v1 ∈ rng (the_arity_of action_at v)`,
    then `depth(v1, A) < depth(v, A)`. -/
theorem th19 {IIG : MSUALG_1.ManySortedSign.{u}}
    (hSne : IIG.carrier ≠ (∅ : TarskiSet.{u})) (hvoid : IIG.carrier' ≠ (∅ : TarskiSet.{u}))
    (hMono : MSAFREE2.isMonotonic IIG hSne) (hCL : MSAFREE2.isCircuitLike IIG)
    {A : MSUALG_1.MSAlgebra IIG} (hAne : MSUALG_1.isNonEmpty A.toManySorted)
    (hAfin : isCircuit A) {v v1 : TarskiSet.{u}}
    (hv : v ∈ MSAFREE2.InnerVertices IIG)
    (hv1_rng : v1 ∈ RELAT_1.rng (MSUALG_1.theArityOf IIG (MSAFREE2.actionAt hSne hv))) :
    XXREAL_0.lt (depthVertex hSne hvoid v1 A hAne) (depthVertex hSne hvoid v A hAne) := by
  let o := MSAFREE2.actionAt hSne hv
  have ⟨ho, hres⟩ := MSAFREE2.actionAt_spec hSne hv
  have hvS : v ∈ IIG.carrier := MSAFREE2.InnerVertices_subset IIG v hv
  have har : FINSEQ_1.isFinSequenceOf IIG.carrier (MSUALG_1.theArityOf IIG o) :=
    (FINSEQ_1.def11 _ _).mp (MSUALG_1.theArityOf_mem ho)
  have hv1S : v1 ∈ IIG.carrier := har.2 v1 hv1_rng
  have hd6v := def6 hSne hvoid hMono hAne hAfin hvS
  have hd6v1 := def6 hSne hvoid hMono hAne hAfin hv1S
  obtain ⟨e1, he1_mem, he1_dep⟩ := hd6v1.2.1
  obtain ⟨p, hp_fs, hp_dt, hlen_p, htree⟩ := exists_operTree_in_FreeEnv hSne hvoid hAne ho
  rw [hres] at htree
  rcases (FUNCT_1.def3 har.1.1.2).mp hv1_rng with ⟨i, hi_ar, hi_v1⟩
  have hi_p : i ∈ RELAT_1.dom p := by
    rw [← FINSEQ_1.def3 hp_fs, hlen_p, FINSEQ_1.def3 har.1]; exact hi_ar
  have hi_nat : ORDINAL1.isNatural i := FINSEQ_1.seg_subset_NAT _ i (FINSEQ_1.def3 hp_fs ▸ hi_p)
  have h1le_i := ((FINSEQ_1.th1 hi_nat).mp (FINSEQ_1.def3 hp_fs ▸ hi_p)).1
  have hi_ne0 : i ≠ (∅ : TarskiSet.{u}) := by
    intro h0; rw [h0] at h1le_i
    have h0lt1 := zero_lt_one.{u}
    exact h0lt1.2 (XXREAL_0.th1 (nat_isExtReal ORDINAL1.empty_isNatural) (nat_isExtReal one_isNat) h0lt1.1 h1le_i)
  obtain ⟨k1, hk1, hi_k1⟩ := (NAT_1.th6 hi_nat).resolve_left hi_ne0
  have hpi_v1 : FUNCT_1.apply p i ∈ FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v1 := by
    rw [hi_v1]
    exact MSAFREE2.th11 hSne hvoid A.sorts_ms hAne ho hp_fs hp_dt (hres.symm ▸ htree) i hi_nat hi_ar
  have hrep_mem : TREES_2.withReplacement (TREES_4.joinDTree (MSAFREE.Sym IIG o) p)
      (FINSEQ_1.singletonSeq k1) e1 ∈
      FUNCT_1.apply (MSAFREE2.FreeEnv hSne hvoid A hAne).Sorts v :=
    th6 hSne hvoid hCL hAne hv hv1S htree he1_mem hp_fs hp_dt rfl hk1 (hi_k1 ▸ hi_p) (hi_k1 ▸ hpi_v1)
  have hk1_lt : XXREAL_0.lt k1 (FINSEQ_1.len p) := by
    have hle := ((FINSEQ_1.th1 (NAT_1.add_isNatural hk1 one_isNat)).mp (FINSEQ_1.def3 hp_fs ▸ (hi_k1 ▸ hi_p))).2
    have hlt1 := (NAT_1.th13 hk1 hk1).mpr (XXREAL_0.le_refl (nat_isExtReal hk1))
    exact ⟨XXREAL_0.th2 (nat_isExtReal hk1) (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat))
        (nat_isExtReal (FINSEQ_1.len_isNatural hp_fs)) hlt1.1 hle,
      fun heq => hlt1.2 (XXREAL_0.th1 (nat_isExtReal hk1)
        (nat_isExtReal (NAT_1.add_isNatural hk1 one_isNat)) hlt1.1 (heq ▸ hle))⟩
  have hk1_node : FINSEQ_1.singletonSeq k1 ∈ RELAT_1.dom (TREES_4.joinDTree (MSAFREE.Sym IIG o) p) := by
    have hp_dt_k := (TREES_3.th24 hp_fs.1).mp hp_dt _ (hi_k1 ▸ hi_p)
    exact (TREES_4.th11 hp_fs hp_dt).mpr
      (Or.inr ⟨k1, FUNCT_1.apply p (XCMPLX_0.add k1 FUNCT_3.one), ∅, hk1, hp_dt_k,
        TREES_1.th22 hp_dt_k.2, hk1_lt, rfl,
        (FINSEQ_1.th34 (FINSEQ_1.singletonSeq_isFinSequence k1)).1.symm⟩)
  -- Pick a longest node r ∈ dom e1 (len r = depth e1); then <*k1*> ^ r ∈ dom (rep) has len = depth e1 + 1
  have he1_dt := (FreeEnv_elem_attrs hSne hvoid hAne hv1S he1_mem).2.2.2
  have he1_fin := (FreeEnv_elem_attrs hSne hvoid hAne hv1S he1_mem).1
  have hspec1 := TREES_1.def12_spec he1_dt.2 ((FINSET_1.th10 he1_dt.1).mpr he1_fin)
  obtain ⟨r, hr_dom, hr_len⟩ := hspec1.2.1
  have hrep_dt := (FreeEnv_elem_attrs hSne hvoid hAne hvS hrep_mem).2.2.2
  have hrep_fin := (FreeEnv_elem_attrs hSne hvoid hAne hvS hrep_mem).1
  have hkr_mem : FINSEQ_1.concat (FINSEQ_1.singletonSeq k1) r ∈
      RELAT_1.dom (TREES_2.withReplacement (TREES_4.joinDTree (MSAFREE.Sym IIG o) p)
        (FINSEQ_1.singletonSeq k1) e1) := by
    have hW := TREES_2.def11 (TREES_4.def4 hp_fs hp_dt).1 he1_dt hk1_node
    rw [hW.2.1]
    exact (TREES_1.def9 (TREES_4.def4 hp_fs hp_dt).1.2 hk1_node he1_dt.2).mpr (Or.inr ⟨r, hr_dom, rfl⟩)
  have hspec_rep := TREES_1.def12_spec hrep_dt.2 ((FINSET_1.th10 hrep_dt.1).mpr hrep_fin)
  have hle_rep : XXREAL_0.le (FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq k1) r))
      (depthTree (TREES_2.withReplacement (TREES_4.joinDTree (MSAFREE.Sym IIG o) p)
        (FINSEQ_1.singletonSeq k1) e1)) := hspec_rep.2.2 _ hkr_mem
  have hlen_kr : FINSEQ_1.len (FINSEQ_1.concat (FINSEQ_1.singletonSeq k1) r) =
      XCMPLX_0.add (depthVertex hSne hvoid v1 A hAne) FUNCT_3.one := by
    have hr_fs := (TREES_1.th19 he1_dt.2 hr_dom).1
    rw [FINSEQ_1.th22 (FINSEQ_1.singletonSeq_isFinSequence k1) hr_fs,
        ((FINSEQ_1.th40 (FINSEQ_1.singletonSeq_isFinSequence k1)).mp rfl).1]
    have hcomm : XCMPLX_0.add FUNCT_3.one (FINSEQ_1.len r) = XCMPLX_0.add (FINSEQ_1.len r) FUNCT_3.one := by
      rw [XCMPLX_0.add_real (nat_isReal one_isNat) (nat_isReal (FINSEQ_1.len_isNatural hr_fs)),
          XCMPLX_0.add_real (nat_isReal (FINSEQ_1.len_isNatural hr_fs)) (nat_isReal one_isNat)]
      exact ARYTM_0.add_comm (nat_isReal one_isNat) (nat_isReal (FINSEQ_1.len_isNatural hr_fs))
    rw [hcomm, hr_len]; exact congrArg (fun x => XCMPLX_0.add x FUNCT_3.one) he1_dep
  rw [hlen_kr] at hle_rep
  have hle_v : XXREAL_0.le (XCMPLX_0.add (depthVertex hSne hvoid v1 A hAne) FUNCT_3.one)
      (depthVertex hSne hvoid v A hAne) :=
    XXREAL_0.th2 (nat_isExtReal (NAT_1.add_isNatural hd6v1.1 one_isNat))
      (nat_isExtReal (MSAFREE2.depth_isNatural hSne hvoid A.sorts_ms hAne hvS hrep_mem))
      (nat_isExtReal hd6v.1) hle_rep (hd6v.2.2 _ hrep_mem)
  have hlt1 := (NAT_1.th13 hd6v1.1 hd6v1.1).mpr (XXREAL_0.le_refl (nat_isExtReal hd6v1.1))
  exact ⟨XXREAL_0.th2 (nat_isExtReal hd6v1.1) (nat_isExtReal (NAT_1.add_isNatural hd6v1.1 one_isNat))
      (nat_isExtReal hd6v.1) hlt1.1 hle_v,
    fun heq => hlt1.2 (XXREAL_0.th1 (nat_isExtReal hd6v1.1)
      (nat_isExtReal (NAT_1.add_isNatural hd6v1.1 one_isNat)) hlt1.1 (heq ▸ hle_v))⟩

end CIRCUIT1
